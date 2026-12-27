import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s40395 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211535) (lf 129754184450156) (lf 57349)) (node (lf 130304812884109) (lf 918841539252813888) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912455614661) (lf 9298059828740921819182) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642313) (lf 1130512370469748792) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 109960357789828) (lf 3162443) (lf 129752439291926) (lf 109960357789828)) (node (lf 101716973740181) (lf 1117015863829921888) (lf 101716973740181) (lf 101716973740181)) (node (lf 16040681671) (lf 9372062981116543303732) (lf 16040681671) (lf 16040681671)) (node (lf 9298226494919463764140) (lf 828743704423890952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1237015) (lf 3375485) (lf 882806693846089784) (lf 1237015)) (node (lf 12953526455) (lf 1144014369366392848) (lf 12953526455) (lf 12953526455)) (node (lf 135804250415255) (lf 8265105225299742343240) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867061) (lf 675621317361451020) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88859811120685952352403462) (lf 1135001675037114412) (lf 114362363281476) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 9297978762848117375020) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876645) (lf 1130504670935449612) (lf 876645) (lf 876645)) (node (lf 13872496542763149099064) (lf 129751768203276) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1597587) (lf 3490077) (lf 936857584076980294) (lf 1597587)) (node (lf 11142328850567594819598) (lf 1144019866924638272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311039013001) (lf 9371954891426951331886) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835899593) (lf 1130537660042870852) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5167521805) (lf 3539285) (lf 1071953479344177188) (lf 5167521805)) (node (lf 9002839869819446395028) (lf 1135043458626453624) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 62128917192777) (lf 7896125297933001785398) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 6789140484234552836104) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 5973155849) (lf 95668450738192) (lf 1062963873080770640) (lf 5973155849)) (node (lf 1564861) (lf 963882476215304208) (lf 1564861) (lf 1564861)) (node (lf 8120901719) (lf 9150548943038434689100) (lf 8120901719) (lf 8120901719)) (node (lf 1135043461982863540) (lf 7305586270103599759372) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 15637880999) (lf 1116988373153112110) (lf 8560262136579375169606) (lf 15637880999)) (node (lf 1630403) (lf 8265060173910305767468) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 101165002874936) (lf 1990819) (lf 1990819)) (node (lf 1121530463204868280) (lf 8781388847497343172622) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 11074183301) (lf 3457327) (lf 15570468968) (lf 11074183301)) (node (lf 8781505959783715618958) (lf 1144024269602144328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679437) (lf 7896071253637961613364) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1130531064315183192) (lf 1941613) (lf 1941613))) (node (node (lf 1215980696489771014) (lf 3490145) (lf 8560181053094384680996) (lf 1215980696489771014)) (node (lf 101717107957911) (lf 1080958476085461008) (lf 101717107957911) (lf 101717107957911)) (node (lf 132505178579145) (lf 9372026953419035902006) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312605488510992464) (lf 101164197019656) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1835200) (lf 117660831105040) (lf 7969876246530466807864) (lf 1835200)) (node (lf 4094074925) (lf 1135039055815114768) (lf 4094074925) (lf 4094074925)) (node (lf 1117015867454570696) (lf 9298239994716249522262) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 140204444672231) (lf 936845488912203788) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1044936280432230536) (lf 1080971125033140276) (lf 129756331606096) (lf 1044936280432230536)) (node (lf 12027736542807803314182) (lf 9372026947921477763116) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241445) (lf 1130522263792844822) (lf 15638241445) (lf 15638241445)) (node (lf 1139548161054572732) (lf 118756785979406) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10134560903) (lf 3473729) (lf 11812388886) (lf 10134560903)) (node (lf 3691405331) (lf 1008923970718318659) (lf 3691405331) (lf 3691405331)) (node (lf 114912724033677) (lf 9150503893848021368884) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639725) (lf 16846323828) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1225023080250851340) (lf 3285391) (lf 11812519974) (lf 1225023080250851340)) (node (lf 9076653869361651826838) (lf 900818886352863248) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 186924762071108) (lf 8855401031261475225664) (lf 186924762071108) (lf 186924762071108)) (node (lf 8892402629997261095088) (lf 9076734907762302648328) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11611185285) (lf 810742501865848876) (lf 118759604551736) (lf 11611185285)) (node (lf 8523358271) (lf 6715425585324827770924) (lf 8523358271) (lf 8523358271)) (node (lf 16980386013) (lf 1130485978969063432) (lf 16980386013) (lf 16980386013)) (node (lf 9150697582724241866934) (lf 8560172032700990390284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 11068532857727317475340) (lf 1008906378532118582) (lf 135255768875116) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 7527091332868290822190) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130534359494672422) (lf 7986798663) (lf 7986798663)) (node (lf 3195139) (lf 972867689398337572) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 891813891221798968) (lf 1138821)) (node (lf 8707709976289488486540) (lf 963877535526600768) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311039013063) (lf 8855355985369596788782) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282196222757368004680) (lf 1130533261190987832) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9814001136676590682123) (lf 3440973) (lf 792724804888477732) (lf 9814001136676590682123)) (node (lf 134702322573461) (lf 1135030259721961539) (lf 134702322573461) (lf 134702322573461)) (node (lf 130855844004038) (lf 7896071254737473241142) (lf 130855844004038) (lf 130855844004038)) (node (lf 62129856897071) (lf 972858892500008968) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10256777044238822162438) (lf 3473789) (lf 1062950678941237304) (lf 10256777044238822162438)) (node (lf 136902151184565) (lf 1008911876090232848) (lf 136902151184565) (lf 136902151184565)) (node (lf 1108004270019068102) (lf 9371909869724328706120) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8389566517) (lf 828743704692326412) (lf 8389566517) (lf 8389566517))) (node (node (lf 15503646887) (lf 1144021519279570988) (lf 118760409858116) (lf 15503646887)) (node (lf 175926223011896) (lf 7896071249239915102252) (lf 175926223011896) (lf 175926223011896)) (node (lf 1925349) (lf 1130537656284774412) (lf 1925349) (lf 1925349)) (node (lf 136905775456473) (lf 96766956519438) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 972891878654148688) (lf 2483101701)) (node (lf 131403519221927) (lf 963880282359513160) (lf 131403519221927) (lf 131403519221927)) (node (lf 7969930299079227113608) (lf 9298276001523035996206) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712081641) (lf 1130522267014070342) (lf 16712081641) (lf 16712081641))) (node (node (lf 112711552835723) (lf 3490135) (lf 7305739405685070168100) (lf 112711552835723)) (node (lf 65424767508531) (lf 1144052852273938467) (lf 65424767508531) (lf 65424767508531)) (node (lf 12396716473473078755400) (lf 9298077847537477845046) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16040943791) (lf 91268592222216) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933637640) (lf 100060054863888) (lf 13960085584) (lf 1261056277933637640)) (node (lf 1564851) (lf 1135019264605519888) (lf 1564851) (lf 1564851)) (node (lf 729161) (lf 9150593979034708475980) (lf 729161) (lf 729161)) (node (lf 2023543) (lf 6125057699778824273932) (lf 2023543) (lf 2023543))) (node (node (lf 15637815461) (lf 1144009973803499566) (lf 129755660517446) (lf 15637815461)) (node (lf 5167980613) (lf 9371864818334892130348) (lf 5167980613) (lf 5167980613)) (node (lf 7852597349) (lf 138003206013016) (lf 7852597349) (lf 7852597349)) (node (lf 2089211) (lf 936845489046421518) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1105927) (lf 3506485) (lf 16509993078) (lf 1105927)) (node (lf 132503030849709) (lf 1008918477656555596) (lf 132503030849709) (lf 132503030849709)) (node (lf 59928820162629) (lf 9298023803242437673012) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722662957) (lf 1130538760896692312) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 1215997189164187654) (lf 3195235) (lf 8707836070477622345764) (lf 1215997189164187654)) (node (lf 135802102669479) (lf 810743593928343568) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728595) (lf 7527172407557188288576) (lf 1728595) (lf 1728595)) (node (lf 132507192107241) (lf 8560172030501967134728) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 417827) (lf 131948912074768) (lf 107764488110136) (lf 417827)) (node (lf 8389107757) (lf 1144052852273938448) (lf 8389107757) (lf 8389107757)) (node (lf 1007711) (lf 9372081014206750490710) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 1098975075497836556) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3154468875) (lf 1144013272338382900) (lf 9003056061838852423768) (lf 3154468875)) (node (lf 15503794375) (lf 6715425586424339398702) (lf 15503794375) (lf 15503794375)) (node (lf 16443547845) (lf 1130537656955863062) (lf 16443547845) (lf 16443547845)) (node (lf 14093884496544902529118) (lf 96767090786326) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 9076626829067826954262) (lf 11208351879)) (node (lf 12282388627) (lf 1117010366271782998) (lf 12282388627) (lf 12282388627)) (node (lf 130305886822541) (lf 8855401024664405458996) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057823917) (lf 792710509358055432) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013707411) (lf 3482023) (lf 8560118003799113007142) (lf 12013707411)) (node (lf 3825655861) (lf 1080962874132037648) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254295) (lf 9150593972437638709312) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 8707908112678497615880) (lf 7986913395) (lf 7986913395))) (node (node (lf 15369281669) (lf 878307491996762156) (lf 130854232637496) (lf 15369281669)) (node (lf 12953575607) (lf 7896017206044386557996) (lf 12953575607) (lf 12953575607)) (node (lf 8523604055) (lf 1130511267736879112) (lf 8523604055) (lf 8523604055)) (node (lf 66528440393833) (lf 108861046964236) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 97318390292645) (lf 1116992774085738550) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933703852101) (lf 9371765740242601426990) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 138001058758712) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 96768164528166) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138823) (lf 3408153) (lf 1071957876316946488) (lf 1138823)) (node (lf 25841409253391) (lf 1080969471201927232) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 8265105211006091182126) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 12349038648) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624270987) (lf 3178833) (lf 7969741127546529169444) (lf 13624270987)) (node (lf 134702591025317) (lf 1117024662070427760) (lf 134702591025317) (lf 134702591025317)) (node (lf 130855441318030) (lf 9371810780636921724982) (lf 130855441318030) (lf 130855441318030)) (node (lf 13503521126143666995246) (lf 9933225992) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12282159239) (lf 3383707) (lf 972885283463430212) (lf 12282159239)) (node (lf 516157) (lf 1144019866924613648) (lf 516157) (lf 516157)) (node (lf 1108003719927611542) (lf 9150666034429723279432) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641320629) (lf 972858892768444428) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11879637157) (lf 864786796906020910) (lf 127556503011396) (lf 11879637157)) (node (lf 12953559217) (lf 9371810775139363586092) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 1130517865209397262) (lf 1925351) (lf 1925351)) (node (lf 136905641238713) (lf 82472901722126) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 13959856208) (lf 4630814725)) (node (lf 96218744414351) (lf 1008916280780783688) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443753096) (lf 7379517383576880857140) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939))) (node (node (lf 918828891447050372) (lf 3440987) (lf 8781478931584518651940) (lf 918828891447050372)) (node (lf 30239992635415) (lf 783720896249823248) (lf 30239992635415) (lf 30239992635415)) (node (lf 101553901350691461164236816) (lf 9298122883533751631926) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 936845488643768328) (lf 17114718383) (lf 17114718383))) (node (node (lf 2326588) (lf 107215269134352) (lf 14496956504) (lf 2326588)) (node (lf 2056371) (lf 1117010363385823248) (lf 2056371) (lf 2056371)) (node (lf 8120901705) (lf 9298239989218691383372) (lf 8120901705) (lf 8120901705)) (node (lf 69827109511223) (lf 7305649320498383061004) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12416589961) (lf 900818892459933748) (lf 8707836094666878156880) (lf 12416589961)) (node (lf 112713432342661) (lf 9298122878036193493036) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693637) (lf 138005219278966) (lf 7315693637) (lf 7315693637)) (node (lf 1711436586065756268) (lf 101164599672846) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 4764803079) (lf 3424567) (lf 7969732112650693017622) (lf 4764803079)) (node (lf 12953460909) (lf 1080976068271767619) (lf 12953460909) (lf 12953460909)) (node (lf 12249124497688531386436) (lf 8265042163909842763828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792233005) (lf 16846225512) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 11745222791) (lf 3178857) (lf 9076843009546522525732) (lf 11745222791)) (node (lf 135801968418967) (lf 963865983540641808) (lf 135801968418967) (lf 135801968418967)) (node (lf 14430134419) (lf 9150485886046581620800) (lf 14430134419) (lf 14430134419)) (node (lf 132507192074417) (lf 107761266884616) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1466531) (lf 136352529055760) (lf 8781541992974418231352) (lf 1466531)) (node (lf 16980123837) (lf 7379481350381815316524) (lf 16980123837) (lf 16980123837)) (node (lf 1810643) (lf 9298276029010826690656) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 7305739392490930634764) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15772000427) (lf 900819991971561526) (lf 134154915053656) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 7896017207143898185774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 115457101795695841518534718) (lf 1044917586855002134) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 107762206408726) (lf 13356032135)) (node (lf 1482805) (lf 1135024762163740739) (lf 1482805) (lf 1482805)) (node (lf 8707854109071898132620) (lf 8855446060660679245876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127590605) (lf 7674485120582419595272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14161436819) (lf 3342711) (lf 107763280150566) (lf 14161436819)) (node (lf 8120639543) (lf 864791188308672528) (lf 8120639543) (lf 8120639543)) (node (lf 103367511432038939215151126) (lf 9298276011418640646208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 129751499767816) (lf 16577880275) (lf 16577880275))) (node (node (lf 125906229436549) (lf 918841537910636588) (lf 7969885260326791331908) (lf 125906229436549)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 193520556818520) (lf 1130531058946473992) (lf 193520556818520) (lf 193520556818520)) (node (lf 66528440295481) (lf 9076734909961325903884) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 130303739125901) (lf 1135014320695902262) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933166948361) (lf 9150449847353957941294) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 138003206242392) (lf 16040911047) (lf 16040911047)) (node (lf 3514795) (lf 1044926382948024358) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 936856484565352516) (lf 1204363)) (node (lf 11142112669538808283150) (lf 1135012670153392192) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128107668906181) (lf 9371909855430677545006) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1130522266879852612) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957195) (lf 3375445) (lf 882802294994272292) (lf 1140957195)) (node (lf 134702322458773) (lf 1144046255204073539) (lf 134702322458773) (lf 134702322458773)) (node (lf 44535388905489) (lf 8855337975369133785142) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735783) (lf 7305586267904576503816) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 963870385950048390) (lf 3506559) (lf 972886382975057990) (lf 963870385950048390)) (node (lf 516147) (lf 1080973869248479248) (lf 516147) (lf 516147)) (node (lf 8120901719) (lf 9372062992111659581512) (lf 8120901719) (lf 8120901719)) (node (lf 136905641205941) (lf 1107966881589805068) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12416589991) (lf 918841538044854318) (lf 135253084520516) (lf 12416589991)) (node (lf 581699) (lf 8855337969871575646252) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 137999716352036) (lf 1990891) (lf 1990891)) (node (lf 1121531563521933496) (lf 7231862345302922264590) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 13221568645) (lf 3457325) (lf 14496727128) (lf 13221568645)) (node (lf 7010555477762724118670) (lf 1117002666804314179) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15772262603) (lf 9150404814656219037748) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 1130533262801600592) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 3375457) (lf 7305793448880598712356) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 900814488306286608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101206729) (lf 9298167919530025418806) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946257) (lf 7231952413996934955016) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1564823) (lf 112161125400592) (lf 16376004724) (lf 1564823)) (node (lf 4362575925) (lf 1117015860944044048) (lf 4362575925) (lf 4362575925)) (node (lf 136904298930377) (lf 9372081008709192351820) (lf 136904298930377) (lf 136904298930377)) (node (lf 113038991888536552793096246) (lf 9076536751577721241612) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 828759099600830600) (lf 963869287243235380) (lf 8707908152260916215888) (lf 828759099600830600)) (node (lf 1026930679425286276) (lf 9298167914032467279916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1130504671606538262) (lf 6778560549) (lf 6778560549)) (node (lf 139104664527069) (lf 7969930266636251168782) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 2617434119) (lf 3350935) (lf 6789149499130388987926) (lf 2617434119)) (node (lf 1080969475564880044) (lf 1135019269370642508) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12249124497688531337228) (lf 9371846808334429126708) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 139104396091627) (lf 1130537662861443182) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44531361898509) (lf 3342697) (lf 135250937036836) (lf 44531361898509)) (node (lf 7010591510958326464662) (lf 1135002771930857488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1531287650886631492) (lf 8855355995265201438784) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 132507057660081) (lf 108860778528776) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10773348927599370608674) (lf 139648916504592) (lf 8707800052675719594040) (lf 10773348927599370608674)) (node (lf 1135012671898681516) (lf 8855220876281263800364) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 2056403) (lf 9372063014101892137072) (lf 2056403) (lf 2056403)) (node (lf 135805189939383) (lf 8781478918390379118604) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1417261) (lf 918841538581725238) (lf 134155988795496) (lf 1417261)) (node (lf 57729259987013) (lf 9297969756748374245422) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1130504672680280102) (lf 7047274535) (lf 7047274535)) (node (lf 140204511772862) (lf 96768030310436) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 4899086345) (lf 3293511) (lf 8560226081394077073430) (lf 4899086345)) (node (lf 11363464596172608782372) (lf 1080987063388209187) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027415695) (lf 9150666023434607001652) (lf 14027415695) (lf 14027415695)) (node (lf 9298240007368016167116) (lf 675621317093015560) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12080816274) (lf 3449251) (lf 118758396592166) (lf 12080816274)) (node (lf 8120705081) (lf 1008906378532012048) (lf 8120705081) (lf 8120705081)) (node (lf 135804250415315) (lf 8855355999663247949896) (lf 135804250415315) (lf 135804250415315)) (node (lf 2007157) (lf 6051171644292049518604) (lf 2007157) (lf 2007157))) (node (node (lf 56628540203047) (lf 1008913530458210348) (lf 8560226106682844512324) (lf 56628540203047)) (node (lf 17114325167) (lf 7527091331768779194412) (lf 17114325167) (lf 17114325167)) (node (lf 15101305041) (lf 1130538755527983112) (lf 15101305041) (lf 15101305041)) (node (lf 66527500640313) (lf 9076770938758344933388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103915728511117) (lf 900825483422752832) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729796874249) (lf 7896107279136445759534) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 138005085290612) (lf 15503777959) (lf 15503777959)) (node (lf 3293449) (lf 108863463522374) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 134152230961268) (lf 90119)) (node (lf 6936768500368374268044) (lf 963875879145439267) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 119310502125765) (lf 9371846805035894243374) (lf 119310502125765) (lf 119310502125765)) (node (lf 108807751488355205487820872) (lf 1130517868027969592) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1006739467) (lf 3260747) (lf 130851950936086) (lf 1006739467)) (node (lf 134702591025331) (lf 1117015860944044099) (lf 134702591025331) (lf 134702591025331)) (node (lf 13624729743) (lf 9372080995515052818484) (lf 13624729743) (lf 13624729743)) (node (lf 9298240007367613317292) (lf 882786899952435208) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 3691175955) (lf 3391869) (lf 891813893100847160) (lf 3691175955)) (node (lf 136902151184567) (lf 900825483422728208) (lf 136902151184567) (lf 136902151184567)) (node (lf 118211661586583) (lf 8855401035659521736776) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 738671712144752652) (lf 8121131109) (lf 8121131109))) (node (node (lf 12282355879) (lf 1135014320024813612) (lf 8560262135479863541828) (lf 12282355879)) (node (lf 1441187619047702584) (lf 9371765739143089799212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876647) (lf 1130511268005314572) (lf 876647) (lf 876647)) (node (lf 136905775554793) (lf 130851279847436) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 972886381096009798) (lf 7158066364012550996100)) (node (lf 97318524510375) (lf 1144021520621748288) (lf 97318524510375) (lf 97318524510375)) (node (lf 128107132035209) (lf 9150666020136072118318) (lf 128107132035209) (lf 128107132035209)) (node (lf 16712016101) (lf 1130538759554515012) (lf 16712016101) (lf 16712016101))) (node (node (lf 42334217707533) (lf 3359063) (lf 1098975077108449316) (lf 42334217707533)) (node (lf 9002857884217955877012) (lf 1144050655733727352) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750363153) (lf 8265060179407863906358) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194287) (lf 7969732104954111623176) (lf 16175194287) (lf 16175194287))) (node (node (lf 153935386165256) (lf 107214061027344) (lf 1071971072335528016) (lf 153935386165256)) (node (lf 1548467) (lf 1008918473160097808) (lf 1548467) (lf 1548467)) (node (lf 6510288969) (lf 9298122895628379537484) (lf 6510288969) (lf 6510288969)) (node (lf 1117027414004498612) (lf 7969669056758351577100) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 15637733513) (lf 1116999921649516590) (lf 8781623065464292442182) (lf 15637733513)) (node (lf 1663171) (lf 8855355984270085161004) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 138001058529336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1024123) (lf 9002749776382260445198) (lf 1024123) (lf 1024123)))) (node (node (node (lf 13221666949) (lf 3375413) (lf 15838904428) (lf 13221666949)) (node (lf 8781505959233624260750) (lf 963882481382768716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535388921925) (lf 8265006135112823734324) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722712141) (lf 1130533263338471512) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961448974183116652550) (lf 3514795) (lf 108862657576996) (lf 9961448974183116652550)) (node (lf 135802102669491) (lf 1116987273641295888) (lf 135802102669491) (lf 135802102669491)) (node (lf 132506252353741) (lf 9298276005921082507318) (lf 132506252353741) (lf 132506252353741)) (node (lf 1657386792662171728) (lf 7305793433487435923464) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 303139) (lf 123156241842192) (lf 8560172056890246201400) (lf 303139)) (node (lf 499765) (lf 1144046255204073488) (lf 499765) (lf 499765)) (node (lf 136354476007624) (lf 9372026971011221946454) (lf 136354476007624) (lf 136354476007624)) (node (lf 140204444672215) (lf 972874285931233292) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1044936280432214152) (lf 1116991674574110772) (lf 130855843250256) (lf 1044936280432214152)) (node (lf 98531217821732469624815622) (lf 9298276000423524368428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1130531059885998102) (lf 16443613413) (lf 16443613413)) (node (lf 1139548160517701820) (lf 127552879132686) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 7305739397988488773654) (lf 11208302727)) (node (lf 12282405043) (lf 1008923977362178134) (lf 12282405043) (lf 12282405043)) (node (lf 130306155323533) (lf 9298077846437966217268) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900154029) (lf 16846340214) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225023080250851336) (lf 3375473) (lf 7231952430489609371686) (lf 1225023080250851336)) (node (lf 9076653868811560468630) (lf 918833285130780688) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 9150548936441364922432) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 114358336749576) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15369347237) (lf 819749701120606252) (lf 8781695115361749106744) (lf 15369347237)) (node (lf 4228309039) (lf 7084360466799689891884) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 1130494775062216712) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957162926262) (lf 107761535320076) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11068532865973856059404) (lf 1080963977066709046) (lf 135255903092846) (lf 11068532865973856059404)) (node (lf 57730333745223) (lf 7896026214343152943150) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1130537658029604902) (lf 7986798631) (lf 7986798631)) (node (lf 3219847) (lf 1044925283436396580) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 936849887495585848) (lf 1204357)) (node (lf 8707709974640019669132) (lf 1008911880586788928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614601) (lf 9150503890549486485550) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860044872) (lf 1130534360702631992) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9597722763) (lf 3457357) (lf 6789149506826970382372) (lf 9597722763)) (node (lf 103916265447589) (lf 1135030264486920288) (lf 103916265447589) (lf 103916265447589)) (node (lf 114362766901390) (lf 8855301946572114755638) (lf 114362766901390) (lf 114362766901390)) (node (lf 69826572574767) (lf 1044916486538067976) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12282159251) (lf 3506557) (lf 12349472824) (lf 12282159251)) (node (lf 16711622837) (lf 1080969471201902608) (lf 16711622837) (lf 16711622837)) (node (lf 972895731106496662) (lf 9150593976835685220424) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7852564533) (lf 882786900220870668) (lf 7852564533) (lf 7852564533))) (node (node (lf 100617059360903) (lf 878300895061114926) (lf 8707908145663846449220) (lf 100617059360903)) (node (lf 12953575609) (lf 8855301941074556616748) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 9396248588) (lf 1990885) (lf 1990885)) (node (lf 136905775456441) (lf 936830095883632654) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 1044949472692207696) (lf 4630585349)) (node (lf 105015240155279) (lf 963880277192015939) (lf 105015240155279) (lf 105015240155279)) (node (lf 8560226109437932765320) (lf 9372062977818008420398) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175145161) (lf 1130531063107223622) (lf 16175145161) (lf 16175145161))) (node (node (lf 112711552835717) (lf 3539287) (lf 7969822192339821985828) (lf 112711552835717)) (node (lf 31339772698647) (lf 1144052854756982908) (lf 31339772698647) (lf 31339772698647)) (node (lf 12396644407632368042000) (lf 9371864823832450269238) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 17114718439) (lf 828759097586679816) (lf 17114718439) (lf 17114718439))) (node (node (lf 153937533927432) (lf 107214597963792) (lf 1044953872617767000) (lf 153937533927432)) (node (lf 1564843) (lf 1144026463994478608) (lf 1564843) (lf 1564843)) (node (lf 991321) (lf 9298167931624653324364) (lf 991321) (lf 991321)) (node (lf 66528440377431) (lf 792723703766220812) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 12416491657) (lf 1144021519413788718) (lf 134153707094086) (lf 12416491657)) (node (lf 6778626117) (lf 8265105209906579554348) (lf 6778626117) (lf 6778626117)) (node (lf 7047258181) (lf 138004548190316) (lf 7047258181) (lf 7047258181)) (node (lf 2056435) (lf 972874286065451022) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 6125057705276382412822) (lf 1006706695)) (node (lf 12953460911) (lf 1008918473160097859) (lf 12953460911) (lf 12953460911)) (node (lf 44535388872717) (lf 9371810779537410097204) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 16846094424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3228003) (lf 8781623046772594769956) (lf 11745222795)) (node (lf 135802102669463) (lf 864786790262095888) (lf 135802102669463) (lf 135802102669463)) (node (lf 712787) (lf 7896107289032050409536) (lf 712787) (lf 712787)) (node (lf 132507192107217) (lf 8707745983091911983112) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1351843) (lf 131954482479120) (lf 7674737348549831868472) (lf 1351843)) (node (lf 1024061) (lf 6641611587432091074604) (lf 1024061) (lf 1024061)) (node (lf 680011) (lf 9150666047623862812768) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 1107982274752593932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 7181033515) (lf 1144021519816441908) (lf 127557845188696) (lf 7181033515)) (node (lf 13490512007) (lf 7084360467899201519662) (lf 13490512007) (lf 13490512007)) (node (lf 16443547813) (lf 1130538756467507222) (lf 16443547813) (lf 16443547813)) (node (lf 14093884496544902529086) (lf 828744804740825110) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 101165136543766) (lf 13355835527)) (node (lf 16308953267) (lf 1117010363385823299) (lf 16308953267) (lf 16308953267)) (node (lf 8707854109071898132676) (lf 9150548929844295155764) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104396091597) (lf 7969624018563054534664) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14161191059) (lf 3539313) (lf 8781478932684030279718) (lf 14161191059)) (node (lf 66524279136309) (lf 1116991671687872528) (lf 66524279136309) (lf 66524279136309)) (node (lf 65426780905495) (lf 9150666030031676768320) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 9003056017858387312648) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517413499013) (lf 900814494413422636) (lf 134152767569976) (lf 99517413499013)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 1130512367248523272) (lf 1843297) (lf 1843297)) (node (lf 66528440393817) (lf 7969930265536739541004) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 97318390292621) (lf 1116992771199623222) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874309) (lf 7379562416274619760686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 138001864065092) (lf 15638257863) (lf 15638257863)) (node (lf 3416479) (lf 828753600833847334) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204359) (lf 3424537) (lf 1098979474081218616) (lf 1204359)) (node (lf 61026049810471) (lf 1116998271643877440) (lf 61026049810471) (lf 61026049810471)) (node (lf 119311039013061) (lf 8855401021365870575662) (lf 119311039013061) (lf 119311039013061)) (node (lf 16175145191) (lf 16845832248) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624500363) (lf 3211601) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 134702591025301) (lf 1135039055815114819) (lf 134702591025301) (lf 134702591025301)) (node (lf 1712209) (lf 7527172402059630149686) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 6051207670890045292552) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14429642887) (lf 3408255) (lf 1044942877501489220) (lf 14429642887)) (node (lf 499763) (lf 918844280247222288) (lf 499763) (lf 499763)) (node (lf 1777753) (lf 9298239987019668127816) (lf 1777753) (lf 1777753)) (node (lf 139104664576181) (lf 1044916486806503436) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416508069) (lf 878307492130979886) (lf 129755526299716) (lf 12416508069)) (node (lf 12953526449) (lf 7527172396562072010796) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 1130522263255973902) (lf 1990887) (lf 1990887)) (node (lf 136905641107641) (lf 6125057700878335901710) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 1044953870738718808) (lf 9463472261)) (node (lf 131403384971431) (lf 1080973872671359048) (lf 131403384971431) (lf 131403384971431)) (node (lf 1663051) (lf 7527091336166825705524) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1130538759688732742) (lf 16040960235) (lf 16040960235))) (node (node (lf 112161729912970) (lf 3490139) (lf 9002839860469435924516) (lf 112161729912970)) (node (lf 65424633258023) (lf 810742494416699408) (lf 65424633258023) (lf 65424633258023)) (node (lf 14027432137) (lf 9371909859828724056118) (lf 14027432137) (lf 14027432137)) (node (lf 9372026984762366017710) (lf 972874285662797832) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 19059408908) (lf 109962102112272) (lf 15570698344) (lf 19059408908)) (node (lf 2056363) (lf 1135024762163740688) (lf 2056363) (lf 2056363)) (node (lf 123709622509769) (lf 9372026965513663807564) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440148023) (lf 7969732107153134878732) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15637881009) (lf 900827139937992756) (lf 8781623070961850581072) (lf 15637881009)) (node (lf 1026932878649893058) (lf 9371909854331165917228) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693605) (lf 2056340) (lf 7315693605) (lf 7315693605)) (node (lf 1711436586065756220) (lf 7969876223440722624526) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 1543626759) (lf 3359035) (lf 8560027923010472411158) (lf 1543626759)) (node (lf 16174686381) (lf 1080976073842098252) (lf 16174686381) (lf 16174686381)) (node (lf 12248998395249496195084) (lf 8855337974269622157364) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110016824881924623630630988) (lf 1130534364192292972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 1171591) (lf 3211625) (lf 9076861023945032040484) (lf 1171591)) (node (lf 105015642742935) (lf 1008901980485435408) (lf 105015642742935) (lf 105015642742935)) (node (lf 16309182611) (lf 9298059838636526469184) (lf 16309182611) (lf 16309182611)) (node (lf 132507191877809) (lf 7674737322161552801800) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1351717) (lf 138549404860432) (lf 108863999754296) (lf 1351717)) (node (lf 12685058221) (lf 7527055302971760164908) (lf 12685058221) (lf 12685058221)) (node (lf 1810635) (lf 9372063005305799114848) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 7674674273965792755724) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745452171) (lf 900819985864613942) (lf 135254426697816) (lf 11745452171)) (node (lf 1646665) (lf 8264952088618760306734) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 1130531060825522212) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388927) (lf 1107967981638303766) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3162439) (lf 7969885235038023893014) (lf 1122313)) (node (lf 31339638579237) (lf 1144031964036055126) (lf 31339638579237) (lf 31339638579237)) (node (lf 8707854107422429315212) (lf 9150593965840568942644) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590573) (lf 7969633025762309292040) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 945853788350218387) (lf 3375481) (lf 7969885243834116915238) (lf 945853788350218387)) (node (lf 4362543157) (lf 900819985864507408) (lf 4362543157) (lf 4362543157)) (node (lf 103367511405016791359471638) (lf 9372062987713613070400) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16577880243) (lf 130851011411976) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113556504708) (lf 1008900880973791267) (lf 8560181070686570725444) (lf 8412526040113556504708)) (node (lf 1564855) (lf 9371756731943835041836) (lf 1564855) (lf 1564855)) (node (lf 193520556818512) (lf 1130533257969762312) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440164409) (lf 114358605185036) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 103915728511141) (lf 1144014371850010678) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259970569) (lf 9298023799943902789678) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 138004279984232) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 11141283878) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335435) (lf 3391773) (lf 972885281584382020) (lf 1335435)) (node (lf 11142328850567594852390) (lf 1135012667535679552) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119310502109321) (lf 8855446057362144362542) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803301) (lf 1130531062973005892) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3020005387) (lf 3391829) (lf 891809494249029668) (lf 3020005387)) (node (lf 6936804533563976614036) (lf 1144046259834699888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 62128917192781) (lf 9150485880549023481910) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 7674521149379438624776) (lf 16175194343) (lf 16175194343))) (node (node (lf 3825393673) (lf 3539327) (lf 1044943977013116998) (lf 3825393673)) (node (lf 516139) (lf 1117002666804314128) (lf 516139) (lf 516139)) (node (lf 729175) (lf 9372081006510169096264) (lf 729175) (lf 729175)) (node (lf 139104664461493) (lf 9933258764) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11879637129) (lf 1008901980485435427) (lf 7969930297422576746566) (lf 11879637129)) (node (lf 614467) (lf 9150485875051465343020) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 137999850569766) (lf 1925315) (lf 1925315)) (node (lf 1121531563521802424) (lf 7305649321597894688782) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 1062977065341255784) (lf 10000375941)) (node (lf 8781505959783715651750) (lf 1117002671837872200) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13758980235) (lf 9297978767246163886132) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 1130534362313244752) (lf 16040943787) (lf 16040943787))) (node (node (lf 25839664226315) (lf 3408225) (lf 8560172045895129923620) (lf 25839664226315)) (node (lf 93696104730989123407855638) (lf 918828887084204048) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16174948553) (lf 9371954895824997842998) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 7305739390291907379208) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1564815) (lf 112155286855696) (lf 16510222454) (lf 1564815)) (node (lf 4362575917) (lf 1135030259721961488) (lf 4362575917) (lf 4362575917)) (node (lf 123159866687688) (lf 8855446079352376918102) (lf 123159866687688) (lf 123159866687688)) (node (lf 140204444672243) (lf 6789149493632830849036) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1044936280432230564) (lf 1008905283517022260) (lf 9003056057440805912656) (lf 1044936280432230564)) (node (lf 1026932878448541828) (lf 9371954890327439704108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 1130511268676403222) (lf 15906709733) (lf 15906709733)) (node (lf 139104664527037) (lf 8560226076996030562318) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4764917767) (lf 3375425) (lf 7305658333195195957270) (lf 4764917767)) (node (lf 1466419) (lf 1144026466477916236) (lf 1466419) (lf 1466419)) (node (lf 130305886871749) (lf 7896125296833490157620) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873101) (lf 1130538762373087342) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 44531361898505) (lf 3178861) (lf 828759099599945766) (lf 44531361898505)) (node (lf 9076653869361651925158) (lf 1144009971319816208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 186922882973764) (lf 9150503900445091135552) (lf 186922882973764) (lf 186922882973764)) (node (lf 132506789224625) (lf 7969930263337716285448) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10773348923200854310916) (lf 139646432993296) (lf 9076734934150581715000) (lf 10773348923200854310916)) (node (lf 1564735) (lf 9150368781461153497132) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 9372081028500401651824) (lf 2056395) (lf 2056395)) (node (lf 9372063017957968363734) (lf 101164465455116) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 24741897609229) (lf 963870386754863158) (lf 135255500439656) (lf 24741897609229)) (node (lf 40136939708425) (lf 9371756733043346669614) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1130511269750145062) (lf 7986864231) (lf 7986864231)) (node (lf 140204511707326) (lf 828752501322219556) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 9740205138888510980100) (lf 3342663) (lf 114359276273686) (lf 9740205138888510980100)) (node (lf 11363716799950966136882) (lf 1080987066810892384) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16040730823) (lf 9298239976024551850036) (lf 16040730823) (lf 16040730823)) (node (lf 9298240007368016167084) (lf 738671711876317192) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 98966046916740) (lf 3539321) (lf 129753513033766) (lf 98966046916740)) (node (lf 106115288719541) (lf 1080963973643681808) (lf 106115288719541) (lf 106115288719541)) (node (lf 119311441748119) (lf 9150503904843137646664) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121131123) (lf 792711609138135052) (lf 8121131123) (lf 8121131123))) (node (node (lf 10847144912193109418018) (lf 1080958476085461027) (lf 8707800059272789360708) (lf 10847144912193109418018)) (node (lf 2089151) (lf 7896026213243641315372) (lf 2089151) (lf 2089151)) (node (lf 15101272273) (lf 16845438984) (lf 15101272273) (lf 15101272273)) (node (lf 13872496543863466033208) (lf 118756651761676) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 130304812916909) (lf 900827140743299136) (lf 130304812916909) (lf 130304812916909)) (node (lf 57730333745161) (lf 8265042160611307880494) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 138005219508342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 114361021661264) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 1441940) (lf 77978150488493595035746308)) (node (lf 8707709976289488486564) (lf 963875884313002048) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147973) (lf 7896125293534955274286) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196226605860044900) (lf 1130522266074546232) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5033271307) (lf 3293515) (lf 134150485868566) (lf 5033271307)) (node (lf 99517816152213) (lf 1117015865977405536) (lf 99517816152213) (lf 99517816152213)) (node (lf 16040681615) (lf 7379562420672666271798) (lf 16040681615) (lf 16040681615)) (node (lf 1957999) (lf 891794099207192584) (lf 1957999) (lf 1957999))) (node (node (lf 5838659591) (lf 3416479) (lf 936849889374634040) (lf 5838659591)) (node (lf 16711622839) (lf 918839882200645648) (lf 16711622839) (lf 16711622839)) (node (lf 135804116164759) (lf 9150548940839411433544) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528306044981) (lf 747678911399510028) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 15503581351) (lf 1144008871808172067) (lf 8707836088069808390212) (lf 15503581351)) (node (lf 175926223028284) (lf 7379562415175108132908) (lf 175926223028284) (lf 175926223028284)) (node (lf 106994141370981130044981282) (lf 1130517865075179532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 136905775554777) (lf 134149814779916) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 1089541) (lf 3178789) (lf 1044943975134068806) (lf 1089541)) (node (lf 97318524510351) (lf 918844280247222339) (lf 97318524510351) (lf 97318524510351)) (node (lf 128107668906121) (lf 9298239972726016966702) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638241481) (lf 16845930564) (lf 15638241481) (lf 15638241481))) (node (node (lf 3020005381) (lf 3408215) (lf 11812503588) (lf 3020005381)) (node (lf 9002857885867424645268) (lf 1144050653250650179) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 62127843385361) (lf 8855355989767643299894) (lf 62127843385361) (lf 62127843385361)) (node (lf 17114718443) (lf 90169080578056) (lf 17114718443) (lf 17114718443))) (node (node (lf 153937533648904) (lf 98966985670672) (lf 1098992670099800144) (lf 153937533648904)) (node (lf 1548459) (lf 1080976068271767568) (lf 1548459) (lf 1548459)) (node (lf 8120967257) (lf 9371909871923351961676) (lf 8120967257) (lf 8120967257)) (node (lf 1135041812513980596) (lf 9076473701182937939980) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416589989) (lf 1135002774548742190) (lf 118760544075846) (lf 12416589989)) (node (lf 1728707) (lf 9150503889449974857772) (lf 1728707) (lf 1728707)) (node (lf 1876069) (lf 138001863835716) (lf 1876069) (lf 1876069)) (node (lf 1040507) (lf 9076536752677232869390) (lf 1040507) (lf 1040507)))) (node (node (node (lf 13221798021) (lf 3391797) (lf 15973122158) (lf 13221798021)) (node (lf 11879702701) (lf 963882476215304259) (lf 11879702701) (lf 11879702701)) (node (lf 59928551710789) (lf 8855301945472603127860) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792478765) (lf 1130534362850115672) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1215997189231337482) (lf 3539297) (lf 114360215797796) (lf 1215997189231337482)) (node (lf 135802505339063) (lf 1135001672419213328) (lf 135802505339063) (lf 135802505339063)) (node (lf 132506252353737) (lf 9372062982216054931510) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662138960) (lf 7674728314962298044424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 319523) (lf 123151745310736) (lf 8707746009480191049784) (lf 319523)) (node (lf 8389107765) (lf 1135043453861691408) (lf 8389107765) (lf 8389107765)) (node (lf 778323) (lf 9298276023513268551766) (lf 778323) (lf 778323)) (node (lf 140204444672183) (lf 1044931879969292300) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1400875) (lf 1116991671687995444) (lf 135253889826896) (lf 1400875)) (node (lf 12027736550504384708614) (lf 9372062976718496792620) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906676933) (lf 1130533258909286422) (lf 15906676933) (lf 15906676933)) (node (lf 9335178535360133824700) (lf 129751902421006) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 7674674279463350894614) (lf 13355786375)) (node (lf 12148170899) (lf 1080981565829988419) (lf 12148170899) (lf 12148170899)) (node (lf 130306960629957) (lf 9371864822732938641460) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091621) (lf 666609719791681544) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1225023080250834952) (lf 3408241) (lf 7305739406784581795878) (lf 1225023080250834952)) (node (lf 1515577) (lf 963869282075574288) (lf 1515577) (lf 1515577)) (node (lf 65426915254343) (lf 9298122889031309770816) (lf 65426915254343) (lf 65426915254343)) (node (lf 1085498367650955440) (lf 8560262102494514708488) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12148056197) (lf 864785697394393132) (lf 127555697705016) (lf 12148056197)) (node (lf 8523341879) (lf 7379508371979579588652) (lf 8523341879) (lf 8523341879)) (node (lf 6510338135) (lf 138000521560072) (lf 6510338135) (lf 6510338135)) (node (lf 9372058511608756486326) (lf 7969885229540465754124) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 90673421238057828838834188) (lf 1080963973643788342) (lf 135256305746036) (lf 90673421238057828838834188)) (node (lf 48933166964745) (lf 8264961095818015064110) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1130538757541249062) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 1071946881200668708) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 972878684514615352) (lf 1335429)) (node (lf 8707709976289488437388) (lf 1008911876090257472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107668906183) (lf 9298077843139431333934) (lf 128107668906183) (lf 128107668906183)) (node (lf 13282196226605860028488) (lf 1130537659237564472) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11476770955) (lf 3490125) (lf 7231871364596804927524) (lf 11476770955)) (node (lf 103916265447573) (lf 1144037459110920259) (lf 103916265447573) (lf 103916265447573)) (node (lf 130855844003982) (lf 9150449851752004452406) (lf 130855844003982) (lf 130855844003982)) (node (lf 69826438324271) (lf 1062930885047582728) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642899) (lf 3539325) (lf 891820490170613828) (lf 14429642899)) (node (lf 16711688377) (lf 1116998268757737488) (lf 16711688377) (lf 16711688377)) (node (lf 1108004270019068054) (lf 9298167929425630068808) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 112434676557187077582389300) (lf 891794099475628044) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 127005875364007) (lf 819750800632234030) (lf 9003056050843736145988) (lf 127005875364007)) (node (lf 12953575601) (lf 9150449846254446313516) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 16845471756) (lf 1876163) (lf 1876163)) (node (lf 136905775325369) (lf 1044916486940721166) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 2483134469) (lf 3326245) (lf 1062963871201722448) (lf 2483134469)) (node (lf 131404458762415) (lf 963880284506996808) (lf 131404458762415) (lf 131404458762415)) (node (lf 8560262138234951729288) (lf 9372080992216517935150) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016073) (lf 1130533262130511942) (lf 16712016073) (lf 16712016073))) (node (node (lf 94567463469188) (lf 3359067) (lf 8560118002699601379364) (lf 94567463469188)) (node (lf 65424767508519) (lf 1144052852273938499) (lf 65424767508519) (lf 65424767508519)) (node (lf 12396716465226405969936) (lf 8265105215404137693238) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140203773452463) (lf 882802293115224072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 19059408908) (lf 105564055535632) (lf 1062968271127281752) (lf 19059408908)) (node (lf 2056383) (lf 1008923970718318608) (lf 2056383) (lf 2056383)) (node (lf 6510288969) (lf 9371954907919625748556) (lf 6510288969) (lf 6510288969)) (node (lf 66528440377399) (lf 6789140486433576091660) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 15637880997) (lf 819754099167117364) (lf 135253218738246) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 8855401020266358947884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 138004682408046) (lf 7047258149) (lf 7047258149)) (node (lf 2056427) (lf 11812323342) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1543577607) (lf 3359031) (lf 792723704437309462) (lf 1543577607)) (node (lf 16174686383) (lf 1008918479804039244) (lf 16174686383) (lf 16174686383)) (node (lf 59928820162573) (lf 7527172400960118521908) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930605) (lf 1130533264412213352) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171595) (lf 3309923) (lf 118758262374436) (lf 1171595)) (node (lf 100617327796375) (lf 900815587817930768) (lf 100617327796375) (lf 100617327796375)) (node (lf 679955) (lf 8265042170506912530496) (lf 679955) (lf 679955)) (node (lf 132507192107185) (lf 9002893888271801679880) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1368227) (lf 136350381572112) (lf 7969885253729721565240) (lf 1368227)) (node (lf 12953559221) (lf 6715398563727063498796) (lf 12953559221) (lf 12953559221)) (node (lf 1007699) (lf 9298240000213807661152) (lf 1007699) (lf 1007699)) (node (lf 140204310421719) (lf 11812306956) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745468587) (lf 864791194952532022) (lf 129756868477016) (lf 11745468587)) (node (lf 15503909063) (lf 7379508373079091216430) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 16845553686) (lf 15369543845) (lf 15369543845)) (node (lf 14093884496544902398014) (lf 936831195797913622) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 7674728322658879438870) (lf 11208417415)) (node (lf 16308920467) (lf 1117010368419266646) (lf 16308920467) (lf 16308920467)) (node (lf 8117504253868195217548) (lf 9298122882434240004148) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091565) (lf 76974940848136) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013723795) (lf 3277173) (lf 101166210285606) (lf 12013723795)) (node (lf 4362543159) (lf 1135006070465789968) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 9298239982621621616704) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 9076842994153359736840) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229502117) (lf 900827139401121836) (lf 135252279214136) (lf 125906229502117)) (node (lf 1581247) (lf 8855247897879028072492) (lf 1581247) (lf 1581247)) (node (lf 1585320401457315920) (lf 1130517864806744072) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440393785) (lf 8560226075896518934540) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 130304007577771) (lf 1116999922186387510) (lf 130304007577771) (lf 130304007577771)) (node (lf 44535120437257) (lf 7527136368864564609070) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 138001998282822) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 936839991890935846) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335431) (lf 3490073) (lf 12349243448) (lf 1335431)) (node (lf 34637770711055) (lf 1116998268757762112) (lf 34637770711055) (lf 34637770711055)) (node (lf 128107132035269) (lf 9150548926545760272430) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835915977) (lf 1130512371275055172) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 909820592747806859) (lf 3244369) (lf 91270471270436) (lf 909820592747806859)) (node (lf 103915996881045) (lf 1135039060579942512) (lf 103915996881045) (lf 103915996881045)) (node (lf 53331750395977) (lf 7896107283534492270646) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175194347) (lf 6124994647185017716744) (lf 16175194347) (lf 16175194347))) (node (node (lf 14429905047) (lf 3441023) (lf 13154779204) (lf 14429905047)) (node (lf 499755) (lf 963880277192015888) (lf 499755) (lf 499755)) (node (lf 6510288983) (lf 9372026963314640552008) (lf 6510288983) (lf 6510288983)) (node (lf 139104933028069) (lf 1062930885316018188) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11208532105) (lf 900827139535339566) (lf 130855037943876) (lf 11208532105)) (node (lf 869299194305118384) (lf 7896107278036934131756) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 16845488142) (lf 1892547) (lf 1892547)) (node (lf 136904835801273) (lf 792723703900438542) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 1062968269248233560) (lf 10000343173)) (node (lf 131403384971407) (lf 1080973874818842696) (lf 131403384971407) (lf 131403384971407)) (node (lf 12175328511995280900106) (lf 8264961099116549947444) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726091) (lf 16845946950) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 3539291) (lf 9076626836764408348708) (lf 918828891447050372)) (node (lf 65424633159703) (lf 819749693805658128) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101206733) (lf 8855446061760190873654) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 1044931879700856840) (lf 1974385) (lf 1974385))) (node (node (lf 19059408908) (lf 109955995164688) (lf 15839133804) (lf 19059408908)) (node (lf 1126004373065187498) (lf 1144031961552699408) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 136904298930391) (lf 9298276018015710412876) (lf 136904298930391) (lf 136904298930391)) (node (lf 69826975260759) (lf 8560027917512914272268) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15637815433) (lf 918833290969448500) (lf 9002983999846767853648) (lf 15637815433)) (node (lf 918844288368394372) (lf 8855446056262632734764) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 1130494776001740822) (lf 7852564549) (lf 7852564549)) (node (lf 1711436586065690684) (lf 107761669537806) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 8781388851895389683734) (lf 2617368583)) (node (lf 132504104607917) (lf 1117004868713644108) (lf 132504104607917) (lf 132504104607917)) (node (lf 12249124497688531386380) (lf 9150485879449511854132) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 110016382146554406048989228) (lf 1130537662727225452) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1433743) (lf 3228009) (lf 129753378816036) (lf 1433743)) (node (lf 135802505322663) (lf 1080959575597105168) (lf 135802505322663) (lf 135802505322663)) (node (lf 1089988771729391762) (lf 9371846814931498893376) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 132507057856721) (lf 7969885227341442498568) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 29140078338053) (lf 138546787147792) (lf 7969930289725995352120) (lf 29140078338053)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 2056413) (lf 9372081019704308629600) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 8560117989505461846028) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15772016811) (lf 900827140072210486) (lf 129757942218856) (lf 15772016811)) (node (lf 44535120453701) (lf 8855247898978539700270) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 16845668388) (lf 7986815079) (lf 7986815079)) (node (lf 140204511772910) (lf 10067542038) (lf 140204511772910) (lf 140204511772910)))) (node (node (node (lf 1140924423) (lf 3211591) (lf 8781541974282720559126) (lf 1140924423)) (node (lf 64324987412517) (lf 1144031961552699459) (lf 64324987412517) (lf 64324987412517)) (node (lf 8707854109071898083468) (lf 9298167918430513791028) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307497500845) (lf 8559928836122088685576) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 98966046916740) (lf 3408249) (lf 108862791794726) (lf 98966046916740)) (node (lf 66524816023605) (lf 918834384642424848) (lf 66524816023605) (lf 66524816023605)) (node (lf 103367511432038939215052822) (lf 9372081002112122585152) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16309182643) (lf 134149546344456) (lf 16309182643) (lf 16309182643))) (node (node (lf 1368103) (lf 1008900885470511148) (lf 108864805060676) (lf 1368103)) (node (lf 17114325175) (lf 7084369473998944649260) (lf 17114325175) (lf 17114325175)) (node (lf 193520556769360) (lf 1130534357481406472) (lf 193520556769360) (lf 193520556769360)) (node (lf 66528306077785) (lf 8560262104693537964044) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 97318390243469) (lf 1144021519950659638) (lf 97318390243469) (lf 97318390243469)) (node (lf 57730333810761) (lf 9371810776238875213870) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 138004548419692) (lf 16577781959) (lf 16577781959)) (node (lf 3178761) (lf 101166882127928) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597579) (lf 3440925) (lf 1044942875622441028) (lf 1597579)) (node (lf 11142328842320922066958) (lf 1135014321366990912) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 128106595131529) (lf 9150593962542034059310) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789388489) (lf 1130533261996294212) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140957189) (lf 3424597) (lf 972874287541846052) (lf 1140957189)) (node (lf 9002857885867424759972) (lf 1135043456478969976) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53331750395921) (lf 9298059833138968330294) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192058031) (lf 8559964864919107715080) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5972877321) (lf 94568939094032) (lf 13288996934) (lf 5972877321)) (node (lf 417835) (lf 1135017065582231568) (lf 417835) (lf 417835)) (node (lf 6510288983) (lf 8265105227498765598796) (lf 6510288983) (lf 6510288983)) (node (lf 1135043461982863588) (lf 792716007184711692) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15637815463) (lf 1008901980485607470) (lf 8560226107782356140102) (lf 15637815463)) (node (lf 680003) (lf 9371846803936382615596) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 11812372603) (lf 1925283) (lf 1925283)) (node (lf 9187586568371679461560) (lf 7969732108252646506510) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11074117765) (lf 3359023) (lf 1071984264596013160) (lf 11074117765)) (node (lf 8781442908838841073806) (lf 1135017065582231619) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1925323) (lf 7379562419573154644020) (lf 1925323) (lf 1925323)) (node (lf 15772246187) (lf 1130537660848177232) (lf 15772246187) (lf 15772246187))) (node (node (lf 25839664226311) (lf 3440993) (lf 107763145932836) (lf 25839664226311)) (node (lf 93696104703966975552176150) (lf 963864884028997648) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16175079633) (lf 9150666024534118629430) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 7674674271766769500168) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12751913102) (lf 112163272884240) (lf 7305793459875714990136) (lf 12751913102)) (node (lf 532541) (lf 1144037459110920208) (lf 532541) (lf 532541)) (node (lf 136354476007638) (lf 9298167937122211463254) (lf 136354476007638) (lf 136354476007638)) (node (lf 136905775538391) (lf 91268860657676) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1044931881714614408) (lf 1008905279020490804) (lf 9076843033735778336848) (lf 1044931881714614408)) (node (lf 1630279) (lf 9150666019036560490540) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1130512368188047382) (lf 16443580645) (lf 16443580645)) (node (lf 1139548161054703836) (lf 114358739402766) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4765048839) (lf 3408193) (lf 8781397859094644441110) (lf 4765048839)) (node (lf 3691421747) (lf 1144026463994478659) (lf 3691421747) (lf 3691421747)) (node (lf 112713566560397) (lf 8265060178308352278580) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057873069) (lf 16846274670) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 44531361882121) (lf 3244397) (lf 882802295128490022) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 819754091852234768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 186924762071122) (lf 9298077853035035983936) (lf 186924762071122) (lf 186924762071122)) (node (lf 1085498367919587536) (lf 8560226073697495678984) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10773348927598900822020) (lf 139651063988240) (lf 114361557975096) (lf 10773348927598900822020)) (node (lf 4362592311) (lf 9297942734051098345516) (lf 4362592311) (lf 4362592311)) (node (lf 137453719142602) (lf 9372081032898448162936) (lf 137453719142602) (lf 137453719142602)) (node (lf 9372063017957968363702) (lf 7674728317161321299980) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 59926403915789) (lf 963877534855512118) (lf 130857722298476) (lf 59926403915789)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 1130512369261789222) (lf 7449927751) (lf 7449927751)) (node (lf 1148555360443678910) (lf 882795696850763812) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 13490004103) (lf 3424585) (lf 118757322850326) (lf 13490004103)) (node (lf 11363716799950966136868) (lf 1080987063388209219) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14027382927) (lf 9372026952319524274228) (lf 14027382927) (lf 14027382927)) (node (lf 8855504637150434525356) (lf 747678911131074568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 98966046916740) (lf 3187075) (lf 134151559610406) (lf 98966046916740)) (node (lf 12416639157) (lf 1116992771199516688) (lf 12416639157) (lf 12416639157)) (node (lf 135804250415303) (lf 9298077857433082495048) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306159669) (lf 7969633027961332547596) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10847144907794593103878) (lf 1080971124496269356) (lf 9002947964452679057476) (lf 10847144907794593103878)) (node (lf 1581121) (lf 8264961094718503436332) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 81373256704012) (lf 123709823844560) (lf 123709823844560)) (node (lf 113643491687329514818043960) (lf 8707908114877520871436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 130304007577741) (lf 918839888039215168) (lf 130304007577741) (lf 130304007577741)) (node (lf 99135754527527676485877828) (lf 8855337970971087274030) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 2056368) (lf 1908841) (lf 1908841)) (node (lf 3358987) (lf 118759068172376) (lf 3358987) (lf 3358987)))))) (node (node (node (node (node (lf 1106053) (lf 3457297) (lf 882806691967041592) (lf 1106053)) (node (lf 8707655931444491223180) (lf 963875879145463872) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 110514274869385) (lf 8265060175009817395246) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282160193960349040712) (lf 1130531062167699512) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 5033287691) (lf 3391821) (lf 135249997512726) (lf 5033287691)) (node (lf 134702322573477) (lf 1135030259721961507) (lf 134702322573477) (lf 134702322573477)) (node (lf 16040648847) (lf 7527136373262611120182) (lf 16040648847) (lf 16040648847)) (node (lf 62129856929839) (lf 936830095480979464) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5838921751) (lf 3441021) (lf 972878686393663544) (lf 5838921751)) (node (lf 12953526453) (lf 963875879145439248) (lf 12953526453) (lf 12953526453)) (node (lf 135804116066455) (lf 9298122893429356281928) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131061) (lf 96766956503052) (lf 8121131061) (lf 8121131061))) (node (node (lf 12282290311) (lf 1144008874291871788) (lf 9002983993249698086980) (lf 12282290311)) (node (lf 175926223028280) (lf 7527136367765052981292) (lf 175926223028280) (lf 175926223028280)) (node (lf 1892581) (lf 1130533258238197772) (lf 1892581) (lf 1892581)) (node (lf 136905775554745) (lf 135249326424076) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 872488965) (lf 3195173) (lf 13288767558) (lf 872488965)) (node (lf 105015240155303) (lf 918844288233209928) (lf 105015240155303) (lf 105015240155303)) (node (lf 8560262142083443769540) (lf 9372026949020989390894) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1130517868967493702) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167751181) (lf 3424599) (lf 7231952429390097743908) (lf 5167751181)) (node (lf 1499191) (lf 1144050657881211000) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 9150503894947532996662) (lf 62128917192721) (lf 62128917192721)) (node (lf 140203773485231) (lf 7305658325498614562824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 153937533927446) (lf 100066497314832) (lf 1107999869354557520) (lf 153937533927446)) (node (lf 2056381) (lf 1117004865827602448) (lf 2056381) (lf 2056381)) (node (lf 794713) (lf 8855446073854818779212) (lf 794713) (lf 794713)) (node (lf 1135043461982748852) (lf 82472767504396) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 11879620745) (lf 1135014320159031342) (lf 127556637229126) (lf 11879620745)) (node (lf 1613893) (lf 9298077842039919706156) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 138001998053446) (lf 7315726437) (lf 7315726437)) (node (lf 2072827) (lf 90169483231246) (lf 2072827) (lf 2072827)))) (node (node (node (lf 7231862348606289805445) (lf 3424565) (lf 16375775348) (lf 7231862348606289805445)) (node (lf 106114751783085) (lf 963882483530252364) (lf 106114751783085) (lf 106114751783085)) (node (lf 42336231399437) (lf 9150449850652492824628) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722662989) (lf 1130537661385048152) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 1215997189231337478) (lf 3162467) (lf 8560262117887677497380) (lf 1215997189231337478)) (node (lf 101717107859607) (lf 1144008871808172048) (lf 101717107859607) (lf 101717107859607)) (node (lf 1080987069898653896) (lf 9372080996614564446262) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1657386792527921232) (lf 7969876220142187741192) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 352291) (lf 123158389325840) (lf 8781532985775163473976) (lf 352291)) (node (lf 499757) (lf 1144050653250650128) (lf 499757) (lf 499757)) (node (lf 778315) (lf 9372062999808240975958) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 1071953477733564428) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 3154485291) (lf 1135006073083625524) (lf 8707908156658962727000) (lf 3154485291)) (node (lf 14430052551) (lf 9372080991117006307372) (lf 14430052551) (lf 14430052551)) (node (lf 15906676901) (lf 1130534358420930582) (lf 15906676901) (lf 15906676901)) (node (lf 2089087) (lf 135249460641806) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 8560117995003019984918) (lf 10134610055)) (node (lf 16308936883) (lf 1080981571400237142) (lf 16308936883) (lf 16308936883)) (node (lf 121509793800333) (lf 8265105214304626065460) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057823949) (lf 6124949611188743929864) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10134659219) (lf 3457393) (lf 7674674288259443916838) (lf 10134659219)) (node (lf 35737953558581) (lf 1008905279020367888) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 9371909865326282195008) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085497268139327664) (lf 118756383326216) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15369412773) (lf 864785690951942188) (lf 9076870042139403075640) (lf 15369412773)) (node (lf 8523341871) (lf 7527082324569524437036) (lf 8523341871) (lf 8523341871)) (node (lf 8523620447) (lf 1130504670667014152) (lf 8523620447) (lf 8523620447)) (node (lf 2039929) (lf 9076689873965052117004) (lf 2039929) (lf 2039929))) (node (node (lf 11068532865973856010252) (lf 1080971125167358006) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 9150404811357684154414) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 16845684774) (lf 16040927463) (lf 16040927463)) (node (lf 3326211) (lf 11007066148) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3375385) (lf 1044936278552674360) (lf 1597573)) (node (lf 1433647) (lf 1080969474624847936) (lf 1433647) (lf 1433647)) (node (lf 119310502125705) (lf 9371864819434403758126) (lf 119310502125705) (lf 119310502125705)) (node (lf 136905372803303) (lf 1130538758749208632) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476787339) (lf 3539277) (lf 7305658340891777351716) (lf 11476787339)) (node (lf 134702859493557) (lf 1117024659922944112) (lf 134702859493557) (lf 134702859493557)) (node (lf 130855843971214) (lf 9298023804341949300790) (lf 130855843971214) (lf 130855843971214)) (node (lf 69826438291503) (lf 1107966881321369608) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 118209782145171) (lf 3359103) (lf 936856486444400708) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 1135012667535654928) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1108004270018969750) (lf 9371954905720602493000) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 139104933028083) (lf 936830095749414924) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8486322024707295297670) (lf 878301994572759086) (lf 9076843027138708570180) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 9298023798844391161900) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 138000521609230) (lf 1876131) (lf 1876131)) (node (lf 136905641238745) (lf 6051207674188580175886) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4630618117) (lf 3162407) (lf 1098992668220751952) (lf 4630618117)) (node (lf 131403519221903) (lf 1008916274136809539) (lf 131403519221903) (lf 131403519221903)) (node (lf 8560262142083443769480) (lf 7084369478396991160372) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 1130534361642156102) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112159649513604) (lf 3391835) (lf 8707691955289546227748) (lf 112159649513604)) (node (lf 65424767508503) (lf 1144052856904466556) (lf 65424767508503) (lf 65424767508503)) (node (lf 12396716473473078722576) (lf 8855401025763917086774) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16040911023) (lf 891809492369981448) (lf 16040911023) (lf 16040911023))) (node (node (lf 2326540) (lf 105557613084688) (lf 1108004267401068632) (lf 2326540)) (node (lf 1466539) (lf 1080981565829988368) (lf 1466539) (lf 1466539)) (node (lf 8120967257) (lf 9150666036628746534988) (lf 8120967257) (lf 8120967257)) (node (lf 69827109511255) (lf 7231862344203410636812) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 15637717129) (lf 864790095440904244) (lf 8560262142076933308496) (lf 15637717129)) (node (lf 125907840344261) (lf 9150548925446248644652) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 138005085061236) (lf 7852630117) (lf 7852630117)) (node (lf 2072701) (lf 8560117990604973473806) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3408183) (lf 6789140491931134230550) (lf 2617319431)) (node (lf 132504104607919) (lf 1080976071694614604) (lf 132504104607919) (lf 132504104607919)) (node (lf 59928551661581) (lf 7896107282434980642868) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129722466349) (lf 1130538761970434152) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222795) (lf 3342691) (lf 8781695104366632828964) (lf 11745222795)) (node (lf 135801968418983) (lf 918829986595848208) (lf 135801968418983) (lf 135801968418983)) (node (lf 16309215443) (lf 8855337980866691924032) (lf 16309215443) (lf 16309215443)) (node (lf 132507192074449) (lf 9076680864566774104072) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1400995) (lf 136347495456784) (lf 8560181064089500958776) (lf 1400995)) (node (lf 12953559213) (lf 7084333445201925619756) (lf 12953559213) (lf 12953559213)) (node (lf 1558312547588390986) (lf 9372026976508780085344) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140204310421687) (lf 7231952416195958210572) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11611234443) (lf 864791188510081078) (lf 130856380121176) (lf 11611234443)) (node (lf 14430036103) (lf 7527082325669036064814) (lf 14430036103) (lf 14430036103)) (node (lf 9003074085041038983332) (lf 1130504672546062372) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14093884496544365527102) (lf 972859992816943126) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 8560172038198548529174) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 1135024764781297750) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8707800064226900869260) (lf 9371909858729212428340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057627309) (lf 792711608869699592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161207443) (lf 3252619) (lf 7674728331454972461094) (lf 14161207443)) (node (lf 66524816023607) (lf 1144013269854748688) (lf 66524816023607) (lf 66524816023607)) (node (lf 103366625961301253300994070) (lf 9372026958916594040896) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 127552476479496) (lf 16443662515) (lf 16443662515))) (node (node (lf 125905692565637) (lf 918828892922937388) (lf 7674737355146901635140) (lf 125905692565637)) (node (lf 17114341567) (lf 9150395803058917769260) (lf 17114341567) (lf 17114341567)) (node (lf 1585320401457315920) (lf 1130522262853320712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 66528440295513) (lf 8707800028486463782924) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 130303739125925) (lf 1135007172595253302) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 7896071250339426730030) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 138002669371472) (lf 16577847527) (lf 16577847527)) (node (lf 3482023) (lf 972868788909965350) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 891820488291565636) (lf 1597575)) (node (lf 61026049777679) (lf 1116999922857476160) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 9298122879135705120814) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016103) (lf 1130517868833275972) (lf 16712016103) (lf 16712016103))) (node (node (lf 1155085) (lf 3293521) (lf 828759099465728036) (lf 1155085)) (node (lf 134702859460757) (lf 1144046257687216240) (lf 134702859460757) (lf 134702859460757)) (node (lf 62127843418185) (lf 8265042165009354391606) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192090799) (lf 7231799291609604079624) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 118209782145159) (lf 3473791) (lf 936857585956028486) (lf 118209782145159)) (node (lf 1007677) (lf 1008916274136809488) (lf 1007677) (lf 1007677)) (node (lf 5973401673) (lf 9298276015816687157320) (lf 5973401673) (lf 5973401673)) (node (lf 139104933028021) (lf 1098959682335047692) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 15637733541) (lf 918829992434565166) (lf 134153572876356) (lf 15637733541)) (node (lf 565315) (lf 8265042159511796252716) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 137998776827926) (lf 1892515) (lf 1892515)) (node (lf 1121531563521933528) (lf 6789140487533087719438) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 11074084997) (lf 3326247) (lf 1108004265522020440) (lf 11074084997)) (node (lf 131403384938639) (lf 1117002669690388552) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679563) (lf 8855256909476329340980) (lf 1679563) (lf 1679563)) (node (lf 15906726059) (lf 1130531063778312272) (lf 15906726059) (lf 15906726059))) (node (node (lf 112161729912964) (lf 3318163) (lf 101166076067876) (lf 112161729912964)) (node (lf 93694038668630720082395158) (lf 864785690750451728) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16174948557) (lf 9150593966940080570422) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 11812274184) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1237135) (lf 109964249595920) (lf 15973351534) (lf 1237135)) (node (lf 1548349) (lf 1080987063388209168) (lf 1548349) (lf 1548349)) (node (lf 136903762043081) (lf 9372062994310682837068) (lf 136903762043081) (lf 136903762043081)) (node (lf 69826975031351) (lf 8781388846397831544844) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15637880969) (lf 918841538447507508) (lf 118761215164496) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 9150593961442522431532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 138000521674774) (lf 7852564517) (lf 7852564517)) (node (lf 14020088513050675347516) (lf 7969885230639977381902) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 90170020102166) (lf 4764852231)) (node (lf 16174817457) (lf 1117004870861127756) (lf 16174817457) (lf 16174817457)) (node (lf 12249124496039062568972) (lf 9298059832039456702516) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824868412175078228012) (lf 16846258284) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 9346855575561) (lf 3309929) (lf 134151425392676) (lf 9346855575561)) (node (lf 135801968320663) (lf 1116988373152940048) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852466245) (lf 7896125303430559924288) (lf 7852466245) (lf 7852466245)) (node (lf 132507057856689) (lf 8560181037701221892104) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10773132750418740527108) (lf 138551552344080) (lf 8560226100085774745656) (lf 10773132750418740527108)) (node (lf 16980091053) (lf 8264925065921484406828) (lf 16980091053) (lf 16980091053)) (node (lf 1728715) (lf 9298276037806919712880) (lf 1728715) (lf 1728715)) (node (lf 140204310192311) (lf 8707691942095406694412) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8633859947400709554314) (lf 918834390481076278) (lf 130857453863016) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 9150395804158429397038) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 138000521805862) (lf 7047274567) (lf 7047274567)) (node (lf 1148555360443678910) (lf 747687708029403172) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1140924421) (lf 3227975) (lf 108861718052886) (lf 1140924421)) (node (lf 64325255864357) (lf 1144031966183538774) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027415751) (lf 9371954894725486215220) (lf 14027415751) (lf 14027415751)) (node (lf 139104127393965) (lf 78074452492296) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10000416900) (lf 3424633) (lf 8781623047872106397734) (lf 10000416900)) (node (lf 8120639541) (lf 963870381587218448) (lf 8120639541) (lf 8120639541)) (node (lf 119311441748167) (lf 7896125307828606435400) (lf 119311441748167) (lf 119311441748167)) (node (lf 9224480056519836713138) (lf 135249057988616) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724199943) (lf 1008900880973979692) (lf 7969930296323065118788) (lf 30239724199943)) (node (lf 1564847) (lf 7379517379178834346028) (lf 1564847) (lf 1564847)) (node (lf 15101305049) (lf 1130537656016338952) (lf 15101305049) (lf 15101305049)) (node (lf 66528306077753) (lf 8707836057283482812428) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 130304007577765) (lf 900825489529700416) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933703852041) (lf 7527172397661583638574) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 138004682637422) (lf 16577781927) (lf 16577781927)) (node (lf 3211529) (lf 107763951894596) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1335443) (lf 3473693) (lf 13154549828) (lf 1335443)) (node (lf 11142328850567594852366) (lf 1144019869408149568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107668971721) (lf 9298167915131978907694) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145189) (lf 1130534361507938372) (lf 16175145189) (lf 16175145189))) (node (node (lf 3020038157) (lf 3473749) (lf 1044931881579905060) (lf 3020038157)) (node (lf 9002857885867424759956) (lf 1135043453861691459) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 62127843418129) (lf 9371846809433940754486) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 82472499068936) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155863) (lf 107213926793232) (lf 972891880533196880) (lf 5973155863)) (node (lf 11585104751533025017898) (lf 1144024264971190288) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 5973401673) (lf 8855401037858544992332) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618513076) (lf 6789077436038792790028) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416508041) (lf 1008913530592428078) (lf 114362497499206) (lf 12416508041)) (node (lf 1614019) (lf 7896125292435443646508) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 16845766804) (lf 1990851) (lf 1990851)) (node (lf 1121531562716496056) (lf 8560027918612425900046) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 13221601413) (lf 3408175) (lf 1099005862360285288) (lf 13221601413)) (node (lf 8781505959783715651726) (lf 1135017070347386952) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663115) (lf 7527136372163099492404) (lf 1663115) (lf 1663115)) (node (lf 9224444023324234301610) (lf 16846028880) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3473761) (lf 7969885242734605287460) (lf 9961448974183116652550)) (node (lf 93696104730989123407757334) (lf 1008900880973791248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123709085556937) (lf 9298239977124063477814) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171752) (lf 8560117987306438590472) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1843393) (lf 117653516083216) (lf 7674728341350577111096) (lf 1843393)) (node (lf 8389140541) (lf 1117024657037197328) (lf 8389140541) (lf 8389140541)) (node (lf 136354006221000) (lf 9150666042126304673878) (lf 136354006221000) (lf 136354006221000)) (node (lf 136905775538359) (lf 828759097855115276) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1044936279761125512) (lf 1008913530995081268) (lf 127557308317776) (lf 1044936279761125512)) (node (lf 12027736550504451858498) (lf 9298239971626505338924) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638241477) (lf 1130517865746268182) (lf 15638241477) (lf 15638241477)) (node (lf 1139548161054703804) (lf 8560262105793049591822) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9597689991) (lf 3440961) (lf 91269531746326) (lf 9597689991)) (node (lf 3557187603) (lf 1144026468625399884) (lf 3557187603) (lf 3557187603)) (node (lf 130306155323589) (lf 8855355988668131672116) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127639757) (lf 1130538762775740532) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1224988445433233416) (lf 3244399) (lf 936845490657034278) (lf 1224988445433233416)) (node (lf 9076626847213796245654) (lf 864790088797028368) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 186924762021956) (lf 9371864829330008408128) (lf 186924762021956) (lf 186924762021956)) (node (lf 1085498367919587504) (lf 9002947931467330224136) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12148121765) (lf 878297596391964716) (lf 8560262128882793775160) (lf 12148121765)) (node (lf 4362592303) (lf 9371729710346070769708) (lf 4362592303) (lf 4362592303)) (node (lf 15101305037) (lf 137998642511880) (lf 15101305037) (lf 15101305037)) (node (lf 9372063017957968232630) (lf 7969876222341210996748) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11068316684945203691532) (lf 1008906383028650038) (lf 134156257230956) (lf 11068316684945203691532)) (node (lf 57729796874311) (lf 7379517380278345973806) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1130522264866586662) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 891802896105521188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13490004101) (lf 3457353) (lf 127553416003606) (lf 13490004101)) (node (lf 101716973740197) (lf 1080987068958376032) (lf 101716973740197) (lf 101716973740197)) (node (lf 16040730767) (lf 9298276004821570879540) (lf 16040730767) (lf 16040730767)) (node (lf 9298240007368015970476) (lf 96766956470280) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 12080816260) (lf 3219847) (lf 135251071254566) (lf 12080816260)) (node (lf 136901614297269) (lf 1135007169977434128) (lf 136901614297269) (lf 136901614297269)) (node (lf 119311441649815) (lf 9371864833728054919240) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 78074720927756) (lf 8389599349) (lf 8389599349))) (node (node (lf 10847144912192639614982) (lf 1116987276527599660) (lf 9076734940747651481668) (lf 10847144912192639614982)) (node (lf 1441187619047702584) (lf 8855256905078282829868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 828739305504964620) (lf 843877) (lf 843877)) (node (lf 13872496543862660726840) (lf 127552744914956) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 130304812884133) (lf 918839882200670272) (lf 130304812884133) (lf 130304812884133)) (node (lf 99135164195684672269221896) (lf 9150485876150976970798) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642341) (lf 1130511270958104632) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162383) (lf 127555161194600) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p40395 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23fc4648584a59f19e433e87bb259d4dd643a9300a6e700ec04681eb01594d9e2df9366a6e3051402793038bc64c0a9b7c4e3054e04629b3c39f26cd4bd697a886aa6db05142f182b502fd4d9e0219366a6d705142f2817ea6d3241445d856ea6cf10641dc5365854e138c3b0536390f24d540be536190b221ec980535f80764b229aec3990bc213941e15211800e005c908535b8bb20aac3bc82a525e64d3a0fcc1f903d60cd29acd25f10e94d5e003801301ed4d5645b8834a6a71664359535183fa11a4058534f8b4e18229a6d3470c114d2e304934987824d1e96b88d0a5cf0e8420392e6a68b1bac2e485a2a68717249745341873e484299fc03b260d4cf615a82a4a677178427583c28ff322dc3fc42e18bea01941e842df85be0ca417042a5828a0a9299cc1190016020299bc145055a05fc979860a817f02fc99ac833100723bc40153338b3e164c998c4ff07a10a962ec805902fd0a86152832305414cbe1e38508a65b1a7c3ea526f86f249ba7a2cf4518920d245b14f45867e0ce419d8b708e4f10dc24547219e8a3d0435d8f468d071c9c2c587208cff1a0c2c4867ea6570c9c19087daa6531e8c05192c10ca2078c484883991d220e2993c5d70c114c962e68172a647022c0565321858a0b0c19a418f86e60ddc0c7531f86e20b6298ec5870b121aca8d9d1b3235e1adc8d85207843e1e9490348d990b2236298dc28901e9056e0a1802d03ba056a98cc0e701f54c5e31986808ec7022c058475f8ebe164c3b15315829a4c4e2fb818ea5770dac95d5311873e157c1dd530f85762454428c8f910a14c361cf85cd07754c2e102820d039e02ba984c75d0eb60b5c2855307811602ba982c14f039e008a977c05125dd4c0e156817ea60317941e0c399078123b61cc805d0785238647088eca5ff098c19a52fd808603da97dc14d0be6168a97cc0ef09f6135297bc7070dfe2bb2413c07b104e4bd647f87f6a5e748344684897916e225a978d2d711214bbe1cc83c100f621cc47e87f4921f243c4888898a5db073411c52eb89b2241c44ec8f91139480e3d19202a5d30e7c20d92e780720ee2972c5a30f561bc42ae52e3883218ba970c2f105f2321296fc005104a23f43ef490386be0e023f5c9030fd622ec2b848f7920e1dec3f6c7ed11ed0eb61cb83aca5bb00b40188f0aa5b70e641df52d9904a4b5e47e8872a5ab050c0ad52d380c202023d8c7a30f614b363d592cca5a30e5c2d583eb07594b3e0f68334a59b1bb42ae52cb8b560fbc30452c981ce03da05bc37b0fb502ce0598009016d4b1e3d487570fb14b161b792aea53b0d7c94e52c38f4a1cbc3e452c1869219443da52bf8ae60e1495ec8c11186218a3e1c7a906de1f642f783510ac21f0c31980fea5770734123823ea573192c90152b78f520dbc3ed52b58ac61f0a959c43d0f5a1a943ed832b0c7d03fe3d387c10f861bac2e185a281f303e400580fea563010c1da47e389a211f428547e1800a1f8c3f052af8f521cec3ec52ad8ae61f3c955d1fd1171204e47c8812a5530de43eb52a78b7e0eca952c5ad02b54a1e1d09286a54713f41e852a184d60cd294fc26305b54a7619f8384a5370d541ab8172a53323f4468529781ce046294ac39f077612cc1dc52938b8a11941dd529188ee140c2ae528fa516234a946c5cd008a0eda437c8b710dd4a2e47f8826a5131bac3b0528789fe10241e8528581d20cd2416c0e700820a6407d47e98fd220b2113c22704460cd2941c55f086e12d4236527f88fa49fa940c5c70cf949fe23d823e8fbb1ea40c785f30bee1f7293ec14d031d49ee0e68245047d49e6358927781aa08fa93ac5990e3d49ce06a81cd047d49c692d8572a4df1ea435887daa4db05342fc818ea4d7157c25f846ca4d30d3c1ca48dd91de2372933c6eb0e39212e4258d4d0cde2ee2425c66b0cee2ed23f9c7f3109549962b0926386aa49863d387c2a4bf23fc43548a39222228a92ec81b1175496e8ff88ba9153230c45448a78fda229a92cc24b0729495e43788b7105549561a79236a4a7211c47c881c8faf1ea43eb52518c12493e43588ff11a549361b0836717d5492e319867a91cf239c3615249908e23e44835247839a08ea922c5e90c5d490e0e6867502c60812920c5870eb948fe3f8890aa47b025c3209236a47717bc3ae48e7921e244447147ef8fde239a90ec347243948b61a1922ca473053c0a88334a46f07341045235905e23f4434523388761572918c325047548be3d383570cee1f123d9c7a30f6548b63d187010f65484e1ae9212a457217440dc905103548a690b8380a44f057c1a98202908b2414422522587460e942ae52238a32132c26e5221899613c2900d2010d8d487e32681e2a43b19343da521b84c648660e683530669485e8ff885ca42b0d7c1ae8bdea427097415d52118b920ee2907c825241b23f4417520b92360e04432c7f310c9481e90387cea413087c903c917108323a4420483d922220f2902c165037d480e36187b5240323948ffc905120547f6488890ea3f70d4c10248c78b0a234447e88c6a3f30e148fbc90f1222216a8fac35f23e70cf41c2809f10c604cc3f8c7f1104147c604f813323df03848f6c81b120a20121c4c389174a02845614389813e029c593438787120c441c351eb867a04c28f4c2ed06ba0e1a8f3c43d0911) (ReplayFast.packedGroup 6 0xa9c05f8fe51f3e3e6c77c8f99267621a4906936b1f2642860cd8f949fcb02fc862806125a600e4019800b02320a9c85080351fbe4d5499b87271fc94cde06c8f2b03363ca27f2c061054e42849aa805716263cdc0cd909f0bae0f0443b88030182020c7954f379e52112c84640bfa18a018496980390066002c08c82a721420dcc01a8025077a0f449cf931b27b617442468437017e3e7c77c8fa11f321aec99d80c3a49e4f7a05fc061054e428405f80d91e6a3ca479b8f2f00aa4ec435d92f327bd02fe03082a721422c4c05f8fe50362030a7f2d0a708963cb205fc2e5017e4d3416d81bb0486098c57082f316063f5c7f2825727a542869da90a101b2020c9d490b9a66e43041f590b8a7530f4498d85d1275201549d893e390664f8640180c0a1433cd41f58f2e81873e5484490a11e56015406153df8b56181a9edc5f107a14f4e35d821717f94f0e3b48604a76b3e7c1f58f98a753424c1f5908ca6c74bc42575355a6024d169aa936aa677112c96853398f421bac3cf533787be0f5485d47738ee61de486853358c461e243c786f70b454b8e2ab848a830316fc47f40c38106085c061933502f902fe7cf90931e6a4b8c86780550106085c05f8180a6533f8c1ef8fdea63717e41e8530d8bd60f42984c63b0d654b8e84990c1055a4e7c86852cf8aa6122a961c5c3259d4b0691293b4a57317dc98452a580ce4ce2921c5d9266d487e3d192b8a3e30d1c8f8521d80764f4a909c5d9278524462ee9362920b0d2499448fd808a4c323eec14d0fb923e61a4921e91df0e7c9ed48e987c64ea239cc2ad0e71233e1cf9344919b017499d48cb81d24c6a461c143254923063d192c08f871f0c95b48b78ad24b0a45ac5bf25c51ede3d187b682b3050c0ac41578286055a0aec14302b922ce1739212830305140c043c387320f0a0bec14502f905ee0a2817a8f971e943e547d18f4a1f423e6c7a50f991f263d287c89163091492148678f4648721e2c39907891ed63d187b48f9f1e943e7482390ce208a40bc867102d202643388089103230c440488d9186230242cc8c31119205646188148fcf21643f347fd916e1ff23f2c8b70fc921e645b8878901b22dc406488b91d2222a43fc8e910fd201e474880690fb23e443e484791f2211a42bc90510ad1f7e48287de910f241444348839222220a044c91101112136488884c912b23bc44a485591fa2152002c8fd000916164678584915f23342c248ad919616122a7c8b50a9d2216458854e910722b42a748819166153a42bc8af0a9d10d6441843490ab220421a47fd910a10d218fc857063d1f7e42a831e81131ff404440058fbe00123f2c7e500091f9e3f38004a6fb015c9be533380de4cca9b5c05d26d50b861d082e0831f05340c7532582964c920adc5b302b54be61d292f8a65b1ea4996530180ba4c0295ac7a725694ac61cf92b0a537052c94d5293873e4a4a953c39f254d4a1e03792868def1eac37b41d7829e075a3eac7a90fa91f663d487d88fb71ea43ed4173829605ca1dac39f07690eee1cf83ba8c7f1eb431f47c18f4e1f023dfc7a70f7d1ef63d387bc87a30e841e8426f82a209ba26ac3a509a91f163d387c4a7bb0d2c3d943b7873e0eda1d9c39f07654e7e2fa939e844b053c11252c786ea4b1a05bc7a9016d49b6038926ca51b0e7c946522f8ac648ba9edc461076d4d36197832b05b50efe2eb8399269a0efa9ecc29726314f063ff886882ff17640a293c102fd08361448334840f081c192820ca7af154c24653d58d461b829e9c0f5003202b29e8c5d527824cf29b7c40f074213f417052998c6619e2417c5d7105e4a64993521b86e2486a410c821063e230c42b487384e203ea41bc859106d20be0a28399105e21cc0bf936f07854f3e2718118a79b00d496953cb886e11c29e4c05f01014f1e31991e6a78b17bc31985a2a7871dc498193c1a5e618229dfd3470c0d4a263c29288a77b155c28853bb886e122244dc90511350ee61cf83b8a77307e405653b7a4560dfa9d2c39927494ed6966855d01de13529d9c145042e05f2146c28d01f14ec60a2817ea71705142ec938a844b18dc11253af86aa0cd29b1c14526fa085c9b153ad81ae01ea989c06d029a0b5c98953ab8bae0f022c0c5810c0d4ea62d48775264d4e9e0678022a74b139c1e15369a6d2226a46cc5d726911fee3fd88d90c0d4e8e46c87faa7431ac4954533180de4cc29cfc3a100de141c1e843b980860ee239cc04f0bc61db439c52ad8ace4ab29cec4370ab91ffe47e87fe91bf23bc46f539b87a602029ccc0390101214e4888853063d4e5e1a982a2a72b1bac3ad53938b7618cc364867ca72315fc1e0538f86aa0a6a233c05d01ce119c08c48f1806a020239cd3030dd21ce44788836a70f01749c3536180ba4d8498153758e96143a47fc39f077121ae43588ff00ba4dd29c6c0330101202e47e880aa7170aac0bf53898aae1422140c28d05020cd29c3d35d26aa4c0a9c2c43709194c0e0a29302a70718c432a5381852603e2998c5eb07424cc29bfc5770a854cc62069330a6770e6415a933b26d64d569aa887888cf0a9c9b0936a88bb119c22e855ca6c34d8441b52a3874217a420692a2a6fb17741e0537b807602ba112c22503da023c0eb53798e76168a9bbc6ef06690b5616782d5066923c642c88f09193)) (q (ReplayFast.packedGroup 6 0x138c2bd85409017202c41250a3875a493c30350a180b20aac9d84885913a221284fc03107b205749479326a1334154469509580be4e32849c0370101423e01b8206a11b4d1c1e15055a5160572439c03110e6057223ac2c701aa49b2237c46f0aa611d2370c66f0dc1414e11b904d8be649f2061c0c31df1412e1b982dc9fcb134c37980f29fbf09c407c4fdd80b64e927ebc5f71fad3f6e38785a29faf0b5c9444fa7904604ca0f8c1f10c6e3e527d2c369072912b6017844b095922462b88857117512b625688931122497c96b8fe49f4711a41dd405380a642927d0c51d16613e7e2ab848c818f10dc21f80ae818b063c09e4003818e000c06240538336014a7cdc5d70b564d2a7ccc5910cf13e5604681d69f273be42258f368c07493c301486981b221a27c7c44925a13cde9f384ac9e6b157c2be4f33886e11aa798c375066921a602a88689e5f15843de4f2da59e15f2795d1f70f9d0b0616081189ba701649c54869810621a477c4467806a4b2205fc5ab27a1014e05f83d300fa014c20881b5036e422484d909727de4d5482682a70232039c7ec4053a14a02fc1e981b108ce014c84990ad27de43040d890ad081e047c863405388ce06c405f83d300a63e4c7cb80590bb24e2c155883510f2374c9aa817f1f361de42078f9c9ba70f4c2d485ab1f463e649a184071f3a4e947cd405388ce02fc02990949b9f0f0435d93be80a706c485b805307a64e2c41a88792602047c866840f2185119e2338fa6906723443b9d2d72601119e23390568b031bc426a4467836202fc03e807f07a6119c3b985811066374c8609093215a015c980891126524d5443d90cf054e0ab441b811921a205f400c80ed01de17bc7954833a12a4ca441990a926aa0a9c08c80e71fb520ce02a883302320a9c6e7483380aa006407680e710664ec498182a71e5a3f7c98092d711a218242d590bc9e5b430c98092d711a23cb49ef90bc9e5b1d9c86286bd1e5a1d7c3d4837b27713cb686981fd015916063b98467036202fc03e807f07a6106c2c08dd32182424c85690c700ae4e1c980891126524d54868887b219e0a9c2f78837023205f400c80ed01de3cae10792cf0e4e1574058863904a607e41bd86b28b0306c403e807f07a643142c090a92116175c980935525ae0a9c468811900324d446e890ae8b03425420d807d00fe0f4c86293290b0242fc980935525ae0a9c468811900324d448648dd18b4e1af4303458180fa0f4c6e882a70b0204626e8c0551b9f4ec4419c83510f24c0486145818ef201fc1e9801901da4d442c0930125ae23449a790d48b0337442c0477388ce06c405f807d00fe0f4c20784071066422c8568dcf214e42ac02a85ab1fb6039c08c82a706e605fc3b9877505a242cc9ec9373066920ce419935f1fc520ce419935f1fad20ce8668055217a20cc46f4d998abe11aa419c2a70232006407680e71b32160609c93b888cf02fc862858107a63cb403e807f10663cc479484671e0520ce06c80831e56423c02b85d710660f02795cf2b25923f7a796d0c121263cd4795c055010603649808833a7c221da2c0c1b1017e01f41e990c5081e101c2c08f8f01ce04641538f2f1066422c8568f2b1e593cbe8488f33218e3cae02a85d91df248d49d848339e5e20cc06c8f2b266d20ce79b90931e6a0154041802f01822004401925f10660eb42bf93b09e6f1de47ca8f371e513e562d58ef924be234c30485d921293e3e7f08fdb1fae3c0c7f185d91df216ac3bc92508b033f740738119054e160279bc05511bd3cbe79b844b1e57015479a88df8b561de40bf4581a176423479780550bb24ec406c808327c502fe2c090a10b02068c86280bf2172160446f805300c64c6c0cf819b2136425c08f909f212e42742eb938d07823cac43a92d724be234477c90992686428c79cc5a90eee182277cc02f2675237e0cd904c8c1b04fc66845818b0242e405f860d036e237c826909527de425a46fd3e5213518360da85818b0218347ca4691820e0f0a306c5811f3e02fc85c90c51f1e3e4c3068f9b03624fbc7cb460d80b2019417093db1f4a3e8435d924303623e5a2c0d0a50b0202fc82b81b1217202fc86286910c1a00cc04080110e4e02ba306c0d9266e3cc49f78f2c8b0301941e885d127b642e405f90c50b02237c03293db07a217442c0805305c20b7c9c6808100723be406c93371e6a3cbc79c860d1e593be658a810715e5237e0d88065010200cc77c8691962a041c9da8af28b03414c825905500aa085c35d817d1066483446f88d10b021a429fcc03927ef16fc1db53f38d46123a85cd0b9036a4292994c5d90bca430285cd0c527e642e401c808126ae4ca29fac26305394fce8628065261a020447880391fc60fac7ee53f18072019404053ef85564d529cac5e90f064e529f6c26901e54fae01785d726764d641e153e9886e11b29f3c89510d918362d592128c1718342bf860aa16b17149e547738ee642d43b790aca4871dc492153e580ca4c329e9c26d01e54f063b093b586e604f29d4c43b01294e4622583ac9fcb4e441d640bf817e068c0da92d300c2002c08c82a71fca4c340198039218a426c9aa8f93266e3cdc3938b129fcb018405f930d25a600e486290c307aa42f277cc0d91e5521a69e080c0817f4b4c0198039004a002c03090c50232) (q (ReplayFast.packedGroup 6 0x15a4a0655678e7e1d24a6355658ad20d8439794772aad558e21b84b5091955862af84c30af9557e19d837eaabb0ddc06a813caab7159c2b850b5a16a11b2aacc5650ae1555e17c8386aaab04549da55538abe12d42be5551a3fa1f2c1598852aa9f12342a9857ca463093c9188394aa9b15c4aa5d2ab0f99552628a92209d4f0dc4753554786f61f62aa2c7170f7d550e34f80b6aa830cbc191815f040950661a99418aa7f0d4c185815f28335064a14553d867e5052a9dc6ab0e821f52a9cc437096a11c2a9bc0a1199154d624f80e0aa6704cca98c823121a1ed2a97c4bd0af954b60349314aa5719dc95a55298d4a168aa93c4b7279554960508132a6f31d049bc552386f602dc3ec869926f154861bd813c88cb116c232855c857f175c2d582bf0a564c9a15fc8d125ae146ca7242bd857e0c6415e551f81d24dca439d28b10e5547602183baaa3716fc973551980c24a5aa8bc5d50ed21822a8ac05d1b9d538e92f94e2aa2712cc3935511855605fa22fc45f0cf154262dc9508aa1f0b74936550980625422488c05d1221543601885b925a9542e33780aeaa130eb492b92d4aa0f19e4055867a9f47171401f8fa2a9c716ac1d644018802538a938d2710f6954163ab82e2aa0700d407b55018ee21822a7fd20f25a9209e2dc8031104e4b52a7ec5df0d76030e1f580c2a9f7169c30354f986961ed2a7bc85d06fd53d641c8860a1730f8485c54f3888e220aa78c7430a1153762f283c4882f171401c841729b953be1d08488a9db2c4c0538ab8a4eb49d433d54eb81f2011aa59c041296553a60538ab0a9cf166434047fb80a21feaa72c051078510b61cf83a10859538e2e294dca9c317543b78608a9bf171420994dd88be0edaa6dc41d11fd53662c88680a9af20d443c83c4a9ab2ae40508b929e6f3cdc1d654d3889e0fcc1d654d1875a4bd403d54cf87421242a66c9712997028448f54c98a46149458d54c78cb6199c2d154c5874a0e8428554c38e96045428653f389760f1c06a93f2a9830d7415b94bf870652f6428885ea9771eb431c855ca97304340898022a96f159c3d28856a96b150c28754b38532522aa58c39f074611aaa57c6650cb2168aa56c7130e36168aa55c56728124aac2b854a98b26161c39154a78cd611caa04c36528115296a4c925d0ae1528ea4c94a1a4ba15caa4fc57501c2079e40488c483c3079c18a81e0a93b02e4248549b896e4e12a4cc347013e04caa4bc43708e552568bc8edd07b64672a49c3d507da3aeaa48c4cb0a361372a47c33b28a952362cc8724a917172c0b944438a96110c26d42418e861f6211ec241065608f2a44c7432659521e03583d0a90b19ac235548383060b7aa40c6a128f551fe39482daa8fb1cbca2742d585aa06faa3dc3790fb551e648a87cc87030e04a3bd1f70f9951d611f8199048551ce2b09260a8e3071c482546f8e1209ea079c4d101e551b61a89260a8d7071c3279469814e078aa33d39f26360b6aa23d447120d025621f8094a7471f0493085c3274619f29a9c59326a551960758580a8c723dc9ee54618ef6503c3e6545f8e2e0a72a2ec4550a8e15b2a2dc68b0f9551664298842a813159ca0454578a4a1372a2ac1c703c5514e3849248a8a30c6413d544f89961464278544d8e2e1f02a25c6850f9d51262a284dca88f227426e47e58fca22ba32ec6690cba168a900c569240151161b087cca8872434a095441868a1c243d95421915213c2473c8e70d86151ca1088e4a87f132c28c872f09ba243c3e654318ac20d5c1ba92610fb21f6c3309430a8470d5ca11543d8d161f3aa1dc263053d50e62e288fea86f09ec3f9c7f31141061e0c382d8a8031deca0087b2a86b485c3da543386ae21662b087c088a321642285249868a49243d954238ac2508aa18c5ef01fd50be8fe87cea85b208c450542b90ca23ea900c72f0f991ec690087b0a853057c14e54278e6232529f0c58b27c1509624f921ea84719b493048e791ce1f3aa10c88708a9507e2f7875aa83b0974a0dc3450e0248b4924d24904f550661978204a82f0cac10254158dfe1ecaa09c6ff27b9504639891e2a81f1fb448a488191022462a06c7370f99502e08382baa8131cc43e6540784ea214aa02c25d10a5079613a81e4a7ff4ffc2295403868204d60538134a8031fb448353ff9116207a454c8a91231216642c890a921324249fec88b08a94fee40d8810a7cb080c9f1c1d10cf14f862cc86789d4f060c11c4e95a7c23a9c02e805b1d293a9e9f08ea700b23a629f0c04d009e014482d53d988224f929e8c5e502f94ebe391871d04c64eba829c06920a54e2e24f938aa77f235c30353b990a6210c13d53ad84e205729d2c5d90ef24b2a9d1c5990e454e469d18608a71721ac1d648738b7221ca9b9c6ef04dd4d463fc9250a69700fc1da533b880623fa99bc40307694ca62e483ba8ff7175c1f380290b5a1fea977c1d706694a2631d81d6a4a3009c02593aca49f173492752358b9a48d2927c413246b011447f47fb8ff601ea869c4f70ab9373e2e98dce91df15ec29d44158b7e105447750d180864d02477c03f11dd433e241855ca1931e542bd8542a18309dc86050c38b720eb2860c5b702b942fe1ed83c0a17716e49c850b98bba009c06e92eea16710e431f50af84c60b723fac7730fe942a601f81808a83) (ReplayFast.packedGroup 6 0x5572b55c35302d65aaab7ec00f004203dab7dc13709215be640d96f0adef1f6c3ec86a52b515bd635594acade70d4c38d86730f7d5bc6050812eaddf0d2ca9256ed8c4e560ab75c73122755ba61e4848eadcf19bc25b86e2adcb133c39e87112bcd5b8e32e95df0b455b863588242adbf035412156dd87b23b4ab6dc26305b156d603095b4adb31fc40985533869654cab6bc2b110415b5648687b6acdf59bc75b56d3aa16080ab68d5f502793bee034927c9cdf39bc77d80dd1f5157c62a9849080d301a4af84e699cde39a406c8eb0ad9f10dc24856cd878e1222b65c32f04055b2607b829aad8f129436256c58bd21d72a21c34b0262208ca2156c3aa3e47b406f5529aa7654a43ed56c1aad25afea169490ad7b0d9c9004285850a0cd2b5dc84d103156461a595912d73242c3f89568ad6f1f34b5ad56d12255ace8b0907d02363b9ab58c06102315abe2f793530eb95ab642882bcad5700cc10156a982da5062b40c0612d015a9e1b683949f573d0c75980d71f555a961e98608ad47070c0dd806326295a860e181bb209b018c826569f81aa4aeab22c03505411f9e0808103027a02e4b22821f0b0a07243f341878222061ab4ec5b900624e2ab4dc7290d0a1f2ab4cc37d02815a5e3988ca2ad2b52e4aae55a3ab462432b49c4d722915a462b4943cad1f144c095568d86ee4862abfc6692afd5a2e12481cd24ef0ddc93b52218a364882b44c74b2d0f045416e5685aa863552686c07300f206f43158d0cad0701e4294812aad03017c09e567f86ea5902b3ec44d0f6959ee971850aaccf098cb14921b0f56599aabdc35d2af559e6083873705791f761bd87dcacef0cfc3d956758eae1f5ab39c73117c949de3519276ace319b4a9c566f9e9a035c7d6566d812e04b2b35d3b70259516e398945aacd358643e5566784c6486c1b887ad2b2920ee04f883b03be054c14d825b2ccb214cb31c819293120ee41d87f129315986313842eacbf0cf4b2ec35f2cb757e409856598c82078ab2bc71902ce0a82b2ac66f040d548e05b86932a45347624f8d1caca70a6c19a8153038a077aaead5d50a15594621e86a50c7d593e1e38428ac9b078c320864f256a34b2b25c63b2b615926afc9524ac8f489407f55f382a60a723eec7dd2be61f528f7c0a123dd59160e58687043d590e195820aac831a7c3ed563f8cd64ad2b1ec33d2a4958eea928d28ac7318b43d05637ab2e32d2b1ac3c7091d58c63519630ac6715442ab8472ac630354a4d562f82a25772b16c44f227d578e35895e2ac571eb40e88334ac530d4c0b6871905395546aa8821aac4f565c5ab562582da1c6415056238df250a2b10d49916ad587ea4c8b7cabeb034cafa561d8c52094c0af81baac37096c4295619863a084c15c561784ca4862b0ac34b2c1e04c29d3c0d1274d584e0af81beac231d5c16e54018dfe14aca00560fa47e4f72b06c09f2932582ea4796099072207ab03c0b92a415816a928ca2ac075494603560182d64c1aaffc71d053d57f612686e4abf71c7415055f9a4560e12aced59d253957de26a855cabeb033401147dda6261f7403495208d3b14dc34e55f3a0a61f74af8c06d027957be0838126abdb00ec07b55eb9a96565c5db55e9865e0c9414e54cf8746533aaf3c2670ded57964ba89790b45205640a886294f729ec53f85a2abc70de4af0c0d524f5577e21e863eabbb099401155db86a6486491c82670b45576605c80deaa630d24a9894988d431a8437255a98eaa56a2aebc6f10ec157562ab8488887310e421d81d6aba700fc21855d1807a4c8aae7c10102ea0af2278c10709e15676ace885cab9b5264ae5d22b070d57260af81bcab8f189c37255c584ce0cd2ae1c39f0742109aae0c58b0b0e1d82ac9d593054556fe46e8828ab7b0cd491c81d10b4553be1d194eeab5f0d4cad755bb80da1f72adcc019023156de37885a2ab6b017ca9055b381b23d32ad8c08f03ad56be10295ad84fe0cd2ad5c6ad0b4556a63a785a2ab1b1944ac647458e8a551aad3c4b308dd569640d9524920b0cfc4608905121a0c6cad1c865070956861b98334ab3f2174aab559d867e47fca0a559b8c961ed2a9fc2532a7d56661d785ceab2f219c91f9498ab2b168cac7818d05b5564e197820aab231be43d9558f8e7e1d242d1558d8146078aac5c4932b1301cc07255878d2a1a6c2d1504b84c6412aac2c83903c5560e25d86e4ab03057c0e1557f86a609240b6957d839a081234ec3c70a1d1a5e34b869d0b4555ee176837ea71712949c5557987aa2362256c3d509594ab63d292aca4630dac91842bf87b20afaa8ac3df2a2953ee2ec94fa9b9f0f7c6e7509f8b72427a9f5c3df27d5237e1f788de9f370f647cd543d86ce50f285ac437216955262b29548aa2f16a4a8b50bf80a242faa53c563294d55de1a18130a8530d4ca1440c78076031a85dc02d21750b0607682c08ffb0e6c3fe48558736215221ac39b086955161a38134a81b0d94a06553986aa5512a8fc34b026554762af9538a18700c486153d180ba4f427ebc5011fad4cee021933a85130a24a8f54738b9254729fcc35128e54c6e20e93f880e301c498d5325808a4c929e2c36f256e4f143ec5575893615caab9c383245604d2ab8c3430a5e15c4ab7d25d026155b61a5956b903604c2ab4c34b02614c7e0c1931ea81b)))) (q (q (ReplayFast.packedGroup 6 0x15a439b940d0a36132c0839420ae730a6c2e5829eae6f0dcc16d572980de0462b8fc5cb0e395c5e21b84b7091a1a54b8f418786e6061ab0dc2632b411ffe32587b689e306ec0e1806324f910e621c833488b3189c36e43ab81d603da002c0050281021e00c80f6800b5c5cb0d808709e20d5400287bf0f8219042b19727176a2e8424f80a107562eec95b8633272619f4b788167103e0a74403826301ca01cc3ee81be8757028447340c98c82193c3e28563180d021eb8b8b572c36306c04f84f106aa001413887bf0f8219042b19499180e207c24f88071072222c8f8845501ca11640f08087009600a41d5815d104a1ffc0645727868e027c0e39687a93259a6b0481e2acc70f24244561b89e20d5496f555186ce20f4aa855f3822a5b6a3f2c361070913c60a080052e2e0d34b3184f10fca2ee4b908d51068e071cb43972704b6098c65c836305e2384442947e5acc613c4b34834d000a1f9404f81c72c36098cb4347e5ae2e13c4af9417782f205dc3f25669acc60d3400297172cd22ee4b908347038e5a1c12d97272e9a5a165dc81c706c6214c3d29684ae4f0d1cb63c81902595a1e1a3829d02a65c9ab34d663069a00143d1834b2cd2027c0e394991032207c41c81df02a60a7412d826310a65ccc12b972cacd35c5caf9d443176d15361b191fd109a59a442944f1acc60d3400297172e7a13c4131829d02a615345dc9721068e5ca22a6c369069604c440c881f23fa20e43a2854d013e2e5e0e381de8a9b2ed45dd83670d165a443e59687175513c6b31973d069a00145cb81c72c3632e41b195f30f4a15242a68d5529322064451836d0482551c69e87290a3613c2af9c09f068e04b440c881f10a620e412d95f303bd586e0e3809f068e1e8ca4c8819103e20e40ef88f902a632d4af2c29d06c6586a5cbd7172cc65cf40028bb9176a0db41a5971716fa5b1c12087dd1756041caf28131103a204cb9b812500e601e40df862d172d5cde289851f2c722e5aaf2d717255e059caf256c7ae2e2df41b1834b17761a2c0988819103e47f43f796910f962eac394879b0f3214dc2fe96c7172d5ca60e39727ae5204b2b43c7292d0d5c669e5846b2ce700fc9915663ae2e5cf4b1355e58fb61a9435595e4ac4f307cb138c1aa92f189c3d0499ba45604c2002c0050281022634f8437096e1f549cf8488800b001404497172e4a266c04f87a7069a0dbc91c973114ff1e9c00e800f14fe5bf491280ad0ac61ee4526864f1e29266e3d3834d06de48e44bc97309077028478740bb84c65a1a002c08906da1c5c1a686f92e2e09c400280bb133620eca4b9498a4131a2c1b392092879525e04f8347038e206440f881d107a201c41c889d01c2037c0f181df005201e42d9815d105621bca4b8a8b2ca7112486154979aa6352ca24c3670d16087a545c52b09c1266e5dd8bb706ce14ac41d8bb50d1619240988315043e20fc420889b122e13742a2943c81770db41a69717017202f405d899b25be09c409e81012892526404f8347038e207c40e8839102622740f181df0b662a2aa24c09f068e071c3d38d531a961e941b394991032207c429883904b6078cb2986410c9e4b249af8d290086158ca4b52df86da20ea545c1430a56049426e8077073a133496f499b81720db43d38bbb176e0d9c295813d020220ec5da868b0c925bc40978ba101ae158c21b81250aba204426497188c93206440e91fd113a51243e7400581120db438d87130e2e1e9c1a686f92e2e09c44cd899d16ae307461094990a56206440e91fd10262274b8284dd0a8a192409e80b91076306c00281c506364ebcb3987cc9077095c1ca46498202045409382f117c90226b93974510765cdcba08d4d2e72598c5458a89150e071c1a6836d0f5248e437c82712e8e3544002c09f068e5264295881f103a201c41c889d01be078c0ef84dd005201d4324815d0a961334412808900095ce6545834d06da1ea491c86f9017204f408097472e723542ba7c4a501c95d361318cb8ae735264295881d1026227409394912e715d2e40e881302495d1e38c9746ae9301e45cb57478e2254a2ba2c36d2c8220eeb93973d2e6e071cba08d551a9a0d9c345883b043e20f4b31483bae823554b93973d1a9a0d9c3d2836d2e6e071c1a680b9017a02ec09e8a89150e027c1a386f904e220ec9649499004a206440f881d10a620e444e81e303be5244324815d1a7a2094aaa800504c232e2ba0d7412e6d4b7e96f815cae7b095cb9e5743900e207c09657418df2583ab9fc11502795cf61b6834d07295cee2fa875cae7334f4178955519715cde37c97172c2a2ee2b9ac3cd09115cce1b1836719755cc6b7a92b6ae5f17dc3ae49198fe22462b07d60f29315cb61b78394ae5718a43735729ac12077ab93c6f92e2e5882b1bd63716f95b5641196d4ad87027cb615621983e583cb10572586de5902b30c4bb2cc15c8e2e185bd0db95c8604f8bb8ae3f12dc246869b0b46531c2e4846aae3b0254a5c571b8a8a5c6644d84dcae2f5c340a05715839a091410248e7893e0d9c34588e6adeb1a94b7a5713a3da03929fdd3fb0255202640488eb0d8d591e3d39547016e17bcb2357118e621deab87c36b07295c361a9970b84a25c2618396a6a82f505c1ca570786c6516ab82d49118215c0e1b5824707295c0615d96ff8202) (q (ReplayFast.packedGroup 6 0x55413d86fd0e0a2064426883d23fa35341b680bd2c4e092cb1b40bd95122a1c0e383632e0e355405b95470d0a1ca410f821b057602f40bc87e69b430c041a28d512e42001463a8d7f85ee1f267ad921d20290d16b90834519720c340028c750f92307c12597bc8f9300141b18bb9038e31d412e834305d204b440c88531afe48746d04345ae421d146aa87a5061a001463a834317721f2460f81c706ce0d146a68257297e23e60968819103e214c41c958a868b071c3a28d55000a31d41a1836d0d165b1c1b387a523fa20f4429821b04b605d452697cd05b509d639497ca8443088413a8345013e50741b680050f925a3c12b8395064623e460e8bd305ee52fa47cc1872932207c41c8807013e0d2400281c711f25634315861f1e92317462880792d86039405c8493027a5554a3387269e93071ca4c881f10720d2404f81df000a5994aa3874f0e3e442c13b8f49243a400ab32c1c72932207c41c809f06920014a5f82f72b16354c1b39664ad1f5264411890d2c4e071cbae922d2f55587e125961e84eb0884a0e87c904e9588601b948a98230b6c0ba821a8f930db4b10427584420d14a4c881f1072201c04f8745069250741b6827504ae18a41ca8323149a23e46108c110ad2526440c91fd2a62583c32086f90f921b7ab1bcf4d243a4012ac5c31d04e6077a47cc1c703be562c0f1427584420d14a4c881d113a207c41c809f0e8a0d24a0e97ab2c4e071c0ef88f91a9e0d9cb32825b04ea2934a488d3aac3f060c9a6961f29055886125839506460c9498f961f826e3a9a1a2c0052faa2daa110d68f2c6e00141a4822117a6071c04f9499103e208c41c890d11f2078cac68c710c82317412b84b72e56504c6394221844258dca0e834506922f94b0f81c7013e207c41c88f903c6077c65a864102a618a412b96a10dbd0d1612e82212c6e5074bd382e92c4e18a412b8344844358dcb108be5196e071c17b82212e665d82b10d63704ba0ba411096212e66071cb32c3490f465992b1bd6372d1f5a3c5be57d3909a214c0e2955d01aa040411c8175056d5a3e0028b6b28df09741a1957705d251bab1bd41d2c6e0db41258395064a49dcbd5530f86ca1cdc987940cac6f5074b4797d305d258dabe9c36d04965f4c1ca47c98f321a1439487c8ab1719040a986e72b16070ab47c24b283a027c00294bea4630ae43e881750d0a48c21a2d499103a211c4098349068a09ec0a986f903861e84039968eabd70ba417b8cb6a83b0014172830d060250741a495eb2fbe2f4c61a81c7013e5264bd58819103e095c41c958d03c6317432097e12a8631dabf0c4b70f46554434286e2afbf57ac172830d06025f7c110d41d013e526440f88392a86589c0e388f904415f7e172830d06025074b109733038e5d861a487a3293220644118853121a09749168cb6a4eb170c93a55eb84960b9418683012bd650760028b7d16d650745db55eba4de0014af597ab2a621944b188c5cabd75264411890d245a5d84af557dd9976354cbedc25d0e0209eabb0d4991046243440c83490f4648b465b976104ba214cbecc1c524ed5f5e37c8798afab55dc411890d28815f4e1929276afa349dc63857cf84464d32be6c7291a7a5f2e2b487d084435efc6a5421d84420c6c10e57c9a88631cabe3c5c1040d5f16320846eaf870444a335621983a1c04b1057c1983a5efebd0922caf7b0ba4a5fcf3f243a3fd2459d4bf11655eceabb8819103a208c4298847121a0714bd957bb90362174bdcc35d070548f61a5881b23fe48f2bdbc25d1226211413d57b5903a208c423890d2f6709e43da81530c820812bd8d6ef247e566abd7c34b1032240491ed51f247a1ed2a37c81d108e51babd6c72928890d161a297a929315eae0028b6b2b2e31c2bd4c81d108e09e2b87c24f2e1d5e9e0e3834929320d8c3d18820af4b16f438f57a3a4a609eabd0c90b0fe255dab6ac34b2daa547abcfc01b001a02baad5c03d00760a6a93cc37724f11a9e35395aaaf3b16b40ae578d81aa5574912976d2f1a19f431a848d25825e6e24883c7098d5e6631a8490af2f0c443e657959f723dac06b8edaaf270a7c020829caf2300d40dc578f8022001c058578daaba10dc248855d0a064b02bc5c01d001e02b2bc4c8231155430e1e990c2800b00140a05787893e028c072578589660f1c06a87268d630354aae84370d624e84bb9c48d2d9e12cc9cf4005800a092cbb9567b878e59eabc1c0d52f055dcebb98140af071a8c11e5773860e5dcabaecd4b2eba5264b0488f8af03027c7a6520ba4161f3abbfc1d301295df60a7814d04755dee2e38df4aef31fbc35f5109a212425c0ee8f3eaeef171c33d5773aee60502bbac7370fa15dce0029771869a5c3abb7c9190f9d5db635486af0b455daebaf9322aed304440858022aecf0a74bb2c04125915d8e08a8baaaec3354c1b28cb6ab8b1eacae2575f807600f4150575d813e2edabadc355289939be04f80a117411f5e1bd87d72a42141c2474e699cd239bc06b80db1e815d662b192b50cbe591ab03c1012c0d5d5eaa18258ab6b56d4040575590365262002c005060e0502ba9c6eb24821c72b08c37b022a5842a05c73328155d46268855cae9b47dcba3c33b07095d163168080ae83204c093573d814654d2b44c6f9292129361b99688949329245268022a843) (ReplayFast.packedGroup 6 0x81a934c36d24d12f4e99f803b263204f23e4c09d069e09441b680050f9231d45ab97c8817b31dc5e98c710d1630d463991370e6202f2ae7c09d2b0b0d3ca53c25105a9516e01980aea61f041c987541d84d20b729d7c17504393f6e1a197b50261203e34591368f930274128834f05aa0db41ca82e5061a1f241a1880f16fa09747ed8d7f0a9b1e94398854c9fb75f0460f4b7daf7e32e23e4c3431aaa1f24bee480f8686308404e834f1aa232dc3d1825d2f6502f6b57913a813b027493780bd028104d633587bc817b04d405e809d1fb6092c1b5800516d62df45dd8343000a2dac174836504ba1e94aae80d50202301c40796371f5a035c0914fdb84960d4416a42b79032207c4268807056e581c0704f4b94fe4de27a3c39f07465e2ca534a7f8ac629fa737c4c11a9b18ac3734c1b837658840e04135826a0502543ccbb05d6354a0c2c6eb0eb904d61a380bd06a202740028a872902093cb87963f05ca02cc09a83512e1e093c1b587a72472027c1a3812d103a211c60d831905ca557493b80d50d465e0c19794cf030a068436f86e5295e12ec6a686f904f535363e085510aa61bdc9cf84909837027c6c58351068e027c096881d1026206412782d52e1e0b94aae92770d465e0c08081c50342214c372825d0976325c03c8122826b317463b8bb705aa04d46398c3510321cc4426955d2b9e5e0a543c0bd013a2a1c059824b2f01301e4268853056e07140ba823897f75e8c0964a87813e0d1c09683510ac61f0495a86710c820dac3d39239013e0d1c40f883903c607145438334976f0dac1258b57861a0e52543c6ef0f4e5e3253fc67112e71c543de47e786ea59d2360c563256a1f0432f86711fb50b561b48301072909d637e87050b0908562f585a28427158c335952683c3158c33584372e31032626584da813b050404e9543019200145b58343017a0d4404e87a706da48e4bac8ba12a4a207c403881916ae02cc73780b72a8e2ed424f80e101ca02e4a90931300f203e47828d7d1e1e084410a847b10a63c3412e935481930274aa18005017a0d4404e87a706da48e4bac8e6f03c203240028e6f01660e4c96f41e198e22f4c5fd8c5d068e0446a2a9609026903261b680bd06a202743d392392eb239bc05b86852a8e00141a080c91836580c6038a87103e193c24f8be5100e20e43f781e12f0e078c360815300e607142fe82d4819302f404e81c706820db41a887a724725d640598e6f000a044409680c9103e4b1441c81e30c821efc38a8a7f2a51044617b87e68193352cb1d8d29103e193cac2409d817a0d441b687a7000a03245b58b5717760d0c3d28367013a095cb1f83951cde2e8405982e5061a0c04a928bb716fa206412e8731109a214c15c81c504260cd47a38f4b0de648ea04ecb5717760d9c3d2800516d60d0c4bb8973176a04446a682e5061a0c045db8b7d04ba516c3988913122a5edc40d87df10a21bf4382812d0392072c15c82bb013a040c0bb411187262eec5ab800516d60d0c1a8811116fa097417482751cde158c3e086f9109309ec3e4d6d9109109d60028b6b05d21f22088c00516d60db41a88bb50d160d0c3d381111cde158c95a87c10ce2589c13a81c5066a09ac9d7941d2c9722844118130ac4f00145b58d7f868625e640c8130822300145b5836d176a1a2c1a1812d103209d40888d7f176d04463d3836d06a2071419a826b04d200145b58343025a207444e881f100e2ed44bc9239283a2e84059849f01c2039405c821100e65d24316813d012a044416680231e0a01040df541d86da0d444bc87a72472158c95a87c10cbe19c437c85a32b1e0624a48976305bd09d641e91fd06ce1e94429821f0436096c05c81752e7e0b6c13a8baa933f1baca54875c819302f41a880c92c7e02cc4cf941cabb3207460e8be5108e562e12e94678e0e09eaa0ec09f000a4b7e07c8f06933f0e4c05e835125be032604f80bd000a0324610899f2c6d36866d08cb69a9b0d44b534c21ae662f941b28c20933f35341c9899e9e9332d46d0c25d1a9f20840964d4d86a200146388bd317f65c9a686c09f068e5a1a4cfc09f068e00144cf8be5150f09741a882e9025a2074423827b0df21f042b18a86933f071c04f83511a9a267a064c0bd013e032418d834706a2267c1b38c1b025a207c41c81e30c82193c95a8c06933f0d1c4cf8d4e8193027c1a38351000a03246388bd3038e5a1c5fdc6410c9e4ad462e40c986a2027c1a380c91842353c0e3899f825a207c41c964c81930db41808351013e0d1c3d39239000a1e946a68c1b025a207c40e8d0d100e20e444e81c5066a09ac4cf80b92e7e2fec3e080c90ac6078405980f92e0a09dc7844bfb8df25c124cfc99f01c2037cb9e84a500e6301c5fd92b50c82197c33881e10b46054c30c8189037d35363d2809f068e00140e3812d1a1b0d4440c881f10a620e4ac581e30c824ad4543c0b30fcf03e478443459d4e0cbc98f4235ae82207205ec0bd02810886117825882f30d74aaf4155846a592a05ec2212e420d146a88da1197202f412b800518ea0bac12e834306da04b440c881f103a2134403884704f2054c0aa8c1f290235543d2873106ca0ae44298175038a08e468695d882ab001463a825d2d0902f66d08cb9068a5c845dc800518ea0d0c12e8d5105d604b440e884704f2))) (q (ReplayFast.packedGroup 6 0x1de47d8574986020c1c137534d860a060c9a68ea682e7171c0b957458c2e1e7aba0c2d106695cfe06b8f72acaf0c2cb2b573d8d7a44a2b99c37b0e8a090408c571385960c3a168c2d12e2522ce1ae88b2ae4300cc98355b7a44a56dc2ae571d890e11fc21357198ce61c543df57158f5248e4bac571381da5c16379826eae03170c39256d9ae0e503ea07877ead8f0284b89952498230d9460856c3a9521f02b57c0b301f23c6ab50c6372b615a5e1a8818586d20612b4ac25d10915a3e10b90e0ad0b0ddcbe95665870e599442e567590b65d1ab32d1ff28815936134952aac930454aae5647826e1c9ab1dc339070958de267855cac4f1cf42678508ac433acc75a83e31d5d5816bc7938ca5cb17d497255ef8e521deaaf5c49901c920fe489883f0fa21ca408155cf8b0e171c278552b860a4c7aa5ed79b0919522e174827aa8a7522c0df5405806a10aa9d7d2cd0e49494e1ab952a9aa70bcc6a8d5cb2aed352ebdc94bd057934a61ab870f0f8132d61ab8334983b11fc9e54bfb860a0b6a459c2e711652f4e0b181ba90930d0c42444098e6614643bd421186f61ea491c8bd324c102f620482de813b050404e8211017a0734123927884232fec05e821101392f9617482ba96fb1c1ca4842b78a7a14040e54211869e0dbc128839505ca2d5ca958005042231cc9d78c5d0a5604bc40f881d100e204c09381012a4202e4a9a8d5084230d3c1b78251072a0b9416a87dd16ae00141a19577103a211c15b8211183a562c5f242b786860d3c1b78251072a0b9416a8b572a8e54ac3368b7d0f7e073c37c86eb04fa1c8c0a9861f040e516c0de4211869e0944a95957706de0e5417282d516ae32d415b821097a71984b2342b784ba0d0c0bb421184ba0d8c1a180051a5258ec6a580a1093e207c15b880725be54d45e982111aa532d61a18cb72c0a328c65a881f103a028424f88071026038405c9521020214ac0934bfb817a0274ae78bfa9b430974a294d51aa8631c2696c641040d32ee1b1940496fb4adc34995470d320d3c1b787a92472094419a8d2d16fa19a49294bd397a636725fdc34f04a22a1c0028cbb069e094454383432bd62fec6d08d51197209747ed9466a78b1484af75253aa8e1bcc9e24fdba4a655da6d0c7a30f520d3c1b795eb1b420714bdf8343183a32dcabb8363104309744104da184060cd40a9825b06865ea4abb4bfbabd60d0c04b8c07103a208c423890d17f63544ac58cb897f7025c3d18da117f607149168d5297f70dbc1a787a92bd62fea6d0d5eb06863074bed8be49aa70d0c65b83631b4134b691c8335040a2df437981630b4532eebe48c7498ef0d2cbd84bfb866a096c7ed4a8786de2d5a05ec0bd028122c6bdc97d310b502f645880bd013a09141a7836b19762d5c6a987a7000a31dc1a181cd18420cd4543825b17f634b40bb952497f70d0c33b922f04121be404b8bfa9977001463b8d55069e09140e68c21197609741748fdaac0709ac16d5247848a060c1b89246a4170d8490555d988160202ac2c4d30ded3d2612e8f48a9833adc7a680dd22514ebe0508c5ca4d35d140dc4f4985ce5302458c8b102813536392879896fb167c010826e9377006400580ae916302f404e834f06d609140e6800513761e9c5ab833504b622c46108b7d186a317463982f10e62353440c96f09a9b0d94426970096fb55dc04e80bd13760d3c1b581cd0f4e0cd4610825b048a2d5c40c95eb06860dac12287a516fa207442395eb0686519c65b4b7d86ca5f4a458c34f06d607343d38335048a2d5c458922f0dde1c8a4ddc245039a00144dd8b7d18ea31741a596ef10462434acd97d093770d3c12281cd000a2df463a89bf13765ebc8fe8c211a9a30d4101940d02c2319caae80d52e39353605480ab137626fc6108c35281a5a546334b7d96fa55da603c34302592df640e884706860d3c12281cd180e0b54af58b7d04ba3f6c13d87071aa12df65be8cb6980f208c4868c0706ca30847a44c07869e208c486881d108e20648fe83430f4a301cb8a81531a9a3d2412e82e904f13d26a208cb89a9b0c341b582450306587cb4d9246980f208c486881906860dac122864118421ed465c955d01aa09741748101180d308612281cd01aa3a9a608c5692ee929e61e3842e8f930cf4b2447058dce11fc36f46fd85e64edcabb440981724eba15cc14b029a06ea0e5c47f027902f605e8140830b0c0c1ca4103863a096c60840bd86da02741a782510f922d5c0819585000a31cc63b8c350e620bc4128834f2a56317405080bd0cda51b43df855101f252a42958185025e40dc40e853d0a86204c315812702021b9c2048510839312ec6a64103813a0d3c12895cf06da1f245ab95eb06860944934830d2c42040c6968cbb1aa6549412e8177903a211ca33410384a249a4b10830d0686040caec960282070014128834f24d25884186834306da040c33687bf0df252a4abb881d108e227413d827d04ba054c65b8ca3040e4c2c545800700660ea493e81bd0c56325a081cc21000a040c3458177200a44dc5e9935324763d3489d80a12d2d05de0028d2901424b7c5e9900482071e941a18a7914fa32d46a58d2704ba1cc4a9280a11032207c40e8f49109a201c42381c903960aec15c827b0206084438286fd01be01dc0bb5621869e54aab03c1610156) (q (ReplayFast.packedGroup 6 0x621e11a8130b10b1494aad5883870a0c5410f58818d164ab2c3ec3490c9a49c2a26c3550ac25132c3cc2ef2f7161deab49865a4ba61c2a6dd4db30ee3b623fac7890fea61f4c32987907a66204a6d8ed122ea4e7c08d9070b103047c83893cd203d61e63c487f530fa61941e983f107ae62049cf8ed9036a61e2c40c7890fea61f4c3283f1023e3a7cc3fc1b520c161961e9918930ca06d4898587db0fa06d401c83d30fea1e24898811f25a64182c3ec7890c461fd41e983b930f73a4409090389f633ec48cf917507d24692c3cd131223a0f5c88a5877a2ea0fc48d2586f823e3a7aa6dd4db1dce0f6c8c454db87ae0f947684fb19f6246241ea91b69f630ef41ee98768feb1e2c3c491610fea3ec476081b522153ec61e983e522a64e7cc3c47f5b0de1e2c31187f51d8200e4a6d47f58f121e2c8b0987930de1e2c3fa9153080a4e7a3fac78b1f621fd48764fb18f16067488547f5b0de1e2c3fa8051026e3ec4885987b22ba036cc3e81a9216d61f6014807ab0f710549288f5ab0f30474835586f8f061e2cc3748ed8bca23b2c3bd18107ae467ac3ac031218161ce96b83c4b0e31454aac547786c215a4a3b9806b0cb6194773586f8f125a4e8b0969322d561b675683d71d5d61aec358b19092a2c92c35c4a3093a33e2aa5c5672a9561a625084a71625619e04e8b22a82f0d3ca0b586587b6046c8d2939f20f9618e8e6919309ae477ac30c12f24ba15bac2fc3510f7d61762978574a6d315949b49490b0b722ec40d91ff2a3e53e4be2c0972f894c3e12e930eacef23dcb3b5859867e1934a1a9746b0af1b0c3f788beb0ab0d44b1f585383062feac0ec65f2165511ea208709288d5dfe1b3954cac3f0c04b0f561d86165872af0c3772bc15c6619e981cab0b0d5cb8c40cf819e5dfa136c26d2b09614601490c4905f0174417543f8ad250fa99ac6172669613e1b28bdcb09b0cf4b3556a98b7a5aa2a17c567285e15c2c25c4ff306961261b0835f06ba2fa2c23cec707d63b92c22c3490f65610e1a38132b03b0d1cc0e58418bea1d92c1fd54516e960f691f88c0b07701c42475839adde2f1ac1bc55b091960d603783d0b06717e42d151138a5a2e7275aceb522260f9c1f9910ca227444c1ed911ab0631c64c185593ab260ed2c18c16d0b9d5b8e2d181d12dc5602ec048ec730163b9275aceb51d5a0f64757582f8b0e0f42c16c3550f89552eaa58572a85f50bc45c582ba7121242c14c01b0159609e1b092beb01b052cc06560186a60814b008208b04b10ac1cf83af0b45608e47e842ab0430d84956581f8ab61222c0ec34b171d5ffe03c8128afd36074bf497ff3005607658d8b1f29562bcac0dc3f322ed6066055959308dd605e49e8495126d60561d2859f0b2a1d742845813aada22eac08c03f11fd603e19e8132b01360248c183db234160360a78204b0170f6476a580987ce0fcc8b85807867e1f92c02c5c70d01600e5958495163d60061fb94ecafff1254bfed4ab15e95fee2978cfaafd35fa458d57f982ca010c15057f78e621cdc6715593808a564aab9c3472ae55fd61aa94ad0f8955362b3954cafe7158c23555f784ca57daa73c58b29cd5fc6332866b077557de19882672bed5fbe9898508afdb052c0a681beafd70ca415141b9829606e2bf4c495164d5f9e0b28046a9b3161ca6c55bd86a656f2b16d62d22b15f9666d954517195f8e0af8680837305340dc57e190365512befd19b235e0f9c76d57dd8b8a0ecabedc32906420a8abe9c03505455f462278b92ab5b0a2cad64f318f52098c79857cd8b565452ac9c353007e010cac95257a4ae594abe5c32f064a0a8abe4c5d901855f0600f800d01ed5ef61e8859309a95ede2b58140af6b0cec19f8980abbb48e4aee8334af67485c1c357b18b26161c38e57af8aa61222ad1c33f2b4659dabd5d53d067e48a27a1d12d1e86077484e57a986ba2f9abd3c4a3093a2fdabd1c4492a115e6e25d8080af1f155c2484fa18a5e3e82affc29f0dd657fabc0c88d0ae95de619d833f158957feb9c95feaeb30bc457855b9802256e2915d54524565d1aba0c59f0b1a1c8aab5c37b2e293d2ea9d8f4b0cbe4aca458c37711613d2e3608f4b06421f62088c0a70c9e0442a31c81b2aed35feba0813c9a5b5de448b48218696206c8ff951f0f6a025c696454d8a9a0aee04e882115f22b9c1748ae710422be412e82bb167635fc1868b3928371c1c4244d7f92860d44bac8b2306de0e5412880f9157e02cc6bf42bb84ba0aeca0d8b38857749bc569836f0fb21ca41208b2d06860d8c12e8107057655ac42748218e8a2ce49638b2d06022b9c1b787d90e52148417b946305aa0d444108b3aa8c72b9c17b894304a22afc4108b3b06a25d6459180b301f235fe0538f0890431c04a31454d90425e041728301061a027459e8ae7013a2ce457c825d06ca1e941b683431afe5f4c2a68ad2af1b1be43e0578781f24012bc0c821013a2cdc1b68395066e0d441a78b3b157e20fe098923f10cd20861c9836d013a094455f824b15a6071c59e8367166e1a2c57383410f4a5e0459c883f15f22084098578195ce0bdc07c9014907f0d9c3d281311032206c429825b107e29342b48b2ca91b170ca468678a49716ec925577586de1f62bb1c5cb0e3d5d868ae8f5b01ba3b02baec437096611aa7e1cfc11f86) (ReplayFast.packedGroup 6 0x1ce46b083d307e648d46ff4d61aa2e3834a598da28e7308ec0d485fb1c0e37646dc933d241a23442ec81951ace07dc39c8e0907f2374239cc23b035217ec7038dd91b724cf4418925f032a359c0fb81f51c12360439c8dff25ce169c6ec8db9267a483446887290bb237943038d61106b1adc7054739804e169ca6945fb847606a42fd87391b8608ec2fd87391b7e20d46e08db70ee2175439c9371241a23446c78dc49b831dc439c86b51b82182c1e983f3246a38926e0c8d1241a4dc441a4dbf8bf608ec39c8de71bae3704027924307f2046c6e386d31b7d375e6e08db71bae169c6e2c11b1b89375e3b885d50c0a23449068deb07f24dc46eb8de09bd720d402792129b83370441a4dd787e60f9c6b08ddc9b831ad46db87710baa013c981920d11a2046c6e38dc5269e1af41f983e71ac236f26dbc7ad0f4e37026b0c5f1313a4e92466ce291c3239142f8989c8e7306a40ca8d711ac635843b887391b6e372c6ba85f11ad6375c4664db7a67a483446880590ee217640ca92430c0a0f4c2d58db69b971eb43d386b50d6e35cc6e0c1f72eed1ce699e920d11a217640ca87ad0f56052cc4e8d690b5602fcc48860507d635ac6b683a10b46171c6b986b708f635d22fdc23b03520cc419682d9032a1eac3d485fb0e7235c46b18d611af217646e985f5241a62743b2875d11a235a427e8767259635ba39cc8351b8217d439c4dc1809e0e843d687ab0f52052cc4e85a30b4a172c6f58dc31b961d9427e8dc09b97372c72f87772a21370602787ab0f521564286875d0ece54446dd8dc909ae37026e1c11b1b8537ae3d587a91bd6393c70d876507e213f47204deb8f561ea41fd83f31c4638646dac4fd0ec917ee11d81a906620cb416c81950bf662746da8e2b1bd60f9c1f98e149bd706546eb8d6a9b6b3a543d587a91b6a37ac6b88d631af235a4155875d0b561d9c0bf4deb823636d63d587a91b86372c6de8dbb31361d943ae84e30ece0f0c9a398908bf706542fd8d63106b046c6da45fb832a17ec2f78d790e73046c6e545fb832a3a5411d81a906620cb416c85fb0e720aac6e647398ba206a40ca93b1106a21e439c84e31bd636f408d8d6a9bd706541e183d31bae0f9c91a8e2a9baf0f4c0ca8d7107b236de91a8d688e7317449d8920d11a2161c0d481950f5a1e9c3d4875f0ece38d46e68739048a093433d811b1ae235d46b98d8f8b4e1adc30247398f521d7c3b385d12762483446881a9032a373439c86b51b6e046c6b8989107c60f7c3028d691b1e35b42d3804529be35ca6dbc1950c16046c6b847398e720f4c9f747399b6e1ce408d8d748e731ea46eb8739193d375e3458739193136de39c8bde9b1f39041f38d6e8e7339441f38d7a84770cc419682d9032a15640a581c10b82363c39c85d10c2e184c2f385eb0a22398c74a832d06620b646f48ded06660cb411d87a91b6e36d46f082af09d6375c659868b195d36de981883510f2622c6db4dd797ce2f8c3978be893bb38941ed8d7a8e73052c198832d05b206540e085c11b1e1eb43d58559313a168c1d085111bae37c43c7862d1bd639249528e3513ba0f6c6dd8dff1c4213ac39c49dd9ace358415684eb13b937c62ac83a10a220cc419682d91bf237ac7248df1254b35e471983db1c4537c63d48df1055a0ad46dc4e499ac637741ed8dda9bf30e84198832d05b20f4c6f28de70ab20e8428887a91cc60ab46f8c9f513ba1cbc4f64de59bb236e470088cd1c1d375e1d08331065a0b646eb8deb0c5a37946b38db9023a38126f2c559074214446f88db51bba377c6f284e5055e27726f8c3a11bae15642888df11b9637049c38dbc9be31ea415589f513ba27b43978d79023a39226f5c55907421444198832d05b21ea44ea8a2d14821cdc7078de50556372a6ebcdd71ade38a41ed8e189baf375c6b483e51c29375e1eb83f11ad5363e3d687ab0f5217a43b2875d0b461e24a624195834e06546eb8d8f1bf24a942fa989d1be20fbc6f552a59bf237b41f18df09bf30f4c9b792351bda0f646f54d8f9bf2375c0ca83d30ab2363c28892a5246a4c041e988eea54b0f4c91a92a4b14b173499d58a385da33aac50ce13313f1dc473153a588f6385a6fccdf903294c0698083df07d63852980ce2707b2385a973c3d324694a9695283d907c63862952ce2907de38526fcc3d3006e4b4a6ebc1af034e37ca6c7c065032a0f4c8494195834e06bc6f993a50356069c0ca920d065a0cc46eb8de91ba636dc98082db1bf60ab4981936b00aa37b46c78df9081e13fc9524df99be237e46f585cd25cd37e601b84d71b3e37e414c9318a6034b5c3d6855b0aaa052cc4f8df1260237b41d085f525ca62742e58deb09ae37e2c4fd2d726de4c046f653a58356069c0ca81af0f4e052c4688df31bae37a42ec8f391bf2172cc4f8dfb274a37c43c29266a74b176479c8df90f5a4e943bc8deb0c164d3c4678df50bde105c6fb86bb1bdd627e2ec8f391bf21dc43058609269e16ac6fa8deb313a4d0c20b8df11bde4e1c35d8ded0be237dac4ec7ad0f56052c1cf85cd0b45626e2eb85d91bb938ae7158e1b07b635c2c4cc3510f81625e184970eb12b126c3259270b127624c5a086511649624e327864d165162462d583d9264d623e2f385f3037962362ec8608b117016c27583c4b1131ae431881dd0ca9))))) (q (q (q (ReplayFast.packedGroup 6 0xfec70b8e190aff49fcc2584fd2a1d117e22f89f5029601142c1816702d2172c2fc85cd0afe1ce40c981911bd237bc41692870ca520b608d80f91b2d194e6b0931913c917362e6857f0e72117c02281931c2a385c6ff85f9023604846dd92871c3117362bf873908be01140c9814b0b9a160c7008e27249e20d22bfc739008a117c0a5857f0b96160c0c98e01023636f44168da68aff1ce402281930322065c0a5857f0ca6357c2fc8583313a16940b481671ac637cc35e860711a6497c4368dff023636ea6b1d3191b3d358670684d71c09357e22f89f5808a06446f6486d80563e3a329c04503225dec22f80450322052c6f685838f5a1eac1d098328aff01140cb81910326117c39c85d1313a15fc22f804503221eb42ad85550296160c2ea8ded1bf637d41d085c725c9160e0228191032e37ca2bfc57f0d7a37ca2bfc57f1bfe386c70a85d51c46046c6dd85071ac115fe2bf8583005611241d6886d24be237446986531be6175430587670dfe38c47068e5f1abe1de427e8e4688bf01140c881951aca01140c881971be601140c887ad0f56175c1f389f5073e1734c4e92fb0bee358c3b9989f269e182c35a8d670f5a1e9c6fa845f1bdd359e35d8df69ac701140c981911bd127d60228193032237a44fa8051008a358c15f8d671c8e046c6e48f9b0ece1dc472f85011abd359e0228d6705320afc028811b1b52365c7eb8db10ee23e6a6b3c5cb0f561e9c3924d6393ea388408d8da5105a36ea6b0c7ab0f5217dc16b876493eb01140c983e70bae01449a489f49abf1eac3d489ec93eb175c79c8e1293db17dc3ad45fb8f561ea43c685fa93ab1eac3d4973a8bf717d427e875a808b01140d28dfc84771eac3d4875b0eba138c1538832808b01147288e13032a0c9c1968331035208ec30b85e90c320b6c2fd839511b34b84466cc9b05da33422fdc14b0b82085491a89dd1c6908ee0a585c1042a06a42fd8e1304761eb43d5989d0b4637b419683311c4a0f6c46682db1bf6236431689d5055a379a46cc331065a0b6c3d48de7055a27d44f6872f1065233671288cd0f061e2472584d71cc1233671283db0f561ea43ad875d09c6140415388cd10674d1447645fb808a06546b881a91ac908563d687ab07420852022c739008a06542fe81c1106617ec0288f9b07ce175c3b98d5f0c151dce1f3805111b117ee4198045032a17f40e08e130476052c3b98ddb1c2a013c2ec85fb26e248344688d6107f2385c23d8e1f1b1e387436c8db69ac317649218d5fa69e1ad46db8e1c8bf738543d587a91c4617ec28385f5273e16943b283d3054e05fa3b9c23b1c2620cc3b98d5f1ac236c46cd83f30b561eac3d4804f02fe0a9c4f28da70a0261026b0d7650475357e1f985ab065a0cc439485d505b61824468920d26e237746f1806f09ae377c6cd84ff252d1dce1f985ab0f561e9c2e587730baa1824468920d26e21c9414c8d9a8ee7172c3d6855b0f5615543d3814b0ee60e849728db105321c923b9c7ab0f4e38cc09087731c5120ce70987ab0f4e1d9c3bb971f1cc117ee3d6855b0aaa388c70a81f587424b92022ce130e7201146af81f50ef21ddc72341f59c2617ec39c80451abe08ec4f280e7119a07d441985a90242391a419c3e7311a235c09087f9105e49440338d9283eb06542fe81c1106662743d385a70b52362472a81f508d25362419ce130bf61ce402288cd07ce20ccc464d5f8b9a1eac3d38725053227960908da8808b379c39c85fb313a1734709823b0f561e9c4f285ef008a1dce3c2871c808b62742e8804507ce357c6d7404587ce62742e885cd008a039c1dd923508261dcc71d8e3d122216a43bb8d9100ce20ba3b9c3e70ee6234479c8e590d7642e4a7d8d8908d239524f2c5fb0e72384c4f28e629abf20cc79c49e587ce4d8239cc1951af517eec4e85d10b9a0e7c0ca85fd0382384c3d6855b065a15543d4833102961ce46b18d6b028a4b942f882db1af235d43b882ad1b9617ec6b08d5f1b6e33044f28d730b4e18c46c788d311921cd41e68cae9abf065412994b31abd35866bc85fd0f5235dc3ce85a90dd232f44f58cc50c0a09344698be70d1a232239cce351c2606542fe81c10e7217341cf87ad0ab60cb42aa833102964b9416d85fb31421e7c6f38e63009e0ab4921807915f923360908dde906b04847144739b13a1ad46db87391bba38b402785a70d6e38bc2f78e3325ce484a39cd89d0b9a0e7c3d6855b0aaa052c97285f10e72396c35b91e08e7362742f883a70e72394c6f085a7009e484c1fd88cd314a36b239cc6b70242390cc528daa8bf7100c91a4027804e037403d423b832a1eac19687a906620b6411d81a90bf6359c6ec8e071b72176439c8e0f1ac236046ff88351b4638042fa811d0eca13f470248358b561eac3d493df0c121ad43b38db7247620d47044da38bb2013c4688691a41a4b5c348936a9b0306546b381a91c0e358402787ad0ab615540a5839f0b9a4b9470088d9313a17bc705814b073e15543d6855b0b9a4b947008045032a359c0d48e071ac217643d587a71b4638346c0815f03ee5d8c7048767269d368e2ec85a911d254543038e051c061adca6f8e089b034c9419387a7066252cc08e8e050f0a57fa6b0c3f307ce37fc70085f531391ce60ca85fb1ace37646dc823b0352381c99e920d11a2) (q (ReplayFast.packedGroup 6 0x129c4ab4a498abe52c2044c089149235de6bb83a107460e946dc8aa70aee0f5471a855c9b7336e46bb83a11c960f5c71a4db987420e8c1cf83a51f6236de2bc855c9aef0e841cf8a8509263ec41cf85771aed2f9690790c0949302241d0839f17ca29242898fb0949302241d08db914920fb41ea8db71db129266dc8d9717ca02241e9801714924e346e08dc387b63b8a6e0cbe50742467a6dfc3f32db929265f280890042005c007839f003a0ea4524846f1b7b19046d54db997ca0e7c8c083a1073e45d404483d3073e0f846bc8ed09b6f0f4c6bc4db187aa3b626d6c3ed07c245d26d5cdad2ad136a62b497ac9b0360f4aa24a87869e09445434d79802e003c0404149917615d20a3c14702921f7a5f2c4930112370c2918d96937f0354a6744c1869a625a228c45129f102260448dc3137e1304553c57b0aee38fc91244c1898226fc5538d810af246da553cda9098129ee1d0839f098a298e315842692a309745f24089898226fc0448d810ae902264a88a6301120e7c45d881b23fe547ca7c80970c82569a4a8c4c112a222ec40d91ff2a3e113ca7c4951937e02242ba85730a2615942b38a7b154e25441d083a3097636aa553cdb914ed25465538c770a5e2542553c52f152129ee2b3856507420e946df84bb14f614243a18a9b18ee257253dca6718ee2502531c9bf302636c46bc44c1937e298c04484bb150a12cc53d8aa70982604c6d8c3a1074a15d42b985130aca159c52394f114bd2a9e553894b2dde028440f881b111622ec22985470ae529ee0108017001e007453d8a489b4b02849ff4a63937e298a260c9bf073e13048c04d79b0ba295a553c34b312a566c325854708a113061cf89bf150a370c0448aa70a26108420f85751da2464445d881b23fe547c9ee94f909821ddc8a4814107264452260c39f12a235e406b84c11f6a2a4423f86b723292a9e0448aa7096635e64a8800f073e00740578a5701423d8a553c39f231226fc542852f1b852a1653185791af1298e1cf9180937f02241a58db7137e2a1455385130a6e14e46d28a62954f36dc5428aa70a260d2ca218a6d1b4b132c0988d91903a227426d4aa78a663702542cdb70a262a142208a31117615c46d885670a6e510c6d28aa6950b36dc289956d117636c429b8a84937f36bc0448db70a265f54ab688bb1b222a1429b8db1137d2a166c88db70a26124c1d09443150a295c2b88567154e4eec34f8a91094e25426d8cdb10ae136466db84930a723644a218a569b6f36dc24983a1073e109c6de86271b89371e1b083829b8b167c3d7858d0e3a124c6c8839f1b8a254449e86ff1b5e465a6e2c00f003a124c6c880af0b3e1ebc2c6871d073e371452b86ff232e36048e84dc5873e02846d78f629b6f124c1cf83a1084e36f43138db71b83510c5424dbd9b6e124c1cf83a1084e10a46e081b7035e36f46e1d7d5137d36f624987af0b361634010800f0b3e007407b871d0542364433c80af1b7a5f544db4dc1892636fe1cf83a10c5a109a6c8c55f1b2136f66d78dbc94f7166c2ca858d0b3e251c63b8a7a937f251c00289be9b7b0e7c6de844d232536f61cf8f629b6f36dc6ddd8131b3536e6a6283a1022a60526dbcdb109260e84a6283a31b6b04dc2454db18ace159424983a1074629dc244869f14ce129c4a04da589260e841d18a57093636ac5484d9b8a4e15c2518c34b103647fcb3e951e81130e846cd8da5146224dc6da8493093a129c6d88a27146a244c45d8d912f5e61c4342869f0d4628b4520899501120d9c3e74db59b4a28c46cd83a1074a604c2ba85730aca159c5168a410a121d0c2978a3a9b63124c1a5839f103647fca8f94f9012e59f4320846f144d36be22584492a6536b691f94f89b571a7c2444da59b363694513855f1af236a66c08e4b2449369649b8d9b001e0e7c00e8441014202bc7b18d811ef5366e1a5800f003a144c6cd8a271b4a24dc05780a12a4a206c41188bb121a5564a7c8a31073e3d8c224857b1ee5369e3d492249b4b144c6cd8a271b4e0d2c5168da5146215c445d881b2a4a24da6d3cd9b144e0e841d18da71b5628b46d28a310ace36a26d5c3a1074615a46d4ca4109121a7c51a8c77126d369629a94431475366e6cd8da51b4f124c2bd8d97146136961a583a1073e36442af8a310ace29049dd87270d0a1a7c05c8937146a129c90197c5293d366e6cd857b1462368ec0985709b370e7c6c8855f1462616c2b84d978696364eab785749b230e8c1cf94b108da362632080972a65360626b96149af30e7c6bbce25244902262b394c5011229026bac0332ba5359e1fc85ab00560eb497a8d668c073be41f586029ae718cc31b823e9adf161c2c8867c810f021c0564d6b810e4dea6b3c04b01b60fe403d4d658b5a181a435c3d510d6594a6b1c561313135863a385089abf139c6e649f5869648a4a7c49e5893a34ba477c47b1cb921b606a848a895b015c06c84ac906b015c9d5482d8c4e570a39cc5d7217d194e3d587a90bee0b243ae45cd9ca21da4730457f8c621adc32a445f89fe23ba0cac7ab0f5217d46da404586660cb41988195008a065c0c8819308be0f4c6af85f900e262742e686531ae20fb41f88e370afe3902329c3d300e217e4199832d06620fcc1f783eb1ade15fc6b645cd87a601c42fc8333065a0cc46b48e1b07f2) (ReplayFast.packedGroup 6 0x142c8e08513089e527a05ac2b72a860e841cf86cf0da602d425d893d1481265652f9545131114ee15b8685117247f429d40b5816a0adc24986853042265205ac0b5056e1b4c1a69708885b0d3470140b5905a0adc3699543085a276405a8aae93b31a1424982b7255a159c2b988bb10360d9c3518e28816b297c007801d1c6e02d44c480a71e9926de2938992934f0d94956442d905a0adc3658e050926550c1cf842d139626dc2b3852730c2407c2279042885b20b415b86d30926003c00e84bb08fe02bc2168513132737b4abb442d801e005c040842d0a4e3eaa4b6c52730c125a635182b6927b35e475a482d856e38cc41682b72a861a145578567255a15cc188956e90db3b444368ed8905b0adc249896d056e550c557808909260adc34289570d46128c4d38a3f06ce50bc2898525105a2a8229dc7cf06c20d9c3518992856f14ec49e82b70ac6369a15bcfb1128e36e415b493d9f62251c4a082b6925724ac49e91db0eda459249ec7690eee45b2495d16b23ca1dc48ec42b7856e3ed429d8deb0a263ec44a385751176206c6d3892b0ac602248f58a1c925715d445d881b23d625a4aa28a0090db0f6477742b79f6a14ec6f586850b36163443682b727f2276433e42b7856e14ec4a3892b0d0a37ac7da886d06a20dbc2cd858d2e2a551c33e96fd0a7a14040e5902c856f14ec1b786851bd63ed443686410fb20d4495a894712565e2c289839f0aea22ec40d893d12e20adc6ff493da932551449e486d8a2616342cf886d128e24ac38e8575154222ec40d92031b82022471e52038b36163433d91df0dfe3e3c54a50b98aee48924eccdeb0af6276215bc37b056d3ed66f58aa71f6a05027ebc35f07093ed629d836f1bd6251c49587d90a7a14040e5825122513ec629d8deb10db15dc6d3453b8b361654359853b10d93e963208f8fb0ae15d27b7c0450409364e8c0919f07b246fa542c097025d14ee6f5857b1bd62a146c983d3098e3dbc4a384930a261a142ba88b923fa2abc2b387cf06b60d940e5853b022a27c604489f09b272a146c984c71bd23dbe2b192249b2737ac34284b30926144c4a385751176206c45c91fd1e46159c3e783110a26364c4a34f2392ba5bc452f4a858d0a251c3d38a851bd212cc7914f47a9425512791c08909262abc52c8567255a15cc18889571cab569445d4111868e04426f5c021001e03dc10e89470a4e40e2557c089155d377e0228333064e091c1024db9811236e2533c311026121b61d083a310d9291e1238dde93b3166c2c683a3073e5e2c236846f0ac619ea4a0cdeb1ca924aeaa18021002e0dec6d397b70e8a4adcbba82412e661ca479185630396007400780af004203dc5338deb1256250441d8a469257159428e856f1172228caa481071256276479cc0a130c1299e4f38a671296294c083849d1f993c8eaa1837b2f6e008400b9733027a02e404489571b7247c454389829bd7126c6f54e5f867e566a72dc3052905396619e98869c4f0d347134e5594a612744a54e538112269a727d86b093661a2724c3e71d89391e3c495469c8b4fec0984e438df2387a70ac3d31c29390695e83829c7b52644c14e3bafc222ea71bd7411c3d38ce9298f469c630d5c9304e2f86fa5eda550c089154138b6293956f0add38ae1bd82409c5355dc4c54dc98c56020249bd25d2aed10b66e4842d126d389e18483949c47041cc434e2187160cd270fc3570cda1efa70cc5fd0f0125b62b1896c9c2f55dca1684dc885b189c2164e158a863722706c12b1026217c1c14e0b85e65992704c729215d09e6a2c8278928f02744a34e078cda55f2702c021001e03d2701c2fb1f4937ee1a68dfa9c031c5c1aa829e9bff46042278f729bf7098c17d829e9bf30cfcabd4df784c60bec6fac36905b137ce31386e69be355146f6d25d0ae937ae253893c9bc70d9ca174db786c25532542c3d3074238d41cf8017001e02044ee4a7b81f636ca51ac49d0ae515b6955856c932b1a8c95683671325087610e8a7b132925b61d1839f2909087651a8995043a372400783a3074a007454286db0daa130c49b8a270aba1e9c1938333008a28fc102896d016219440518d86950b15f451acdc91bd5265610e859b0b1a0e8400783a30b3e0e7c00e8995097210a424580b92aa615f42b08679015e18b40da81af0e3a081c6f18a9512ae29644c1849f23e126566e49553132a15e451a87a71b6d28d65138a350b3616341d183a5147e19e43258e570ab926566e48937146a554c513849f0b361634007801d0afa158451f8679015e26524d9c5610f4e48924cac64b01423dba15fc24724a908761d0839f043a12e4213421d9b92087409f89fa843b0e8400b800f043a124c6db8a851c6a392c7288081057e35ea10ecdc907420e8c245833d017253bc3428017001e020409b955d132a04c41af8819103620f442e821f043a0dfc0e3817505ca0bcc4b69613136537ae2b08de9811228fa6f1cde3073e618a6f2c7250f41378e6f18a530ca225f26f1c64b0c9a25c26f0c08912ad377e1b592ec9bbb15842be4ddb89d63c8a6e4c00f07a6005c0408dc89bb30f648884dd7af02242a470d11107b64462386c8e10e193746c0483e507f60fc48b94dcb87ae0f8c7644dc9873e0e84a6d4dc587de3b5a6e0c94b12ae193448f4db787460e946db4db9952a))) (q (ReplayFast.packedGroup 6 0x287473090c1104a48349e890a11b9a019c2808d950eca085c2f78e5c943b1e9c3d487852ea5272e6f380491c2601146ea894b1af600a4156930310624a2c8608e61143a01bc71a89cb26a92876709894b1af6280608d8dcc939748444ee494b929637f24d9c7ab0f4e26ca4e0c0451baa1eac3d3827104ee39843c797a4936716f438e49998f561ea4b62498f808a37543d3827104ee39843c28682931717e4c2549838bde1eac3d4923b0eca138c1e183e30fea39424a5c94b12bb23c46d9494b836a39444a58045064e0cc4009800700ca38d41ec8e2524220a7453d494b929625746d9495f8b0e1d6a4aece13006a23c496980651b9a4fbc71a494b8336379a239ce251cae01146ea83330ab60c9c2aa8d8d041611cc0ee97d0928f07745c949418e0e1bfc62b4923abf204ca48bc4a7257d210619783250535180e36a87be8b37166c3018f6b08923d7a301c44d089e45da2cdd1b11eee112c8c243a586c25d1a1d1c33d30f108763979444801f003c10e894687431ca4aa440b585f2556c95e801c801f15ac007814081131d2c72d40218b56180a00ec33d1b8d005e1ba87da801f02d40078017256e257200bc21d128e003c00b88411296166c05a85670ae622e48fe943d2d3e248a007c0b5256e003c00bc841043a251c05a83a109264eec4a0400f802e0224010800f003a02bc48b80f71e3502262cd9253155d005e00b859b074a02249298aa113060e8a044c8410b3602249298a94874b08744a3856710820e94529891f8fd615ca1d2c21d128e159c50083a50d162664aba87ebadf222ea1d2ca01043a251c9568367074a26621d1c21d128e129c55789ab1ca5005e10e894712be005c05a83a10746124424480d509261fac5578e530a5e5dfa3f5c7a7244a158c29785751176206c7918a672a9916561b489b2802f08744a38a01002e210405a87290faa0db43b3852f1316165448f87a7244a158c4c789410aea22e445d91fd10361fac50b8f228b2b0bec94f40178b360d3c2ca8017294e49f24c5c21d128e2704253985d117247f4504898b1396285e2b3943c941314bc4c949c1843a251c4208a9b1382159cab84a018b3602d4b4f49fb894e26ae1b3988093473eb4b479136931f263c4d189ab13e31494a554841802e16542cd834f108209540c2898324fa02d4007830d0c521b94bcd81c09307166c1a78bb69083087442089831c2a37a24dfc255085926262b38a34930702d41d083a3097612222b6c56d2811247e5508aaf0a5e52ac4f848418b360954007866d30aa617c71b834f26160a44b5342d584ae0b522cdc21d128e260c42098552a86166c24980b507420e8c293891f0ace2804248895d017247c248fc56f1176206c4ec94cd30c121064fd88bb103621044ec891e908308744a3859b092627ec45d881b293202d495b8989108202d44df4a01843a251c05a8567256e26224fdc21d128e166c24989e78a4e15d24c1c59b092602246f080b507420e8c4c1949d23e127661a3813093670bec85749958c9e44b24bed755117525c6313879e92bf02d495b493186a22d5a420c5670ae622e445d91fd103652644be943d12bd1fae54d8a912812279a3c8c0b9293d1b4e0ee91208b3f0dac92c459b874202d41d184888b1b1fac3da453b86663dba1cfc3df07f23b0a10ec0b5043a53ba15bc4cb288d02d605a89470a76157c15b84c3149219bc1cf83a32f1611b229dc7910a76022452c421d8af6087229dc7910b3e02d44a3821d056e166c2c6800f003a15dc05786d30d02489429d80a7299514ee1cf853b1b0e11246c146d384aa25c22cfc0b5128e08742ca800f0b3e00743698a01015e24c40508841144614ec24c89fb0a6614e4b7e8a090eb6285c3978f1892e348944b4c32706660114101495788963df248bca5f01422572369c6d310821e4455748418d3e0ada3c8c0b51366251a369c0b5128e1e4436980891366255a369c0b51082245c52b882d01121b4a48bc0b5128e087429c8d77144d210619e87a5128e087428984990142549440c881d113a20b448b8a3b0a6a210451649178f4a251c10e85130a6614e453688418ad2110e2658443110520b61b082f930991e4605a8947154e0872369c0b5128e0adc0508a59013e508c4b8453b843a15ec10e8d8521710e962b392ad0ae60c4472a40b58a7625a436983a50d0a4ab405a83671ca502d61b682b70b3600842cf801d0f4e0d4405a86cd0cda5a9c0eb9749066902d61a887a7016a20b415b800f30be210412a930b2d4e1b9c14887911c6d210605a82b70b3600740eb833510825a9c37382830f225d02420c257056d14ee36983a50ace14ec2b946d38d0a0e9436982b7105a1a8c4918367016a50bc4ca83a1073e144c53146d3874a159c05a882d056e1a141d083a3093a1a8c4cc83670f9e245c48d884110ca122c05c86d331062802369c685074a159c24e882d056e1a8c4cc83670f9e244c40d8995016a0e84007839f003a02bc04494990da650bc4b883510a260954336820708520db40d58394932b605c24e84a3144d24f612b830d2d4d1b4e4ab849d14b11b3e8c08dc3233d0e9615b9543105a297c1d2849d12b90e9605a9129074a0adcaa1882d0ae622ec40d825313290e9615b9543105a297c05a83a107460e7c1d2856514ee122c05c895d093a460489481370d9a) (q (ReplayFast.packedGroup 6 0x1eac3d4855902fe379c2f9822925720b240cf87870eca35ec73084e329ca4d1c4744229801e1eac3d680691c6a02fc725817f1bce4bec1f185fd00920b943d385591cc61424272876f1a0e34143cb87190df2313c924825d060a32520bfc3e3008a37542d6805d02fe398ca70934726b905fe02e80451baa0f8c2eb85ad0bde08ec3b3988d02fe234415392d7130502fe05f832d1af502fe02480bf0f1a194c6f380691c6a175c0228dd50b5a00a41f3823b0b0e17bc72e95151c7e05f42a094e482fb01146ea87ad0f4e21d443c928b11ae230c6b281d90d6a1adc33d8e56817f01a471a832d1af60f9c0228dd50052398c2eb85ad0bfa0e640a187a70f5202fc6f38773264e1d9c2e68229054e05f49b588331cae20c441b872f0e564a2c2c28d1b0c8a230a114c0691c6a0f9c0228dd50052175c2d687a90452117c399841729ca4b6496a445f90661cbc64f441783b217f42e6876707ce01146ea80290bae16b41cc81430f4e1ccc39694e510ea21e494588c911ae05743228d6504e2395c35a927484531e9c3d48d1b0e6232720bec7ab0f4e170c38e40bf809206646fe406982fa392c05f80691ca24d9c6d940699b6601146ea85ad017e05f4725855b0aaa4cec2e292b11cae11040348d8d08e207740ad882911ba15fc4774069817e4ac403484611c7e0fe46bd811780ca4e32034c0451baa16b405f817d1c9601a4731855b0aaa045c1148dcd082e36cc99d85c5256211c49ab938d1af603e401493ac882f2094945920d11a64cf4a8b8de71cc205342e48582845305f472580bf3096161c99d8db2822f0cb46bd8db3017e01a473190d11cc24ac4a8b847d08c2235c6ca93511b1902fe0be8e4b00d2398c0248e2504520cb46bd80bf022e394420b845f1b99105e20b85d5008a37542dc8031009a15ec03d8db30a861d9c30488d324be4a2c1d6950d02ba028c0ec8271243a363220bc5d5008a37542dc80310f4e1fdc3fc928b11ae0574a8b860904e239843b38682817f37f471f832d1af608a420b8d8d065a35ec11480451baa38942dc803100d2398c02481990366379c72885e3017e11046b390a31b2a1aec2438e5c817f01a473180490332379c2f181b31ca208a4712817d1c961eb43d384730892395c0fe94d90d02612c2e18dcd0b9a02fa239c0451baa16e401887a72a1233f485181d90d6a193433f8e56882f38fc712855b0aaa025c06e844b08da2c4a196c32d009108a67128049045239441f98d7b065b06c46fe42299c4a05f47258049045235ec1f690c91c7d08a60db804882fb01a4731832d06621564289817d1c4a08a46e6850d09d201c46f382e3056a32541f783f11ca24f646bd422980d2398c0be8229032b06547284229808a375471280490f561e9c2ea876f07de135c9658e611b66234c14980e710e600ecb80847282fb144c0348e63008a37542ac81951ca216b40be94e111a248341148dcd0a1a4cf40388de6845301a40ca817d045235ec0228dd51cc639442d694e111a64a2c014815d04e236cc0219318845301bc9cc417d80d2398c0ca8e510ede175402483fb07ea35ec71f847b082e11f472e8e571b2a363c0cf88d11bce483410b805502f906560248117836637f2034c0691af601944ae4069a73e373402485fb023a392a024ce13129635ec03481170eda394402481951c6a4e7c5004195808a37542d6802907ce4c9c09088d31c964a2c0ca4049808a37543b68e510b5a01a408b80491c26252c6bd8e630baa1ddc1148e3507ce4c9c08d88d11b9a36cc96b80e7279e53923bbc76d008a252c0df42298eda398c114879f00d217e4936984b2ab908a63b68e5100d2045c4a58d7b1c2601146ea8777131638d44c7814d11be160c9368e4b0b86070c114824d07f6395c72e86b71a21263e02281be931716b401483e7264e326c174909891bf05343bb876d1ca201a408b894b1af6384c2fc8583309617246e68e25055e0fcc64d47778eda394403481171c2601146ea894b1af60c9c1988e61053a09dc62a8c3907ce0fec15781bf1c6a392c4c58dcc8edb384c4a58d7b0eda0484725476d80d21db4731878913311db60078e13008a37544a58d7b00521eb419885590eda1e3c73090c1104a48349b88de7029a4cd23b6c00f1c2627040348117129601143d687ab064e0cc44d9829d18aa30e44e182ad055e379c6e685ed3096168c71a85bf13b9045e7098767022e2664731876d1366398208bc7671c261e9c3d48e510eee6284ba98e6080d301a408b8e350bf2252c6bd8e13023604846e6984b1c95045e03481171ca206746fe41179c26252c6bd8117140106564c7815c822f01146ea85ad129635ec1f3806900520b5cc50932711a636cc9458fdf02b901a61538e13008a37544a58d7b00520cb43d483311bce0b6c16c939f1c6a4dac418928b218204847308e4b131e14040ae93950b5a3942024ce13008a37544a58d7b00520cb43d4833100920a9c0ca80691bce0b6408b806f1c6a4dac418928b218204847308e4b272a263cbce8e5080d30cb40344195865a0cc416d806d05b90126709894b1af601240368a008093003c02480151c261eb42ad85551bce272c7318a1d1c6a01bc0ca89d525ca373472586230f4217241558e5111be389250ecde70bca272c7318e13008a37544a58d7b00521eac3d481211c96) (ReplayFast.packedGroup 6 0x38de0a78151069e0cd2714c67706ae6032711c36d06a248e270ac5392c71382e2ce858f029e052cbcf8679041537fe1a7800d029e052c00d82552da660326fac14d002a007c0a89737023137ae948982a9b43239c50f4a33b00e28a642e89d1903647fc4e04077827e01da4dcc14d001a00540a59269057126c626295c692d705340a88df49273554c4fe49338e6e254203bc077029a054449c896b06e61d1449989b11c1626e44e491eb0ad220644cd91fd05ca51fca2249b1829a05444e38dff14de0d0c28d988702020c1416c49ad8a36388a4b5c077127225ac4d8833f0e1226b48f58e152f7526c603b8939138e37fc4f783432f7647aa4b5d615138e370c4f74939935e2864abb8709103a2274a488a051266273470a8da0926705340a88373022a1d2c171470b860a18b43ce40af86c238a4a204077815e15ec29c800d002a02042cb853507a2163c47f801f01f601dc41389b080ef15ec29c800d002a02042cb853507a2163c47f814d0296209c49980771d0a3a0c73d8e7d1d0e00c42dc938b1466105c3148e8a80ef14e429a858f001a23fc00a859707a202042bd88271452132c499851300ee24e44da8e170df21c2ca19896b13a2027c78749d1829a052c06e8f0b1e063c1413b84171e121e547894939a04203744da8f0c904f209c49c902107da405a49cc3db07c24062413ce851d060f5474340af803e003407a80af0ac2163c1a189d11bd626d4aa989390776209c2948a771265209e0a6814b1fc23fbcc438e451e22406c02c80a70752209a71ac4c909b537ae09f82f31259274600f800d01ea02bc4da89d12aa604fc71a80a11bd538d6057801f001a03d409f8e1505ca054417989cd1e22293428d8a0493a3274480a4e33897e15f24e8d55306861e9c0a7815113a2027c050896f06ae55dc19a881b027e0d6c42e837f13f927462c7800d2aa60eec4da85611e223c2c53b800d002a02047328079027e0c1426b89f71b862742712c5291c8926d6006801b015a494cbcf451faaa619f2057c51f015e0b940a88a4d05ca26b471283511c29147e09f89af003e003407a80af23d6206c80a885d0a3e551c4cd89c88a3f1e1c3a59433135a05e44b040af8ac215f44dc8925001a005400d9553097226d405789b10102028428f80791cd5389600f800d1c0e03d47129014934b0ddc4d24e29921a2194b1d4e259c0e38541b69239003e003453d4e1585d20bb44d74e07801a007c0a8814b2d9138161248e069487290c52a89fd2aca296a701c5e5018537fe4e382f3143137ae17989fc9bd30be404f897e9bcf19643ed8321065649842a9863e9bc31d4c3ea4dc385ce5a526e0c183253d36e659c8b3d0e622be26d9d89315762b043258ac49b4f3f34743811b201536560028b169b1f372c7614d87847e5df43f44d85978e510c5e240118022001c0574d83878e544a6bdc0a13099152e09783a9103e2074445889d08a6152c26d4d7986be48aa6bbc81b23d507560ea981c9acf128c2ba4d5f87521382694c5bd24cd038e0f380e29a0f288c3ec4d058e0e137262bc7530e9a1612627d6b100164b4a5c9c09f2d0d2abe19f943507092a9e1b0963a954310dcbb94a9b8a560be4c43499b867a266c00e4a9586c21bf619c86fc9523158453bc4b90af929b61aa87c094c715843ec8a230fb5297e19e82f914b34edc0984a578d561a942c2402787da009a529c029009e53fc9d841ff83de07fc19a4a498bd21bcc2c24a41813a250a51fc7d924721db251dd2e3265d28d61ef84a925e24eaa516c02b07da013ca684a2786ae34a4ac292610cc21612511c5ef24c218cc07f4a1d85e6572c0964a018c6617c42c249dd8a72189c3cb49d58c521b924e5c81912022706a8f94f9012e1904a8e49b3867e505490b8df89333132c2b284ee931f1d84798875a801f003cade498b801e5b8a4c1c00f2fe92576007962e9297003caee48ef801e3d2a474c00f2ed11b0600786c091bf003cbb646a7801e1a9a464c00f2de921ce007971690e3003cac34835801e54a2417c00f2da120a600797308ff3003cb7b47f7801e57d23f4c00f274d1f0e00795da8eef003ca914773801e599a3b7c00f2b511db600793788ec7003cab3465d801e1972396c00f2b291a5e00786968e57003cac74653801e52e2322c00f295d182600794c68bf7003ca5645e3801e50c22e6c00f2609168e00792fa8b1b003c3e140ff801e03fa2c2c00f0b45008e00780228aff07f43b14555806200cc6b584412a120eb40ec8871243a1fa49d645418baa5402239c3df26c620d2230c2ff253d117e2ea85a92785105e2f2805d271655e46b2432d8ace163211dc039076908a61b0974d288906560ca822916ce192c5b642298ca2193462f419598c62dc43278c7a82ff010c0c0417d96e2510c5b740bf9a365f5462c4027a1764bd401340698bae3592033d873104901260ca80691c6a01146ea85ad017e392c1f180491cc613943b783be809305fc72e80691c6a02fc72583e300921ea403386531bce08ec2c3817d0ebe0a9c1658d5f106505f60348e3502fe397405f8e4b07c601146ea8dfd0bae012427188ed036205f40148d7a80cf0f8c2eb80451baa16b43b3860911a24b5c7ee937d1b6637346ca80e70596019c41781191bce138c0cf94e51af505fe0348e35017e392c1f185d70092)))) (q (q (ReplayFast.packedGroup 6 0x6e24c3ca05029e1e9c0a8833506fa270c2b08986949f0df44e185610f4e053c0a88a4f140a0cd41b98a69130e442a527c9b5001a007c1ab835501ea405450ec01f001a03d46f48f1a93d319dca8e49d781421f246d08a0e93930cf450e49c7941e26443458a1e9387513403b49b9829e052c1a882030cf5265e3d38e22930f0c841ad837706e6498412c8677067a0e1442d885d23fa206cb1e8997149e29544eb970714b525fe0ed8df5069a25924b1c35305fe381a38ec30305b50056006801f002a258c07b897f0a6a38fc2c785a10e3a411a4bfc97f002a258c29a8d9d05ca0a3ca21836106ba2a8c4dc875713d125fe00a89630a6a36741728dc092c700544e18987151e2a5c4e3814d02a225fc4cd8df512c60c8416d87571391258e6c289631b0228dc4eb956113c5361619e89db2f7125fe4bf8a6985f229a24bfc14d02a237d419096db05b61d5c6c2897e9b3b163c006801f0b42052c07b95fa953b0dccaf949c7951e261c4e34a97951e261c4e38a8f1386076a547c987153a0be471e4987802a261c5478a6f867a596a4c3c0771386381c1a98321002a09045378383130d29be00a89c300ee381c190835304820e0c5379561152e565c4ac4d8586ba0d8408a89f293730b942c7800d003e168407b871d1372551c6ce8d849c7b00546e0c28f151f0d841ae8aab1cf627ba537ca5b1b02261a4e1c2e5057125fe19e89db070908a604f80a112dd076e1a98df4802b076c114801512fe276c1c3497f940a0bcc17c89c306a625fcaa18a8f2b2e253251bd7b310cd271e71e9614937305440a5939684431e343c282a0802b076caa181db06f616841be80770f52163c2cb8151001e02dc00a801f2e66548411081b8845308a403b8a6f146e271c71f89a98996385a114c1db04520d4c502422984522a744cac2f90573396c1c3422f85fa3702114c1db14de005400f8745023227bc11481071302003400d8953015a027c78e422986fa02dca90822f2ead076e4ca807703b60b947038353057226a453789810ad20bb44f789b90e5208a24d4c2b90707276cc0342b9932a01dc0ed82e51c0e0d4c55589870706547c411890d0572219c54b42b9801a005431497ed057209344d489590102583429c86512ac2296a6fac151029629ceac8829c83b7265403b85970b42076c3b282ff1c0e0d4c4cd89c99b3a261a1c1c09f12b1076e4ca80770616007c00a899500ee26e408c8e0706a6076c4cd8a7283b70cf40a6814b07062aac4f989870f460d740839069209e4164159837f10b62174429881b03b6610a1c1c361067a052c1c1885b10ba47f440d940d13de258c4fa951f03ba42da4dcc14d05fe27224cac5970b421d6c4dc899506c20a3c0a682e5139337d416f49958b42165c3ad8aab1546265417c8aa2932b053c0a58d9d130e398440d91ff2a3e53e491680970c8226544e44e61867a05340a8885d07060d6c16d97bf05fa27226ced5cd12b126e64dc8aab13e626cc55149dbaada21724dcc36113b6007442d885d23fa206c4dc92012ad229ba4edc9db14d30bb44f449db85de27bc4ed872f28ed26e6534940d13d126561a9820a92c3129c4f3492186ba0a3a48ec58f0b420bf4182871e851f0cf452c41b9923a26540dc82e50cf624b4490828f140a266c4ac4921932a19ec48e81b90b1e16843918925125a0c143c38077124e250c1ae954712b2159cb1d886390c622364468d9a923b26540dc82e5001a053c00f801b1cc226e44b080ad124a03d448e836106be256493c8920923b24740a5837f1e0e3f646ce900310b6076ca0349b9932a26e473081b905ca0bf4493835d001a007c0a8814b01ee0a8cbd5835512a539ee1b9814d02a20454a8249b9937226544a641358ac604d2731c5250ae139864ca867b1259397629598869cab085c86f496186720cec4b049b983720c2c03b89b8932b06e433d8995061601dc0a049f78f1a551a4cad7c1132926e633d8140932b27dc0dc855505ca26544bf89e902f3396c0bc49959caa1e9c4ca835524720d6c4fb81b90aaa0b944dc89632abe396e6bb885c937339544ca83550aaa26e272bc77b28560e1a4dcc5970b4228143ae96eb001a006c05689b9130d39564fb81b90aaa0b94ae6897f12c626cc4c04a818ac254ba51bca9d0a4229ba502c7a906f648e24fbc00d003e03dc33d8965001a006c05689b9813e3c1a4cac555037219ec187455583720bf4006801f01ea401220ec33b013e28720dcc9b903720ae433d8e55083a284c4fb862b084a104472d82f1139a19ec50789650b3a163c0a6815106e60b6409b81152a26281433e89fd0a42265220ece55137206e415c814d0296395c17682f9146e18ac20e8411084625345478a8126aa422486e90df0b72129c24f85551fd12a060a5909b222e4434253849f0b723fe42aaca8114aa15549414e57937206e415c814d001a00540a580811cb618ac20e84110846253472b8a8e9cb706e415c800d002a0204212852b220d395e8809103212e436cb4e91049cab06e400680152735394e1c1942b0efd19ee1b68dfd029e054433d8351066919ee91c867b13020d34bea89608cf719ec7298f4d029607748524e53801a60a271fce3d153a1c1c4e34e3d8e121bfc4e14dc9af4253e233dd239226a19ec1c781b88cf70e3c2ce858f0cf6003400a8dc90571) (q (ReplayFast.packedGroup 6 0x344c547e9801a260a3bbc00d30491dce00695b68edf003447741f5801a07d23b6c00d11d11d8e00688de8d4f0034353472d801a2322395c00d10e51c7e00688708e03003441a4697801a20ba33dc00d1051197600687f88ca700343fb4645801a1fa2304c00d0eed17ee00687728bc700343b745a1801a1db22cbc00d0ec5163e006865c8b1b00343964585801a1a5a0dcc00d0e55053e0068652829b0034322414b801a182207fc00d0bf503f600685e281eb00344674077801a163202cc00d01fd008e0068584803f0034011401b80b24db200ad3770f810036006814d03720d3c6fe867b07165a9a006c141029a052c0a781b9001a0d5c1018e292f3d00360a681b901fa37fc2c785a1003601dc38f80151432165c0a6800d003e03d4801401b81fa05340dc800d029e052c00d91fb2a16489a07ec015027e03f22cec367240d165e5098701135d03f649680fd0b3a24b407e8a19029a053c0a58597244e36248fd459d943201dc4ba41db838e51220a8c0a72c1655120a6c15103b61a8c0a6814f06ee5b7a116c5352ac1076e0a8822d03b6167443182451432083cbda89a5124a2aac06a891c924b05340a7856706c20e1442d80d523fa512c121491d829a053c1bc96e090c716740a8824706fa254a2cec92503b729040a88245045a076c2cbc01512ca283c49695971431076e125815190c609440ed8151129a08b42cb89cd13e627bc4c689e3253a005442d89df23fa285a2cbc141045a25340ed859d0b2e1acc0a8886303b2168400a89c7143e24744b1897f0616284c3ae941083b7076c431822d027e28141a9896380ee260248ec863045a094450c41db82820e4451d415183b60e44502815083b7076c0a041518b3a165c4a686b310c608b40a6815107260e341c8896b05b6382c09b8aa083b70a9c43181d9045a05340a5896303b606c448e82fd036638fc87e8ef523b2435c2d685d914a5260600a8a1912eb25d450941db92c6218c116813f002a286450981db12eb5efc4d7496390c6258c03b495993b64a724a6c25310c5250e32086dc90c7003400d886312a625644a18259125a25944c88a0b28e227f4056855f098654c432093ca9287003400d838d072204fc91c80ad128625344ba495990c624944a9c22d001a006c4a98a1913020e341c89239015a253604f8d8c924f149c19649258ad6003400f814107260e341c88df514f648e2431c22d06fa00540a0422d81fa08b41c6892d10c6253417c835b051d218e07e822d071a24b44e1894306e60dec493895905da159c4318386845b08b407e899707220d544968d511249265e3d39238845b03f41168997125908b617280fd029a00340a8837d1efa08b44dc92c9129a0b6417789269efb24b417989249eef0ddc50e46c186a21b027b7c5630f89257637286330dcd05ae39792010a42503a068c16b12b9032e06880cb004623a4b264f4b8c520934169c1c1006e06ea166c2d3059a0cd27a4c26901e501a61f380689e8315441e38f23a59e3c7609b850a9e2f1e6c3fa87a09d6b092491b4e7d8b7a16ec3de4e7b8016001c08c4e61889a16cc0ad95bf31113906c329576933323a4aae46d38da63d0228ac515133107fe02281fe9c7b102c08b421d8ace08726e5c3e51b9536fe1f58dbe9c6f0ba498749b986aa26e2524c1511491388e364924a9c0f0d3cb81453b864e14ea2c1c14d0b0537560228dd491630d7445848f9868e23e2081c319020538163d295508e5b0dc43964de9afba564a4c5c871131522ce19c88b29b830ce47a44da18b76573a6cec2f12815361617893c49a0f0d24ac6477385fe1dca65ac3632c312d5e2dd96a895470114ad64a9784ae2d5a108c35704211fe61ba87f8951f315c3ec4a6986a20dbc52dcd07256d29561b78240949f39042b84a3b829e05443d4836f066928763d38cb493af0284a9949b982a2052ca2f467b9c6e19ea4dac567294124e61ab8e0481fb03f44cb81408aab0d0ca92422d82a2052c9c7422b878e28ea114c293061d03f64da8555132e24e47a682290aaa265c49c80fd141e26d4115925313fa127c7b9422b936a155407e8997127226e44e18a130f4e16742c7867d04b208ac1aa87bb135e1c1c7c2422ba47208b411595629373270c2b0858f0b4225be3de8a1d24c108a62aa8997127226d41148f4c9273027c050896524a627f228fc64f27f908a62bd8555132e03f450789b50ac208a4930835712ca027c7c0864f127108a62bd80fd0a3e0d5c114451f8b3a163c28f42298aaa265c07e87a724720d6caa986410b3a163c33e89fd048a264450289d681fb04fca1189b5137225bc11485551386163c006801f0b42284c4d7872301fa1c1c78b49b9a84615544da89c30ac21e9c0a8814b06aa58fc11497c1053626e44b2814b02a20a6c1728597029a053c2d08347097a15f4289961b140a621c4e6875d1e0a0ad478c49b9872626e24b7c9c30ac2163c2d0866b0e461ef22aac555138615842c785a112de19acb1f87bd143b0d54391496f8aaa508c50e838710ba206cb1e949912dd28764e18a690aaa508c4e189b50f4e053c50e8a4386aa586a4c3c49f23de58f22aac37d138615843d385a1149e0b941c3885d1036261c19b835706aa0c3c2aa82592aba045452a926f2a4a290a52ad553086e4be42ae4987936a053c0a589870406) (ReplayFast.packedGroup 6 0x2a4c253870b8aea22ec44d893489bf21fc54f445786ae494c1d997dd0b921efa1ffc5c907650e7629382128737084c1ce839b0f4a159c293889087331a9446442bb8f4e5d6ca9c83550e2e15443328659147e168419486f70faa1a640a642378e8e1cf4011421384260aec506870b0a562a0c28d8a61046e2a341b0828f0dfa0b9417689bd0fce27820e9c1d30ed90e5e17d97708577084c11b8a8d072e0e741cc8945000a26f407c9577103220741ff889d14c2136c26f85130a5614a437c8709150628bc54483c706a21efc80b854d2fe200e4b304237842608dc10984570576283222bc21308ae2a0c1098a191512551c39d837b0ede1c04aa1926f1496561453e899d022225da22bc21308ae22145304757904655da22bc45704261f643ea832906420dbc1bc8a0d133a1d5c1098a1915121f042a885630dee292c3df821314322a24320815112ee19cc43147578426115c3ec836f141a4b1c4f087d514322a2437c8dc30e5a26f23a1c63524c1115e109875713c21d0c541875314322a241cb839b14421a9441a8a11137a0d54b7980ff105e25dc3df8563068e190452580a708ae3e9c4474a118686097438382eb286e2842512c25d05d6506a510c213256e28343a18a830eae278472d83a294371a4c6f34a198426251400297d5137928561af87c894230e5c1ce84de940f0f1c21b84b3091127e68fe89f8940304dc24749ff8ad2482a4fec14f027927e61e387cf0f9a1a1439489fc93a70dec34b4967ac4e109c1d7871e926b0e5c1ce84da925f433c288489f8d32378244cc35d149d02ee1bd8757017521fe5388a55143521f6109814089b3551c280850723490ff639783fc846f00144a24213827e084c49a8a07046e27e428b8397073a136c44c88a110460ffc510956913b2286c4b3856104210ffe1ce839b0f4a15a444143fd85ee1dea109c13f10fa144c49a8213139e286a109c3fd126a24bc49a823713f2126425289ff042628421fec93510fa14d450a851307fe286c49a823713f20e5c1ce839909b6227c450887f10460ff44ec860112ce508c50843ff926a08dc4fc8397073a1bfc26c889f10fe0ffc497487d926a08dc09f89f92aa627fc4e9813f126a24bc09f89352aa627fc49a823713f214a443e49d3893224ba43ec935046e27e41cb839b01420ffc43e8452929f06fc1c981bc89c31c1c2704213886e130c2af866b04265fcc3de803f268124d650c8a01129e24d411b8a250a5224d411b8a2500f20e5c1cc89d2944710dc2af955d01aa558c4a686af306a140c50fc0490ab9286649a893b140312d42af894f0af91a7e34f932d097a553c2be97af0bea521a4e9cee723124fc48d249358e16253c11b8a190a5224d4500963d0a36124c40d8a2b0afa21742a88561298628f46fc89d2943314a42958a3894270d7c37e43ff872e0e6403c83fe93d70ed41d98007305d278e03c8e0c91130eccbee85c90f7921f643e888891670de43fc48858a321c2a2a7c107116508de25c854f1bba22142a782370afa3d0428d8a70938b06cc0d884308a9f153c4a7c5130e1524fe3838e16910b153c385c397073a11466c891ea846f08dc28989ce846f221438582371e6a15f4228893f1e8229d2228c94f08a238ac49f8a449343217494e494f86f638ac49f964114c91f9e1318a4c846f153c4a78885072e0e74a218aa523d6207440d889d10ba137c38489c506f64a746fc89a113d61d5c3f382632aaa045411b82e2929f24fca218a6a927f146c4e7492985de5eaa442c3830a9d1c2e509854f110a256c1b087a3073a0e6c4f1894f23d60a3cb0a881905da1be444189290e161d2c2b4893e93c7153c29589e29427153c289853913c6253a442c37b0a9e0e5c1ce91eb103a208c44e890d09b654f428d894f048224fa2a7c13f125e12e42a7813f06f622146ee8a1b139e14ac28d8a150482281a4e7c397073a3644ab448858a9e04fc1cb839d0a2614e42998a15140e136c450881710463614ab48131139e286c19b89de8a9f04fc51088850a9e286a228c3970736127c2284a0b8a72554a2a7ca0b140e15a43d1839d0736153a505c4b90a660f1c5054a0f887e109c2178039029d282e2be85511e45221609f8a210f4a158425c839d073615f429c8533142a281c2b48885072e0e7429584da940b615454c4a01872e0e6c6d2963c803b0be400e49fda7125b324f9c55f1c65153e2a788831046272cb7789fe93df192ca7c44518c9611424f1c397073a1bfc975953c93bf0dd43fc49cd869a4bfa4e3c183060a0dc49a697cf0485270eaaa93c09373001458449af800a2cea4d2c9a523220f6c8d349a587e60f9c8ba4999931249742aa4997869e2a5a4a8d5772d7625424c8c3392cd526361a592709217197c011488d8a4e5104a23890b0a8a22324c5c2e905da311a4c1c06b261926062b087c492ff00ec6b54975848a3a9a4b5c61702be47ec5ab941903a21c4401146d58daa49124b2d56912c7149c6f649538cde0afa46fc36f06a2158c46f494d896a1c9a496cd9518a124963258aae923b12d49dd48ef894e528a474c6332f311b062e186350045003600686c08197003406548df801a296a467c00d14d123260068a8e90e700344cc4871801a2802431c00d14ad20d60068c56905f00345114829801a289a3fcc00d14c5085600682148fef))) (q (ReplayFast.packedGroup 6 0x23e46a189518ace36ea4a1c965094e21fc6a18bad1273159c3db49358ace0d2c5ca86271b3622e445d91fd23fe1f3c3da8685128523be3db95970ace350a377cbb316aa26ac5d64397872e49bc0b683970dde5c946a084a71a8a617445d881b0a5e2824a4c8c6d176202dc3428f8f0c82057c1838251282d1bbe60b874519620d8cbba872902da5c946a084a70dde31b44a881012a4202e48f88a8717611bbe3a287dd2e4a0db41848a871a8205b460b84a71762071c1a391f1022219ec5c980b91a46188c0b396570e321904a9081bf2b324f321cbc16d1a920e5c6a089fb182e35042538d490ace1bbc12385731176206cabb8c6d060e5dc21cbc16d11de24d46a48567072e31b4a509576926b1274b188d22872f093c2608d450a5e52ac1cb8cb091df352460b83670ace1e940b6893518da2664ab895771a46351440c88ef23fa09543e786852dcd24d60b68c1706ce159c3d2836d069a24d46a2852f295652946588bb105f609541ca493586da23bc47cc2551c4d23be60b816d1762071ca4c8347013e2064429887f18da23e412e8cb10606095ca5f487f86da0d3454b47b78a4e5292377cd4111de2ec2308c867242e557a26fc3570ff107febeb87b682db05b458381ff06f6137c30881ff02da2c1c26f8b330dde21fc55e46ef966607fc0b686ef160d249eac2867a9193158c91784370cee157437696332796172494a888f8016135233dc7d90e761c0226fc16d028107fe0ff8b350ace2cb426f8b3302da2c1c1b086fd15ca513452f8b3089bf137c59a439b8d160e6a26fc16d07062c1a166c35302be098c539416d83fe137c09f8b2d0ace2cd49378ad12a862cbc46f8b2102222af424d836d0fb24adc35282cd0a4e14f44c99039236e2b940e5867b259205b473d44df827e2ccc0ff8b2d0ace2cd4b928b2f09be1c7455e44df89be2cb20b6c34f1e620bec2f1816d2bd1137e46482cd83fe159c5438b3483ff07fc59684df027e2c1c1668b3506f618464ce87f8859b07fc596813f160e0d8419e8611165e221456882cd157a5d1c915885b164203548fe944b2ac50b360ff8b2d09be04fc583833d0c222cbc4428ad106ee073450e825b06ae1e9c4478b31003a0be442d920b23fa1a14a22873101aa557457b82cd0485223ea26943315ca1be41798848910b0d848fc943c8c23137c0ff8b2d28462af409f8b07067a0d842b086111662007417c885f2ae6482c3f68b210d0a130c33595610f7a1b7428986f91c311846a2686fd15c9137e59981ff165a137c5838611157a0e0c59a887f90fe2cbcaf18935110921fe464948115a20d7c3a28af710fb0bb4147470b86ee49ca308c611166a1bbeaa18b2f30b228dc1ae82f915ee1d14598461183fe2cb46c08a331641137e0ff84de88b3194449342b3a82a496c731421986125dc20ffc21905662ccc3d3835724a62c8422c8b3506f602dcaa38611165e55d445d88c510362194abb8ae52de61cb4352865d10c61efc51f8af70de62cc40ff83a3053a0c1c583461192b6116610c82b31666494c5908459165e55d424d88b923fa50f456881cd06ee2874aae80d50b3a2c1c19e98268b3b381c523806d0581116610c82b31666494c1ab866d1c3e116456881cd06ee092449c8eb5143a172c01e93070dde161411f445985662ccc10c866d24a62c841b3859d0926125458a861115ca55dc40c881b23fa22ec3e78e630d0a116459846119c3e19b4b7987130e3e1fdc30886dc8b3b0d9c1598b33043219b49298b210ae622e445d91fd10361f34abb8ae52a722cc43988af70e162c1c19e92be85670acc59a887f0b3a2564583459d85662cd41a5859d16426254aa18b2e8b3b0acc59a9547016e21f4597859d0926128458a86a512aa206c8ff951f27ba53e404b864108de0ebc2d0888e90fb08641a782b3166a0954bea972d15ca0c24464459d869638b2159c56b05662cbc2ce8ad1028208641a782471c0e48f445d97d50ae22b941848fa08b3b5ad450b42b3856608641a7836d04aa0e54bea8ae5061210b45988fa110f9086655e859d160e25e459a8219164235e439e8ad129022cba10cc979166a16745838abd04322cccab5899d86aa354c57249798566167655e8219166625e42ce88df1669167610c8b3306a2615459785630f820db43d3859d15a210dc960955c8b3b158c3d381c70d16167405c8437258204f24bccabd164255144bbc81b12ab22ec6cd421992aa08644add5431669086610c8955965e1c76b5c88668433360459087a3068e25e425b963123fa20f45688367038e1f3c4298685270a02e410c82b3928a2c1a10cc3670f9a08645989813310908661b6825b0e52071c1b3821902ea0acc38e8af69293189c986494586c229ba49dd53b105124d61a5881b23fe566c4e08b209193510c598488f8dfe2cc2442c9a115a121fe9378ad090fb52ac57b482f87a2004c26a473d9c7655d2385c34d0f4e4fe459685671cc622e445d91fd10365514b0d8abd039a2b4450b89bf165d137e09f8b2c873b09540c2439b867e487a109c87d073a084c4e784de84270e6c1ce82130e16237c109873d093a126caa189488e7b084caa1893b094e29421cdc39d0736084c49a88a11136208c45d812f0aea256c05084a7140a297226fc37d0736084c556873d0a5e147426f473d87362ab410989552a86) (q (ReplayFast.packedGroup 6 0x557406a816d04ea335c9378ce30142127c2b083570c92498425c86410ddf2024665464999c604040b68cd704ea0ddc3d38357039a0cd412d8649188235fc1a1855505ee20744098847024e09ec3b58245224d1926673816d19ae028413a87a724361bbc644875f00225fdc7b8464381423384a268c410aaa207c40389808bff33845f782750282335c5478ce70d160d9c0b6849f140602843248c410aaa206440f881d23fa201c3f7889d1302338ca1e87cb0c8617fc2a288c7148926062b08a1113c119260888b8906ae02845478ce70d160d9ca268ce311ce19044c086f9025e14ac3244a8f8ac208440888b888e5710dc966872a92e705344b94197832e08f2546d5850b412a262d092a8816b14bc05a4a838e761a9a53ec0a30c9e078a53dc6f101de1352323c6730cc2008a2ffc5ff0c8e1b1a321c6870c861b0a53acce72fee3222456c5af115929ceb77925d131129c6b56891492031a2c0e38e05120129be2ae86f509a929ae6ba930691df0d8447748ad915a4e0a534c16d016628347a64a658ffa22ba530c57324b6230252ecbaf0e622dea520c25317a507ce0f481f3066928ce6928d210e623282506c0a1013e2e7a4cec4a71a3909d613a8a0d19ca28cc4ce86b1128a3522519ca3304ea597c60b4a3384ea283467249b78d4612f44ea499d84ea05b45068ce51a4658f43e4881b06c20d7442e8d4919620e1c3a282f91a8925e63278f8091bb18a43cc4275872e25e446e8275141205b4358899d14ba601c1c382f92a62565c6a386411a8618a4261824d0dcd26765198bb292f3282446e827502da49bc53080b32aba033c3b689b7103621744bc8387300e060c17e82f914823d2c4ce4979870e601c4bc4a61a4de05b453091f3173e2dec1768d7a947f0be41798c6a91bb09d46108a3f072e09d446e855f096a10dc51180d52aba544cb9480ef0aba1eac3b1867514c70ebc7994a3f872e09d451f88dc94c30d841ae8cb2947f0354ab149bd8f564a8246ec275039a2374124927691bb09d4504816d2bc60e0c5204275941205b41cb8275147e29445aa88dd137a2976baa885c91bb47ccae6835d05f22f8c3a28c148cab1954456c8dd1159295e2f19546911f223c47f4a3f872e09d45048a5713a221744de8387147e0be460a4a57941209d41cb8a5194524a7251fc437096a157c3d48a0b0afa0dec3a2855d2a8e391c3c6867b0e7619d485a84d51e6603c491a81f92d4509d6504816d072e28fc52889b7103e206c41c885d2a8609d494e8c0484eb295c51798071765084e1098274915b084c45648af842622ba3f0c2130fc1295e4828b5494a305b4aa18a5114ae3014ace8d2094b7073c3b64a57ac7a206c42e8a15182a007460c4a5194a20e0c6924a5194a23064529c3610f912946b1e881b10ba207c40380a1067e0d7c37e8a2106fe601c6378d0905ca0bb429c862714961e7c99c8cb30e321d243fb4a3f941205b44ac8a3e8fb7192ca128aaf0d0a0d6c3ed4a09941a28220ffc6e70c82165c0ff4a4faa3a50e49414a4b8a72525a1cec34f0739291629584dc9483350c63b8d24947f304c63b8c04947b0954b964a3b8092433a506c13f072d28261cb8a09141928e62628df2945f071c6834a19814212642a5c5290a9528265048a190986157cab085390a260124ab4881d1046227448694f914571904513c4371e6615741d38e34943305b466b8a191411288603c95ea94335bbc411890d27ba1be405095330c8236045c497d52a7e3102506c39702da338463b8cd70abe12d44e88805141a025c5088ccb141214e42be48c78426284437486c50baa231ca8b4a1180f25d3a506cc7719ae36f4a8e4a09a886338a404c079094a180440480e4940b15ec77349e78af646224f0cccb138314e453b49bda53a601c60c49998a8a136a4bcc2f318dd23be1af8c18872f0e5c0a046efac2e486c08c4397872e34f40b680052faa319a1cbc6ef24de1bbc1cb816d137a0db44bc88ef069e073412380d52aba16746fe833491df23bc5d68999175d25e64e0821912f22704123834f247a273e45d89e68433091c10c49c191de2eb44dfc4a712c926f6377839702da1c04b18968b133a14bc4db881b117615d42b8849d0ace34924dbd4992dde2e7a4cecbaf1b0234824c7c56712691c061279277064a2eda377c3970dde1c04b92816d12ca129ca218d3e92b757144c7470182da5c944ad8701150e565cbea8b688e035c944ad816d094e4b141b683090e02188c38c87a10a26365a4add2c50e8a1e8c1b6816d182632bc1a5895b133a12742518d1f1a061c041d786230e3226dc33a9830936f304c0b68bad038e059c5c986412b31256e1b1895b18d2206412e8853038e2a1c5d6499da58a0db43808a870c461d143ee816d175a47c4b2b8167129e02e4a8c952092871084ada46ef872e1bbc4a14999894e604cc2e494392a2510c6a349358a5e5292377c16d12861bbc49a4997894e127468f4935926a25e625397d518d124d649a89b718dd24d62b385731176206c4ad89ab1269256eabb8c688ddf1bbc4aac36d132d24d6abb8bd08ddf05b449a88ef0dde129c5d6493582da250c4aa856712b6124c25187b716aa0d9c49a495b8ace05b42b988bb10365264abb8b6892ab30645d9834b038e2e4c32086511a4a12dc12b972a92870db44b284a71286) (ReplayFast.packedGroup 6 0x22fca2e4f499782192c5e34f45964a2cac3458ace9e8355145584f35adca1c640114f31a63a21c2791c3431e893ad6b8c81329cdf06ec84981c09cc75324bf44e0da4da38342854e49affa2c9a71fc52f168d38a6714848e9c6b155c4974e338d1650ba705c56b1c1538a6b6681372779386601c83ba9c2f5b3424797af0aae04dc4974e0da4da5fba705ce4f098e150c8db4ce1878e58d46ca92e319c138165a1849b165521ae89490e1223a44d488a886b214938063378e6e9b2f365c2874d51af6e0d3c6a8970b2f0d37fe7ea811b202937d631985e70d921aca151c5c3054537a609b94b487330dbc1cc4de786d226f2556caad1f590b7e0c682de8317062c5234de58f5215726f0c5bb2f8d370e24e84a71a621bfc4f24dbd8b16490216fc75905bd36962ba85730a5e14b42b38d189b2f133c3ae47f782be2104913426b94820b6413587f69b2b0f1c9674c51885210bc01f86250775043e0878f4882c7058c6284d8d837a623c93e4d8981f240c26bcc7a11ad7109c21780392651354612897b69a8f41041df90269a8b61ec80a4d419ffa3fd40908e7e9a7f161c7cc4d3b9ae619e2691d3e5040d34760af95e9244d341e93693150a1d0046008938c99ef0c34ba24ce5a6723792670d4bb0d6532ce08d907a9963156cb668048995f129c24e8c089913289456f4a418c3e2902637c25d291531b61fd83ef1d8931ae1d5845c8d571aac6f048638a5e33ca0cbc585032d1d3605b95470e9a218a633ccef18ee33d236fc7172ece3802124c427007210ba0cbc249039a0d4c1029601032e1b7a62bc71f079a2e52628c1d1004530e61d985c91bd1305e2978d3697f315147314bef874e11ba079c14f01e52f8e1ae87c88fd3158c3f447438e8601625e9d57719052f4691a8206976355dc61e4baf839a3dda5cac437096e12225c9d1291f5a036c75b4b7b8142336a568d2f715a1259e29b84b7078e189c4b38a0696af044c5974b35a37e1adc8e04b338902434a598caef2faa2d22597c653147d2cb621b8489216a218a51fca3f0152007a590c42f085216fc1dd4b1585f25d6233acb210cea2c5464649e5894e2792590c67505f20bcc61c4b1585ee30ba583cb07188e1c246784b078e0e1bfc6244af78a5e2c9a572d1e915fd1f9e17f87e695a32d143848aea931718fc011467585e2262a331c6750cc6008a51fca3f003d2af60e6824504052abe2d69514955b56cc8944aab85461e1c14d40e381c615d2552c6ff09b92a7eb158678850b01141424a99a92a36fc724916e95270d841b3984e951f194c26890cf0a1529a6251849d19fd185630a86210045294e1e687470a1d26968b0906b023a3b020f3c57503ce0392436c9a510d92916771973f1f7928fe2e693a8945709a416c4a11af1e142a391c6730e45280e3368eb493c30194aec49c399ba510461f499d964e126c59f49978406081c2dd93e291df1ca4b0f482d8026001c07d40e9803203a4977476b933a265c69d464984a224c22ffc275028215842ff94230c9219ac3de84c32a4e1cac377d6731e65192613a81410bfe05b4a1180b313c212f42b0857d14221bbc3248a3f067a14fc4778a03105a316c3b58d2091df0354351848f081a57f2416c8ef2ae6280a324c1410bfe27840b68275284602cc50886ef0ac212f42be8a0d06aa1f04930853f0e361c4c0a6871f2dd203543248d25105a3482377c2750ac212f42be9423289a14e43778f2f0e2a1c3c3c7871f0db91bbe0b686ef141a02cc13a86410cca270a377cc5b1a4a33dc1b086ee938705b44e180f904ea2914387878f0e3e1b941268a2b1ee529163e08321064a291406a86a33076090a522cf0f145712640a88bf893872ecc1b089c29423158425e857d0a26508c5068cd7171255141a3881f103a201c41c889d1442332c29c8ce31422310407c82f709c23c3ca0d8449063a078a508c3550f82498438d87130c82053438f81e32dd2071c06a8bee94072da45098b5493c3550c2ff4417806216e420b49c396d21bbc5ca49238cbe06e23b5c2f52932506c40d831929ed17fe0b6876b13c209d40a085ff138625144918d4717660be4ae64923886e15843d3922f1192025c960955d11de0cf449149e184ea05042ff8561289a27049298a2304b25e1a4e1c4370ac21e9c2ae84b50ede551c05b8ddd04221bc4355886325f213543b089c3216a002c99149818e0e1e023b5c5ff028209d40b6876b19c626044f08bee9303158425a898117120d1c3d384370aba557406a8377020203bc4a6972909aa14acc4386f10dea0b940c182da93c3158425a89811712027c3d38347025e14ac40f881d10722274515945493031e9c33b88c9012e04bc295942d144d1dae2ff816d04ea0504929944d19c2158425a89c11996129407c8a2304b23fea321c0972cb117fe321926f0bfe1dac19e8d2510130d84b2d476b8ed605b42ff864314a62022463c0b31ee5205612280b2901349bc6a3963d1036567a3b5c16d04ea05042ff864324de202469283610ed52026a268a531aa631ba377c33905e60dfc40a96828c8717fc32186ee8ed7513437e8c5a8ddf0cf4b2e8c048c8717fc13a81410ac205b432182110c9323bc3e4464384b229a22ffc5ff19ae33840a0827502da190c0b6814119ae338c050849f0c9202cc5c48f730c9e12e437746498282)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2954605897d92fa61723f5c083042e2b3c3828caf1aa22d4c2b394a28e0b020c10b97b70e0a5c9460747058ace1fac0418d51042e2d4c56794a309261c14bd347eb8ace020c6a8821716a62b3c49a8c0a8733129c6eb8866842f085c6a880832f6e0e6452a87eb1a662cac5d484a712c652623f5cd510a4e2b521ccc5270106354410b8d8b2f6e1fac4cc8399038e2672516c6f930bd2676a4c94a51a1a207440d85450c82227445d8575094e2674698985f0df2515a1cccba3174e2ea425392b713261a141cc8b671f1e19047be49999aa21ebc4cc9755117615d46e1960e9333510c5d247eba0b22c9c59581c7068e1fac96392b71032207440d8af50d0a0e6441e889d11760d8c178821b0b4a15c4c2e8e45145a26626c5cad50a5e34bc4ce89aa95ab0d9c2b387c70ae250bc45d8f450d16206c43cd4991745085ebdb97251aa2020c43c8a690ace25446c582171aa202cc56a42178ace2e9c2938d9b2efe22ec394881b042e368eabb8b669b174164658c8ed1b3529a66a880b316562ea42939499013e206c7bd88bb0a6e29a42ba48799aa202ccb9289f910f22ea456ac09f04ae3d3243cd72513f20d9c43c85671aa22e9429794ab2ae25dfc5bc8b670e5216524fcd05915ee2cac4f2c5670ae223b645d88cf9036276243cc567294a528ca4c85131e62124c4fc88188b2b04542ca487795ee2cac2b38da28fd7276482c469d8d163fa222cd577179d020e041869d0936127443b84591b022d0222cc8770d3a127404184591b022b6222cc8770d3a127404197b708b25c946c08b4888b321dc34e849d092a124c0418459163a1fac3828b448fd70f1c1b3852f1fd25dfca5586850e521fac57f44598692116243bc69d093a126c24a84932f6e35445588ab915825c9456388770e0a2b0a43bc367078e35442978fe92efe52ac3428729156a1fae65896352d9a5ebc08a8e348f2329546a88bc118ee2f1a39cc97d0ae91a7629380830d3a1fac2ba469d9aa237c44b28ac48c0729cc5c094ab178514065618d811689131e8918e551f51020ebdb84c7010613661a8893c821f04540878696842f0d4438b8fef0612180a070c70f0045020e29380e10106085c24a849d1aa2279455c85671c7615c210bc0e10ad6150cbdb808301c213646a880b30f4e15ac8db8f7b05620db4bbf8367285e1ca434285012aaa04f47e08deb042e154470690f88a0311f46f444d981c215ac6a884d90166150c7bd44c78a4e038472780e1010615ac2ba88bb1036354426380b30a023dcc34e89ab05611a7605085408a0302cc26c8f72884312ec38240e18a4e03840418537078e35440598f7b056213641b3977f285e1ca4342869d27125bea144c2f7024d038614480e10106149c6a8849d09760f1c3d384210ace15c445d881b1e820d9cbbf942f0e521a1470b44219aa212741588ac715b6071caa28347103e207440d8839113a22ec6cd854509b611240f1428981c212ec1e380831aa202cc7b982b109b20d9caa592ad0e521a1471440e19aa203842b38289093612744ce852f0ae222ec40d85408513149c07085670ae622ec40d8d510512136409742899aa25edc059836d01c2159c2b988bb110e206c1e383510f4e15ac1b389ab2efe4ab439486850a02150405087390842104c3c887a72aaa04f4a5e95f1021a044c219843d087e007c22a81d70c820cd43e2828926e60a1c0234739878e4cbc28781372f1d1506aa28ac08a030f1c70b40e18a4e020c43b8575117e201c6a883c707a65edc158880301663da47b98f7b0842104c20f8e6d1ec63dfc39c85ab10f2235c1b68f4d072603847ad80b90a8204f42808f8690ef12747024803958e38fc6f844d9814253a2158c0a1014e2b1a041d7b714aa020cb9285271c15020ebdb88cf258e1f74b928d510166149c0418493093612746ca8afb15822b5409b83632a8a071c05383471e4e1fc479e8d8b05620c7a041cd5107a60dbc3ec92b7213211fc0e585010202138c2ba88bd1026136487c8f7b1f820174476808310ee200c06080d7024942661e38399119e4adc6ca80d3019a05546c4836f06a21e9c7be894b0b761714a0290309e6314b4bfd4e0185da621a4f2ca69300526764f2899c93230bcc4c8496b861625aa348c05b0d2131be9a98f309413094c700439987324ada14ac34318dd0a1614a8284936f09344db44e18a5613824e6c7af14110da61b489cc8dab16ec36a42b78a360ada499c3651265280e1ab8a02a12f101c9f84975839a25d2694c7831a5108be1b8822e848f091cbb846918bca1a42849c51d26d114ee29d95ae9267041c499440985e210226c3c3771b0d3386b1a8ce10bde08aa844c35f06c22b6a82ccd511575400e50d83551fc203fc2a887bf0cca053441a95e6941f0d7c1b08c0e8e0b14dc1e386272cc2283c6bc8427036238642e287049fdf5b94a9c975b0cca05342a9871f2e69283e1e385370c4e122c507967a9fd314bca174fe186aa03fc3e046038c061e627eecbc51b0234da484ca61118219442a389089fb301e40714fbd92ca3ed666e8cf5171e3ec62b38f469f57029c55b4fa78aea22e445d91fd10365f947d38cdf2956321a7d3d545307e50245c84fa193b22e1a7ccc35f2e8d3df61aa871b0f7d3dde07f87be92070cec481456d8a5e159c2b64f718a5a28844028807110e) (q (ReplayFast.packedGroup 6 0x305e4ec8da295ef55dc6324ad585e6049a539c101020e04f41b98cc694c3228c9104a5b86da249a221c8190886207251ec0b70d265204aa3837b0f521bac3798e1f066a075cad88a72939f0d3c51e49a7820e1cdc9104443913a110a46ec7172a720bfc3328659037223724ccc1b90f31264e1d4901a853b1c24a48428586a60dcc17f826328765e4c14e962b2c520a140dc89a6893b0bf4b6d444786ae098cb158a5a83975edc4e78999088e0dec0e5867b0c06273c6a889930e2a617c32086230b4a02dc0598767093a28347b98f7f1ee211ec1df8f689327127413a85650a3a264c2b741cbaf6e111c4e78d5114d2147424e85650ade22e4451837b0c0615ac95b95470a7a1ca48db8a610395256e4ad8abd82aa075c539d5b92a4129a6301856b141a02cc293853d1ef52986080954894bb0d3c0af82fb27e9273e52e89ce94b7098c1ba82fd14b5297628e85650ae2264e45d88b91136206c4c94a5ba85203fc3aa8189253d28b656f82f71619264e2658131132604ba4fcc26305fa5a24a14487784c60dcc50e81cf06a658ac43b41d383a6586a4e7c60302d926ae0af8abc934f296c825499dac360bfc31b92812bd125b639796ff289d0d16182824d03063d2c0658ea703a60d1224dd545156d111ebdb84470935247e394822e8937180c48f8d51056212744b6849b04e925b62b2896c9333147424e85651e71247e301816d30e2159428e88b91176206c44d91ff2a8a2b1c48f8e05168627bc5a48999099604c44c9c4db062e53ca48fd8711176226c48f96891c3d247eab68b48888f247c2b3851d0ae222ec44d881b0a3a132c09794b7088e136a2cec0d50b3a55724c6c255073a10b44c4c53d0fd524f61048207065e073c0b0876d05b9247e2b3860302da12744c48d51117622fc0598a0d1036201c48f893d1356263406a9589049659ba4c6d54516a924f6a518bac923f05b46a8827506a2127448f893d0ace1d7c7c394a314b9247e13a890986a20b523f0c7e1100121e65428d1c90ef0bfc38b96292f2606e43b690ae90c71be42044803afee1cbc64647918c521e7a39ec36106ba32aa30ac4a10ae908c617982308c07020cbdb4573aaee30fa280cd7711750dae66f8b87049f159c658423185da30ca051ccdb13e2321a041c23114aa020c6a8824f01460dac5958d331752565c69c8351176d0dae1188083049e028c2b38d5106d602cc301850101aa5924a5185670ae622ec40d8d510ad6368c5bc89a70d0a52f42a98dbb2eb62e9a280c50120b1180e2498e4f01aa033c1e385372c6a27f4b1382490d521852280c3471c5908c604180a3049e08c4280873d094e49bc301473da4de2caa280d26f1a6508c6041824f014608c439e84a70ace3544b2485008463028c0418b2715ee159c3e388772ae239245948ae30f4e08c239ec5671aa215b22cfc879164915b65928d2f126a2e8a127c56d0926020c12786a324ee5e0c37283250342167a2b6c56d0106028ca408a69098235442b385731176206c6d194a30e0355dc571456d810652042b686039aa2028c5d48b2b182e1ce22b6c5670106093c6a89481014627e42b6842d0a0115b62b988bb10361506a518da28a3f55dc6304501a9462e942b68b788937149c51640a3810649bc051449585da352a051ce2f1aa2020c24a80a30926126c24e8e051c9e159c06a96492c6a2bec2a0868506ca5dba044c1150111028e28080a30ad605046a88701195d14060518495010615ac28081411aa23ec465745018f4e35442b58ab7158e0d442b385731176206c6d28231133a2ad438b89a70f821a142a980d5297908c6aaa811506d208c46fb40a3892a3544301850101462424a5195450a8e159c40f851f1ab514066a884950c06140439e8fb514e62e4239ec7910e03159c48f46039b66180c3808567056224245a4470194c21cf45a04603958a1c045634501892a354433f80830166180c28080a312123e043279649197e356c2b68d568a0314042978df08c07354404196491c2e180c2b3881b15aa37a2380c567131912560418803092a1274431870108422c0a431c49d010659249f98e62879b03541e6849086830bc41a0958a90073544041856b0166264c40188631e8e159c15889cf0281218e6a88863172232be15889998a4e2662431cd510ad6159c2b988bb1036050426096f11b49200e4c98d510166382c041886310063ec415889cf849e3d32401c527139e28b440149cf945a267655a856d1585264e6a88e0b1f7a264cbf089ce9327020c4ce84c11aa232bc5b9899327e6444a657c4c11aa2159c2b988bb10363694b778cae9b4b55dc559499d9aa2385c2b382b127e6369445d881b1339385e2b988bb10365514301c6033072200a301ce170c0614bcb778bc29c2f2ad42b685009c17592404149b586462932431cfa70a5e218c4da97e49bd33f746ae4dd7867648ac18d83489b8717142e4985e9b170c1c2cf4cafaaee55145b84ad591766172123c2fb048d28b624e80a1133325b409785470a8a207c40e888b113a11544cc84dc8ca319446ad499daa3e55145e349998c8228b21a4d545014e59a20f2c3490ca21e8caa280a71032207cb6a8853107207923f5c0f920711c1638b96e52a720c240a686290e8e1e6210bc15523ce56c2041c0831aa2085c5a98acf2f6e1c1465787eb181e) (ReplayFast.packedGroup 6 0x1fa2487c51b310d227e21f89fc8fff227c80147b98686519a0bbc34302ee301a384cc07285a2df237bc1d12ca10ca61a587092aee48fc3ff40e1ab0a0d5ca9d892712760ca437b92b301c21efa37bc5510cc2191c3dc8a8d0ded22ae2658519127d22665be942d280522062658aa48b3f4804487859e90f317f4215486386aa1fe2410c9830919205e9fc8d630e1e053430786590cca513418682571836168c2fb89d50af633da0f2c1c703c91dae1b88183060a06e4b0147558cd21b9a3a7d84913e91c06ac88d1c8dbf1c4c0a646498f4a132c44092008c7715847f04603ad0a206205ed555022a02f22cfc519019115ce25c85332c9d15bea1480ff831203fa105c8fd041515b68bc91af07e23b722a0c47d0479147ec058dd11b1d13668a48f5b08964572151cd23065e0a8a22cc3531355111e30d80228743551c51e8760848f0ba411ac2352aed08c6bdb80b58146551c39480b504621594c38810714c222e2118c603046215ac0b68d51141a29a426c8527025e1dac6f640b58396180c05a8ca115ea159428e94a51aa22de2118d7b70ad6180c1cb81cb014602d4118810730e222e445183a12ee908c6c3b8ca8832b02d40e58603032a08c42ff4195848e028c0e58603032a03e422398711176206c52d8c16888f05b46a88a0d06eb02cc78d4247839602d405186030ad60e5cc3888bb10361c040a098711176206c123851f0a3a1594a528a871b45091ec3888bd10261594ab88d85186508c628e85651c8230cc61f833d0462226205ac0a30396180c05a824708b261c445d881b23d622ec40d836b1f420dd42234501943602dcaa386990e9e178c0a68f7c88b30dac3a28cd7132a34821b5c7a906aa586c95b82fb2a8e18ec3aa85e301fe3df42e395e8848f028c3a281958c0615ac293898882c75c9405140b5af6e028c0e5860304ea61c445d80b50e8a226c40d8af72ada34d452e86f9244502d60518603039609d4c3888bb23fe206c1ba957718c6547ca7c80970c8202d40ca834f0602094449e820910421d3c3aa8162816b206c05a8b6729322b8a05ac301139d028e0e580a30c06349405a898d19bd02d605a86030396028c6928247195614742b29871117622f41b6881b0fda55dc6328b2b294a2ea4183864904a234dc4318878848f028c0e586031a4a61c445d881b113655dc63282fb04c62764a489623175102d630181cb01463494c3b8d388147028c12380b50396180c2ff821d194a321c0e5851d043a0d84c38942f118a1a14345886517c25d1caf08b78843b14741b287372a9902d605a821d0a3a091c28080a303960dcc22c835504c60bfc43b836b0dbe38246db44598396159cc3888bb118a206c4328573154e0d8462f833d122e1c0210ec2470146072c22c9871117222ec8fe881b142e150410e88b706d62fb434295e08a8347ac66d445999b2559469740b5848e14042b380a30396180c68f8cd706c20cf405a86fd110a348462d8c052aba0d5413182ff0dbd091e30181cb0146140412384590a8215b4c3888b9117647f440d940d142e2f84abb89d9186608645bc456d8a3a159c65281070e6e488445288ab114e206c40b88bd025e04942b780dd1649150630181cb0146140412384590a82072cc3888b9117647f440d940d142e329c5f09201116e0c4434281332bc2352a2a0cca513e234ba22ccd1f19420d941a889f11a42149ca17868b176e3012123ca030a02028c1a887a70ace072c123856d060661c445c88bb23fa206c50b845910ee1c5c4ce953888b311643808e07094e15022b6c1cb048e14742b39871117222ec8fe88a31036285c2b6970d0b3e25b459394991749167e56794a516a515b6c3888b923fa285c45d881b0a3a159c22c851f0e0222dc34280d5257652946d14247b0e222ec40d957718be091c43b859e848f61c445c91fd0ace15b469782472d7a3022501c6030396159c293816d1aa252945cf45018c06072c13a98711176206c280956d23d63372280c6030396028c13a9871117247f4a0688bb23fe206c2808ca9194a547c43394f9142e025c5bc8641057e2f82280c1cb0146180c13a98711176206c45c91fd30ee34c4abb8d35142e318c1238c0c8147180c0e580a3131a34942b385011b352636280987091f3298440c40a3814632bc0e59871117222ec8fe881b11f22634b3884d906d523e66579871117647fc40d88b923fa028c0e58a0311f2337c66e940d27ba321c37c82851f4123e61b688f930e222ec40d95691a69352e57a809f16f134d65d394991651280e65798711176206c45c91fd0146072c4c6c5732aee3194a068c33073a305a051c1cb195e280c69a87a730e222e48fe898d19be336c05196bd04c62fb4b46836a931b61c445d889b103622e48fe851d0aca072c4c68b2b294a52447218ba8931b5034658851d0aca072c301856b194e2c9c4c694a5174934d6c3888bb103622e48fe8d352ad234e269ac81b15ee32c6533920095ef55b469a4a03996261c445d881b0a3e2bdcc3888b923fa480418896bd1176206c28e85650e0255dc09994a5179e025c5018b66996361c445c88bb23fa206c8ff851f2aee319463196bd069630fcabb813318c62f3c04b94f90c820afc60b4caf8396180c6928cd70c06072c2b58caf1a4213641cb4caf8ace14bc2b888bb103605b46a88a0d025d))) (q (ReplayFast.packedGroup 6 0x314a127c24f16e5059ebdb89552f6e059cc2a80a282cf5edc18680832f6e028c25b82570c521b9c37286410cce1a1467285131bc62cc45b99531190505560dd82d302e50526ad88aa2810b23e409840839aa25edc1838085016e1a94aa397b72a8615241a681550fba13b404188df0a4e052421c81c7068e059c5a28aff06c60bc409890ed1c225b5cc434167a8860d1c41f8b3e82930214bdb814902ab02dc352834d0f52098c1b4865d2e7205540eb952100124b220a4d7b7010a0d3405b86a52a8e15243ee84ed0a4e1d340b3823111be0dec1a683952a8615ac30e81490c86253c03986570aea129c5df8cbf068e0bc47224657917622f440d881329322e04178812a8c8706d4312854322c23b9c17880791939052651e8d571036129c0a4461d8e9a059c118837b069a0e54aa19443088215ac30e95691036208c45d890d133a15d49ee94f9094e1be432095991a2118760da86250b7e150c77390cd231201e4a8495971a2115261a6837b0f5229543a287dd016e19ec3528abd0c46595c0b3894f250a5ac401a89d289db17bc1bd895a88732b0ca218ac4886b200c53a432d8e662c0218ac2f12e210c26397873715f9087e2ad843883bf1ccc663414780f2128c0724085810a028a04cc5670ae222ec40d94a52dde159c2b888bb23fe50bc3d2834b065a1ecc0a388ac810b38bc0ef830908820214293821f06aa02646a8816d17664ad40e386411a19026629395591176206c4ec83090a4e556445d881b0f4e10d404c8315178110d63d38ac7062b2a144644099886e158c3d3855d0992110453484a72ab222fc3f788bb1136206c45c88a30aca1ebc4c2812f0262424c26d8099062e1be4448982d09da3e9210fc2752ab222ec40d821f2ad22d2210fd5591176206c8ff824f086a129caac88bd102622fc3f788bb1136206c45c88a3107a15942a48aa9099604bc098909309b6026418a8311062e2244276821f0172035c4e744ed8b6a132c344868710aa1ff446d88d1115e195c37d86e90d8e62442764549b026556221ad5691ab5093e30e949910ce2d0a042c43708821e942b38367049e15243d787a70ac6149c2ae942f2efe15c4264868d0d1622ec448881b1136190c3978735025e524426d80850b6a1c3421a46439aa22eb22a4c3670ace09d428e942f2efe15c4345872f0e6e22ec44d881b2ad22efc6ab8cbf2d120a12184cd51086e0c243d383550ac6157426485490c862f045638527094e15d445d889b0cab5e3426e46438a4e071c1a38563086e276440f881d103620e444e88bb09b613742ba83a70df2124cc16864308d915266a884410f4a159c1b3824f0a4e50bcbbf857111221a34347868b11762b044bd881b113604bc26e84db01321ba42da8a64861335442a4865506122f044df8ac6861335442a486550a4e0c2438e8b4286133544b0795972e4e5264a5286f919de190440e85452886259444e84db1ab2124c25183a706123454237976b1b0519565a485af9ab6280c25389628a93159c6dd85159aa214544fd8939177d14561b38b410a4e38ca0efca5b1c5e077c2a482750a2a61dc25b8bc70a3a61c433788bb1036226c265812f09b6025c5f7451586ce1e9435a844104ea14541a5851d2ab250bcbbf832d11761a3434787350b5d145613a8367096e1474aac942f2efe22e4394872f0e6e228c342949b172a034c1de86550dc233c4506851505f6040482546e19292094c3704655971e2f0c5c08309026e412a30ec56516921474a52454994b609d4159c52711da55620efce2f1aa2296c2a481df0a4e0acca218bc68567159cbbf94ab0e5218741a582b28c3b2e3c2ca8b8083bf38bc2a48d5114b6093ca218527038e0d1c5a48a032e4e027ca52881f103a206c2a28839113a22eca2b84db03be15d44ce87030062495c0ae45499aa2296c25b86550a9233cc5a38bc51aba0db41a697272932027cb078965068e071c320881f0df2128c41c8d1903be360c50383c702a6085c34a869b2b8a008c30e95988a93354452d89670a922b1c5e38b9d094625922a4c9670a4e1f9c52d8a890a9226344d3887f1621269e0e383472932027cb078819103e206c37c88391176077c4ce815319aa327c1a683092bc926365a489a7013e263232acd5114b6159c32a8a8d1b762f0a546c5671b761edc5a246558ace354452d8a8d1b762a922d7d1ff028e1ecc2d78654954b21fc5c74a8d8ace296c544cdbb10fe1edc58746159a4a1ccc65543a1a3a645843b891ca85770aec1d045238a46185205dc2fd017529ce19d8b96828b073c9d440c18436087c0a280c094d3158c33b926294c352645b74a5b86aa58fa51ed4991785283610e8cc294072f1ca4c8b48939f29cc09249ab8ac65d6a4d3c9671a3526762968d66931b01e425181e684f309741b1827892db25b44c4c98918da15b24c4c3e907ea0fdc76449819dba5f7c1f18ed292db611c76d43b780860eda49ec0e725f922a628088a9182124ee7fe8fc9023a39fa493c5ef00451ffe73d93188fc3135c424420bafba082a060c0550fc2030234cc3a9203d14062b489a6874314041aa80b70ffe1a641d04349868e0d2248bc46f01ea1f623f9c52b13011ee61a3946a8d5b5a6c11546a796fa1fcc3dc41d586f229fc35692af0d4e075401146ad8b221ab454445e38cbe19c42f147e98ce2) (q (ReplayFast.packedGroup 6 0xd4432ad577103a227421b855d0992149c32a47f581061ee45098b108fe71ee43b547eb81d603ea3f4c35f2f511ee6bdb926f0f72237c11847b9810622343dc80832e4a1f7c13a8a552aee206c45d896105d6355a3efce4101051ee63dc888d01051ee604182eb168a295472082748f6f0c144cc469381422e1a0c2c303136a06122e5c6a32b0507860f0872a828f2f1c68d809f028d0cb61968b46888f52043a287dd0c12186c96280b70d26551c2f78257061a368427881c105a6111c4a1879f0f42172c2d041cb8c3e072a3d9c6710cbe20d2223c6e30dce1a4c22346fb8df633cc3998c90848f041c123476b81065f54616474395262fd41b18c908e6b1c1c6af470da59a09b22a4c7370a9110d63e3843484174d2c105470385ee1fca210c96708411bee27188028dd315a4a3e46e18a2626220f9c04503e51b4e2c5876a8d8f508c40b43cd8d5e0f32087c373021d051605481448d4f154c3a146a58f4e232200ac7ab00291a7636990c48d1f61546e183b28d1b0f2c24546898c9a34e2343ccf52faa312a0f0c4b703c119be8dc9179089e3db232bcf9f18de4b8a321d4032c121ee230ec5630f0a29fc49187bc8b2b60fc643456b970e192c5c7452585622caa175d577103622ec2928bf9127d05de053825d05d605da2b2c25d05d61a9a2a4ca71281914be47b98448a5b3e64a7a8a728a3f3d245d44297a71217cc244420d852e083224dc49b160914760508d4a8a2b0d1cb34984289db00a40ae44b38b0e16243f444a19db213ac77b4461b016147c6e88dcb1b8911168db907b09ce467a21cc3e12341098613880830ad609821e4d1db234e13ac83f4399806e5f4a1cbcdff1d210e5619783252f250da60b2964484c309840a0431782ca5e4442042b39b2e142a130c34d1b15093e2c585870ec9079e3d4939c8397199c3734195a166008a0bec08b003d058e25b8f3282670d549598f7681c727b4b6d40c19036113c2228133062e215a05ac4332bed0266c2a81628107020c05a809903962f3a04cc083016a2b2404c8bd5094e03045ed856701c62f64c3e8d511695038e04c8083016a2f540608bdb0ace2b24253925329462d2a060c083016a2b2404c8bd52f6e237c5ec8d512b2e2d2a05ad7b70132020c07180a3016a05f44d580c115b105f605a89ab1aa2149c0be85750ae2129c2b38c2682fb22ec40d949916be25445ae40e381060264bdb80b5150e152405ac0b501c6079c6a8817d0329079e297851d182906560718ab1056605b20bec0e3032a22ec40d817d29322d6a0cac575094e61c4609417d917222ec8fe881b29322d7c6588b5481c7354429380e315b6279455840e38a4e35440718567184e2d7c2539499104630ac462985c81c752942b88b5f16b2038c45c84a70b2a38b48fe87292f2d02d605a88df1aa205f456b944315b105f60be8965094e510c611417d984a30a41278b5c8133550c041809902fa2f6c051856730aa36ec5ec417d8146615443f8d5102fa2b646168c29131e2d720bec951288630aa071cb5f16b627c45a640c192a22b6a04cc0831c5e02645fa409b8312118204cc567159635443db8b4e8107354404c80831c5e026c0608adf15d608c446f944315d90306118808301360264bdb88df01c605f40ca85270181065663d824f18fd03061cc80a5a88631e204dc099010638bc0f38ab315be06540e3834714aa1d1446f816d15ba02dc576987106c61a143d188b911761f7c41e881b04c2610c04d80a50181079e0418e2f0132038c2b5819503ce159428e836930ee237c0b34369a94a2d8a0f3c1e711be38ac62041e7872e29545b18c452b2e3122071d5430133354404c808301c6079c6408aef18fa2dcc127c4a712f9079e1b381e715d21a7457541e78ace27ec63c893516d9038e04c80831c5e038c05181e730aa2b7a0f3c0a330aa312c623898f16c5038e0718aed28862baa071c0e31902510c64140e38a4e159c0b385711176206c0718a6082cf52945b840e38ace15c445d91ff282502666a880832f6e059c04c8351014600342b186170b261e9c1b6843701c615741b484b30792544c10b833501e2194c26a85370491038e0b397b706da02641a887a7001a158c21b85930aba185c04183950a5a15d445c88bd23fa204c21c80e3017204f40f3810105ca5ffa0f3c13d09424be43cf40e38a5a0e542ba88b923fa3f6421c409981065edc18681e702ce0db42b5824f2d4e0c8c07180990f3e1e8460d9313027a54b452683970a3a44c2071c24f01065edc18681e702ce0db41b4852d072a15d445c91fd087201e475b80e3017213b409e879926260184737424f81065edc18681e702ce028c2b5851501321fac28e8397140e4c7467240998ad6144c29b839730e222e445d91fd103647fc21c824f06ce378cbbf8a170d1a1cd4347809918f5145604197b7061a079c0b380a306da01241b4852d072a15d445c91fd087201e407180b9072212843cc84ed8df20da429683950aea22ec8ff93dd0a2a320a250c13d154217bc9848d7e83cf020c0b397b706da0c342fe862d06d214b43fa83950aea22e445f91fd0fde10e403c84a1036a06bc0d196a706460b6c88590e12276079c15686c7186d079e88590a521c2079c89d82ad03ba2d82250c0f91d2110e65778a1715d10e5625084a315d10da662c8ae113f6) (ReplayFast.packedGroup 6 0x26362b08a6c8e2304fc46d409b8eda507400f400f85fa098c1b98353050a58acb1487110372026c0074989a26a5cf48994985807e4fda470c8e130da3aca470c8e107e20f94886497dac4225f488c83fb223525f61f283e7225510d621a86fb19cd25ee66989ef199125debee8bd092e70cf454d47b9800a1fd22a7cbad12e6153c3dc8977171625ec3a28bc1289a0e0c5df497b92ee2e2c0ea82f301f2146c182900c92ef04fc3dc454f8f72153c09f8b8a8a9f153c40d885d23d22dfa2a7cb7f0f722eb4ab48bbf289a07542a787290e6e551c5e04973975a1ee429c8b990a2625cc0ea944d177e55a440c881d23fa204c4bb82e5158201e40928101020e04fc5bf8b8b0e8a412c6d48bc092ef5a0c56049738f7214e45cc9577027e20745608b8b10260bccb41496d8dfe59da39dc22506691826aa3873b016e17bc4b9860890ab19043fa88db10aa19343b583511edd259eba180e492cb127cb63424b849604fc04e88f292c747b45104961886e12d44a68c6f09191bbe25a855f0dde547245bcd2d116d256e2af8f3292a33f2c7e781211cf11a26039857b1b5a1b3a328d0f520be13ac87f451f8a3e194432786888ca3194469948559b664fe445f87f50c9e236a14dc331008a0a6a414c8f7107e38dc370404f809e009a401c8db0ed6192c45f416790060be417b81671051200e42a82f3100600143d682f91189253e2df85c50dcd0526ae4814903792526002818b1287510c3d649399b56062a496c64b1b55205e19196ca8cbf42346b2463d8f4e0d54b0d837313be51342b082630b32164431b863d0eb660b496082fd05b9163603c83471c49075640b8939014b205c0528c7b0ac22ba449681d518be28644e08c5283ab24b440b8ae9014a31ec2b0925316da027c4a18c6923d6207c40e8839113a524437c87bd0c82523c5ea858d03aa31f22c6c81723d6207c41c80a518f6494c5b68ae9013e15844a18c69103a2274a4886f90f7a1904a478bd50cbe1f04191881b10ba2064451892d14fe0d84280955f186e0b94369858c9287205c57480a518f6494c5b6809f125a14d46ee8493097e314c03c80e51aee2012496c99518f102964968c69102e029463e8569027e250c6228ae9069630dc8f583611032206c8f991fd10ba2db43e78fd70d0a491c5ea40a5814a1d1461b8943925a31a4083851b102e04fc622834b1c0124e609f8c44925b205c09f8c4501f247ac40d882310ba2434a9e8c791c5614d463e903923d2266c08f8c37022a3f52041c083125924de0418a34926b020c6dc4473810611ca491c08330cd1536041854c9097020c42548f9810632b247bc08315f123ce0418ad291db020c60f44ab810612aa46dc083166d23260418d2a918b020c58448bf81062c8a258c083096112be04184ae917b020c61a48bb8106328a45cc083192d22be0418cb6915b020c65c489181062eaa446c0831a01219e0418d3c90af020c6664855810633a2422c08316d521060418c5c907f020c57348298106310a40bc08318e1200e0418c728ffb020c63a47f581062afa3f9c08317711f7e0418ba08f73020c5da44a9810612a23d6c08316711dae0418b3a8e73020c693473581063552370c083167919560418bba8c8b020c68746218106342a2d7c083162d1676771915d036244a22bac06f00c210aa2b8caeb164e2cfc1948b448adb460ca8690c68acf33fc6648a95189914de80c902b07b24082293d1cb23120f648d245239fce407c81897a32085140e39886012db1129e2dd929889471eac3d6802287fb18841b8c37b0cf50c2618493a0865b15844144309950651ea173c08316122be41738ae685d701941e842bf8906434a134d42d0e6909864b686e104c215b41f6918284c30fe4c0d42319d56441406e8f3e813b020c04e421d86c248020c5c083135d0016041800482cf020c4dc414784b244e205fc3090659028e326864b170d02661fe88f311ea47f442294510f99020e13080830f72026405189510315028e293818b2f6e1ee40518567017e020c06a955d028e354410e8d83009208c4281939d0ac6059a118c7b90146159c2b888bb10365b3c3428a67285d08760b694a516d1051e3dc80a30ace02fc04184e3043a051c118816782ce2bb2118c4e30461051e06a859d148e2ebc0a38c3a84630d442b187a7086e55740c6d2c10f81062e3dc80bf15de31f425385270e7235445b940bf8a4e02fa0a3c1cd069e379c0c686630153377c05440bf85d6051c11880830f722cc472082752aee206c45d857509465e1405f40a986e207341a782bf066a02ac05482690c8a062c00f4147828e0bae2b387f4828f08c404187b91c825edcc2a9577103622ec2ba8437028e1ff4253800d079a350a0a3c43701061ee40b683cd05d600345a34099ac62028a041c1470106148cbdb80990fe6159c2d745238caa051c04187b9184e1f7c05195771832207440d889d11761dac3d385630a4e366c29182eb0aea15146018c2b0926136c5038d830a6e289c1d38df52e391fd649b8570828f051c32ac567010616be4bb9576828f020c44697b70fea1ee4051808304e239046a885af30aa2f4c6a4881f05d6201c6ae8421028d16be3fa87b91aa216bcbdb83510f72028c2b187a70caa020a3fec7b90a4e15d425382eb1ab11fd63fa87b90146020c5a487a70ac6)))) (q (q (ReplayFast.packedGroup 6 0x40e443690472082135c3ba85a9077e45d20a3c53b028e445426b913085671d740118f350c460a1e18587a084cb5554121823f2bc25cbc2fb81990cfe05940ce82371e6a5fe42e740158176158400a80d504861244247978f087a15ec28485f700b1082e58d8cfb19a2261c68840d19432336a00ac335002a0994ae2961b017651343fc813f0ac2247427182b303b2508c105848f0912479c06680d3026e194c2ab80d12baa0094497898d2de618ec299972f149208341418c390ba20a1c2ca88d90a6e15b624c84a50e710a1e14391530ada44fc8a390a7155e438a2b6c3d925b621d494588c3216d0a1e8ab9067229e450c87490ad07aa1a44a86420b8176005415981d92b8a586ca268271027e158419a891d09c615ec25c898d24c25bcc105820d05060a1c32386610ba21734248978f027a10fc9c48e0d029e2924012856d0d1e1aac8a7914322c643a434c8fae8d57454c1f192db10ea4a2c4618f9721162444858468fa2be1aac8a6456d8d1e15b48d286ab8d563e747d98fc3213d1aae02b83c510ea21ec9458837118642449d990ca8adb3efc8d0856d00ae019a347c68f207a3e3480e8ff1204a1a661eb89108d1f1de446683e307de405a2e6c1370a23405481c811f1fa90aceb0d80bb289a1fe42b0891d0a2217342bd898d24c21c6c6b7867d056604dc47445cd8176158448e848f0912479c09b8557125e49846de867c8a2302ec48e80b3066a0994ae2961b289a1fe409f8561097a15f4247848923ce26349308533017204dc32985570e36083414182872fba24bc023972f149201cc288856301be165658a8b0d05da2bf206fc0df100a206c2ca91eb2fc9165617c82f10b29158e1c482f905e21474578451181661444807900720164044a7e8fea8a233d4479d8f4f1ea63d64be68f54802b02ec2b083350a22158c2e6868f097a12243e09261002a1b02347c0bb0ac224749d1467381f219d41878ff48b9b02ec2b087c124c20054391456381761584b6145118176158448e8535141a1f0493087150a220cb43a38a530a8704dc6f54511817614d4a9796271ade19f436088e92ea204dc9ba826e879b199c62b814a87275494050896285ab04345ab42a3b0aa050205dc09d0175076eb1e82ed276d04ce33682551432072404140bb82661dac05d97d5107d04ce0a080bb0a9a550c37087a5017620fc09987ad05ee0d0c07c852b0e0e076c9f983c7097623cc1b38757123623ec45084dd09c213242a283a7054623dc49a825d052a1f449dc8843109a32d2151c52b022a1444722872900e621e43be41db8f5a14acc2a88bf0b5e150c3478992826702ec0a0854d01f21084c2a88bf0b5e1a3c34c40bb83b602ec71581330546059c002892111ed04ce16a83930266076c93788df013a22fc38887f5022223ca1c9d54303b504ce0ed813305ab00143b581db028229544a1413385aa1aac09942d58ce61d32067c377019e27f210dc7a50f461cd20edc00502821b841b682d503b61eb471381db0f5a26ac0c5834b0fce23dc271824b04a21fd410d82571339086e32689010f69076ea21876b24a610dca21876b0a5661541c085630f4e4e7426784c9069a1ee41a381311032207c40e883d10721fbc44e84db09ba1be442a87c512160f344798367038e1a2c0ed945504361afc43486c285ab0504b8682d4840b057c10295412b56173216ac8bf02820d3427187f501660e4cb2488f302220b544ce439391ee05043fa95451046243440f8839014e0d1c1b688c10ed60e4c17887ad0e2e1c14498885528aa092a1c9c141014e3d6c1c98f4c921719c448542a3813a2312101c353040e0a8c101460385d209743019576941b14d46ee4a07940e283473983f91f7d28361fb83f51ce9281e7388fbb07f63ee2501c9f107be3b924fdc5dd0bae475a4f8c98108720fd41ee8ed688730fe41fb843893032604bef83fb07ca4672348c691104926fe1909642873f26fc54c8dbf073d27b61e783cb0a7d27967418e8707d63a2a4e9d14522b2112c7ab49cfa1a65ef24dfca99137e0fb41ea8ed6937f3b241f09172937347748eb86bd238526d60fd8a9e933311342248f608e73266466c813f0e7126661c08739133226d469889b91a5e14d4a268ddd03aa0bcc8f5881d10265a0c25c8cf893730be44dc899b1a6526e64da8d3113321ce49638ca5144a263c0ea49b5936a510c69749b5936a5f540ea49b5a3d6206c42e89990fce47a46524999936a34cc1b08999070634c24ccc9991a5e347c1c08739289a07544dc8ba3013e26424dcc739289a0754a1986f90a3626a24dac9991a5e347c19e8745194a26be17689ac9333347c39c82f92aca1484699837b2a8e1ca44b688ab1a62218c0ea498f86f6218a46dd4150dfe241c44e9490870326744d38b430ad2236c09f8b0b067a263c59f82f90e5e0e024c7c8db131e2d0409f8b0b134e2d0c1b08998934f236c4c78b41133a04fc585837b10c607544d38b3f0e8a2bec176851b020e08d24d3c98f1682236c1bd886303aa22ac4cec8db131e2d042b0816d027e2c2c8f5881d108e26745a1837b0422218c71592c71582075459f834115f5267646d813f16160d844c78b4123d6206c42e801d167e2666a2686fd03a90e061b08380931f1c445858e5b28862cfc3888b0b131e2d0c3a28df915f5263e38898071615) (q (ReplayFast.packedGroup 6 0x12e42498113022a0404197891d09c6089c141816904460b943c38235815e26741ca8738815f0b4411a8b0515c62ca40578b2a846b0ca411a8adf13362bba11ac52904690ca6570832916390b461688567072b0284b78881f1116114c22a83a70c82173a168c0d100f200e47484223ac4e358401186230f4203d4111938d05a249ec16cc0d103d90b4606885671e360284a7640d18a520342164cf131e220f8c7864223837e070c1119312850705c455542278c4623c4021804101f2118479a85cf0cfe07340f64225826e043a0f6c1eb163a2b3458f8b1916060e6c58941eb83d6332467e895917ed07ae0f581ed18ee334a0f6d8490f9101660878137092210fc4fe8115002a0ccc05d81490af615e46f58dbd087a5e3c09f84bd09720cbc48e83b303da1f04930805925861b542fb82251f5a438488e8911226d0896294852683db04546de83b32ea619e40f694db279a0e6410bc30f040719d480a41ed8406473c8d281ed1f8244c4488822721f107b670681ed122243e2101c52b30c6345c67d864b1a2107b61df8fc082932804087c01506660cbc05d891d027e557409e80d3016e043cbd784892baa085c2ab85350a6624bc0a485e90d4e34a40f6862f0b8236f4101899712fe5f2cbc34203833a06cc16c41ed83da094c37141ef8d121b3c6d88ed083db34a42f487290a6614d41978641044a07c42c78751254e07b446c81ef09b206dca608b03163a42244fa41ef99921d3c67e41eda54e144c34481ed03de530447881b701020e64818867505a107be2ca8b29160a25b459341ed83da165426c81b71d6d07b6a60849903d323c4818414982921b7411286e482930cccbd784890aae24bc05d95d50a6614d4aae821723ce02dc069813f123a138c0a483b52fba00e40f4899d0e7207ac03c856d1dc50526271814903da07a44ce873903d615b46c941eb999e28545fe41e993722cd435c86bb23a9052628981e90f82498402c86f903e217dc3ac8729017239bc17281eb041607bc0a487211cae54da0f7cc991242333a0f5d1290ada0e0424b8b2715ea2cac2818ace83d35e1c0af81e9271a23c410141e9837a070c164952c821f02ec05b813d01a60334aae813f002a0ccc197891d09c615e425c84bd0af6143c547810f03b207440f487c124c2016422b92c303de17443a385e9295209c40128283214a055c41292d725b644720f4c0150176247409f955d027a033406980b70af212e425e857b06662a3c08781d10a1e0cbc1ca81eb03da07a403392a71a5206cc0da942929d5019e0ec802509c60f148e6907d239e43348d291cb0ba616cc96a805b00cd0f1605d813d01a602e4aae813f123a0f14294850f077e294c9ba87871e6a341c07c904320823f547f9935b20290f1628780bb027a02e409f891d09c60f1402180390766169429183bf0ece351a291d04107f60f8c76c43c58b9e08dc29483bf8a56082a1cad13120c2401408e88f11d6d0a0e4be803505060b3e8958dd922310a0e7ff83e31ff109fe9c6908e82932b344078b1e821f143c197825903ae16242c8863724c209fc9ba81491a0e043c69482d2821f0cbc1ca80f912763ff4294810e84ff02cc933862f22663d3489891390eea0e220a4c2590a1e1e1c3c58149021e24ec18580f8821f02cc1cc80350ace043c135c0a11e0d05264be80352009043e6d99000802b02ec00a85590ab6607c248857b1e39043624f883a81a3408c81983d92035005600a83350176247409f810d0a6a14cc2bd8577091e12248f380b7019a034c06a81370aae24bc37980d1058654b4187875d1b7a252c13f82810bd20ecc08781b12d561b9433f886a821f0e7c0238149016607f40ec852281a30cd405d810d0af6123c09b85770912155c49786f301aa034c06680b70a6614d409f801501a2586c4a5952d0eba5d4c2f483be81a31bcc24780d501a602dc05d891d09c603e406897052a5a19d43ae8dbd001626ec2f483b30102369c74a90091e12403c9f5900681a303e4379848f01a602e48f380bb123a138c153810f0eb20b3c01180d105060da41358c3d132a31521b4c68301f22b44823426b81f20f141358f23072630fc17c8c60850703e4137828306d20f16168900a86d303e480488331fd50b4603c90091d020f5401c900685071a0c07c8ad1202509be17b82f319a2051e66d8a191619034607c9045072e40c49c68039028e075439c80d109b1051e35d86b9208216ec821410d866a043409b95d50a1e1f8c379814704de03e4990851081a30bdc179857101a2082a0a3c10d026e02ecaea8579151e0cd428786f308f212f425c80b701aa034c09f8015123a138cb0d8d0705060a1c18586f30eba36f469f85e90766051a143c287077e09c4012850f09c617a4159816506d218fc74a867f03b20b441e288752516055c29d85cd209e047475045cd823e0484749453ba0a242ac08d8ea285a30b44839914d02363b52168c2d120c6047475d42d1823e048474c42878a1e17443ae82870f160b442ee85df20b643cc08f90e485a30b442f2905d21d6047c87b42d1a34641d408f9150850708341418510821b02ec09f8015066a247427195550922123cbc7813d087e10f49c484b9097a0434089801f05a21bcc05b82651c1a0acc2c38d3f0e8e17a41d981472f620efe1b49204828f0a0414181470362) (ReplayFast.packedGroup 6 0x14cc2bd92b101f20a34040835500ce07bc0688bff19f6285458d40d181be0be4bb0406780ce02be669944319a1019e2bd81ee80b700dc44f849080b303340798652806f00541938325064602ec48e813f00b2124c25c84bd0af215ec05b8217006e016c087835306ae02bc3a580670b1210f431f93af136a0804091878b044502be07c8683160e411a033c0bb002a043c02d832700b2085c0038009064624743a3874b046e49f40b7862300ce516c0fc81bc80cf00541938059042e08dc311810f02de1d2c003805b0e8e49f405d835301f20d5c01b80b70af612f425c8493027e2474271812303f6019c0808137092207b421980d1059200e407a81bf05ca02bc4ce80a10e71048e4bb80f902462c0ca9b8f06821f016c01b8015064e016410b80bb016e15ec2bc84bd0972124c09f8325123a02cc12c816106b219fc08795df022a07b40a396270e8e0aca0a3c1470a6244c20b0c0bb027e0cdc48e835501f2058409b82271e0e24ec01c81b7024654dc581416181f202ec48e9555092219cc21e82370e2a39f40b487bd2fba011c0398123160633244b28cce824714a4167405b802a0c9c02c8217017615e425c8325123a0354121823f2bc212442fb8191033602cc21e805b06aa03e402397dd01ea1ef202dc0d5092210f402c80bb123a005419382172bc202cc05b84bd027e0c941ac8123041500de01b95e10176005402d832700b2085c05b857b097a12e4249813f123a08340b082030e96088a113cffd044b3f2408f8ff484473c5c0f6420382c2005401b835301f2080c1119004840702ec09f80f9022a080a111c037002a0c8c0f9835301f205841cb81b50449058605d8015006e0d4c07c832700b2085c09f82232e26058411281b32009088e172820d0176005401b835300b60c9c02c82170af612f425c84930f1605841118225806e02ec02c857b097a12e400a8325044a577c033422586a603e40fd9004844702ec07c80b7027e24742718101026e1244219843d046a08da106c015006e0d4c02d832700b2085c34187870419085e05d857b0af2150c287420d80b6005401b8353017601642bd86832c4e1c942e485bd01f202dc25e84b9092604fc191891d149a0b6201bc05b0176016405b857b0af212f425c8493027e00541938325123a02cc1ac867f2bbe043c0808115026e37ac091820b04b2085c6a0820d006e5d4c3c196a2842f612419b82e505160dfc42f8813042e011c953897d03d9085e1728073025214a40f6420d854200dc6a0420b848608fc132819903361bacbfc97e68247005419380bb00b215ec0878579026e37ac08a8325123a12f433f95df027e0d6405b84b90926001c10688f100860a340918243047e09940ce96e508c22364b49412384b223840f6410f802a0c9405d891d00b212f409f8359016e15ec25c8007064e557409e8259017211e4802820d11e2010c14688e1021e1f9c1df9130821f142c26780071a0e0a1a02dc0bb00b212f409f8015064a0c8c1aa8a1d01f2016c00a832700b20d541918325143a043c05d891d016603e405b857b0af212e419b8101022a04dc2488deb087a08dc38a8e7d02d21e843de82e52fba51d4023984900e60dfc42f88130245043e05d891d01f202dc2bd8579097a04fc02d8115026e12446f5843d1b7a267c33e87bc80b7557412c900480b302ec09f8015123a123c06a81372baa02dc29a853300b2016c0878d8906a602cc7b9838905f245741469030821f043c105835301f21a0c583902e841702cc7b98171813e1a4a087c32506460d5450e80f901663c3c050810f2a6d016e02d83551b11016e06f8b1b164e152c1b48353071101662478137002a0c9cbd784890aae24bc39480bb2baa14cc29a8513016e035409f891d00b2016c06f8b1b161a2d145a38b27075242245188451122615143e640df81be0526a218b0e81bf0cdc17c908914b1016e192833706460d5450e80f900b62b8458194ed04de4224c26405b80b6051c1c48aeb2112264202dc05b160a126c1348ade80b70be4844902707be394a02cc48f026e005405d95d50a6614d428980b701aa04fc19283370646247402c8355143a016c24c80df021e0be450789e2821f2e1c61f826f0b19037e0a3838918c2283c4c8405b81f202cc78d8389132a54da02cc0bb091e04dcaea85330a6a02dc00a83272f5e12242ab892f01aa02e48f3813f123a01643ac87510046037c02d820b021e0d4c07c86831282411a087c3590166096433f81711e9a44d485280a1128d016e05d848f026e575429a80b7027e14cc06f8015064e5ebc2448557125e24748f380b901aa01643ac87510046138c35a861f0dba1b94bee86690b8e0d64059849d05fa066c08781491d3e3b647528eef00b627ec32f414982360374793410fa0d6454c8a48f5b216e3b0402d802681bf123c09b8015064e5ebc2448557125e02ec48e813f23ce02e406a80b72baa14d429980590eb21d44011856d0c3e1b7437297dd0cd20e7c1ac819b093901666de805906a602cc34081490dba1b8c0d9810f11b2158c03c80de829315b40f5410f9b7a0ecc08780790ada1b7437181b529263ae2087c4d9192633ec67e89b31991016607c8216802b02dc02c8015066602ec29a810f044a57c40a48deb2c4e5e3c6b08491087a008c311843f13fa1a9c219813f097a))) (q (ReplayFast.packedGroup 6 0x4dc0c98199060e09c40418059046602da02cd1fb0afa157c02c80b31cd103be0918507274101665818af306ba0162074c021026e02a40c9819906f21ea4074828104661f5a074c3791ae603a42e197cb24f103a641a9546815302a4163836f2b761ea41c7947b0fb2414c1198d7e815300841638e2b061d0086163802124da49bc0548ddd00420664036819f034201c421880a901d2064c163827501de29dcaa981191cf611d44dd9311265239a4103824f1b661e5c05f91e081df00840cf81a100e210c407482c724da06642fc806d0b8a160c08c847501de063c0798d3a81d301c4163926d033206842e540a9858e05d4172809d02da0404370854911ed00860d082c702ea040417280e9033e10bc0548103004203a40d0819f085e02a4163817502020b9407b81691a1204fc66a833d121d05a609f85490bfd03de07b8ddd193903de5798c772c8e324a06bc09d0b5d02a6163926f0fb900860d0819f085e03a408082e5004202a40a38d031bba344c1a5890e81530684163806d0326066437286a11b1900860d0819f085e03a4163817502020b9408180a90342067c074806d058e4a5c08c8e7b01ee146c217857d026e157c4dd83b5205200848d091711f6e3d9476a80d71f2500860108fbf230612b47ba402180423bf473580db08e500862eb80211f663b1c06b847281ef377413a40a98342067c21780e9058e05d408082e50ece02a43af810302d203da081c103111905a60d0819f085e03a4163817502020b9429080a91a12325415e885110be007409f8cca820722e42a4864481ef066489740e98342067c09140a98152509c68440a98e5e1ccc64f4005800a00360a080e9001a1eb405497bf107d02a605486b50ed6242409940e9869a02a400687ad01d21b8407b970f2d4e23cc12a81030fea233c4894103ad7a05a207bc0e90dc2062c05486b5001a0bec47b893502660d94b5b40e98152003415d8948815300343d680a90a9a03a41b588f705e214ac1839161017614f2074c76b0a9a00340a387ad127255a4b0a864d103a1be43fa881314ba23dc6c28168815302a447b86e10316051c00687ad01d2244c47a943d11e6092c07b842d107d03de29582f70e0e23bc3bd40e9801a1eb440d889b23fe504c3b5816f001a1eb407486f9244605a2074c2fb04c60d443d3836d1bf65e4c96480f71bee412c2fb80bb0eb616640c1942901d102a600681690dc2062c1b287ad0e621f3448a87ed10a20a9c0a384e30ebe02a412584e30dc20d9439882a710520bc46ce96790812041c1a6816b04b605d437c85fd060e07048349519053d02a627186e103160d9439887cd122a1fb442882a706da083c345882905e236742048107069a0c1c8b38e0f04b61be48348335285256e4944400d8282040c054800d030a20fc54386e1028e23dc0b4821911e6079634588a8830b040c138854c820700344aa8140815305040068745073a1b840a3818b02061dacab68913287a23cc6d586410152200a0b7d577107d040e006839d10ee1532006c16f03ca1dac006814104965a5a006c16f03ca1dac3a286e1031606140a387f5068e003444288c4801b1d14370868b06ce071c3d28373068e0c0c0888131117e2064006883d10a61d2408141e58fea061438e814682df06140f2854d03ca23dc0c281470fea2314173835d0c221dac0b795730ede22fa0b7c6e1118a0e940b7885a83cb06140a387f50e3a1dac0a0836d1356248c7138111049506160a081e50e5207b4181887f107e095c31481850f321e7c0b686f90a2626a20f6c1e503de1b8447b873702d107960f786e10316079447984c1107e0d1447b836504ba0ba4186946303d907961b687f503de1b843d28347038e0d9c12b830d0c5224c4713876b107e0794abb88bf1032208c65d890d11ee12dc0ff41ef888e05020f6c913109e48c20c5c56902d104ce099814081bf028406f87de8267051c09988ad2a861dac0a3818b0ffa09741a1873504360d940f688ed03de0c7c3f8812d2de2025c04f88c912a61fca0f7c14703161ff43b581ed11da092cbec41ed8e6a0d9410d82e904ba0d0c0a381610fe609541a781ed038a07bc0968819109a24cc05d886683df1fcc04b80a10412212c46441ed8686097410d873506ca05843f9831f04f21fc40a9812d2de2025cb2a88c882c3027c0e38d4e8267051c099800511ee0aec37081610f72276440c816f914614040b4c0bb02d905861a882552e1104ce0a3816902de058470f86f930aa0644099884083233f6c14a416f828e05a470f86f930aa058445d88bd0aaa207444e9491017623e20b4c14702c205a445e98550a3a0db405d88f906a21c2454b88ae82d3051c0b0985502d221143ef855510322134b9280bb0caa24cc4484169828e615406f96ae82c30d4447b883f06da097417483432aee2074423827b0df2387c3fa8341152e1eb20a7c76d1456007a0a3c09d0701048e4c089f10872280c76a410f8e5e077a07ac58b12bd03ce2af939c81bf027c05388be81a7076404f852481a3076404f94ec805f00bc22583ed01ba3cda033cf01023a399202dcdb3205a3a3478a98012069016658d8a5f160500de2ef93b2802b02ec00a8037091e04e42bd8a10806f04ec00ac0bb123a0054191803700b6033406980d50ca601640a784d10a1604fc9bd80b70a6a) (q (ReplayFast.packedGroup 6 0x3442086ccfb163602dc342833f2a86509468841038c42157c35884b503ce2ffc09f8cd106be0cf41c2885d13a2345c6ee954709f214fa067c53f2ac1016602d944d017604fc07c8059199e30f46648b0306861554050881f103a20e444e80cf17d6040c0598b851e16043453e857b12ca0c7478881210fc1040e09f944d187a50cc1968baf0df2096c0c894911092008466582e5022a0b7a067c0bb027e2c0ca268c3d0aaa207444e881f100e028466786432a6a2e1405c94330df20644a4880212aaa332a02cd44d01f2033c05d944d014a016454a8d14819f513407c810300b2003c67f8c59163e261c37e80b92aaa02a202cc5610e8a016410889f70042033c05982ed1e1104ce6a98c5882070d841be86fd01d351344a28c3c801f03a46848645001e346c2b0944d18b20d0c28d81311352091c40e881b0df20084409885d1ac650cc3e08cd5173a0c8c1798ad512060404a958c02801f1914007813f19a903de28d974b0261003e0748b1f001e02a48f980f6801f2c7c6a9800f18b103de07b8b9c801f01240078b9d2b2e47d468a8345180503de0248d5318b235dc42e91e9001e0082074cd1901d2265466a40e9827e191206fc5510af9016e1d997dd00b503462b08f2f24c21c3c192898a81771ebc35a80df0266513407c80bb01d23cbc332813501a218a407b85390766040c2bd86e5036204b64f2812d20320fe480e412d87e60fb481541038f5e1ad409994230166033c78d40e981be1ebc35a813301a215843c9952e80cf019c78840d181a21ebc35a80df01d103463d786b501be04cc2b0857d02c205443d786b501be04cc29c80bb0c521b7432c86650c82283436389d5049a508ca2685610c1203e40688141189e401c8078fcb20160fac0b440d181a2008417482ed187903462ff818500f202cc07c851301a201c40b786f90f0a04b40818c4f1cf6514a081c18f034e064c081851d04e63c0a0c9c10705523f4a0c7ce8f1cca39e4157851c830b03e42898157030a1be4068816f8f821e640fa939f0642120c09e414181f205020b0c0bb0cd605bc36e41518f5e1ad406f81330a7202ec1d997dd2e463cba07bc7af0d6a037c540813281a3034429b40df8c520c1406f80f70cd619b405988dd01f20dcc09f86650cb206e432087450d6a1e7c3cc85130a7214d437c870f2fba17fc0a685d1068a06245fd815504b61b64096900b1e12403c0619006825b02cc0c2812d067a0bcc0a88b67141e2f3c04f8d7d02c1054619e8393179a05445b2412d935204b20c2c18b05e60614571418b93522b7a0c2c2f315920544559415796062ae45898151159905060598f091d02403c80383f3019d04b661e8a19187d037e07b866d0cd6037a07bc0f72846055a07bc0bb01ee61540b786dd0986050207bc12d24c2158407b412d817604b436e8351097a0502096c12d0db606140a085611e5e1e3c2be4185b0be0c0c3c787830f2104b6b4b812d028105be307861b017604d4b1f870f064a0652096c0bb097a1b8a05dc7af0d6a02ec099812d02af0e740a0412d81760a8c07bc7af0d6a04cc06fc8dd01f2003405980df1e3502ee2b0952f01761b243c78f2e81771a8c05d40d181a240941ea901c81a30f7c07b40bb81a23cbc33286590f6e15843e083210a7204d4bee86cd289a03e46b180bb141a508c0968157073e05a40b785f31df505be0de81731cf63f220b4c021020e17fa0abc07127b606f40038172825b034479786650cb21edc2b087c1066e1b34a268513284601cc826815505ca3912081cbc916c230cc0a88c2e81ef0fac80b40ef889e113480c40e9897a04ca05dc0bb01a31c3c38a871e819f0344a6a40bb8d96020ec2f8f2f028101b63a2802105da0d7c14740599bba016407084b500da1d140108363289a0bb437e8b652ae63132036c07700da03845c2406d8e8a008403b944d187a15847ed82950df23cbc3e0832126564abc3ec86cb0e82333c48581111991016603b805924de2faa02cd44d0ac21d149378211179a2b340368b5080430084642813f1171008602c8c9d067e2bcc04180bb192600843ed8c9881772bcc02c8c9d010622e493789d113422f7a041c0831932008619f80bb192624145bb968b004102ee45c8a232cba2f7a041cc9f015222e449298071452324a036c339013e04b44c8881f06364854054883903c60c24320805b8e2a3cba02cc05919362bcc02d8b771172513420e8c3080b7016464d80e115e6494c64980a90f9101661be92e115e601645bb925319260e1c42e881b2c790166579809f00b227246184059813e22e42b0835524c219048f9802586361452010ca1517bd000e0cf8021034229e401080bb033e068402c802104c20b1c03680e9032649f4107819901aa04fc5118a07010639a40678003004a010c400928b12ee5f749ea80ef141a016a077c30f0a5209c47a181572139020e511934a80b303a40cc82c700da49f40cf805900420b9405d8a2301de02a40418af31af6324a077c13f01aa2e4c5814083858e01640cf806d24fa066409f8a2301de063c0ba810105ca37041b287a501aa0cf4458825b0106012473487c90166486462640ef993e335458f8be319fd03a601085f90bee0a5a054c35d06c2327a041cb1f15e60d941474059858e1f740cf8021034229e40d0802101de0b1c054830b01d2) (ReplayFast.packedGroup 6 0x335404c9525104624344f79543199d0266007806d16050166036800f1992003c03688570abe138c0108cd30696018c66a87a9096a146c098881d113a0a74440837b187a040c0f38a27255e19ec2be87d909aa171c075822080430264007806d10ae02a461e802100b2040a054c00f00da215c031898f19a90086007806d00c6335451288ab00424b1c6654099801e01b442b806319aa15840f39553086e1dbc2648513020624fc61e898d10c612cc396832b0faa2474c0e81f4811f0bdc290872f0ad20262031c0b5020601b4007808f19a60d2c0678063199615a442b8b030f4a146c0988819103a228c44e850129220a7401086f9187a02a41428ccf170a558404f8cc90166110c25e8f6a816b01b4007808f19a6018c66586ff2d81023e036800f00c6332c047802101d2040c05a8b85068e4b844d640b580da003c0608beb175e215c047802106ca15840318ccb0ad2159461e80b50c910306036800f10ae508c66780631996023c0f28020811f1e9c036800f00c6332c26585691606215c0748103115630f40478b852846486c6678beb249a494ca1e859f199254dc48980c111cd023e036800f10ae018c66580e9020622ac61e87a706aa586c131837316060764a4c881911461ba4080813d05fa4c7c047863d03ad03a6036800f00c6332c28d88570ac2033c581944d00b2377407480f924a626a45c286f9013e1ef42318f10819f01b4007806319962c0c42b85130aee14fc067805901d2494c1a18247135255dc5c280210df2207c04f83730c3a1ef442c88390c820c8ca2a985317d5033e036800f10ae018c29f85770af6144c66584cb0ad22c0c3d28cd3069655a440c881f103a228c4418839113a14042199491053a136c01086f9187a0e9c054828505fe333c5c2809f019e3324236846b2ebe19042cb80ad28aa1e6400c808d17d61b5c7118d86819f01b40078063199655a440c88a30a02008429f881d113a524437c829d187a0a145c280a9199e207c41c8b03145e0d145f540a980da003c0318ccb16060adcb0a9597187a1be41428b8481133dac4bf902880c7003c036885700c6138c5818089020614ac05480cf187a2ec407c8343144a1c1c49f82f7103220747228e5d0a8a133442491fd108e22743f6857b00ea042418c87cf0f9a09f45458703206220342ed85b90d764efa067c06d001e018c42b8089020614ac4c686f9019e008406bc3650281033e2b0835524c21e9c1b981152c3618dc31d875905fa42ba054c00f00da215c295903901f24d5c478898d05264584b59811525c1029693180f88113018c036800f10ae14d4aa9805880c701b40078063170a334c044944302050226007806d1b0233245818857045a565c667406380da003c669834b10ae510c08180630262208c48697d51b5630f43208a23001e01b44bd818f199d018e036800f19a6510c081885700925f5461e87e706a636acb0a86410df2018c2af84b5086e4f2c79998192ea257b491a82d52fd61a5a031c00f00da334cbea8c3d16061f1c03181ea80db04fc06b400f928a02240368c0306be5a6400780a51a364a74492885d13a233fa052c94500da5a640c2944d026501b60c2806d01122b340528c01067e276c0b740a586f60224b4c85610422218c5a8841d1799003e05280a9001e040c044837d258e4854970828e814b02940a896990112033c5fe40a58152550c05281512d32294468940a58152054400781032d320df492981350bfe065c1af81db16322e640ab885d2abe0bd41bd88630149076e0a89699019f003c067419782a2003c081808917fa296c4558bcc826b003c08180a9258e00841778089242a0cf41bf885d103604d458c815782a2494cbaa8b98826b5a64054833d02a2003c261963f14b619ac09a8a1b064252a4b368916815305440078089128a5a646018d15163e0d7c0549423173a296c04f899118b102a6054810282a305440ab8b1d01122b34007959d0205055e0448151159a0d7c4a28b1f2d32269c589800f02060df42b094231572055cab9864105ea49841aa8ae082a305440108089032e076c50a967f17f9076e0448945142a300a0cbc1510042251467f967f0e7105464a2833d06ba003c08182ef06fe217440d963d19fe550c39c400fad320df4007874500420cf40a89699001e065ca44869e832f065c19e8089001e1d1490a80211632076c39c4197867a5a64007874500420df4aa981518a6a26bc2ff400f928a5a6468a84bd128a02ec68d833f2d32003c29a956119fe2c7c0448c0306be037cb1e881b10ba0dfca618150832b0cf44d740a981122514601959d1a3502269378945001e02a458f949910362174aab81032b9a0bb40448020832755cc18d8348830b265408140a9830a578c4a280491aa6316490d8021015221f20c7d57f2dca065a0c2c94524de2e720b7d57b070e008417c87450205018e129862906a60c2cb0e95810e02018c04b89bb2a661904102416985fa0b320b0d423026a15840f0415185da00820a0c2f10e620c54a30971b11e9043682390490ed24102081cb1b020634640868cd106c2188419e87c9070a33ec42e881b13a2345ca4c980f1736025c4f4410d827e1882081c6210c1a040c58d837b0c4233ec0868d170ac208444318b9b067a3154b1e881f103620e442e963b06360d7c53e8bff2902))))) (q (q (q (ReplayFast.packedGroup 6 0x2f921ecc3d904de003c8ba43d99db2092c76843d7940a279c1e2c25b23490e5688091030496441a193c47b239d0afe02e94dc847b08f48bb8ec504de45ba11ec23d001e096c8cd423d9da6092c76d4143836606dc0a385bf0c4a188c1ec910f064e447c6f783c526fe0f741ec81b3028e16fc0db8625064e447c88783c50c46170485285bd224a16942dd81a121be4dfc6f783db057e3ea48908395098e448c11e814307ae302a1eecb330a7d0f6e2df81b3036e18941ec8327028e447c31185bb26fe3cca1a2c34522310f6604e857b036606dc3128213842644c21ebc62500c50f16758825b222d051e1e2861f0c4a051c1eac73905260e020a3c5bb0b7e124c30f83c512b6051a09ac135170d0f4e3978614878b0f5431282890b7e16ec31185fd07a60b9c0ab8289001a124c1e28b2705161bfca9e89070fda07843c043d38c4a0a24006849307a50f563128289001a18940ab8289092616ec2de83d31e5e2ca21e9c5bf0b76256a1e2c95b16090f0e8c08ee3052e46fa1e0ce8b04c23a121dfc3c1077e0a1c1418ebe878344fc75e829722ad0efe75c823f22850ede7609149050e45721dad079050e41ba1d6d78909dd0ea637c8218874b0e9412382651da10e9676c828722e90e7e14182971dbd0e7603881be87373bc48d4825b23250e661cc91850482462a1ccc297001e471a1cad0c530a200c4762439381f22c1c80942a185fa0a8209ac995174902a64e9813501510dfe17e868286f32e2446d8b8c86df472c11f91b686db0db48c491b7050e3b9a1b6c36d230209ec768436d840a003c771436b80f204a21b4c52b01ad0d8e88a911d04b63ada117c32f045e09bc13991ca86a73b8c12d919e869f1ea42af84370aba02dcaa384f9090e17bc37887610abe12d432e80cd165a14fc1d785812eba002c33180ac869b13e4ae0422f9db2467c8d3857b04824692065c2450195074e131822f0306074cbc9807f272a48121a4c5392ac1088e299955281970c144ba82230306032cb0382d30c2e198a1a2ceb304b644421a0c26f04963ab219fd06109ce447219cc5c51c310afe15f898286673bbc14a8ed0865f3b9c77782691db10ca67ae8f6d052a3daa18fc6df0431084e18f82131d6e003c23d847d0652558c95391148653445420a966f00190c9e193827b040a3ab2193ceb1001e443a18fd11d04de3ada109ceb704f644a20a1c1430bbe00dc3188831106e084c82a431da68a0aa2158c2b10545076e2f281da8633234415d431581be142a158d2f105610c2696882fba7ce0a6a15bd2f1056d0bd68ed91c50d76478a16ac4c505a90bbe2af86ef2eba100c4a642e7827e00320a8c15128e6061214fc2e7053d0ba61e8809885cf0eacaf342df936214e45258a390c6605dc4b842d985fa57a216ac5331bb90b461a39468859f17c4c1a42cda68a0a8a0bbc6eb124d01de1678b052ad600340bb80770a320b341aa818a859f00340bb8077059e0d541ab8adf11322ada167c00d06f61fe20bbc00d258e2bc416785610ece05dcaa386eb0f6625bc38d8c8882ef2c14aa3800d258e2bc416785610ece1bac168896f24c21c6c1ab8adf02ee2ada168c6eb0ea600343dd8647029a22cc55b838102222b2a167c00d0ac21ef410c87c115be0c841ab87d9156e0b3c2ff92c70f662bc40bb8b04859f00342b087c106ae2adc19087d904322b7c3de87090aca029c57885e316090b3637c87070dfe2b7c10c8b0e85930cf44b242c789d23c8215ed18d040a472215dc3d30c0d0ade1e984aa85670f4c25842b187a612ba157c3d307590aa61e983c285470f4c1e0429d87a6182a14dc3d30951003e1f8800e852f0fcc007429587de003a149c499001d0a2e298800e85131294007428787da003a141c3eb001d09ee1fb800e84f3145c007427387ce003a137c3e5001d09a61f1800e84cb0f84007426187be003a12ec3dd001d096e1ed800e84ab0f64007424b87ae003a123c3d5001d09061fd800e847f0fe4007423787ea003a11ac601001d034e15880d280030f7c000414f86e6053a002c63d0009026e1b9809a84670f7c20b403780aa00da116c6c9094d089ec24874284471664369413382663f82110c50514f5086e193829a84332634002421790c60012107d44d000905e61768178841b128c3b9420b89461f0a077d02d01de3c3a104c5bf076d01de2ff807704e908161f4800e84070754bea8cec83ff14a400741fb8bfe51b413a409d813a00320fcc4b9259e29da0f7c4670a7212e449e843080f301e40074197813e02845a94151832e05444a840d381a62ea20f6c577057d07ae04c84870dc9079615f83d083c728b417982f915d5078659382f91609076e02e94d6832f2544806811d1d01063e8148fcd023a3a1a0c2c2610862003a0b7c51b19c5055e24b800e82a3047c08d8e888283075417b82f319d504d6226962c825b003c096930d104d04ce2b0800480f700ac2d583f3272201ea091c5c525d10006254893711260004a7141038a420a22074d6b52d21033e4a783ba817f02fc0b640c18cce052c2519636816b56e473d80ac815f10bc091800e8153274c7a784491ea50266215839f001d01b6230800e80c70ea4007405989ea15142794021861e06ea007c00f00da00840318cd500b2332c1bd8241015d016602c806d001e0084669834b00c6) (q (ReplayFast.packedGroup 6 0x469a299c09f171509a68a08269227914c612a824b239514a613491908a4f092c8ce4525813a09a414a916e8a470cf43f243a3889e48ca15ec3a3057a08dc14191868a33010c949451780c61ce204ec09d22ee45c41309182813b02748cd8255235d027612382832341022e045809c8a1f256c04e4507a4ca02720bdc17b0139141670a809c862b0c5404e42d585aa027216fc2df013908be117809c8a07281404e42ef85de027227ecf2d013913e6548809c869f0d3c04e41ed83da02720f7c1ef013905860b0809c89eb366404e44f390b20272274c9f3013907e60fc809c81bf037c04e40f381e60272068c0d10139016e02d809c89c7258404e432d865a027226fc5730139136626f809c899b26dc04e44c793ce0272262ca4b0139130e505809c8983293c04e44bf93a2027225eca23013912e648e809c896f253404e44b5aa5e0272259c9dd013912c653b809c895f1fe404e44ad93960272255cddd013912a66b1809c894f558c04e44a5aac2027224dd55301391266a8e809c892f4fe404e4491a8660272241d423013911fe988809c88f314d404e44758a660272239c539013911b625f809c88d712f404e4467896a0272231c57d013911862bc809c88ab15dc04e44518ac20272227c55f01390d4e1a9809c802f005c3198a56888f09ec8e344438ec607d43864439813a2474ab185eb130614d41a24433886610e477082831dd910e614b8287237910ce8c78ecf047e45fa1a4c09d279200cc84b928282c702741a4855f0d92058c854951c83bf10c4ab281de8863357439b8cc28447027425a855f0ce2298a03dc2230139012e2ea804b00f510be3f5855c885b027429c8048885712e404e441dad662694090986e823b40e4748811d1fa9105e23d854082af098481841438286055c006406d8f2e1d2403642e9813a15ec3c4853905d1102697996a480db0fec1e8806c87f7270404e43f9a50602721fbc09d015e124c11743f5a0d6139c8a94345806e18ba1a0c34507ea0d0488643f5868a0d040078eae87e71cfcb0143f18c3e1d521f7c1bd24da02ba1f6c43701810fae77891c104ca46a21f4d7010f2d0f96372887101310f8625d8df287bf01e414480e4856f3e2406d8ffa81230adc151408b8122022c93543d78cba0decaa38de5016e19ec2f795d687ab132c28d845082af055c1ea43a3a37645f414a91b487373d0c2cd813486a70cbc19989e7052e472a199c241001e4642197c3331dcd078613d825d040a3b0a0bcc037248904fe1d2835281fb11fc23e8014801b003409f8b0507362bd40f08b2b2a860cbc59480fd02f10786006813f074607844cd8b0483c32c140f082f3041e2b8a1d1c00d027e2c141b0839b15ea2ca454a8ae313360b940f087e704ea05a42b48abb30b259d41c091fd0c52511439497d72b450e6e006813f160a0d8e176892082f305e455d432f8e8a2c9cbdf8ae306fa07841c08a3702d22aea0bcc32f02f2297c57a8745164d0cbe1be835d15ea1d140f082b8859b15ec04e42bfa6ae23c200ecac305ce2adc00e8ac52ef208740b69415121a219417c94010e520afc6e38ac6857f4b1c3ec8ab506b624a200ec2e7156e08740b68ac323d6206c42e801d158e4b1c55a8a25042e2aca10ec21d05ce2ada10ecac3043a2b14bbc88da843b0afc5598ac3001a0d5410e8ab513be5594563421d95860afc5598217158e087448d88650745085e1bd8216857f22ac56142ad9652029c5624293865e3b9c95383d884b745948a4825522a5077602e82cc82f714cc53b4167889a1ce20adc5ab10564a2c43788d325a2127c15d4147a316255c8dc414385120a4c39c4037806e015e09f809c806f056c31281470b8216fc2dd85bd00ae464c8ef90d500624304412920d006e3f1423e839b036a44d201bd135036a06741cd90fb08f600dc8ee405782b6051c2e085bf0b7a18943118587028605ec12d816707ae44741b1882500ae068c90692d721c24c0c15f913a82cf096c0a3862302b6059c25a85870c4a16f42df85c1028605ec2e085bf214a3eb41b190951bc207747a6425b8b7e050c88a417b88fa11ec0bd81a3222a3adc0079131250e046c830417b9346445487083df226e177c01b825b02f64e7c1568fc687bf20c494583d7a14a61d489c414382b6051c0a185c10b7e16f43128623036a06741eb8ed1232e43c485e80292182209490692d726e2466415f917508fa11ec9cf825b23290afe2c3858b26d64d9415f43d7813a16fc1eb809d0b7a17042df847d08f60f6c015800f07be15ec8e743df88fa16f404e85c10b7e0f941ef83e087cb15ec7e043df806e0f7c2bd90cc87bf20c494590c10af647421edce7707b63aa212dc5df006e42847c8415b8c4a051c0a185bf2292442c0da809d1d82003c1ef4147828e16ec8e0809d0b7616fc4ad85c1028e43140a186250c4616941f4913f04b6441401881b5033a0f94873933120ca056c412920d0036456c95184fd00d6548407a415b82b64b547a981d901650fa60a39129036a051c2df86251dc60db41a9933119650f9e948983483bb113c0ee813487cb44fc8aa800f1d79096e882913f229606d412d435386a6460212dc25b1d790f8e88a911d049644c21ebc3d907ad0f8675490f1001e15ec87c43d78af60f5a1efc57b22c10f6e7608ef31dea3b4475280370062) (ReplayFast.packedGroup 6 0xed61da847308f201540918349008a1e5477743b588e611e402a812305d250e41a480450f2a0ece1418162873b0124079434985d60b3c69f42e988e611e400580072f7a0f449ed8d3f094e113c2398a3a824715e402a82cd008a1e54239812304a90b862658d91025d04b681582972031015616680450f2a11cc23c804900aa04b417491bf1dc60a5c170918085d3012414c816305c315c44f54299850e0f6a0b1ced1047e4642096c2cd008a1e542398479036201944c482cf271a06ac103854502861a7202ac2cd008a1e5423984f7036226240228473059a1e5427b81b1009211e412a80550ace00e42c5808107024f240098aad09aa117202ac4f725d20952022c2cd00aa10e42398479008a0e6409681630ede12f46fa4163808a015421c83990b7611e4239812d0bce128c319816307f21e243c78e232a0e198c13680f30ca6391c25e8656825b10dc41084b8808b015421c847308f20a6404c83bf00e201141cf812d0236160c079935701d65ef2022d33325f206fc02280f2859f01949ed8349094d0a6602a829900ca017c25b429988e64e3421c8055089e4fa212ac43104a907a69c683f880ab11541668299059e07a42398055087216bc1df811b076907a62398589053201940a181e885330b3c216847308f2162405d82e10f320a6417583b30af6161c2c886dd04a61a0214cc0550b5e10e423983bf0236160c9ab80f905320e72170c0550b5e162421c847308f20b842fa82e9077e4d5c08d858287b70a0c77742cf80aa16bc23984790b1201c421c878f0f124f644c185eb261a0b3c4108f9f087a0f6c01195e7105a0e5a1edc5c1076e046c1ed42cf8b1211cc23c930d0026015421684810aba13543148e472aba4d4a096c3bf0abe046c6b640558b1211cc23c82cd059e115402a8137306d0156239858926664be4c258587059a4cc423c82cf219e157421f812d0a4e015405d85b913a901562398589059a4cc49cf8479059e01c421c80570af6313c9e681a7138e431412c81d90a2e0bd48c0950d104a48348058f8b1fda015498145178a2e4062293c12d0b1211ccc25858726664e7c9988479189e050c1b980bb0a4e3532096c4730b120b34998847900de01c421c81bf0b6e04b22dcc6dd04a615022dbc0e70082007a2d7c5af059a11cc23c858927b216dc6d38629028516de23c85af08e616249ab930c8b5f0b342d784730b6741ec141907e8b5f10e483845a1841e03e22cfce7b25911626166843908e615e415f8539036a18a40a18ffa8af30b342bc843988e61624166843904764a9c95883c088730b342c48473087213dc01c823c887311cc0c0803f1c8e18a425e84391bea12622cbc137096d162623c847313d6162400394390b1b01242b8458988f211cc4f5844f07a24f6c2c98587094e223c51d45839b4e15f674182831d1515362a690768af701949ec80711cdd15e6239813e853f5e4c14f456188ea118a1e0c3c10ac24094132902a8ac30f042b0823f204115b622d97dc886310c41238283234d09568c08255237d14e62b685388abf157c6b882831ad1157e11f82871c350ed60a18ee2873f0e7c1da8297047e41b2293c26300e25f0cb6d44f78a4e157c27b82651ddd149e8df919f04e63b8a27bc2610abd10c68c0917504c24642054c0a90269095612a919e821f043c21843eba7b61b921d9c06516664f6a10ac21507d609be10a8ef1059a46a413791cc842b3bc410a83b3001e0b348e644478896149a1d9cef1042a0a1c8e04399889e119c799421587320ecc10a84f708ce1264287803f0ae60604223457388ce143c21b844f21a615c210ace4d1c3a16fc10a40d19cfa034227bd19307324ac4953903a888f111c8dc43b387323b2c77485bf076616fcc08849887333bc411f83990af213dc2b989ea89ef08fc27b857b059a38e4079457ba5620b348164579848247322bbc4f701e515ce1668e390ae31264079803f11fe162c2c3882e873308fc2fe8399059a45ea2b3c41b047509de01c933682b3425c032938d1ff6367c7ff8ff71e0e4f64102844b07f23ff400680d903da3e22016c3bd005a3fec7ff825d0ace00dc9748ffc805b0ef40da819b034e06c47f1902b1fe2403c12e856d0bca40cc9a1803925a640fc9e48fd10b6e09dc8508831251643040ac802d03b23c4c25b96048adb15b41308283202d15b681282472039159e7fb82471ff10f061e08e868acb015c2ff45638bd611841f3456184e60984743455fa34e08fc76c455b86c227d22abc3ed0a1d15568e59189050646da2a8d13522661adc89b43d98bce0d12199c5a10fa90cbe197833323960a5c8c443c587b246241e28ee68a9b41c4123907a8a9740c411f90408a93407411f8e82873b11e423987930f1e23c41ce80988a8b11e42a741df8df627d40ef45398a8a40aa1cfce9b1d2e0a0c74e41e59dd60e7c766406b80d60792134c2690a71151681082552031150e7af82831ee906ee17281ba8a831a0431a848c8a7736ac614418f826e063a292d7af09690276292809c847b4f2425b41e1847a078411e853b1d8e091c76a453d84f2408a29dc23d04ca0a1c8b8426984d2457c125914284d30ef412a82688a73453c89e8295229914de0a191b30e710e6e103839a8a4f036400645258a4e08dc29245278a4e097410291728a4f149c8bc4535852a))) (q (ReplayFast.packedGroup 6 0x904838907f02ff05fc08e43efac9652421f5c6eb08d6507c9ca86dc87d311ac95390a907da1c9c60e84b881c70dcc071904a87cb17ac1f343db84aa0896166834882ef18cc0bb41e9890a083202fc56503d20f6c1de846b04f20f94112853f013a06bc0da84fd00be4e3425a97af0d92015c1cd43e583d208ec1ed41e987b60ef4235872700be4f2401c81e887b70ef423583db07ca113c5ca84370d9211c4854850e87cb0f941de846b027d0f9695383da87c317fc254827487b70ef423583c1015d076e0ed936a87a717fcc2a827487870d2c67643c1808a14fa1dfcb11161a2c3c37f872f0a5d0ee61f286e687571714438438f871e38821cfc4a3075e01221b5c28b06d50e5602284a486bf015c624833d06be2024641435f98920d7c17c82ed18fe1d1461d4371808a118a1afc2b91891078621481e0868311d418a42ff890e0bfa19fc08309b219f2178c2f131450cce2d684ec82ef170c0bb432d88a22222134c33f226109462f5834484870f4c65387371a6d0896033804508d618a404e40eb81d60eac97e803b07f1084ea3280f284130eac07940d1883a03440d0d09700724f2425b823a81a30344125829522a60194478900f036a0892068d00711e2019413481b5072902f605e82e70c2e0cb42288e7d00e611ac0d0825903660674104847d08f611dc068867d0c6e0ddc1214209808a114473e81d19a8a0ee41e241a180e6011410940bd80e611ac01b80bd2532068417380b7161e2d240e8836106161bf457641d188d601cc05e81a1006e4a64128867f0e1608220d0c25100e602f401b81a1061a07420d0c46b00e602f412880372532011405b81d105ca0684182864106664a9c1a0433388fa105c4d1822713ea2b2a0e8c46b0cfe19e40e880451a8a10741dc83c5273e1e6c4bf9227291909462358073017a19fc01b92990c8217f41c084930366091410480450f62351420e86f907721e6c9cf83c484130114235838115b202dc5a4868b239e04848b440bd88d600341c082150c9636cc10481a904a2025c05e420988d6085417382091b6600dc022896b06be1bdc199847b06810d7e2358381001a08543258b4915da2a54587425188d608546d98381001a192c01b824515b20dc4235800d0bfa0e042498b490d161b1447188e523fa221ca1e854700c6114a05ec0370bfa11ac1c08493040e26fc0d9824504a219ec56c8b0f16920d7c34586c511c623ac8fe883d10ca5a443e5816d0e5202f4572420988d608546d98045251a1054104820703663512156c2ad013e0ab40508ba685330a648d240d3aaca034a1c9c045099e14fa054c207221202a2181c3d50df50bfe7d1809885bf115459941b9a9b2539c3ad415185ee0bcc66d40d9948a036406d8e6c819b19d41c94067aa86019c06683050989033602284bb00ce118c25286271ad6054416f82ff0f3e06e434a93d7026e033216fc1510c4e011403380bb060a33920a8c627008a12ec0338151094a35ac05d80df298609d41b985c32e4617241f08487030a04f4039819b02020c1405d8a412e3203da0a8c25706060f8426285c305bd03361e58045094a0dcc3138305098a12ec0a8813d00fe121c06696ed0336053a147caf1161e0d2c4d6406780ce02ec02b828f161e2bfc19e89af073d0a3e02b8067051e2c441b18b00851f0a3c1df439f884209d2147c361051e5854172839e877f015c578834b026220644518501084227321dacc871956156c65443b3808a126a140c28101f10b1e1d982c71bb63d92163c4e5058d0ece7928f7909ce3d9a127c17105da1472033c627008a12ec1fd849b049e019c3cf93391af217d41e38764849f1a8c06a93d680cf015c18584bb0842189c05d804500ce162c12783e909660f842e489c480cf0c2c07c84bb0842089c17280450936189c1d988fd077638641f78d751cf6094c033828f02e10ece25d8045138a0c2cbc3439f8df213121a4c299234a14d48ba42998a620a62194c3290a8608dc1028f60863f094c37242e983c2261405742998a5246220f2c15d251e0aea091c0f52cfe570207dd1ad238a099477b4071863e141a037c4510ac101562558045859a01143c9878d0f2a11cc23c876700aa1ad421c812300e20ba4219829903ca01bc1cf80fb047e0a5c00d90ee81f70ecc771406f859a01143ca805501f61b94091806f069103ee23980450f2a0b3421c847900aa048c1748299076611e42398123059a01143ca805505d23b8c21c847908e6048c14c93db000e004c11f80fa83cb16ac2d481e5047e45f200dc5d50c0a4bcc00d4299887201143ca829923210d2623c847302460f442c38055059a01143ca93db0dba02ec09b82532936150214cc05508f201143ca82cd08e6048c1748299008a1e54096c2cd237d03ee16680450f2a11cc096830b01f50ba60d8806507d5048e0228795087211cc166825480b71194a1c856d0016001c4e74055859a01143c9879508e601543d3845101061684091805b2872001c00585c525d215b41e089cf08c9048e022879300aa16840418491059a1e54239847902460ba429c82eb059e35ba174c57d00e60a1c2a44123808a01542d082cd0f2a11cc0968045059a0b942ce405580aa048c1da8045059a11e423982e928720d243ca83c2876b11cc23c805502460ba4a1c8349008a1e541da828702c5) (q (ReplayFast.packedGroup 6 0x40c4016800f04aa0194478901f05064102017c2f1197a0be4645402d801e425c017804f204e055c016404fa562003c01c9097047900be00784670475003e00782cd001e012402785fd09ee014477182831da200bc22a80450a7e5f7459986dd028500be2fe802e80a301142fe8049052e08fc8c0805b0aee14fa027c001009e3bbc028800f0782013c777800f008a0d1403586d71d6d01ae0278eef00d63b8c00780b11db2012416f800f009e3bbc03580db1dc601141a280b11db21b8c06f848d018e06cc1cb40df809207b206dcee301623b649538ed1009239b422381ed1ced02c61de92a7074901ae0278eef001e3b8c024806b074a16fc043406b801e01140278eef068a012403580da80a317b42f585e91d523b6407d82b509d6076a027c00f009e46fc0289367206101ae22785eb016201ac9c240518002046c1db81b32251013e007800100a2013c09f80450bd6094414380490236407c1db81ad08aa42f403583dd091a465406f82151cc2031c7b140df8dae445206dc5eb089e143c21b86c907da2082027c00f009216fc953804f010f011425c80f307b20e4c38f404fa54e0114128844f009202c402786d7010d02c60228251089e1b24043d0a927950146143816300a2016e958854a80a3003c017c0450a7e13dc0248576801f003c013c36d004e00bc02891bf04f63bba028c241046e3b8a017c36d004e0dbc773402788c6113c953400f801e0cbc08e804303fe0cbc2358ee7239609cc03c91a50702100413786b7064d003e00783bd02fe0f12007c1ff234a11ac1288ee700f2119c05e4001800241ec233800120f610ac000907b082e003c83f8295048241c411d8e9e801f000483d800f08464c6c838802720fa092c20a9076804f0004166907a801f000483d82cd000241ec2158e9f20fa003c0584001800241c40138051005e021c033800120e2024424980df00b6142c057907720fa009c27c8e1904ea048c2729086810f0004838802f0122124c02d8249015e41fc01384fd06724c1c043405b805e00048388407012241fc08e802f000241c4048805b0962009c1048519010f3c9c84086bd02cd016e017800120e2101c74f809120fa009c24986b5023a010ca398209210a3c9c3ba80dd053a235444a82b308c611349499080805f009c0009071005e41fc11f8261046e3a7c83b827720f900be013800100a241c2013c00120e2009c01785bf00b641dc12e826520fa4ba474f405b805e009c00090711b9a17aca8d8e9f04f641f402288b500b61b242b9405b805e17ac0009071004e3734a8d8e9f04f641f402288b50926420c02786d70352085485490571cc23c9a027c44f00b61b8a017c027000241c483f823f04c23a7c9f89076804f00048388091093500060178027089e00041d38493040a0a1c2a6907d1d3e17ac02282cf0aae0d12017c027089e110400083a7092637340178e9f0056013c2069077010e420c2f3850f086e03cc2dd93c7004608343769087210a17842da90bf26b20aba043c027088200042ee90bf10ea418492f81a92186415a027c49b004d00be0138001084a126a013c0010926036c01784250822013c01384b10e721144bd78449045a4202027c0010c5600be06d8205009e41f2000d07f03ba41840178f91088e3c9c00086bd033900be0ee80db092616cc017840f20fe0e9cb8e90830d765c84793844b05f63be2017c1dd092616cc1d3802f084d00ee01d808683bb07dc0ee800083ef0e9c1fc41dda0fe418435e90811b9a07f405980f301d63f52000c4930b6641fc0ee844100023a7c01583088003077424d81dd088241fc24985b3081e000483b41dd92fe3f5206dce9f03ba3c9c0fb80db1f224cfc017811c83ef3a7c00684492102077479380b303fa41820eec0dd08960032028c02f0926118c98d85bf03ee11fa017c02f00a23a7c11f828720fe02c6953907080a300bc027c493009e09dc838987f0b65013e24990770a9a098498d907e805f01142498475012241c40178425081e41fc83b804f0002112422590811e4e00cc83081fd0afe02c421f848a809f41dc2eb84930d6a1af435d908120c2420c9e381a70336415c82f823300ba07747cd816d054e1ccc84385ef0ec21d7c0bb95c127c21f4c19f402f812241c474f804f081a41fc01786bd0d7642048309083090e3e4406d800d08960144793402f8b563a7c0178f2704123f520ced08100a307f4059404f9d3e024424990770132009c830804f1f22123c06d86d10701013e0138051033a417c2f282b101ba3c9c99f81b31bfd009e35a90610286009c840804f01221034212907120ee3a7c22485b1005600349c5819d20bd013e0279071263616fc1dd81f780860472027c6b520c2009c84086b921060e9c224800d036a124c74f81e101b6121c7c840278286124c01384630aa61144116867f091207f40fb819d080a1044793905720be41c40278e9e804f16ec0a1849301221034212819d20e24f1c74f8e950cfa07f40fb8f27004e415a048c41b1d3e3f54209907b080641dc20c907f0086024420e80dd01b63c9c99f8f908123010c209907b1b9a024406e8c6b1e4d0246220840320ee014420c907f0bae104c048907a883b23f41dd90570b8a1fec35e9080841300ec6e6820912fd105e166907c882b10544f080351fa9105683e8e9f001e) (ReplayFast.packedGroup 6 0x114410841dd88ce4f2a0edc46b0db9073e2288e308367114473e41ad808a1e720d3c0450f3d064602287a0830f0d0c3014067872a019a0bfd565169105c65a397ab1691019e0228067010218a400781590f3e4e7c1a4415182e23eac0064031815e00c42224147aaba00340a3842b04f201e4215808108c201248988ee7036a056c3cf85f507cd051e2668147028609e48db414788560cf4b2d8361001a49bc26680550e7a1ce469c95971752354c2fd8c6482470cf41c240fd801a01e4091408f868609c4abb8823121a270c07e85ff07de1be4047808281fb03f466d8451011e020c93086f9064606446438305149903f61a1827105ee22ac0bf408f8c82051c05d87bb011e0dec257408f99be19040a380bb0df203f40a88cdb068609c4047817f8bfe03e42958e5d2072040423a800e81fb0d0c02a83ef032217fc64380fd2aa9051e6d58cdc820710ac0a340bb8f4e003410c84f3187e0c841928357170e02cc0b881a729322074409810308d612ac05d824d0a260544095807304620a0478d4103801a086461f84f306ae2e1ca4c881d1026207c40381a702e21904228873907be55740bd83fb020205fc08185fe81af035c66d414f86aa1e9c16c961a81af06b41aa84510f4e086428384630df21c6c28980d7190e0dccb0d826305fa18dc0c392c30cfa04cc0e78189062e053a0d6c46b090608642838071034e1c4c38d86130b0a57f20d4c42b14f1069e3208bed170e00340e381710a29068668284dd075207520bfc389174a34841a383ef0df2145410c84a9063631844c88cda82fb10ac7b940db8d2e007c329832b0129024625c8437089e05fc2f794bb041900fe01f808702fa119c04c83af015e113c04884a3034203cc2cc93c702fe4be40ce81fa8123119c0be80af013200fc04384b9086e122c2f785f3026e3a540488ed91d523bdc0ce82b501b5068601f808702fa119c04c83af015e10dc245844f0eee0834966813707c20676250809082fb00fc04384b9086e119c22785e70936106427a93c70b760834aa3843708ce122c25c80d51be9021e1e0849a807f00fc1ce8467089e11d453c84df0a1217a41cf939c807f00fc24d8007099e11d426080872152119c27b408788ea011425c8467010d00fe26784d10972119c0ce804508ea00fc043c0990bce05f201fc4d1099e067423a8559089e10dc233848b007e42d404384f6833b12e421b84670916113c05781e10bce16fc01f8023278e11c20bfc6f1086e119c24584b9093601141a7941e82fb10dc23384f501320f341a2402b9dee466401581b30332069418791db013243fc86c8271090e176417a806a82cf0fbc188943e819f386406788fd000e36320b1c243146505760508f7312fe40c2067c46b019d03660ae80d9148a037473b415d81b23bfa0acc081008a4a9c1ff87a0828f1ab4b1a40bd9cb22c3204ec46b0dc9020602280bd028e0564057809d009f00e40408061009d056602280bd028e05640adc1a10691056602280bd028e124c1174147828e02f40ac815b060a01141a989e100165ac4007415b828e056423389ea82b301140ad844f017a05640c2814702ba11a422d8a1f0982002c00397bc82bb051c0ad8159017a01142c6818482b7011405e8159030a051c4f54159828e02f4022909700ca0bac9c693db061a06c41fc89d50bfe015469f82790b3614da0a3c0bd028e056484b804503fe15520acc045028e009a0abc27f0101051e0a3939f001d051e0a380bd008a1e5c23383ff008a0cba0a3c0bd008a1e5c233847b08fa0f3c235830b036238f44788461028e52343d38deb001d051e2a8873904d60e0201fc03f02f902f60a380bd036e011424d80790092003c2b18292828f06dc0228026817b06dc0228027076602f40ff8ee6825301fc03e801e824707fc094411f84320d1c37c83ee823b132c28d84da819304740648ce2823b14ac0b740fb8f56134c07940df86f22e3a06dc5e5063900d696b920d0bca00d2068c4ff001d031e148821881630cf41e1406b8b5a079202dc66f1332051a028c8fd0672081a01ad3b1020e0aa2018c02d062a00c40168269001e13e413a4031806200b40078249000206c401a811f062a384c1fa85ff04ea0f842888391071a125c465873a806b003c01682490362109c8e59161006a47342e2847f096100d635e85a7005a46942eb8001001e0aec468819b241a374c87c4031805a07e4007402d801e102c2088407006a01440189189236e144401690f9033644c2016d1cb0b564584725800f000200b46e983a11062084c92f897f1df23dea018c0510002047c885800f080e0144000811f2292102c8ae841122ca144401a81a7033642dc87685d9006216ac28d80f902da09c40ad815c80a3003c203840b138a445400784070816271402884d7200a4e0489c4051801e101c20589c5226100d61e3800e805b176415584090549003e028804f005a003c02d81b1200a00d44f0822480b70144027802d001e000402d803513c2096c08f82cd0531016e0278001059a40e408f901480a3013c166800f036e016c00080512071016e00781b5006a013c4f0804f005a0b341f14051823e0342027c02d001e013c0da805111e201948949115048e4472028c00f009e00b48188051204e091c80f4051836a17f40ac404f801e00b412a806511e2)))) (q (q (ReplayFast.packedGroup 6 0x18ac00d81c105a601f406d403d804e006c0e4862b013a0e2c0aa869b00e1008609e802b004e18ac00d809d00d2072433280cf0f4e07b40168455010e019cad8848503d6014403f833525360d541a88020806b081c013402b807a00d41de808707a6006c0e58441004e18ac0f6809d005a115423586b52a2600a4045841b033a00041e4804d09d600aa045c0270c5611ac04c808b025100f600d81cb004e18ac04e80fb0e3d00d600d8027006a081c00d80270c5602742f88087090e00b4201840f039219ac1e98a090d0a144caa1806708d608241fc81f1018a06f40e082e5007a05cc551830706b62e4c00e83bf067627fc0b84069804e006c1034035804e18ac00d81cb03da02740168455005246b4013862b234e11ac8cf801b0396110404e802d08aa1ad421b871f05364b3444b91ab11ae117a014c5ef086e083200dc02d004e006c20d8403010e550c03380bf01ea00a401a83bb00863a4201ac0672a8603d4048402980ce021c0139543017e03d4016801b080600a46ff804301220eea014c0af0002019c04380272a8602fc07a8029005a006c126825308aa18ac0cc81a505fa0b1416180c1006a41047288068818311547f38dd500d3010c146842f043e0eea01ac0270d6a01a4468803501f23fca05fc001005a009c00d841b0806021c12b85ff0c561ad41e4819d023602bc275916d0332069432890d9006a234403440af8002046c014802d004e006c201902722a60bf407c4029805a009c00d841b0806021c12b85ff049a18acaa1806708d61d7c11380010792067408d8029017e10d4275919f01ba6132014c257004e019c35a91ad22da175c0d2830f21b209c4014806a805724dc8e2401b80360fe400d8437015e095c01684550f56157437a92cd003611ac27a865b0cce164c106826d0cd609340f886cd0c82021c1298027091203ac2468653081e04ecae8833506b25d7c15080272a86095c126822705ca17fc033846b03be00aa057c01b08d613d436680272cc6052a00dc2530166006a028c33114dd006e013862b08d61ad400d800100a20b9408d80af072e3bbc7368ed11dc6029406186cd0ba63bca057c02d004e18ac23586b50336103c0578f69233e43d48d397c922e902be000808704ae17fc082801b004e18ac23580af1ec63dcc7bf8f1b0b56373c05286cd1f0502be04382570bfe550c02f40518002006c04382570bfe00b4013862b08d61ad4057819b0362103c02890ed22ca45748a48e0322a502be013862b08d6026408395430d6a017c7b18f7f018216ac15d824d0ba2176403880af01f2066478240c1849a234c468928b241a0a940578199034a399c79483331fbe3c12057cf3b24da0624784807101f10146013862b0d6a066c0d8840f1e763d547a78f1f1ea217942d580350631006e0438253005a1154013862b2a86019c00d875f037203d402881db0b261664106848527690146013862b2a86019c0dc941f03b5006e0139543010e095c2ff805f005a18ac35a8051015e00047c38f631efe13ac2d5801b1ed23cf420781991cda046c7ad40afaa86095c2ff805f0153009c31580671f0e3dfc3b887691eb60dfc7c24051aa86021c12b85ff00be550c033846b1f0e3d8c7b9810f1b5e058a016c087004e18acaa1806708d613a4255827501521d7c028825304ae017c05982c7005a009c27480b32a86019c1d3851b06063de2028c02700a211ac231862b0392027405783ab005b00b40c240a988d6118c013862b0152072404e80af090e4ed2057c0270c5611ac21382492525014623584ab004e13a4315858b0b32030402882530d02076c1b9813d2e3a121c70c80ae80a3030423584ab004e13a431581c9013a539c9da971d090e29ac02880ae8183162c235802709d218ac054809d0d46033c0c2802d084d02a60139543010e11ac255827509d2094c02f80b30a363dea043c02708d60f1c1a04065849a095c1298067043a00340f19545103e20e41688193038e2b2a02fc25704a6013e033838901a60542013c04f004e017c03286d10029019602f8065009e184c0438455015210dc23580c109e902a6013806508d604fc0438027009e11ac0db81af0022034424786c900ae017c032806708d602a4aaa8aad0b29034622a805f004e013c309861f002a121408b4087804e0194027806708d6126c0f081af002207fc27e954300ae03541098df50465017e013806508d60f0402f84ab03c209d415f853c804f013c309846b010e0bac0134087809e11ac04381b5004d021e0ff800f09fe44c2032c04f0c264a9c0c090a9089e001c03283d1086e03040ee4065809e4a9c2278613046e021a027c23d009e11ac12a823f01a2019211fc1ff047a013c2358554822f128cb1b871e80cb08f4027806708d60f0425583db022e019417583f906524f6cbd8831f055a0e2437f82bc809f11ac027423d88d608f4013c027001e13fc1e0423d88d613da0e9c2fd03a508ee17c8e58819b0c3c06642378c560fa2119c46f073501b6022806c846301141a741eb88d607aa117c267053d08ae2158ce080bb3144174403580ba00d2112c51b05c10856228896e842711ac292421188d60fc20e5c46b0395029622880a4841301144f642078c56172a102c42b045507f6022834c83f7019c2a741e7889e079a0fcc42b1b2907b6235895c83cb) (q (ReplayFast.packedGroup 6 0x9e66d965f181500360038ceb2cbe308a005c02900ae0034586814908a2002c0138057005200d40068b0d029222ac56f82190df2059a005c02900ae00345868149001600aa006c0070016003402b8029070224b45878451041e0fec0058045001a07fc03180f902b2406a015c32d005500d6173803500522c4401e802900ee2c3201ec029161e510c58640358052015c588803d01c200d201ec00700ae00a4005800d07022c3c325803d1b922b7a020c67b0c461c640c8403d8052015c3a28e2b02da0dec33d86230e320644172828e806b015c0148ab7000e00a4005800d070204449378aca805b04040074029800e00a44ca837d001625140168b4724de079410b80b304b20e2496f402d928a00a4228800b001a011410784b101020cb403181ff22820bb41798aef0e8a2b72015c007001600340a1801f80c607fc00f4029800e26541c0800b001a47ac411890d1cbe2d1440d885d067a47a457f87450fca2d22013c17b0bfd007e2639180803b056c1fb401b88ce10dc59786530d19004e25e80d52aba032c73d80128017002c24d401388ce4e1435786a9086e122c22783cb147e03ec2218663075e0e62005c437089e002c6f282312a8e0884a90400b808a002c0098b4714be25ccb7f908880272514005c0570766002c0b68b0d029222ac9298adf023e2ada005c49b08ea012400784fb01e5002603d800e800f001c1268034800f001c02b80090016025c13a801b026e550c00e801300bd0076013954300ce11ac0e48aad0c8236ac587817f1689004e13a802714125c64098881d113a07dc08e400b8016002400d8139004e18ac23580130aea007405989bb04a6084408c81c9013a07c410089bd0e3d0076235801b004e18ac005801326be002402b8139026e001c033844f1412129405a801f081e0e649c2872b0d2a190433381f10d9a00a44388b93137a00741ac82fd054224ac0a9853b0a5a2c3200fc5970035004e0138fa30392094c05982ef0949002e0038009003604dc013862b1e3624f42cf80e72592540c07c804105fa06fc16b80270c5611ac7bf8eff1f0e3d8c05480d9009639b2004c01b026e009c23581f90ac1001e02b801b004e120c0b082d50bfe002400392c906e90026aa1804e800f009c03f801b05aa39ec004800b026e058424180b30c56001c00981db0c8219640eb801f00431e9c521401f804e0b542ff8161003604dc24180b308d603640324007804e01fc0038009003618ac033846b1cd2070c2db816503c63c22009c02700360b5423584ab0a26120c05987a708a218acaa180670d9a0294283808325820fac2408f191e26009c03f8e650baa004c3b88f5a8027006c080802700ce1ad414e88d125ae004c0f180bc8027009c03a82a31e19002e01382d50bfe058423584ab0a26006c09b848301660b9400581c90a0e020c0d886f901b2006c0808067017a08ec0c5400b85ca006c09c802705aa058423584ab0a2604dc24180b30f4e040431580670cb2002c00480071cf601fc0eb82c105960a0419a87bb00261b34734810d0179004e013807f0c5611ac04e81a5008e100c247400b8016006c01382d5026e058424180b30c5611acbf88575003e02543d38451064a024c0c6400b803604e424187a700ce0064005801302160c3c28383550cb2075c4a5401b8042004c00580190056006c01381c90c5607b404e802d08aa021c103869b007a014402680692a86019c04d93b501ea07a2034c0270c563684bf184f0809b0144043802700360724010862b013a1a6c01e8275040e1904aa1806705ca0c1c17e804d044e077a028c02700360724010862b013a1a6c01e82070026002c00c81ed010e550c03380f90d060144a0f871f0b1e171c0eb80690ab203c4035809b09e101ae033838f06b256841874069804e006c0e4862b013a008407c80670d3600f434180510e3e081c9f68da100ae0c3a028cfe504d900f6038814d01f2134c9e94021804e00ac01e80b3004201f403f80da804300849da802b007a02cc010801b004e18ac04e808708d6121c0f59823074e070c18085ff2982019c006801d014e089201ec0210036009c315809d005a11540438483007a4ed41b9848500a201a44b4855d09aa160437682dd05c60bf40cf806708d64794a608ad080d300ac013801b039218ac7d1972103d500f63948087090609d4010801b0422009c0e4862b03da0274016845500ce11ac9da8373090e121402882e305ba168c0cf82fd259a0bfc00094c109d62b448d5402180d200ac013801b03921904315809d010e550c03380210906084413a80cf007a015c113806b03be01360438275004e550c033802b003607243208001020e0ed4045804d17ce597c646408baa86089c57f8d7b191d01ae013862b00ce06ec0af8674809b021c13a802b004e550c00081070036072432083b5009a275c147404d805a144c4b6402180d200ac00d8027039218ac0f6809d005a11540438021300a4c5ca7385c509aa00f40de8129087e37f42ae403d804e18ac235803c804301a401580270c56006c04e81c908d619940678021007b49b48268098804300ac013862b0036027403481c90cca033caa18067010e1d7c23586b500420c84279803d0bfe04ec059804d061e08a413880710e26031c2e885f10772014c96e806b0791013601580270166) (ReplayFast.packedGroup 6 0x10ac02a926f00ae000c0158cf5027e354c05f402b8856015493780290bf659240158d53009d00a6937802919be0d8c6554029805224b404d402b98ca24b40324003839a10ac1bb955d01aa011402b862d1842091493d82390d521abc0ba800303de047c01e802b00620e0c032892d187d00c60188a950f4a01246434031952a51bc4968068805710ac02a802b06be00c43d28c8f00930d940c3403dac4a082a018c0a102320d84c2682ed00d500ae21580552aba040406a804519ba32a419e8147092a17fc3948204804747f40814013803a003425e807b0026015c00e84bd00f617fc06a84b7077a003423380552aba04049378023005615a40188b8f097e229401e403193b2146c26583ac8057026467a871d1721008e02b846700aa03542538685097a01ec2ff84b70796113caae810124de0cf4065802300562f1c25f862d10ba47a41ea80f707de2e0c1d380730df201b2015c0d5094e1aa425e84b724de557403d846700aa10dc227809f0e3a2724641830b0c5a07bc10d9657258204ea011c051012a02a432083d5074e0e6200ec00d0046130c006802300ae007402680b31e9a10ac02a8151055a2564070402380ae00740268079001e3adc9e69004803b003401880810092011424d800f01f204dc09c8041279a5a04818802b08c2007431183e5034606d430b83f302ae23a4011404180f2011424d80f9001e02040248ee308c2007431183e503a100ae0078139008a126c07c802b010201246a29681189e40c42309291003a00540da8df502ad00ae0408e2b06f61d14020800f0ffe39ec015403183b2003402280570856016471580b706f61d141d983fd06e2551c2ff867b0b4a00c424383cb2a425ccc2cf89bb01da031c06c81f30362425c029850525ba4b540bb882b251621bc469805b2186407a02dc05b053a02740774031a59e04dc0184059885600340228059078e033c09b831480b3003402b80590bfe10ac02a804f00ce02c402380870096029440c882323fa2434a0693dd00d21be414280e6810f011c25691fd01ce50340b48068809f17fc21580550052337c67a844f086e0d2c1f7804f0d0d019e215805500ce2fccb488913122a206c44d88a70a0255dc64789f906bd019e496806701d22fb2033c4ad23fa5034b488bdd2faa05a45e54059801a0cf402c8809067a10ac02a80672cba30b2033c92d1aa6019cb2f8c0e80cf12fc42e91e9253a2fa40b48bda80b310ac02a8945012a024c94e80c110ba12fc025404f861657dcb114027813a02cc050852310c2201c0be8104801b00340278057004e019c19e91eb0572207440d965f1aa60b9444e885d17ae1f944fc8263185658442ff400d80ae009c0068067067a47ac40d965f1aa621745ad8bd70fca1c7461582171851013e0138067067a1fa4b2d402780ae009c25e807b0bfe03542538685096e0ef4aae81010d62019c19e80cb23d6146c0ca88191aa633144518c81123e0162013c0d1009e0b3401380c924de002c0454027809e0b3402b800d004e002e04e800a809f019c02b804f001a0224013404f81a2019c0648089011604f4af18087014e013a044c0bd1036217440f88070142027408c8105070e0484215808881a3251403340cb86c21f942b48f2a819349bc69b406780ae019c0648cdb125a33c40a18bf102222e3406581e519e6034432081ce8287015c064814319b601e4aae8101015e207440981ff0249050e02b80c919b649bc67980d50286592423a8c8d06ca040c0a4c919015d050e02b80c919b617fc057842b00ae49bc679881923fa503464680d500ae019c0648cdb013a032c4ba88c68193015c0648cf10f4e03cc2648149025e050c40c86b1097a0354aae88a319e601ec25b81010bfe05bc1de856909dd052602b80c919e2025c04f84990cee2e320a1c05717e203246788437089e019c0978819103e47f4403810500f6088c2ff969107ae33ca064c057089e019c25f95691b56201440e8641113a0e640ee83a7012e032403d81048283050469c405f8096017c6eb922b06c20d74069874500d505063a28363195102fe2fd8c82813702fc04d413f9a72331c05fc35d05da02fa09ec37b042e1364032804f013e272209dc1f5035900760408045003a4e7c0d34007800e0682005c15d0015036606c800a8163001c058412986d6002a017c007005d047e15b800a823b001c12841198592002a08bc0070a66002a087c24f0015043600383d88217001c1a2410587be002a07cc007028503d6003814081e30a2400540e7800e080a03cc07900150396003817881c3065c00540dd92ce002a06dc00709c5034e003851e81a3239c00540cf800e08aa065cb7b0015031e556800a818b2e4c00540c3af2a002a060ca15001502fe6bd800a817b58f400540b59cd2002a057d6f1001502a6a98800a814f241400540a5aa4a002a04fc09f00150286050800a813b127c005409b800e330204cc00719dd02560038d5a8127001c613408b800e3562043c0071aad01fe072800a80fb001c3594077800e19fa03ac075001501c606e800a80d7001c65f4069800e322a033c00719d5019600381d480c7001c5c5405f800e2efa028c0071781013e0038bbc809b001c12c404b800e1ce2023c00719d900f6265851b09dd00d6327856a8057011404092d31a8900a60038c670015))) (q (ReplayFast.packedGroup 6 0x3c097881d102622740958125292219d408086f9276a48bc991400d80060014000800d002a17fc290800f0f4e03cc1fc80eb08363c42002c003002a17fc2908007000a02cc00d8013013a00c2009c01d0006001409a8347001200542ff800f11560fbc61f86f906aa02ec3df40058012003c1ab80150bfe0014057881d113a004ca484005800600542ff800f11561e9c0038c3f03ca337c2b4800b2842040464393b50042486c05c81c524122fb2000c009000a00040078357002a17fc1f780138df213ca002c0030002004c00a85ff001e22ac09883ef10321be48fe82190106312c5b186412402027c0124001801e000492980048023003c00a86a4800b000c006800108da0d1c19e8343066e0c4c1888013002a17fc00787a716c62e44900891510a236745ba8021008a00147ca804d2b6202d2000c003067a004c00680150bfe1484003842b0022028404e8017000202cc0184017803a007a000c015067a0d0c0098001001e005c62582fd04c6057c002856f037d005e00180150bfe004418881492401004600e800d08560cf41a18013001e004466f4013801e004c0f2821700365aba000c003001a00542ff8521001e00040d980270956079405b95470bde00a400b863300464e4a014c01d01061bac10a402788da107c0f280b300363dea00fc75f086a4712005c0030e5e15a49108085114e0c44a3c400180062654001801d001a10ac00a85ff0a42003c0038001003e0274005803f19be22ac008c0d7187d002e005800c80030034000800b881a00a40064001800600542ff80110e5e003421585fd000e00dc30c8027083200ac000848f091618e403e80c5102a0362000c003001a10ac00a85ff000e035409b8001023605ac1b3800b17d900ae00185fd09720e643428641116d009e001800d085600542ff8521001e1e9c013809101e603ac81b4027800607841d3800d002a17fc2908b2100ba010c013818f0185009e00a85ff00e20892008c0150bfe003c0068619000610ac4558c4b0a0e4f1c099400d800600542ff8521000e03c403c801f0006001c00a85ff0a4200f40018015000e17fc2908079001a004401e80f1006a00ac00d40158006001c013828b007a0074013811d021a0052014c42b0956003a013c00f085601ba00dc003132a0542007c003132a009c016800f0072006c0178cf500f617fc09b94210052010406d814510e6323a00dc003003a00e4007802d004e0004017807b0bfe041c4558c8f189200a400d80fb05fa038a017c02d001e00bc0034039805a003c0038013005f10ac0058cdc801f000c0138007051601e400e80f1007a003c00f810b00564f340898115036a06dcbd8938d0fee0332016d443000500ae00e810b0bda0394007801f189e01840da81b7035e0dcc16d938d102d009e0048007005e00b403b80b3013e1c74013802a805b00bc04f802c805f000c0049443171d00b600e8003089e0024b8c8007005a124c078846300f617fc06f871d0262004c177881919ea19048fe8025240100b6b8c80dd00f211b4818803b1ee5001e0048003000e510c02340078006001c00481e5013200b4408881b015e55dc098804b00ca0c4491786f9287e0da42ff805100d100b60038451005a2074057812f0096025c33b81dc805b000c00e80090a56001c0f28099113a229c024804f0bfe0144017802d0256049c0398101007101460af835706e6098c08a849d029e58ac07f404f8a0227e403440398006001c0af87ed0012079404c852b08ea013c37c814f00d21cc401c877e809f000c23a87ed113a137426495ef0a19012600e8003113a211c295800703b203d4032812b024e0d0ca0d88ab144a1c1c270807504be09f4084880b2a19001e0038009932a000a003c003003a14ac08b812f103a204c44e8007099617fc00482e5005e03d454e80212aaa141c0c196a0801300b4004847501663dea016c02d000501160e9955c808313a421b842b0732100c6da400d803a003201ec00301e208d409691ca805b00b409440398bfa06a200fc5031dc50026001807b003e002201ac003051603e4018cf73059a3dea014c0ab07620fe2011c437089e079c0fe820c803f0404094401d8ece000a009d547093608c40f395210de24be2006c11d021a12e2001c057001a011400e926f0026000c07c80790046007c01881470bfe592439e812310c2201c03f8029012e0bb41798459186500c600f80570062083c0478c3e8063000c1bb955d01aa00c200fc00301f20ddcaae80d5003e00c60e680f9008a010403092d3279a091493d8157007240c493f822d0691007e22b801e80530204122910a8047004c006801d000601e407c805700460284014807f100a206c05e402980ae003400e80130006008c05080b300f203e403f88051036551403195770062083c5b1402380f203e40118151170e0d1c06e402380965574080926f008a051c2ff96490e7a048c430885f100e204c082810f01f9000e93780d5008a015c21580550006008c01581470bfe592401a8029028100d61b0812323ee040a015c04b19ba2e1c05180a8804710ac02a8077016602840158023004e00c46c08062806301dc01a8f80804f2e3c4bc8046804710ac02a8023004e017a011c361014210ac02a8045014e249475a81fb00462062015c0a100ee02cc0698f808007) (q (ReplayFast.packedGroup 2 0x48bc37c96bf025d002e019803b015a006421d83a3011a57dc2c084d5066a4b3411781ab2fb5001e0078217013e025c00780150bfe001c0088b910ad2002ca10810116ea4ed401080b9038a4824aae8b4e80230044002400d800a003404b809f00222d8a006c003003a00040068033000a01cc00a85ff0a42) (ReplayFast.packedGroup 1 0x15c0048003002a17fc00088ab001900060028001002a17fc00787a708a20d540038011001607dc1124011801e00542ff8005000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40395 : (runProg 6 (evenMask 217) (s40395,get4 s40395 0) p40395).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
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
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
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
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h24 h42 h64 h72 h76 h78 h79 h80 h84 h103 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s40395 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3384,(R (R Z7233 u10 10) u24 24),(R u1 Z3 1)⟩,⟨Z1141,Z4520,Z1141,Z1141⟩,⟨Z1845,Z5549,Z1845,Z1845⟩,⟨Z2645,Z6500,Z2645,Z2645⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3661,(R (R Z7391 u64 64) u128 128),(R (R Z189 u72 72) u76 76)⟩,⟨Z1336,Z4698,Z1336,Z1336⟩,⟨(R u103 Z2015 103),Z5651,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2785,(R Z6753 u10 10),Z2785,Z2785⟩⟩,⟨⟨Z512,Z3873,(R Z7633 u24 24),Z512⟩,⟨(R u84 Z1444 84),(R Z4848 u72 72),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2225,Z5774,Z2225,Z2225⟩,⟨Z2959,(R Z6901 u10 10),Z2959,Z2959⟩⟩,⟨⟨Z962,Z4362,(R (R Z7747 u64 64) u128 128),Z962⟩,⟨(R (R Z1628 u24 24) u64 64),Z5452,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2491 49),Z6060,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3078 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3456,(R Z7257 u10 10),(R u65 Z32 65)⟩,⟨(R Z1173 u24 24),Z4551,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1862,Z5580,Z1862,Z1862⟩,⟨Z2668,Z6560,Z2668,Z2668⟩⟩,⟨⟨(R u14 Z262 14),Z3715,(R Z7508 u24 24),(R u14 Z262 14)⟩,⟨Z1357,Z4724,Z1357,Z1357⟩,⟨Z2047,Z5674,Z2047,Z2047⟩,⟨Z2822,Z6795,Z2822,Z2822⟩⟩,⟨⟨(R u12 Z585 12),(R Z3994 u72 72),(R Z7662 u24 24),(R u12 Z585 12)⟩,⟨(R u93 Z1484 93),(R Z4870 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u12 Z2252 12),Z5804,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R Z2995 u106 106),Z6923,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u84 Z1024 84),Z4411,Z7776,(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5476,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6191 u10 10),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3104 u128 128),Z7091,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3540,(R (R (R Z7282 u10 10) u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1199,Z4588,Z1199,Z1199⟩,⟨Z1924,Z5602,Z1924,Z1924⟩,⟨Z2734,Z6632,Z2734,Z2734⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z3762,Z7533,(R (R Z322 u15 15) u39 39)⟩,⟨Z1389,(R Z4809 u72 72),Z1389,Z1389⟩,⟨Z2068,Z5704,Z2068,Z2068⟩,⟨(R Z2863 u24 24),(R (R Z6838 u64 64) u128 128),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80),(R Z4028 u72 72),Z7690,(R u80 (R (R (R Z829 u72 72) u76 76) u78 78) 80)⟩,⟨(R u29 Z1505 29),(R Z4899 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2293 u76 76),Z5858,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3030,(R Z6974 u24 24),Z3030,Z3030⟩⟩,⟨⟨(R u84 Z1040 84),Z4456,(R (R Z7811 u64 64) u128 128),(R u84 Z1040 84)⟩,⟨(R Z1788 u39 39),Z5505,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2552 113),Z6268,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3207 u128 128),(R (R Z7157 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3617,(R (R (R Z7342 u24 24) u64 64) u128 128),(R u65 Z116 65)⟩,⟨(R u29 Z1266 29),Z4675,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1963,Z5622,Z1963,Z1963⟩,⟨Z2769,(R (R Z6708 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3823,(R (R (R Z7577 u24 24) u64 64) u128 128),(R (R Z377 u16 16) u24 24)⟩,⟨Z1411,(R Z4828 u72 72),Z1411,Z1411⟩,⟨(R (R u42 (R Z2162 u10 10) 42) u46 46),Z5739,(R (R u42 (R Z2162 u10 10) 42) u46 46),(R (R u42 (R Z2162 u10 10) 42) u46 46)⟩,⟨Z2889,Z6861,Z2889,Z2889⟩⟩,⟨⟨(R u84 Z921 84),Z4318,(R (R Z7717 u64 64) u128 128),(R u84 Z921 84)⟩,⟨(R u29 Z1557 29),Z5431,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2358 109),Z5968,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3049,Z6995,Z3049,Z3049⟩⟩,⟨⟨(R Z1118 u24 24),Z4495,(R (R Z7848 u64 64) u128 128),(R Z1118 u24 24)⟩,⟨Z1825,Z5523,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6436,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3319,(R Z7208 u10 10),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7239 u10 10),(R u65 Z20 65)⟩,⟨Z1145,Z4532,Z1145,Z1145⟩,⟨Z1849,Z5555,Z1849,Z1849⟩,⟨(R Z2652 u20 20),Z6516,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z218 u13 13),Z3674,(R Z7489 u24 24),(R Z218 u13 13)⟩,⟨Z1343,Z4703,Z1343,Z1343⟩,⟨(R (R u103 Z2024 103) u111 111),Z5657,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨Z2794,(R Z6757 u10 10),Z2794,Z2794⟩⟩,⟨⟨(R Z538 u15 15),Z3877,(R Z7638 u24 24),(R Z538 u15 15)⟩,⟨Z1452,(R Z4854 u72 72),Z1452,Z1452⟩,⟨(R Z2236 u111 111),Z5778,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u42 Z2965 42),(R Z6906 u10 10),(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨(R u84 Z971 84),Z4368,(R (R Z7753 u64 64) u128 128),(R u84 Z971 84)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5458,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2507 113),Z6092,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3086,(R (R Z7041 u10 10) u24 24),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R Z7265 u10 10),(R u1 Z38 1)⟩,⟨Z1181,Z4566,Z1181,Z1181⟩,⟨Z1866,Z5584,Z1866,Z1866⟩,⟨(R u84 Z2672 84),Z6576,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z283,Z3722,Z7513,Z283⟩,⟨Z1364,Z4729,Z1364,Z1364⟩,⟨(R Z2051 u39 39),Z5678,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u103 Z2829 103),(R (R Z6817 u64 64) u128 128),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4003 u72 72),(R (R (R Z7666 u24 24) u64 64) u128 128),(R (R u12 Z590 12) u16 16)⟩,⟨(R u93 Z1489 93),(R Z4874 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u42 (R u12 Z2257 12) 42),Z5808,(R u42 (R u12 Z2257 12) 42),(R u42 (R u12 Z2257 12) 42)⟩,⟨Z2999,Z6946,Z2999,Z2999⟩⟩,⟨⟨(R u84 Z1028 84),Z4418,(R (R Z7790 u64 64) u128 128),(R u84 Z1028 84)⟩,⟨(R u42 Z1723 42),Z5480,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2524 49),(R Z6208 u10 10),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7110 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3569,(R (R (R Z7292 u10 10) u64 64) u128 128),Z88⟩,⟨Z1231,Z4602,Z1231,Z1231⟩,⟨Z1936,Z5606,Z1936,Z1936⟩,⟨Z2747,Z6648,Z2747,Z2747⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3767,Z7547,(R (R Z326 u15 15) u39 39)⟩,⟨Z1395,(R Z4813 u72 72),Z1395,Z1395⟩,⟨Z2083,Z5708,Z2083,Z2083⟩,⟨Z2867,Z6842,Z2867,Z2867⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4035 u72 72),(R (R Z7696 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1509 29),(R Z4903 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2304 45),Z5862,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,(R Z6979 u24 24),Z3034,Z3034⟩⟩,⟨⟨(R u29 Z1056 29),Z4466,Z7820,(R u29 Z1056 29)⟩,⟨(R u103 Z1797 103),Z5509,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2556 113),Z6284,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R Z3232 u64 64),(R (R Z7176 u10 10) u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,Z7351,(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z4682,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1969,Z5639,Z1969,Z1969⟩,⟨Z2773,(R Z6719 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z440 65),Z3830,Z7582,(R u65 Z440 65)⟩,⟨(R u12 Z1416 12),(R Z4834 u72 72),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2199,Z5744,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6869,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z925 84),Z4328,(R (R Z7729 u64 64) u128 128),(R u84 Z925 84)⟩,⟨(R u93 Z1580 93),Z5437,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2394 45),Z5992,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3054,(R (R Z7008 u64 64) u128 128),Z3054,Z3054⟩⟩,⟨⟨Z1122,Z4502,Z1122,Z1122⟩,⟨Z1829,Z5531,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z6452 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R (R Z7215 u10 10) u24 24),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3433,(R Z7244 u10 10),(R u65 Z24 65)⟩,⟨Z1160,Z4539,Z1160,Z1160⟩,⟨Z1854,Z5572,Z1854,Z1854⟩,⟨Z2660,(R (R Z6531 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z233 65),Z3689,Z7494,(R u65 Z233 65)⟩,⟨Z1348,Z4712,Z1348,Z1348⟩,⟨(R (R u103 Z2029 103) u111 111),Z5662,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R Z2810 u39 39),(R (R (R Z6763 u10 10) u64 64) u128 128),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u79 Z555 79),Z3881,(R Z7645 u24 24),(R u79 Z555 79)⟩,⟨(R u29 Z1468 29),(R Z4858 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2241 u111 111),Z5783,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z2976,(R Z6910 u10 10),Z2976,Z2976⟩⟩,⟨⟨(R u84 Z1016 84),Z4378,(R (R Z7758 u64 64) u128 128),(R u84 Z1016 84)⟩,⟨(R u80 Z1646 80),Z5463,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),Z6140,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3093,(R (R Z7067 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R (R (R Z7271 u10 10) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z1186,Z4572,Z1186,Z1186⟩,⟨Z1870,Z5588,Z1870,Z1870⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3737,Z7518,(R Z296 u72 72)⟩,⟨Z1374,(R Z4799 u72 72),Z1374,Z1374⟩,⟨Z2056,Z5696,Z2056,Z2056⟩,⟨(R u103 Z2833 103),(R Z6821 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z4008 u72 72),(R (R (R Z7672 u24 24) u64 64) u128 128),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1495 93),(R Z4891 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2262 12),Z5812,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3006,Z6950,Z3006,Z3006⟩⟩,⟨⟨(R u84 Z1032 84),Z4430,Z7798,(R u84 Z1032 84)⟩,⟨Z1751,Z5497,Z1751,Z1751⟩,⟨(R u49 Z2528 49),(R Z6228 u10 10),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7127 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3575,Z7313,(R u1 Z92 1)⟩,⟨(R u84 Z1238 84),Z4607,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1945 u46 46),Z5612,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2754,(R (R Z6672 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u79 Z343 79),Z3793,Z7555,(R u79 Z343 79)⟩,⟨Z1402,(R Z4820 u72 72),Z1402,Z1402⟩,⟨(R u109 Z2122 109),Z5714,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2873,(R (R Z6847 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4040 u72 72),Z7701,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1530 93),Z5421,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2314 109),Z5866,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6983,Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1077 93),Z4474,(R (R Z7831 u64 64) u128 128),(R u93 Z1077 93)⟩,⟨Z1815,Z5515,Z1815,Z1815⟩,⟨Z2575,Z6368,Z2575,Z2575⟩,⟨Z3237,(R Z7182 u10 10),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R (R Z7361 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z1307,Z4687,Z1307,Z1307⟩,⟨Z1974,Z5643,Z1974,Z1974⟩,⟨Z2777,Z6740,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z452 65),Z3857,(R (R Z7596 u64 64) u128 128),(R u65 Z452 65)⟩,⟨(R u12 Z1423 12),(R Z4838 u72 72),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨Z2212,Z5750,Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z929,Z4336,Z7734,Z929⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6008,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3061,Z7014,Z3061,Z3061⟩⟩,⟨⟨Z1131,Z4508,Z1131,Z1131⟩,⟨Z1833,Z5539,Z1833,Z1833⟩,⟨(R u113 Z2613 113),(R Z6468 u24 24),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3337,(R Z7221 u10 10),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R Z7249 u10 10),(R u65 Z28 65)⟩,⟨(R Z1169 u24 24),Z4546,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1858,Z5576,Z1858,Z1858⟩,⟨(R u84 Z2664 84),Z6544,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u14 Z249 14),Z3707,(R Z7502 u24 24),(R u14 Z249 14)⟩,⟨Z1353,Z4719,Z1353,Z1353⟩,⟨Z2043,Z5668,Z2043,Z2043⟩,⟨Z2818,Z6770,Z2818,Z2818⟩⟩,⟨⟨(R Z562 u76 76),Z3885,(R Z7653 u24 24),(R Z562 u76 76)⟩,⟨(R u29 Z1473 29),(R Z4864 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u42 Z2245 42),Z5787,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z2987,(R Z6915 u10 10),Z2987,Z2987⟩⟩,⟨⟨(R u84 Z1020 84),Z4388,(R (R Z7768 u64 64) u128 128),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5469,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),(R Z6180 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3100 u128 128),Z7085,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3531,(R (R (R Z7277 u10 10) u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1195,Z4579,Z1195,Z1195⟩,⟨(R u109 Z1905 109),Z5595,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),Z6612,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z3758,Z7522,Z300⟩,⟨Z1382,(R Z4803 u72 72),Z1382,Z1382⟩,⟨(R u103 Z2061 103),Z5700,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2843,Z6829,Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R Z4014 u72 72),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u80 (R u79 Z756 79) 80)⟩,⟨(R u29 Z1501 29),(R Z4895 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2285,Z5816,Z2285,Z2285⟩,⟨Z3023,Z6957,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z1036 84),Z4446,Z7803,(R u84 Z1036 84)⟩,⟨(R Z1762 u106 106),Z5501,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2532 49),Z6252,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3201,Z7145,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3613,Z7321,(R u1 Z102 1)⟩,⟨(R Z1251 u72 72),Z4616,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z1950 u46 46),Z5616,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2762,Z6692,Z2762,Z2762⟩⟩,⟨⟨Z357,Z3800,(R (R Z7566 u64 64) u128 128),Z357⟩,⟨Z1407,(R Z4824 u72 72),Z1407,Z1407⟩,⟨(R (R u42 Z2157 42) u46 46),Z5721,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨Z2882,(R (R Z6855 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z905 u20 20),(R Z4046 u72 72),Z7707,(R Z905 u20 20)⟩,⟨(R Z1552 u78 78),Z5427,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u109 Z2323 109),Z5870,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3045,Z6988,Z3045,Z3045⟩⟩,⟨⟨Z1095,Z4480,(R (R Z7841 u64 64) u128 128),Z1095⟩,⟨Z1821,Z5519,Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6408,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3260 u111 111) u128 128),(R (R Z7203 u10 10) u24 24),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3649,Z7371,(R u12 Z159 12)⟩,⟨(R Z1328 u10 10),Z4693,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u103 Z2007 103),Z5647,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2781,(R Z6748 u10 10),Z2781,Z2781⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3861,(R (R Z7617 u64 64) u128 128),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1432 12),(R Z4844 u72 72),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2218,Z5757,Z2218,Z2218⟩,⟨Z2946,Z6887,Z2946,Z2946⟩⟩,⟨⟨Z954,Z4352,Z7742,Z954⟩,⟨(R u93 Z1594 93),Z5445,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2476 80),Z6024,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3072,Z7020,Z3072,Z3072⟩⟩,⟨⟨Z1135,Z4515,Z1135,Z1135⟩,⟨Z1837,Z5545,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6484 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3357,(R (R Z7229 u10 10) u24 24),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R (R Z7235 u10 10) u24 24),(R u1 Z8 1)⟩,⟨Z1142,Z4529,Z1142,Z1142⟩,⟨Z1846,Z5550,Z1846,Z1846⟩,⟨Z2649,Z6504,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z195 1),Z3666,(R (R Z7394 u64 64) u128 128),(R u1 Z195 1)⟩,⟨Z1337,Z4699,Z1337,Z1337⟩,⟨(R u103 Z2016 103),Z5652,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2786,(R Z6754 u10 10),Z2786,Z2786⟩⟩,⟨⟨(R u12 Z515 12),Z3874,(R Z7634 u24 24),(R u12 Z515 12)⟩,⟨Z1446,(R Z4849 u72 72),Z1446,Z1446⟩,⟨Z2230,Z5775,Z2230,Z2230⟩,⟨(R u42 Z2960 42),(R Z6903 u10 10),(R u42 Z2960 42),(R u42 Z2960 42)⟩⟩,⟨⟨(R u84 Z967 84),Z4364,Z7748,(R u84 Z967 84)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5453,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6064,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3080,(R (R Z7033 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7258 u10 10),(R u65 Z34 65)⟩,⟨Z1175,Z4552,Z1175,Z1175⟩,⟨Z1863,Z5581,Z1863,Z1863⟩,⟨(R u84 Z2669 84),Z6564,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z263,Z3716,(R Z7509 u24 24),Z263⟩,⟨Z1358,Z4726,Z1358,Z1358⟩,⟨Z2048,Z5675,Z2048,Z2048⟩,⟨(R u103 Z2823 103),Z6799,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z3996 u72 72),(R Z7663 u24 24),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R u93 Z1485 93),(R Z4871 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u42 Z2253 42),Z5805,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z2996 u106 106),Z6925,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R u84 Z1025 84),Z4412,Z7778,(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5477,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6192 u10 10),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7092,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3563,(R (R (R Z7286 u10 10) u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1200,Z4598,Z1200,Z1200⟩,⟨Z1925,Z5603,Z1925,Z1925⟩,⟨Z2737,Z6636,Z2737,Z2737⟩⟩,⟨⟨(R Z323 u39 39),Z3763,(R (R Z7538 u64 64) u128 128),(R Z323 u39 39)⟩,⟨Z1390,(R Z4810 u72 72),Z1390,Z1390⟩,⟨Z2070,Z5705,Z2070,Z2070⟩,⟨(R (R Z2864 u24 24) u64 64),Z6839,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4030 u72 72),Z7691,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z4900 u72 72),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5859,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3031,(R Z6975 u24 24),Z3031,Z3031⟩⟩,⟨⟨(R u84 Z1041 84),Z4458,(R (R Z7814 u64 64) u128 128),(R u84 Z1041 84)⟩,⟨Z1789,Z5506,Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6272,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R Z3208 u128 128),(R (R Z7162 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,Z7344,(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z4676,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1966,Z5623,Z1966,Z1966⟩,⟨Z2770,(R (R Z6712 u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3826,Z7578,(R (R Z378 u16 16) u24 24)⟩,⟨Z1412,(R Z4829 u72 72),Z1412,Z1412⟩,⟨Z2189,Z5740,Z2189,Z2189⟩,⟨(R Z2890 u128 128),(R (R Z6862 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4322,Z7719,(R u84 Z922 84)⟩,⟨(R u29 Z1564 29),Z5432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3050,(R (R Z7000 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R Z1119 u24 24),Z4498,(R (R Z7851 u64 64) u128 128),(R Z1119 u24 24)⟩,⟨Z1826,Z5526,Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6440,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3320,(R Z7209 u10 10),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R Z7240 u10 10),(R u65 Z21 65)⟩,⟨Z1146,Z4534,Z1146,Z1146⟩,⟨Z1851,Z5556,Z1851,Z1851⟩,⟨(R Z2653 u20 20),Z6520,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨(R u65 Z221 65),Z3675,Z7490,(R u65 Z221 65)⟩,⟨Z1344,Z4704,Z1344,Z1344⟩,⟨(R (R u103 Z2025 103) u111 111),Z5659,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2796,(R Z6758 u10 10),Z2796,Z2796⟩⟩,⟨⟨(R u79 Z550 79),Z3878,(R (R (R Z7642 u24 24) u64 64) u128 128),(R u79 Z550 79)⟩,⟨(R u84 Z1454 84),(R Z4855 u72 72),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R Z2237 u111 111),Z5780,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u42 Z2966 42),(R Z6907 u10 10),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z979,Z4372,Z7754,Z979⟩,⟨(R u80 Z1638 80),Z5460,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),(R (R Z6099 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3087,(R Z7045 u10 10),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7266 u10 10),(R u1 Z39 1)⟩,⟨Z1182,Z4567,Z1182,Z1182⟩,⟨Z1867,Z5585,Z1867,Z1867⟩,⟨(R u84 Z2673 84),Z6580,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨Z292,Z3724,Z7515,Z292⟩,⟨Z1368,Z4730,Z1368,Z1368⟩,⟨(R Z2052 u39 39),Z5679,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u103 Z2830 103),(R Z6818 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),(R Z4004 u72 72),(R Z7667 u24 24),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u93 Z1490 93),(R Z4875 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u42 (R u12 Z2258 12) 42),Z5809,(R u42 (R u12 Z2258 12) 42),(R u42 (R u12 Z2258 12) 42)⟩,⟨Z3002,(R Z6947 u24 24),Z3002,Z3002⟩⟩,⟨⟨(R u84 Z1029 84),Z4420,(R (R Z7795 u64 64) u128 128),(R u84 Z1029 84)⟩,⟨(R u42 Z1729 42),Z5494,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2525 49),(R Z6216 u10 10),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7111 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,Z7307,(R u1 Z89 1)⟩,⟨(R u84 Z1232 84),Z4603,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1937,Z5607,Z1937,Z1937⟩,⟨Z2748,(R (R Z6652 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u79 Z340 79),Z3769,Z7548,(R u79 Z340 79)⟩,⟨Z1396,(R Z4815 u72 72),Z1396,Z1396⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5711,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2869,Z6843,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4036 u72 72),Z7697,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5418,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2306 45),Z5863,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,(R Z6980 u24 24),Z3035,Z3035⟩⟩,⟨⟨(R u29 Z1057 29),Z4468,(R (R Z7822 u64 64) u128 128),(R u29 Z1057 29)⟩,⟨(R u103 Z1798 103),Z5510,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2557 113),Z6288,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3233 u64 64),(R Z7177 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7352 u64 64) u128 128),(R u65 Z127 65)⟩,⟨(R u93 Z1293 93),Z4683,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1971,Z5640,Z1971,Z1971⟩,⟨Z2774,Z6724,Z2774,Z2774⟩⟩,⟨⟨(R u65 Z441 65),Z3832,Z7584,(R u65 Z441 65)⟩,⟨Z1417,(R Z4835 u72 72),Z1417,Z1417⟩,⟨Z2209,Z5747,Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6871,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z926,Z4330,(R (R Z7731 u64 64) u128 128),Z926⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,Z5996,Z2435,Z2435⟩,⟨Z3055,Z7009,Z3055,Z3055⟩⟩,⟨⟨Z1124,Z4503,Z1124,Z1124⟩,⟨Z1830,Z5532,Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z6456 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3331,(R Z7216 u10 10),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3434,(R Z7245 u10 10),(R u65 Z25 65)⟩,⟨Z1161,Z4542,Z1161,Z1161⟩,⟨Z1855,Z5573,Z1855,Z1855⟩,⟨(R u84 Z2661 84),(R (R Z6532 u64 64) u128 128),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u65 Z239 65),Z3690,Z7495,(R u65 Z239 65)⟩,⟨Z1349,Z4715,Z1349,Z1349⟩,⟨Z2030,Z5663,Z2030,Z2030⟩,⟨Z2815,Z6765,Z2815,Z2815⟩⟩,⟨⟨(R u79 Z556 79),Z3882,(R Z7646 u24 24),(R u79 Z556 79)⟩,⟨(R u29 Z1469 29),(R Z4859 u72 72),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2242,Z5784,Z2242,Z2242⟩,⟨Z2979,(R Z6911 u10 10),Z2979,Z2979⟩⟩,⟨⟨(R u84 Z1017 84),Z4380,(R (R Z7762 u64 64) u128 128),(R u84 Z1017 84)⟩,⟨(R u80 Z1649 80),Z5464,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),Z6144,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3094,Z7082,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7272 u10 10),(R u65 Z62 65)⟩,⟨Z1187,Z4574,Z1187,Z1187⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨(R u113 Z2708 113),Z6596,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3739,Z7519,(R (R Z297 u72 72) u78 78)⟩,⟨Z1375,(R Z4800 u72 72),Z1375,Z1375⟩,⟨(R u103 Z2057 103),Z5697,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2835,(R Z6822 u24 24),Z2835,Z2835⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z4010 u72 72),(R (R (R Z7677 u24 24) u64 64) u128 128),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1497 93),(R Z4892 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2273,Z5813,Z2273,Z2273⟩,⟨Z3009,Z6952,Z3009,Z3009⟩⟩,⟨⟨(R u84 Z1033 84),Z4432,Z7799,(R u84 Z1033 84)⟩,⟨(R Z1759 u106 106),Z5498,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2529 49),(R (R (R Z6232 u10 10) u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7130,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3589,Z7314,(R u1 Z99 1)⟩,⟨(R u84 Z1240 84),Z4608,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z1946 u46 46),Z5613,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2755,Z6676,Z2755,Z2755⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z3794,Z7559,(R u103 (R u79 Z344 79) 103)⟩,⟨Z1403,(R Z4821 u72 72),Z1403,Z1403⟩,⟨(R u109 Z2128 109),Z5715,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2876,Z6848,Z2876,Z2876⟩⟩,⟨⟨Z883,(R Z4042 u72 72),(R (R Z7704 u64 64) u128 128),Z883⟩,⟨(R u93 Z1531 93),Z5422,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2315 109),Z5867,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,Z6984,Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1082 93),Z4475,(R (R Z7832 u64 64) u128 128),(R u93 Z1082 93)⟩,⟨Z1818,Z5516,Z1818,Z1818⟩,⟨(R u49 Z2576 49),Z6380,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3255,(R Z7186 u10 10),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3642,Z7363,Z141⟩,⟨Z1309,Z4690,Z1309,Z1309⟩,⟨Z1975,Z5644,Z1975,Z1975⟩,⟨Z2778,Z6741,Z2778,Z2778⟩⟩,⟨⟨(R Z455 u77 77),Z3858,Z7598,(R Z455 u77 77)⟩,⟨(R u12 Z1425 12),(R Z4839 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨Z2213,Z5751,Z2213,Z2213⟩,⟨(R u113 Z2934 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z934,Z4349,Z7735,Z934⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5442,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6012,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3062,(R (R Z7015 u64 64) u128 128),Z3062,Z3062⟩⟩,⟨⟨Z1132,Z4510,Z1132,Z1132⟩,⟨Z1834,Z5540,Z1834,Z1834⟩,⟨(R u113 Z2614 113),(R Z6472 u24 24),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3339,(R (R (R Z7226 u10 10) u64 64) u128 128),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3452,(R Z7250 u10 10),(R u65 Z29 65)⟩,⟨(R Z1170 u24 24),Z4547,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1859,Z5577,Z1859,Z1859⟩,⟨Z2665,Z6548,Z2665,Z2665⟩⟩,⟨⟨(R u14 Z255 14),Z3708,(R Z7503 u24 24),(R u14 Z255 14)⟩,⟨Z1354,Z4720,Z1354,Z1354⟩,⟨Z2044,Z5669,Z2044,Z2044⟩,⟨(R u103 Z2819 103),Z6771,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z573 12),Z3886,(R Z7654 u24 24),(R u12 Z573 12)⟩,⟨(R u29 Z1474 29),(R Z4865 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u42 (R u12 Z2246 12) 42),Z5788,(R u42 (R u12 Z2246 12) 42),(R u42 (R u12 Z2246 12) 42)⟩,⟨Z2990,(R (R (R Z6916 u10 10) u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R u84 Z1021 84),Z4401,Z7769,(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5470,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6184 u10 10),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3101 u128 128),Z7086,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,(R Z7278 u10 10),(R u65 Z66 65)⟩,⟨Z1196,Z4580,Z1196,Z1196⟩,⟨(R u109 Z1906 109),Z5596,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),Z6616,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z303,Z3759,Z7525,Z303⟩,⟨Z1383,(R Z4804 u72 72),Z1383,Z1383⟩,⟨(R u103 Z2062 103),Z5701,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2846,Z6830,Z2846,Z2846⟩⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z4015 u72 72),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u80 (R u79 Z758 79) 80)⟩,⟨(R u29 Z1502 29),(R Z4896 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R Z2290 u76 76) u106 106),Z5853,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3026,Z6960,Z3026,Z3026⟩⟩,⟨⟨(R u84 Z1037 84),Z4450,Z7805,(R u84 Z1037 84)⟩,⟨(R Z1763 u106 106),Z5502,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2549 113),Z6256,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3202,Z7146,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3614,Z7323,(R u1 Z103 1)⟩,⟨Z1254,Z4618,Z1254,Z1254⟩,⟨Z1956,Z5619,Z1956,Z1956⟩,⟨Z2763,Z6696,Z2763,Z2763⟩⟩,⟨⟨Z360,Z3810,(R Z7567 u24 24),Z360⟩,⟨Z1408,(R Z4825 u72 72),Z1408,Z1408⟩,⟨(R (R u42 (R Z2158 u10 10) 42) u46 46),Z5722,(R (R u42 (R Z2158 u10 10) 42) u46 46),(R (R u42 (R Z2158 u10 10) 42) u46 46)⟩,⟨Z2885,Z6856,Z2885,Z2885⟩⟩,⟨⟨(R Z906 u20 20),(R Z4047 u72 72),Z7710,(R Z906 u20 20)⟩,⟨Z1553,Z5428,Z1553,Z1553⟩,⟨(R u109 Z2325 109),Z5871,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3046,(R (R Z6991 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨Z1101,Z4490,(R (R Z7842 u64 64) u128 128),Z1101⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6412,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7204 u10 10),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3651,(R (R Z7376 u64 64) u128 128),(R Z164 u20 20)⟩,⟨(R Z1330 u10 10),Z4694,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u103 Z2009 103),Z5648,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2782,(R Z6750 u10 10),Z2782,Z2782⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3864,(R (R Z7626 u64 64) u128 128),(R (R Z509 u76 76) u106 106)⟩,⟨Z1440,(R Z4845 u72 72),Z1440,Z1440⟩,⟨Z2219,Z5758,Z2219,Z2219⟩,⟨(R u42 Z2949 42),(R Z6889 u24 24),(R u42 Z2949 42),(R u42 Z2949 42)⟩⟩,⟨⟨(R Z958 u20 20),Z4353,Z7743,(R Z958 u20 20)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z5448,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u80 Z2479 80),(R (R Z6028 u64 64) u128 128),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R Z3075 u64 64),(R (R Z7021 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z1136,Z4516,Z1136,Z1136⟩,⟨Z1838,Z5546,Z1838,Z1838⟩,⟨Z2626,(R Z6488 u24 24),Z2626,Z2626⟩,⟨Z3359,(R (R Z7230 u10 10) u24 24),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R (R (R (R Z7237 u10 10) u24 24) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1143,Z4530,Z1143,Z1143⟩,⟨Z1847,Z5553,Z1847,Z1847⟩,⟨(R Z2650 u20 20),Z6508,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3668,(R (R Z7396 u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1341,Z4700,Z1341,Z1341⟩,⟨(R u103 Z2019 103),Z5653,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2787,(R Z6755 u10 10),Z2787,Z2787⟩⟩,⟨⟨(R u12 Z521 12),Z3875,(R Z7635 u24 24),(R u12 Z521 12)⟩,⟨(R u84 Z1448 84),(R Z4850 u72 72),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2231,Z5776,Z2231,Z2231⟩,⟨Z2961,(R Z6904 u10 10),Z2961,Z2961⟩⟩,⟨⟨(R u84 Z969 84),Z4365,Z7749,(R u84 Z969 84)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5454,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2505 49),Z6072,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3081,(R (R Z7035 u64 64) u128 128),Z3081,Z3081⟩⟩⟩,⟨⟨⟨Z35,Z3488,(R Z7259 u10 10),Z35⟩,⟨Z1177,Z4555,Z1177,Z1177⟩,⟨Z1864,Z5582,Z1864,Z1864⟩,⟨(R u84 Z2670 84),(R (R Z6568 u64 64) u128 128),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u14 Z264 14),Z3718,(R (R (R Z7511 u24 24) u64 64) u128 128),(R u14 Z264 14)⟩,⟨Z1359,Z4727,Z1359,Z1359⟩,⟨Z2049,Z5676,Z2049,Z2049⟩,⟨(R u103 Z2827 103),(R (R Z6805 u64 64) u128 128),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z3998 u72 72),(R Z7664 u24 24),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4872 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 Z2254 42),Z5806,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z2997 u106 106),Z6930,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u84 Z1026 84),Z4414,(R (R Z7781 u64 64) u128 128),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5478,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2522,(R Z6196 u10 10),Z2522,Z2522⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7093,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3564,(R (R (R Z7289 u10 10) u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u84 Z1228 84),Z4599,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1930,Z5604,Z1930,Z1930⟩,⟨Z2743,Z6640,Z2743,Z2743⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z3764,(R (R Z7545 u64 64) u128 128),(R (R Z324 u15 15) u39 39)⟩,⟨Z1393,(R Z4811 u72 72),Z1393,Z1393⟩,⟨Z2073,Z5706,Z2073,Z2073⟩,⟨(R (R Z2865 u24 24) u64 64),Z6840,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4031 u72 72),Z7692,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1507 29),(R Z4901 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2302 45),Z5860,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3032,(R Z6976 u24 24),Z3032,Z3032⟩⟩,⟨⟨Z1042,Z4459,(R (R Z7817 u64 64) u128 128),Z1042⟩,⟨(R Z1791 u39 39),Z5507,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2554 113),Z6276,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3209,(R (R Z7166 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,Z7345,(R u65 Z118 65)⟩,⟨(R u93 Z1286 93),Z4679,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1967,Z5624,Z1967,Z1967⟩,⟨Z2771,(R Z6714 u10 10),Z2771,Z2771⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3827,Z7579,(R (R Z379 u16 16) u24 24)⟩,⟨Z1413,(R Z4832 u72 72),Z1413,Z1413⟩,⟨Z2197,Z5741,Z2197,Z2197⟩,⟨(R Z2891 u128 128),Z6863,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4326,(R (R Z7722 u64 64) u128 128),(R u84 Z923 84)⟩,⟨(R u29 Z1566 29),Z5433,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2383 45),(R Z5984 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3051,Z7002,Z3051,Z3051⟩⟩,⟨⟨Z1120,Z4499,(R (R Z7852 u64 64) u128 128),Z1120⟩,⟨Z1827,Z5527,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6444,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3325,(R Z7211 u10 10),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,(R Z7241 u10 10),(R u65 Z22 65)⟩,⟨Z1147,Z4535,Z1147,Z1147⟩,⟨Z1852,Z5557,Z1852,Z1852⟩,⟨(R Z2654 u20 20),Z6524,(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3677,Z7491,(R u65 Z226 65)⟩,⟨Z1345,Z4707,Z1345,Z1345⟩,⟨(R (R u103 Z2027 103) u111 111),Z5660,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2802,(R Z6759 u10 10),Z2802,Z2802⟩⟩,⟨⟨(R u79 Z551 79),Z3879,(R Z7643 u24 24),(R u79 Z551 79)⟩,⟨(R u84 Z1457 84),(R Z4856 u72 72),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R Z2238 u111 111),Z5781,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z2968,(R Z6908 u10 10),Z2968,Z2968⟩⟩,⟨⟨Z980,Z4374,Z7756,Z980⟩,⟨(R u80 Z1640 80),Z5461,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),(R (R Z6100 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3088,(R Z7047 u10 10),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3496,(R Z7267 u10 10),(R u1 Z41 1)⟩,⟨Z1183,Z4568,Z1183,Z1183⟩,⟨Z1868,Z5586,Z1868,Z1868⟩,⟨(R u84 Z2674 84),Z6584,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3733,Z7516,(R (R Z294 u72 72) u78 78)⟩,⟨Z1369,Z4731,Z1369,Z1369⟩,⟨(R Z2053 u39 39),Z5693,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2831,(R Z6819 u24 24),Z2831,Z2831⟩⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R Z4006 u72 72),(R Z7668 u24 24),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨(R u93 Z1492 93),(R Z4889 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2260 12),Z5810,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3003,Z6948,Z3003,Z3003⟩⟩,⟨⟨(R u84 Z1030 84),Z4422,(R (R Z7796 u64 64) u128 128),(R u84 Z1030 84)⟩,⟨Z1735,Z5495,Z1735,Z1735⟩,⟨(R u49 Z2526 49),(R Z6220 u10 10),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7117 u24 24) u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3572,(R Z7308 u24 24),(R u1 Z90 1)⟩,⟨(R u84 Z1234 84),Z4604,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z1940,Z5608,Z1940,Z1940⟩,⟨Z2749,Z6656,Z2749,Z2749⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z3773,(R (R Z7551 u64 64) u128 128),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1400,(R Z4816 u72 72),Z1400,Z1400⟩,⟨(R u45 (R u42 Z2090 42) 45),Z5712,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z2870,Z6845,Z2870,Z2870⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4038 u72 72),Z7698,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5419,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2307 45),Z5864,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3037,(R (R (R Z6981 u24 24) u64 64) u128 128),Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1070 93),Z4470,(R (R Z7826 u64 64) u128 128),(R u93 Z1070 93)⟩,⟨(R u103 Z1808 103),Z5511,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2558 113),(R (R Z6292 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3234 u64 64),(R Z7180 u10 10),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,Z7354,(R u65 Z128 65)⟩,⟨(R u93 Z1299 93),Z4684,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1972,Z5641,Z1972,Z1972⟩,⟨Z2775,(R (R Z6730 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z446 65),Z3847,(R (R Z7587 u64 64) u128 128),(R u65 Z446 65)⟩,⟨(R u12 Z1419 12),(R Z4836 u72 72),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2210,Z5748,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6872,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z927,Z4332,(R (R Z7732 u64 64) u128 128),Z927⟩,⟨(R u93 (R u79 Z1582 79) 93),Z5439,(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6000,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3056,Z7010,Z3056,Z3056⟩⟩,⟨⟨Z1125,Z4504,Z1125,Z1125⟩,⟨Z1831,Z5533,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6460 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,(R Z7219 u10 10),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3437,(R (R (R Z7247 u10 10) u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1165,Z4543,Z1165,Z1165⟩,⟨Z1856,Z5574,Z1856,Z1856⟩,⟨Z2662,Z6536,Z2662,Z2662⟩⟩,⟨⟨(R Z244 u77 77),Z3691,(R (R Z7500 u64 64) u128 128),(R Z244 u77 77)⟩,⟨Z1350,Z4716,Z1350,Z1350⟩,⟨Z2041,Z5666,Z2041,Z2041⟩,⟨(R u103 Z2816 103),Z6766,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u79 Z557 79),Z3883,(R (R (R Z7651 u24 24) u64 64) u128 128),(R u79 Z557 79)⟩,⟨(R u29 Z1470 29),(R Z4862 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2243 42),Z5785,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z2983,(R Z6912 u10 10),Z2983,Z2983⟩⟩,⟨⟨(R u84 Z1018 84),Z4384,(R (R Z7765 u64 64) u128 128),(R u84 Z1018 84)⟩,⟨(R Z1654 u128 128),Z5467,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3098,(R Z7083 u24 24),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7273 u10 10),(R u65 Z63 65)⟩,⟨Z1190,Z4576,Z1190,Z1190⟩,⟨(R Z1894 u39 39),Z5593,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2713 113),(R (R Z6600 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3741,Z7520,(R Z298 u78 78)⟩,⟨Z1380,(R Z4801 u72 72),Z1380,Z1380⟩,⟨(R u103 Z2058 103),Z5698,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2840,(R Z6823 u24 24),Z2840,Z2840⟩⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R Z4011 u72 72),(R (R (R Z7681 u24 24) u64 64) u128 128),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z4893 u72 72),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨Z2274,Z5814,Z2274,Z2274⟩,⟨Z3011,Z6953,Z3011,Z3011⟩⟩,⟨⟨(R u84 Z1034 84),Z4434,Z7800,(R u84 Z1034 84)⟩,⟨(R Z1760 u106 106),Z5499,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2530 49),Z6244,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7136 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,Z7316,(R u1 Z100 1)⟩,⟨Z1242,Z4610,Z1242,Z1242⟩,⟨(R Z1948 u46 46),Z5614,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2757,Z6680,Z2757,Z2757⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z3795,(R (R Z7560 u64 64) u128 128),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1404,(R Z4822 u72 72),Z1404,Z1404⟩,⟨(R Z2133 u106 106),Z5716,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2878,Z6849,Z2878,Z2878⟩⟩,⟨⟨Z900,(R Z4043 u72 72),Z7705,Z900⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2316 109),Z5868,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,Z6986,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1083 93),Z4476,(R (R Z7836 u64 64) u128 128),(R u93 Z1083 93)⟩,⟨Z1819,Z5517,Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R (R Z6400 u64 64) u128 128),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R (R Z7187 u10 10) u64 64) u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3644,Z7366,(R u12 Z146 12)⟩,⟨Z1316,Z4691,Z1316,Z1316⟩,⟨Z1976,Z5645,Z1976,Z1976⟩,⟨Z2779,Z6742,Z2779,Z2779⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3859,(R (R Z7604 u64 64) u128 128),(R (R Z506 u76 76) u78 78)⟩,⟨Z1426,(R Z4840 u72 72),Z1426,Z1426⟩,⟨Z2214,Z5752,Z2214,Z2214⟩,⟨(R u113 Z2939 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z936,Z4350,(R (R Z7740 u64 64) u128 128),Z936⟩,⟨(R u93 Z1592 93),Z5443,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6016,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3066,Z7016,Z3066,Z3066⟩⟩,⟨⟨Z1133,Z4512,Z1133,Z1133⟩,⟨Z1835,Z5541,Z1835,Z1835⟩,⟨(R u113 Z2615 113),(R Z6476 u24 24),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3351,(R (R Z7227 u10 10) u24 24),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3454,(R Z7251 u10 10),(R u65 Z30 65)⟩,⟨(R Z1171 u24 24),Z4548,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1860,Z5578,Z1860,Z1860⟩,⟨Z2666,Z6552,Z2666,Z2666⟩⟩,⟨⟨(R u14 Z258 14),Z3710,(R Z7505 u24 24),(R u14 Z258 14)⟩,⟨Z1355,Z4722,Z1355,Z1355⟩,⟨Z2045,Z5670,Z2045,Z2045⟩,⟨Z2820,Z6773,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z574 12),(R Z3990 u72 72),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u12 Z574 12)⟩,⟨(R u29 Z1477 29),(R Z4866 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u12 Z2249 12),Z5802,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2993 u106 106),(R Z6920 u24 24),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u84 Z1022 84),Z4403,Z7770,(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5472,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6187 u10 10) u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3102,Z7088,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3536,(R Z7279 u10 10),(R u65 Z67 65)⟩,⟨Z1197,Z4583,Z1197,Z1197⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5598,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2726 113),Z6620,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z306,Z3760,(R (R Z7530 u64 64) u128 128),Z306⟩,⟨Z1384,(R Z4807 u72 72),Z1384,Z1384⟩,⟨(R u103 Z2064 103),Z5702,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2852,Z6831,Z2852,Z2852⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4016 u72 72),Z7688,(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z4897 u72 72),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R (R Z2291 u76 76) u106 106),Z5855,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3028,(R (R Z6970 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z1038 84),Z4451,Z7806,(R u84 Z1038 84)⟩,⟨Z1765,Z5503,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6260,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3205 u128 128),(R (R Z7151 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3615,Z7328,(R u1 Z104 1)⟩,⟨(R u29 Z1255 29),Z4619,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1957,Z5620,Z1957,Z1957⟩,⟨Z2764,(R (R Z6700 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z366,Z3813,(R Z7568 u24 24),Z366⟩,⟨Z1409,(R Z4826 u72 72),Z1409,Z1409⟩,⟨(R (R u42 (R Z2159 u10 10) 42) u46 46),Z5723,(R (R u42 (R Z2159 u10 10) 42) u46 46),(R (R u42 (R Z2159 u10 10) 42) u46 46)⟩,⟨(R Z2887 u128 128),Z6857,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4048 u72 72),(R (R Z7711 u64 64) u128 128),(R Z907 u20 20)⟩,⟨(R u29 Z1554 29),Z5429,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5872,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3047,Z6993,Z3047,Z3047⟩⟩,⟨⟨Z1114,Z4492,(R (R Z7845 u64 64) u128 128),Z1114⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6416,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R Z3263 u111 111),(R Z7205 u10 10),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3654,(R (R Z7382 u64 64) u128 128),(R u84 Z177 84)⟩,⟨(R Z1333 u10 10),Z4695,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u103 Z2010 103),Z5649,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2783,(R Z6751 u10 10),Z2783,Z2783⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3866,(R (R Z7631 u64 64) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨(R u84 Z1441 84),(R Z4846 u72 72),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2223,Z5759,Z2223,Z2223⟩,⟨Z2950,Z6894,Z2950,Z2950⟩⟩,⟨⟨(R Z959 u20 20),Z4356,Z7745,(R Z959 u20 20)⟩,⟨Z1606,Z5449,Z1606,Z1606⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6035 u10 10),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,⟨Z3076,Z7022,Z3076,Z3076⟩⟩,⟨⟨Z1137,Z4518,Z1137,Z1137⟩,⟨Z1839,Z5547,Z1839,Z1839⟩,⟨Z2628,(R (R (R Z6492 u24 24) u64 64) u128 128),Z2628,Z2628⟩,⟨Z3361,(R (R Z7231 u10 10) u24 24),Z3361,Z3361⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7238 u10 10),(R u65 Z19 65)⟩,⟨Z1144,Z4531,Z1144,Z1144⟩,⟨Z1848,Z5554,Z1848,Z1848⟩,⟨(R Z2651 u20 20),Z6512,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u1 Z207 1),Z3672,(R (R Z7397 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1342,Z4701,Z1342,Z1342⟩,⟨(R u103 Z2022 103),Z5654,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2791,(R Z6756 u10 10),Z2791,Z2791⟩⟩,⟨⟨(R u12 Z522 12),Z3876,(R Z7636 u24 24),(R u12 Z522 12)⟩,⟨(R u84 Z1450 84),(R Z4853 u72 72),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2235,Z5777,Z2235,Z2235⟩,⟨(R u42 Z2962 42),(R (R Z6905 u10 10) u24 24),(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨(R u84 Z970 84),Z4366,Z7751,(R u84 Z970 84)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5455,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2506 113),Z6084,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3082,(R (R Z7036 u64 64) u128 128),Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R (R (R Z7264 u10 10) u64 64) u128 128),(R u1 Z36 1)⟩,⟨Z1179,Z4556,Z1179,Z1179⟩,⟨Z1865,Z5583,Z1865,Z1865⟩,⟨Z2671,Z6572,Z2671,Z2671⟩⟩,⟨⟨(R u14 Z267 14),Z3719,Z7512,(R u14 Z267 14)⟩,⟨Z1360,Z4728,Z1360,Z1360⟩,⟨Z2050,Z5677,Z2050,Z2050⟩,⟨Z2828,Z6809,Z2828,Z2828⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),(R Z4002 u72 72),(R Z7665 u24 24),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R u93 Z1488 93),(R Z4873 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 (R u12 Z2255 12) 42),Z5807,(R u42 (R u12 Z2255 12) 42),(R u42 (R u12 Z2255 12) 42)⟩,⟨(R Z2998 u106 106),(R (R Z6931 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u84 Z1027 84),Z4416,(R (R Z7786 u64 64) u128 128),(R u84 Z1027 84)⟩,⟨Z1712,Z5479,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z6200 u10 10),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7094 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z87,Z3566,(R (R (R Z7291 u10 10) u64 64) u128 128),Z87⟩,⟨Z1229,Z4600,Z1229,Z1229⟩,⟨Z1931,Z5605,Z1931,Z1931⟩,⟨Z2746,Z6644,Z2746,Z2746⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z3765,Z7546,(R (R Z325 u15 15) u39 39)⟩,⟨Z1394,(R Z4812 u72 72),Z1394,Z1394⟩,⟨(R Z2082 u72 72),Z5707,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R (R Z2866 u24 24) u64 64),Z6841,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4032 u72 72),Z7693,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z4902 u72 72),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2303 45),Z5861,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,(R Z6978 u24 24),Z3033,Z3033⟩⟩,⟨⟨(R u29 Z1044 29),Z4462,Z7818,(R u29 Z1044 29)⟩,⟨(R u103 Z1796 103),Z5508,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2555 113),Z6280,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3211,(R (R Z7172 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,Z7347,(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z4680,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1968,Z5638,Z1968,Z1968⟩,⟨Z2772,Z6718,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7580,(R u65 Z434 65)⟩,⟨Z1414,(R Z4833 u72 72),Z1414,Z1414⟩,⟨Z2198,Z5742,Z2198,Z2198⟩,⟨(R Z2892 u128 128),(R (R Z6868 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4327,Z7728,(R u84 Z924 84)⟩,⟨(R u29 Z1568 29),Z5434,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2385 45),Z5988,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3052,Z7007,Z3052,Z3052⟩⟩,⟨⟨(R Z1121 u24 24),Z4500,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z5529,Z1828,Z1828⟩,⟨(R u113 Z2602 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3327,(R (R (R Z7214 u10 10) u64 64) u128 128),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3432,(R Z7242 u10 10),(R u65 Z23 65)⟩,⟨Z1148,Z4538,Z1148,Z1148⟩,⟨Z1853,Z5558,Z1853,Z1853⟩,⟨Z2659,Z6528,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z232 65),Z3679,Z7492,(R u65 Z232 65)⟩,⟨Z1346,Z4710,Z1346,Z1346⟩,⟨(R (R u103 Z2028 103) u111 111),Z5661,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2805,(R Z6762 u10 10),Z2805,Z2805⟩⟩,⟨⟨Z554,Z3880,(R Z7644 u24 24),Z554⟩,⟨(R Z1462 u76 76),(R Z4857 u72 72),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2240 u111 111),Z5782,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z2973,(R Z6909 u10 10),Z2973,Z2973⟩⟩,⟨⟨Z988,Z4376,Z7757,Z988⟩,⟨(R u80 Z1644 80),Z5462,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),(R Z6124 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3092,Z7054,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3498,(R Z7269 u10 10),(R u1 Z42 1)⟩,⟨Z1184,Z4571,Z1184,Z1184⟩,⟨Z1869,Z5587,Z1869,Z1869⟩,⟨Z2675,Z6588,Z2675,Z2675⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3735,Z7517,(R (R Z295 u72 72) u78 78)⟩,⟨Z1370,Z4732,Z1370,Z1370⟩,⟨(R Z2055 u39 39),Z5694,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u103 Z2832 103),(R Z6820 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R Z4007 u72 72),(R Z7671 u24 24),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1493 93),(R Z4890 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2261 12),Z5811,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3005,Z6949,Z3005,Z3005⟩⟩,⟨⟨(R u84 Z1031 84),Z4426,Z7797,(R u84 Z1031 84)⟩,⟨Z1750,Z5496,Z1750,Z1750⟩,⟨(R u49 Z2527 49),(R Z6224 u10 10),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3158,Z7122,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3574,Z7309,(R u1 Z91 1)⟩,⟨Z1236,Z4606,Z1236,Z1236⟩,⟨Z1943,Z5611,Z1943,Z1943⟩,⟨Z2750,Z6668,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z342 103),Z3774,Z7553,(R u103 Z342 103)⟩,⟨Z1401,(R Z4817 u72 72),Z1401,Z1401⟩,⟨(R u109 Z2121 109),Z5713,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2872,Z6846,Z2872,Z2872⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4039 u72 72),Z7699,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),Z5420,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5865,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3038,Z6982,Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1076 93),Z4471,(R (R Z7829 u64 64) u128 128),(R u93 Z1076 93)⟩,⟨(R u103 Z1809 103),Z5512,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2574,Z6360,Z2574,Z2574⟩,⟨(R Z3235 u64 64),(R Z7181 u10 10),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7356,(R u65 Z129 65)⟩,⟨Z1304,Z4686,Z1304,Z1304⟩,⟨Z1973,Z5642,Z1973,Z1973⟩,⟨Z2776,(R Z6736 u24 24),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7589,(R u65 Z447 65)⟩,⟨Z1420,(R Z4837 u72 72),Z1420,Z1420⟩,⟨Z2211,Z5749,Z2211,Z2211⟩,⟨(R u113 Z2928 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z928,Z4334,Z7733,Z928⟩,⟨(R u93 Z1583 93),Z5440,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6004,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3060,Z7011,Z3060,Z3060⟩⟩,⟨⟨Z1128,Z4506,Z1128,Z1128⟩,⟨Z1832,Z5536,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6464 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3335,(R Z7220 u10 10),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,(R Z7248 u10 10),(R u65 Z27 65)⟩,⟨Z1167,Z4544,Z1167,Z1167⟩,⟨Z1857,Z5575,Z1857,Z1857⟩,⟨(R u84 Z2663 84),Z6540,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z247,Z3694,(R Z7501 u24 24),Z247⟩,⟨Z1352,Z4718,Z1352,Z1352⟩,⟨Z2042,Z5667,Z2042,Z2042⟩,⟨Z2817,Z6769,Z2817,Z2817⟩⟩,⟨⟨Z558,Z3884,(R Z7652 u24 24),Z558⟩,⟨(R u29 Z1472 29),(R Z4863 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u42 Z2244 42),Z5786,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z2985,(R Z6914 u10 10),Z2985,Z2985⟩⟩,⟨⟨(R u84 Z1019 84),Z4386,(R (R Z7767 u64 64) u128 128),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5468,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6172 u10 10),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3099 u128 128),Z7084,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3506,(R Z7276 u10 10),(R u65 Z64 65)⟩,⟨Z1193,Z4578,Z1193,Z1193⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5594,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2714 113),Z6608,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3756,(R (R Z7521 u64 64) u128 128),(R (R Z299 u72 72) u78 78)⟩,⟨Z1381,(R Z4802 u72 72),Z1381,Z1381⟩,⟨(R u103 Z2059 103),Z5699,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2841,(R (R (R Z6828 u24 24) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z4012 u72 72),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1500,(R Z4894 u72 72),Z1500,Z1500⟩,⟨Z2276,Z5815,Z2276,Z2276⟩,⟨Z3018,Z6955,Z3018,Z3018⟩⟩,⟨⟨(R u84 Z1035 84),Z4436,(R (R Z7802 u64 64) u128 128),(R u84 Z1035 84)⟩,⟨Z1761,Z5500,Z1761,Z1761⟩,⟨(R u49 Z2531 49),(R Z6248 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3183 u46 46),Z7138,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R (R Z7319 u64 64) u128 128),(R u1 Z101 1)⟩,⟨(R u84 Z1245 84),Z4612,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z1949 u46 46),Z5615,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2759,(R (R Z6688 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z354,Z3799,(R (R Z7565 u64 64) u128 128),Z354⟩,⟨Z1406,(R Z4823 u72 72),Z1406,Z1406⟩,⟨(R u42 Z2150 42),Z5719,(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z2879,Z6850,Z2879,Z2879⟩⟩,⟨⟨(R Z904 u20 20),(R Z4044 u72 72),Z7706,(R Z904 u20 20)⟩,⟨(R u93 Z1535 93),Z5426,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2322 109),Z5869,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3044,Z6987,Z3044,Z3044⟩⟩,⟨⟨Z1091,Z4478,(R (R Z7839 u64 64) u128 128),Z1091⟩,⟨Z1820,Z5518,Z1820,Z1820⟩,⟨(R u49 Z2578 49),(R Z6404 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R Z3259 u128 128),(R Z7202 u10 10),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3645,(R (R Z7369 u64 64) u128 128),(R u12 Z152 12)⟩,⟨Z1322,Z4692,Z1322,Z1322⟩,⟨(R u103 Z2004 103),Z5646,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2780,(R (R Z6747 u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3860,Z7614,(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1429 12),(R Z4843 u72 72),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨Z2217,Z5755,Z2217,Z2217⟩,⟨Z2942,(R (R Z6883 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z953,Z4351,Z7741,Z953⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5444,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u80 Z2474 80),Z6020,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3067,Z7017,Z3067,Z3067⟩⟩,⟨⟨Z1134,Z4514,Z1134,Z1134⟩,⟨Z1836,Z5542,Z1836,Z1836⟩,⟨(R u113 Z2616 113),(R Z6480 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3352,(R (R Z7228 u10 10) u24 24),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3455,(R (R (R Z7256 u10 10) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1172 u24 24),Z4550,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1861,Z5579,Z1861,Z1861⟩,⟨(R u84 Z2667 84),Z6556,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R u14 Z261 14),Z3712,(R Z7506 u24 24),(R u14 Z261 14)⟩,⟨Z1356,Z4723,Z1356,Z1356⟩,⟨Z2046,Z5671,Z2046,Z2046⟩,⟨(R u103 Z2821 103),(R (R Z6778 u64 64) u128 128),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u12 Z575 12),(R Z3992 u72 72),(R Z7660 u24 24),(R u12 Z575 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z4867 u72 72),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u12 Z2251 12),Z5803,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2994,Z6921,Z2994,Z2994⟩⟩,⟨⟨(R u84 Z1023 84),Z4404,(R (R Z7775 u64 64) u128 128),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5475,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6188 u10 10) u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3103 u128 128),Z7089,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3538,(R Z7280 u10 10),(R u65 Z68 65)⟩,⟨Z1198,Z4584,Z1198,Z1198⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5599,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2731,(R (R Z6628 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u15 15),Z3761,Z7532,(R Z321 u15 15)⟩,⟨Z1385,(R Z4808 u72 72),Z1385,Z1385⟩,⟨Z2067,Z5703,Z2067,Z2067⟩,⟨(R (R Z2862 u24 24) u64 64),Z6833,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u79 Z813 79) 80),(R Z4027 u72 72),Z7689,(R u80 (R u79 Z813 79) 80)⟩,⟨(R u29 Z1504 29),(R Z4898 u72 72),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5857,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3029,(R Z6971 u24 24),Z3029,Z3029⟩⟩,⟨⟨(R u84 Z1039 84),Z4452,(R (R Z7807 u64 64) u128 128),(R u84 Z1039 84)⟩,⟨(R Z1786 u39 39),Z5504,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2551 113),Z6264,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3206 u128 128),Z7152,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3616,(R (R Z7331 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u29 Z1260 29),Z4620,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1962,Z5621,Z1962,Z1962⟩,⟨Z2768,Z6704,Z2768,Z2768⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3821,(R Z7570 u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1410,(R Z4827 u72 72),Z1410,Z1410⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),Z5724,(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,⟨(R Z2888 u128 128),Z6860,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z920 84),Z4316,Z7712,(R u84 Z920 84)⟩,⟨(R u29 Z1555 29),Z5430,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2357 109),(R Z5964 u10 10),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3048,Z6994,Z3048,Z3048⟩⟩,⟨⟨(R Z1116 u24 24),Z4494,(R (R Z7847 u64 64) u128 128),(R Z1116 u24 24)⟩,⟨Z1824,Z5522,Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6424,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,(R Z7206 u10 10),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3656,(R (R Z7387 u64 64) u128 128),(R u84 Z183 84)⟩,⟨Z1335,Z4696,Z1335,Z1335⟩,⟨(R u103 Z2013 103),Z5650,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2784,(R (R Z6752 u10 10) u24 24),Z2784,Z2784⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3868,(R (R Z7632 u64 64) u128 128),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1443,(R Z4847 u72 72),Z1443,Z1443⟩,⟨Z2224,Z5760,Z2224,Z2224⟩,⟨(R u42 Z2958 42),(R (R Z6900 u64 64) u128 128),(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨(R Z960 u20 20),Z4358,Z7746,(R Z960 u20 20)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5450,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z6059,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3077 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z1139,Z4519,Z1139,Z1139⟩,⟨Z1840,Z5548,Z1840,Z1840⟩,⟨Z2639,Z6496,Z2639,Z2639⟩,⟨Z3382,(R (R Z7232 u10 10) u24 24),Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40395 ok40395)
