import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s28200 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 12080144436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 532527) (lf 139654620758136) (lf 532527) (lf 532527)) (node (lf 7584096337) (lf 8560036922513145774088) (lf 7584096337) (lf 7584096337)) (lf 1974385)) (node (node (lf 42334217805837) (lf 918821190502998046) (lf 42334217805837) (lf 42334217805837)) (node (lf 3825655861) (lf 9371765740242601426990) (lf 3825655861) (lf 3825655861)) (node (lf 66526963769429) (lf 8560172045895129923620) (lf 66526963769429) (lf 66526963769429)) (lf 140204310323383)) (node (node (lf 1237015) (lf 1117004870861127756) (lf 1237015) (lf 1237015)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 135254426697816) (lf 17114603743) (lf 17114603743)) (lf 3547567)) (node (node (lf 127005338427527) (lf 98967723868206) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 972885277557686299) (lf 57730333745223) (lf 57730333745223)) (lf 9076870068535266164902) (lf 3424597))) (node (node (node (lf 1409359877) (lf 14227767331) (lf 1409359877) (lf 1409359877)) (node (lf 31339638579221) (lf 9297942725255005323292) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080987069898653896) (lf 114358336749576) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 2007157)) (node (node (lf 1171471) (lf 1135014320024813612) (lf 1171471) (lf 1171471)) (node (lf 136352328261814) (lf 8855337975369133785142) (lf 136352328261814) (lf 136352328261814)) (node (lf 761931) (lf 8560226090190170095654) (lf 761931) (lf 761931)) (lf 136905775554793)) (node (node (lf 1269907) (lf 1135039055815114819) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 891797948303196180) (lf 17114325167) (lf 17114325167)) (lf 15101272273) (lf 3440925)) (node (node (lf 466981) (lf 123157382692916) (lf 466981) (lf 466981)) (node (lf 128107132035271) (lf 1071965573368102982) (lf 128107132035271) (lf 128107132035271)) (lf 1117020816129425608) (lf 3539297))) (node (node (node (lf 1006706695) (lf 16912769148) (lf 1006706695) (lf 1006706695)) (node (lf 134702591025301) (lf 9371900838335818137628) (lf 134702591025301) (lf 134702591025301)) (node (lf 64327672045637) (lf 8781532962685419290638) (lf 64327672045637) (lf 64327672045637)) (lf 139104933028053)) (node (node (lf 1712271) (lf 918833285130903604) (lf 1712271) (lf 1712271)) (node (lf 1564843) (lf 698134917183275016) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 114361557975096) (lf 1728667) (lf 1728667)) (lf 2072827)) (node (node (lf 12953313437) (lf 112160655638556) (lf 12953313437) (lf 12953313437)) (node (lf 1728707) (lf 1044925283906158628) (lf 1728707) (lf 1728707)) (lf 1597603) (lf 3359031)) (node (node (lf 15772016811) (lf 116561118134336) (lf 15772016811) (lf 15772016811)) (node (lf 15772262603) (lf 16846028880) (lf 15772262603) (lf 15772262603)) (lf 16980517037) (lf 3375485))) (node (node (node (lf 13355901063) (lf 954848888547205148) (lf 13355901063) (lf 13355901063)) (node (lf 65424633159703) (lf 9371864810638310735902) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002017000365523092) (lf 7674728321559367811092) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 69827109511283)) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 8389107765) (lf 1130534357481406472) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 134153572876356) (lf 15101305037) (lf 15101305037)) (lf 1148555360443678942)) (node (node (lf 1466531) (lf 131951999451166) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 1130534359494672422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944167) (lf 3162439)) (node (node (lf 7449468967) (lf 136353133035596) (lf 7449468967) (lf 7449468967)) (node (lf 7449747531) (lf 16846274670) (lf 7449747531) (lf 7449747531)) (lf 8523735147) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 12214362166) (lf 1335429) (lf 1335429)) (node (lf 925741) (lf 7526983236581629083676) (lf 925741) (lf 925741)) (node (lf 62128917192777) (lf 7305793433487435923464) (lf 62128917192777) (lf 62128917192777)) (lf 1657386792662138960)) (node (node (lf 11610988683) (lf 1134993975838007326) (lf 11610988683) (lf 11610988683)) (node (lf 8120639543) (lf 9298077843139431333934) (lf 8120639543) (lf 8120639543)) (node (lf 15101272277) (lf 114360215797796) (lf 15101272277) (lf 15101272277)) (lf 2039929)) (node (node (lf 100615985488019) (lf 1144026468625399884) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341879) (lf 891797947900542990) (lf 8523341879) (lf 8523341879)) (lf 17114587295) (lf 3195149)) (node (node (lf 1035927981061849222) (lf 112161863598126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 1071964473856475204) (lf 57729796874309) (lf 57729796874309)) (lf 7584161865) (lf 3359067))) (node (node (node (lf 4630814725) (lf 15033172003) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 9297978754052024352796) (lf 64324987297813) (lf 64324987297813)) (node (lf 12470512450370236071954) (lf 130851011411976) (lf 12470512450370236071954) (lf 12470512450370236071954)) (lf 68727597867093)) (node (node (lf 2080497671) (lf 864786790463569966) (lf 2080497671) (lf 2080497671)) (node (lf 1007677) (lf 9298113881832055013440) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 127554489745446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 136905641238745)) (node (node (lf 10478164998020038606860) (lf 1135043453861691459) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1441187619047702584) (lf 16845537300) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925349) (lf 3359007)) (node (node (lf 7046897701) (lf 139650057355316) (lf 7046897701) (lf 7046897701)) (node (lf 119311039013061) (lf 1130538759688732742) (lf 119311039013061) (lf 119311039013061)) (lf 1925323) (lf 3285391))) (node (node (node (lf 1543626759) (lf 17046986878) (lf 1543626759) (lf 1543626759)) (node (lf 9002857885867424759972) (lf 9298239962830412316700) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 102762974726248130400632852) (lf 118756785979406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641074869)) (node (node (lf 114358739894408) (lf 1116991671687995444) (lf 114358739894408) (lf 114358739894408)) (node (lf 1466523) (lf 1130494775062216712) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 134152767569976) (lf 1810525) (lf 1810525)) (lf 2072701)) (node (node (lf 1581213) (lf 136349911810076) (lf 1581213) (lf 1581213)) (node (lf 46734412128261) (lf 16845668388) (lf 46734412128261) (lf 46734412128261)) (lf 6778560549) (lf 3506491)) (node (node (lf 24741897609229) (lf 138551351017536) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1130538760896692312) (lf 44535388872717) (lf 44535388872717)) (lf 15369609389) (lf 3473789))) (node (node (node (lf 13490004103) (lf 1116978477548462108) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669491) (lf 9150666011339979096094) (lf 135802102669491) (lf 135802102669491)) (node (lf 16577667271) (lf 127553281785876) (lf 16577667271) (lf 16577667271)) (lf 16712130803)) (node (node (lf 99516339626131) (lf 918844288233209928) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953559221) (lf 1130481581190922252) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 8560262136579375169606) (lf 16980353237) (lf 16980353237)) (lf 9408965512754617893054)) (node (node (lf 99517413499013) (lf 95669054717996) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503794375) (lf 891813891691561016) (lf 15503794375) (lf 15503794375)) (lf 7986798631) (lf 3342663)) (node (node (lf 131403384971431) (lf 131955623329876) (lf 131403384971431) (lf 131403384971431)) (node (lf 7449698319) (lf 16846340214) (lf 7449698319) (lf 7449698319)) (lf 132507192090799) (lf 10603749406)))) (node (node (node (node (lf 1597575) (lf 12885450816) (lf 1597575) (lf 1597575)) (node (lf 3691421747) (lf 9297870667660967264284) (lf 3691421747) (lf 3691421747)) (node (lf 14027432137) (lf 8781532959386884407304) (lf 14027432137) (lf 14027432137)) (lf 132507124957392)) (node (node (lf 11610988677) (lf 810742501865848876) (lf 11610988677) (lf 11610988677)) (node (lf 8120705081) (lf 9150593962542034059310) (lf 8120705081) (lf 8120705081)) (node (lf 16711950553) (lf 8560118003799113007142) (lf 16711950553) (lf 16711950553)) (lf 66528440295513)) (node (node (lf 10671546503) (lf 1117009263874179139) (lf 10671546503) (lf 10671546503)) (node (lf 12953575607) (lf 1044920335231418382) (lf 12953575607) (lf 12953575607)) (lf 1585320401457348696) (lf 3244303)) (node (node (lf 2617548809) (lf 136351119769646) (lf 2617548809) (lf 2617548809)) (node (lf 57729259970569) (lf 16845930564) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915977) (lf 3539291))) (node (node (node (lf 13221568645) (lf 16107462768) (lf 13221568645) (lf 13221568645)) (node (lf 93091568025198314593222676) (lf 9371846795140289593372) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1990867) (lf 6789068429939049660430) (lf 1990867) (lf 1990867)) (lf 68727329169461)) (node (node (lf 11745222795) (lf 918841538044854318) (lf 11745222795) (lf 11745222795)) (node (lf 417835) (lf 9372062987713613070400) (lf 417835) (lf 417835)) (node (lf 2056413) (lf 7969876246530466807864) (lf 2056413) (lf 2056413)) (lf 1121531563521933528)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 891797948437413910) (lf 1597507) (lf 1597507)) (lf 1990887) (lf 3522847)) (node (node (lf 860169) (lf 116560447045686) (lf 860169) (lf 860169)) (node (lf 128107668906121) (lf 1130522267685158992) (lf 128107668906121) (lf 128107668906121)) (lf 16175161517) (lf 3162487))) (node (node (node (lf 9597689991) (lf 878288799225069596) (lf 9597689991) (lf 9597689991)) (node (lf 9002857885867424645268) (lf 8264925058224903012382) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311307415701) (lf 6789149498030877360148) (lf 119311307415701) (lf 119311307415701)) (lf 134705544077493)) (node (node (lf 10134659219) (lf 1144014371850010678) (lf 10134659219) (lf 10134659219)) (node (lf 2056347) (lf 1130512367248523272) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 108864805060676) (lf 6510321693) (lf 6510321693)) (lf 1711436586065559612)) (node (node (lf 123158188507292) (lf 95668115193886) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747322053) (lf 1130511269750145062) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 3408193)) (node (node (lf 12684992677) (lf 123158724870216) (lf 12684992677) (lf 12684992677)) (node (lf 12249052438445024641036) (lf 1071984265065775208) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 1080992568731861164) (lf 3383707))) (node (node (node (lf 13624254603) (lf 1144003926019784732) (lf 13624254603) (lf 13624254603)) (node (lf 7010591510958326464662) (lf 9372080983420424912926) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568621060294) (lf 7969741127546529169444) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 140204444672183)) (node (node (lf 117108525670533) (lf 1144024269602144328) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685058205) (lf 828747552983023628) (lf 12685058205) (lf 12685058205)) (node (lf 16980353181) (lf 8560262142076933308496) (lf 16980353181) (lf 16980353181)) (lf 3260675)) (node (node (lf 1026915284114751620) (lf 109962706092076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 1130531062167699512) (lf 1646665) (lf 1646665)) (lf 15638257863) (lf 3457357)) (node (node (lf 1071961176664260774) (lf 131956428636256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12322920488879407054862) (lf 6125057697579801018376) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 140203773485231) (lf 11543273516)))) (node (node (node (node (lf 1597587) (lf 13423370312) (lf 1597587) (lf 1597587)) (node (lf 16308936883) (lf 9150359765465805717532) (lf 16308936883) (lf 16308936883)) (node (lf 132506252353737) (lf 8560181037701221892104) (lf 132506252353737) (lf 132506252353737)) (lf 16443662547)) (node (node (lf 13758734477) (lf 954857684640227372) (lf 13758734477) (lf 13758734477)) (node (lf 136902151184565) (lf 9371765743541136310324) (lf 136902151184565) (lf 136902151184565)) (node (lf 136903762026697) (lf 8560172046994641551398) (lf 136903762026697) (lf 136903762026697)) (lf 13872496543863466164312)) (node (node (lf 237595) (lf 1135030259721961539) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 16845488142) (lf 12819292335) (lf 12819292335)) (lf 15101321433) (lf 3211543)) (node (node (lf 860199) (lf 105565196386356) (lf 860199) (lf 860199)) (node (lf 57730333745161) (lf 1130517868967493702) (lf 57730333745161) (lf 57730333745161)) (lf 136905372803273) (lf 3440993))) (node (node (node (lf 13221666949) (lf 16644333688) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447589) (lf 9371864809538799108124) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 8781388847497343172622) (lf 46734814781461) (lf 46734814781461)) (lf 139104664576213)) (node (node (lf 783713206178758790) (lf 1135014320159031342) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548459) (lf 9298239989218691383372) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 8560181064089500958776) (lf 2056415) (lf 2056415)) (lf 1121531562716496056)) (node (node (lf 12819095703) (lf 98966515908636) (lf 12819095703) (lf 12819095703)) (node (lf 680003) (lf 1130494776941264932) (lf 680003) (lf 680003)) (lf 1925315) (lf 3195187)) (node (node (lf 11745468587) (lf 138550679928886) (lf 11745468587) (lf 11745468587)) (node (lf 8560262138234951729288) (lf 1130534362313244752) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980517093) (lf 3449251))) (node (node (node (lf 10134610055) (lf 878307490923020316) (lf 10134610055) (lf 10134610055)) (node (lf 31339772698647) (lf 8264961087021922041886) (lf 31339772698647) (lf 31339772698647)) (node (lf 9003002018649834406084) (lf 7674674278363839266836) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9150688575524852891828)) (node (node (lf 14161207443) (lf 1008911876090257472) (lf 14161207443) (lf 14161207443)) (node (lf 4362575901) (lf 1130522262853320712) (lf 4362575901) (lf 4362575901)) (node (lf 8389369933) (lf 8560262135479863541828) (lf 8389369933) (lf 8389369933)) (lf 14093884496544902529086)) (node (node (lf 417827) (lf 109961766567966) (lf 417827) (lf 417827)) (node (lf 125908377247941) (lf 972868789379727398) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3547567)) (node (node (lf 3154468903) (lf 139651399532616) (lf 3154468903) (lf 3154468903)) (node (lf 14027432133) (lf 1130538761970434152) (lf 14027432133) (lf 14027432133)) (lf 7584211047) (lf 3506559))) (node (node (node (lf 42333143932939) (lf 864777994370547742) (lf 42333143932939) (lf 42333143932939)) (node (lf 9076653869361651826838) (lf 9298077842039919706156) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568620961942) (lf 8560118002699601379364) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 17114783987)) (node (node (lf 954848892909928580) (lf 1008918479804039244) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 16980091037) (lf 1044920335097200652) (lf 16980091037) (lf 16980091037)) (node (lf 1040479) (lf 134154378182736) (lf 1040479) (lf 1040479)) (lf 3416479)) (node (node (lf 3691372583) (lf 131952938975276) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 891820483057057819) (lf 40136939708425) (lf 40136939708425)) (lf 16040911015) (lf 3244369)) (node (node (lf 8781505959233624260750) (lf 136355548954736) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 90169080578056) (lf 6510223437) (lf 6510223437)) (lf 1080995317913796782) (lf 11677491246))))) (node (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (node (lf 925743) (lf 139654889193596) (lf 925743) (lf 925743)) (node (lf 53331750395977) (lf 91268592222216) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913489)) (node (node (lf 9887652997285959254020) (lf 918841536971112478) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 66524279136309) (lf 8265006131814288850990) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 107763145932836) (lf 66526426865737) (lf 66526426865737)) (lf 17114783927)) (node (node (lf 30238650327059) (lf 1135019264605519939) (lf 30238650327059) (lf 30238650327059)) (node (lf 8523358271) (lf 747682759824424974) (lf 8523358271) (lf 8523358271)) (lf 15101321375) (lf 3178761)) (node (node (lf 819750800901554310) (lf 100067235512366) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 1130522266879852612) (lf 48933166964745) (lf 48933166964745)) (lf 1908841) (lf 3473749))) (node (node (node (lf 1409392645) (lf 14228414548) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864371) (lf 9371729701549977747484) (lf 64325255864371) (lf 64325255864371)) (node (lf 1728595) (lf 8560262102494514708488) (lf 1728595) (lf 1728595)) (lf 68727597867123)) (node (node (lf 25840603750411) (lf 1144008871808360492) (lf 25840603750411) (lf 25840603750411)) (node (lf 136352328261812) (lf 9371954895824997842998) (lf 136352328261812) (lf 136352328261812)) (node (lf 1007709) (lf 114360350015526) (lf 1007709) (lf 1007709)) (lf 136905775456473)) (node (node (lf 1269899) (lf 1135039060579942512) (lf 1269899) (lf 1269899)) (node (lf 17114325151) (lf 1044920335634071572) (lf 17114325151) (lf 17114325151)) (lf 1013431976714764496) (lf 3473693)) (node (node (lf 303113) (lf 131953475846196) (lf 303113) (lf 303113)) (node (lf 128107668906183) (lf 1130534361642156102) (lf 128107668906183) (lf 128107668906183)) (lf 1117024664621465800) (lf 3309923))) (node (node (node (lf 1543577607) (lf 16912449603) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 8855446047466539712540) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135043605) (lf 107761669537806) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028021)) (node (node (lf 1155209) (lf 918841538447507508) (lf 1155209) (lf 1155209)) (node (lf 1564827) (lf 698139315229851656) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 8560262128882793775160) (lf 2056395) (lf 2056395)) (lf 2089211)) (node (node (lf 15100797085) (lf 116558702215196) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 1071946881670430756) (lf 1613893) (lf 1613893)) (lf 8929278100447367282850) (lf 3424567)) (node (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 1044953871208480856) (lf 13758980235) (lf 13758980235)) (lf 16174915757) (lf 3391869))) (node (node (node (lf 13356032135) (lf 954870333855924252) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855654) (lf 9298113863140357341214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 7674737328758622568468) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 69827109511223)) (node (node (lf 29139004465157) (lf 1144019866924638272) (lf 29139004465157) (lf 29139004465157)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 7969930297422576746566) (lf 16980386013) (lf 16980386013)) (lf 1148555360443678910)) (node (node (lf 1351717) (lf 136350046027806) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 11141341222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047274567) (lf 3211591)) (node (node (lf 7449468943) (lf 138552156323916) (lf 7449468943) (lf 7449468943)) (node (lf 7449747527) (lf 1130538762775740532) (lf 7449747527) (lf 7449747527)) (lf 8523735143) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 13087719478) (lf 1597573) (lf 1597573)) (node (lf 7583834157) (lf 7822131141761518780444) (lf 7583834157) (lf 7583834157)) (node (lf 12396716473473078755400) (lf 7674728314962298044424) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 16175194345)) (node (node (lf 13758472331) (lf 1135014319085289502) (lf 13758472331) (lf 13758472331)) (node (lf 4362543157) (lf 8265096203806836424750) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 8560262117887677497380) (lf 14564368585) (lf 14564368585)) (lf 66528440393833)) (node (node (lf 10671546515) (lf 1008922871206674499) (lf 10671546515) (lf 10671546515)) (node (lf 4228243487) (lf 1130512367651176462) (lf 4228243487) (lf 4228243487)) (lf 1843297) (lf 3244301)) (node (node (lf 8486322024707295297670) (lf 116559910174766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 13153894427) (lf 44535120437257) (lf 44535120437257)) (lf 108807751488355205487820872) (lf 3391835))) (node (node (node (lf 9463472261) (lf 15033172035) (lf 9463472261) (lf 9463472261)) (node (lf 93089501971846011145191444) (lf 9298023790048298139676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1745107) (lf 101164465455116) (lf 1745107) (lf 1745107)) (lf 68727597867061)) (node (node (lf 3154370575) (lf 878307492130979886) (lf 3154370575) (lf 3154370575)) (node (lf 516147) (lf 9371900858127027437632) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 130853024677926) (lf 1827037) (lf 1827037)) (lf 136905641238713)) (node (node (lf 10537312397) (lf 1135043458626453624) (lf 10537312397) (lf 10537312397)) (node (lf 12953575609) (lf 738675561106538518) (lf 12953575609) (lf 12953575609)) (lf 1990885) (lf 3408159)) (node (node (lf 7046733833) (lf 105565330604086) (lf 7046733833) (lf 7046733833)) (node (lf 128107668906181) (lf 13288824902) (lf 128107668906181) (lf 128107668906181)) (lf 1925291) (lf 3375473))) (node (node (node (lf 2617368583) (lf 17046683715) (lf 2617368583) (lf 2617368583)) (node (lf 9002857885867424759956) (lf 9372026939125384740892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 102762974726248130400518164) (lf 130851414065166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 139104664461525)) (node (node (lf 1543675923) (lf 1144013272338382900) (lf 1543675923) (lf 1543675923)) (node (lf 2056371) (lf 828747552714588168) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 7674737355146901635140) (lf 6510321749) (lf 6510321749)) (lf 1711436586065756252)) (node (node (lf 1843357) (lf 138548935098396) (lf 1843357) (lf 1843357)) (node (lf 97926090784102505085681668) (lf 828753601303609382) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1908965) (lf 3522875)) (node (node (lf 3020201997) (lf 139650862661696) (lf 3020201997) (lf 3020201997)) (node (lf 12249052440094493458500) (lf 14496784472) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 16980222125) (lf 3506557))) (node (node (node (lf 13490004101) (lf 1116999920441557020) (lf 13490004101) (lf 13490004101)) (node (lf 101717107859607) (lf 9372026940224896368670) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564253847) (lf 134150351650836) (lf 14564253847) (lf 14564253847)) (lf 136905775538359)) (node (node (lf 117108525670547) (lf 1080973869248479299) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559213) (lf 738675560435449868) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 118760544075846) (lf 14832803997) (lf 14832803997)) (lf 3162371)) (node (node (lf 125906229502117) (lf 98967589650476) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512007) (lf 1130512370469748792) (lf 13490512007) (lf 13490512007)) (lf 6912794663) (lf 3375437)) (node (node (lf 105015105872015) (lf 136353669906516) (lf 105015105872015) (lf 105015105872015)) (node (lf 7449665551) (lf 7305550239107557474312) (lf 7449665551) (lf 7449665551)) (lf 140203907735783) (lf 13087522846)))) (node (node (node (node (lf 1204363) (lf 13087801408) (lf 1204363) (lf 1204363)) (node (lf 92487031301390908245950482) (lf 9371657643955939688476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132506252353741) (lf 107761266884616) (lf 132506252353741) (lf 132506252353741)) (lf 7852679219)) (node (node (lf 13758472325) (lf 878301994438541356) (lf 13758472325) (lf 13758472325)) (node (lf 106115288719541) (lf 9298167915131978907694) (lf 106115288719541) (lf 106115288719541)) (node (lf 16711885001) (lf 9076626837863919976486) (lf 16711885001) (lf 16711885001)) (lf 66528440164409)) (node (node (lf 12282224791) (lf 1135023662652096579) (lf 12282224791) (lf 12282224791)) (node (lf 12953575599) (lf 1130531059349127182) (lf 12953575599) (lf 12953575599)) (lf 1585320401457348688) (lf 3277077)) (node (node (lf 7046750245) (lf 138550143057966) (lf 7046750245) (lf 7046750245)) (node (lf 57730333810761) (lf 936857579513495579) (lf 57730333810761) (lf 57730333810761)) (lf 136905372803301) (lf 3318163))) (node (node (node (lf 11074117765) (lf 16107044931) (lf 11074117765) (lf 11074117765)) (node (lf 101716973740197) (lf 7822338307344378200092) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728659) (lf 7674512145478718750734) (lf 1728659) (lf 1728659)) (lf 139104933028083)) (node (node (lf 10671480967) (lf 1116988376039227438) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 9298113886230101524552) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 8560172056890246201400) (lf 1810587) (lf 1810587)) (lf 1121531563521933496)) (node (node (lf 10551960965571011592206) (lf 86871887822876) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 1044920335768289302) (lf 565315) (lf 565315)) (lf 1892547) (lf 3195173)) (node (node (lf 7046897673) (lf 123157516910646) (lf 7046897673) (lf 7046897673)) (node (lf 8560262142083443769540) (lf 1044949473161969744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16980467917) (lf 3252619))) (node (node (node (lf 10134560903) (lf 878296495806578716) (lf 10134560903) (lf 10134560903)) (node (lf 1499191) (lf 8855220868584682405918) (lf 1499191) (lf 1499191)) (node (lf 134704738771093) (lf 91269397528596) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040563618513108)) (node (node (lf 12013707411) (lf 900827140743299136) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150015983770) (lf 936833943771676680) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 7969930296323065118788) (lf 6241820749) (lf 6241820749)) (lf 1139548161054572732)) (node (node (lf 303139) (lf 98966650126366) (lf 303139) (lf 303139)) (node (lf 125907840344261) (lf 891803996086911014) (lf 125907840344261) (lf 125907840344261)) (lf 2007269) (lf 3440961)) (node (node (lf 11611185293) (lf 131954818023496) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 1130534363923857512) (lf 14027432139) (lf 14027432139)) (lf 1135035764260307116) (lf 3408255))) (node (node (node (lf 7453250302387237781643) (lf 1144021518205829148) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 9076653869361651925158) (lf 9297969755648862617644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917878626533526) (lf 8560036937906308562980) (lf 999917878626533526) (lf 999917878626533526)) (lf 16712130791)) (node (node (lf 117110136348821) (lf 954875276826345539) (lf 117110136348821) (lf 117110136348821)) (node (lf 16980091061) (lf 891797947766325260) (lf 16980091061) (lf 16980091061)) (node (lf 794719) (lf 118761215164496) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 1026919682161262724) (lf 112161729380396) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 1071957876786708536) (lf 44535120453701) (lf 44535120453701)) (lf 15638257831) (lf 3490125)) (node (node (lf 1071952929991475342) (lf 136354475212896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12322920488879004368910) (lf 6789140484234552836104) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 140203773452463) (lf 13087637548)))) (node (node (node (node (lf 7158066364012550996100) (lf 13690830883) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 15101206729) (lf 108860778528776) (lf 15101206729) (lf 15101206729)) (lf 16443662515)) (node (node (lf 112710479093893) (lf 954870334929666092) (lf 112710479093893) (lf 112710479093893)) (node (lf 105565532897460) (lf 9371810779537410097204) (lf 105565532897460) (lf 105565532897460)) (node (lf 136904298930377) (lf 107763280150566) (lf 136904298930377) (lf 136904298930377)) (lf 13872496543863466164280)) (node (node (lf 253979) (lf 1135030264486920288) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 698140415546802196) (lf 12819292319) (lf 12819292319)) (lf 15101321425) (lf 3277079)) (node (node (lf 3825524745) (lf 109963242962996) (lf 3825524745) (lf 3825524745)) (node (lf 119310502125765) (lf 1130522267014070342) (lf 119310502125765) (lf 119310502125765)) (lf 9150666052579048063176) (lf 3473761))) (node (node (node (lf 13221798021) (lf 16643981379) (lf 13221798021) (lf 13221798021)) (node (lf 134702859493557) (lf 8265096193911231774748) (lf 134702859493557) (lf 134702859493557)) (node (lf 64327403610181) (lf 91268994875406) (lf 64327403610181) (lf 64327403610181)) (lf 139104664576181)) (node (node (lf 9597722761) (lf 1144009973803499566) (lf 9597722761) (lf 9597722761)) (node (lf 1548443) (lf 9372026965513663807564) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 108863999754296) (lf 1826971) (lf 1826971)) (lf 1121530463204868280)) (node (node (lf 14966579343) (lf 100066027552796) (lf 14966579343) (lf 14966579343)) (node (lf 1614019) (lf 828752501791981604) (lf 1614019) (lf 1614019)) (lf 1925283) (lf 3391797)) (node (node (lf 11611234443) (lf 139650191573046) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443769480) (lf 13959299099) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175112397) (lf 3539321))) (node (node (node (lf 11208351879) (lf 900827138327379996) (lf 11208351879) (lf 11208351879)) (node (lf 65424767508519) (lf 8855256897381701435422) (lf 65424767508519) (lf 65424767508519)) (node (lf 8117540287063797563540) (lf 7969822183543728963604) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9298262528114529304756)) (node (node (lf 7748434236364146507923) (lf 1080969471201927232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8389140541) (lf 1044920334828765192) (lf 8389140541) (lf 8389140541)) (node (lf 6241755165) (lf 118760409858116) (lf 6241755165) (lf 6241755165)) (lf 14093884496544902398014)) (node (node (lf 1351843) (lf 112160789856286) (lf 1351843) (lf 1351843)) (node (lf 117111747289221) (lf 1044926383417786406) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3178821)) (node (node (lf 3154468879) (lf 116561923440716) (lf 3154468879) (lf 3154468879)) (node (lf 14832738501) (lf 15570526312) (lf 14832738501) (lf 14832738501)) (lf 8523751535) (lf 3539327))) (node (node (node (lf 24740957888517) (lf 878307491057238046) (lf 24740957888517) (lf 24740957888517)) (node (lf 9076653868811560468630) (lf 8265096202707324796972) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108007568218308758) (lf 9076626836764408348708) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 140204310421687)) (node (node (lf 954862087519248530) (lf 1080976068271767619) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 1130531059214909452) (lf 1564735) (lf 1564735)) (node (lf 778271) (lf 127557845188696) (lf 778271) (lf 778271)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 136350985551916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 891820488761327684) (lf 48933703852103) (lf 48933703852103)) (lf 16577781959) (lf 3342675)) (node (node (lf 385069) (lf 138554572243056) (lf 385069) (lf 385069)) (node (lf 7583965261) (lf 6789149491433807593480) (lf 7583965261) (lf 7583965261)) (lf 1144046262788374702) (lf 13087653934))))) (node (node (node (node (node (lf 1138821) (lf 12214255651) (lf 1138821) (lf 1138821)) (node (lf 7583834159) (lf 6346391615862070296604) (lf 7583834159) (lf 7583834159)) (node (lf 62127843418185) (lf 8560117987306438590472) (lf 62127843418185) (lf 62127843418185)) (lf 7584211025)) (node (node (lf 9887797121270128132100) (lf 954849988058832926) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362543159) (lf 9371810776238875213870) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769417) (lf 8560181053094384680996) (lf 66526963769417) (lf 66526963769417)) (lf 16577781943)) (node (node (lf 30238650327047) (lf 1135019269370642508) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228309039) (lf 828747553117241358) (lf 4228309039) (lf 4228309039)) (lf 2089183) (lf 3211529)) (node (node (lf 1035927981531652258) (lf 105564793733166) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 1044942876092203076) (lf 57729259986953) (lf 57729259986953)) (lf 66528037642313) (lf 3539285))) (node (node (node (lf 4630618117) (lf 14227767363) (lf 4630618117) (lf 4630618117)) (node (lf 31339638464533) (lf 8264952078723155656732) (lf 31339638464533) (lf 31339638464533)) (node (lf 7718215763) (lf 118756383326216) (lf 7718215763) (lf 7718215763)) (lf 66528306159669)) (node (node (lf 2080497675) (lf 1144021519279570988) (lf 2080497675) (lf 2080497675)) (node (lf 516157) (lf 9372026953419035902006) (lf 516157) (lf 516157)) (node (lf 761883) (lf 8560262118987189125158) (lf 761883) (lf 761883)) (lf 136905775456441)) (node (node (lf 1286173) (lf 1144046257687216240) (lf 1286173) (lf 1286173)) (node (lf 9371810785588483047582) (lf 1130531059751780372) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 106994141370981130044981282) (lf 3490077)) (node (node (lf 860197) (lf 136351522422836) (lf 860197) (lf 860197)) (node (lf 119310502125705) (lf 1098987171132375110) (lf 119310502125705) (lf 119310502125705)) (lf 1117024664621449416) (lf 3342691))) (node (node (node (lf 2617319431) (lf 16913031292) (lf 2617319431) (lf 2617319431)) (node (lf 134702322458773) (lf 9150593952646429409308) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 108861181181966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 136905641205973)) (node (node (lf 1712269) (lf 954862087988478004) (lf 1712269) (lf 1712269)) (node (lf 2056383) (lf 738675560167014408) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 118759604551736) (lf 1663131) (lf 1663131)) (lf 2056435)) (node (node (lf 1581215) (lf 123155772080156) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 1107975678689460260) (lf 46734412161093) (lf 46734412161093)) (lf 7047258181) (lf 3359035)) (node (node (lf 3020251173) (lf 131954281152576) (lf 3020251173) (lf 3020251173)) (node (lf 1053954476615417994) (lf 1130531064315183192) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16980418765) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 1080953531236483100) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104730989123407855638) (lf 8855446048566051340318) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564352199) (lf 8781587009179482718228) (lf 14564352199) (lf 14564352199)) (lf 13798705064518622167094)) (node (node (lf 46732801187861) (lf 1144021520621748288) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 16845438984) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 8560226107782356140102) (lf 15101304989) (lf 15101304989)) (lf 1148555360443547838)) (node (node (lf 3557138469) (lf 138549069316126) (lf 3557138469) (lf 3557138469)) (node (lf 1630279) (lf 16845684774) (lf 1630279) (lf 1630279)) (lf 7986864231) (lf 3227975)) (node (node (lf 61026049810471) (lf 139651667968076) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436399631) (lf 16375832692) (lf 5436399631) (lf 5436399631)) (lf 8523735087) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 12885426211) (lf 1204359) (lf 1204359)) (node (lf 925761) (lf 8264852999531353325596) (lf 925761) (lf 925761)) (node (lf 123709085556937) (lf 7969876220142187741192) (lf 123709085556937) (lf 123709085556937)) (lf 16175194321)) (node (node (lf 112710479093899) (lf 1144021518340046878) (lf 112710479093899) (lf 112710479093899)) (node (lf 66524816023605) (lf 8855392014166615818286) (lf 66524816023605) (lf 66524816023605)) (node (lf 16711885013) (lf 118758262374436) (lf 16711885013) (lf 16711885013)) (lf 66528440393817)) (node (node (lf 12282159251) (lf 1008922877850550356) (lf 12282159251) (lf 12282159251)) (node (lf 8523341871) (lf 936833944174329870) (lf 8523341871) (lf 8523341871)) (lf 12986944728738600517712) (lf 3162383)) (node (node (lf 319525) (lf 123156980039726) (lf 319525) (lf 319525)) (node (lf 57730333745221) (lf 13154607172) (lf 57730333745221) (lf 57730333745221)) (lf 136905372803303) (lf 3473755))) (node (node (node (lf 10000343173) (lf 15033983072) (lf 10000343173) (lf 10000343173)) (node (lf 93091568025198314593337380) (lf 9371810766343270563868) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16309199059) (lf 114358605185036) (lf 16309199059) (lf 16309199059)) (lf 66528306044981)) (node (node (lf 9961448981879698046982) (lf 900815593925050414) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 516123) (lf 9371954901322555981888) (lf 516123) (lf 516123)) (node (lf 1810643) (lf 7305793459875714990136) (lf 1810643) (lf 1810643)) (lf 136905641107641)) (node (node (lf 14832345237) (lf 1144052854756982908) (lf 14832345237) (lf 14832345237)) (node (lf 12953559225) (lf 747682760361295894) (lf 12953559225) (lf 12953559225)) (lf 1876163) (lf 3473695)) (node (node (lf 466953) (lf 109963377180726) (lf 466953) (lf 466953)) (node (lf 119310502109321) (lf 13288562758) (lf 119310502109321) (lf 119310502109321)) (lf 16980517099) (lf 3457393))) (node (node (node (lf 4764917767) (lf 17047249022) (lf 4764917767) (lf 4764917767)) (node (lf 9002839869819446395028) (lf 7527046288075924013086) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 6789077440436839301140) (lf 134704470319301) (lf 134704470319301)) (lf 139104664461493)) (node (node (lf 5570207763) (lf 878307492667850806) (lf 5570207763) (lf 5570207763)) (node (lf 1400987) (lf 882790748243132424) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 7969885260326791331908) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756220)) (node (node (lf 15101075613) (lf 139648446742556) (lf 15101075613) (lf 15101075613)) (node (lf 97926681079912863791333380) (lf 1130504672680280102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16443580645) (lf 3350935)) (node (node (lf 11068316684945203691532) (lf 112163608428616) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 14496522328) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1135039063198040268) (lf 3539325))) (node (node (node (lf 109960357789828) (lf 1134992876326379548) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 9298275992726942973982) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667223) (lf 101165136543766) (lf 16577667223) (lf 16577667223)) (lf 140204444672231)) (node (node (lf 117110136283283) (lf 1117002671837872200) (lf 117110136283283) (lf 117110136283283)) (node (lf 16980123837) (lf 747682759690207244) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 127556637229126) (lf 16980353229) (lf 16980353229)) (lf 3195139)) (node (node (lf 125906229436549) (lf 100067101294636) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503777927) (lf 936849887965347896) (lf 15503777927) (lf 15503777927)) (lf 16040927463) (lf 3391821)) (node (node (lf 131403384938639) (lf 138552693194836) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920488879407054918) (lf 78074452492296) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 132507192058031) (lf 11543085091)))) (node (node (node (node (lf 1597579) (lf 13422362659) (lf 1597579) (lf 1597579)) (node (lf 12282405043) (lf 7527046286976412385308) (lf 12282405043) (lf 12282405043)) (node (lf 15101206733) (lf 7674737322161552801800) (lf 15101206733) (lf 15101206733)) (lf 7986896979)) (node (node (lf 11611119757) (lf 918828892922937388) (lf 11611119757) (lf 11611119757)) (node (lf 136901614297269) (lf 9371954891426951331886) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622493385) (lf 101166210285606) (lf 123709622493385) (lf 123709622493385)) (lf 66528306077785)) (node (node (lf 12282159239) (lf 1135023667417153620) (lf 12282159239) (lf 12282159239)) (node (lf 12953575583) (lf 1071941932995690510) (lf 12953575583) (lf 12953575583)) (lf 1585320401457315920) (lf 3326229)) (node (node (lf 466983) (lf 139649654702126) (lf 466983) (lf 466983)) (node (lf 48933703852041) (lf 936857584546742342) (lf 48933703852041) (lf 48933703852041)) (lf 132506789388489) (lf 3375457))) (node (node (node (lf 13221601413) (lf 16107724912) (lf 13221601413) (lf 13221601413)) (node (lf 134702591025331) (lf 8265060165114212745244) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 6789140487533087719438) (lf 1744981) (lf 1744981)) (lf 136905641320661)) (node (node (lf 11745222791) (lf 1116999921649516590) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 9298239987019668127816) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 107764488110136) (lf 1827027) (lf 1827027)) (lf 1121531563521802424)) (node (node (lf 10551960982613777399830) (lf 94568469331996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1071941933532561430) (lf 581699) (lf 581699)) (lf 1892515) (lf 3227943)) (node (node (lf 1400875) (lf 131953610063926) (lf 1400875) (lf 1400875)) (node (lf 7969930299079227113608) (lf 1130531063778312272) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980467885) (lf 3309943))) (node (node (node (lf 11208302727) (lf 783715955829489692) (lf 11208302727) (lf 11208302727)) (node (lf 31339772796951) (lf 9297942726354516951070) (lf 31339772796951) (lf 31339772796951)) (node (lf 134705007206597) (lf 7231952420594004721684) (lf 134705007206597) (lf 134705007206597)) (lf 9298276040563618513076)) (node (node (lf 14161191059) (lf 918839882200670272) (lf 14161191059) (lf 14161191059)) (node (lf 4362575925) (lf 1130517864806744072) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 8560226106682844512324) (lf 8389369941) (lf 8389369941)) (lf 2089087)) (node (node (lf 319523) (lf 100066161770526) (lf 319523) (lf 319523)) (node (lf 112713432342661) (lf 1130512369261789222) (lf 112713432342661) (lf 112713432342661)) (lf 1876165) (lf 3506497)) (node (node (lf 846771849111306380) (lf 136352864600136) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13758980293) (lf 1099005862830047336) (lf 13758980293) (lf 13758980293)) (lf 1957999) (lf 3441023))) (node (node (node (lf 1155085) (lf 783713201077731358) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651925142) (lf 8265006130714777223212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621060246) (lf 91270471270436) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 136905775440055)) (node (node (lf 117110136283269) (lf 954875284275494988) (lf 117110136283269) (lf 117110136283269)) (node (lf 12684992669) (lf 1130512367516958732) (lf 12684992669) (lf 12684992669)) (node (lf 8523620447) (lf 127557308317776) (lf 8523620447) (lf 8523620447)) (lf 3326211)) (node (node (lf 8412526040113556504708) (lf 116559775957036) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 12349300792) (lf 48933166964805) (lf 48933166964805)) (lf 16577847527) (lf 3359055)) (node (node (lf 1071961176664260750) (lf 138553498501216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 7305649318299359805448) (lf 1712209) (lf 1712209)) (lf 1144046262788374758) (lf 11677319203)))) (node (node (node (node (lf 1089541) (lf 13690830915) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 6641611578635998052380) (lf 16308953267) (lf 16308953267)) (node (lf 16174948553) (lf 7969930263337716285448) (lf 16174948553) (lf 16174948553)) (lf 16577880275)) (node (node (lf 112711552966797) (lf 1080971124496269356) (lf 112711552966797) (lf 112711552966797)) (node (lf 1116998273120780468) (lf 7527172400960118521908) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454554312) (lf 8560181054193896308774) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 13872496543862660726840)) (node (node (lf 1286299) (lf 1144037459110920259) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 747682760227078164) (lf 17114325175) (lf 17114325175)) (lf 15101305049) (lf 3375389)) (node (node (lf 7046897703) (lf 112162266251316) (lf 7046897703) (lf 7046897703)) (node (lf 110514274869385) (lf 1044943975603830854) (lf 110514274869385) (lf 110514274869385)) (lf 1117024664621465828) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 16644595832) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 8855392004271011168284) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 8560117990604973473806) (lf 48933972254741) (lf 48933972254741)) (lf 134706483601589)) (node (node (lf 1171597) (lf 1144021519413788718) (lf 1171597) (lf 1171597)) (node (lf 2056381) (lf 9372026976508780085344) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 7969930289725995352120) (lf 1728715) (lf 1728715)) (lf 1024123)) (node (node (lf 8191210140077751713934) (lf 105563585773596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 891802896575283236) (lf 1630403) (lf 1630403)) (lf 1990851) (lf 3424565)) (node (node (lf 15772000427) (lf 109964048269376) (lf 15772000427) (lf 15772000427)) (node (lf 8560262142083443753096) (lf 13959913552) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16175112365) (lf 3187075))) (node (node (node (lf 13355835527) (lf 918820090991370268) (lf 13355835527) (lf 13355835527)) (node (lf 65424767508503) (lf 8855337962174994251806) (lf 65424767508503) (lf 65424767508503)) (node (lf 9003002018649834406036) (lf 9076626827968315326484) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298276040562678857908)) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 4094074925) (lf 1130531058946473992) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 127556503011396) (lf 8389369885) (lf 8389369885)) (lf 14093884496544365527102)) (node (node (lf 1368227) (lf 116558836432926) (lf 1368227) (lf 1368227)) (node (lf 8412670172896167502018) (lf 1130531060959739942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15369543845) (lf 3195205)) (node (node (lf 7449468971) (lf 123158993305676) (lf 7449468971) (lf 7449468971)) (node (lf 13758931085) (lf 16846225512) (lf 13758931085) (lf 13758931085)) (lf 69826572574767) (lf 1597475))) (node (node (node (lf 42333143932933) (lf 900806791725080606) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515577) (lf 9298239971626505338924) (lf 1515577) (lf 1515577)) (node (lf 1777753) (lf 101166076067876) (lf 1777753) (lf 1777753)) (lf 16577880247)) (node (node (lf 954862087049461892) (lf 1080976073842098252) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592311) (lf 1071941932861472780) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 130856380121176) (lf 8523603999) (lf 8523603999)) (lf 3482023)) (node (node (lf 100617059360903) (lf 138550008840236) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 1130512371275055172) (lf 57729796874311) (lf 57729796874311)) (lf 16577781927) (lf 3375445)) (node (node (lf 4362461229) (lf 139654083887216) (lf 4362461229) (lf 4362461229)) (node (lf 6510223433) (lf 7305658325498614562824) (lf 6510223433) (lf 6510223433)) (lf 1144046262788341934) (lf 12080021539))))) (node (node (node (node (node (lf 1204357) (lf 12215148598) (lf 1204357) (lf 1204357)) (node (lf 532525) (lf 6420178592157042720796) (lf 532525) (lf 532525)) (node (lf 62128917192781) (lf 101164197019656) (lf 62128917192781) (lf 62128917192781)) (lf 7584161873)) (node (node (lf 10537246859) (lf 1116999920575774750) (lf 10537246859) (lf 10537246859)) (node (lf 66524816023607) (lf 7822338317239982850094) (lf 66524816023607) (lf 66524816023607)) (node (lf 1549304248486494280) (lf 108862657576996) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 9372063017957968363702)) (node (node (lf 1252030384766599174) (lf 1144026463994478659) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4228309023) (lf 882790748645785614) (lf 4228309023) (lf 4228309023)) (lf 1826975) (lf 3178765)) (node (node (lf 1035923583015338118) (lf 109962840309806) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 1130531062973005892) (lf 48933703852101) (lf 48933703852101)) (lf 8121098345) (lf 3178841))) (node (node (node (lf 4630683653) (lf 14228676692) (lf 4630683653) (lf 4630683653)) (node (lf 64325255864341) (lf 7084369465202851627036) (lf 64325255864341) (lf 64325255864341)) (node (lf 5704933395) (lf 127552476479496) (lf 5704933395) (lf 5704933395)) (lf 68727329415253)) (node (node (lf 25840603750407) (lf 819750800632234030) (lf 25840603750407) (lf 25840603750407)) (node (lf 499739) (lf 8855337980866691924032) (lf 499739) (lf 499739)) (node (lf 778323) (lf 118758396592166) (lf 778323) (lf 778323)) (lf 136905775325369)) (node (node (lf 10478164998020038606868) (lf 1144046255204073539) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1581121) (lf 1071941933398343700) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 3522845)) (node (node (lf 3825508361) (lf 138550545711156) (lf 3825508361) (lf 3825508361)) (node (lf 128106595147913) (lf 1130537660177088582) (lf 128106595147913) (lf 128106595147913)) (lf 1958123) (lf 3211625))) (node (node (node (lf 4764803079) (lf 17046683683) (lf 4764803079) (lf 4764803079)) (node (lf 6936804533563976614036) (lf 9150666010240467468316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762089264516544363790356) (lf 114358739402766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641205941)) (node (node (lf 1712265) (lf 954870335466537012) (lf 1712265) (lf 1712265)) (node (lf 1466539) (lf 747682759421771784) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 127555697705016) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2056427)) (node (node (lf 1843359) (lf 131951865233436) (lf 1843359) (lf 1843359)) (node (lf 55531042086981) (lf 11007123492) (lf 55531042086981) (lf 55531042086981)) (lf 7852564549) (lf 3391803)) (node (node (lf 3020251149) (lf 136352327729216) (lf 3020251149) (lf 3020251149)) (node (lf 1679437) (lf 1130537661385048152) (lf 1679437) (lf 1679437)) (lf 16980418733) (lf 3441021))) (node (node (node (lf 1188989884648439812) (lf 1080971123422527516) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 101717107957927) (lf 9150593953745941037086) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054535) (lf 114359142055956) (lf 14967054535) (lf 14967054535)) (lf 140204444672243)) (node (node (lf 10182981059645083369476) (lf 918844280247222307) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8389107741) (lf 698136016963354636) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 114362497499206) (lf 14832804045) (lf 14832804045)) (lf 1148555359906676926)) (node (node (lf 88255274414894044026257412) (lf 139648580960286) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736542807803314182) (lf 882806692436803640) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7986798663) (lf 3293511)) (node (node (lf 96218744414351) (lf 123159530176596) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747471) (lf 16846323828) (lf 7449747471) (lf 7449747471)) (lf 140203907735787) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 12886237248) (lf 1335431) (lf 1335431)) (node (lf 1466419) (lf 9150296715071022415900) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 8560172030501967134728) (lf 132505178579145) (lf 132505178579145)) (lf 16175145169)) (node (node (lf 10537246853) (lf 783720904101576748) (lf 10537246853) (lf 10537246853)) (node (lf 8120639541) (lf 9371900848231422787630) (lf 8120639541) (lf 8120639541)) (node (lf 15101272265) (lf 127554355527716) (lf 15101272265) (lf 15101272265)) (lf 66528440393785)) (node (node (lf 100615985488007) (lf 1080980471888609364) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523341855) (lf 1130517865209397262) (lf 8523341855) (lf 8523341855)) (lf 12986944728738600517712) (lf 3211535)) (node (node (lf 3825524773) (lf 131953073193006) (lf 3825524773) (lf 3825524773)) (node (lf 48933166948361) (lf 13154345028) (lf 48933166948361) (lf 48933166948361)) (lf 132506789404873) (lf 3490139))) (node (node (node (lf 11074084997) (lf 16107044899) (lf 11074084997) (lf 11074084997)) (node (lf 93091568025198314593337364) (lf 7527172387765978988572) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 118756651761676) (lf 14295916691) (lf 14295916691)) (lf 66528305913909)) (node (node (lf 10671480971) (lf 918829992434565166) (lf 10671480971) (lf 10671480971)) (node (lf 1007679) (lf 9372026958916594040896) (lf 1007679) (lf 1007679)) (node (lf 1810635) (lf 7674728341350577111096) (lf 1810635) (lf 1810635)) (lf 136904835801273)) (node (node (lf 8117414155484147122316) (lf 1144052852273938499) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115624304824) (lf 828747553654112278) (lf 106115624304824) (lf 106115624304824)) (lf 1925351) (lf 3490079)) (node (node (lf 860217) (lf 112162400469046) (lf 860217) (lf 860217)) (node (lf 128106595131529) (lf 16845946950) (lf 128106595131529) (lf 128106595131529)) (lf 16175161549) (lf 3482023))) (node (node (node (lf 4765048839) (lf 711654507528044572) (lf 4765048839) (lf 4765048839)) (node (lf 9002857884217955877012) (lf 9371720695450234617886) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 134704738771141) (lf 90169885884436) (lf 134704738771141) (lf 134704738771141)) (lf 139104664330421)) (node (node (lf 3422740499) (lf 1116992771199623222) (lf 3422740499) (lf 3422740499)) (node (lf 2056363) (lf 1130511267736879112) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 8560181070686570725444) (lf 8389402717) (lf 8389402717)) (lf 14020088513050675216444)) (node (node (lf 1843393) (lf 94568603549726) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 882796796832153638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638241477) (lf 3375425)) (node (node (lf 11611234469) (lf 116561655005256) (lf 11611234469) (lf 11611234469)) (node (lf 12249052440094493458444) (lf 16846094424) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 1135039063198040236) (lf 3359103))) (node (node (node (lf 1006739467) (lf 1135014318951071772) (lf 1006739467) (lf 1006739467)) (node (lf 135801968320663) (lf 9372062969021915398174) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577519767) (lf 6789149506826970382372) (lf 16577519767) (lf 16577519767)) (lf 17114800375)) (node (node (lf 99516339626117) (lf 1135017070347386952) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 1130494775330652172) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 130855172161606) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 1026919682631049378) (lf 105564659515436) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035937878814244998) (lf 1044936279022436408) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577798375) (lf 3440973)) (node (node (lf 855780147877691534) (lf 139652204838996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12322848423588385046542) (lf 81372987424776) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 140203907735727) (lf 11544059948)))) (node (node (node (node (lf 1335443) (lf 13422362691) (lf 1335443) (lf 1335443)) (node (lf 12148170899) (lf 7822194192156302082076) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 7969885227341442498568) (lf 16174948557) (lf 16174948557)) (lf 16577896691)) (node (node (lf 13758603405) (lf 918841537910636588) (lf 13758603405) (lf 13758603405)) (node (lf 136902151184567) (lf 9372080992216517935150) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930389) (lf 7305793449980110340134) (lf 136904298930389) (lf 136904298930389)) (lf 66528305946681)) (node (node (lf 819742003734659206) (lf 1144030862041055299) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114341567) (lf 1130534357884059662) (lf 17114341567) (lf 17114341567)) (lf 1585320401323098192) (lf 3162391)) (node (node (lf 319497) (lf 100067638165556) (lf 319497) (lf 319497)) (node (lf 57729796874249) (lf 936857582399258694) (lf 57729796874249) (lf 57729796874249)) (lf 136904835899593) (lf 3408225))) (node (node (node (lf 11074183301) (lf 16643981347) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 9298077833243826683932) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972369429) (lf 7305649321597894688782) (lf 48933972369429) (lf 48933972369429)) (lf 136905641320629)) (node (node (lf 11745353871) (lf 1135002771931029550) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 8265096220299510841420) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 7674737348549831868472) (lf 1827019) (lf 1827019)) (lf 9187586568371679461560)) (node (node (lf 10551960982613777399822) (lf 95667980976156) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 747687708499165220) (lf 614467) (lf 614467)) (lf 1990891) (lf 3457325)) (node (node (lf 3154485291) (lf 136351656640566) (lf 3154485291) (lf 3154485291)) (node (lf 8560226109437932765320) (lf 1071971070926241872) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15772262573) (lf 3424633))) (node (node (node (lf 13355786375) (lf 878297595318222876) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508531) (lf 9371756724247253647390) (lf 65424767508531) (lf 65424767508531)) (node (lf 134704470204565) (lf 7305739396888977145876) (lf 134704470204565) (lf 134704470204565)) (lf 9298276040563618382004)) (node (node (lf 12013723795) (lf 918841539252813888) (lf 12013723795) (lf 12013723795)) (node (lf 4362575917) (lf 972862740790706184) (lf 4362575917) (lf 4362575917)) (node (lf 6241820701) (lf 114362363281476) (lf 6241820701) (lf 6241820701)) (lf 14093884496544902529118)) (node (node (lf 352291) (lf 105563719991326) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 936839992360697894) (lf 125908377215173) (lf 125908377215173)) (lf 1876133) (lf 3522881)) (node (node (lf 1433647) (lf 138551887888456) (lf 1433647) (lf 1433647)) (node (lf 13758980237) (lf 1130537662458789992) (lf 13758980237) (lf 13758980237)) (lf 7584211051) (lf 3473791))) (node (node (node (lf 24740957888523) (lf 878297595452440606) (lf 24740957888523) (lf 24740957888523)) (node (lf 9076626847213796245654) (lf 7527172396562072010796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108004269683425430) (lf 7305739405685070168100) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 16712130743)) (node (node (lf 810733704834072708) (lf 1008918473160097859) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091053) (lf 936833944040112140) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 130855843250256) (lf 6510338079) (lf 6510338079)) (lf 3350935)) (node (node (lf 1368103) (lf 123156845821996) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 16845832248) (lf 57729259987013) (lf 57729259987013)) (lf 16040911047) (lf 3457359)) (node (node (lf 1071961176664227982) (lf 139653010145376) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 8560027915313891016712) (lf 5436448841) (lf 5436448841)) (lf 9372026984762366017710) (lf 11678277678)))) (node (node (node (node (lf 872488965) (lf 13691805772) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 9150368772665060474908) (lf 1482805) (lf 1482805)) (node (lf 16175079633) (lf 8560226073697495678984) (lf 16175079633) (lf 16175079633)) (lf 9224480056519836713138)) (node (node (lf 7527046286980775231620) (lf 1116987273641484332) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 136351858475188) (lf 7822284278442500816950) (lf 136351858475188) (lf 136351858475188)) (node (lf 778333) (lf 108862791794726) (lf 778333) (lf 778333)) (lf 13872496542763149099064)) (node (node (lf 1302683) (lf 1135039058432458864) (lf 1302683) (lf 1302683)) (node (lf 12819226783) (lf 828747553519894548) (lf 12819226783) (lf 12819226783)) (lf 15101305041) (lf 3391773)) (node (node (lf 7046750217) (lf 116560312827956) (lf 7046750217) (lf 7046750217)) (node (lf 119311039013063) (lf 1130531063107223622) (lf 119311039013063) (lf 119311039013063)) (lf 1080992019110461640) (lf 3514795))) (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (node (lf 134702591025317) (lf 9298113862040845713436) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610133) (lf 101164599672846) (lf 64327403610133) (lf 64327403610133)) (lf 139104933028069)) (node (node (lf 1171593) (lf 900827139937992756) (lf 1171593) (lf 1171593)) (node (lf 1564851) (lf 9298276037806919712880) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 8560226100085774745656) (lf 2056403) (lf 2056403)) (lf 1040507)) (node (node (lf 1302685) (lf 109961632350236) (lf 1302685) (lf 1302685)) (node (lf 1663171) (lf 1130512369127571492) (lf 1663171) (lf 1663171)) (lf 1990819) (lf 3522869)) (node (node (lf 11745452171) (lf 112163071557696) (lf 11745452171) (lf 11745452171)) (node (lf 630859) (lf 13959651408) (lf 630859) (lf 630859)) (lf 16980517069) (lf 3219847))) (node (node (node (lf 11208417415) (lf 918841536836894748) (lf 11208417415) (lf 11208417415)) (node (lf 65424633258007) (lf 9298077834343338311710) (lf 65424633258007) (lf 65424633258007)) (node (lf 9002984002601856041108) (lf 101165002326036) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2023543)) (node (node (lf 29139004465171) (lf 1135012667535679552) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094074909) (lf 1071941932593037320) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 130855037943876) (lf 15101305045) (lf 15101305045)) (lf 115457101795695841518534718)) (node (node (lf 1400995) (lf 123155906297886) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 1071947981182058534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1892455) (lf 3227973)) (node (node (lf 3154436111) (lf 131955086458956) (lf 3154436111) (lf 3154436111)) (node (lf 8117504253868195217548) (lf 1099009161364930670) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 7584210991) (lf 10469269532))) (node (node (node (lf 42334217674757) (lf 900827138461597726) (lf 42334217674757) (lf 42334217674757)) (node (lf 35737953558581) (lf 8264961095818015064110) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332425) (lf 7305793448880598712356) (lf 53332287332425) (lf 53332287332425)) (lf 17114783975)) (node (node (lf 954862087519248516) (lf 1117004865827602499) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 4362592303) (lf 698140415144149006) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 134154915053656) (lf 1843423) (lf 1843423)) (lf 3514795)) (node (node (lf 127005875364007) (lf 139649520484396) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 1130517868833275972) (lf 44535120453641) (lf 44535120453641)) (lf 15503777959) (lf 3391829)) (node (node (lf 7583686701) (lf 138555109113976) (lf 7583686701) (lf 7583686701)) (node (lf 7583965257) (lf 7674593206973476683784) (lf 7583965257) (lf 7583965257)) (lf 1144045712696983726) (lf 12080930868))))))
set_option maxRecDepth 524288 in
private def p28200 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2379c6f300011bd637a800084a30cf41284dcd82b63732216c6c50859373e2808dce9b3313ec6cc4d81867636026bfc5731afd036e09080da8c3f1b1430f46e18d861b82372c6c30dc91b9e36186e6830f05740c3418582ba06121e2c33f078904be08e812e82eb056c0ba417382b605ca0b7c15b02dd05c60ad8170830705740c1436386760d8a369c6c10da504f608f813c86bf0cec1af435d86760d726b0c05f1ac1378602f8de09c570c746ce4da18d8636826a8c0631aa135c619d8d709c530b1c16082728e1b02b4386875a9c4f0e746b54e2580ae35aa711c0571c4315dc6b54e1f8b4e17326fcc5551bf1347618c8d1c9c3b01546f64e1b80620eb413c4e198a0a360a6b0c15d04de358270bc6ed0ec538560ae826d0afa06126f6c15d1bd9384e3cb877f8f8a1dfa1b3c33506cd0d3e199834e8317017c0ae826f031535260ae826b1a9137b62be8dec9c23139c22e4d8789ea361a707c47f13d51c363de870c9c1b00b40364ddf8a9e377a705c1bf03dd377e2288dde8e8b1f443a282b2809f032c011804e9bd3152c2d3860b0ba10dbe19e8571074e0dba6ebc15d1a91118e33b827688bf117c25684628ecb19dc23b47118eca1ecc38880ac8ed337a43d4404f8ad6013c0aa83351bae1bd43a6876906cd0d8619d83609c1314a42fc4e078ade1672702c4bd096e11c2701c2c703dd38062a685a09bff0ae40f74dfd875e37c238bc7bd0e2d37e619d80351bf137ee2998535003537e61ee835e9bef17d46fac6670a85186e30d82d2831305740c447b18f7a1ec26f9c70500cd37c62a785a09bdf169c2e84ded84da06226f5c5a70bf137a60a282a09bcf182c2b685f89bbf0cec6ef4de58c1617e26f1c71f0e5536ee0e082d28ebb36ec3ae4ddf8072377a6f0c5731af9377e1d583609bb70cd46ed4db1800600442ac844f06c117fe001800d08a203e225ac5370bfd11e619e839d1b6111de23b84b508f1358e0318d629bbb10ac23a4ddb8ace0d9a13cc05300d909de13b82bf04f137662a686ab0b41375e024806f00011cd605687350f661c423d4c0070006045a38dc7a90e35094602e836e849b094415b824c9bab046c35f84f5061e1b6c68581349a93018c6a44a7385b60b5416b8a7288ab19c422a4dd1851637426e9c281051626aa6e8c9a50522266232ec0d101ed195e32e852b0cad373e15e82b50dcd1cde3d787369b9b15740ba4dcb8c2e156432a4dc981e6092a0c5c57d0315371e1898d569b8b1f6c3a5c2b30eb21d2a3a1c7b90e8510b6216861e9b87057c0dd801a9b830cd402783669b7f08541694dbd82ba15e42a14dbb8f7e1c126dcc39706fa2b426dbc1b903dd36d622287c70f031ee43c04db386760eb46d8c03106c118762a186c50c3a131a6d7c3ab0b351f0e2b6859c8df31f0c37c87970a211b2e26e86ca8f6f0b6419446fb8df61eda6d6c2db0d990d36199834c8ec31ef43b04dab896613141ef46cd8d7a1b326d4c3330a8a0e241a64da78c9e1b4a6d2c0d101f1368e1df84cd0799368628483230dcd367e273835107bd367636185050d061b926cdc6e304da07da6ccc11b061602ac09b4d978c9618e42a14d9585ca1b426c9c79d0f3e1d526c8c6c3062e1b9a6c7c1190a2210fc0934d8d8802362e2ed8cf681ff1b0436986170aa6150a07dc0fb000e03fa377c15b005e156c11f81728ddb000437786ec9b131b0c33386e5096a187a6c3c5130dba361668487949b070c843744d818a9e0d726bfc5510b3d35f60ae826b0311115618e86e2889b113422a84c69af708741694d798c921ada6bbc03901f91ba636186e89aeb0cec0ad803b003535ce21584c6962b2c5c58a84c69ae3157401d835e8e671efc3994d6f874235b62b88d6a9a8310f44e7471581a60b4a37bc6f70e2901ce09180728e5335043944d6b867a0dba6b1c33d1ac5356e6ad87289ad317540fa43ef87de345e37e872c8d971af436547779a2e1dda6b3c5a70be93596361818b0af215f43744d638afe0dba6b0c57d0311357e0ae818a81af035c08b4d5d81a2045a3bac7751ab71f443ca4d5981e203ac00d4d57837207d26aac4e708b5354e6a185129aa305742bf818a9a9f10ac230470b8f661c2a6a6c7d10ee91c4e3d487128e7f13841ef47018e021cfa6a5c7bf0eb935262bf81889a8f1c7c3cb46fd8dfa1dda6a2c7950a25350e68987969a831f443e04d3f85da0cba69ec73d0f721c82371c6c30dc534ee3ae87bf0f4d34e631582e10d9d34de2d385ce9a6b1cf43dc87c69a6706e40f845a58ade166a2d1c5a30a4e1692698c5310a6e17d2697c5270a5217d23e7c6ff0f951eae3e787d10f551eb637e87ac9a3f0b8c68f4d2d9a121f0236bc6bf09f2176c36b4d2985be34a2695c15f02c20b4a694c6bd09ba18ac367426585fa0992693c5fd065134963a8871f8f8a1c7a39dc7c50e75348e19f8341098d348606e862108b9347e26e86d09a3b085468dc1b905de0b4a68cc11909ba049a2fecd130ea1099610882648bf717ec29785fc8eaf1c043ab4d178f5e1f5a68ac42b08b9344e3e287c29a1b1afc6864d118e9e343e3e887289a1b13ec08d85db061e1b7409b8d0b8fb21cbe3cf872e9a131f443e747258f9e1f443a746ff8dfe1c92683c4011a0b13cc2894d038232134416c81268a2f046c27b83010269145628b849f0a29) (q (ReplayFast.packedGroup 6 0x3d762b685f49eaf12ec2b6860d0b4e0b0c7ab4f5b8ada183415d82cd03aa155c2ce856d0b4e183415d82cd03aa155c25986a10da61734208859e9eb32e341bc8baa9eab15547aa45378a6e174a7abc6e50be9197601c865c9eab0f646f74f5383622b8a1b3c04706cd3d462d38dbc875305a40ea435f8aaa0ea41ec835e9e873d0c3694f4f8c821b4a6fdc121024637ea7a6c52f0ba53d2e305859e87570eac35785a09e9315cc2d04f47887a276a7a2c06f01093d0e2a686a90b353d06091811f017207b40cb8aec9e7f0b242608ded02de187a79ec0bf03e93cee27b8f049e7302e458a4f378ae6061a79acf3503c6077c5af4f35898a12ec25984c11606078458a4f338242048c0b8815b0a5a006a44bc301065122560908123112a225c00d4f319e5e0ebc562cac5031a068c5634ac5966e065c5624f2f9e5e06940cc8b369e5f2d040c68b5a8f1b13a4179878c82df08fc0b74f2d810204a2795c5ed1ad53ca62d785bb0a8539c61fc84cd010204a47388f129e4f133c69386d09e4b141c33b811308e93c8e2788ef50c663c42790c7430ea53c7e07a864908bd3c76207835507793c6e085811100353c6627a86bf0232134439c4f178856122c22d4f15837e07d2789c4cd079d3c462dc85ad0a853c3e31d864d0a853c3627a8e771b0a1442785c5310a4e196273bc3091ced3c266a385129e0f163c1b483b28137026c09744b7897a12dc23a4f05826e3c0e6ad85109e03335460f837919c937be3068dee9dff0e2c1c48c269dfb335c609839719b93bee27586411de93be635e8eb09def16a41e24ef585f21b4a779c32103ef19bc28286e483e707dc16081f29de317bc7754eb19d621b42777ce2903e13bb62808eeb86421b9a774c57d03093b9e267875881b710cc06d4ee580b6060a771c5dd1dc30c3c27e86dc8e031c0434f4edf8a0a3642118c2dd02ca0a3c1184e9781ba3a5a76ec4d90da1371635f86630422371436d4edb838a08aa76cc0a11ad13b5e2ab816e9dab19c43724ed3899612042864e7789ea39da768cd091d393b3e26c878e9d9b0ac40e2822c9d9718c469a44558bde11521e7c3bf079d1eee32186d28e031c043dd4ec986920d1c37987889d8f16f4762c5b10a853b0e18186da9d3b13e474e4ec18f9a3a0275fc2e10c621b3a044c09101113af60dc832103e93aee27d830f1d393ae62ee86dc8113022400d4eb7842a092a75ac3df1d6715541b04eb18e8e1f2a757c4fd1cf13ab627186d28e9b1d341e54eab877e0f2a3d5c7ab0c113aa61088d349d4f05dc1314d3585c234d43674ea58af20612751c05b03e93a8668486dc9d3f05f405a81ee8f0b1c9c3c24e9d8bb61b7274dc2e709ba1b4274cc42b08e53a5e310824a9d2b0efc1f84e938f961dcc2864e919a2e0fc2747c30f0db63a3668581368eef1ddc1f64e8b8bca1b7269acd35045d3a263e98d130eb13a1e36e877707e13a1626a8e838c521b3a740c6290d9539fe69686ce9cfb1d1c3ec4e7b862607d273cc3091cef198c36d4e7584221d12739c0b703e939c63b887228e9b1d343e54e6f878a131a736c1010cbe09d2735c02f02e139a606a801a9abf016c6af4e67864614243724e218a021b9202ec05d1c41363e2218d8e8ef71bf43bd47a380b61e8a732c06108e9398e01981709cb3157472c4e57806e395a730c033019135f602f8d7c9cbf00dc2ad824502e539761fc89f09cb7157401d83628a5314dc29486589cb300ec1b0446788ce11942634e578aa2152611e8172869b15241a64e55842a09d2729c5710d5e0e8c2d04e518afe061a727c6eb0e0e0212726c215063209d2725c4ab08e93926017806c9c8f01540364e458aa205c2721c189030e05cc68e81709c8315740b94e3f8aba05c21b7c05706dd357e0f685791abd1e8e0f687a29c7b18cc2a14e3b86220cba71cc5110e721e5a71bc57d030d38d610e842c9c6707042a14e318aa61aea717c45706c538b632484589ba3142c0a84daf9a5e1f0a6d4c56d0a96182c2ce4da78a9616726d1c31d05a5366e3a4871c9b2b03b406d47b9804a1ee26c7c547069d359615a827a9a7315bc35285a08f4b1e9463c819918dd347e2738c7788b630e625e83de986b01bc3764b3f8a1204f23e8c3c300e51f1659e8b3f098d1efe35484608f7b30d41f28c768f730f246d446178d76185c35c47b38aaa0d7a043c08700351ebe1f283e318711e960d7819518e51e8e2bc81868e271c4c000479f89a2363a3cec31d1b351e4e0ae8d648f230c9c6e8478f8d7a36523c6c6c11b4d0d2e1fc8da282cf153c6d741278232049a09bc11b026d054e0a9816682530464094426586660d2a0bdc27f04c904d608d81348267046c099415582aa05ea36cc6bf0db11b7e35f86de8db71afc36d478b8d7a347a3acc6bd1a711b3e35e86ce8da31af436846dd8d7e1b72398c7590e611c9e3ac87268e8f1e7c3a347738f3e1e723a6c79f0ee51bd63a686f48de71e4c37947678f261d9a3b8c7af0ee11cf63dc873c8e731f1439c46f18f8a1bc23b6c7c50ed91d263e887488e831f443a047798f661de2109c7bf04251c263df87088dd71ef437545258f4a14923c4c7a30a4912a63c884a88ef71e3425447498f1212a23a3c78f09511ce63c584a888531dec21442b38e920aca378c7470565084e39c821280031bc400046eb8dd6) (ReplayFast.packedGroup 6 0xbc0ea8b41039625ca228cb1107ca2e721d1c5790b4e12ec16183a2830f01140b785790b4e12ec1618189030e2be41d1c60b1bde36a20c3c04502de1e8c573804302ba04840918187005e006c19e83e515e5061e0d28aea82df1144021804502ba0484091816f1766061c19e801b005e0e860d28c88830f05bc5db8043172a0fac05f8b0c82df010c02282cd058605bc0178dfb030d05be021804508a20e8426284b302ba1c5c1ef82cd057607541d1816f0afe1c0e0358d6a82df131425983df0e0605bc1e4806b14ee0dcc1c48b9c82df05bc5bd43a38242048c00d852d0a7218442e843a183861c141d183a08e0b00bc79943a38976130438283a30afe1d740e58b41035e2cec6a48ded1ad60e9423a475d95d6069457c470586ca1c0c0e583e3168511460218045059a0b0c2b981879e7a061a1d0caf703963222022c3a100890e8e26284bb0966130457981cb0f8901161668045058607bc1d18f351e5e113e2d38de68747113c16182cd03de0e8c15d804503aa010c08e84510a6a223c42a81cb01022cf44578e271b5511461d1804500861c5c38283711e5e131425d84b3098235b422847178242048c19d803100351c1622782cd07460aec02281d50086131425d84b309820f7c7978705074e11462288b528e0b3cbc26284bb096613046b68f6308a306343e2444f808a2bb40c68aea87472ef41d083a305860b341d081ef098a1c5c15d804503aa2ef402184b3089e11441ef870507921ebc3ae81cb00d629da3d7c7af1129114616182cd03de113c0908123006237ec00d853b08a23cd46f28f2e8f5f072c3aec3e51601114679888ac889f048409183730e0a00c46fd801b0a76113c6f28f35111e072c3d7444f85760b241b8837d06f63acc5a08bc3089e11440e58bd51646093c11488908e2f0e8415d82cd008a075426284b306760f7c5de82c303de0e8c38b8f351bd23cba022cbbd008613141668121058612cc091815b1aea00bc1ef8dfb003601141d081ef07461c5c79a8deb0c161d741f28b028ebb077c0cc8b108e2f22c41e4870587ca2c1a1d1c3e515cd0e8605f8042808b0cf40218af316f60f2405f833d16a60b3416181ef1612077c458404387422ef457180431ea60e841d1875d0e0a1c5c1e48af3008a1c0a38bcb7b07c60f945c48b070b4e182c2b685f903da065c5a7470580862b8c1d083c71ea60e8c3ae84c5059a048415d84bb096613040918d7503aa37a438283e303462d0a381c70315e5010e57183a3098a048425d84b30982048c021837f07162dec6ba870583461f12021c3a11ea60e8c3ae854b0242048c0218af3032e068c0d68aed15d62bc46ba80670c161c0e1f18afc808b0f947a08ae68087068c1d08f5307461d7426282cd057612ec25984c1008607543e2854b07c62d0c2d3860b1bd2173c6d580451589010e1d08f5307461d74021801f032e06b45a98b690ae606246f08e5704a62cc438b8b20808f2e243818b0680870e840218f5307461d740d680468e071e8c5a74047808e1c0c25d82c307c60f9438285a70ada36a435286e50c1617d2382c4c5059a12ec16184b30982048c08f81f11e711c0e09181211aea007c2a585730312378403382530c160f8c4738717166905be1f18b8880cf15cc6bf859d0d5e0ed2023c047003e065c5a58df30e123d1458287a307c62dca021c01f07423d4c1d1875d0a96131409084b30246070c0e580430e0a1c0c6a58761035a019c6ba83df1bd2048c0908d751e6600dc54e83e316d22dec590816f1b1e2e9254ecb8911ce2dcc6c7816f17bd019e26284bb096613043e28b3b008e2b146f68ddb1689011619d856d02420aec259812302ba36f400d83551eca166a021c3a11ea60e8c3ae8067008e01140218b5316623784517c1ad16d1019e00f806691cf2d0c5b98e57164d1d762628121023a12cc0918af915b62ecc5ce801f06fe0cd40238ac30eba072c5a0815b1aea0f7c1db8b85145e239c4748077003600dc5918df31a961bb407082648ebb2be456d8bb3173a2b0c023837f003e1314090811d0966048c0d18b4102b635d41ef83b7170a28bc53b88e9003600dc0b48b23153a0394033875d04c92b0e090812307922e146ba8ac183462d0238bc0430196019c3818717020d0e8e7a983a317b52a1e319861e8747152c54384bb09820e8c6a48e531bda11d21d1c3a11ada0e8c15d82c3065e12cc25d8523023a047c0a84a8796b22b1c1d08ad315823d842b8854b067a13141668121058612cc2608123032a2b14565815b1aea395c72983df159a2b0c22d8ad7079210f47a381f115be07845434f478a960b2426085a71b52150c35586a50c3d2d667b0854b0742131409084b30982048c0cb81ad158a2bb45ab8b4b1aea395c72983df169e116c58e8b5907923d1a7b2c6330da53d8e5ab8b4f166e0f240e58a769ec33d4c56d819716b50e867a983a117b51a860d68b6e87432b8c06086a1074215cc2b88f5e8743030416686a1058607d4307854b0742061c7afc1971eb72d7c5a983eb16050e861d0859e9eaf1aac2ce4f3f865e0542350c5a70c1a3d5c3508f3e9bdf3b542fa46a18a9637bc2e7856d057612ec16184b30bea10442cd86d30d421b9279fcf571ea62b6c2d38197034606b45ad8b4116de05742bc85571e663cfc00585429eaf3d4c5ed8f5b1ead))) (q (q (ReplayFast.packedGroup 6 0x191c1244d418f821f345b1cac1165d0ac604e8b6283cb0ac40f282629a77344c3684d398242085c68d4d1189ba0b9c6888126813703bc04d4d118f9e1b2a5efc45d17ab18843674bd181d203bc00d4bc393e60a1c4d94bb385e237225d2c2ff060229420c5c18b0f26016c1ed4ba18a4e38225cecd5f0f26017c09e4b95836a0b4a166c2c705720b345ac4b898432187a5c2c24904962dee01b817096e7086431b8d8896df19bc70c4b6d842e006a5b4c6470d652d9e1778d1b1a5608642a14b6389de04ba5afc621049d2cce3408b3296b707c45a781f496b334ac71982d296af083c163826302ee07e25a9c30105fa29625a7c05b03112d2e2cc8610968f08641694b4586760cf41d94b4385a634ac0de8542968300d41b14b3f80aa060a119c23305a52cf628483230dd12cee079812e966b17cc2a14b338cf6150a598c2fd1a4d2cbe3ab8328965b0c0409b4b2786360b4a591c2ef01e602740974b218a862c7c0bf8272963f19ac33a8542962b17a42f6854296231afc6c34b0d871e3502584c2db1e4d2c1e1718e70960b0b747664b03861a3ae2382c3f50e092c062b98f5695ff0fe478943ab8a9e0eaa57ec4fd1d1d10a619c8428842705641094adf85c62b7a566c4fd15991d76173875c869b00a41a64af989aa3afa013c0271b1d01360268dda859315641644af7807638fa579c4f11de92bc601d8dcc95d70c3c6878d0915d52bb675d8d851a0d2bae27e8acd026a197c080847495cf1334203851295bf136c7964adb89b60ca46928f2c95af35c46fc81d495a7078c7704acd861e1b6a565c2e709ba1c7c68981271d2e1b2a563c66b0cea3ca2562c501063a1b92561c4e10826148a560c4fd1a1e342409a825d0db52a7627a851094ef192422e4a2f85de047404a8d1d096204ba473c5ef1b41011e0378023008d22c627b86bf0a26361c3ca85d51a1e371c0508136915f1444456cd850db51f161df84d309511ebe6c985128ef30b6c742475d89ba04a2351c3210bde1b8a350c4fb0dca1b8417d85d51d2204da260c66d1be9102e19185091b421b942f58df487b70c8c59f43d587aa0f6c26343a38aa63d42164c0391c5d061e2b786a30b4106162d385770be9016602c80b882df0fac5ca4123817a010a031cd530da101161738d071a861b4201fc3d91ae10086091804507460614027804300c6048c02281850aae013c021800302e2070c0b78173047e08f41d1805b007e06c45918af9162200840378b9d0aae0aec25983eb07ca2f445d985a70c1a1b4c2e683c707b202147ac87091be506160d88ac0808b0114571416f83621a82091c54b0816056c0278043002206142b781230b4e182c6fb8da882470114571812302de06b45b9416f808a102c0278ae30246010c0c38063145e016c1f581ad1609048e0c2854b0816013c021804515c605bc4568d3902461d74307836b0f8906160c280450816013c571804300be018402c818702de3d7a0c2c04515c606142b987ae830b102c0278043000639142a5817300220114571815b059213043bc88af02de08fc30f85430b62167414a87af059a0b0c02d81f5030922be2a5840b009e010c001817300220114571815b059a0b0c16484c104ea22bc0c3805b030a07d42d385430c6e187a457c2c30976152c15d811d0966047c2ce860f0a463cfa3bcc40b009e010c0018e450a9605cc008804515c60b0c164877904ea1ebc008854b059a0b0c16484c100b606140fa85a71b5236f4354861e8ef3056c2a582c9098208fc357861f1d8a1672027c033009d102e0228ae303462d1a091c2cd058638547518dec809f155c0e98170808b013c0298044809f22c402788af0816239c06383b11c1a014402b812314ee2db458283e516d1013e458854b081612ec260877911ce031c1d8806d00a2015402b81230186013c6d9848d08f615bc6fe404f94ee2c7c5b68b0516962da45788b6706e6013c5974a77832a3d6a473c4bb0982030c021805708e522c6458840b16de22bc0ca8b5a9163102c45781af03322d2a457c0550089102e205804500a2015402b8053165a2bfc5988199166605bc1f58b34915b1a94703440b88161de6001802b0085102e205810109761304022805500ae3cbc2a588ad07621de2022c0c701860112205c0c70aae05c40e980430aae102c03488ae8817010c02b805500a2102a457c4c10086015c08084bb0ef122b626084bb020211ca44ac4fd026d22462c58d3b0f71223e25d885585861b9a3e2c19716ae0f8c5a947af832e2d8a3bccd3908f51d760cb8b5e8e2f3664389cd1106511c1626283e707ca2e82381c0631ca1131626284bb096613045868b1507c62c22205c70308162d4c0cc8b9c8e072c440cc8b028817102c1f28bb2881706641f28b568747065c0d88b5a830f065c0d68b4a82df003c008856d1e8d048e2a5856d1e95011e38980e6808701140638042808b2ef4021804502ba1c5c1d18123008e0df41c48b7a808f048c022816f0baa010c0ae871702ee061c5bd83e5008d061e02281230746181c0b78579030e0aec08e84bb0586130408f83c90f721d7c3bc840b0a1605441978ded08a335f423d4123808a010c0ae816f0af20484091833d0e06006a1d1c045098a12cc021815d0e2e0f7c0b7857903120e8c3d18187059a048415d8123170a0f24228833d0036) (ReplayFast.packedGroup 6 0x297a5b6cd2b16da0b4a80ec7730a25406e29885270ca540664b1848112b9405e3bc82db1a4d405627b83012027144c6ad8136a0231c4c09b500f938212044e34f0589ee0c047824d758ee61452322cd091a1e06e418c8d748c6b18d43224f6f86463dba76dc11901ca3b6c7d9500d8aa61742805c05f08e540262748d970da5401e3178d3ca00b34b4368422f8c4208ba801c2d304ce07ba800c54b1a6d19562ad86549fff13ac22d4f718646047436182f91ee13ff619181f68f8715443e14ffb8a0a1b9a7b7c11f0d8634ac7b74ff98a0a3baa506c119023628327fbc4e908b13fd62a9865a85630bd41584ff3825e397c0ea4ff18a0e37727dcc3191f713fbe1768f4e9fdb084469e4feb85da3a9a7f4c03703a93f9e16d86d09fc719a47f14fe58cd210c42384fe38ce63ca2115c73b045518762bd861c95470c1c1878aa29fc306dc16e86f09fbf18ac3664fdd85c21b3a25ac531096908be06e822e9e9f0c447a7426384220bf47d78f2104c53d9617b8f649fb70bdc1694e758aae173269ec2df1a7a3eca5cec3230d86047c6958b9c9c7b19bc71e4b9d8b6a2e72182c3051ce93ede1898fb6845703741154fd9843a09ca7ebc211045937361818dcc9fab1f6c36e4fd39a1e34246ba4fc785aa37ca68ccd190d9603747e34fd18e3e3eca7e7c2e11db93f367d987cf15f11f6e17387d30fb63f2e7d18b2e9e9f0a5c1974ea789d23d3a69ec0e51a792e565ca87449c7b12346ee41e583ca1f026f9c3031b8b0a3419447d584c22b323a1c66306120a0c108811b09fa2b3457e8dc50faa02840da87431d4e07ba316c31d1be5189627686d30b66171471e45258c4a18b42924fc98ae2150a79fc31b1e7d3f1e3108f569f470b9c7d14edb8e3a1c843a2873d1db53f1606f80e30de93f0e31086b29f83155c0b94fbf84360b4a7dec21d1f7718d42164173805e05ca7dccd0f1a12361c1638d749f6f06e47d687d30e5635d27dacf85097a367a7d9c2df09ae03940934ecb89ba03947654fb18ea23ebe17e83289f5b0b9c26e8d3a9aeb0c3c6ba4fab8f821d62744c4dd1d123aba7d4c3091d393e9e38f81269c8300ec7204fa58e421cf41154fa38e3e344c68c8227844e1b2a7d0c1b50e8934f669e822e8c8b19142a14f9f89ba0b9c738875c9f3b0d0419d84589eb33d643a74f9b86063a7259ac5f116693e662d385790be93e5e00180f89f2b092c01b82489f27043c38e4f9189fa0c3c09a4ac1861e2b0244ac30f112935561ad80f51aa93e067c0802f048d2f0e5e189c29bef37dc4e14d69836a35a27c7c369077502360df808d0fa13e362ea81f29f170ca43928e789f13175405081f29f0f122c2158f8586a235527c1c5530b9d05b6077816d049937366e686dc9ed30bc459d80f31ed13a36770830f09fa3a327c0c2471ece05c27bfc5570b9d3df610a86470c6e2c826ddc6c71b753d061898f409ef710ac24584e706a21162760c54b0b3a14bc2e7410f9a123b0435f83070236343c684889504be02843a281b503e90426087810900353de67ba805f03dd3dde2738f5684bf0c2427e8acd04be04d25a3c6c5168d3dd60fa81ef0af206227b9c2f30f7535ce2738d729ee334ac278811d173a169c6d04f6f89da16cc5ce409b89de0bc404d4f6d8856118422e848b1bf13dae21984c69bfb0c6c6fe4f638c9213ac7b14f699ece398c1234d8789fa0c3c6878d091b0d3b5618e8ed49ecf091c2ad824a964f08545934f6381e63d5a7b0cd3b0e553d7e124855717093d6e3ec86de9eb334245664271822609c20f2c3051a121d040f287449eaf123468a4f538a0e04f27a5c5fd0d953d1e1748ed89e830ba41974f3f8a0e044c09e4f3d82021a0c72a4f398afa1a1a79ac6ff0fb139c63938e7083532fec5f881a918013cce25f84b108b53cc62848d229caf15b472b4f2f9a4a0ca2743c4f91d0d3cb6028805503dd2e763608e671b4214242ba8b9c9bdf37bc4e14f2786c6396c01a81d49e270c4c1974ef58a6614e42fa4e3385de05a47194ed9862e0cba768c00b003203e2766c5730b393b160d681b1032e3242760c5d51dc13afe1738d189d7310c433486371711363e18784fd1b1e3b82751cc27034a2fe274bc3091da13a3e1bb8c149c130c3c7044e8b980606646134271842a09c25afc2e716bd38fe03a8e3e9abf0b9c26e8d5e9ce31f343674e6d80a6045a72bc56f0dd137ee6fd8c02964713ac59147c38b3a1f0c2b786e29ca703741234e5185ce34643938ec0846f08dc1694e45992a300c0d38c749c7f1bfc3ae4e3380560752704c1b903de34cc05085d51c122252717c1f503de15e4713c055031138266858ee096cf0c845b34e07887632d26fec677022609d259dc4eb1675060e7748d510306017c23b4dfb97f2064c6134de9842a354c68e86c51bd12d7e68c86cb01ba2d7a6fbc2851365062e2848323031537d616d86ce9be71a0c3744def852227ca6f6c64315e51b6632f8acc83cb079436c4de9842a347418c86c71641379e6eb81f296cf17cc2f88b66881736842f3840a9bcb161434f4b9d9a4603fa0c5c18b173a2cf26edc4f91d15373659787da9b93358c23b4dab9bae11da6d4c36b08ed363e68581349b0f2b3473681349aff05fc6994d41860635026bacee11db222526afc6d10f9e1d720dec6c7037a0b4a6a9c2ef02d6)) (q (ReplayFast.packedGroup 6 0x9c5ee85630a8a2242013c55717322c645b2819716ca066456e8689007e06640ca8b710dde15245eb836d164a009c5ec4b198f460f9458c4b9987c62f825c1c6c70d8239d25a6c18717812d162cc8b448773031c1dc4187830e2d345ee460f8ab6183a5bfc23f1e66196a5a6c0c703622b9256cc199035e2d32013cb8715aa2d740138dc10eb52b5636286c30afa09b43434549806e15223dfc18916c90db65ee868b17cd061e2a8818708220db2307c6c50d82397c7998652830f061c3078573032e2d92307c551007e1b1c362815b1032150a0c3c0c715c900fe1b88187007e35c45c1436d8d8e1b0430785cc807f061c1b68371007e396483b435f898612c402783de807f061c1b690770f7e0d7c0c3836d06e2377c01f8ad515a22e641ca8b9a8f7f0d7c1b887bf0b46013c5bf4ad597622b541bd8ad897630dfc1c18bb097070db483b4b7f898612c42e18af70c1e0f7a3dfc35f030e0db425884bf159e39043df9072959f0af425882cb097e192422e86af04950d7e567818706da41ac56e8b9f07060dfc83c835f17692b3e1b6818716fe2e0c568838106ee2b641af8ace97070db40c38b7f07220e141cc907e96ff36e456a83851731061e5c1805106da031c00886c70d8a056c8459071030e2e645858b9f0aa2150c2b6908e830f2e0c1b680c7211641c45bf805300220dc436386c5097212fc0ad8e490aa2150c293818708f5422e0638b8306da0dc457b8d71058a0b3c028805503de1b0c2e185fb211642465cc8b0b211f0f9c5d1508b858a0b3c0f786c30bf6422c5878b1787c62c5a845c6c30bf60fac1f28bb89c932e1c1b98bb497070dc47244b7f96fe2e0c5cd837317612e0e1c3837517312dfe5be8b7f06f62e0a1b6c37106da421c845436d86da42140d88b87211b42140ad855d207e420a845c15b06da2b3c2ae9081a07e2b24842819915b90db619e86c70d8a056c2ab854306da42041c8815b0aae40fc1b88e49211306645645081a10a420456e8371210f015c724508582b615447e45081871e0dc45e2846b2102375c841c19716b9420623482c50596358c13d507f97360d7c5be507d8aae40fe36386c5067a40fa828c4cf20a12e9e5d3868b17510d7e01d835e8cab1b14360823f0d5a195283dc9d5135a0a1c4de4fc98d8e1b1419e8fc8a0f32f141c28ad8a0ef2ebc83acb9106f22b92839d07315b22e6c1bc8b82a0e741cc567838316f941ce1ba838f15a141c6838837d07122df2838cb9906ee2dfa837c0c7178141b636386c502b60cec2ae85428ecf1d9c2b5506b973e2e1c1bc8adca0d30a647895067880e3e7261cc4e7187211827adc4fd061a36642f2872f1eb5413e18184cf209d41962ee8b10a0c70b947ce4b678d862d9a830c4f7099e404a3ddc2f309c61eea82fc7510eaa417638f8d130ee61e7e3cf86caa0b70a1c7d74d1b85de346c0de85f89c8b014c706419ba0b6417460d418f9c8a066c0c78bf8a0b341646738cd1070e33aa82eccd1071e33aa82dd05b184a0de466d505b86ea0e0c6095059a0b2336c1b98cf2a0b30d941bd90589b831d842b5c56b1b81416666b837519cd35be02b8d6e9c0f3eb43e94cc9998a381c664503789ea40dc761505789be1162257c4bd095e116282ac9e913e211fc4e948ad89ea22b2829c4e708b13e5e0068f969a2b137c2448d149bc73afc6f18134a0a313d416d83030a261e543cb87a11a12344c3ab8ec30d9e0ca432f862104fa1ada827c2db153a22bc3cb87a11a261d5c6fa868f065141363d6879a9b8b0b546e24f3781563a426edc2df024d016e02d8f3696030c346ed454d8a9a2c02458c30f11613be616d8ef89f3b133c0314f2f937a11fc4e04f1f85b23cba650c1a5031a3282750c30d10ed39a627a8ea10a2138b63248f9d1e3e38b4734845e95030c0c17f82fd1501303660683891845383e2428e0ea0970b94367504985c604a2823cd411d9d34ee16d8d3a9e5f3cbc09440358a9e00d2822c86310de18a443545598ab20d8a821c7cf1d9d1ede18087b6a0831e5c28942398472144a81fc57f0a8540f61878b109683280424289d887bb0f745a0503b9ac211c281cc2e3024d40de80e87d8915b22b42894ea19d421e5281ac4f51d85035606a80f897ff06340d18bfea0670edc19d83530a8538de1818b1099a7016c71b4b3b85e22cea10bc42f042d2c9e1c88cd295b7047c593436185c62b6a01ac03506c140c626784cb122940be2ab85d29dcb040423b4e379dca38dc72a4ec58a9e0d82554c4cf09962aa250cc2d905ae2862519c4d1099a132c5194c05899a132c47a48af89ea22ba5fdcec5180a06640d78bfa980b3b146008195180914de29585369b2b024c00d4217842e3652816c5571cd53d362938f4c9e0713dc7818132a0570b1c15c8f80a05308fc2304a37899e13442668a36a04f2bdc22d824508b12d0e1778b42947f133c26884cb147d409615a86e8a0471c7c56f4ce399c633c41c28c1c9b4715541ae4b418aaa2d0263cc2bf056a093a639c02d049d2fde16c82d705b6286a11ccd5b026908ce27b8f03026906ce2408942835308e411941a78d8608546d1419f834e06cc0cf8193035606a20d9c1a7036606740d4419f97e6067c63741a797ee31cc0c781a7035131ce648819118092fde63c8c7303362fda810c2c70572093a80fc4cf099a) (ReplayFast.packedGroup 6 0x21625aec51f124611e40a5886696ab2d4429685390b9e0cec270833f01320f7a5a8c5390a5a10542e6451b964a146a5a6c33b067a2c641dc83b2964b03140214b198a3e206258bc8ef069e216a589c65b0d752c2e0d2818d19492bee1a788e095d30c4c6db451f8a3e2ba257ac4e315df13fc2914ae986760cf482c451f818e147a570cd750f952b76709844695b3141426346558c820cec1a08ff6887710ec413451f86760cf40cd451b867e0d0428d423989ee0c1c11c434f8caa0d3c261c4c3067a0cfc1a0851f0b56146428e837317562ebc263451f89860cf456c851f17960dd45d54ad989860cf45e78375175d147e19e833f06760d0482c851b8a3e146c26344c3867a0cec26183f520b22b4619d85190a3a2e445c68d22921b0e44747434f8caa0dc4008800b00da243432a834f18420cf4568837318352b4619d8c12869f243432a833d067620b47d68797069e14541c5837f19a10d3e1c7834e959f11f4288461d8c3a3afa486c90d10592b268218ade921b0fd447a48f985d241a23a6c4dd0e9a3a6a32ac89108f220b22a2c4390e9111e623c85450b57148428c851d177a2f04691454588f2206420d8cf30b5619542a288268b57206447c84950b5523e6448882c91eb13743af8d0491231d7c23c84dd1a09195623c833b0caa335a3dcc75f0a25195640c86c90a7214b420e84110b99183e24088268987183c28f84c28c1f0cec66b45638ee20f2a23cc8190ac611e43078655093620b232ac655104e11e4307849510591956364852d0a7a10d4329883d067618a4670460f87f23eb44484563903211e432a83f50c1e1ee42b184dd0ebe11f455047b988f20fd424a87b911e9158e48688f909ce158a307c6551032183c448c797112211e423e84dd105a2a86279851091230fd43dc881e88f30fd423c87b91122195440f489187ea0cf419d83b519a202fc1f28c428f9f0c0c194447988f220b23dcc4e10ac51e9e41a83fb103d11e627984790ebf3eb43cb468b904e120441e447987ea1a2c41384790e170fe440f469587f2100447e469187f22402345c4dd0a220fd419d833d0766120441e84010b3220d232ac3c91abd18763e78e9a8c1f1c7c6898ebf08861b2a2d5c33b0682137c2d5845b0c07188406e8d108b570cec1a090568b1714742bdc6c30a02348a2b1c33f06760f7c2b0c0751abd151621d843d1a21130e19d8b8d1722146c6914479867e0cec1a084e708b20f7c31080751f3d0d3e19e833b072a0e0c66542c98b4e16ac0fa418780aa383205dc3dd059204ba028c2e5099e1b4201fc1a1197d00ee014834e804f2d340138af70076130c01f83ad1ae201b402880570b8602ec027403f804e41b40c3857d0aea15ec01f84c3017e0d7c2b14187804e00fc0c3906d097212fc56c857f08e10ebe17382c59a4e3a6a0c3c2c50986009c2ae84b1097e1bbc0c3439d852a35e2162c4c3004e41b42ae84b9097e11e46d982c50afa11c2162c027007e0b142ae84c308f206642a28b54858b009c2ae84c31b6611e483684b9097e15d4238403f8986009c2ae8af7067612c425f839d007e0ebc1d68bc50b161bbc2a48bd708ba2c9472d843f0b86158416280bf01750b165ae82cf058a07c45e9860503c22a322b0cb9f0d8e1b142b0458b8986009c01f83af073a2e7c2ae833b0d8e1b145b8819516ba15866de8560807f130c1ce802720da2bdc01d803f058a0b2c6b8858b0c062e7c5b585c30ada15bc2b98ba3175209cc5aa860504b62a82301c06d00a2170c05d835e8b17009c72c8d7109860e74720855d15ee00ec2a4806d00a2170c05d858b173e2c4c1f58bd28b172b3c2d1439d804e0e7484344c3804e130c2c58603211a009c8368b9f0ae6065c5aa46038362162e01384c30aba056c8408ad08ac30f8c5e944c38d8e009c19d86c50aba130c6de8b988987009c83684c30ac2162c2b690828b17065c2a2456195ba15b41f18ae08a8b0f8c5b044c3836242221afc3e5162d061e2a4845c809f2f841f18bae804f2bbc842833d004e2b241fa835f0d8a056c0d8819716ba2e0c4488186804f009c0279085175d013e01384c315a2009c5cf802716fa151456483f506be00fc0278b83030e2bd430081c3004a0f243dc875f1a961c2c3d38f451616158c3d18ba30ac2162c0d78b6b0caa38745d3456383322d52261c15b15f6130c2ab903f2111130e261833d0d8e1b140ad8557207e150c2bb819916c1130e0ad84c30aae40fc0cc8b50898700fc2b08ac90c06151458c84c30b161e9c6a587b902b6013c2ab903f0ac5130e19e8ac907ea0d7c362815b0d12183c26186950d222f8c5c18ae9030d130e19e86c709860b4425c84b102b62f1c2ab868b0c3a2f2258cc057005e2c6257dc33d15920fd41af86c7059e1b14162815b170e013c2ab8afb207e150c1e48b5d0aee2f4c0f881e113112c661d2806c8cab1b14360855b1cbe1952564cac917812bbe0138bae9593009c5d7815b210a2b242ab903f16ba065c0638adc9593056c83e81990362031c5644ae98af63b1a448c57f1d8d195632a8b7e830f1b1c360902e804f2d340c3835f1732009c2a886c70d82182c2e64027830e0d7c0138b8281771b1c16782c50d8617d42fd857903dd009e5cc8027009e2bec1f28ae90f46158c0cc81b101762b222b1c19915dd009e5c88601007e)))) (q (q (q (ReplayFast.packedGroup 6 0x14cc29680110016010c72181d4964b00445924be98b56183a5f1ceff1df92f1e29c852d0ba12f167348ee1060621ea477cbc50d822e62307cb8d178e147c5f1860f0822216a307cbe3178e147c1a7860f082223ba307c43d105a183c77a4be38a7214b42e68ef5087a20b45c6860f0fc924c6498834f10e52e3629c8533171a17d25ecc4f509ee22325c6c6c30a7214b42828b8d0ace17325e3c5330a5a0cf419d8ef5169a2c642ce83b2923713b42e7478589de246a307c4d1169a02e441e88350f0a1fac27b8bd910260c5c1768bc70a261e6437d8be3095613a4372860f0cbe0cbc13e8be58b0e1a725f1c6c317c300845d14bc781722f1a5ecc0b9041a20d23c2cb4d107a02e441a84d10d8614e4299811f0f0a13b4274881f104e101c2fc84f31da605143cb87a110261c7c3ab82d91f66416c0948441100634744054bd785b63b725e9c31d03ed2f2e19f833b012e13bc1ef83f51f392f2640990150fd52f1e20088348a370ba428d4bc589922dc408e8d229173215c1a788b890c713442658862976b0cf419d8bb51e020ddc5ddc38518152ed619e833b1996243467240b9969a02e223cc07515fd02e623c80b90a0a159a443c1cb0fe502e623c8af5103e2e645da86c308f204745d184ab09e63bc423c83f90172144c6ad8886976b04fc23c4b6b86e22daa463c321118d2ec627983f91757144c5becd3b0f2d02e627583f909e602e428987971a2621143bc882692570c0445acd930651224e81187969123133c437486b87f2144a3c2c11f0f0911e623c836c8d2321ac1a7892a88f302e4193850b02a2047c3c284e91da216fc448841d09920cec348886b10be218c27983bf0c1e0fe42888c67177e2eec23c8cd68d2313a426488930e3e1e5c348860f15411a463488d04912702e416c84c90252207c040883d01720b64274860f07f214543d087571c56170482d889291232064285851f08a21272306c1450fd502e64098edf0c1a204c05c81450b7e14146c88ef10baa2df43f54887910e366445a40b99026051440981491706004400a8edf0bde02e44484ba985d20a6476c4ba7862e07da01fc1a5007d2e8e2828d229123204c0a48891069a215c0558c4697072e0c4284b9f8dfa1e6c28748e1899e133447085bf11ad2e6e15c8ed89733133c2668904971b04742778d22912322444098b8782921f92448c70b0b7e0ff4448884497070d3c4454b7f85263d1a5bec4f7103e1fec6cc83bf01560fe47484b7189a2133442f47858d863cc2224cfb30f0a11225b5c49d0a3d2d360fb8323067a006400883411c561414337811708f52cbe146862b05b61d6469a87cd05562cba57ac33f067613bc20b891b812e0f7a1e7c3fb079d245604b8b3a918f17bc0fa48bf8bfa225a3dfc4ef012e04ba3dac33b06823ffa3b3c4f1018a1d8e17c812e8ec313c4062812e8eb70a4c71d473389da3dca357c64305e6092a313c33b0682193c27484608ad713a422d45678d8204742788d228a8f349409344518fca13a41a64441903e02043f94133814204ca21dc30d1cd100a60148d2305761b4c08e836d8fca0d361a7884482a7130c24a8b16807724541a78862805300ec21a801900160cec5c88443165203f421d80110052124c3574029857a009c165803b086a0064005833b1722110c59480fd04922bd421d8547067a2ebc360853300220d04228837106da24ac313844108f62fa42b380290ec615ac3df402986762e440138b4900521b0429c852d1a961ccc1a68153078e070c2e945678ace094c135866516ca1d9c3da4441804e2d2456a818d16c90db624782bd004e0b2c21a801900160cec5c88443165203f4124844108fa1b0436185330a7a18a448d893106da197c343829311c20c0c457436d857a009c165824916920cf41a0847b17d20db46f083b116ca064457244518d822dac477862911d900ee21d833b1722151c01382bd05962d3445f8af5118e09245b5833b1722009c5a4833d175e14cc1a0803b0eb61d842b58b6515aa114245fcb4d06760d0423088bf01e6122c3608b17067a2ebc19d8011001601b483a48bf96e2122c5b588be96e3122c3608b6b11de18ac4764b4d969a126440c8b6b867a2ebc19d8b9106e641bc83a46af804e2d2415e82cb04921abc7068bdd03562b925a6c02716920af4165853300222bd44638249052a1abc5ee818903262d9257ac02716920064005821f045203f4594443b86762e441a0845908762f3a263c33f06822f945f384c695df040432f8476914b1004433454581860ed228dc299065d12ce6c2850c88f315143ca443d829610f40a78812887b2c6428d84190966140429184df1da22d845a685990a3e10f423c884489670c9c58c833b0a362d342cc852d0a7a2bd4452830315de12c425984e309be13843298ed1087a0d3c4958915120a0a4466483610542228468e82a2887b14f42968653067641144318ce119fe10f46354aef8a362c6420c8aee914b21cc1a789310b82081c4524af59632146c20c8af516d6080442b4b6b869e080445c451b80220cfc1a0851b0d82138c5b584ff098d2dae25d8b250a452d862718b518a02148a28dcb510d86004428d8b510a02148c2708b5d8a7214b42e64b55823a13942bd4b5196ba2d5428f8b510a7214cc2fa8b61120a24c41fd8d8a96c311e40a7814b041a) (ReplayFast.packedGroup 6 0xd361a6803b029e20b434a81490b96100459248538bb63a52401c4d10dc51836188860c8f4b13d45814705869a20d2371c30d20c91a4618b8d3e8ca70c4c6994627812a07522e8c41d169514f66fd88d70362323a259c4b31ced0d360a4836d0b8200ee5c3814f105a00ec1a684f3064e105c47083f50a7a143c3cb871f16ba1fca29ec03b069a1074307434d8fe6053c4168b8709a214f401d834d0ba21e5c38f852d067a002c19d82e32092049c06e862702ea2d742088819018e072c5fc8c8706f2320a2e8c03b07ea053c682882c8a7b053c416803b178e1044279814f105a0524431803b07ea183c28787970e3e1f9440c853d0ba22dac2768f731005183e23e8b188c1b0a4c72a45d19f66209a2c5c62920951516267904a8a7b1fcc83188448a671e940d081a5031a3242272c5990d71131e0148ede898b0c5c371403b80761fca04fc84d16021fea01dc4c5013e053c416833f0676131c1ef8d9f09ca132427784ed09e600ec348853d0a21131e03a84c7098a053c416833d06760524299886709a213cc824871f0f2e030c56783b48a67131419e833b0a8a053c41680b9013e16fc0a48931001614b40b8847d017a14cc28a8c890f2a343c684833d018605145c188951dc20fac0d18c148a67053c41680b9013e16fc0a4800b0a5a05c403a833d0186051429983e307ce30dc0d18bea8a6724c45c1830f1cd2183c44844c7829e20b420086010a7214b404f85cf09ca030c19e833b098a0edc299852d0022002c0b8859d02863fbc0c444c59032027c262814f105a00a4299852d0b160524263859b169a17442768b251b1a24c22e8c4c50b16131c28f85390a5a173c17685d0898f131c5da45d18a663d0a2c5c09f098a030c272c33f067617441ef44c7829e0ff441644c5898a053c41683fd098a131c06184e5098a147c23e814f105a027c2df833f06760f7c26484f30a1a14f63cb8d13108a1b4474d82e510a513963c2809e898f0cf419d8be8898b027c2df8149162d027e2628149001614b40b88c89002a027c4438c2c898b053c385882c898713d426782e508db1be4368435f86fa0e5c604416f82de0d7c5dc83eb161d05be014833d21210536014833d0e0a13140b78bb682872ffc64440298c1a20b4236814d1156050c306882d08da139408e858b1a46131c364843d0a5a0cf429e833b00522e445d78bc106e6194c46941438c1a20b4236814310fe162c26386c90c1a20b423684e516aa10f4296853d098623c40148653892a126c329487f898e162c306882d08da139421e85d5098600a43108dad0f823424770848f10fd162e306882d0a3210f2263c8450c1a20b4236843d0a32159a014c029098d11b623688a10b15235e0d1818d034a30022c5c58b0c1a23b2455c60d105a107c236458b8b1622ac42f84dd11d22412455c58b09b2136c474886e8b17162c46b88ab0c1a20b421e83f7091e234a2c5c60d105a10f42c585aa90b710f428e80bd0085162e2c5885a808700440218d23057a0b3c01381d491d31834416843d0a32147423680110016005436085c11a46027c021485b8c1a20b40a3843d0baa130c568848f11e223a442d887f07920b647708f350251162e306882d087a00842c548cd98de065c5f948ab8c1a20b42d5843c914b11f428f8b45103118366528be1114a17544918b710c1a38dc455460d924622945b88ca517c2175430648ab914a2dc46528be10baa2c44187830d119a21ec4558d25816e3cfa491c149102632945f088a50baa248c40f4c6181ca3182470cb710292238267fcee11d421b72670ce37207a21ea664c3f907fa23a2652c8a50e1531ae1fc888298cf03f40974be999ae339c1bc8c2097c311b45e4c0b910992336181830911991d6e174875a8c1b2c44187860c971b323c0cc8c749247133471b491b86122c42452c8a515ea11b2452c46d114316fc1b6489d9826246c60d469188fa12045a286908f4f4014770460f89a204945c189311dc20d3c3e988a10e3e4122236c33f0676183c23e846d07ea2e3441687a7124613b41ef85cb00ea025c279889d1149248e5c6882d08da2f241a7840112452f265c6882d0f4e11b41fa87851149227626885110f2e1c7c09482e3080222723c2c33f06761e125c6cef50f4e1384010857a8f4f1e9c236489b8416226a5aecadf103d23f601088fc92370ddc613446d9dea1b0c5f0846d0ba314e4296891b0ba12c96433834f124523b60a7882c88db2e342364479812a04ba236cef50c1e14e4299846d17d205445ae8ef506422c945f4882d08f21b0c307847d0baa0cf419d88ed17920edc2c18515209a18225e4c0bf05d606e45e448ed85d606e41908b4d0d8614cc296859b11da2ed405f8bc98186319c0f748ed969a23b42c38cf496bb14e429985f8964b3bd430785390a662c94236c5f9016e0f6c2368e66964b14e42998c6b0bf206e477a832108222c94361801116ba0bdc5e48d3f0182400c7ba4bc997d22c94635882d08222dc45ae8ca501422f22652cef50d8614e429985f906420bdc0dc852d0022002c0f78e43018a0752635cbe9164a3bd45a686c30c1e12742828d2309ce108247ec4e30af511e677a8be9105a219c307847d0baa14e429985f909e606e419084d10d860d3c28789230f2a1e5c2e582f71a9a1db447e83bf07e202840f7847918cf)) (q (ReplayFast.packedGroup 6 0x3662224c4d701ca112234acde11a920eca0e8c26b167d073e0e781d105a5143e2978295042a14c4293850e8ce33d942e385b5067d03fe2ba85a701fd09563388ac48427169c2bb833e819f033c12a82130e32041a345c4cb0a210f163e987d90e3e1cbc09b80479d7e011c3ae425b998a340412d8ca680e316a403883c48017002c5a1463580162db2312c00b2011183e0058bd08ba7002c31a4109801604222d5c00b1fc515ee00586248acf002c7be454f80162cd22a1c00b16cd15060058b58859b002c166440b8016102a29cc00b1bd114b60058b328983002c260451f80162b1a28ec00b1ea10e8e00583a28a33002c763450f80162c8225fc00b162912c60058b1e88a3002c78d444380163c8a220c00b1e2110f60058f288757002c787436d80163562044c00b01110d360058dc28683002c6cb40ff801603fa19fc00b0a85006e005801a867b141433786e08677133c27a846c8663342458042cb9a5a2b3215ec757032709fc7d741878ae6389a0a9c19317ba061c0a98027169206345b284b9097e378423d84730d4e2b520c9c027034a2d220a9c0271692054c5ee81930661054e0a98b29030e009c5a482bd09620b2c25f85711bb22f9c127822906762e442308443118a152c7e4433b80162ca40138b4917ce08a416582bd049e1b1c36284b1097e153c1d58543179e117421f88c48663358c5b2418796ee009c0d08b4882a7009c5a481a3031a2b940c38b64829b008468e413b858e0ae4123408f8016022c6ca40878016023c04340b98016155c7a8409f9602342c6cc404384fa3ee201dc75700530b6482d40198e9e225a008c4d1153a364c263400b8016004408f80190d82216200cc8570021002e008800b027e114200ac0b7063e355a008c0110d86002c00a811d09d62e8a00ac011001600ec0a8843d11fa054a008c00b0076004423e848d091612244168151109a005428a87951a12027c40987eb107a39dc4058645040e1fca00ac3f50f0a3322008c84d0fd600ec21e815100161ed4079882d09e6147c19e8813103200443a78795001613ac3828851099a00544618fc7120100466878d090a2e2bbc761400b868200a420e8819008600a41a0841d00222dac0058417105a13cc60283f50c1e143c28e814d0fc9002e02180290032002c17c8ded01fa1d82021c845002220b41a084f30052105c60283f5083a183c28787971a761472014c341002220b41b680290a3a13cc81885110f2e344c4228011105a40c47f340298076204c1a085bf00860044416803b0172054409d870b188e00a419e8ce7025b0fac67b40b986620d04008882d0b7e13cc602836d0a221e5405c803b027e0cfc0968ce10d7e0cec78287ea86770cf419d83e907d62e4c665834d0e910cc61a085bf103e0044416834106da010c01d8029067a006400583f9066203e40a88c6518c604ec1f58c3286db22943454331904e004441683410b7e301427983f90a2604fc0968e370bc21e546848ec30aca1afc1df833d06620cec3ee87eb02363c143a480a9014a0fac21384251d92332a096c34100222f2441640438a3a0d04021812d06da16fc2648441029a04b43f24441802220b42798852829b0b641a085bf0f2e1c7c09485c1088104b61a08011105a010c09f8af5029a02e4264851d025a146228ec03b10251466416803b09e611f428887951a120cfc3f58519178a213228cc82d09e60cf419d811b1e0a0fac1f48c63172e332c71c834d8872209a19fcc6b07f20c04782890902df0f9c734414d905a00a419e8b19168a1a2c6798ceb07c633f2021c3410a7214b40b7811d0ace2bd4691814d017a010c2e9416f802200ec0a8811f1a461b041b640118a7214b419f833b087a147429085190022348c360814d017a216c1ef85d2829b00a40b74011887a1484008812302990d060148341069a10f428e851910aa15ea1a6c82d06822d34345803b104e132c0148813106a0d343f58f05014202ac3fd820b1d7a1fca1a6c34d06830d040a3884d087a00a419e88350fd6176c2d58d0d07ca33ba1a0c03b0682204a1a7c31f1ce50d0634a882d069e0d04426434f8996301448785cb11350d0634a803b069e0544278882d17b20d0454e851308fa183c1fa8540869f20b409f8863023e1a54360884d09ea0d3c27688598a0e348a34ac82d0d2a40c401d88e515f6237442c813f15da21ea34ac69510af04fc1b64695905a00ec0a8883517b2211416d90671796207a32ac5010dc1150619d833d076a215c19f85130d2a030c1ef434f8d2a144c1a0c7951a120d3a00ac54100320044005833b0682005442b84991c5a116c32a80f70e0a2e6242bcc050e0a218a429c8ef10a31c2c289465589321952382c4110f09131e16c87ce869f00ec40988351f3621321a6c0291b4100ee0a4834d10be053c4168145098e2f6428987951a121c1401d885110a60d3c498888b160622c445c4853869a217c0a7882d028a131c5ec85130f2a35346848705007600a42e58857111a220c58188771b8e02844294857869a217c0a7882d028a131c5ec85130f2a343c38288671b32215a433c34d10be053c41684c7007622c442648579a1222f42ed8cfe90a30d3442f814f105a05142638bd90a261e546848705007621cc4288b031162215a42fc03b029e20b426784d1099a052442f85cb10dd) (ReplayFast.packedGroup 6 0x130228fc0090a3d14660048518897f002425f44b1801212c2228c00908a1110e004844288830024220443d801210f21d5c00907550db6004836c868300241a0433f80120cfa00dc0090035073e0e781708c37186c36948a7935625b40fe8982901f068c6014017832e2fe2004c017114e002200bc80f040e005a453c1c3002d222e267848509e60ff4749875890ff1dcc68341919dfa2f8c67a83911841063e0c78c9518fa0644603487189fe124456140f989be03e2420c4cf1d262be241ac42b091211d2418c5d309d60db47ab48239bae40ea403cea51dd21b823ffc5a70c211fee27f887e809b032c70b804c8437086c06d44958cd6087413a442d89d219042dc85ad0da61ac415b858d085a0cfa07cc49501f11fde0178e468fcb0c0c27a8fd4807f00fc6444089863206e40f7817d0d820bdc3f2808902423efa3f2c2f70d820c640dc80211af61f92131c2d504c514d614a8534839f009c0e747f3871224323f7c4df100d1f86305900081ef13a407b46878a0e1fca1ebc2eb1e250b36190883485830b04166407187ae01c20b9c55102e517de1718eda8acf0b9c68c453f8632400a29dc2bf16ad019e2a8806684c709fc131453985ea3fca29ac3190acd0cae14a85388353009c0d442cf85ee2e72166c2cf05990c562828d830b661faa0afc50502bd089628281d985da0c5c0b04195843a187a0b0c7fb1b21057e3f586e482bb22d4288415b8e0a1e5200bc7ef0a7614d40ae815f02c2056c0ca81d905d6075401087e1044a17043f385f706560c4400b80bd04c3098462581df1955005e17580210fc2057c0ad85350a7e22ec4538627002e1a1c18a422585d6057c0ad81d5012a0bac0af815b03aa01d411247e182be0584361831705a507660ca87ef03b2203a112c7e11abe21020ecc1d904491f9e3608fda844b1fdc102883083b31fdc2e0815b02be189c42082ff0fc20b6408c815d02b61af474d83af0f821f2c13e86ff11163afc3ff8221044a1d140ec8c7484b309845884195832a1fbc0ae815f02b6203c175882315d106563f7815f02b6189c3f082d904b206543f3486586420b4a411c0bd03a906560ad815f0c4e08340ae8161060221c43618823064221940f784fb014204dc68788910e9e247c19482f7032a068459b82d290e322cc10688b9124a21c444b85c10ea23eb4496462785ea189a45cc15d02b60a140ca81a10516234459c8b371a3a232a459c15d02b621ec0ca81a118e921ee43d889691632b4c44a48ab831a0694654482382ba057c41143a785aa0e9a452c2d909b6049a411c321104509c618d82708ec718843b148a186060eba44dc20712fd22467d6872a91170bbc445488d849e1ab4123488b82c2056c1248603048d221e06e8fa6839304643a787510e8a1c7c0e4904891071d5c263487f883e148a43dc74f1a1e342442c487784fe21ce16d8b310d9d21be267886785b60a3445f875890c71334435485f899e37d242dcf4b0651212616c884890b322547c48ee090af1c7456f485589fe11d2428c4810d15212627b84d106523c7c3a7875500ea343c3b981370a2602841fa80c89073344c77348238bde07c2403c4ff0912148a3eac4cf0a211d8e06e8d1484b305740af831f04b1106627a86dc874f1c946f9432589e21d8a004c00906261fdc0fd87ee862b05740ad88b30cc60a24649818d18f50776684874503ba1b72130c1e303c230ea004c00902ba056c5b2818d1691002601080091a55096605b81ee801f31c40cc8c8a80130ba40ae8009001e056c19685330ffe0c5406380bf00da0e9c12c8281064a0984403425984b2056c3de8c88862b0ba43ff832d06290c961478838862b05740ad8259119a06540d68bf084c305740b0831110a109660b287ee82f33eb47d84139881a148a07cc4190a4503de3208f56802f03e43ff885504b2215c3f08855002e002407c80f7001e04e44248323022e05e441181e58a0a38f20bcc15d01ca314462682610cde317209cc179101e1f84108885502ba04e43fb831f0fce07944208ea7104634f43108ead02a1079627e82fd05be1f6c38987d5192904e636a817903ae0c9409c87e110aa005c00480f901ee079442087e110aa005c00480f901ee3a9c41180e518bd05e63f08855002e002407c80f702ba003c42c831506260c5c08b87f7109207944208feb104603940bc8c5083cb1afc16f8119042205740ad8c5f192a31f4636822904c20794365485984b2215e5bb8d2a90ab0a0407c87fe84b3002400b811d01f203dc42b87ff002e003c08f8855022e2dd40ae815b10b208945958259166d216658e82591635215e4038855858605740b0885081f3002400b816102b60924123864901f1214e2808ef090a319dc139484d8cfe1ed2422c27f1fd920f61fd8e94906b17bc374482d8a16100472e89de904f07d428e81ee903f10047ce4819867e084c2b683b28e271c4c09a48138d7a135439c480b8baa2c42225c34509a6112a1e8c4d3068a0f423fdc0ff0dc91fce219810b08e91fae33f8679067d1be627a84cb0df22be205cc1b901711f960dc87dd9aae02e60f780b903a9151e16c8547098d197638f8d131a31116622e865d08b11ed628286e08f0b13c4579867120191d8638f8d131d7e3484367470b85e61b4a382cd0f1b311b9e28084e30dca03fc37346a79e6e))) (q (q (ReplayFast.packedGroup 6 0x238a0cecaf305f23a9c2788f730d8204740ce85050fe20f741ea8325086635da1e5c50502c102ee1e583c705f213c45798ea70c4202ec0ce83c710d20aec1998339066e247448b8927088a101c2b18782833b18cc2a98333066a07dc19e832104260e8c2278ccd192e333c3be819d19590f2e1e382bb06660ce419b8efb15e6110c434862110fa11143c1877107960fe443a891c90fb245c43ac5eb067921b65d684691799218627b886090d30aec059890b09a623da059c4cb099a23ca057c0b3015e006a430c11b066e0ce435e84cf0e721e5c3ea48579df620ea427c13f0fd120d615d882b08020fe441985bf10390ab619a8337173e0fb2154c339066e046c71c42a786720cdc28882ad0f2a0aa41538748880b1004202445786660ce419b8b8f171638e2157c45308ae336a156c339066e057415682af1c71204e09f888883b313a40ec47f187ba0c9401c855506c51df635686d28eef04fc43c42bb829e0aea3b1c30b05851b9e770868f87ce225215dc2bb1021135e75f84dd1b35120e0148808889b395c2cd44139a261c7c75f87630d950aee4698817028e1fa4409844d09ae1a3c41984130576120c373468f89ae11f4226868f109610545b0884309ba21f226bc44d09ae1054373470b89fe20d2373c7ef1049135e22684d70576237416c84fb0602046c421870b0d821d44477905b04160ca4146820510121fc4400814d0ff10aee41d82bb103a105427086e7109612445a846e782961f8c0a387e90dce20cc27e86bf0576207408c8339066e16fc42184dd0e631d1c3e58e9a8dcf234c40b868f87fe1012281ce4d1001113615d881c880b13e419a83370eed0aee15d8833028e10142808ef10e9a11343f487f907ee0b0a202c68f0fde0aec202841f124d101639886e7080a0aec47687e8880b1a3c26f84050a051cc620f87308dcf051c42588d3102e0fdc373876b109e0ccc19b83ca8dcf1afc4278339066e1b9c3be484f89b613640a5886c8efb1afc19c83371112136427c814b0e920464427468f828e212c34788250fd213f440982d90232134c35f82bb06720cdc3a4871d0f82229421f88570d9e210a347c2bb1066212c34788850efa052c430477d89fa046c35f8339066e136c16c87490e3a1f0456f88990b823b74489468f9096134c19c83330d7e0cdc3f4811b09fa1d243be84450c421f0438e82bb1fce1a3a3a6c2ff060221d2398c2bb1065101615d88330912209424884ff080a11f441d88dd1096210c77885c10ff207f43f846e7823613f43a44405880a23f2347c8331086170457987f115be1f8a202c14b0912101426d84d310c1101624484fd02360c0c35f847d06720cdc3a488c50e621c743a7877d0fa62b34202849106660ce44348911114a2b7c2638fb3088a037444f827d04ba232431082ef1d6e233a202c47d06660ce441287e3088a1a3c26342bb8576049440942bb91a6205c20288fd09f60aea226c8d3102d0aee3f188fd09b604c41e382bb02360ccc19c8337120214845df43ef8d7e0ce419b84f911c10b0e05583ee85771d3440e881310860aec47484fb11010aee5b080c70576234c1998335089a33446098d63032e326a15dc2c305761b9a480c7490ed60f2a474c6bf1095220626d811b06720cdc3a387490fb21dac4748ee11095217619086e68e9b234c3a6885d10fb046c19c833709f63be23a6c333066e21f4440884f080a1d3247ec1470fd1234e0a388d28a07140c29148f182261a0c7f844498c5e1122461c2151bf915861a888c30c4212bc2b08d9e91cb01d47da48d38fd2234c24788e508362d821f7c335066e13ec1f7813691cb239442548ef8b7e20ca472c14f11a6239440e85cb0b7e20cc408820b0fe1239646988e511db13f435f811b10af0ce419b88131066136c2e0874910ae1fc2474c333066e18141e548e589fa0cd419b88e48eef1ddc7cd48e587f63aec3bbc5db0eed1cc608d8339066e12a4398813491af0b6c44b48d389f6210c472811b11a6235a09cc4e1027123960a7881091c339f474e485d89ba136442e48dd86660ce431484d51b6a1de246bc339066e3be2469c4dd1027052c3f1470b866e0ce4409884309c61dfc19984450c4218bc3858800825704ac7f480fc801f2c2c00748d1842a398c12748cd919a33741bc8cec919b0e441c28cd08ff712443fd48b19a1e342445848cb8d4619b43338518918b0cdc19c87389187139c68886cb01ba1f2c71f8c76917f16cc19f48bd8b32103c1de4287850e0a0c4cc47b3934a09fc4e3444d89c62d8445e87b3000a113436982f71eaa373a226c5010d863bdc2264375871a0dd41c78cc7197635bc60348bd87b2368a45dc30305b6413c26783290d261a5c73f9034917317945884161862e0bb42768160916b02dc0f947ab9f36176c20087aa9063266c49f80e5139d16a62a985a9067d00260048830885b00242164089801202220b0c00902c1076600481d8844b0024112415f8012057a18ac0090629084e00482128fd700243f548198012206207fc00901fd19c600486708f0b00243c246e780121b9a287c0090a1d021e0048086811f002404748b3801240ca312c0090c49183e004860e8ba700242e94109801204222d5c0090b5515ee004857a8a6b002429a454f8012153a205c00908150cae004832a8a5b002429644c18012) (ReplayFast.packedGroup 6 0x46419c83371d6106760ce87e8854b06740a287e8833b014c43484d1054a06742028444833b21a427b805309a2046419c833705760fbc0ce82a510d2014c268891309020ab449444058d7a210a156c783055a1d321f7c3ef0d7a115a1f7c05302320cdc19c886909a213dc3a387cb080a0fbc31086cb08af0a94421440590d213dc15280dd09ae210a1f7c47d00a6046419b833910d2134427b87470f960a9474d83ef120610ac70843ef80a6046443484d109ee23143cb886a833b0a9443484f7033a014c268811906720cdc49782bb8d7a1cc2152c2a5064e04c4029812505760542152c2a509d20e6c11288108737067442542a590d213dc098819d00a6134409282bb066a0a942228457179a2eb41cd8151080a1272152c13100a6049415d8151033a21a42028446833b1a4c029819d054a3fac34782e710850a9619c833710d2014c78c87d309ea0a9436d865f033a1a4c26886bf023238e423e84a90e4e20947d9847f1002205c14c84e507de20ca152c19d0d2612a43938053054a0c3c18683090fd21fe440482970d1e20947d981130cee140a347c05310d213440ce869309ea0ce419b86bf02321d1c3e58feb0da10676029886909a20ce419b86bf023213d471c847d09521c9c78c8797088e20ec242881708560674152812701ba3e14435881c833b014c43484d106720cdc35f811909ea38e441d8f190f2e111c289847d0e561f4c36e868f03391ad63248f7a8d27204443484f500a6134419c83371e321e5c28986bf023238e423e87470f961d443e982d9060640d419486dd0cbe09f43498605107620cc35a86d18da2210a35ac6b50d7218cc2c684408ea70bb431244a980a621a4268811906720cdc35f84f509511d363a68920885b10b42dc85ad0d1719cc334833e8c7f0a4c7a044d780a6046419c833709ad18662188b888ac70844141900688f32cf4215850907b621f423a44678d060b321dcc68d0d9d0e9e17a847880a7014c434413d8a0e114409e42a98b3216ac35c40538fc6014c1d38149102204fc18184f50d7e20943f484cb023623143e9872b0f2e1b74153c89500e30f9c2894053909601c415483a710860a9c0294333867a15dc19942a7854e0da4223833385f20cf42bd84430b4e1e12153c47d0666111c19e81f70b4e0a9a199c5050b5a16e457987eb0f6a15dc1098d6b0c323992153c3210aee17e2029c05306660a9c1ee832486670ccc19a8cd080a7119c282847d00a61fc42238fe515e607dc19e863f0642169c40c844f0771119e282847d086611c4337844680a713c428282f908fa111c7b9866f1ee215ec76a84770b22045c3d4805301fa1d9c1dd42ad88020ab43b185d516de22da1d3c3a705523bec42143a78552210c41d807105521184233847d1002158c3f4814110220c0c1d3819d8fd213d436d8e770cbe20240ce8ff08ac713d435f8339066e046c2b1881d099a1d243ca886a8ac716fc4198ebb0bb610043eb86fd0ac5119e275847d0666210c425883b090a205c2828225110a1184408883310021dec16a84670fd213dc18088970e261d5408087731bba2b9c341881d053a0d442088835195d119e098884e888f2094240883a880b2e9c42542af86d60db2156cd070eea158a154c84f099e1af419c8337023613dc3a487c11fce052440840bb8b324142038c7e3017621a403884cf0d7e04fc22287e8816713ac215886080e31f8c0a48843017621a427a87e300e2037440880b305521a2c4128333055e16fc7bd840507fa23aa154c2a908c214543d0875710023f1c42b42a98a2a03743cb877f104a0ccc19c84cb088d0a9e01c8eb28167207427a86bf099a0aa442740718fc60be405d88690d7e01c43bb87bf11a901c63f182f90f7e02ec43480710fc613d441580bb10d21f8c23080f70166133420288fa80e31f8c19280bb10d213d443c88110b7e01c423082ad0c4202cc26688ff11821dec16a8fc71b9a1d4c2ea86fb0d3e160c40940b3817621a427a82a70ef620ea038c32509e21b0427a86bf023a0ccc19c8335066e02cc3f88e3917022de403884668eef1334222877690f313d477d85bf105702cc3f884568d170ccc19c84cb15ba1a2a409c0c50c21118621584eb10f2193c0798b3b1bf2118205dc2bb017620aa156c32509e23db205dc0bb1076204c265882510261334156881c910b2bcc2d68341109b17ac42642ad8fc60ab442181490b7e213c408809716761dec419880108020b54495851491031414215832308a22cf409e8ff110fb11ec245805c90271f8c0a48813102121e6278842b0c9e03cc430c48b08b9204e14884f3054d1dee146880085870bf40ae42ad90d22184427419d82261fa205dc7e3057602ec42582c30f0606745d388d8833b133c35e8339066a0cdc282866f174e067446d8ef1067a399c45485d510f213cc055811b0ef60fca0cecba7099e1af419c8337055a067443c42ad8cde133c59e85d505591e0e5d388de85871e0c3a682c312411d3633785050576246419a83371de20cf473388b70e9a175444484f301560fcc68b81368587204c18082bb1232100428a82c30f2a22dc6a68b6f0baa158a3c1c78310d30aec415478390c23ff43f442ad89e610041564563866a0cdc27983ec888b0ce419b819d823613dc71c40bb8176067448385cb0b7e228c493820b0292)) (q (ReplayFast.packedGroup 6 0x188e7fe8622944324dc498ce9b1325188e31188c9926e264406689928c471334279886b0f2a353431187a10eae22244644927827e249c0738931131225044f284d10d2d24c649380e71262133451084f310d61e5c38f8a2b92d22b7c49b4a21899a1b4450fc1fd12fd24c649380e70b821334279886b0f2a34244988a1d931e3e6c4ca4931899a1b44495c20513f9249e493832301ce24ac4978988807700ec3d0492f840a277a496c2d720b5249e0738f71099a13cc43587951a9a188c3d0875706463ff4493892b8b5a16e40af4927919224dc4c180291321232649388c9040a27e2493c2051369232601486f7840a251a311c5070c5a3cfc2ea892681cf04fc4df84cd130a24f449589c9019a271c7fe892c819b1af408c83bf09e61334464886b0f2a1e5c3a4871f1a261d7475f87590d9601f406680e70c461bdc214492b937e13344c2892b125b272c45cc30d117110b6246842c925724f44df84f3099a21ac3cb871f15be25bc2e089299cce368433f8dea924f028448b44b389ea12ca192c9ab0cc6271a0baceb90c8e0cfa01bc60f064900ce0ba803700660c9223cc1130d0611e2138c2710226334c79f47038e0638541358476924b3284644459186d2164433985809247152c2cd49218362065c65445498362068c647409d856202742a4491f8bce244a48ec4e706b2116a48cc355076d0e861d08cf4921b24342ce491789e63a52489c31702bd24461888052909711dc23887a90856212a487c6c315b11b8e50089910dc627e22b5c42b0ad524361b4856f08ed242e282862c921310c41ea467d8cfa287a483c031005a116a33eca210eb228720cac4310329086e086821a832b19f40ca47938a0a1e4c6a8900a920b26d44f48fed134515661d983bb00621562481c9e913f6268c7e689468f3f1cac687871f1a261e543cf4901862606e417588f30592173238ac1210e29185e30b8b1291ff262c23f898691fb254447dc6e312c123de34586b88a9307542a488f38aae0752478cca3032e3082477c05310d9118e0be811508c523b627a896691d7133c2668a8891d30b8416f8a2a91c70e641c68c0a8d430efc05586a08d330b9c34c48e1815622da34cc7d320ba1f6212ec69904ba1a7a46ac15b1a0d1abe32188d50d5d237e1d988dd80620eea46dc5051de12366308858d0a3123567ca8da48b8f14142da85c70a861fac6c148d38c8e164c35d48cf8cfe19e428c47b58fd61ed2466c65110750186215847100c23772253c4a710a10c562a783148f5f13d43d78fc691933a042408ae08c073dec3018f86918b10ac2468f2488cf141423348c3899e1344515483d891a19cc41e48a988d222a232dc65b0d611fe63cb87a10eae1fe2460c1211ed5219636181b910c922f61808dc4916f13dc80948a9967a01741ed48a59322228e240898a850f228c14389aa91470a1c44e489f822a043400d489d936e0a344cb47a38f4621e244cce2b1355222619185b10b7a057a442c4f10ce619c2441c3030f2a2d8c3d0487d852a230a3d9c4ad1c9502ce78b8dcb01650a1e14387b290f3085413d486d8b9216dc19f423787860db20d4c1a903a9009e013823690d33c043f98bbb1995218626784cd13c5215e4dd827f1351213e57c89ee909712b42198c668b2f16442cb833e9087233444e483d8856174c345883b86b2414a41ac4310c3d004e00984331cdd064e16a81929067280424089ee8fcf0c643f3482b84fe26e2412c5ef16dd0dae1b583b4903b18ac31889ea901f203c63a48178a5a1a8a07ec00d000603f2409c56d03e520462ed8e868e371a8c3368667088110be2608e188003041c38d800087df10bc1f748098b8e16d419f48019eb200a215ec7a105aa0af23fcc2db1f46225a3f4cd411fcd1f8e3cb87a11f46220a3bfc2df02511bce379877e8f13133c2898d431d9d1ca63948d98851f161c147869e807b0d5401e478589f23732029c6c51af50136029804c878b014c1e2404780a6011a292c0530a491e0e0298fc48003014c00046f580a61bd2375c0530dd51dfe02987888de7014c37946ed80a61bb23bdc6110b1a2d6a3bbc4e1081a126c5a8477586a2126445e470185c2419a241c293090508c62c38231051e1c0236ccd090db11dbe2b786108ed719b432a474d89f61d323b1c2d70ed61dbc3a2873d16091d362ef80ab1b32345c41e47479d0a350c42847318aea37aa36dcfd10f2d1b461fc86978bca38da349c4010bb638da347c40120c5028e02480a309531c7c68984a88a070c2c20080ab20c1135e3a787950f820ca43ea869710bd12a602982e709ba3afc0948edd0196008c727425f861e1afc08d8d0f1a12097c3a2448385d2085422bcacb0559111e16d8e790e4a416a222c1b9063238245a3817f0a3110163e08e9a87df03ac7c2439b91262b9a19ac0530c5601246948d110f96032c07186ff020e1d7461a8718855b1cac3e98acd1f220a9632f81010c190676273808f06b631da029c33508fa0e6c0ce83ef11e221a420282a500a6134427982ad0a261e843ab848310210ab643484f308020fe4419881d0b7e0ab442143ef90d20cd41f78446880b0fbc41d433985fa2c2219bc7eb11010cd643484f307360674029886909a2046419c8335066e38e44368e6687df0e6c7fe819c85771f0476e42ad80a60b9c35e886909a2) (ReplayFast.packedGroup 6 0x336066896480bb039c0b98ac70dc5016e02e817301ce016c398825880b7039c0b9805d0e621074266805b174e0e8c239405b81ce05cc02e8731099a016c45c8145062211f420e901912ce10ac28283171b22247c3c9859506ae077c05f83bc80b7039c0b9805d15aa1cc428a87971a26107402d814512ce19f4444c5bd123d0c460a283111b3a259a398c4cd09ee144c3ca87971a12344c5638731174e17440a485d51dc22a5c74d8a228e632b1c0a488c880bb039c02e873104b1201e2ed898e8e63039c0b9805d0dc7264c0a484cd09ee144c3cb8d131d3624da12cc14512a1078618882971e9e0adc6c3405d81ce01742668259174e078445c847283c311f409884f70a261e5468781e115c91a5e32f8dc884b3039c02e8259174e2b54239c14512cd096609880e700ba2e9c37185150f2a343c572405d81ce017434b84cd00ba2a2448b41e189ea0c344568513116e197c3ca80a11a1e09647c8815b9ac63b9202ec0e700ba11cc0ad81450292254428a87970e3e07844ca85051b22247c2de8a2a82b714543cb8d130e3e039c02e817302b62b540a289670a0a36440a4891f0b7a253c7678adf142119f64b28ecf129d11ce28a87971a26039c0b984cd0eb6052423989310cf911ce0a2875b1c5614543cb8d130f2a3424266815b160211ca371c8890a291a5e0a2818288e729bc538875914ad0786187869682b7056c28a418392c612144ac405d899a039c285814511fe078423e8acf122e1b8c3988183085614146c8810100ba11ca0f0c8fd01ce141447f88070a1605cc0a481e10842077c05f88f091ff039c7158ae080bb017421081de91fb039c0b98149028a23f428a87951a1e36640f048fd8a2a1e5c68984cd11fa202e5098e9b14e11cc6398848512b208e44d6473192c608e44db4403926a3a6c4be41e392f23b3c4fd41e18a2a1e5c6898a2082e7039c17681e110162bd47f581e308fa1cc42018f4f030620c40a4817290630bb432185c10a360a6415f8f5e82e720c407d8c53031a06640cb8c4f18d205cc5f74731899a1cc40f080e715ea3fac0f188dd117223fa57ac3f903c2078c3988b41122e133445c4917930e12144c841e387f2039c0a4891701ce202c39885150f2e1c7c3ca8d0f028a170456a8d9903c52b5628a83310f29245e0738149101614543cb871f0b8228aa46ec9d908fe27ba371c6e311722372371c6e3130d23764ec86e3890a1b8a451c9d9068a27ba405c73115c2039a25ac58f0c210e8e186880b00b5078e5278adf142507861fc873101ce0784249891715aa3fac2cc841d0ba216e425a8819042623741b1405b80b633da0f0c73101ce133457081e108fa10741768145114613a43c685c10da616b431c83410b1e3c1c3088af1074624920f0c0e70292051439885150f2a1e5c38f8af480b707840f186111946016c6234af59a12343c57285c1160228aa577c30d12a12b964ca8d9912cd2b860a28ad5899a2b543ca8add89e6218a56acd091a1e2b546cc8ad99602259a56ac951131e2b4e5768994959f383c4ea8481139d1cc639880e6914713cc80c85130f2a343c5678d9911451cc628283170dca19e46c885750882141418b86e50e623642567c9631b32264248bc14501cd027617a809c839f155c0e747038e06060a454c3f9122d090e23588a8804f090c013468f89e61a3a474c2d511d1143e18c850e82f30b640bc41c985c6072232ec2e70cb9216e16c885a9033169c40c471386021c4a497c2e720bd23ae17e89b491630b5c2e0897e8e4b1c9473b486b899e21aa444c8b10f29076e2d681da90d70b6c0ae41db8c260eac25685b908821fac5c440e781ce076c10089888ce70b6c19d40e787f2039a309c2f307561b4a1a6c6431d721ac4339844083b7039c1fc89be81cf076c567834d01ce23ac4c9886b1329039e1a68acf15a6039c30984f71312133428987a10eae37b44c082d50de70a2c44b46138de61afc073834d15a60c0427b811b159e26243fa8991099a1ebc28990151c6e40dc4c087950f2e159433084611a1e1db44c5813500920efc30984270e711bce56781db1329039e0738dd08c27133405285e1068e3aaa1a4c09516750d1e1a483470de5088e10d808683b70d34569888903b613dc47585130f2e344c4c48bd71325076e4448ad3069a2b5443089e3060213dc28987951a1e04d43d087570f2e344c80a80a702361af416d86cf11ae076c3a586130446033a444cad913122b641a6892f0b822222497c34d125e2b6656984f7099a144c3d087570f2e1c7c1a68ad515b2170471589691456260c16b819320b626046f6899095b32b541a6820d131d2b5656984cd069a02ac80a4ad381ce2b3c4a84ad189e6419a567c20106991c1e0fe894e8c5b08144b040838e0e020a1a6c98501ce2b3a077c11d063a1a0c282862d0d8608540d380ef01d2346c1a68579022a21e2567c9bf12ae2b1e2668a8986162382493c1fd12f91b464df89c90f1225ba0efcc4703be328a34bc9371322260c26886631159188e0fe897881cf249c07386230da226244f288610d2d1b4631189890c46039c368888983fa25ca368c62301ce081444489de8c47039c493813f0c461b442668bb1132521ae27a8baa8da3133427986d110d62df450146238c462a244b489371592264a544c1fd12fa24d40668ffd12f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10841b4849308ed194e6848ebb0ca510c62188a868ca7251c4e289b51582131a2b2c0cf0f2a34243cb8d13099a3aec213c9fb1fce2712083c05b0c8a06e40838dd109e2025429c8af2864b01fc27b832513fa2b9c3cb871f0e62016c27b832513fa2b9c3cb8d130f2a353420384cd0292253474d8a03084e26ec18388b70142371c6988ae91b8e15e4404442783720bac04480a100420efc1f889110baa23843294325819e1e5402d87970e3e0c4c7e981b91a1205241928adf080708244a343259d7625e20e1c1490f12100a067c4f7099a20b4289407f80fe033c0e189cb07f20c9450185c111350c9627b84cd1755070e02d850b03860c941fa8151088617b41a5c58d0c210c960e1842d00b6170418784cd0a162c4445b85d5014207cc2e8815108861fc42c681810afe18443b38e0d108626f40f5c20712e1070e1fc81c2838f343c6848fd310b207ac06487f7092623fa0e1c30f00b613dc2668513115a1e543cb87a10cbe344c3ab81c703861b447f3897d13720b5c44141c3899a13dc289830f116e1e546878f9100920c9409287971a261db40e184271fce20fc1a589b8884f012440689ab0697040c01243258f2e344c2668325127a3a6c4e443258f2e344c7f389b912960b6444141c79a1e3e4408084f70c8a23d47dc86d114e623f2067c07f09ee0d2c06789cb10c6280445884270f41033e1a5805b00fe0fe42b2830f0d7e13dc08d84cd0a16144c45688b70f2a1e5c3d08d0f0eda1d5c7c8804902a204bc19282d7112e220c44e89b7043e19840678745038e2bfa2b2c5c1099a0fe44bd896f061e142c58888ad116e1ebc2ea8663014225ac4b681f3074a05421a5c07f09ee0d2c4e588631402280c3d082db084f1d5c14888968697016c03f84f7099a0d2c50483f909ee142c2898107025e1e521a5c07f099a0fe427b805b0a261e543cb8d13020e191436881e19fce25f2083c30f09ee144c3cb8d13115a0c947f389ff0cc626e203fc05b00fe23e40a481070b8210b47f78ed701f607844a689a912fe27bc0b280e5189d0786189814911f207841fc830f09ee13342898b11116e1e5c2ea80a10e3e17440f98adf1ac60fac444893883c324d44b5897512da0b7c7c98fb2820f052427b8107140625347d6879710c5041e02d814909ee24c4504831312fa24d41738841021e07844b6407f89ee281c0a485c100fe218c4a6889312fd01fe2e08149141e0fe418786bf05da3c4c189814909ee046c2668513162222b445b87950f2e17542b280a11a1e3f4c38f876d03e63e440e08adf009222e41df85e1014a25243ef89430e92198c3308427068e041c1a5871900fe1bb2507c30f05da3c4c18984f7099a25ec49a83f910c622b43ca87970cc6343c7e9871f12da0b1c0e08293026625ac7d98974940f13dc503886314061e5c0a48fad1299281e27b8a07029228261fc8789899a144c3c487972046252a503c93112fa25ec50381491269281e3f6831305ce21040878d0f12da3e4444a8fb9066a0a4c4b54931862613dc0dc8fd30f2a218a47fcd091a1e3e4442c81011b5523f613e87ce91f70c646df413386261d4c45c85ed0d0a09ec0f98101026522e63c6875302fe0a7a25ac5ed09690c4626688b9062213d42038a6a91a317343eec2f50372025447946278372189a375c319023a0bd40dc809511e603c60298519097e35fa075c0f101d6020e05880b50035009626680a515fe3aac01286eb01051ece1a28eaa874b1b0408e82f90632085416981bf1b7605fc0be83ab006e183c2dc88d0873f0c6408e82f50372025402987dc843728bc0138626825f3424566865f1dc217546878f910202225405088590632088c7dc817d1fa63c5415182b90c1e086c043812f095a12ac3d9847b093a0e941cf80c884470c642758d0f1a123f4c42c82b9037e05f41b68223025d23d614a8e4c91c305fc40448c98642141477586e50cf217cc40445c78042171a45ccae712c122a63ca8d4d115122260b28c8690830b9c15d480b9fa63eaa3c9c47f10811436242850c8e6325fc56f81491299039e24980e684970b9c6f180dd17aa092a33ec4f104490d5e26884c9146e089451c4259946e10b4519414185ca1d1a073c67704b1016e02d898902820d5c02d80e70cfa13242678731028a127c26484a10802177c3538a61044a407a398cab9044a2aea33ec35700b6039c33e86e3828a256a33ec30b105a23820a0c35700b6039c4c4867d09a2027c4ad8141128119f618685e5105a2c42272c149128111ce1748149052608545658a0886af016c4c480e700b60d5c23989e50a0a364448f85b913c50d5e02d898901ce05141ab82e500b6256c2678f611b310d5e02d898901ce016c272835713ca14146c885eb123e14ac2dc851914f10d5e0a2835689cb016c4c480e7028a11cc073805b09ca11cc073805b1b32279439585050292364448f8d130b7a3a6c50a44e594c2077c526447381ce051402d8356874717941fe8b1086af027c4ad4259852e139202dc3f900b5077e28288891b2105ce0ff89fa80bb25ec240897480b7039c0a481df00ba016c0b980e7028a294c52a8a0705ce2b420efc0e70292039c0ef8ba700ba016c0b98145099a0964188c8ed0a25096626687971a2623ec40541df81ce052402e817301ce05140ef80cd1265077e53688f5141d) (ReplayFast.packedGroup 6 0x13d435f8119125e1a6420282bd098e40d436e895b04ae17547d0834e864b004c07389bf10c2278c0f189af05b60c4400980e7137e21844f181e113c21234215805b03c626bc18184f5080a342481a86dd0cbe175415e895b0a0e3fc441188b48623250409f87e912b50b4613f8b08857b0b6c133cd411d35078e009886101ce26fc0f1869313bd078e00981e304b325cc0738207137d078e02d801313c6218407389bf0dd625040f089e103c6276c7e6899d04930cac168814c83c7016c0dc83190026039c4df842b091a3c944ad8fd30e9e131c010828b065626720f0c2db060613d482788bb09ae1d446848d13077240d20b6c30306022982013c6770632047417882950a1e085475c88f508c636ec19f810d0a6a3d9c0b6801b049206fc01341d98e4a416a099c12f0e9d04962c28cbe819b033419440e78026039c5d3812513c9039e073882d0292004c0998973024a0d5c02d814512b613dc4f2850513c2039c4ef83130a26418c3cc89e30df6076434889db0dca09f4240865f17c904ce009812506ae250402d814512b613dc4f280e7105a144c3cb8fad1192278a092c01309ca051407384d10026256c57689de81cf004c371801300b6049409989e1029209641fe89cd11f22674189814912820b7c46d89e501ce26bc087871d0f82049c7d98e9b01ba276c07b89e28267004c27284d10026016c46d89e5024a0fd41fe8133139a12044ed81e1064a278a0f0c30f09ea004c40d81e1135e3a24757866315fa375405481030789078640d8253034e120c4ce41c7842a0a4c22b41a79a521f046878f91066a22520b7c8390f2d04ce187816f1e7504960a4812500b623e446d801304b227944a0899d09ea144c3cb871f1a263ecc4ed842d1d36278a092c05b11b60c4c0098149028a279427a895b13c22504187812509a222dc58888ad05da144c05085d50cc63c4c3ca879703e607d44d78d0f0e3e099c0e0875b026626747d989da824b004c4ad830f09ee278c430805b0a2622b43cb86631a2626bc773899d0f2e1e541498fb908e6297a067c46f08d61ac2009c3f903c2004c02d831f016e3d4c088813f028a3cfc09281a709e6218c3cb87a10e3e1d5c77980cf038e0af416b81e2857b24d4014896c838f24f4583896e834f016c00981b9063e02dc7a981111e7e3dd2092c4cd024a069c27988630f2e1c7c0e38693129a2c1c4bf41e18026016c18f80b71ea6044409f81451e7e239c2668125034e078416b82bd09e6218c3c487970f4210b438f875715be24ec4a6891b1f5e064c2ea827d127207d417982c70d5d0af616b84f310c61e5c3d0871f0eae078e56f856483c3133449a896d12fe046416c82fd12361afc27a903710c617543cb87a103ea1d5c0da87cf04ae1bc20d3c1b91ee9049626689cb135624f4279891b10c617543cb8d570e3e2b7c4b740cd841623aa031c4230e9100de2cc84930699004e03181250026258401b895700b603340d381c38416253a0d3c9570b8e38ac4a9895509e60af443140cd92c2016c285896507e20332092c06311b6016a031c013006e018c4b0895712ce1334349406380c6255c2e0807f840e253a031c96712ca255c1fc82db09ea13340314037802600dc03f894f024a259433e8b0712650496009805b006e236c4b0807f019b1a3c4a7407f806e016c464801300b600dc5d388db029224cc4b08407019a258a01bc01312ce016c03f8037024a004c4a7801312c213d41cd8086824b2584203896709ea13340a48933024a3fac47c895d12a61b6c289412592c2259c4b183110f2a342473b8955011202842ed88a8810f0524499407f8026259c27a84cd07f200dc2e08149129e144c4498932806f004c1fc896709ea259426685130f2e0524012cfad1265004e03f8653038620b402d858703c2078c39880131de6078c09284cd09ee144c3d087570f2e1db43ca8d0f0e32405428b8049006e082c3f68025020625b201bc9f912f224b44da401389e20be408e83210a0a1b0c341890b034e17c40df81e9002621e408a8087006d1cc60e184cd105a13dc28987a10eae016c779871906021cc4105897b1b8a25aa398c9f91b8a268a38cc9c5041225ba0f1c4cd09ee144c3cb871f038e078c1cd86d1841a25ba0f1c935041624f20f0c4cd09ee144c3cb8d130da2078c10581e08b0f01fc02d88c90b0d1c064e289f9136a00a44a3458780b601fc32981c30a160fc67fc85f111a205420e1cba7105a141427b84cd07e2144c0e187970f36364433e871f0f5a175406781c70b0e1822330c93512da25ac2b189748387133428987971a26070a1f8c05b119213dc02d882d02920bac0dc83f10cc23fe42f8891311e605ac06180c50ddb32240d18c208cc3133427b85130f2e1c7c33089b91296269c183877f0dda22da1f8c4cd105a144c3cb871f0f2a353402d890b0c7e1754330894b134e0efc1f8877f0ddb028403a89008cc33eb44a387011271194e02d88db00fd1596067893d20b624ea192c4b50b5a1d4a067c97b15be252203fc32500fe033c083c9cb041a27f2067c07f105a01fc06787951a120c940838ebb086325e4210c2071389071e4bc8adf128d041e03f80cf0f2a3424566865f1dc21754687889501423e4408087a10eae0c94266805b0a1606e43228d57057e041c2b284310ca6025431381c71012)) (q (ReplayFast.packedGroup 6 0xbfc4f9895f020e25dc2e089f509b2219c0a689a0869327cc4e182db13662f0c82d90170ea2279c7d68349128905360a889f31386025459d89e71bde405a083c9c303fa2632044c14d028a0224083814d13ba257c218894513e21d344c68313079e25dc46489f71a1a38240508f991b8d10c60a4814d811205344e143ed8a5a1ba2044c14f01120fb42184427840e25e220dc1ff12dd0fee0a3893287db08344df896f029624f41e7c4db15be02043918771079d061613f893a81130614044842713890fae0a389628793051c4b342f7813e2612167c36507d9074e3318800830b041c17b84e300421b4c310814b037202244e28947030a1eec75389a313d20a2c69e8905041e1f9a0c2c2f710ba27f40a3896109fa27140a5894705b20c3c01081b90d8227e40c2829110f6131c6e681d31bae1d3c65d8d0f07d604da044c089041a26fa0d1ccd519e20e3c60f4185854623ec15040898296041c0c280890489064649e89c101ca2662044c4e31eca19c417b8ea70f7616d4369855303723c9c1fd80890aa6126c2cb83751032156405f857f03e502260dc867105ee3a9c3698621032202fc061808903aa0b3c37783c9068a068c4e0899f04fe26c20c8c2f70ce21b4c23186a90322106a231c41b20b215c40c8441b841a26f21fdc2f709c61b4c31085210836031c0608089059e066c1f8c5771ac607ca167c9ad137a273c49f88451335061608382cf03090ed61488a0086eb0ef42b883b4869b26141488990830b06140e9824584060d320e9c2f709c6008436985530d8206e418c8d1d0112186c06087ef0cb106160a383f105ee06e40c28287053a074c56b841b07f633020e9c29d050e32d41ba81a3848a030c0e981a286eb0a7414385210836031c6628c0706ea065c4cd89d9137a27544d6866304c506160dc82f709c61b4c2a9878d1e4e0a840c284730186074c23181a3980e068c63e4473848a118e10689ab0512271a1e4ccd70c0a181c66f856d19b9091665a8c2b079233020c2c1b90a42106c06380c1018a0754122846320f6066c0c28de688c732d46628c07161a317a167c2cf020d11864c2893713062604422898a859f138c16782f710ba0fc61a682050e9a255a1a6c20d1309041e1f889dd13ea041c1a6897708af2b240a48944869b041c0a483f1020e05144af89f513e2251422b834d13ed115e1f889f5128a27c44ee8d5f00ea041c0a2895f08ae041c17581b911e617342f88ede88af1d344c643f1829e041a1cdc14b1279041e083839a86af08344fd4253841625f2083c253020e053610689f0820f094c083820d13bd032e0658046820f041c1298357029a0fc221cc62b051a216a1f8c147041a25820a6c14d041a0fc20a6c255029a0834213c201131d053626c86c3041a27e4433814d13450d5e0838253041a0ee41ab898f0e52136421343f192f22b240a5894686af052c4a38ef30e023eb43a84343828e2542188c11d05ea2192129c9c3138a052c49e83f9137e13641738e9b0f961bfc09387c90ee21f0408c86bd01ba13ec1df83fb1d561d241a184230872270426f848908b5041e08382530296270a129c20d020e052c4f84107820e0c4412983f106ad101e0a3896487e308344e189bf127a3a6c56487c112de0fc41fcc14712ad0fc668486451dc626121e2c14712b5094e18889df13e2094c1dcc14712c1094e4fd8947159225e44e282530772027c4c743b98c8a1d3c12488d7052227e2129c947105e27ec12989a31206069c20989f90e5619dc7c8833582021c2a188c311066a051c4fb433586220cd40a389f4866b0c4419a814712890cd619a8e9b0f9a1d5c26381471bed0cd60a389c286230c4419a8961041a255a19ac335136a08344d54335866a0e6e4fd8357841a272219ac107066a0c9449e834d9c0e3aea19ac4d9138a0b6c6a08426864b136416d87e88623278c4df89e5128226bc15e895a84b3133c7f34257842a039c17780ec82d717bc0b541e3837e006a0ddc5d3037506f6348871b053d06ee24c86b082d7231c3ce8b9a82d316b42dc8816825f16f420541098bde0052005c0e7001503b6689871f16bd002e36182ef15b606ec18e8215023e06f4076824f0c7a1944005852d0bd62cf2076c0f501da042405783da81cf1b0c1778adb03760c7410a811f037a05ac0b4852d02122cf43d183da80b701a4064403b9a1e2102009c05b025e0c8428286c30026039c4df81e3105a00ec264849f0946129426884cb10c225044ed813f1de60be408e846112b627844ce830105aa0a346e287130e9e1d540808d0f0e821dcc09b8515014211f46ee865f0d0603fc4d782110a762e5201dc12f03c620b400989df01ce26fc02d803b1282047409f895b09ee405428980a10f421d5c10589730fba0e7c75e89af0a86064c4ce403b8026016c0978ef313c2078c4ef80e7137e38ac4d7803b1a0d078e02d88db025f004c4f281e309ea039c4df825713be096426884cb1282276c230899d05aa04bc320848d0bb6082c3d58dcd12e6160c13e88850d6d04be00981e304b213444a084cb13b611844ce805b027e256c07389bf0a1627847e3874f1a1204bc73b89ae84b3004c4ef80e70d2626fa12bc01313ca078c2e0825883c7004c07389bf10c2278c0f189af05b60c44009832513b6016c0f189af01ce26fc4f182db0606) (ReplayFast.packedGroup 6 0x4a601d812905b6095e2de85b10a32130412b8e2085770954159c2011329035631b8b891d6e3e5406a41298b8204a212bc2bf09b21af408d83bf09f636643958d130e721b3c21186210c3d077e14888a0839b027c49b416d82da0fac2e0816d080e052c1fd834305fe0a441d7416d8b82052c094816d04020d3418083ae82db080449b41298402264a083c8911b31010e1fb88cf0d4100de0058089006e214c20f8147020e27944ad80430252278c27f84910a46052c25681de8253041c094804390a627940a3895b09fa26fc0b689e1039a278c22389af09fe010c4ed842b0912052c0efcaeb080a2502021c779202e010c3e041cd937e214c4f289e1028e256c20f84e30296250427f8523091e07343a782910f6d07366878d0910b23b842ea86110b723d22083c1cd12de041c4e48ac90735041e27187fb09c6051c4ab88531396107c4e3814b127a2b7c38e87211a1e1e0444a80a1020e266427f87ef0a46270423e848f01ca18bc22589bc839b051c429820712fe253c0a5893505b207344be81df12f613fc24887fb095a2bac15d424b9f7210120efc3030522405c46b897508261d420e6c20709c6107c27f87ef0a4625d42478971068a368c1fb8cd6820f0bcc369864d0c7612fc22086110ae607ca053cfc712c500ee2f5876a806f002c01b8147014e052c01d8969159224da01dc03b12de041c4ab403b83fa253c49a803b1b3100de00581470016022401b80e70253138c3fd40378016022401b80a7937e25cc0fe8988806f00dc0a580a7025226140dec20712d104a6099812882d307f449a413383fa027c4bf412992de041e094893c806f052c01b810712fa264c4b2894b02532b7c382871c820f16b4271841f020e184c2f5876f0ca9041e4cc896b03fa260201bc03701cf2724026c97d03fa264a01bc14b083e00dc02640a792ae01e64a781fd12a1013602680790103271c4bd807d83fa264203cc8a7043e158c3f78661131607f44e0404d927a24d40fe8936806f2b1433d86810881002e044800b006e01342e089f5029205144a2895f11b63edc4fb404d801605144c6895f0616277404089f509b2002c044803705d620a407389a1020e26cc05389f3053205245d4851b128a27dc15f82e709fa0efc6cc85e501563d6c395872d0d4e1c7c68986fd07ee04a4093824b07e601f403c81050099029e4af89a1020e26cc41481df13ee3abc33187d30fb22bf438f8d130e5e029c7c8810302922514084ce81008d041e0a48b7f128a120c4fb40e7931a257c26c8107174e27dc073895f09fa188431889e7091a0efc2f28f5b0d4e197c1fb86b10b322742083c9f30c561364073cd990e56344c7ee40818112170401bc00b13ba02244bb8037020e268407388f913e620a43c6814502921d6c4f3895f128a28344d984d301022b7c18388db0e3a1c8c39389f71a1e34243b886bf09fa198c7c888950dbe0efc3e28103020a02942f085e307ce10941a383cc820f002c4ee810701ce25da083c00b028a00dc005808905da3c4c4bb895f020e3d3c38d89b313ee2a8c10886bf02923fac4f3827d0bee2512083c95f006e002c044897713ba27cc08d82dd043e0c4c0a4894501022b7c38e87230dfe343c6848737020e26cc0de8aa3042227dc35f84fd112a198c15980a11ad21b7a083c2ed1e261b0416e816913ee22540108165014214fc0da81cc806f00dc4bb40e788ae27d201bc1fb1319002e4ee80891386002c0738107136600dc2e088cb037227d44fb832512be047c18f84f9021226842de82ef168e12fc00a4109864a257c16d827f026500de08389b301ce002c4e189dd011225dc0848257134200dc4fa8ac9079d00de6f6878d128a279c0408adf0e461dc41df83d1006e274212bc25713ea3b3c2fe819284af084413f88e713ee1afc17e813f06562512084c977020e26cc00589c313ba02244af810913ee0d244fa8257134237b47b9878d128a16e42d684ad0956279c0408adf0e3a1c8c6878771077e3e441e8810113a21a2c249847486930b5c8234257820e26cc10889c304fe25dc4af810913ee1afc08d82fd01ce002c4ee80890692095c4a243499366084413f86bf05fa0cae2fb842d13cd095e2218af31df616342f6862113ce18442e8876309a60fd43d989d08213039c00588250111041e073800b1386022422a89f7020e047c08485c1065627d44d082db09f20a2c099cdcd0baa0052084c20712ed041e044800b01ce11544fb83191386257c08385c1037227d412482db13423f4c3a786f2820f25dc10389c281cf263410089c2801702244ee89c30016041c09989f509b20b6c0738015021217544fb84f91bde3732073c9c313ea257c18080e7029b1bac0a841338b82041e4e18977020e27d45648ecf128a1f343ab813f12be37bc46b4107938625dc005810711ce02dc4fb83031e7e2f0c1b083ce820f270c4bb82d7001627cc4af8301020e26cc5e188db13ee13f47c5410792be002c0a889c312ee0b5c0b489f7020e26841d28def10f5041e4e189f302663f1a005c9c3131a0bfc0a6810712ee10c44fa84d901ce04fc005894513ee381c58040e793e6270c4d98bc3069221cc31589a0801727cc4e182db027e251421c89a104ae0bbc10a800b01ce1d444f383291ca209f47294431820e17044bb43cf827e25120a6c9c3131a))) (q (q (ReplayFast.packedGroup 6 0x80405781451309090e1728430815f051405782011331085e24988f68317124c15440af885a0804057412f926a07fc4a340af815e004c2e18928815f051409f893d12de0b8c279812f138e0fac0c580190026076c05789c90e8e2702097c145042e04bc10189c4842f05140fd896e815f105c28483230d86047c6b983cf07860f042458243015e024c07a835b187216ec31e85a90fd6395c2f58580815f11441ed8217015d10ce4e489c112de162c4e3442d840210b40a2813f127910c627a8746885b1344100842d08621ccc009443189e605144e58b010fb21dcc3c6900f0a2110b610084d1028a27244e582e7200a2c0220cc4f307fa143217bc1451395080617b820113010bde100841904020bdc100841b133a07f456e896b0f2e17046898e9b134d106e0fe85c312d50cde1ad8359066d106610289a2879317e42bb847085ef04fc49c420184021064009813f126e106c17b841b1252264c1e484810ef2344c21643c98836105c4c9898b06461b0c283811f09ce0f3c6b9847d0916090c1e083c3085a1c7c6898d0301ba217c3108d4f06b60d641e4441b886610dc3c684310902106a21bc99509a207844c94433932a13440f085bf1325106620c8012886313445468693151d106609f8201083224da216c4d1083f1e5c550441b885e1e546848a1c8833080420c8ffd13211066100841910fa264220cc20109a20464540841b085e13cc20f851301ba10b44c8839b132a264c4c586bf080a10dc34c874907c2106220dc7971a26106a217c4d1154110b63998990884b1c7c211c3fd2081107e68187270f9a106e4c8873304b2264a205c40114790f263f583c8880f170c00943fb93f2082c4bd43f7841624d21f9c4110ac10fae1918f3f12161a0c08987a287a307f402e43cf8a121b0c08f8d7307860f0421588cd0fd62204030868701ea06721e6c5cb00250f2609e845108f610cc05743c589ce159a1d2c3a513f90efe26781e0876b19ac7de43a5841625fa1cdc6491eed0e0623e869e86c30b040f8435d9dae32221a6c0a5009212a21a1c34706850d2615b8d64868f0d1c47181a2868f0e1c1c98395181d0d1660f8ce3070230521a1cc0d183901a6035806900350cae00585cb065616fc005432b93e208244bb43258c9e3dea17bc2f31edd0aee2d985c5062a1fac31d8618851710ac276845d123a18e418a40e18c9620ea000c0e10001095e19085c504ae15ec15b88bf0c66362212bc52f0be610ba124c2d303d209ea10cce0304f500ce2ab803284270b1c10c882683b721340ed41df8db223fa0e9c21308ed06b62ec85d70a490566146901082af055c0ac874482f30c3c57741078bb61e9a044c2e705ca24d201dc5850c1100de2ee87a68033006431189c48033081420d400b8032053c00540198016022401b803b003226fc2e089c909b2214c4e5841f028e052c4ab893d020e16f40e981ad02f226620d6c9ab1ba606b20e9c5c11392214c4e584d9028e255c0a5893d020e107c2de830f09fa046c35e8319049226641df81d30bd212fc258821d1f7627047d980e50e3a378c3a481010846125430f86ad10a9074e12489990632355c46c80a10cd6087409b8fbb0e563f444e041ad84223b2c3f789c0820f271c08389ab1c0e3aba083c1b90632202c4cc82ef0042111200cc853003227942e089e3028e052c4ad894109fa13740d689e1088e095c4d740d5851624e200cc0d5028e052c00c84d9020e06b449988a103a6254c124828512a9074e14588a0835b052c20f81d303be09dc7d687d30e563b8442c88950baa18440c381ad07ce3082159c2850516265a13bc2851275077e27e82db112e37343a785d511b2124433488fe83a719143e08fe6820f006406a841f0296051c42981d313760a14083896683a7253416d84d90b7a09244d481d30bd212fc258821d1f7627bc7d986311ce1074e4d4894d0b7a174446c89d90cd608741fb8fbb13de228c07d835d18c1041e180814b075e253200cc0d5083e16f40a585c1003209dc083817982f23ae425f41799d722362083c94b134e0a6c24887ef13da03ec30b80e50b32360462d8c5913ae0e1c62a40198b82052c4a582d9028e25944298a0304920acc322801881ab214c2e08147029603540e9810712c6077c49941078b82214c0a3814b01aa074c27e8257020e077c4db828502f1095e322874f11ae00843c882ef0889074e4b3894d1f5a1d441da88d681ab280c4ff89651296035418182d90c8a1d3c1488328820f2524223893a81ab280c4ff894b03a626e201dc00b011200dc01d814b128217044f18989020e0f1201dc00b011200dc06a803a82db027c4e5403b87f200ec07cc2f71395010e173876080770fe42e089c9029624f41738985008600ec12b4043930a271c28085c11392052c49e82e709b236643958d1301f2010c4de40f98a0203e474189c082530a144db40d58016022401b816d0252052c2e080d50402264c49b8983050a228213bc285137103560a5841f0b8208044c98937114209f41458981042a354c17785b1096209dc7dd80d484ef08546a985b10962236428e860b04ee38a45fd86b91c66126c13c40d5842a0352159c28b134d04a60b68129079216f4205820112a104a60b6814b05760acc01d85bd0b62146409484c10caa388430582bf1f763ae414d8fc308c1) (ReplayFast.packedGroup 6 0x6e417783a881eb03140a9849d1ae6139c07a835b07823e0c6a740c586aa01a476083b6815b004c285841102a612741e98d72810b312467583e519e5007e06280c7185e3094037801f015a1c3c384808503963dfc646436780620f7a0cdc2f3043e009405b831f00263d4c276811102161e3404786d30b660eac192813d033611f4567841100d60d541ba419b863e02dc0098f53021604440478325027a142c098819b07a231241b38cf287a3004c0858111011e142c24e806b01910f2620089fc8337104424e8c49185e01bc0cd436787ce0f9467e857719d5066e624855f03ae031c20883d907e230940cd8ceb00821c441b3439d99ce04b60968c46864b06fc3e842bf83662522112c42b1aa9076e4b0818b83b6253a0b9cf350045058617887be825f27a41058974812b280c4f7894d1d022802012c105012a00940098149025e05d42df81610856139c0b9847d07a2133c04f8d99129a010c395417386160f44267843682c3004c0b081730532062c04f88dc82c31104239412f820a04bc0b0809f0a0627f20b0c1490156004c18584f7026e1cbc3ec816107a2004c3998173064a2c045a04173813e20ca0b0c4f7061604dc39787d91a1e1e541128f3b0a2a13442208b01064a28c42048a4a825f052409780ab02c2133c009830b1e7611f40b985b7057d05ce27b830b026e133c46a8947026627a20b0c0130a0a058418581730b6e0afc23e80ab04490afe2158505119a1fac1e484c4844b13dc09b8d0f0f2a3cec28a84d1080229220b9c0130a0a0584112412f82e6004c5d3850502c20afc273842b0156133c18584f7026e3cec395847d008604ba0b9c0130a0a05840b984d1149207fc50d4173802614140b0817311aa29f20b9c0130a0a05840b942bf861628fc11282bf00ba10da15fc0ab061613dc09b8d0f03fe10144a34225947e0c2c05588b7008b10044fd4025812a04140578045004a004c3998ba705320ba428d82bf0b86062c4b3822508fa118446986491709090e308858d0879089611285e5087500965d380130e6625940a4896712c21e9401287d2844b0e747b18444808b025408280af00890806009847d203208040c14045808a05d40a48013008a16fc4b282252032060c3018932844b004c2df844511da14443ca8d0915b105d600985051b2216ec48f4087929e25944ae824312cd01164b08175010e0524222804512c9076e347896482eb25840ba801309da08940a485cb080228144018a4e82eb07fc4b0416d85ce13dc79d82330a22351c0114095812a004a099c2e70f3d025622b809503b6170c0b6844b020a05d409943d1813e280a0bacf631d721ccc18584f70cde21d40ba833d08fa124c2ea85e7067e164c5b4827d10d60fac25084cb0d4e0ff4559416d812a076c082844b092a05b439988c307a11256082816d0e663d8c55483d1861605d423e843683b7041404a844b03b616fc2e183d10856139c48a848307d6366423e872b03fa24d4021897c8907133c268894a87a30f44231c4cf099627b2220c4d10996027c52043d187a20fae0558f0483b7112c08281db08c6110405783ea88c70c2c3c68463099610dc240809f1561118e04f8aaa83b7112c04a810503b6118c48a88c309ce10ac239847d1b321cac4e48043127911ce185843688c7076c220444b88960252230c95908fe2572225c0af0896041222bc0af1ba1112e4ab85c30e0d05d675c866f10ea0cf42f38175067e164c3584445899e13445084443881e08020f2c4d10996282a077c5cb0e0d025600980af020a02540f2896101de1ccc4fd8d990e563eb44a340ef815e041404a81e5138a258439982f10f7e00644fd82f1013e36644fe8d0f01de1d3c4da828511ad0796082820503c90146502805114210e7626784cb14c5079600980af020a02544ab81e50bf60e742858443085b24540a8439d873a2354268809f14590e7632185c51d7216cc19f868b1ec610b423e8f2f0b2e164438186b683cb1ccc22185050cde079435a842b091a0e6c03084711aba35b41ce44439552235201bc2e5006d02560578105012a37421e7c40107fa297204ac3cf0032025459d83cd088608146cc872b1a2627ec4f4877913f1110e04a8b3b08830c2c554900f086f02ac79d442d8e0a1e542008514879f18b44ab40cb8c0a1e9a011c0490196049a000c2e3209201dc0938023000104164c08179020a02bc1e789511752265427b829905d220c44c984cf029224dc28d82bf15960a9e3e9872b0f2e0a9c77043cf80261ccc4c984cf131e25445d48ad282f305e40098985054b170c0de42459a8209620bcc245131d041605783cf085a25444c884f7029224dc2688105132a05e400985bf082e264c17387471316110c7868233115e0a944c1442d815e0f3c4c78951020a26540a48937021313445764105879e05240098937020a245c4528603064a264a082c93713220f3c0828e2b1305041626880af12a213dc28887971a261c7c3fa830704663cec08181050a0a05840848992879f02bc0098985079e105c21689511326110427b8915126e10dc221c47d0ac2245a21bc75f0fa910b62df83cf8026142c21683cf130a10dc220c9511322264c4c584f705b61d1a21bcb2302a110b600985cb079d0fae48a8dd0879f26144c782a9841625a2100c3511ef63c1c31e843c815f)) (q (ReplayFast.packedGroup 6 0x33c27b809b0116013c10f8025004e048c02e8171138a26d416d8073003606244fe866f050a1c4c435810108fa36a482a418985b609120b8c08b0162048c34786d0824727ec4be820b1391036e187824c819f007c4b0808b003e062a061c01f0a160544058c21f004a23e4027408b809e37b410f8025003e013c6e882f320d102164e084cb15d901d600f8dd0809f013c009406792ae01960e1896080bb0c0418389aa809f087c012850b003e013c48a815100ba168c31f83130f1a019405f902d1c5e0704112819b1c4d019610f802500ba013c285801f122a054431f831305d20cbc273842b0b460b240328003019e05c42ae855b047a353a032c5a30312149c0678af716f640a202ec21f004a142c00f804f122a054418982e904760cba027c21f004a01cc00f850b009e18fc0a8811d05e2026c04b87bf0c1e05f405a821500a207cc0a983191b7601cc715889f0bea1a14124404f843e0094039850b003e013c0a882f10f7e183c05a809700ba0144567405d843e0094039850b003e013c0a882f10f7e183c05a80970542142c028849d0b46016e66281af19f50146208805a809f087c0128313009e3fec15d8505064a17c437289130cf2014423e8acf06a61f8420883b30756375c02e4051843e009402783250a16014424e85a300ce33ea028c21f004a0c4c02785050dca197c7fd85f11226052415d8a3f064a0ba4197827d003e10441a980651bae2d3c71380c9076e01d42c187c3083e1c7c02884f70a221e6437d869d0dda100455f875d148d0196027821f004a0c4c7fd82bb0fc2013c10f802506263fec2f8891306a6104428286e50cf20c941d5805da05a0892027c21f004a052400f804f08fa406402e883303be1c743ca87c1010a17140324085947e341c4a389fb2072151421f89e880cb087c012801f203211f441981df0e3a2b3c208831305d20cbc0a486c109da1b4c01085b30c7608d411f861305a60da4042851d1e72079c6c68477128e04041ce84d1209201946c7408590662b3c23e82251b5e243412d8d8d020202fc4a38d8f02861344824806587c6072c643404f8a16013c24e85a319f601942938067833206c46538e27184901960d281b1191a39ac612404f843e009418982e9065e052400f8411009e149c69785c506a62d6c0328dd70312389c7cb83b70a9a019c8104065811607ca027c21f004a052400f80650162375c7668085009e030c067404f843e009400f814900ca02c47668dd7010a0c4c174841100e6036c05a80bf024607b40f389190742013c31a40db8822032471781c10b9d02c620880b1011728fc05080bf11e2022c0f28f3a816334dc0f94065843e009418982e9065e0524039801f0d8213b436985b30c7608d4120823f0042184c16983690162036c034803d017a023c0c08064807b01cc0348411019202d401e801a8163104408080b10a3a079c1ce83a9037e08cc0f2c30f060e100455241bf88020d9a058c0b1017a030c1ee825b076d02c605880bf04b60892058c0c90142022c78184d1099628f41048a16811707941b3840111e101ce0df80b10786022c03943d18822367a109c0b504250ea626884cb08150146689871f075201421d5c8b308d20ef21d4c75d12c90d9e5358a5b1e1a29a2192c5f30cfe1312126c307137508ee7bd82411f0d08964558b8c809706e4025401f803e004a09dcfa70f2d00b61a884110765007e10f8025003e00b424682250279012e7cc81ee805b004c09f804b082e087c01280b70b86007c18f8367075200b414a823b1c5e0b1c15c832500da3e5c816824e805b00b40368f9720563cb2016c02f005a093409d85bb0c6e209a1d4c367043e0094035813c86cf012c20b821f004a02dc064809302790cde1bf8ce88477191c31b86ab097e18420f1c4931e39012e0258ffd003d012e00f887d009502162088af7205a0eda025c13f0096021410f8025016e0c7c7a98f791bc207047ae88b4810b08ec10f8025003e021435880b7063e3d4c09e8f791ac20b1c15c83250591021611d80850095066e29385ce819f1524751408588fa087c0128085016e007c14c827d063e3d4c09e80cf09263de416382b9064a078c57b819a83c7210c0f14325805e31ca164c9211d1508ee10f8025003e012c0428733063e047c11d82351b763e0a09ec0b7063e3d4c088810b027a023c192425b83e607bc2b682c08097087c0128085043e009405b831f00963d4c05b831f0222042c0478325027a3dd416382b91f29012e10f8025063e02dc00f8733043e012c012419b8072093a063c0c70186066c75a41e3927e26f400889d88337024c063836682ab103c25a843c81eb00bc73040c583c63dd205cc2e309a2049a00fc145003d02b6215811f09ce243c1e08336803f004c10f8025003e105c05b831f1ea63cfc088810b011e0c94064813d005e00b4150813b1ee9007e0cd801e810b02dc18f811f03720bbc00a8099168e02e2025c2c91f05007e10f8025016e0c7c098811f03ae141c0098f531e7e0444085808f064a04f41aa80ad044a007c150808508de375c0258acf06d201a46d38bfa809731246178d01194e096c037804b0ad21cd40aa4085818a2b3c042401f878e02dc18f813103ae031c2088acf1892309402082c9003d02b610f80250026023c1aa83250a1611ac05680f486ab) (ReplayFast.packedGroup 6 0x1e5c4748985126e26540458992839710040e541dd87fa100455a41cb87fa2a9a0e3c2ff038106b611081ac83873fe42f8815e83830b7c3cb8fcb0f4105661808158837f2a1446a8aae82b30a3442440a989ee0c040ac404f85ce013a052c3e9015202943a486f50c2a10a20d9c2ff036337142fe8ee6835b0c3435f81dc81730b6c05c41a98e522be20cdc4a10335032e16d84f701963e72091c4f30245069e2cc81e2833b0c64777419b89f61a9a0c4c0030311066623e83468317170c76b409181220d52012c21f004904ae09580fa816713ac0594189800e06720c1ce89034d018e1fe806282ef221c3cb41738b8a0d4420883750b3a0ef20b8c2df0996039409dc4f702761442081c2dd02ca040a09bc4f5026d032e26780ca82b70be42d986248283030c3e0413786060572091c3fd0f25040e1408fd681e7105c2f786a30cce090a043c2fd010d018e18786bf09a204645888513116e1e543cb83e900c6010a076c71d0e3e030c82040e98cba1e5a067c30d0745030e6878d090dcd02e644185128163161403bc4d109ee14443cb871f0172412403b87990df61e6c3d68307047222dc024825d0f0606b4304409d861602ac1fe88b681370b3c23b40958642360c0fc865f02ee098a046c16506b9022e7d187ce81133c24093408784fe0eba03acfb30e3e1e5c24084a70891016e74b87c080a31f043e58d0f0dfe04d4011cd0f0d7a046c09b81570045013e6ea8afd02e62b32023cacd1f22216432f815a804f13dc476401f804e087c012801f0a16011c31f8151063206e408e821a808f009c203801300a2009c10f802505de06e404c807311e616dc02384ef0562027429c860f016a3ae4345804f10d9011e28580470185014600980470a16009c10f8025003e0a846e88b2300a2168c567849d00b5011e013821f004a011c009401b8d860c8469c82ef00360084432401b85de06e404c807306aa23cc109801a809f1acc0c08812808f0bbc0dc83131e82026401081a8804f004c0278047043e009404d804f008e1ccc00f821f004a23e401389150906139c045847d1d720e6c35a80dd016201d44b38a03129a276427b808c80eb10ac24184f500ea021c04480948163143c21e4089811213d405880db0f2e220c32e893a812b24f44de808d8cba108a043c48313ae10940434075890625944ac89330086108a013c08b043e009403a805111ba023410f8025008e23e4045807500a23cbc16d8027012a13dc3998463019e11fc4d8888301b70ff428940cf85b61fa44d64075843e009403a8046816326b415e893e812b011c10f802511f2007c4a7820712ad023602387330116087c01288f9003e142c4f6847f0162275a045c0470a16007c10f802511f210b402780470e66118c10f802511f2007c412808b004e023404a84f70a221e5c68982590f1e25ba04ac94f0986259a046c96512fa272450189b905ae220c54e408b88c6022c044808d09ee11b2046c0890676259a045c965139205c45014047812a011c23e804f043e00942158443119a022c5a085ef0a0a360c2d787ea8117013c023847d012a110c3c6808b122a120c06d89c7019e023206dc485137a07844eb408b809e087c01288db012a1e34023847d011627fc4bd8a0105ca02363c689ff099e007c4b184e70856023468980430d9e252431080f308b9023627b82a68117007c02780470116121410f802506260ba404a878d09ce11f421584431682275c4b882e5011a26b410a8293055a409c7b480ed127d02362678815086a087c012808d021e24fc3e080f317bd02560238095003e2b3c10f80250a1602c60a8805180e6058404b860f016a014204ac04f008e16fc231801f203213dc10f802511b620cc0a4809513d627fc4a4813301121a647c88895159a3b8408080a10cbe17541f38e7b0c1a144c0da89b704be1e5204ac21f004a0c4c174846309ee12040d9882113da02340e38122811b0b9c331810f1baa2bf438e8022810f25f405c894a808f013c10f802511b6142c043801f085a0234043878d012a036c3c68435043e011c4ff8837099e05b40a48948812b085414980951ed2120a04ac293042a087c01282e909ee14443ca87971f72344c501897f20962b2c3108bb31299011e3c680470292120a023c78d086a087c0a484f70a221e5c38f80db04663cec02480951e1a040c5018847008e253204ac805137205b449d408d810e1e3400f8965129e133c17284f308d9021e027821f004a236c0748463003e087c012808709ee14443ca87971a1e342468981411f22225456681010142197c04a843302e20584046860f0162060c33989fe8307118c786812282e3118c27b85110f2a343c7c8889500920c3c3cb871f17ee0574441827d1f7205c204ac149012905065008a0312fe05044f74123937226c40a0896c810f021c4b14095843e009402788db01d2007c241812309ee14443cb8d13012a03a4241801f043e009402788db024613dc28887970e3e1e546848d0f06263e4444a8acd1dc20404024865f0c1a0f9c0b884b3021e2524171897a82e324ec4d88805000225b2091c96312ca24cc4ae896705ce10c2074c5bf009d01d647c8074819f2fdc3998a188187007c0a840b1863205f443c409b864217bc5b984170485022e0c1840f0401013e00980c30a1602c40b080e9122a)))) (q (q (q (ReplayFast.packedGroup 6 0xc045e982d1114d002609f8013002a002403a84cf0d92004c277809700c2005410f86c300fa0c84039806503b613dc18085050cde2dbc09785f315f21f043e58d0f0ee604d459687d50a260404050847d07ea12dc23b80c9118201a4712407d80fa25844f481a9131d01f62678221047e2be2032c2f500ca0e9a03ac13f00c201f403a801309de025c00a821f05f2095c2bd80330cda14145e9833d0666113c2bc884b0efa14ca03ec01300c2172c1ab407584a627ea030c0150026002409f8074801319bc282811d0d8610ac6b9848d08e20f041e1806100120db42bb90250f7d01d6009801502de01d441285bf17a607dc2e182fb046501d60b784f300ea05bc4e480150cde1414009821f05f22f4c19e83330af6172c2bc856d018d01d6170881f138901960dc8715025500560328015002616fc4fc816f138e082c2e5897a80cb0054032807500fa004c04a87550ee602a423e8509023e1b0c2158d7301c20f041e187eb015a2cf470284af0aee0d02054c013027e16fc28a8401085e251a04ac28d05aa004c2df8193012a11e4066409588f2172c4b6407d80ea004c0328015027e16fc27484350a12047c10f816f0d8624f44e2824109e610042688d73050e144c1e187970f3202b438f86fb1bb6037478b8d4f0ad626f4310847d1bc901d6032801502de004c2df813f010201f42e5820b126a01d44ba4081928e01d44f4407d938201d449e4077959e1452032c16f0a16054403b8013002a16fc03e8065002a004c2df811d0d8602042e2809512f214140fe8d73131e0f04190815e812b100404a405d87a20f0c02e4095802a004c2df8081117a1d543b9828d09ee0b5438981010a2a11f4009850501fa3772040c4f7117a1d543b98851025d01f61e6801480ef0054009816f12ae20341e6896f00fa24f42688075138216fc4e281ff0802341c4c287970e3e376c06e8f87051626f423e858500ee226203ec5050026005410f816f0d8604742df89c503fe10044c2807d1ae617141e083150fd614c431c8f7b1c6a0f4c49189bd053a0a1c092407d82de004c00a85bf138a0be43df80dd201e2704317823080bb3e1c245835107de01a41b5836c802b0054267805d00fa0bd400987bf01ba020459780130b6e02544c883210fba057a04ac013040a170c4fc40818026133c0b789c71dce1f2c3b98d070b86271203ec015099e004c03e808112923f344f5860313aa13cc1fe85130ff207044b182fd08f226da040c01500fa017400981b105f617240ba407d802605bc073893c802b01740b789c913fe0b54146807d1326004c00a8965010222f4188862705621d441078163045500560098321002a17c42e4815e810301744a5807d132606e419089ff02de272416a8965015205640508f2d1c563dd203ec9ff02de272417f8dc50ea21d5438f877302f6004c09f8483129608e46ed80dd1f0e10644eb405d82de0254009805d12f601f434789f90a0a0b3433c867f087901f603e89c680bb025426780810c5601744338877027e38ac4aa405d812a3b9c3e3873d0f9a18ac04082e10d7a087c0b7896f027e38ac4ab82871356017408d82111fae07143a54095810204fc0b789c913fe0a3416a897d0102259408d84f7060222f405487130ea21d5405081010ee6004c0bd899300e602cc25185051c5626e410886f1036a02542f7820b13f502ce4ff885113da05bc4e4828d05aa087c0ae841908fa275c282842b08ea3a6415780b282f705bc0fc89c8810305bc2418081127a25244a581e70c560a34733868310e624ea040c16f11d208ec733865f01023f3400980e702f6090c04389b682f718ac773828d08721f1c155873d0df608b40d2869a810302040b7823b1cce197c47489c913fe02dc1ed8f3f020226e40bd8f2120b5039e7e689c71382222c30189bc810305bc040893d126e25240d9894a810308ec0b788e901ce091404086bd02323b9c3e087cd0eae09240db896e849300a445342459f9a05bc120824308720bfc23c898a848711e44f5424188f22702073c16f01cd08ee0b78dd0836f26140db89aa83cf079c49e416f802608ec0b7809903720bac18b88f302eb16dc0af416f80260f2c5d3816f02ea007c4b589a70d1e268a0b7c013029205d40b780450802251c4fc8fcd111627a430189d282df05140ba81db09ee05bc0ba897d041227ea0b7c4cf20c6144c0b7897a847b06e4175802111dd08ee11d83cb002508ee0a28149090608ec11e8175131e2e9c0828241132108f6101823c84833b9c11fc87f0f9508f611d802502ea268c4b0823d174e27e211ec7291dcd08ee241817513f6264c46a89648473252c4ff807513d906de0db8304833f15042a5861081fb17142d987ea818f13b404b80330f7e212c07e8d5d09261df423d84bd018e067a11bcfa51bb508d610882811a7908ce4ab811b12de272435e89851b321cac6898fe104222be454f40578b32105c04b877506a212646cf802d00ae08dc68f4221840a262a045c4cf04420c9c364808b0a260f2418187e50fb62c044034221928e1a4c4a6421b828a2722109c20b0b9625a2100c20b13f903e607c895683f30b544ff8965015602a20f3c933129621bc4a441e58bca1f920f1c20b12d5012e00a831f016e012a0e3c6f7126d022e3ca8d0901162c044e5894d038e280a045c7a10eae) (ReplayFast.packedGroup 6 0x4ec28880dd0f3203dc7c386fb140227641fe85bf13fa0a3c06e84ed0c4208a404d8d4e813b005400489ef02e234944b3409b95e20f64644408d939226e413f8010810b13d404084cf0109022e01981850f9d021628887971a261d640198948810300cc4a5407980f224f203fc4f50a221e5c39d8033127624f449a82ed0da61884081407985aa00cc06a813680ef00cc04a405d8e763e1c1178f7a80af1a4c4d1404583720c6407840338066011402b84cf027e259202bc0450026022c040869300ae170c09f807e80af04fc4b040458066007c009804500f2017420b85c300ae01dc26789a712fa275c1fe808c80ef00cc00f808b002601742e18a73008a01e402b808109ea01dc44180a90a260ff44cd40778116081c02280790026017402b80150b86020427a897100ee25b202ec0790102022c181803309ea007c0098015010a128426789a713f60b5402e81dd1022082c2ed80a112fa37341cf882a810b01e40458033010213d400f8013002a1a4c4d182d5015201744da808500ef088c03b40798102022c0198013003e026c03c85c3013a081c4b5409d80260204019808b013601e42e18045040e0272054c30309ea09fc4418dcd00e2404204ec97d12ea1be457c812308fa1f0404e897080f3118c27a801f134627ec03c89e88137118c349408b8066020427a80130292011400a89c9099e04fc4ab808b00ba12344de83fd0a261e5411181de8117133c00f899909ea270403ccaf90f82025c3e54033803e004c2e58033008a16fc045864100f2268c4bc805d085612344e9905307fa0f640b28c8880f3083403c408b80f2004c2e585bf0116132c097408b80f2004c2e585bf084e02043498079802604fc02285bf010213d40a48957138a0c3c03c848d15da100474e85db0b6612843eb8d8f107a1bf4080809a810b275c06589d2810300240408a030292272c44d8009027e259c27b801f135205244e582d50026170c1e48f9c8103052403ec0091396004c2df85cb074901de1fe8d44808b00240228149003e01dc4d389a9134a0efc4cc4077827e052403b84f5003e004c00a807d12c6271c4ff80cb099e27e420b808100ba27541fe851301721e5411189b6810327fc4f58657103a2be40a08cf880fb052403b801500fa020416a83031f8e07640d8874f12ca088c4dc40818292004c4e4805d111626f203ec4f508c601f416a8303051a07840ae848113d901f64e4900f0df2270203bc1490012280c50089cb10de04fc4b34045808a004c0a4801f0b9626644b5820b0b7e268a022c2f909e20054004801300e605243df85cb027e009c03b80450b7e1714075836d15e6056c31c8453030201f41fd82d5002a06041468f8d1b9901f600a8957138a176c6c781f3020203fc0e94045802616fc03b8009002604fc01385cb0292087c5798f0b0a5217d403c83fb060637143aa877310a201146c689e880f3255c04289c480ef0024009813f004e05245008967139622f43aa877310a227bc2df83c90a2a01745a0402580d6069a00ac015028a05e401281450029018e4a58fb313d9018604089f8808b004c1fa841100ed00960128061002a02bc03c8013008a018c0f2816880c70054057800909ea170c0454045802a02bc030802500f2004c27a807d09a2018c2898045124e08142df8622808b170c2e5804480fb252c2df81c680f30c3410f893d0bca2c0400984d1162239a43e980cf07ea11f438f89bd1bb61dfc06e88e50321018e08c82d5061a1e543cb87a10e3e1d5c6ed81ad06510186030800905ee0052030c013001200540578061004a25347e689ef09ce0bfc0d88a01002a02bc170821f001210ac32e848d0ea23c9442b832880c300240098a03002a051405689ca804b04fc00ac01512a2018400a8025002601f40318965099e02a4499860300f102a600a8061004a01f40318965099e004c0a48957040a07844b0896300ae01e6067895880c70c340098079126613442f28b110802018a03ec95312ba01f44b28af906621f0203ec95d12a601e44998fb306621c7203cc013029203bc4ab40638b7e2582030c061002b01e400a806300f9025e061901c80c7133c08284f700261fd40548937012e139c0768ebf01ba060c7c38991130e123403140a9802605244c280cb054a263a04ec0c3017501f600a80790026264c03e893709a22bb42df898e812f134408284f7131603b47d9407d802605244c285bf0426263a00ac01500f3027c03c802500fa133c009800913523f344f78603013a276203ec07d00f200942678013001225344d48149139621bc5008d99013a1cac4ec8d1300ae213a03ec079099e025a03cc09f00f201f405440ad8b96287a054c4d1012f002446a89fc80f3027c03c80958012253203cc09f00f201f600980090b7e280a03cc14900f201f202ec0970822017203ec009155e177c0df8401033501e6004892a809b01344a940758012280c4d48ee7140101860048966802b2654004c01f00c2236c0048105002a018400980090835018600f806080cb06e419080b703de0f6c1378e6680c300244d1800900c200544d382db09e6207a030c0091346005400985cb0012078a00ac16f133200260048ffd00290026004823a809b3f344ae4009802a01840098009027e03cc2e18079002a0184009800901e616fc2e1804d02de)) (q (ReplayFast.packedGroup 6 0x3b400485c312d61ff401682e706261a6409986e7112a3e4428980490f2a043c0004009801200b400a80ad002226641818d2505662c22004c02d002a02b400880091536349454c8857067100b60088013004a16fc4d34025805a0514012402d803a00444d189530212009a012c011004e009426880571331009e00880331271009600489a8803b00244d480118022009c00e8025005a13d4009847d07e6139c00a84d10856010c3e9872b0ea21e5c289804707fa25646928145135a064c4de402d803a004c013801108fa00941f980091682004c27384d10012276432e879709e6036a012c027003a3f34268800913de13d401289cf07fa1ee2012c009004e00747e689ef09ea004435e84d102320dc401289c1060607843f287db206a070424385e30a261e1c1f087b1080a021c33286150e9100960048027003a3f344f784f5002a0b7c2688119028a01340768fb70efe376c4ba807b01be0214202401d804e00740088013005a105c16f84d1023211f400a8009140613d401284350072376c06e80e301be3e1c0c489d7027a0ff44b280790a2500e60048a0309ea134400a871f01da1d444b28d25028a26e40c989c8804b00540098009140613d4019823913da018c23f80ed13ae2594012813c805b13444fd800914062bb4349821b12c9009e008801d004e020417084cf002611f401980150012253427a802d0d9e2be431089431ef6139c215893f1eae414c22c83fd0072144c09e87951266343c68488590d2e2b32016c0090066253427a80150f821f2c3e687730eae144c061809b126624f4692808a804f02040198013012a13d417084cf002a252401387591a4a1f043e5809712650076019801d05da004c2e584ed0b7e00b47f58fef0da63b5c07d86210066010401d81650412313c07289e88083251c1048934805b005400985cb003a16fc05484d1028a004402082df00ba0184176831308fa00b410489d3090a27e2016c5c500e61b047c38f7b02e618e4034812101a2034c2a0890d06d200b2030c97915da253a02ec4d100122d044fe8f8702ee341a020c4d100660024419814520322bb4030403b92da08d44ba4027812a0afc49d8949042239dc14184850fa6017449f401d80fa00ec00985cb003a009c2df804109a201bc07b80dd0a8e09fc03389b480df134418182d50d7e019c4bc89b513d208440c9827f01ca072411b4041813a0072013c07d003a0b5401d82870f9e1d543b984f51b9a0a7401980150a16054405b8c3f004e1344038401d802600ec03e84f5002200cc49e84d105be00742df80410c8203dc7bd80dd03960222020c4d100660644093871d1a1226ac7d489c4803b004c276900f085610d414e828700260f1c23e8033002a075c2858151026202dc61f813d003a024c1ad8907185632d4603806f071e0104386826480cf1344349403b8066005428580ae804f004c2e580330b7e251c49e803307ed004600a802700ce01d435f84f500ee046426882df0a221e5401d8011014a0c241088e690e8a17540da834f014d004627a84d10a221e5c38f8fb31a26004c04687591f4600444e083c5138d00ee03b84d100ea13d428887970e3e376c06e8fb30f361eb43ca82df02321afc03380270026005403f85bf014a0c241088e690e8a17540da834f12ba3fac01d40a5828a255203fc07709a201d427a85110f2e1c7c6ed80dd1f661e843ab802700fe3c340c989c701ee270203fc0130b9626ac4b6820b0b7e26d203bc0670136009c033807500ee13d405283090066252c03f893c814b13d40198a29144e0c0c03fc18510d501de019809b013a24f203ac02700ce01dc16f84d1001226ec4b3814509e6272c42b82c280cf009c033807f00ea01fc18784f70066005449d8483129614447348f3b05c21e5444185d50142097c49e81b51cf501fe27b811b09a20b7c0b8813b0a22038c06f8079810a1e5203ac067004e004c27680150b9600cc49d893505ba027449e807f0626132c3a189431fd62522033c4f7004e004c019800900ce025426881710a221e5c50189ef1a26139c32e807480cf004c00485cb00ee134416f8171027603744dd884712fe27bc07b8f870b7e0f2450089d9016227f2013c02709ea01e408c84d105be14443ca87970e3e376c7d980e301be021403380a5028a029e19d8964814b005427a811909a20b7c3ca87970e3e3ecc6ed80e301be021469289570fc62592033c02709ea01e408c84d105be14443ca87970e3e3ecc6ed80e301be021400985cb014a16fc7f780151a4a019a052c013004e13d403c811909a20b7c28887950f2e1c7c7d98ddb01c6037c04280dd0f361eb405285bf028a00ee009895d12c625847c38959079e176c01d40a5802a009c27a80790232134416f85110f2a1e5c38f8fb31bb6038c06f80850f421d5c69280a712ad02166848d0f0d7e0c3c44a8ee1159a055c052407980f2021404dc0330135021600a80790152009c27a80330166009c054808481670a5c7dc879509061442057cd2502a101e605480270066120c03c40ad80663742054c0130b9600cc49a85bf0805027601980130b9624d410585bf128d026e0a28932804f01dc04d809d0026139c26880150012280c3018d2513b2009c445851101d2280204ec09d00ed026e03b809d002a004c2e582df09a200246928967004e) (ReplayFast.packedGroup 6 0xe4402e40ed87fe0172075c38b00b903a61c4805c81cf0e5402e40e5870a017206fc38300b9036e1bf805c81b30df402e40d786f60172062c37900b9030e1bb805c81830dcc02e40bd872e017205cc39300b902de2c2805c816b051c02540a384c206f2049c093014502ce1c3805c81473bcc051403b822a02d40be803a8107020c705404989aa137402440a3812e02cc051807300e1028e10280a281672e9c03e80b9013902b619487511a263f9c26a808881472e9c03e40938016141424880ba801b00641544007800e003403640658afe15cc03f404d828e02ba004c009077a017201fc909087900ae0158129138d00ae14882891355009618f80b7028e012c0388145027e3cfc2838f530222042c00584170b86023c09e80c9012603d401f8e450062017405685bb004a1da4026402580e23de415c82c70192019475c8f8101be009425f802b03e50196056807105360194246805718b2315c1f28c3080cb3f94032858d0049024e20e80c900d6031201cc3bb0072017203fc3b701b6017202fc07d09be1404061852280bb017c4de814f00b9017e106805e8023082c3a787511a1e0042039c5c30015004627d830100222cb202fc00b13a6170c0f5402385b60c0c194874f09fa1c4c3a8871f202e137421c802280af01bc03d80e50111014e2e5800a805700ac6f0826b00be3e3c2bf857d0072014c2838471095a141c291805c80a7045c06c847109fe0172015cde104d6017c70e81d11afa149c0158823095612e425d84ff0a0e39b43d480d71aba09e434a805300ae0a8453b80e706c5015e057852706260ba414c8d3905a639ac810901b06a23d32029c0af0a5e149c14f8053096a1732029c0af0a4e14c47c2865a805709ac02f8d491c3a38146be81d1095a036408b80530056051414d405384d6017c06c8117085635f429381d11a92378446f869508a201cc1b1402b80da00ac0188091028e0f7c0578f4c809f105c005404d997632d41b98cc0806f137401b80a28037006c005404785b60b9402b40418b7a12fc46c403f87e2389201cc0e901da03ac0778c16804f053c013401d803a1502013c039004e00fc28f800a804f024c0a280a5004e01d406582e1029200fc32f8acd0fa6344c0208fdf008d010601f865f159a1f4c68980b3019500e60a48027017a0514065804d008200e47db807e809b009c03a804d0fa600fc32f86d6809b02f417581b90626008402980cb007e1d6c68980c1009a0b847e7804f10da1b3433a862b008d03067d680ca817b051401f80270196197c05e80a4804f009c1eb80f7007e1a0433d80b0804f0c4c01f86810cf61b0c13480270bde05ac196888f0182067a013c0af007e09b401380f6817b01bc04e807505961e2a013c03f06260bac0dc8ae91a6602f42ba88f3047a009c70f403f829e02bc03380fb01e600fc14b875b028a018403c807b014a060c03a4017901e063400b40fb8d4603dc0dc82eb06320084029803f0d86131429f854f017a23ca01fc14f015e051401f80f300ce0294262824b00e903ce0a780cd829201ba049c75b00f500fe005807306320cbc15b827303da09d417683d70eb603ec20b818b007e024c064403f80e607b406680f3007e01ac44f403f882e3cac3f0803f01fe06840d78c8e8127024c44f40ff8f7a069465c83e5187903ee0a780f7813a082403840f386323a7a066c1e91c510116104809c80770c6410c403380660114186803a80670c0c17f8032816734a4030406580ca32bc6588393196501960328cbd0712330a032c38d070e32fa025c04b028a0332025c0b3013a0194300804a818f0c0c03a4065816e019405980c7013902ce10580f280cb03cc03280b281e7051403e40a38bba3b8c6c78e8d01461f4a078c9fd131e027c4b040ef81da0df461140ed81d203ac1c9837b183103ae1cb8395066d03a61a28ce307320e0c67240e782c20542071c24f042a0a82070c31d07d9036e06d88690fe60d7a06fc247111a0a8206dc86901b60e2c1b98c1881b7303c1bf8cce81ab037430e40bb89c202ea069c3b900e103464a3814b00e1033e11387b6819b01f41028096819702bc03340c787b60c8c0dc8f7880b7016c3c540c3882a002a05dc4150a4502ae04280ab011902e60fe80968167082c04e40b1887a002a000c001174902be000832a815b00046fb40a9800237ba053c00116a50296000895e813b00044bb409b8002294204bc001131902560008a92811b000453f408b80022ada044c00113cd021e0008a8a810b000452c40818002299a03fc00114c901f600089c280f700044d04079800220a203bc001136501d600089f680e300044f8406f80022512033c00113e9018600089f280bb00044e84057800229d2028c00114f5013e0008a34809b00045124049800228ea023c001148901160008a828087000454840418002290a01dc001155900e60008abc8067000454a402d861e13f420987d30e562b3409a865f0669009e2de80210089009625f801f858207d200ec6c50d8e0cfa005c0010015005600087770015004e1908e2080230d3409a40098686066400481a307163362004c397164d000600f8009028a007427a8027005a0b9c268801300221ff44a9830f01da00044cf8051009e05b427386cb0ace1a344d240018022254c00e84f5004e134400a80250026))) (q (q (ReplayFast.packedGroup 6 0x1ba00ec0af00ce000402d8070801f02bc03384dd05ce026401280a50002041c03840098642070a000c00b0002170c04b81fb013900060658063009e01cc0a4806f11f2002400086ab0c221ffc2f6800e800300240008063009e01cc1898021007600f43bd8611058e0ae42c9858d0d4a3eec00e403d80c600ec24680cb00e6052403785a70c161ac4345855501aa117a01dc06300e623e40a4805700de032c75f87270f9a01ec57c80888013018c000804f00e60524037831311f2032c78982b90ef6169c2f6860b0012003c35d86b3091a11a42d58da300fe02fc717400f8ba6010a004c4931c62085a000c00902fe018c01d806308aa032c0428075000200f4020800f1fcd010606584d500921bac028403d80c61154065808500ea0004004817f001e3f9c6d68ecf09aa1884045851f087a087441a400f804a1f047dc80a48003018c004829504fa05fc01380cb001e000401dc3b501610006023806300fa0004056400f80c6032c02780410dd60ed403780570c3900260318081052a021c2f6860b011a002401d8f2b001e1ab40ca85191dae0892007c063052a013c3b280391f8209e4018800e8013018c04080870b4e182c04685ed052a0c6402780af092606ec025821d04f6043401e800900d6020c034403d80c60a540138025015e35dc1ee8e41007a053429b408d8cee018a043c08700c60204027861106321aac0ca808c810f018c027834a8103018c04086750bda0672040c0630632021c040808d8b26182c1b0408180c60c64043804f01021842043c66b1fb1020625f85570a65018e03180731dbe018c2f78019812e021c01280a51b321cac00c80ca80c701d40408073019a018c03980cb05ce3eb43e9872b011a3b8444a83130baa02840fa81b51d361f0412f8076811b13f43e9872b112a023473c8060811b00940554087829201ca031ce2b00c50216013807c80c701cc0318025014a009c04f809681030094052407380fa01cc103809c80e701cc1068070809b00940a8404b9fea1ac2012c04b00e20514012807d012e002c2e181fd01390006063830105fe0bf400088e708aa0212019c0d3018900a6014854b0642169407186e08053152c2264001813602340148001004a02bc09f8145015201f403a803300de0b643c285e5075e0252000c8c5019e000409f806f009a010e05a8088800300040a280250066013409f806f05ce020413e804300f90206012831b04e10136026806680870ca43a78d0900ea2c0404b40018196024c07880a9014e03cc014800100860b6c05c87170101010e0439017008502e601480f1014e03cc039800105b6024c05483290ea2344c36784d501720142079c0f100f9029e078807d01e2119c04980290112029c054901700c103c628280f081032574314808081e3364448f85bb001500a6057802881c715b45d0859a816703cc06080b281bb038c15140d381a6030406d8c1281a7306c0758cd081a332fc65780c3196d031666b8c21018a339a05bc42b09ce13743158d2905063aa43e380dd0df63e1c22d80b70701033e0258012816b3f3403d4029805204fc03782e7004a025c36a8099028a02a403e82ff058900a60a3806680333eb40374013805200640298961002627ec0388023003325e405a8420802702d44e280710016024400c85cb12f207f44c780fd002502d60a78070803300640694029828e01c200cc9fb138a0c04068801906021b5404c89f90872268c03884130e561d4446b802909f609f44da8135063a3cf200cc9c50daa02644fc89e90522405a006c019001a261204cc093012302444b3814700e90246005809112fe02642e189fc8133018c10689ca8123018c4e58201016a280404c8a03019e25347d687510121033e0a58074816b01d4438800a8123018c4e5809111ad026600580990b7e27f204cc0630416272a048c0630522272a031c14f00e9017e15a8dfe805b0c640dc8f2c8047002c098830f004600b4031814f00be1f6c77085c30122191438e874f0f82033c75f40918daa176c07840638046052c0a7805f0016170c10689468047052c03180b50296018c49c800b0132008c04881cc80c7002c031802301ea170c10689a281eb0c3c27e813101ea381c36e40f58016026404886d50bb6170c0784091842a0bbc01081b901220c640e781d480c71374173814f0016170c08389c4805b052c031893b1f9a00b44d8406385c2018c0a7826700bd018e0a58063016b053c49e4063829613fc27e800b088e064c031874f1586342475d89468047002c0a58023016a0af44a488710922251c102893704ee077c3a788d6816b002c0a5893b1f5a170c3e98ebb1369008e27e83270d12111c49d802b0045018e0058053029602d44ff84970b86018c4fd871d0e3e34243a88193137209547cd8a02816b002c0a5848901ea170c07b8943128e135457c86310f8221dc49d820504aa24dc05a894d0c8a24ca07bcfcd1d3627a43e087cd0eae064c10289b1016a262c12a895d0c8a27ba07ac9491f9a27aa02fc05f138e03d41fc405f829624f402989c91f9a270424480531392052c49e8fcd138220340a389570306017c4e540f5829624f402989c9001610542708fcd1382125c5a8802d139502e60fe8086816732740c68c84801f003c49280b9016603ce64c818d190101762c4805c81df) (ReplayFast.packedGroup 5 0x400b804f000e3964019400180360124000803b001d001e022858f0b2a0102000c001076200a42d185c3000e005405f85bf0fc2152c21e85af0f6a15cc02e40018092005c000803700a2007402b400180760002007c0130049001e00f8007002a00441d6800f017e00c4008806d005200dc6d885ff00aa396402f80dd0a65001e00381550019001e00f8049000e004402d802100aa023c02184bd003210f40064021802e007c0248059005e01b4816801100520054016802a803f152c01080bf03e6061c2b98319003d008625f854f0041009e0138060802f005c00e803d002d010621e859c807b00ec0204017807a421c00b8d63059100f600b8d630449005e2b8803b007a154400b403d8b4200f42cf401786de358c00b403d805200f2034c571124501860098060808b01140054047805216fc023406799ce33b40748cd080c7304c05e8cdc80c300ec00e802480b701842358e1b0099016602d892480af015c02c406188d6018402bc057018203a4676406188d6016666b805919e9016e02d80b301d2036463f404d80c6013403080db184d018e67a8ce701ca3082030c0d90099015e66b8cd101b23372015c2a10056015c068405d814603e202bc2a10056015a02dc1a5016501660618ce680af015c06080e91971015e65980d91959014e02c80c880a30eb40188eb2809b33b405e8c1a8097012c6798c2501b633aa025c04b01ce037c673404b9836035c6104049809e0032023d01b1c01000605d8000808b21c400040438e7e0002020c139000100f65618000807713fc000403789120002014c4910001009e2068000804b148c000401389c20002006c013004a03b4012805d00020034005841519e90096000848f0023004400040238fde0002006c001001a004600584ff01750036000800d00161054008801d1dda02442ed80ed19ed0076247800080230004300856d0022123c491401181260082006c44f000200343008010802b053c0004011803a1b54280809900510036000848f0002002c00e8501002a051c0a7814b082a18045b0800d0b9216dc07082030fea26444c28951126e264c4c182db002100862b68d66803b0004048814f028e007410280f8803b00040a3814f12a2261410589690046014c4c9401b828e000200cc00109fe15f42bf847a801f052c00040098a4200060398149015e019c037800100e2003c030804d003201ec69487c11a1e002c01280a500f23f340c1808900ea366404b802700ee02dc1ac8008803300940528079015e019c037800100e20064048875b006e01dc04b801d1f6e027200cc019000201c400d80448023004482d400f801e)) (q (ReplayFast.packedGroup 4 0x9c00080030092388c006836f0c21000e0248003000200146738067001a02fc622860b07ce33ba002c0490006000402b80bf001a182c003812c80070004018804900463aca000c011001200040018c2101d2304c2c1804d004639646b1853c800702f40778cd7004639640d58c88800300046138c21002200a40018923000a306c1288bed07ce182c61440058002309c00880290016000c4918ae31842054c1b2800f01a5000e610856d0ae230a41f18c1a800300440a98003177a33d4000800b002614c400240138052059c007c03b007d00060088029006615c400580010a561682001c011001e000c014803300d215c4075825118860f9c3058cde8007004406d80030052065c64f85731be1003e00580eb00c600445ed804d02a600ec23283d4800735b400180231d89001e06083e307ca3102000c00d001e000400b8007009e012a003c00f0002005c02780070071003e004801d000b001400080170099001600a800d000e013c0148001002e00142b68df10065001600680070052004c6f8856f0ae600dc76280051bbe00d4023804f001e00040c782a1054603748108c79069207c4089805280270034003804f001e000400b801300ca10f2009c1430026036c0758197192d004e0098bf5031a2ff2009c3e301823042007c00d006e) (ReplayFast.packedGroup 0 0x16))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28200 : (runProg 6 (evenMask 217) (s28200,get4 s28200 0) p28200).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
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
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h39 h64 h72 h76 h80 h88 h103 h107 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u43 := (R u107 Z2189 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s28200 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4071 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5055 u12 12) u76 76),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨(R u39 Z2038 39),Z6812,(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2840⟩,⟨⟨Z267,Z4219,Z267,Z267⟩,⟨(R u20 Z1415 20),Z5531,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2254,Z7525,Z2254,Z2254⟩,Z3043⟩,⟨⟨Z512,Z4612,Z512,Z512⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z7832 u64 64) u128 128),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3339⟩,⟨⟨Z981,(R (R Z4966 u12 12) u76 76),Z981,Z981⟩,⟨Z1826,Z6541,Z1826,Z1826⟩,Z2626,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4093 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1310,Z5113,Z1310,Z1310⟩,⟨(R Z2077 u103 103),(R (R Z6862 u64 64) u128 128),(R Z2077 u103 103),(R Z2077 u103 103)⟩,Z2946⟩,⟨⟨Z300,Z4364,Z300,Z300⟩,⟨(R (R Z1464 u76 76) u84 84),Z5668,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 Z2299 45),Z7606,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3080⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4715,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),Z6198,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u80 Z2479 80),Z3454⟩,⟨⟨(R u24 (R u20 Z1000 20) 24),(R (R Z4986 u12 12) u76 76),(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1850,Z6586,Z1850,Z1850⟩,(R Z2678 u84 84),Z3764⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4114 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1349,Z5177,Z1349,Z1349⟩,⟨Z2153,Z7133,Z2153,Z2153⟩,Z2984⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z4435,(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨(R u93 Z1490 93),Z5954,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R (R Z7711 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u80 Z806 80),(R (R Z4912 u12 12) u76 76),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6378,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2520 113),Z3572⟩,⟨⟨(R u93 Z1083 93),(R (R Z5005 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1905 109),(R (R Z6628 u64 64) u128 128),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u118 Z2775 118),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1380,Z5284,Z1380,Z1380⟩,⟨Z2187,Z7249,Z2187,Z2187⟩,Z3000⟩,⟨⟨Z466,Z4548,Z466,Z466⟩,⟨(R u29 Z1507 29),Z6016,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),(R (R Z7767 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4933 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1762,Z6436,Z1762,Z1762⟩,(R u49 Z2576 49),Z3642⟩,⟨⟨(R u24 Z1155 24),(R (R Z5026 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u39 Z1980 39),(R (R Z6700 u64 64) u128 128),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u39 Z2801 39),(R (R Z4050 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4075 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z1214 20) 24),Z5064,(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2047,Z6839,Z2047,Z2047⟩,(R (R Z2861 u54 54) u64 64)⟩,⟨⟨(R u72 Z276 72),Z4247,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u20 Z1422 20),Z5557,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u107 Z2269 107),(R (R Z7545 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3052⟩,⟨⟨Z550,Z4620,Z550,Z550⟩,⟨(R u29 Z1566 29),Z6134,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u109 Z2424 109),Z3373⟩,⟨⟨(R Z986 u84 84),(R (R Z4970 u12 12) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,Z6554,Z1830,Z1830⟩,(R u20 Z2647 20),Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4101 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,Z5136,Z1327,Z1327⟩,⟨(R Z2107 u43 43),(R (R Z6880 u64 64) u128 128),(R Z2107 u43 43),(R Z2107 u43 43)⟩,Z2958⟩,⟨⟨(R u39 Z318 39),Z4379,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u29 Z1472 29),Z5736,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),(R (R Z7622 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3092⟩,⟨⟨(R Z695 u16 16),Z4723,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6232 u64 64) u128 128),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2507 113),Z3460⟩,⟨⟨(R u20 Z1004 20),(R (R Z4990 u12 12) u76 76),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1855,Z6596,Z1855,Z1855⟩,(R u118 (R u113 Z2713 113) 118),Z3823⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4118 u12 12) u76 76),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1355,Z5188,Z1355,Z1355⟩,⟨Z2159,(R (R Z7157 u64 64) u128 128),Z2159,Z2159⟩,Z2988⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4459,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨(R u93 Z1494 93),Z5980,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R (R Z7731 u64 64) u128 128),Z2329,Z2329⟩,Z3158⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R (R Z4918 u12 12) u76 76),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1730,(R (R Z6400 u64 64) u128 128),Z1730,Z1730⟩,(R u49 Z2532 49),Z3595⟩,⟨⟨Z1101,(R (R Z5010 u12 12) u76 76),Z1101,Z1101⟩,⟨Z1937,Z6648,Z1937,Z1937⟩,(R u118 Z2779 118),Z3877⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4179,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1390,Z5307,Z1390,Z1390⟩,⟨(R u107 Z2223 107),(R (R Z7282 u64 64) u128 128),(R u107 Z2223 107),(R u107 Z2223 107)⟩,(R u107 Z3028 107)⟩,⟨⟨Z491,Z4556,Z491,Z491⟩,⟨(R u93 Z1527 93),Z6032,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z7776,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3263⟩,⟨⟨Z926,(R (R Z4952 u12 12) u76 76),Z926,Z926⟩,⟨(R u107 Z1799 107),Z6498,(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u49 Z2590 49),Z3651⟩,⟨⟨Z1187,(R (R Z5038 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u39 Z1993 39),(R (R Z6712 u64 64) u128 128),(R u39 Z1993 39),(R u39 Z1993 39)⟩,Z2817,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4079 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u29 Z1255 29),Z5071,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2069 72),Z6844,(R u72 Z2069 72),(R u72 Z2069 72)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u72 Z285 72),Z4318,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u20 Z1431 20),Z5578,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u107 Z2274 107),Z7582,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3060⟩,⟨⟨(R u107 Z556 107),Z4663,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u93 Z1580 93),Z6146,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2458 u16 16) u64 64),Z3385⟩,⟨⟨(R u20 Z992 20),(R (R Z4976 u12 12) u76 76),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1834,(R (R Z6568 u64 64) u128 128),Z1834,Z1834⟩,Z2662,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4106 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1333,Z5156,Z1333,Z1333⟩,⟨(R u109 (R u107 Z2121 107) 109),Z7042,(R u109 (R u107 Z2121 107) 109),(R u109 (R u107 Z2121 107) 109)⟩,Z2965⟩,⟨⟨(R u72 Z329 72),Z4388,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1477 29),Z5751,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2316 109),Z7690,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3099 u128 128)⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨Z1659,Z6258,Z1659,Z1659⟩,(R u113 Z2512 113),Z3467⟩,⟨⟨(R u24 (R u20 Z1008 20) 24),(R (R Z4995 u12 12) u76 76),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1864,Z6604,Z1864,Z1864⟩,(R u118 Z2764 118),Z3850⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1359,Z5230,Z1359,Z1359⟩,⟨Z2177,Z7216,Z2177,Z2177⟩,Z2992⟩,⟨⟨(R u65 Z434 65),Z4510,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1498 93),Z5996,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),(R (R Z7740 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4923 u12 12) u76 76),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1749,Z6412,Z1749,Z1749⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R u118 Z1139 118),(R (R Z5016 u12 12) u76 76),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1949 u54 54),Z6658,(R Z1949 u54 54),(R Z1949 u54 54)⟩,(R u118 Z2783 118),Z3881⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4186,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1407,Z5312,Z1407,Z1407⟩,⟨(R u107 Z2236 107),Z7494,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3032⟩,⟨⟨Z503,Z4588,Z503,Z503⟩,⟨(R u93 Z1532 93),Z6058,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2365 109),Z7797,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3323⟩,⟨⟨(R Z932 u84 84),(R (R Z4956 u12 12) u76 76),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z6512,Z1818,Z1818⟩,(R u113 Z2604 113),Z3675⟩,⟨⟨(R Z1196 u88 88),(R (R Z5047 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u39 Z2001 39),Z6793,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2828,(R (R Z4063 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4084 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1287 93),Z5099,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2073,Z6850,Z2073,Z2073⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z289 72),Z4343,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1452,Z5597,Z1452,Z1452⟩,⟨Z2282,Z7591,Z2282,Z2282⟩,(R Z3073 u64 64)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4703,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),(R (R Z6168 u64 64) u128 128),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u80 Z2468 80),Z3424⟩,⟨⟨(R u24 (R u20 Z996 20) 24),(R (R Z4980 u12 12) u76 76),(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1838,Z6572,Z1838,Z1838⟩,Z2671,Z3760⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4110 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1344,Z5164,Z1344,Z1344⟩,⟨Z2145,Z7091,Z2145,Z2145⟩,Z2978⟩,⟨⟨(R Z352 u103 103),Z4416,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1486 93),Z5812,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z7699,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 Z756 80),(R (R Z4908 u12 12) u76 76),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6352,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2516 113),Z3555⟩,⟨⟨(R u93 Z1070 93),(R (R Z5000 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1868,Z6616,Z1868,Z1868⟩,(R u118 Z2771 118),Z3861⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4148,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1368,Z5253,Z1368,Z1368⟩,⟨Z2183,Z7240,Z2183,Z2183⟩,Z2996⟩,⟨⟨(R u65 Z447 65),Z4535,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1503 29),Z6004,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2337 45),Z7748,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4927 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6422,Z1755,Z1755⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨(R u24 Z1149 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u118 Z1962 118),Z6668,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R u39 Z2793 39),Z3885⟩⟩,⟨⟨⟨Z256,Z4211,Z256,Z256⟩,⟨Z1411,Z5479,Z1411,Z1411⟩,⟨(R u107 Z2240 107),Z7516,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z507 u76 76),Z4604,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1536 93),Z6078,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z7816 u64 64) u128 128),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3331⟩,⟨⟨(R u20 Z941 20),(R (R Z4962 u12 12) u76 76),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z6533,Z1822,Z1822⟩,(R u113 Z2614 113),Z3691⟩,⟨⟨Z1200,(R (R Z5051 u12 12) u76 76),Z1200,Z1200⟩,⟨(R u39 Z2032 39),(R (R Z6805 u64 64) u128 128),(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R Z2836 u103 103),(R (R Z4067 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4072 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5056 u12 12) u76 76),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2041,(R (R Z6817 u64 64) u128 128),Z2041,Z2041⟩,Z2846⟩,⟨⟨(R Z268 u8 8),Z4220,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1417,Z5537,Z1417,Z1417⟩,⟨Z2256,(R (R Z7530 u64 64) u128 128),Z2256,Z2256⟩,(R u107 Z3044 107)⟩,⟨⟨Z524,Z4615,Z524,Z524⟩,⟨(R u29 Z1557 29),Z6118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u109 Z2412 109),Z3351⟩,⟨⟨(R Z983 u84 84),(R (R Z4967 u12 12) u76 76),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z6544,Z1827,Z1827⟩,Z2628,Z3712⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4094 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1311,Z5114,Z1311,Z1311⟩,⟨Z2083,Z6863,Z2083,Z2083⟩,Z2947⟩,⟨⟨Z314,Z4367,Z314,Z314⟩,⟨(R (R Z1465 u76 76) u84 84),Z5701,(R (R Z1465 u76 76) u84 84),(R (R Z1465 u76 76) u84 84)⟩,⟨(R u45 Z2300 45),(R (R Z7611 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3086⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4716,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1595 93),Z6210,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2482 u128 128),Z3455⟩,⟨⟨(R u24 (R u20 Z1001 20) 24),(R (R Z4987 u12 12) u76 76),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1852,Z6588,Z1852,Z1852⟩,(R Z2679 u84 84),Z3773⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4115 u12 12) u76 76),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1350,Z5183,Z1350,Z1350⟩,⟨Z2156,(R (R Z7136 u64 64) u128 128),Z2156,Z2156⟩,Z2985⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4436,(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1491 93),Z5962,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z7712,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u80 Z807 80),(R (R Z4914 u12 12) u76 76),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,Z6386,Z1712,Z1712⟩,(R u113 Z2521 113),Z3575⟩,⟨⟨Z1095,(R (R Z5007 u12 12) u76 76),Z1095,Z1095⟩,⟨(R u109 Z1906 109),Z6630,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u118 Z2776 118),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨Z2188,Z7257,Z2188,Z2188⟩,Z3006⟩,⟨⟨Z476,Z4551,Z476,Z476⟩,⟨(R u29 Z1508 29),(R (R Z6026 u64 64) u128 128),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z7769,(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3259 u128 128)⟩,⟨⟨Z883,(R (R Z4934 u12 12) u76 76),Z883,Z883⟩,⟨Z1763,(R (R Z6446 u64 64) u128 128),Z1763,Z1763⟩,(R u49 Z2578 49),Z3644⟩,⟨⟨(R u24 Z1158 24),(R (R Z5027 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z1983 39),Z6704,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u39 Z2804 39),(R (R Z4051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4076 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1216 24),Z5066,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2056 u8 8),Z6840,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R u118 Z2867 118)⟩,⟨⟨(R u72 Z277 72),Z4248,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u20 Z1424 20),Z5567,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u107 Z2270 107),Z7546,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3054⟩,⟨⟨(R u107 Z551 107),Z4655,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u29 Z1567 29),Z6136,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2435,Z3375⟩,⟨⟨Z988,(R (R Z4972 u12 12) u76 76),Z988,Z988⟩,⟨Z1831,(R (R Z6565 u64 64) u128 128),Z1831,Z1831⟩,Z2649,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4103 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1328,Z5146,Z1328,Z1328⟩,⟨(R u109 (R u107 Z2110 107) 109),(R (R Z6991 u64 64) u128 128),(R u109 (R u107 Z2110 107) 109),(R u109 (R u107 Z2110 107) 109)⟩,Z2959⟩,⟨⟨(R u39 Z320 39),Z4380,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u29 Z1473 29),Z5737,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),(R (R Z7629 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3093⟩,⟨⟨(R u80 Z708 80),Z4724,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1638 80),Z6238,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u113 Z2508 113),Z3462⟩,⟨⟨(R u20 Z1005 20),(R (R Z4991 u12 12) u76 76),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1858,(R (R Z6598 u64 64) u128 128),Z1858,Z1858⟩,(R u118 (R u113 Z2714 113) 118),Z3826⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4119 u12 12) u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1356,Z5189,Z1356,Z1356⟩,⟨Z2162,(R (R Z7169 u64 64) u128 128),Z2162,Z2162⟩,Z2989⟩,⟨⟨(R u1 Z408 1),Z4466,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1495 93),Z5986,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z7733,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z4919 u12 12) u76 76),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1734,Z6406,Z1734,Z1734⟩,(R u118 (R u113 Z2549 113) 118),Z3596⟩,⟨⟨(R u24 Z1107 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1945 u54 54),(R (R Z6650 u64 64) u128 128),(R Z1945 u54 54),(R Z1945 u54 54)⟩,(R u118 Z2780 118),Z3878⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4180,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1394,Z5309,Z1394,Z1394⟩,⟨(R u107 Z2224 107),(R (R Z7291 u64 64) u128 128),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3029⟩,⟨⟨Z492,Z4575,Z492,Z492⟩,⟨(R u93 Z1528 93),Z6046,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),(R (R Z7781 u64 64) u128 128),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3317⟩,⟨⟨Z927,(R (R Z4953 u12 12) u76 76),Z927,Z927⟩,⟨(R u107 Z1800 107),Z6500,(R u107 Z1800 107),(R u107 Z1800 107)⟩,(R u49 Z2591 49),Z3671⟩,⟨⟨Z1191,(R (R Z5039 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u39 Z1996 39),Z6739,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2818,(R (R Z4056 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4080 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1278,Z5072,Z1278,Z1278⟩,⟨Z2070,(R (R Z6847 u64 64) u128 128),Z2070,Z2070⟩,(R u49 Z2902 49)⟩,⟨⟨(R u72 Z286 72),Z4324,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1440,Z5579,Z1440,Z1440⟩,⟨(R u107 Z2276 107),Z7586,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3062⟩,⟨⟨(R u107 Z557 107),Z4667,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u93 Z1581 93),Z6148,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2459 u16 16) u64 64),Z3417⟩,⟨⟨(R u20 Z993 20),(R (R Z4977 u12 12) u76 76),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1835,Z6569,Z1835,Z1835⟩,Z2665,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4107 u12 12) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1335,Z5158,Z1335,Z1335⟩,⟨(R u109 (R u107 Z2122 107) 109),Z7045,(R u109 (R u107 Z2122 107) 109),(R u109 (R u107 Z2122 107) 109)⟩,Z2973⟩,⟨⟨(R u72 Z331 72),Z4410,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u29 Z1483 29),Z5772,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z7691,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z746 u16 16),(R (R Z4904 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6270,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2513 113),Z3489⟩,⟨⟨(R u20 Z1009 20),(R (R Z4997 u12 12) u76 76),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1865,Z6606,Z1865,Z1865⟩,(R u118 Z2768 118),Z3854⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4132,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1360,Z5231,Z1360,Z1360⟩,⟨Z2178,(R (R Z7226 u64 64) u128 128),Z2178,Z2178⟩,Z2993⟩,⟨⟨(R u65 Z440 65),Z4516,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1499 93),Z5998,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z7741,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4924 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1750,Z6414,Z1750,Z1750⟩,(R u118 (R u113 Z2553 113) 118),Z3616⟩,⟨⟨(R u118 Z1140 118),(R (R Z5017 u12 12) u76 76),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),Z6660,(R u118 Z1953 118),(R u118 Z1953 118)⟩,(R u118 Z2785 118),Z3882⟩⟩,⟨⟨⟨Z244,Z4188,Z244,Z244⟩,⟨Z1408,Z5441,Z1408,Z1408⟩,⟨(R u107 Z2237 107),Z7495,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z504,Z4595,Z504,Z504⟩,⟨(R u93 Z1533 93),Z6066,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z7802 u64 64) u128 128),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3325⟩,⟨⟨(R Z933 u84 84),(R (R Z4957 u12 12) u76 76),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,Z6518,Z1819,Z1819⟩,(R u113 Z2605 113),Z3677⟩,⟨⟨(R Z1197 u88 88),(R (R Z5048 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u39 Z2003 39),Z6795,(R u39 Z2003 39),(R u39 Z2003 39)⟩,Z2831,(R (R Z4064 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z4085 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1292 93),Z5100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u72 Z2074 72),(R (R Z6855 u64 64) u128 128),(R u72 Z2074 72),(R u72 Z2074 72)⟩,(R u113 Z2928 113)⟩,⟨⟨Z291,Z4344,Z291,Z291⟩,⟨(R (R Z1460 u76 76) u84 84),Z5607,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨Z2285,(R (R Z7596 u64 64) u128 128),Z2285,Z2285⟩,(R Z3074 u64 64)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4704,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6170,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u80 Z2470 80),Z3427⟩,⟨⟨(R u20 Z997 20),(R (R Z4981 u12 12) u76 76),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1846,Z6576,Z1846,Z1846⟩,Z2675,Z3761⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4111 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1346,Z5173,Z1346,Z1346⟩,⟨Z2150,(R (R Z7106 u64 64) u128 128),Z2150,Z2150⟩,Z2979⟩,⟨⟨(R u72 Z380 72),Z4418,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1487 93),Z5813,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R (R Z7704 u64 64) u128 128),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 Z759 80),(R (R Z4909 u12 12) u76 76),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6358,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2517 113),Z3564⟩,⟨⟨(R u93 Z1076 93),(R (R Z5001 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1869,(R (R Z6625 u64 64) u128 128),Z1869,Z1869⟩,(R u118 Z2772 118),Z3864⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4152,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1369,Z5254,Z1369,Z1369⟩,⟨Z2184,Z7241,Z2184,Z2184⟩,Z2997⟩,⟨⟨Z455,Z4539,Z455,Z455⟩,⟨(R u29 Z1504 29),Z6006,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2338 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6426,Z1756,Z1756⟩,(R u113 Z2557 113),Z3632⟩,⟨⟨(R u24 Z1151 24),(R (R Z5022 u12 12) u76 76),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u118 Z1967 118),(R (R Z6670 u64 64) u128 128),(R u118 Z1967 118),(R u118 Z1967 118)⟩,(R u39 Z2795 39),Z3886⟩⟩,⟨⟨⟨Z264,Z4212,Z264,Z264⟩,⟨Z1412,Z5489,Z1412,Z1412⟩,⟨(R u107 Z2241 107),Z7520,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3038⟩,⟨⟨(R Z508 u76 76),Z4607,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7822 u64 64) u128 128),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3333⟩,⟨⟨Z962,(R (R Z4963 u12 12) u76 76),Z962,Z962⟩,⟨Z1823,Z6534,Z1823,Z1823⟩,(R u113 Z2615 113),Z3706⟩,⟨⟨(R u24 (R u20 Z1202 20) 24),(R (R Z5052 u12 12) u76 76),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨(R u39 Z2033 39),Z6807,(R u39 Z2033 39),(R u39 Z2033 39)⟩,(R Z2837 u103 103),(R (R Z4068 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4073 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1210 24),Z5058,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2042,Z6833,Z2042,Z2042⟩,(R u24 Z2850 24)⟩,⟨⟨(R Z270 u8 8),Z4227,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u20 Z1418 20),Z5541,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2259,Z7533,Z2259,Z2259⟩,(R u107 Z3045 107)⟩,⟨⟨Z529,Z4616,Z529,Z529⟩,⟨(R u29 Z1564 29),Z6126,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u109 (R u107 Z2420 107) 109),Z3352⟩,⟨⟨(R Z984 u84 84),(R (R Z4968 u12 12) u76 76),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,Z6546,Z1828,Z1828⟩,Z2645,Z3715⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4095 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1321,Z5122,Z1321,Z1321⟩,⟨(R u45 Z2089 45),(R (R Z6868 u64 64) u128 128),(R u45 Z2089 45),(R u45 Z2089 45)⟩,Z2950⟩,⟨⟨(R u39 Z315 39),Z4368,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨(R u29 Z1468 29),Z5704,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2301 45),Z7612,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3087⟩,⟨⟨Z671,Z4718,Z671,Z671⟩,⟨Z1604,Z6212,Z1604,Z1604⟩,(R u49 Z2505 49),Z3456⟩,⟨⟨(R u24 (R u20 Z1002 20) 24),(R (R Z4988 u12 12) u76 76),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1853,Z6590,Z1853,Z1853⟩,(R Z2680 u84 84),Z3774⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4116 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1353,Z5184,Z1353,Z1353⟩,⟨Z2157,(R (R Z7144 u64 64) u128 128),Z2157,Z2157⟩,Z2986⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z4442,(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u93 Z1492 93),Z5974,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R Z7717 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z4916 u12 12) u76 76),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1723,Z6394,Z1723,Z1723⟩,(R u49 Z2525 49),Z3589⟩,⟨⟨(R u24 Z1096 24),(R (R Z5008 u12 12) u76 76),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R Z1920 u103 103),Z6632,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u118 Z2777 118),Z3875⟩⟩,⟨⟨⟨Z139,Z4174,Z139,Z139⟩,⟨Z1383,Z5303,Z1383,Z1383⟩,⟨(R u107 Z2217 107),Z7268,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R Z3023 u43 43)⟩,⟨⟨Z478,Z4552,Z478,Z478⟩,⟨(R u29 Z1509 29),(R (R Z6028 u64 64) u128 128),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z7770,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u20 Z894 20),(R (R Z4935 u12 12) u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1765,(R (R Z6448 u64 64) u128 128),Z1765,Z1765⟩,(R u49 Z2586 49),Z3645⟩,⟨⟨Z1161,(R (R Z5028 u12 12) u76 76),Z1161,Z1161⟩,⟨(R u39 Z1984 39),(R (R Z6706 u64 64) u128 128),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u39 Z2807 39),(R (R Z4052 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4077 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u20 Z1219 20) 24),Z5068,(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨Z2067,Z6841,Z2067,Z2067⟩,(R u118 Z2869 118)⟩,⟨⟨Z282,Z4252,Z282,Z282⟩,⟨Z1426,Z5568,Z1426,Z1426⟩,⟨(R u107 Z2271 107),(R (R Z7551 u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3055⟩,⟨⟨(R u107 Z554 107),Z4656,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1568 29),Z6138,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R Z2456 u64 64),Z3382⟩,⟨⟨(R u24 (R u20 Z990 20) 24),(R (R Z4974 u12 12) u76 76),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1832,(R (R Z6566 u64 64) u128 128),Z1832,Z1832⟩,Z2659,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4104 u12 12) u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1329,Z5147,Z1329,Z1329⟩,⟨(R u109 Z2115 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z2961⟩,⟨⟨(R Z321 u8 8),Z4382,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u29 Z1475 29),Z5746,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2314 109),Z7688,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3094⟩,⟨⟨(R u80 Z710 80),Z4730,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u80 Z1644 80),Z6242,(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2509 113),Z3464⟩,⟨⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4992 u12 12) u76 76),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1859,(R (R Z6599 u64 64) u128 128),Z1859,Z1859⟩,(R u118 Z2762 118),Z3829⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4120 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1357,Z5213,Z1357,Z1357⟩,⟨Z2170,Z7177,Z2170,Z2170⟩,Z2990⟩,⟨⟨(R u1 Z415 1),Z4472,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1496 93),Z5990,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),Z7734,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨(R u80 Z819 80),(R (R Z4920 u12 12) u76 76),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1735,Z6408,Z1735,Z1735⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨(R Z1120 u54 54),(R (R Z5012 u12 12) u76 76),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1946,(R (R Z6651 u64 64) u128 128),Z1946,Z1946⟩,(R u118 Z2781 118),Z3879⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4183,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,Z5310,Z1395,Z1395⟩,⟨(R u107 Z2225 107),(R (R Z7352 u64 64) u128 128),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3030⟩,⟨⟨Z495,Z4580,Z495,Z495⟩,⟨(R u93 Z1530 93),Z6050,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3319⟩,⟨⟨Z929,(R (R Z4954 u12 12) u76 76),Z929,Z929⟩,⟨(R u107 Z1811 107),Z6502,(R u107 Z1811 107),(R u107 Z1811 107)⟩,(R u113 Z2602 113),Z3672⟩,⟨⟨Z1193,(R (R Z5040 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u39 Z1998 39),(R (R Z6747 u64 64) u128 128),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2820,(R (R Z4061 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4081 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1281 93),Z5093,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u72 Z2071 72),Z6848,(R u72 Z2071 72),(R u72 Z2071 72)⟩,(R u49 Z2907 49)⟩,⟨⟨(R u72 Z287 72),Z4334,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1443,Z5580,Z1443,Z1443⟩,⟨Z2279,(R (R Z7587 u64 64) u128 128),Z2279,Z2279⟩,Z3066⟩,⟨⟨(R u107 Z558 107),Z4668,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u93 Z1582 93),Z6154,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2460 u16 16) u64 64),Z3420⟩,⟨⟨(R u24 (R u20 Z994 20) 24),(R (R Z4978 u12 12) u76 76),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1836,Z6570,Z1836,Z1836⟩,Z2666,Z3758⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4108 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1337,Z5160,Z1337,Z1337⟩,⟨Z2136,Z7084,Z2136,Z2136⟩,Z2975⟩,⟨⟨(R u72 Z332 72),Z4412,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1484 93),Z5784,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),(R (R Z7696 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z747 u16 16),(R (R Z4906 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6278,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2514 113),Z3501⟩,⟨⟨Z1042,(R (R Z4998 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1866,Z6608,Z1866,Z1866⟩,(R u118 Z2769 118),Z3856⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4134,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1363,Z5233,Z1363,Z1363⟩,⟨Z2179,Z7238,Z2179,Z2179⟩,Z2994⟩,⟨⟨(R u65 Z441 65),Z4519,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1501 29),Z6000,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2335 45),Z7742,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3211⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4925 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1751,Z6416,Z1751,Z1751⟩,(R u118 (R u113 Z2554 113) 118),Z3618⟩,⟨⟨(R Z1142 u88 88),(R (R Z5018 u12 12) u76 76),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u118 Z1956 118),Z6662,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2787,Z3883⟩⟩,⟨⟨⟨Z247,Z4199,Z247,Z247⟩,⟨Z1409,Z5459,Z1409,Z1409⟩,⟨(R u107 Z2238 107),(R (R Z7500 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3034⟩,⟨⟨Z505,Z4596,Z505,Z505⟩,⟨(R u93 Z1534 93),Z6068,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2385 45),(R (R Z7807 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3327⟩,⟨⟨Z934,(R (R Z4959 u12 12) u76 76),Z934,Z934⟩,⟨Z1820,(R (R Z6530 u64 64) u128 128),Z1820,Z1820⟩,(R u113 Z2612 113),Z3680⟩,⟨⟨(R Z1198 u88 88),(R (R Z5049 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z6797,Z2030,Z2030⟩,(R Z2834 u103 103),(R (R Z4065 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4087 u12 12) u76 76),Z35,Z35⟩,⟨(R u93 Z1293 93),Z5102,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u72 Z2075 72),Z6856,(R u72 Z2075 72),(R u72 Z2075 72)⟩,(R u113 Z2933 113)⟩,⟨⟨Z293,Z4356,Z293,Z293⟩,⟨(R Z1462 u76 76),Z5608,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2294 u76 76),Z7599,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4707,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),Z6182,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u80 Z2474 80),Z3451⟩,⟨⟨(R u20 Z998 20),(R (R Z4982 u12 12) u76 76),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1848,Z6578,Z1848,Z1848⟩,(R Z2676 u84 84),Z3762⟩⟩,⟨⟨⟨Z87,(R (R Z4112 u12 12) u76 76),Z87,Z87⟩,⟨Z1347,Z5174,Z1347,Z1347⟩,⟨Z2151,Z7122,Z2151,Z2151⟩,Z2982⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4420,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1488 93),Z5865,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z7705,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z776,(R (R Z4910 u12 12) u76 76),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6366,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2518 113),Z3566⟩,⟨⟨(R u93 Z1077 93),(R (R Z5002 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1870,(R (R Z6626 u64 64) u128 128),Z1870,Z1870⟩,(R u118 Z2773 118),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1370,Z5273,Z1370,Z1370⟩,⟨Z2185,Z7246,Z2185,Z2185⟩,Z2998⟩,⟨⟨Z459,Z4540,Z459,Z459⟩,⟨(R u29 Z1505 29),Z6008,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),(R (R Z7758 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4930 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1759,Z6428,Z1759,Z1759⟩,(R u113 Z2558 113),Z3633⟩,⟨⟨(R u24 Z1152 24),(R (R Z5024 u12 12) u76 76),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R u118 Z1969 118),(R (R Z6672 u64 64) u128 128),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z2796,(R (R Z3898 u12 12) u76 76)⟩⟩,⟨⟨⟨Z265,Z4215,Z265,Z265⟩,⟨Z1413,Z5504,Z1413,Z1413⟩,⟨Z2242,(R (R Z7521 u64 64) u128 128),Z2242,Z2242⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z509 u76 76),Z4608,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u29 Z1554 29),Z6086,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R (R Z7829 u64 64) u128 128),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3335⟩,⟨⟨Z979,(R (R Z4964 u12 12) u76 76),Z979,Z979⟩,⟨Z1824,Z6536,Z1824,Z1824⟩,(R u113 Z2616 113),Z3707⟩,⟨⟨(R u24 Z1203 24),(R (R Z5053 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u39 Z2035 39),Z6809,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R Z2838 u103 103),(R (R Z4069 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4074 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5059,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2044,(R (R Z6838 u64 64) u128 128),Z2044,Z2044⟩,(R u24 Z2859 24)⟩,⟨⟨(R u72 Z275 72),Z4244,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1420,Z5552,Z1420,Z1420⟩,⟨(R (R Z2266 u12 12) u43 43),(R (R Z7538 u64 64) u128 128),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,Z3047⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4619,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u29 Z1565 29),Z6130,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3372⟩,⟨⟨(R Z985 u84 84),(R (R Z4969 u12 12) u76 76),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,Z6548,Z1829,Z1829⟩,(R u20 Z2646 20),Z3725⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4096 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1323,Z5127,Z1323,Z1323⟩,⟨(R u45 Z2090 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z2952⟩,⟨⟨Z317,Z4374,Z317,Z317⟩,⟨(R u29 Z1471 29),Z5713,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3088⟩,⟨⟨(R Z694 u16 16),Z4719,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1606,Z6218,Z1606,Z1606⟩,(R u113 Z2506 113),Z3458⟩,⟨⟨(R u20 Z1003 20),(R (R Z4989 u12 12) u76 76),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1854,Z6592,Z1854,Z1854⟩,(R u118 (R u113 Z2708 113) 118),Z3794⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4117 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1354,Z5187,Z1354,Z1354⟩,⟨Z2158,(R (R Z7151 u64 64) u128 128),Z2158,Z2158⟩,Z2987⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z4444,(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R u93 Z1493 93),Z5978,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R Z7722 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z4917 u12 12) u76 76),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1729,(R (R Z6398 u64 64) u128 128),Z1729,Z1729⟩,(R u49 Z2530 49),Z3591⟩,⟨⟨(R u24 Z1098 24),(R (R Z5009 u12 12) u76 76),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1924,Z6644,Z1924,Z1924⟩,(R u118 Z2778 118),Z3876⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z4176,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1388,Z5304,Z1388,Z1388⟩,⟨(R u107 Z2220 107),(R (R Z7271 u64 64) u128 128),(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3026⟩,⟨⟨(R Z483 u12 12),Z4553,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1510 29),Z6030,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),(R (R Z7775 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z908,(R (R Z4936 u12 12) u76 76),Z908,Z908⟩,⟨(R Z1789 u43 43),Z6494,(R Z1789 u43 43),(R Z1789 u43 43)⟩,(R u49 Z2589 49),Z3649⟩,⟨⟨Z1186,(R (R Z5037 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u39 Z1987 39),(R (R Z6708 u64 64) u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,Z2815,(R (R Z4054 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4078 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1254,Z5070,Z1254,Z1254⟩,⟨Z2068,Z6842,Z2068,Z2068⟩,(R u118 Z2878 118)⟩,⟨⟨(R u72 Z284 72),Z4314,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u20 Z1428 20),Z5571,(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u107 Z2273 107),(R (R Z7556 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3056⟩,⟨⟨Z555,Z4660,Z555,Z555⟩,⟨(R u29 Z1569 29),Z6140,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R Z2457 u16 16),Z3384⟩,⟨⟨(R u20 Z991 20),(R (R Z4975 u12 12) u76 76),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1833,(R (R Z6567 u64 64) u128 128),Z1833,Z1833⟩,Z2660,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4105 u12 12) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1330,Z5148,Z1330,Z1330⟩,⟨(R u109 Z2116 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2962⟩,⟨⟨(R u72 Z328 72),Z4386,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1476 29),Z5749,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2315 109),Z7689,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3098⟩,⟨⟨Z722,Z4731,Z722,Z722⟩,⟨(R (R Z1654 u88 88) u128 128),Z6250,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2511 113),Z3465⟩,⟨⟨(R u24 (R u20 Z1007 20) 24),(R (R Z4993 u12 12) u76 76),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1860,(R (R Z6600 u64 64) u128 128),Z1860,Z1860⟩,(R u118 Z2763 118),Z3830⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1358,Z5221,Z1358,Z1358⟩,⟨Z2176,(R (R Z7214 u64 64) u128 128),Z2176,Z2176⟩,Z2991⟩,⟨⟨(R u1 Z420 1),Z4503,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1497 93),Z5992,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z7735,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z4922 u12 12) u76 76),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1736,Z6410,Z1736,Z1736⟩,(R u113 Z2551 113),Z3614⟩,⟨⟨(R u118 Z1128 118),(R (R Z5014 u12 12) u76 76),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1948 u54 54),(R (R Z6652 u64 64) u128 128),(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R u118 Z2782 118),Z3880⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4184,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1406,Z5311,Z1406,Z1406⟩,⟨(R u107 Z2235 107),Z7490,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3031 107)⟩,⟨⟨Z502,Z4584,Z502,Z502⟩,⟨(R u93 Z1531 93),Z6052,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2364 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3320⟩,⟨⟨(R Z931 u84 84),(R (R Z4955 u12 12) u76 76),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1814 u103 103),Z6510,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u113 Z2603 113),Z3674⟩,⟨⟨(R Z1195 u88 88),(R (R Z5041 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u39 Z1999 39),(R (R Z6763 u64 64) u128 128),(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2822,(R (R Z4062 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4083 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1286 93),Z5095,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u72 Z2072 72),Z6849,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z288 72),Z4336,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1446,Z5586,Z1446,Z1446⟩,⟨Z2280,Z7588,Z2280,Z2280⟩,Z3068⟩,⟨⟨(R Z559 u76 76),Z4671,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1583 93),Z6156,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2461 u16 16) u64 64),Z3422⟩,⟨⟨(R u24 (R u20 Z995 20) 24),(R (R Z4979 u12 12) u76 76),(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1837,Z6571,Z1837,Z1837⟩,Z2668,Z3759⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4109 u12 12) u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,Z5163,Z1341,Z1341⟩,⟨Z2140,Z7086,Z2140,Z2140⟩,Z2976⟩,⟨⟨(R u72 Z334 72),Z4415,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1485 93),Z5797,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),Z7697,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3102⟩,⟨⟨(R Z748 u16 16),(R (R Z4907 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6350,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2515 113),Z3531⟩,⟨⟨(R u29 Z1044 29),(R (R Z4999 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1867,Z6614,Z1867,Z1867⟩,(R u118 Z2770 118),Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1364,Z5246,Z1364,Z1364⟩,⟨Z2182,Z7239,Z2182,Z2182⟩,Z2995⟩,⟨⟨(R u65 Z446 65),Z4520,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1502 29),Z6002,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2336 45),(R (R Z7747 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4926 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1752,Z6418,Z1752,Z1752⟩,(R u118 (R u113 Z2555 113) 118),Z3619⟩,⟨⟨Z1148,(R (R Z5019 u12 12) u76 76),Z1148,Z1148⟩,⟨(R u118 Z1960 118),Z6664,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R u39 Z2790 39),Z3884⟩⟩,⟨⟨⟨Z255,Z4200,Z255,Z255⟩,⟨Z1410,Z5464,Z1410,Z1410⟩,⟨(R u107 Z2239 107),Z7513,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R Z506 u76 76),Z4603,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1535 93),Z6070,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3328⟩,⟨⟨Z936,(R (R Z4961 u12 12) u76 76),Z936,Z936⟩,⟨Z1821,(R (R Z6532 u64 64) u128 128),Z1821,Z1821⟩,(R u113 Z2613 113),Z3684⟩,⟨⟨(R Z1199 u88 88),(R (R Z5050 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u39 Z2031 39),Z6800,(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2835,(R (R Z4066 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4088 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,Z5112,Z1307,Z1307⟩,⟨(R u72 Z2076 72),Z6857,(R u72 Z2076 72),(R u72 Z2076 72)⟩,Z2942⟩,⟨⟨Z298,Z4359,Z298,Z298⟩,⟨(R (R Z1463 u76 76) u84 84),Z5656,(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u45 Z2297 45),(R (R Z7604 u64 64) u128 128),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4714,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1593 93),Z6190,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u80 Z2476 80),Z3452⟩,⟨⟨(R u20 Z999 20),(R (R Z4984 u12 12) u76 76),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1849,Z6580,Z1849,Z1849⟩,(R Z2677 u84 84),Z3763⟩⟩,⟨⟨⟨Z88,(R (R Z4113 u12 12) u76 76),Z88,Z88⟩,⟨Z1348,Z5176,Z1348,Z1348⟩,⟨Z2152,(R (R Z7127 u64 64) u128 128),Z2152,Z2152⟩,Z2983⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4432,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1489 93),Z5869,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),Z7706,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z4911 u12 12) u76 76),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6368,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2519 113),Z3570⟩,⟨⟨(R u93 Z1082 93),(R (R Z5003 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6627 u64 64) u128 128),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u118 Z2774 118),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4156,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1376,Z5283,Z1376,Z1376⟩,⟨Z2186,(R (R Z7247 u64 64) u128 128),Z2186,Z2186⟩,Z2999⟩,⟨⟨Z465,Z4547,Z465,Z465⟩,⟨(R u29 Z1506 29),Z6014,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),(R (R Z7765 u64 64) u128 128),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3237⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4932 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1761,Z6434,Z1761,Z1761⟩,Z2575,Z3635⟩,⟨⟨(R u24 Z1154 24),(R (R Z5025 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1972,Z6690,Z1972,Z1972⟩,(R u39 Z2797 39),(R (R Z4049 u12 12) u76 76)⟩⟩,⟨⟨⟨Z266,Z4216,Z266,Z266⟩,⟨Z1414,Z5527,Z1414,Z1414⟩,⟨Z2253,Z7522,Z2253,Z2253⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z511 u76 76),Z4611,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u29 Z1555 29),Z6106,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7831 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3337⟩,⟨⟨Z980,(R (R Z4965 u12 12) u76 76),Z980,Z980⟩,⟨Z1825,Z6540,Z1825,Z1825⟩,(R u113 Z2617 113),Z3708⟩,⟨⟨(R u24 Z1205 24),(R (R Z5054 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u39 Z2036 39),Z6810,(R u39 Z2036 39),(R u39 Z2036 39)⟩,(R Z2839 u103 103),(R (R Z4070 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28200 ok28200)
