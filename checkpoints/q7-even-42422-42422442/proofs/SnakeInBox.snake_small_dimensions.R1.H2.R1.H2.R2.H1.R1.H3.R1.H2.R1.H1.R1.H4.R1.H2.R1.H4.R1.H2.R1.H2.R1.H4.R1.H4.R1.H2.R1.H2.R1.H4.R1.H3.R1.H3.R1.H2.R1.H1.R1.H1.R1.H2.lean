import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s38625 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 666607514862911496) (lf 57349)) (node (lf 127005875364007) (lf 1080969474624847936) (lf 82468741349398) (lf 127005875364007)) (node (lf 13490512007) (lf 8855247890182446678046) (lf 13490512007) (lf 13490512007)) (node (lf 1925315) (lf 1080976069211586636) (lf 1925315) (lf 1925315))) (node (node (lf 1006739467) (lf 3359063) (lf 7969885227341442498568) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 131949851967555) (lf 9076770951952484466724) (lf 91276186993368266130636814)) (node (lf 129757137707148) (lf 7896071249239915102252) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091627) (lf 85221546950668) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1204243) (lf 105564055535632) (lf 972878683977744396) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1008906378532012048) (lf 1071975470918910040) (lf 6936804533563976614036)) (node (lf 103366625961301253300994070) (lf 8855401021365870575662) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662515) (lf 1062939682415673380) (lf 16443662515) (lf 16443662515))) (node (node (lf 221203) (lf 819749701120606252) (lf 6125057704176870785044) (lf 221203)) (node (lf 9224227824150015983770) (lf 7084360458003596869660) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1008906380545622070) (lf 1728667) (lf 1728667)) (node (lf 8523849793) (lf 129752774836292) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 1335443) (lf 3391797) (lf 6125057697579801018376) (lf 1335443)) (node (lf 7046733833) (lf 1080973874818842696) (lf 828753601907441700) (lf 7046733833)) (node (lf 48933166964745) (lf 7527172388865490616350) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443613413) (lf 1080981566769725526) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217707533) (lf 3473761) (lf 9076842994153359736840) (lf 42334217707533)) (node (lf 35737416622125) (lf 1080949679992307728) (lf 1098979475289178150) (lf 35737416622125)) (node (lf 62128917192781) (lf 9298077842039919706156) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007368016167116) (lf 738675560569667598) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 99516339626131) (lf 8456003600) (lf 8781623033578455236620) (lf 99516339626131)) (node (lf 135802102669491) (lf 1135017065582231568) (lf 1044953867785797700) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 9298023803242437673012) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134705544077493) (lf 1044926383417786406) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832345229) (lf 107213927465004) (lf 101165002424340) (lf 14832345229)) (node (lf 12685058205) (lf 7379562406379015110684) (lf 12685058205) (lf 12685058205)) (node (lf 15101305037) (lf 918839885556187200) (lf 15101305037) (lf 15101305037)) (node (lf 7584096321) (lf 138004279394384) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 11074183301) (lf 3440961) (lf 8560036922513145774088) (lf 11074183301)) (node (lf 26941055131685) (lf 112158642372675) (lf 1062939679261065252) (lf 26941055131685)) (node (lf 119310502125705) (lf 954849990877544478) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577847527) (lf 101165472743432) (lf 16577847527) (lf 16577847527))) (node (node (lf 1171471) (lf 3252619) (lf 8781316788803793485836) (lf 1171471)) (node (lf 62126769446929) (lf 783720896249823248) (lf 130854232637488) (lf 62126769446929)) (node (lf 16309199059) (lf 8855247898978539700270) (lf 16309199059) (lf 16309199059)) (node (lf 16175194287) (lf 137998642053140) (lf 16175194287) (lf 16175194287))) (node (node (lf 5838659603) (lf 1008913529384468508) (lf 7305649321597894688782) (lf 5838659603)) (node (lf 9076653869361651826838) (lf 1080987063388209168) (lf 1108013059601662032) (lf 9076653869361651826838)) (node (lf 729161) (lf 9298113875234985246772) (lf 729161) (lf 729161)) (node (lf 135805928128694) (lf 10402529328) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 12886196380) (lf 1008905283517022260) (lf 1098959680724140052) (lf 12886196380)) (node (lf 12953575607) (lf 8265060165114212745244) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 7822338331533634011208) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 1062977065811017832) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 101164197216264) (lf 11208417415)) (node (lf 130303739076749) (lf 117656200593475) (lf 1071946878650187812) (lf 130303739076749)) (node (lf 59928820162635) (lf 7084360466799689891884) (lf 59928820162635) (lf 59928820162635)) (node (lf 131957033566408) (lf 1130537656016338952) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 783713206178758790) (lf 3506559) (lf 8560027917512914272268) (lf 783713206178758790)) (node (lf 11363716799950764785700) (lf 1008901980485435408) (lf 1108004263508508720) (lf 11363716799950764785700)) (node (lf 119311307530389) (lf 7822320302841473335342) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129722499121) (lf 1107970730551590934) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 963857191810515078) (lf 954849988058832926) (lf 1107963581577953294) (lf 963857191810515078)) (node (lf 94905178124558540946620442) (lf 6715389547731715719196) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 864791192469504054) (lf 1007711) (lf 1007711)) (node (lf 2072827) (lf 12349300816) (lf 2072827) (lf 2072827))) (node (node (lf 29140078338053) (lf 1080963977066709046) (lf 9076536757075279380502) (lf 29140078338053)) (node (lf 1663171) (lf 1080949680932519964) (lf 1663171) (lf 1663171)) (node (lf 876645) (lf 9298239987019668127816) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 630578719991365640) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1106053) (lf 3457321) (lf 666607517010395144) (lf 1106053)) (node (lf 1035927981531652258) (lf 1135012667535679552) (lf 9076689879462610255894) (lf 1035927981531652258)) (node (lf 14430036103) (lf 7527091324072197799966) (lf 14430036103) (lf 14430036103)) (node (lf 8929278100447367282850) (lf 9298122900026426048596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3490135) (lf 9076689871766028861448) (lf 13624254603)) (node (lf 96218744414351) (lf 138551552360572) (lf 9076861023945032040484) (lf 96218744414351)) (node (lf 14966907023) (lf 864785694911365164) (lf 14966907023) (lf 14966907023)) (node (lf 139104127639725) (lf 1130512367516958732) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14161191059) (lf 112155286593552) (lf 1107986672799105036) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 900825483422728208) (lf 1108015263054217324) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 9298167915131978907694) (lf 122610110881991) (lf 122610110881991)) (node (lf 9224480056519836713138) (lf 1130538757407031332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1269907) (lf 900827139401121836) (lf 7305649324896429572116) (lf 1269907)) (node (lf 4362575901) (lf 7896017197248293535772) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 7527172407557188288576) (lf 1810525) (lf 1810525)) (node (lf 8523751521) (lf 135250333057092) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 872488965) (lf 3359031) (lf 7305649318299359805448) (lf 872488965)) (node (lf 1333122667527831560) (lf 109964250038344) (lf 7969741127546529169444) (lf 1333122667527831560)) (node (lf 44535120437257) (lf 8855337962174994251806) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1135030259856408672) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093899) (lf 3178861) (lf 828740406157099020) (lf 112710479093899)) (node (lf 3288719377) (lf 783713199668314128) (lf 1044926379994939430) (lf 3288719377)) (node (lf 53331750363153) (lf 954857687458938924) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298226494919463764140) (lf 137998239137806) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117108525670533) (lf 711654507528044572) (lf 6051198666989325418510) (lf 117108525670533)) (node (lf 101717107859607) (lf 1008918473160097808) (lf 1108013059601662020) (lf 101717107859607)) (node (lf 5973401685) (lf 7896107282434980642868) (lf 5973401685) (lf 5973401685)) (node (lf 1103514964915290292) (lf 1071947981182058534) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551960965571011592206) (lf 954870335063883822) (lf 1098979474081218580) (lf 10551960965571011592206)) (node (lf 16980091037) (lf 8265006121918684200988) (lf 16980091037) (lf 16980091037)) (node (lf 16980353237) (lf 9298113881832055013440) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 138004682096720) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1543626759) (lf 3195205) (lf 101164196954120) (lf 1543626759)) (node (lf 59926403915789) (lf 1008922871206674499) (lf 101166076166180) (lf 59926403915789)) (node (lf 118760746303624) (lf 963857190132301854) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781927) (lf 891797947497889800) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 3539321) (lf 675616913140924428) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 900814488306286608) (lf 5369266224) (lf 3557187603)) (node (lf 16309182611) (lf 7527091332868290822190) (lf 16309182611) (lf 16309182611)) (node (lf 1974385) (lf 1107970730417373204) (lf 1974385) (lf 1974385))) (node (node (lf 3691175943) (lf 1134992876326379548) (lf 9002749776382260445198) (lf 3691175943)) (node (lf 105565532897460) (lf 131949851967504) (lf 9076861052532334362712) (lf 105565532897460)) (node (lf 123709622493385) (lf 9298122882434240004148) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986913385) (lf 138004279394352) (lf 7986913385) (lf 7986913385))) (node (node (lf 15033958558) (lf 1135006073083625524) (lf 9003056024455457079316) (lf 15033958558)) (node (lf 12819292319) (lf 8265096193911231774748) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 9298077857433082495048) (lf 1827031) (lf 1827031)) (node (lf 3326223) (lf 1130537662458789992) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1122313) (lf 3457357) (lf 1071957875511640072) (lf 1122313)) (node (lf 1062944631225090188) (lf 1080987068958376032) (lf 7969885242734605287460) (lf 1062944631225090188)) (node (lf 59928820162573) (lf 7896017206044386557996) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 639588121155059724) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 85766403489808) (lf 747674507178983436) (lf 26939175854089)) (node (lf 101716973740197) (lf 900818886352863248) (lf 1108016358136594480) (lf 101716973740197)) (node (lf 134704738771093) (lf 900815591442022446) (lf 134704738771093) (lf 134704738771093)) (node (lf 7583965233) (lf 137999715532836) (lf 7583965233) (lf 7583965233))) (node (node (lf 7896026205551422750854) (lf 1008913529518686238) (lf 1098979473678565390) (lf 7896026205551422750854)) (node (lf 1548443) (lf 7822194192156302082076) (lf 1548443) (lf 1548443)) (node (lf 104576584825608356753915930) (lf 9298059833138968330294) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8389566573) (lf 129754721378412) (lf 8389566573) (lf 8389566573))) (node (node (lf 125906229502117) (lf 900825489529700416) (lf 101165136478230) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 7527046288075924013086) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942187) (lf 8265096220299510841420) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 9002641686692668473352) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3457325) (lf 828744803935240200) (lf 1597573)) (node (lf 3288653861) (lf 107215269642304) (lf 1107967979624726550) (lf 3288653861)) (node (lf 44535120453701) (lf 9297978755151535980574) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258149) (lf 1008922873220038740) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 1071931485487497224) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 810733698323546128) (lf 91264834207782) (lf 131403384938639)) (node (lf 122059348295822) (lf 8265042159511796252716) (lf 122059348295822) (lf 122059348295822)) (node (lf 132507057823917) (lf 972862741059141644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 117653516083216) (lf 7969885229540465754124) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 1008911876090232848) (lf 1062958370958917700) (lf 65424633159703)) (node (lf 135804250415255) (lf 1135002772065714222) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852433461) (lf 138001058676774) (lf 7852433461) (lf 7852433461))) (node (node (lf 10478164980977407000588) (lf 954857684640227372) (lf 747678905225494548) (lf 10478164980977407000588)) (node (lf 4094009373) (lf 810733703289798684) (lf 4094009373) (lf 4094009373)) (node (lf 6510321693) (lf 8855337980866691924032) (lf 6510321693) (lf 6510321693)) (node (lf 1024097) (lf 1130531063107223622) (lf 1024097) (lf 1024097)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 8707601867903835865096) (lf 4630618117)) (node (lf 7181017131) (lf 1008918479804039244) (lf 9002758795676143108132) (lf 7181017131)) (node (lf 57730333810761) (lf 7896125284738862252062) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 698139315229851656) (lf 7449927751) (lf 7449927751))) (node (node (lf 112711552835717) (lf 3162479) (lf 6051198665889813790732) (lf 112711552835717)) (node (lf 4362477613) (lf 900806791724777488) (lf 8781695105466144456742) (lf 4362477613)) (node (lf 12396644407632368042000) (lf 8855446056262632734764) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 110621361578709332567834670) (lf 137998239399950) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 954848892909928580) (lf 864776894858919964) (lf 6051207674188580175886) (lf 954848892909928580)) (node (lf 135801968418983) (lf 1008922871206674448) (lf 1062958370958999622) (lf 135801968418983)) (node (lf 5973401673) (lf 900818889976905780) (lf 5973401673) (lf 5973401673)) (node (lf 8523800631) (lf 12348424219) (lf 8523800631) (lf 8523800631))) (node (node (lf 12819095703) (lf 95668451393582) (lf 1044916484390289428) (lf 12819095703)) (node (lf 4362592287) (lf 7527172387765978988572) (lf 4362592287) (lf 4362592287)) (node (lf 16980353181) (lf 9298122889031309770816) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 138005219033168) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 972852292208689160) (lf 4765048839)) (node (lf 90673421238059478307651596) (lf 1135023662652096579) (lf 1044936279626416164) (lf 90673421238059478307651596)) (node (lf 127557845983368) (lf 9298239963929923944478) (lf 127557845983368) (lf 127557845983368)) (node (lf 925801) (lf 972862740790706184) (lf 925801) (lf 925801))) (node (node (lf 9961448981879765196806) (lf 3391869) (lf 9076473701182937939980) (lf 9961448981879765196806)) (node (lf 16308936883) (lf 1008900880973791248) (lf 108857020432432) (lf 16308936883)) (node (lf 48933972254741) (lf 7527136368864564609070) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 101165472858134) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 107212853723164) (lf 101164599607310) (lf 100615985488019)) (node (lf 516157) (lf 6715326497336932417564) (lf 516157) (lf 516157)) (node (lf 123159866671304) (lf 1008905281033994292) (lf 123159866671304) (lf 123159866671304)) (node (lf 7986815065) (lf 134150821412912) (lf 7986815065) (lf 7986815065))) (node (node (lf 352291) (lf 900819991971561526) (lf 9076897043945958047764) (lf 352291)) (node (lf 12953575609) (lf 8265105201110486532124) (lf 12953575609) (lf 12953575609)) (node (lf 6510338129) (lf 9298113886230101524552) (lf 6510338129) (lf 6510338129)) (node (lf 3457297) (lf 1130538762775740532) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899086345) (lf 3211601) (lf 74772159954952) (lf 4899086345)) (node (lf 1433647) (lf 1135030264486920288) (lf 1044925280483409956) (lf 1433647)) (node (lf 100344827939109294114947084) (lf 7379517379178834346028) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130484879725854732) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 94568939094032) (lf 76971183046668) (lf 44531361882121)) (node (lf 134702322573461) (lf 1008905279020367888) (lf 108863999836230) (lf 134702322573461)) (node (lf 1098999269653364884) (lf 8855355985369596788782) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 132507124990184) (lf 891802896575283236) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972860937) (lf 1134996726899245086) (lf 9076861011850404134926) (lf 5972860937)) (node (lf 1564827) (lf 9297933718055750565916) (lf 1564827) (lf 1564827)) (node (lf 2056413) (lf 8855355989767643299894) (lf 2056413) (lf 2056413)) (node (lf 1139548161054572732) (lf 138001997414468) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1026915284114751620) (lf 918839882200670272) (lf 1098960780235505686) (lf 1026915284114751620)) (node (lf 97926681115943859833552900) (lf 774706005782396958) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 8265105227498765598796) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 6051171642093026263048) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597575) (lf 3457327) (lf 7969669054559328321544) (lf 1597575)) (node (lf 7046832167) (lf 954873077803057219) (lf 9076843001849941131286) (lf 7046832167)) (node (lf 48933703852103) (lf 8265006123018195828766) (lf 48933703852103) (lf 48933703852103)) (node (lf 6778560549) (lf 8855446079352376918102) (lf 6778560549) (lf 6778560549))) (node (node (lf 42332338626571) (lf 3318163) (lf 8707836055084459556872) (lf 42332338626571)) (node (lf 1071961176664260750) (lf 918820090991050768) (lf 1098969576328527910) (lf 1071961176664260750)) (node (lf 1071978770662473870) (lf 7822338316140471222316) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 139104127590605) (lf 1062934733606715404) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3557007381) (lf 131952334995472) (lf 1098955282677628940) (lf 3557007381)) (node (lf 11437512780695877238806) (lf 918844280247222288) (lf 127550328799300) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 7822284277342989189172) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 134706483601589) (lf 1130512369261789222) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10537312397) (lf 1135001675037114412) (lf 81369229557780) (lf 10537312397)) (node (lf 12953559213) (lf 7896026204447548293148) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 7896125303430559924288) (lf 8389369933) (lf 8389369933)) (node (lf 8389402689) (lf 1130538759688732742) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 828753600028393480) (lf 10000343173)) (node (lf 11745452171) (lf 1135019264605519939) (lf 891802890870849572) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 918821193858514974) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040927463) (lf 747682759421771784) (lf 16040927463) (lf 16040927463))) (node (node (lf 918828891447050372) (lf 3309935) (lf 7305577262904345001996) (lf 918828891447050372)) (node (lf 62126769446957) (lf 1008893184392282128) (lf 12348686384) (lf 62126769446957)) (node (lf 1728595) (lf 1080958477025542188) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 747682760227078164) (lf 16175194347) (lf 16175194347))) (node (node (lf 954862087519248516) (lf 918841536836894748) (lf 6125057700878335901710) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 1008923970718318608) (lf 9076861042636729712710) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 8855355988668131672116) (lf 5973385289) (lf 5973385289)) (node (lf 135805995245751) (lf 10402431024) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12953313437) (lf 864790095440904244) (lf 9002902902068126203924) (lf 12953313437)) (node (lf 8523341879) (lf 9298059818845317169180) (lf 8523341879) (lf 8523341879)) (node (lf 8523620447) (lf 1008911878103760960) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 1071975468972752984) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13355786375) (lf 3293511) (lf 1098953083654111240) (lf 13355786375)) (node (lf 130303739125925) (lf 1008923970718318659) (lf 891802890871013412) (lf 130303739125925)) (node (lf 1925323) (lf 7527055302971760164908) (lf 1925323) (lf 1925323)) (node (lf 1080992019110461640) (lf 1062934733338279944) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 96217938911367) (lf 3506557) (lf 738667309266403340) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 864786790262095888) (lf 130849266335792) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 8855301942174068244526) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7584194665) (lf 137998776270870) (lf 7584194665) (lf 7584194665))) (node (node (lf 118208171532423) (lf 864777994370547742) (lf 972855590743572494) (lf 118208171532423)) (node (lf 516147) (lf 8264852999531353325596) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 7379562420672666271798) (lf 1007709) (lf 1007709)) (node (lf 860249) (lf 12349300804) (lf 860249) (lf 860249))) (node (node (lf 1466531) (lf 963870386754863158) (lf 7305649325995941199894) (lf 1466531)) (node (lf 581699) (lf 8855446047466539712540) (lf 581699) (lf 581699)) (node (lf 15101321433) (lf 9298122893429356281928) (lf 15101321433) (lf 15101321433)) (node (lf 3375385) (lf 630578717843881992) (lf 3375385) (lf 3375385)))) (node (node (node (lf 109960357789828) (lf 3424597) (lf 1071931485487398920) (lf 109960357789828)) (node (lf 61026184060967) (lf 123158389571680) (lf 1107975676206120996) (lf 61026184060967)) (node (lf 120960038027404) (lf 819749698637578284) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129722466349) (lf 747682759690207244) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389073414974177288) (lf 98966985670672) (lf 1107962482066325516) (lf 10035389073414974177288)) (node (lf 134702591025317) (lf 900819985864507408) (lf 127555697705040) (lf 134702591025317)) (node (lf 48934106488855) (lf 8855392014166615818286) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175169768) (lf 972867689868099620) (lf 16175169768) (lf 16175169768))) (node (node (lf 153937533648904) (lf 107212987940894) (lf 675621312529612820) (lf 153937533648904)) (node (lf 2056371) (lf 7527055294175667142684) (lf 2056371) (lf 2056371)) (node (lf 2056415) (lf 8855401025763917086774) (lf 2056415) (lf 2056415)) (node (lf 115457101795695841518534718) (lf 118755510911044) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 3691372583) (lf 963875879145463872) (lf 101165136740374) (lf 3691372583)) (node (lf 12027736542807803314182) (lf 783713205037154334) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1990887) (lf 8855446073854818779212) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 639585919246123016) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 828743704423596040) (lf 90117)) (node (lf 127005338427527) (lf 1080969471201927232) (lf 1044917583901917206) (lf 127005338427527)) (node (lf 127008023060679) (lf 9297969747952281223198) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925283) (lf 1135019264740130892) (lf 1925283) (lf 1925283))) (node (node (lf 80396297311661228071944203) (lf 3408215) (lf 8560181037701221892104) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169894) (lf 131954482593904) (lf 8781695104366632828964) (lf 91277957943850287122169894)) (node (lf 16040681671) (lf 8265006130714777223212) (lf 16040681671) (lf 16040681671)) (node (lf 132507057873101) (lf 137998105083916) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1543675923) (lf 105557613084688) (lf 1044936278015803404) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1080963973643681808) (lf 1108004267937939544) (lf 9002857885867424759972)) (node (lf 103367511432038939215151126) (lf 9298122879135705120814) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 1130533259848810532) (lf 16577880275) (lf 16577880275))) (node (node (lf 221195) (lf 864785697394393132) (lf 738671705970737172) (lf 221195)) (node (lf 1548349) (lf 7379508363183486566428) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 9298239977124063477814) (lf 2056395) (lf 2056395)) (node (lf 1040497) (lf 138004547862596) (lf 1040497) (lf 1040497)))) (node (node (node (lf 1597587) (lf 3424565) (lf 738665108900970504) (lf 1597587)) (node (lf 7046832137) (lf 1135017065582231619) (lf 747687702660694052) (lf 7046832137)) (node (lf 57729259986953) (lf 7822320294045380313118) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 1135024762298269782) (lf 15906676901) (lf 15906676901))) (node (node (lf 42334217805837) (lf 3514795) (lf 9076861008551869251592) (lf 42334217805837)) (node (lf 26941189365777) (lf 1134992876326060048) (lf 891803990382641190) (lf 26941189365777)) (node (lf 53331750395921) (lf 918828890439909420) (lf 53331750395921) (lf 53331750395921)) (node (lf 9298240007368016167084) (lf 1130493675953225742) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 117108525670547) (lf 10939777040) (lf 9076842996352382992396) (lf 117108525670547)) (node (lf 105015777091751) (lf 109959619084304) (lf 1062968266563715140) (lf 105015777091751)) (node (lf 1777753) (lf 864790092957876276) (lf 1777753) (lf 1777753)) (node (lf 1135041812513980628) (lf 1130531060959739942) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 8117414155484147122316) (lf 810743601377476654) (lf 891813891221798932) (lf 8117414155484147122316)) (node (lf 16980091061) (lf 7527136358968959959068) (lf 16980091061) (lf 16980091061)) (node (lf 16980386013) (lf 7896161332227578953792) (lf 16980386013) (lf 16980386013)) (node (lf 14167666970339222224960) (lf 129752774836304) (lf 14167666970339222224960) (lf 14167666970339222224960)))) (node (node (node (lf 738671712145571973) (lf 3473729) (lf 8707610875103090622472) (lf 738671712145571973)) (node (lf 26941055082509) (lf 112163273293900) (lf 1071946878650023972) (lf 26941055082509)) (node (lf 128106595147913) (lf 8265105202209998159902) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911047) (lf 138001058430984) (lf 16040911047) (lf 16040911047))) (node (node (lf 25839664226315) (lf 3309943) (lf 9002677717688710758412) (lf 25839664226315)) (node (lf 91882494649641645491191824) (lf 810742494416699408) (lf 134152767569968) (lf 91882494649641645491191824)) (node (lf 14295916691) (lf 9297969756748374245422) (lf 14295916691) (lf 14295916691)) (node (lf 16040943791) (lf 1044920335634071572) (lf 16040943791) (lf 16040943791))) (node (node (lf 2080563207) (lf 1080949679992627228) (lf 738668409583337486) (lf 2080563207)) (node (lf 9076653868811560468630) (lf 1135030259721961488) (lf 1108015258624950352) (lf 9076653868811560468630)) (node (lf 123709622509781) (lf 954862085505450036) (lf 123709622509781) (lf 123709622509781)) (node (lf 1112522164304265398) (lf 16844980272) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15033680028) (lf 1008905279020490804) (lf 9002983966861419020308) (lf 15033680028)) (node (lf 12953575599) (lf 8855355975473992138780) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 7896125307828606435400) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 1130533264412213352) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13355901063) (lf 3375437) (lf 972878683709308936) (lf 13355901063)) (node (lf 130304812884109) (lf 117660831432790) (lf 1098968476817063972) (lf 130304812884109)) (node (lf 42336231399437) (lf 7379508371979579588652) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 1107970729612066824) (lf 7449976939) (lf 7449976939))) (node (node (lf 9346855575561) (lf 3539327) (lf 8781388846397831544844) (lf 9346855575561)) (node (lf 11363716799950764785684) (lf 1135002771930857488) (lf 1071984262045827120) (lf 11363716799950764785684)) (node (lf 134704470319253) (lf 8265042160611307880494) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584161873) (lf 747687708499165220) (lf 7584161873) (lf 7584161873))) (node (node (lf 963870386419851410) (lf 963857187447791646) (lf 101164599869454) (lf 963870386419851410)) (node (lf 1564861) (lf 7084324429206577840156) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 7527172402059630149686) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 16845832272) (lf 2056435) (lf 2056435))) (node (node (lf 55528894341157) (lf 1135007172595253302) (lf 747680004737122326) (lf 55528894341157)) (node (lf 1728707) (lf 1134992876461064220) (lf 1728707) (lf 1728707)) (node (lf 827427) (lf 1080973870188331080) (lf 827427) (lf 827427)) (node (lf 3522841) (lf 7969624018563054534664) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1138821) (lf 3375405) (lf 8559955857719852957704) (lf 1138821)) (node (lf 1035923583015338118) (lf 1135014321366990912) (lf 972859988790345750) (lf 1035923583015338118)) (node (lf 15503777927) (lf 7896026205547059920926) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 963886876946251860) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3539287) (lf 972852292208951304) (lf 11476787339)) (node (lf 131403384971431) (lf 711654505045000208) (lf 9076870031144286797860) (lf 131403384971431)) (node (lf 16040648847) (lf 7527172396562072010796) (lf 16040648847) (lf 16040648847)) (node (lf 130307900154029) (lf 85221547048972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 112155286855696) (lf 76971183210508) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 918839882200645648) (lf 108857020432452) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 1008901982499110958) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 91269867372582) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 918828892922937388) (lf 738671708118220820) (lf 1269899)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 6510321749) (lf 7822320312737077985344) (lf 6510321749) (lf 6510321749)) (node (lf 8523751489) (lf 138005219033156) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 738665111048454152) (lf 4630585349)) (node (lf 1400875) (lf 954875276826345539) (lf 8560036937906308562980) (lf 1400875)) (node (lf 57730333745221) (lf 9298059819944828796958) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986815079) (lf 1135039055949430896) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835723) (lf 3244397) (lf 639588118269378572) (lf 112711552835723)) (node (lf 7583703087) (lf 810734797835190288) (lf 891803991053746214) (lf 7583703087)) (node (lf 62127843385361) (lf 8265105209906579554348) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 101165472792590) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117110136348821) (lf 774708756574732316) (lf 666610813397794830) (lf 117110136348821)) (node (lf 135802102669479) (lf 1080976068271767568) (lf 1108015258624950340) (lf 135802102669479)) (node (lf 5973401685) (lf 8265042163909842763828) (lf 5973401685) (lf 5973401685)) (node (lf 1135041811574325428) (lf 1130537658029604902) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10551960982613777399830) (lf 1008913530592428078) (lf 891794094777991188) (lf 10551960982613777399830)) (node (lf 1564735) (lf 8855301932278463594524) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 954868682575216704) (lf 14832803997) (lf 14832803997)) (node (lf 3219847) (lf 134150821412944) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 74771354484744) (lf 2617368583)) (node (lf 90671650296583557193433100) (lf 1008922877850550356) (lf 891813892295540772) (lf 90671650296583557193433100)) (node (lf 127556839325832) (lf 8855446048566051340318) (lf 127556839325832) (lf 127556839325832)) (node (lf 15503777959) (lf 1130512367248523272) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 3187075) (lf 828744804203675660) (lf 9961376916589078724614)) (node (lf 7717953587) (lf 918828887084204048) (lf 118753161936944) (lf 7717953587)) (node (lf 8929188018558074372242) (lf 8264961095818015064110) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946257) (lf 738675561106538518) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5838921751) (lf 1135014318951071772) (lf 9076536752677232869390) (lf 5838921751)) (node (lf 12416630964) (lf 138546921832464) (lf 9076897081329353392216) (lf 12416630964)) (node (lf 123159866687700) (lf 963869284760207412) (lf 123159866687700) (lf 123159866687700)) (node (lf 7986913369) (lf 129752774836272) (lf 7986913369) (lf 7986913369))) (node (node (lf 15033958556) (lf 98966986276916) (lf 9076843000750429503508) (lf 15033958556)) (node (lf 12819226783) (lf 8855392004271011168284) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 918844283602698312) (lf 14967038111) (lf 14967038111)) (node (lf 3375377) (lf 1130538761970434152) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1140924423) (lf 3490125) (lf 1098979473275912200) (lf 1140924423)) (node (lf 1062952877763674252) (lf 1135030259721961507) (lf 8560181053094384680996) (lf 1062952877763674252)) (node (lf 59928551661581) (lf 8264952087519248678956) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 666609712476880908) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898505) (lf 107212852920336) (lf 747674509326467084) (lf 44531361898505)) (node (lf 101716973740181) (lf 918833285130780688) (lf 108863999754308) (lf 101716973740181)) (node (lf 1098999269854716114) (lf 7822338317239982850094) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 111225344864161882050265136) (lf 101166076878884) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1543675913) (lf 1080953531370700830) (lf 1107986672933322766) (lf 1543675913)) (node (lf 2056381) (lf 7895981168451274506268) (lf 2056381) (lf 2056381)) (node (lf 1827037) (lf 900819989488533558) (lf 1827037) (lf 1827037)) (node (lf 114852565098911132447113276) (lf 130854233006190) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 900825483422752832) (lf 82468741185558) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 7822194193255813709854) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 8855392030659290234956) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 9076428662987640897544) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138823) (lf 3506477) (lf 675614715459846152) (lf 1138823)) (node (lf 2617548809) (lf 918844280247222307) (lf 8560262110191096102934) (lf 2617548809)) (node (lf 48933166964805) (lf 819742002056183838) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693637) (lf 9298239993616737894484) (lf 7315693637) (lf 7315693637))) (node (node (lf 1155085) (lf 3473755) (lf 1098953083654373384) (lf 1155085)) (node (lf 855780147877691534) (lf 819740897712504848) (lf 972868784883105830) (lf 855780147877691534)) (node (lf 130855441318030) (lf 8855337969871575646252) (lf 130855441318030) (lf 130855441318030)) (node (lf 139104396091597) (lf 972854493581082636) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1220629) (lf 117660831105040) (lf 972854491232206860) (lf 1220629)) (node (lf 11437260579116744491030) (lf 1080969471201902608) (lf 1098987168514752580) (lf 11437260579116744491030)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329169461) (lf 91269867536422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10478164998020038606868) (lf 1008900885470511148) (lf 9002758786880050085908) (lf 10478164998020038606868)) (node (lf 8389107757) (lf 7084369465202851627036) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 9298059838636526469184) (lf 6241820749) (lf 6241820749)) (node (lf 1024065) (lf 1130533262130511942) (lf 1024065) (lf 1024065)))) (node (node (node (lf 4630683653) (lf 3391803) (lf 8781388844198808289288) (lf 4630683653)) (node (lf 11745468587) (lf 1080976071694614604) (lf 9076545771971115532324) (lf 11745468587)) (node (lf 48933703852041) (lf 8265060166213724373022) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 698140414741495816) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552966797) (lf 3244399) (lf 6124985642184786214924) (lf 112711552966797)) (node (lf 3288702993) (lf 918821190502694928) (lf 9003056034351061729318) (lf 3288702993)) (node (lf 12396716465226405969936) (lf 9298167914032467279916) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 13503521126143666995246) (lf 1130531059349127182) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087519248530) (lf 900805692213452828) (lf 675618012652552206) (lf 954862087519248530)) (node (lf 135801968418967) (lf 1080980466318344208) (lf 1098987168514834502) (lf 135801968418967)) (node (lf 729175) (lf 7822338320538517733428) (lf 729175) (lf 729175)) (node (lf 7986667575) (lf 12349300784) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966579351) (lf 95665967882286) (lf 1062930883168206868) (lf 14966579351)) (node (lf 8523358271) (lf 7822320292945868685340) (lf 8523358271) (lf 8523358271)) (node (lf 9298167940976408625308) (lf 963875881829974080) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3449251) (lf 1044953871208480856) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3211591) (lf 1044909887320358920) (lf 9597689991)) (node (lf 90673421238057828838834188) (lf 1135023667417153620) (lf 1071957877390688292) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 1080950780444147742) (lf 1663051) (lf 1663051)) (node (lf 860233) (lf 1130522262853320712) (lf 860233) (lf 860233))) (node (node (lf 96217938911371) (lf 3416479) (lf 6125057699778824273932) (lf 96217938911371)) (node (lf 12282388627) (lf 1080958476085461008) (lf 1098987168514752560) (lf 12282388627)) (node (lf 64327135043605) (lf 7822284274044454305838) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584211025) (lf 85222218039318) (lf 7584211025) (lf 7584211025))) (node (node (lf 118208171532435) (lf 774708756708950046) (lf 78069889368078) (lf 118208171532435)) (node (lf 499763) (lf 7526983236581629083676) (lf 499763) (lf 499763)) (node (lf 778333) (lf 9298239976024551850036) (lf 778333) (lf 778333)) (node (lf 958569) (lf 138005084799024) (lf 958569) (lf 958569))) (node (node (lf 1351843) (lf 918834390481076278) (lf 6125057705276382412822) (lf 1351843)) (node (lf 12953559225) (lf 8855401011470265925660) (lf 12953559225) (lf 12953559225)) (node (lf 6510321745) (lf 954873080621727816) (lf 6510321745) (lf 6510321745)) (node (lf 3490065) (lf 5239505895649074839560) (lf 3490065) (lf 3490065)))) (node (node (node (lf 598025) (lf 3244369) (lf 972852292208853000) (lf 598025)) (node (lf 26941189349415) (lf 123153758814243) (lf 1062939679261327396) (lf 26941189349415)) (node (lf 100344827939107644646129676) (lf 7527091331768779194412) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564993069) (lf 698140415009931276) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 44533509398541) (lf 94562496643088) (lf 972854491231944716) (lf 44533509398541)) (node (lf 103916265447589) (lf 1080962874132037648) (lf 972886383511928902) (lf 103916265447589)) (node (lf 1098999269854716052) (lf 9298077843139431333934) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507124990184) (lf 1130512369127571492) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 153933104447496) (lf 1134993975838007326) (lf 6051207677487115059220) (lf 153933104447496)) (node (lf 2056383) (lf 774704906270769180) (lf 2056383) (lf 2056383)) (node (lf 1810587) (lf 918834387998048310) (lf 1810587) (lf 1810587)) (node (lf 1139548160517701820) (lf 10402529348) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1026919682161262724) (lf 954868685058244672) (lf 1107967979624464406) (lf 1026919682161262724)) (node (lf 1630279) (lf 7084333437505344225310) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 8855401037858544992332) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 6124958618387998687240) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204363) (lf 3506479) (lf 8559964864919107715080) (lf 1204363)) (node (lf 7046750217) (lf 963880277192015939) (lf 9076861016248450646038) (lf 7046750217)) (node (lf 57729796874311) (lf 8855301933377975222302) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906709733) (lf 9298167937122211463254) (lf 15906709733) (lf 15906709733))) (node (node (lf 24740957888523) (lf 3375457) (lf 9002983960264349253640) (lf 24740957888523)) (node (lf 1071961176664227982) (lf 954848888546885648) (lf 1107976775717486630) (lf 1071961176664227982)) (node (lf 53331750395977) (lf 7896125292435443646508) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104127590573) (lf 1130533258238197772) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5704491029) (lf 131954482479120) (lf 1107962482066587660) (lf 5704491029)) (node (lf 11437512784544503480342) (lf 963880277192015888) (lf 129749620490308) (lf 11437512784544503480342)) (node (lf 9076798002144061571222) (lf 7896071253637961613364) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664461525) (lf 91269867634726) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684861589) (lf 1135014320024813612) (lf 972858889278455828) (lf 12684861589)) (node (lf 12953559197) (lf 8264961085922410414108) (lf 12953559197) (lf 12953559197)) (node (lf 6241755165) (lf 8265060184905422045248) (lf 6241755165) (lf 6241755165)) (node (lf 925793) (lf 118757658394704) (lf 925793) (lf 925793)))) (node (node (node (lf 11074084997) (lf 3350935) (lf 747672309497905160) (lf 11074084997)) (node (lf 15772016811) (lf 1135019269370642508) (lf 90165322580004) (lf 15772016811)) (node (lf 99135164195684672269221896) (lf 8265096195010743402526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577798375) (lf 1130494775062216712) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828892453707914) (lf 3342703) (lf 666609716033650700) (lf 918828892453707914)) (node (lf 62125695672337) (lf 1080950779503951888) (lf 118759604551728) (lf 62125695672337)) (node (lf 5839167571) (lf 1135001672554086444) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090799) (lf 85222083657748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1237015) (lf 954848888547205148) (lf 738668407435853838) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1080981565829988368) (lf 1044953867785797712) (lf 9076653869361651925158)) (node (lf 729173) (lf 918833288486420532) (lf 729173) (lf 729173)) (node (lf 135805189939383) (lf 16844881968) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 15100797085) (lf 864790088998453300) (lf 972858889278717972) (lf 15100797085)) (node (lf 4228243487) (lf 900805695837372444) (lf 4228243487) (lf 4228243487)) (node (lf 6510338079) (lf 9298239982621621616704) (lf 6510338079) (lf 6510338079)) (node (lf 3358987) (lf 1130537661385048152) (lf 3358987) (lf 3358987)))) (node (node (node (lf 10134610055) (lf 3342663) (lf 1107960283043069960) (lf 10134610055)) (node (lf 130303739125901) (lf 1080981565829988419) (lf 90165322743844) (lf 130303739125901)) (node (lf 1663115) (lf 7895990184446622285868) (lf 1663115) (lf 1663115)) (node (lf 131957033582820) (lf 1130533257969762312) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10671480967) (lf 3539325) (lf 7305649320498383061004) (lf 10671480967)) (node (lf 1482805) (lf 918829986595848208) (lf 134148203872304) (lf 1482805)) (node (lf 102762974708232082422267924) (lf 9298023799943902789678) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 62129722695761) (lf 1044920335768289302) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782210711) (lf 900806791725080606) (lf 1044913185855242254) (lf 118209782210711)) (node (lf 516139) (lf 8855148809891132719132) (lf 516139) (lf 516139)) (node (lf 761883) (lf 7896071254737473241142) (lf 761883) (lf 761883)) (node (lf 1693418338862825560) (lf 16845832260) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 1351717) (lf 1008906383028650038) (lf 738672807629848598) (lf 1351717)) (node (lf 614467) (lf 9298167905236374257692) (lf 614467) (lf 614467)) (node (lf 15101305049) (lf 963880279876485192) (lf 15101305049) (lf 15101305049)) (node (lf 3408153) (lf 828739306377019400) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13422895238) (lf 3473749) (lf 1098953083654275080) (lf 13422895238)) (node (lf 61026184060943) (lf 1135039058432458864) (lf 8560262117887677497380) (lf 61026184060943)) (node (lf 129756131049612) (lf 7379562415175108132908) (lf 129756131049612) (lf 129756131049612)) (node (lf 68726792233005) (lf 85221546786828) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10035389090457605750796) (lf 98960543219728) (lf 101164465553420) (lf 10035389090457605750796)) (node (lf 134702591025301) (lf 918834384642424848) (lf 129754720993360) (lf 134702591025301)) (node (lf 65426915254295) (lf 9298113871936450363438) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 972867687720615972) (lf 7986913395) (lf 7986913395))) (node (node (lf 153937533632520) (lf 783720904101576748) (lf 7305586274501646270484) (lf 153937533632520)) (node (lf 1400987) (lf 7895990175650529263644) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 963870384271835190) (lf 1826971) (lf 1826971)) (node (lf 1040509) (lf 138003205521476) (lf 1040509) (lf 1040509))) (node (node (lf 3154436103) (lf 1008911880586788928) (lf 972878684648833046) (lf 3154436103)) (node (lf 98531217821732469624815622) (lf 7379508364282998194206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892547) (lf 9298167931624653324364) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 7969633025762309292040) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 90119) (lf 3326247) (lf 666607516205088776) (lf 90119)) (node (lf 127005875298439) (lf 1080971125838446656) (lf 1062931982679834646) (lf 127005875298439)) (node (lf 118210990497927) (lf 7084369466302363254814) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 8265105231896812109908) (lf 1990851) (lf 1990851))) (node (node (lf 9597722763) (lf 3424599) (lf 8707754990291166740488) (lf 9597722763)) (node (lf 91277957943850287122169870) (lf 138549404876924) (lf 9003056033251550101540) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 8855301941074556616748) (lf 13624729743) (lf 13624729743)) (node (lf 132507057873069) (lf 891797947766325260) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 109955995164688) (lf 1062950676525318156) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 1135007169977434128) (lf 1099005864776204392) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 963865986225324078) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577880243) (lf 1071946881670430756) (lf 16577880243) (lf 16577880243))) (node (node (lf 1286299) (lf 864785690951942188) (lf 828752501322055700) (lf 1286299)) (node (lf 4362575925) (lf 7527082315773431414812) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1080963974583681078) (lf 1663131) (lf 1663131)) (node (lf 1040481) (lf 130852286480452) (lf 1040481) (lf 1040481)))) (node (node (node (lf 7158066364012550996100) (lf 3473717) (lf 828752500516749320) (lf 7158066364012550996100)) (node (lf 1333091880531165192) (lf 1135017070347386952) (lf 7305658340891777351716) (lf 1333091880531165192)) (node (lf 48933703852101) (lf 7896107270340352737310) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547813) (lf 9298240000213807661152) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 6051171644292049518604) (lf 81000834017446539126980612)) (node (lf 62125695688749) (lf 85770362912784) (lf 91264834371622) (lf 62125695688749)) (node (lf 62127843418129) (lf 8265096202707324796972) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1130494775464869902) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117110136283283) (lf 8456265744) (lf 9076861010750892507148) (lf 117110136283283)) (node (lf 105015777091735) (lf 954875276826345488) (lf 1108004263508508740) (lf 105015777091735)) (node (lf 53332287348821) (lf 7527172400960118521908) (lf 53332287348821) (lf 53332287348821)) (node (lf 1135041812513980596) (lf 1062940781927301158) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1302559) (lf 819750800632234030) (lf 101165002522644) (lf 1302559)) (node (lf 12684992669) (lf 7822284264148849655836) (lf 12684992669) (lf 12684992669)) (node (lf 15101304989) (lf 8265096213702441074752) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 138004547862608) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1105927) (lf 3547567) (lf 8781397851398063046664) (lf 1105927)) (node (lf 59926672416805) (lf 963886874261880899) (lf 1098968476816900132) (lf 59926672416805)) (node (lf 128107668906121) (lf 8855401012569777553438) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 85221278515208) (lf 16040911015) (lf 16040911015))) (node (node (lf 17043571204103) (lf 3424633) (lf 9076464693983683182604) (lf 17043571204103)) (node (lf 1466419) (lf 819749693805658128) (lf 135252279214128) (lf 1466419)) (node (lf 16309215443) (lf 810743598894448686) (lf 16309215443) (lf 16309215443)) (node (lf 16040911023) (lf 1130531059751780372) (lf 16040911023) (lf 16040911023))) (node (node (lf 3691241495) (lf 1080971123422527516) (lf 7969732108252646506510) (lf 3691241495)) (node (lf 106115288719541) (lf 123153758814224) (lf 9003056061838852423768) (lf 106115288719541)) (node (lf 119311441764553) (lf 8265105214304626065460) (lf 119311441764553) (lf 119311441764553)) (node (lf 135805122822326) (lf 118757658394672) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 123158188507292) (lf 1008913530995081268) (lf 9076770943156391444500) (lf 123158188507292)) (node (lf 12953575583) (lf 9298077833243826683932) (lf 12953575583) (lf 12953575583)) (node (lf 1843423) (lf 8265060189303468556360) (lf 1843423) (lf 1843423)) (node (lf 3211535) (lf 1071984265065775208) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3391821) (lf 1044936277747367944) (lf 13356032135)) (node (lf 846771849111306380) (lf 1080987066810892384) (lf 1107975676206022692) (lf 846771849111306380)) (node (lf 59928820162629) (lf 7527082324569524437036) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1130538755527983112) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 3178881) (lf 9002749775282748817420) (lf 26939175854093)) (node (lf 93091568025196665124454420) (lf 95665967710224) (lf 1099005860212703280) (lf 93091568025196665124454420)) (node (lf 134705007239381) (lf 8855337970971087274030) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161841) (lf 1130494776941264932) (lf 7584161841) (lf 7584161841))) (node (node (lf 963870385950048390) (lf 1008895937332641822) (lf 972878684111962126) (lf 963870385950048390)) (node (lf 1548467) (lf 7379472334386467536924) (lf 1548467) (lf 1548467)) (node (lf 679963) (lf 8265042165009354391606) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 127555698122856) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 100066497904694) (lf 828753600967917590) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 7084324430306089467934) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1135017065716875336) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 8559919828922833928200) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3391789) (lf 9002677715489687502856) (lf 1204357)) (node (lf 1035927981061849222) (lf 105564056043584) (lf 1044917583902015510) (lf 1035927981061849222)) (node (lf 8486466154191170060422) (lf 8264961087021922041886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 8855446078252865290324) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 3359067) (lf 1044909887320621064) (lf 13624270987)) (node (lf 131403384971407) (lf 774704900767711248) (lf 101166210220070) (lf 131403384971407)) (node (lf 16040845455) (lf 7822320301741961707564) (lf 16040845455) (lf 16040845455)) (node (lf 139104396091621) (lf 137998105182220) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161207443) (lf 112163272884240) (lf 972854491232108556) (lf 14161207443)) (node (lf 1499191) (lf 954868679756480528) (lf 972886377069330500) (lf 1499191)) (node (lf 135804250415303) (lf 9298239972726016966702) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389566549) (lf 137999849750566) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 918828887084392492) (lf 9002749779680795328532) (lf 1286173)) (node (lf 4094074909) (lf 8855247889082935050268) (lf 4094074909) (lf 4094074909)) (node (lf 6510321741) (lf 7896107289032050409536) (lf 6510321741) (lf 6510321741)) (node (lf 8523620417) (lf 138001997496390) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 7969732104954111623176) (lf 1409392645)) (node (lf 3154485291) (lf 963882476215304259) (lf 8707610890496253411364) (lf 3154485291)) (node (lf 48933166948361) (lf 900806795349000222) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 698134917183275016) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049477) (lf 3309933) (lf 7969633027961332547596) (lf 95118293049477)) (node (lf 35737416622097) (lf 819741997224149008) (lf 1044926379995037734) (lf 35737416622097)) (node (lf 62128917192721) (lf 9298122878036193493036) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 85221681168398) (lf 1957999) (lf 1957999))) (node (node (lf 117110136283269) (lf 878296495806578716) (lf 828743704826249230) (lf 117110136283269)) (node (lf 135802102669463) (lf 1135019264605519888) (lf 972886377069412422) (lf 135802102669463)) (node (lf 6510288983) (lf 8855337974269622157364) (lf 6510288983) (lf 6510288983)) (node (lf 2023543) (lf 1107976778201088038) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399822) (lf 1080959579020197934) (lf 81369229721620) (lf 10551960982613777399822)) (node (lf 4362592311) (lf 9298023790048298139676) (lf 4362592311) (lf 4362592311)) (node (lf 16980353229) (lf 8265105220901695832128) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 138005084799056) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 891787497708060680) (lf 4764852231)) (node (lf 90673421238059478307651620) (lf 1080980466318344259) (lf 101166076264484) (lf 90673421238059478307651620)) (node (lf 1044953874296258696) (lf 9298167906335885885470) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1908841) (lf 85221278613512) (lf 1908841) (lf 1908841))) (node (node (lf 9961448974183116652550) (lf 3219847) (lf 675616915288408076) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 954857684640038928) (lf 127550328700976) (lf 12282405043)) (node (lf 1744981) (lf 819750798149206062) (lf 1744981) (lf 1744981)) (node (lf 62129856946225) (lf 747682760361295894) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 47832447049751) (lf 89620667678748) (lf 747675606690611214) (lf 47832447049751)) (node (lf 12886417590) (lf 6346391615862070296604) (lf 9076861061328427384936) (lf 12886417590)) (node (lf 119311374647496) (lf 8855446060660679245876) (lf 119311374647496) (lf 119311374647496)) (node (lf 974953) (lf 138004547862576) (lf 974953) (lf 974953))) (node (node (lf 303139) (lf 98964502765620) (lf 9003074038853966594068) (lf 303139)) (node (lf 1581121) (lf 9298113862040845713436) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 8265096218100487585864) (lf 1826975) (lf 1826975)) (node (lf 3408145) (lf 1071986464089030764) (lf 3408145) (lf 3408145)))) (node (node (node (lf 73735) (lf 3539277) (lf 1107986672530669576) (lf 73735)) (node (lf 8707709974640019669132) (lf 1135030262339436640) (lf 8707755005684329529380) (lf 8707709974640019669132)) (node (lf 100344827939109294114947140) (lf 8855247897879028072492) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 698139315498287116) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398543) (lf 89620801110032) (lf 101164465389580) (lf 44533509398543)) (node (lf 134702591025331) (lf 954862082686615568) (lf 12348686404) (lf 134702591025331)) (node (lf 990910679573217428) (lf 7896125293534955274286) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507192107241) (lf 90170355908644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5972877333) (lf 1080950779504255006) (lf 972855590743834638) (lf 5972877333)) (node (lf 1564851) (lf 8264916049926136627228) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 7896125297933001785398) (lf 1810643) (lf 1810643)) (node (lf 1139548161054703836) (lf 135252279214107) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 810742502000967812) (lf 900827140743299136) (lf 972859988790083606) (lf 810742502000967812)) (node (lf 97926681079912863791333380) (lf 8264916051025648255006) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 9298113888429124780108) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 5460875831733246869512) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 7305586267904576503816) (lf 1204359)) (node (lf 7046750245) (lf 918844280247222339) (lf 9076770944255903072278) (lf 7046750245)) (node (lf 57729259987013) (lf 7379562407478526738462) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 1080980467258097748) (lf 7315693605) (lf 7315693605))) (node (node (lf 15944059559947) (lf 3490139) (lf 1107960283043332104) (lf 15944059559947)) (node (lf 1071961176664260774) (lf 864776894657298448) (lf 1044926379994775590) (lf 1071961176664260774)) (node (lf 130856783528078) (lf 9298059827641410191404) (lf 130856783528078) (lf 130856783528078)) (node (lf 139104396091565) (lf 1044920335097200652) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1946329107) (lf 123151745310736) (lf 1044912086343876620) (lf 1946329107)) (node (lf 11437512784544503578662) (lf 1135012667535654928) (lf 1107994367903711300) (lf 11437512784544503578662)) (node (lf 135804116066455) (lf 819754096684089396) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104664576213) (lf 137999849914406) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606860) (lf 1008913530458210348) (lf 9076545763175022510100) (lf 10478164998020038606860)) (node (lf 8389107741) (lf 7379517370382741323804) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 900825487046672448) (lf 8389369941) (lf 8389369941)) (node (lf 8389533793) (lf 1130534361642156102) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 4630814725) (lf 3440955) (lf 9002749773083725561864) (lf 4630814725)) (node (lf 11611234443) (lf 1080976068271767619) (lf 101166076002340) (lf 11611234443)) (node (lf 57729796874249) (lf 8855355976573503766558) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 738675560167014408) (lf 7986798663) (lf 7986798663))) (node (node (lf 774704907278172292) (lf 3260783) (lf 666609713886167052) (lf 774704907278172292)) (node (lf 7583703085) (lf 954849988058529808) (lf 9076861025044543668262) (lf 7583703085)) (node (lf 12396716473473078722576) (lf 1008900882987483180) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503584177088541573166) (lf 1062934733740933134) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 954862087049461892) (lf 918823944650850332) (lf 828744804337893390) (lf 954862087049461892)) (node (lf 135802505322663) (lf 1135023662652096528) (lf 1107994367903793222) (lf 135802505322663)) (node (lf 6510288981) (lf 7896125296833490157620) (lf 6510288981) (lf 6510288981)) (node (lf 69826975031351) (lf 12349038640) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12819095695) (lf 107214061682734) (lf 1098959680724041748) (lf 12819095695)) (node (lf 4228309039) (lf 8265042150715703230492) (lf 4228309039) (lf 4228309039)) (node (lf 1826911) (lf 8855446067257749012544) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 1130531064315183192) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3227975) (lf 1062924286098276360) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 116559172321364) (lf 1098979475154960420) (lf 90673421238059478307602444)) (node (lf 1679563) (lf 1134993975972691998) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 1044920334828765192) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10671480971) (lf 3441021) (lf 738667307924226060) (lf 10671480971)) (node (lf 16308953267) (lf 1135001672419213328) (lf 118753162035248) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 7896071250339426730030) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584210993) (lf 891797948437413910) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145171) (lf 783715955963707422) (lf 891790796242944014) (lf 118209782145171)) (node (lf 499755) (lf 7822131141761518780444) (lf 499755) (lf 499755)) (node (lf 761939) (lf 1080962875072053300) (lf 761939) (lf 761939)) (node (lf 958553) (lf 135250333057072) (lf 958553) (lf 958553))) (node (node (lf 1368227) (lf 918834384642531382) (lf 738672805482364950) (lf 1368227)) (node (lf 106115624304824) (lf 9298122869240100470812) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510288977) (lf 8265105225299742343240) (lf 6510288977) (lf 6510288977)) (node (lf 3522833) (lf 5460866824533992112136) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9195012228) (lf 3375445) (lf 1044909887320522760) (lf 9195012228)) (node (lf 26941189349391) (lf 123156242088032) (lf 1071946878650286116) (lf 26941189349391)) (node (lf 130305886871693) (lf 7896026213243641315372) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930637) (lf 738675560435449868) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 44533509398537) (lf 107213926793232) (lf 1044912086343614476) (lf 44533509398537)) (node (lf 103916265447573) (lf 1135006070465789968) (lf 1107994372333289542) (lf 103916265447573)) (node (lf 1761367) (lf 918829989951537198) (lf 1761367) (lf 1761367)) (node (lf 16175186156) (lf 90170356006948) (lf 16175186156) (lf 16175186156))) (node (node (lf 1261056275651919880) (lf 89620801896478) (lf 675621311187435540) (lf 1261056275651919880)) (node (lf 1466539) (lf 6715398554930970476572) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 8265096208204882935862) (lf 1827027) (lf 1827027)) (node (lf 9335178535360133824700) (lf 16844980292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8412526040113556504708) (lf 954868679756505152) (lf 101165136642070) (lf 8412526040113556504708)) (node (lf 12027736550504451858498) (lf 7822203200455068467230) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1876131) (lf 9298122895628379537484) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 639585917098639368) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 9002686722688942260232) (lf 1335435)) (node (lf 3288637449) (lf 1008916274136809539) (lf 9076870023447705403414) (lf 3288637449)) (node (lf 44535120453641) (lf 9298023791147809767454) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443580645) (lf 1008923972731666518) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3408225) (lf 8707908112678497615880) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 963856087935844368) (lf 101166210482214) (lf 8781505959233624260750)) (node (lf 62127843418185) (lf 8265060173910305767468) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 1071941932861472780) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 138549404860432) (lf 8560262104693537964044) (lf 5704687637)) (node (lf 101717107957927) (lf 1008916274136809488) (lf 134148203872324) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 8265006135112823734324) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664461493) (lf 137999850012710) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14832345237) (lf 94568939765804) (lf 1071938082557001748) (lf 14832345237)) (node (lf 16980123837) (lf 8855256896282189807644) (lf 16980123837) (lf 16980123837)) (node (lf 8389369885) (lf 8855355995265201438784) (lf 8389369885) (lf 8389369885)) (node (lf 925761) (lf 138003205521488) (lf 925761) (lf 925761)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 747672310303211528) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 112158642372643) (lf 972867685371478052) (lf 8633859947400709554314)) (node (lf 99135754527523827993837576) (lf 8855392005370522796062) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638257863) (lf 85221278351368) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980775231620) (lf 3482023) (lf 7969660049559096819724) (lf 7527046286980775231620)) (node (lf 4362477585) (lf 1134993975837704208) (lf 127555697705008) (lf 4362477585)) (node (lf 5704933395) (lf 7084360467899201519662) (lf 5704933395) (lf 5704933395)) (node (lf 16175194343) (lf 101165472841748) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080563219) (lf 963856087936163868) (lf 828752500919402510) (lf 2080563219)) (node (lf 9076653869361651925142) (lf 1135024762163740688) (lf 1062968266563715152) (lf 9076653869361651925142)) (node (lf 6510288969) (lf 8265096207105371308084) (lf 6510288969) (lf 6510288969)) (node (lf 135805928259798) (lf 108862053597232) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 15101075615) (lf 918833290969448500) (lf 1044916484390387732) (lf 15101075615)) (node (lf 8523341871) (lf 7822338307344378200092) (lf 8523341871) (lf 8523341871)) (node (lf 8523604055) (lf 1080969472141819968) (lf 8523604055) (lf 8523604055)) (node (lf 3457291) (lf 1108004265991782488) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 101164197117960) (lf 11208351879)) (node (lf 103915460010125) (lf 1135024764781297750) (lf 972867685371641892) (lf 103915460010125)) (node (lf 1679437) (lf 8264925065921484406828) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 1071941932593037320) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222791) (lf 3359103) (lf 738667310071709708) (lf 11745222791)) (node (lf 64324987297813) (lf 954858784151683088) (lf 1044953867785797680) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 864786794422992942) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7584194641) (lf 1130531059885998102) (lf 7584194641) (lf 7584194641))) (node (node (lf 118209782145159) (lf 900827138461597726) (lf 1062927584633159694) (lf 118209782145159)) (node (lf 1007679) (lf 711654511487467548) (lf 1007679) (lf 1007679)) (node (lf 778323) (lf 8265006136212335362102) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 108864000450630) (lf 1024123) (lf 1024123))) (node (node (lf 3557138469) (lf 1008906378532118582) (lf 7969732112650693017622) (lf 3557138469)) (node (lf 680003) (lf 1008892086894460956) (lf 680003) (lf 680003)) (node (lf 123709958095064) (lf 9298167929425630068808) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424537) (lf 630578719186059272) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13422895236) (lf 3490133) (lf 1107960283043233800) (lf 13422895236)) (node (lf 61026049810471) (lf 1135039060579942512) (lf 8707836070477622345764) (lf 61026049810471)) (node (lf 1062970472097464460) (lf 7527136367765052981292) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016382146554406048989228) (lf 137998104920076) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10035389090457605750792) (lf 100066497314832) (lf 891813890684928012) (lf 10035389090457605750792)) (node (lf 134702859460757) (lf 954863182198259728) (lf 134152767570000) (lf 134702859460757)) (node (lf 65426780905495) (lf 954858786970566702) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1044925283906158628) (lf 16577896691) (lf 16577896691))) (node (node (lf 237595) (lf 878297596391964716) (lf 675621313334919188) (lf 237595)) (node (lf 2056363) (lf 8264925057125391384604) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 8855446061760190873654) (lf 1728715) (lf 1728715)) (node (lf 8523849841) (lf 127553751547972) (lf 8523849841) (lf 8523849841))) (node (node (lf 88859811120685952352403462) (lf 1008911876090257472) (lf 1098979474215436310) (lf 88859811120685952352403462)) (node (lf 14430052551) (lf 7822230222052832739358) (lf 14430052551) (lf 14430052551)) (node (lf 1892515) (lf 1008918475173527628) (lf 1892515) (lf 1892515)) (node (lf 3178789) (lf 6051198663690790535176) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3424553) (lf 7305577260705321746440) (lf 77978150488493595035746308)) (node (lf 819750800901554310) (lf 1135012670153392192) (lf 1107967979624628246) (lf 819750800901554310)) (node (lf 15503909063) (lf 7379517371482252951582) (lf 15503909063) (lf 15503909063)) (node (lf 1990819) (lf 8855401042256591503444) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3473751) (lf 9002902895471056437256) (lf 11476770955)) (node (lf 91277957943850287122137102) (lf 138546921832515) (lf 9076843009546522525732) (lf 91277957943850287122137102)) (node (lf 16040681615) (lf 9298023798844391161900) (lf 16040681615) (lf 16040681615)) (node (lf 139104127639757) (lf 891789700288266252) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 12013707411) (lf 109964249595920) (lf 1098979473544347660) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 100064014286864) (lf 1099008063799459948) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 8855446057362144362542) (lf 119311441748119) (lf 119311441748119)) (node (lf 16309182643) (lf 1107975678689460260) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302683) (lf 900814488306475052) (lf 738671707312914452) (lf 1302683)) (node (lf 4362575917) (lf 7822230220953321111580) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 1135007170112225334) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040449) (lf 138005084799044) (lf 1040449) (lf 1040449)))) (node (node (node (lf 1089541) (lf 3506485) (lf 738665110243147784) (lf 1089541)) (node (lf 1333122667527847944) (lf 109959619084355) (lf 747687703466000420) (lf 1333122667527847944)) (node (lf 57729796874309) (lf 8265042151815214858270) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1080987064327864416) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049483) (lf 3309923) (lf 639588116121894924) (lf 95118293049483)) (node (lf 4362477615) (lf 774706000279355408) (lf 972868784883269670) (lf 4362477615)) (node (lf 62128917192777) (lf 8855392013067104190508) (lf 62128917192777) (lf 62128917192777)) (node (lf 9298240007368015970476) (lf 85221681004558) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 99516339626117) (lf 13087260688) (lf 5534689832924518449166) (lf 99516339626117)) (node (lf 135802505339063) (lf 963882476215304208) (lf 1062977062656868420) (lf 135802505339063)) (node (lf 48934106603593) (lf 7822320306140008218676) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513849524) (lf 1130533259983028262) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551816850382935736334) (lf 900827139535339566) (lf 972878684514615316) (lf 10551816850382935736334)) (node (lf 16980091053) (lf 7896071240443822080028) (lf 16980091053) (lf 16980091053)) (node (lf 14832804045) (lf 8855392024062220468288) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 130852286480464) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3178821) (lf 9002758780282980319240) (lf 4764803079)) (node (lf 59926672416781) (lf 1008922875703066708) (lf 1107975676205858852) (lf 59926672416781)) (node (lf 127557845983430) (lf 9298122870339612098590) (lf 127557845983430) (lf 127557845983430)) (node (lf 16577781959) (lf 137997836648456) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3449251) (lf 6051207673089068548108) (lf 25840603766799)) (node (lf 3691421747) (lf 864785690750451728) (lf 108856349327408) (lf 3691421747)) (node (lf 14430134419) (lf 7379517380278345973806) (lf 14430134419) (lf 14430134419)) (node (lf 1080995317913796782) (lf 1071941933398343700) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 5838725143) (lf 1134996726765027356) (lf 8560027918612425900046) (lf 5838725143)) (node (lf 105565532897460) (lf 1135039055815114768) (lf 9076843038133824847960) (lf 105565532897460)) (node (lf 123709622509769) (lf 8855401024664405458996) (lf 123709622509769) (lf 123709622509769)) (node (lf 974965) (lf 127553751547952) (lf 974965) (lf 974965))) (node (node (lf 123158188507292) (lf 1080962877555081268) (lf 8781695095570539806740) (lf 123158188507292)) (node (lf 12819292335) (lf 918820094346887196) (lf 12819292335) (lf 12819292335)) (node (lf 15101321375) (lf 8855355999663247949896) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 1130534363923857512) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3440973) (lf 1062950676256882696) (lf 7305658333200028598407)) (node (lf 1062952877763674276) (lf 1080987063388209219) (lf 891802891542118436) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 7822230229749414133804) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 698136016963354636) (lf 15906726091) (lf 15906726091))) (node (node (lf 44531361898509) (lf 3277185) (lf 9076536751577721241612) (lf 44531361898509)) (node (lf 11363716799950764670996) (lf 864790088797028368) (lf 1108015258624950320) (lf 11363716799950764670996)) (node (lf 121510599237781) (lf 9298059828740921819182) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129454063665) (lf 90170355744804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 963870386419851398) (lf 1008893184392585246) (lf 1044936278150021134) (lf 963870386419851398)) (node (lf 1548459) (lf 7527046286976412385308) (lf 1548459) (lf 1548459)) (node (lf 614427) (lf 8855337975369133785142) (lf 614427) (lf 614427)) (node (lf 2072701) (lf 138004280049768) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 900825483422728227) (lf 9076545764274534137878) (lf 99517413499013)) (node (lf 46734412128261) (lf 7379472335485979164702) (lf 46734412128261) (lf 46734412128261)) (node (lf 843811) (lf 7896161338824648720460) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 8707493781512778776584) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3440941) (lf 675614714117668872) (lf 1335429)) (node (lf 8486322024707295297670) (lf 105561572532288) (lf 1062931982679932950) (lf 8486322024707295297670)) (node (lf 1646665) (lf 8855256897381701435422) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 9298167936022699835476) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3391835) (lf 1062924286098538504) (lf 13624500363)) (node (lf 131404458746023) (lf 783712100156669968) (lf 91264028901414) (lf 131404458746023)) (node (lf 130856783528134) (lf 7896107278036934131756) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507057823949) (lf 972854491231772684) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161436819) (lf 116553870237712) (lf 891789697402585100) (lf 14161436819)) (node (lf 30239992635415) (lf 963875879145439248) (lf 1044943972181000260) (lf 30239992635415)) (node (lf 119311441649815) (lf 1080959576537169966) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389566517) (lf 101166211096614) (lf 8389566517) (lf 8389566517))) (node (node (lf 10478020865789331144716) (lf 918841537910636588) (lf 9076536755975767752724) (lf 10478020865789331144716)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 8265042170506912530496) (lf 8389402717) (lf 8389402717)) (node (lf 1024113) (lf 1044943975603830854) (lf 1024113) (lf 1024113)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 8560027915313891016712) (lf 2483134469)) (node (lf 3020251147) (lf 1008918473160097859) (lf 8781397866791225835556) (lf 3020251147)) (node (lf 57729259970569) (lf 7822338308443889827870) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986864231) (lf 698136016694919176) (lf 7986864231) (lf 7986864231))) (node (node (lf 112710479093893) (lf 3342701) (lf 5534689831825006821388) (lf 112710479093893)) (node (lf 62125695688721) (lf 864777994168942608) (lf 8560262118987189125158) (lf 62125695688721)) (node (lf 12396716473473078755400) (lf 963864886713696300) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 69826572574767) (lf 85221681266702) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 666610815545278478) (lf 810733704834072708)) (node (lf 100617327796375) (lf 112158642372624) (lf 1044943972181082182) (lf 100617327796375)) (node (lf 5973401673) (lf 9298059832039456702516) (lf 5973401673) (lf 5973401673)) (node (lf 8523800663) (lf 1130538757541249062) (lf 8523800663) (lf 8523800663))) (node (node (lf 10671546511) (lf 1135002774548742190) (lf 972858889278619668) (lf 10671546511)) (node (lf 4362592303) (lf 864776898818342940) (lf 4362592303) (lf 4362592303)) (node (lf 14832738461) (lf 8855401031261475225664) (lf 14832738461) (lf 14832738461)) (node (lf 3326211) (lf 135250333057104) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 74772159791112) (lf 4764917767)) (node (lf 90673421184014633310388236) (lf 1135023665269669972) (lf 972878685588357156) (lf 90673421184014633310388236)) (node (lf 1044953874296258696) (lf 1008893186406088734) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7584161865) (lf 137997836746760) (lf 7584161865) (lf 7584161865))) (node (node (lf 9961448981879765196810) (lf 3375485) (lf 7969669056758351577100) (lf 9961448981879765196810)) (node (lf 12148170899) (lf 963864884028997648) (lf 134148203774000) (lf 12148170899)) (node (lf 64327403610181) (lf 7379562416274619760686) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584211049) (lf 85222217875478) (lf 7584211049) (lf 7584211049))) (node (node (lf 84023517546408279781031942) (lf 85770363232284) (lf 828753600431046670) (lf 84023517546408279781031942)) (node (lf 12886417588) (lf 6641539521041959993372) (lf 9076897090125446414440) (lf 12886417588)) (node (lf 123159866687688) (lf 9298167918430513791028) (lf 123159866687688) (lf 123159866687688)) (node (lf 974937) (lf 130852286480432) (lf 974937) (lf 974937))) (node (node (lf 319523) (lf 864791194952532022) (lf 9076861015148939018260) (lf 319523)) (node (lf 1441187619047702576) (lf 954848891365916700) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1843297) (lf 8855392028460266979400) (lf 1843297) (lf 1843297)) (node (lf 3440913) (lf 1130537662727225452) (lf 3440913) (lf 3440913)))) (node (node (node (lf 139273) (lf 3178833) (lf 891787497708224520) (lf 139273)) (node (lf 1062952877763625100) (lf 1135030259721961539) (lf 972867685371740196) (lf 1062952877763625100)) (node (lf 100344237589254090412032012) (lf 810742499382820908) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 666609718919331852) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 86865915133968) (lf 891789696731316236) (lf 26939175837705)) (node (lf 134702322573477) (lf 963869282075574288) (lf 129754720993348) (lf 134702322573477)) (node (lf 1098997070630109332) (lf 8265060175009817395246) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124990184) (lf 137999715696676) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 5972877321) (lf 1080971123556745246) (lf 1044913185855504398) (lf 5972877321)) (node (lf 1564843) (lf 8855211860285916020764) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 8265060179407863906358) (lf 1810635) (lf 1810635)) (node (lf 1139548161054703804) (lf 108862053597252) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1026919682631049378) (lf 918839888039215168) (lf 1044917583901753366) (lf 1026919682631049378)) (node (lf 97926681115941660810297348) (lf 8855211861385427648542) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 954875279644983372) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 5534662808028219293704) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335431) (lf 3440943) (lf 675614716265152520) (lf 1335431)) (node (lf 3288653833) (lf 918844288233209928) (lf 9003056025554968707094) (lf 3288653833)) (node (lf 40136939708425) (lf 7822284265248361283614) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564549) (lf 1135023662786642004) (lf 7852564549) (lf 7852564549))) (node (node (lf 24740152582155) (lf 3539291) (lf 8560262102494514708488) (lf 24740152582155)) (node (lf 1071952929991475342) (lf 900805692213133328) (lf 1071947978161651750) (lf 1071952929991475342)) (node (lf 130856783495310) (lf 900814491930394668) (lf 130856783495310) (lf 130856783495310)) (node (lf 132507057627309) (lf 1130531059214909452) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425491) (lf 123158389325840) (lf 1062926485121794060) (lf 5704425491)) (node (lf 11437512784544503578646) (lf 105561572507664) (lf 118753162035268) (lf 11437512784544503578646)) (node (lf 9076798002144061571270) (lf 7379562419573154644020) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104664576181) (lf 891803996086911014) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 1080958479508570156) (lf 101165002260500) (lf 85837127663780156267462668)) (node (lf 12953559221) (lf 7527091322972686172188) (lf 12953559221) (lf 12953559221)) (node (lf 6241820701) (lf 7822338327135587500096) (lf 6241820701) (lf 6241820701)) (node (lf 8389533761) (lf 1130537660177088582) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 9463472261) (lf 3506491) (lf 747672308155727880) (lf 9463472261)) (node (lf 15772000427) (lf 1080976073842098252) (lf 90164517273636) (lf 15772000427)) (node (lf 57730333745161) (lf 9298077834343338311710) (lf 57730333745161) (lf 57730333745161)) (node (lf 6912794663) (lf 1130493675550572552) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 3285391) (lf 828743704692031500) (lf 918820095354028164)) (node (lf 35737416605713) (lf 963857187447488528) (lf 12348588080) (lf 35737416605713)) (node (lf 101553901350691461164236816) (lf 9298239971626505338924) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13503584177088541540398) (lf 1130485979774369812) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822230220957683957892) (lf 918820090991370268) (lf 9076473702282449567758) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 116556688949264) (lf 8560262136579375169606) (lf 135801968320663)) (node (lf 6510288981) (lf 8265060178308352278580) (lf 6510288981) (lf 6510288981)) (node (lf 113039213249465437307715638) (lf 16845832240) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 8191210140077751713934) (lf 819754099167117364) (lf 891794095449096212) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 8855337961075482624028) (lf 4228309023) (lf 4228309023)) (node (lf 6510338135) (lf 9298167925027583557696) (lf 6510338135) (lf 6510338135)) (node (lf 3514795) (lf 1130533263338471512) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3260743) (lf 1071931485487235080) (lf 11208302727)) (node (lf 95119232770189) (lf 116556688949315) (lf 1107986674409717796) (lf 95119232770189)) (node (lf 13758980235) (lf 7084333445201925619756) (lf 13758980235) (lf 13758980235)) (node (lf 132506789388489) (lf 1130531058946473992) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11745222795) (lf 3473789) (lf 828752500785184780) (lf 11745222795)) (node (lf 16308920467) (lf 94566456066064) (lf 127550328799280) (lf 16308920467)) (node (lf 102762089264516544363790356) (lf 8265006131814288850990) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856716849) (lf 85222218137622) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 100615985488007) (lf 819744752982736926) (lf 78070694674446) (lf 100615985488007)) (node (lf 1007677) (lf 7895918118056491204636) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 1135006070600597556) (lf 761931) (lf 761931)) (node (lf 7852597337) (lf 138005219033136) (lf 7852597337) (lf 7852597337))) (node (node (lf 1400995) (lf 954863187500105782) (lf 738672806824542230) (lf 1400995)) (node (lf 565315) (lf 963856090620674076) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 8855401035659521736776) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 5534653800828964536328) (lf 3277079) (lf 3277079)))) (node (node (node (lf 109960357789828) (lf 3391829) (lf 1062924286098440200) (lf 109960357789828)) (node (lf 26941189316623) (lf 123153758814275) (lf 1098968476817162276) (lf 26941189316623)) (node (lf 129757137707210) (lf 8264961094718503436332) (lf 129757137707210) (lf 129757137707210)) (node (lf 68727060930605) (lf 1130493675819008012) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10035244958226898321416) (lf 95668450738192) (lf 1098955282677366796) (lf 10035244958226898321416)) (node (lf 101716973625493) (lf 98964502642704) (lf 118759604551760) (lf 101716973625493)) (node (lf 65426915254343) (lf 8265096203806836424750) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175186152) (lf 137999715794980) (lf 16175186152) (lf 16175186152))) (node (node (lf 153937533648916) (lf 86869874860062) (lf 828744804740546580) (lf 153937533648916)) (node (lf 1466523) (lf 7084333436405832597532) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 8265105215404137693238) (lf 1827019) (lf 1827019)) (node (lf 8523800687) (lf 118757658394692) (lf 8523800687) (lf 8523800687))) (node (node (lf 1368103) (lf 963875884313002048) (lf 891813891356016662) (lf 1368103)) (node (lf 12027664485213765386246) (lf 8264925058224903012382) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1925351) (lf 963882478899740748) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 828740405888663560) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1597579) (lf 3375413) (lf 9076473698983914684424) (lf 1597579)) (node (lf 7046832165) (lf 1080973869248479299) (lf 747687701318516772) (lf 7046832165)) (node (lf 57730333745223) (lf 864777998329970718) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638241445) (lf 9298239994716249522262) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143965709) (lf 3440993) (lf 9003056017858387312648) (lf 42333143965709)) (node (lf 3288719405) (lf 1008892084880637968) (lf 1044936279760633894) (lf 3288719405)) (node (lf 44535388905489) (lf 8855355984270085161004) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 1098963530625744908) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 46732801187861) (lf 138546787147792) (lf 8707836057283482812428) (lf 46732801187861)) (node (lf 101717107957911) (lf 1080973869248479248) (lf 135247849717828) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 8855301945472603127860) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664330421) (lf 972868789379727398) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12684861581) (lf 94566456254508) (lf 1098959680723877908) (lf 12684861581)) (node (lf 12685058221) (lf 819740902544556060) (lf 12685058221) (lf 12685058221)) (node (lf 15101305045) (lf 9298077853035035983936) (lf 15101305045) (lf 15101305045)) (node (lf 794689) (lf 127553751547984) (lf 794689) (lf 794689)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 7969741112153366380552) (lf 11074117765)) (node (lf 1417261) (lf 112161125810252) (lf 1044925280483147812) (lf 1417261)) (node (lf 128107668906183) (lf 9298113863140357341214) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257831) (lf 137997836484616) (lf 15638257831) (lf 15638257831))) (node (node (lf 918828892453707908) (lf 3539313) (lf 8559955859918876213260) (lf 918828892453707908)) (node (lf 7583703057) (lf 86869874556944) (lf 129754720993328) (lf 7583703057)) (node (lf 14430150867) (lf 8264952088618760306734) (lf 14430150867) (lf 14430150867)) (node (lf 132507192058031) (lf 891797948303196180) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3691175955) (lf 1008892084880957468) (lf 738668408778031118) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 117656200593424) (lf 1062977062656868432) (lf 9076626847213796245654)) (node (lf 794713) (lf 8855392017465150701620) (lf 794713) (lf 794713)) (node (lf 135805928259766) (lf 138001997414448) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 15101075613) (lf 954862087988478004) (lf 1062930883168305172) (lf 15101075613)) (node (lf 8523341855) (lf 7896125283639350624284) (lf 8523341855) (lf 8523341855)) (node (lf 6376054815) (lf 1135012667670364224) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1130538760896692312) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355835527) (lf 3408201) (lf 891813890416492552) (lf 13355835527)) (node (lf 130304812884133) (lf 1135024762163740739) (lf 1044925280483311652) (lf 130304812884133)) (node (lf 44535388921925) (lf 783720901618548780) (lf 44535388921925) (lf 44535388921925)) (node (lf 131957033582792) (lf 1130534357481406472) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 11745353871) (lf 3383707) (lf 7969732107153134878732) (lf 11745353871)) (node (lf 11363464594523139899412) (lf 963865983540641808) (lf 1062968266563715120) (lf 11363464594523139899412)) (node (lf 134704738771155) (lf 7527172397661583638574) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584194609) (lf 1071941933532561430) (lf 7584194609) (lf 7584194609))) (node (node (lf 819742003734659206) (lf 918821190502998046) (lf 1098956382188994574) (lf 819742003734659206)) (node (lf 417835) (lf 6420241642551826022428) (lf 417835) (lf 417835)) (node (lf 778315) (lf 8855301946572114755638) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 138001998348358) (lf 1040507) (lf 1040507))) (node (node (lf 6778429477) (lf 1008913531129298998) (lf 8560027923010472411158) (lf 6778429477)) (node (lf 1630403) (lf 9298239962830412316700) (lf 1630403) (lf 1630403)) (node (lf 843877) (lf 1008916276150272072) (lf 843877) (lf 843877)) (node (lf 3473689) (lf 7305541231908302716936) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1138699) (lf 3539285) (lf 891787498379329544) (lf 1138699)) (node (lf 61026049777679) (lf 131952335110256) (lf 8781623046772594769956) (lf 61026049777679)) (node (lf 1062970472097464460) (lf 7822284272944942678060) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623227781164) (lf 101165472776204) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10035389090457605734408) (lf 100060054863888) (lf 101164465651724) (lf 10035389090457605734408)) (node (lf 134702322458773) (lf 963870381587218448) (lf 135252279214160) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 8265105211006091182126) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16443662547) (lf 1130531060825522212) (lf 16443662547) (lf 16443662547))) (node (node (lf 253979) (lf 810742501865848876) (lf 8559964871516177481748) (lf 253979)) (node (lf 2056347) (lf 783712105525526556) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 9298167919530025418806) (lf 2056403) (lf 2056403)) (node (lf 8523849825) (lf 138004279394372) (lf 8523849825) (lf 8523849825))) (node (node (lf 100617059360903) (lf 1008913531800387648) (lf 1107986673470193686) (lf 100617059360903)) (node (lf 15503794375) (lf 8264952079822667284510) (lf 15503794375) (lf 15503794375)) (node (lf 1990891) (lf 9298239989218691383372) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 6124985639985762959368) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p38625 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x525e32d860904761aec14c5475909223340289474a92b00dc03a5493806e01da358c4e90d62496aa48c3d305ea0d3aa47c511291b0cb40b1548b85f613a4394548985f60d3aa43c32d06995216331867ca907066405b5481861a0d32a3fc199038150d631e83df087e50d2a3ec0e9247551e634b86f4a8b317ec2fe8024a78717242c348c389a649da39bc3df0c7610fc9e145e98c620fe21f6d27107da51ec305863f0cba49349e391db24b6184c93985e924ce10fca3946b18c2e49da19ac70107010cc6198833507010fb693883ed0c361ac431e865d087e48ec9378217249a516491346b187da499c2f4863f28f517a6a3c92790c6a011c1ec861b0cb61b24376927524761ddc10b924d244e4f1c0ea820d0416476c1868271288a13f442c88991172230c35885e90e6d51e631d923b042e4934913832b28b90fb61f6947928fa49e43a7926ea8fb51ec31e81d5041a0cac926547987da18f41ef843f081a5104286947887db499c939924d07da51ee9138217247551e693b94778e8e49e2a3ac85328110fb602383d903aa18fc9e3820d0416476c195832324f2511442988cd10920fb2a39c16f24dd0fb61ec945b02d6462ca30925b1dee3bd41f6845d08d6437401e8199027204c49b1801b017951c693a848b228551be3a79278a8db0cac106546b8c361972a34d44d0d41519e3e987f2a8cb08ec1c054638c7e4f1aa30c4cd07de496aa2fc8d3113a175aa2ec1d50419516e015925aa8b34f1c0b791daa8af0f6431a84f707f551569c18852a8a7002400a84e905f604d2a28c8991005214642888468a1717fc36345078a16141c2c3544f865a49e2a26c5ff0e45147e1eb8617099e0fba1fbc3d907ed147628e85750a3d512e26883eea89315441fe854aa88f00f40cc9410a88b18d427e83fa8683191c02c840c867f0cfc1b68340a88700dc3a254418c3a1972a1fc0490102001aa1ec72305a21aaaa1dc03b2873016403c543791821f1aa1ac50f081950ce006800902bd50c600481608faf22dc3eb430b888a01ea183c30b06ca0c1aa17c5c907fa145a9c0c0652701059e01b8075002602e20b1c167002a058aa16c1d3007e07b2395c45509211c9e082812e8d571cac2f887268d4f1aac2f786a6a857235c408c8bd102150a638787111b51023624b848f011a0382a13c22d0509509604280b4a8470c9c1908380841f0f241e5820ea84304140b0541f8bda50762f786c6a83702845e04851919621441fc54198cca1aa2a0bc08501c11d1604280b88e831d042fc8744a82b0f0c9cc483986c2211441c482d918e20b2a09c26704de08d405b5411810a02daa07c18b030a02daa06c1d7046a0092a05c0170c11502631b83f987b20fe2a03c3d900a20feaa02c2cd0701500e0ea86450c1150062e28490a7ff191402b820aa7fb014c9ef53fba7f62bd43868aeca7f71c3c3888b34903b230440e53f9a7d621ba9fbc7491f614fd61198292a7e7235443cc8c710f14fc630487630e06161a308c1cd005e18440f253ef8c72196a9bec0070ffa232c3d248c5839a4df40f247b38f6623129f6c3d707d90fd61ec83f4a7d7232c42853e98ae6161423c53e780aa01da9f0c76327c14f961768380a7c70f5c307842707d94f8637f8586a7bf08cc04580e0a7bb1c7c3b840bf820a04c205dc0bb001602fa9edc4a301f54f662d38478a7af05fc1db814503554f5638d87150c114f4e28193d191121fd29e7c78f0ef6389a3cbcc4f0efa312a3c5c78b1b7236d43be8db68f171e2c71387811c491e2e3c587971c511dce2d68772a79b1d843b887730dfa188430441338266003409c407d83a600ec31282f903e501ee03e800900f54f2e02a807a8f57001c3d587a8a793227c3eec8c70fb94f1e0ea832904194f16274854aa787143420653c181160a2407053bf839216940e053bd85aa0e029ddc2cd06754ee60d780e1003605829dbc43f0ded4ed625f8586a767169c2c348b1919622c2974c899109920060d7815f003603823a1c6fd0e851ec608383808c571ec4400409183160242314c6290c564ba29d8c6430c960a529d7c5a1275b115423c539d8f121dfc65b47f1a73a1fc29d5c64904194ea60ea820ea74f0e5c1ea53a58216057a9d1c10502bd4e8622a8494a73f037c14c539d91be226a9cdc129024600929ccc23305314e5e2d384eca72b0754325820ea7271a5c23d539187320f529c7c84b271b23043e048ab918222aa9c5c6fd0e454e269c48e250d2e32ca9c4c6930d3e32c29c3c5a307464e163b08772a707233442453818c960832440c8df11014dfe3e9889c901b234c40648898f662212417c889114620ba9bec84d11321ffa9bdc39926d94de641188c70fd14dde0379022a6eb1ecc4168316a6e708cc14a46618bda1cfa32fc65f0bda198246cd35911b14dc6320873ea6df075c0ec8380a6db08cc135536b875a22923dac7b50fa203ea3f3c83f0fa7234c3f347b78f6e1f4a410c8d310414da61f083e30b0d4d9e29484bb09b14d961749360a6c70b349b0c233073e0e029afc17d0b3a064a3dcc7b91102140a452c2c7062d1e9e3d388a50bd5206645e8818902b237c40a535d820a0092468c8d311a14d6e46f87f08ff3228c3fc48dd91be23729acc7b70fd94d5e0be809d032a03ec9aac7e711a61f329a9c66f06f6161a9a8c459091d) (ReplayFast.packedGroup 6 0x4a0a926c46727c548ee01684d108ce0faa473c02d0f55237e2ba857d0921234e322820a916f15ac45b48cda4721b9c93548cb8b8a1caa463c30d02c52306325840c917b18f420648b78ade1242453d36924e51ea607287a891470e449ab4899807a48ea400c05b1001225e02d93b8912b1d949a946b18d9a1ac2449c3d9288921f63b093dc832705f40c941a782fe069a0d6c17f03591dae3ae876a83cb07340f2419582fa06520cbc17d032d063e0be818e832305f40c843e987ae0fa21f5c3d707d50fc61eb83f0835705fc0d541a982fe06a20fec1cf03f90fee1ec83fa8ef31d7c3bc4845885649323fdc8450ff51fbe42287ee8fc721143f147d5908a1f5241ac8a3106921ae451887c9077228c43547e191461f823d7c83b0f5d1f2641d87c88f5b22643d647a5917a1e92434c8bd10d1218645e8860901322f440447d1917a1f42411c8c71045201e46388069067234c41947bb91a61eea432c8d310c920de46f88368107237c041482991be20a2448c8b711cd21ce46088728f7f23343df40079196001a2f5c8a70bd515a644b8568911f22442b4488d912615a241bc88d0ad120d644a85689067223c2b44361906e0d823dec83506c11eee419836081071eec04147a58f7a020a003c7a5000d1eb63d680068f5f1ebc00354ab8bfe1a8a2f4c04d0bd152a602a9494841f075410753ff83aa4ffaa04c05128111dce3b08772a78301749e0411183120442384c7630e1108f60eb823c84170754105420983aa08220d1c185034507d60e981f483e7074c0f941ef83a607ba0f8c1d303e1081e0ea82068cdf1d9433747718ec21dc23b7c7610edd1db63b0876c881b0f7c20642d983b20b62265c3e3099507b60e981ec836f061c0db47758ec21dd219bc061066d450e3239142a8c70184a31539580ca4e52a53c04d00a244e2a51c37506de0ceaa3ec34b072e0d32a3dc4bf0a2d51de3e18846a8e70694068426f85e20e02134c26906ce09baa36c56f0929517e220807a84c7098c1c053638102033293bc6c10ded49360199276a47706640979227803602d21a0c44107be14341a0502b8cca1a82175c1a50391032691d82eb244e086406442eba49a40aca2d82ea8fdb0f1c9b1428f8fda0d844518836841b015c0ea93ff0c8a0a2c147820ca8b7015c424480590762012106c20d28970c741c0543588aa11f29d5c66526a10cde0ea833727554e062be8520a4f309c406642f583aa0cac324820883371154247413985ea066c09c484983aa212243bc8d310ed49de1eb860f28951f9e3f383cea4b70f6492d5273a7c2161c08684ca87df0f5c1f7502ba05648ea938c3a3070149be31683f8a31707548c5526781ae009292dc4f907f5221627f8569110a231c448518b86524e0286ed45f10ed40ae815822301912126324946c8cff096c1c042eba4f21d34064d23b0192103c86e902b05d6016493887c12316496c1eb863d0cfe21228edc063286913862708586891312242c3514387be018c28a840ca1bb01cc0644497879a0702249c4930aee125a418c1a502c10bae93380c905d620c493748b3819a1f0e46587c2909b230445942eba4e20c2c17546b1848e184c23594848cff032420792710cbe1b2432e94410c16186c93b9273048e11ac358884d113222b43b4867e85d70bac815407f80fe0332358d25b0c161ac401983f090b306bc0b04849a9264372175c2eb019120c6209925a899f237c418836085d7105c92d40c981920bac02c902b00ca51ea175c0c924e2499c92682eb00ae489c0299143247609dc022805523b618dc0e783d90012004c185926f09f20fec4298859119a2264424880303fa0c341a5925b02da462c17d92770a3e133c30b803107d2437422e9482a4eb1da465042eba4e20bac0644ef7873e0c22175d02b05d651ea77ad3bf0392230e2e285dc8f8f1bf439e46b18c3a230c92d42eba05601848ed947300ba450c03091db249a18fc9338045002e002400a945b02d6462ca2986b128fa0baa358d277065651da175c3d91dee3bd41a5834d04120bac17a83c304e20e0414592750bd2214c42a88cd118221243e386b1019a04c4040819921b9518630d86650dda1a92358c6b128c10fb62ef83f8819349c41f6902b01925146221807a8f8300e403b40c981920fb4815927124ce493403a945128c6489c3e0923aa8a30fb4815927100ea00e48c5830b24de05b48ed47c18c6e01440e7800b001a00dc86e80e5228606bc070815f281209c4186945110b103261f6902b24e21f04064547183aa4e023e0c63d0886510432f865d24ee496c364860b0c360f5c9398079004e00e401b918b21ba134c23583ef109a212c44c88c1115a1f04a388247247551c633e80a50cc60204a3844f389d21542277c4ef0ada13caa37c0812945513e1cc82648193499c1ec83ed205649c492694a723b6518c91380510c6e01ec222926f00ea003401b944f21ba0fec42a88c10f8e51bca1981a5035e450c91d808104ee0322a37c32d28dd529e03d844524de05b4a53543fa87e2152a27c4f509ee513c0b2543f91821f1c06447a98c6e01440e783d9010209dca1f87af0f5a1ea441d8899119a216c40187c507f607f40a680c8a94f462ca52c03900e9528ea4f9456a9430fe4a4fc0cd293b50dc42a5451a8a207f2a4dc63b0cb552662be85770a2d)) (q (ReplayFast.packedGroup 6 0x324025805700f6103c3689250919b096c463c669010d22ce040846728ed21be1e083d4908b00c42338831896621c4437938327d60fb2368c04d0c5a0fe442a88730da248d407684b3292a4922368c6e724690fa61f4923c8bd301342f4827b293d12c637386d12485083e324820a81a3012c02b807b081e03240688523088248ec258949521b6039c9268467109621cc46640d18192012c4638057292a52cc03d840f294a01d401384470c96462c105820f04e2034491d84b121be4774040924d009222cc42340d184e252cc41891410dd221143608b3b01a22aec0a384b5298645ca422d14b108a4f74425514ba1c2119c8a55141a966450491f514ba50649cc259887110de4e0c45893ed0bc2177c3595149a3ae43640249362a28348dc86a924d08ce539a869c23b0c11239e2ba857d0929231ea83924e841f083c2f340d18a5a2cea067c0d1000a033a428c329040e058c13894728f8b15ec2c284908e8709ec35946178bee1a822f3c5cd036d021e043823c896312c4935844524d112c6220844324f50fa63a8923528b6491a065d24d08ce5412025c07b009644e489d80cb009644ec06484b101e64294a549131227201ec1f491410c6e529c20784f907f6216c4028759228e0aa40fe830d0622452c31d87430eaa4522258c04b227201ec89d84b10197451422280ca8963012c89c80c900f60fa48a0913b081e1ba42ea944487d344ec22180cb8432451a025c07b081e0324025804d07d2487c07680cb2452111491592230c5a1b9c30783f910a621549c187bf286e21cc2f384b5096600dca4a85cf08ba004c2a594832a19032e06483e9243e03b4025804d00f6103c06591d309f20fdc42988550f7e50dc43985e7292a004c01b84b08bcf488c07690d32962020401884b3014a0a9406640cb81da103c02a94a921a6013491194b1006252f40d294212302134406583eb0bce21421f4c04b009a032403d840f0c6e502442a885b286e2014473844507d203b413b80d103fa1f1430b814523b9185e025807b081e0324a0483e910aa21cc076853f0dd212d21f4c07b11ce1114207804b019250244299383118e48f491b91d5230e52cc0b68037292a460c91a8013002a0664a41812f0262117417d84cd248a185c1f451878096032403d840f118e47544738445247a13e41f994f491cf01ec207804b0192502442d880510aa50dc31b804d11ce03b413b80d103fa1f140a291de91cf01ec207804b0192502442d880510a64e0c31b81cf009a0f6491f88c723be48d447394b3006e52540099513247a48dc3078651230e1174a4180b7230600cc08183ef0f561334061854b03fa06fca4048e780f6103c02580c9281248fc026885510e6214c9c19513247a48dca63860f006e52540098651230e12d422e85cf2906152ca859182918f502442981cf009a0f6402a94a9296652e486a81a5010250840b091830202239a3e2c8c701a1012e03d840f0192012c90f922501da110c02c922b292a488c37394b121a612cca61924c8f87184c0408031048e02949c793ec8097032403d87c5296e496422292692472103c02590db006e52a4a4a91d900260054925816d23120664a41812f0262169c17d88df09d5012e13b80ed00961f0a3e2c40f0882110c02c94950f8a49ec10c923c8f8b52cca89821904ee012c92f90e10f8702040188467019a1f143e187bf10de029415a84b2aa271d6491f48c7834a231c0fe55118c72186c376865aaa1f186c32d44b18a7e12c40b6845d29064602a86d1812a17133401983eea30f2154439885327060fa425784cd0b9e152a016d383009a0f648c390d90206020401687aaaa13039c3a690e6aa0f1d649285505a98612ca91dd25d088249628b9d0c7247645caa81c61d293554062d085dca9ff169ca7ec45508ed53ee068814503f953e62e781c2805b49340169186a9ef015403a54f58a4622dc2ea88c3167153ce45b88c2a9df0c7c0b24845908a53baa6fc2fb09d5032e1eb80e70102119c06594dea9e320dc3f254df908e0faa418d4df23ad032e3e180070196040441854efa49a42c2a76d3bf0bba0722a75d3eb281153a62d08476a9cf212c29f88730961539636086f4a8ef0334a3b83eaa9c747648eb90c7009a020423394bba9760332a70c6e927f212caa6fd18702da4972a63d23f246e531c86a53dd8a7e4f72092c12502214936018924ca9bb185c1f754db8b9a0f240db54d98d82124aa6bc63b0cb9477e8e991df04324752044c089016d53561678110a9a718ec3e354d183aa0092a67c1d50c8a517401294cd85a60442a65d2512442086491a5455806218b4926945507f553262be8478a98f00c4926862d10a1531686391df23b2475c316804d0062214492654c390e6212a779d0c709f2437a466c8cd0965115e22b80909de33bc47798586a9830134a5c94bd066e18fc105827101a21f14a1b938310aa0fe42ef863524ca439ca5fc46727d952f602690d3244652c404080cb29771f14a1b938310aa0fb61f693eca96b212c43994b5096552e6026940910aa50dc06580d1010209dc86a54b7a4d6489410c9238a96b1b9c89d54b381da039c86a54b1a1a6119c9115249a492119c86b54afa28e1d448a554ad88b61252a22d35328114f7643984b4a773190c20653578c5a1b9c1fc9353a7f212d2939c6e70dae) (q (ReplayFast.packedGroup 6 0x4a2602e8298a50f084c94a52838fde21fa940c26524ff188c0f95279897e1462938c4070c1149b60fc8314a4d7017401252698e1a1c3c69352658d2a4e12930c67108e1496e9f08728a4b304640c9524f8612492e1ba8266a4930dbc133523b8abe11c241ac83511c148ae43c84d4a44b0f942939324a4470f0c14c521b89be161a8ecc14b062d475e16384cea313462423751d3823e065a8e7c63f0411463e8b98172a31321a43f551878c4a07ba8b9c7d30fb545c613282370d41452e02081eca293187c0f751478142031c15181ad27b645163e887f6a28300ec0f8513f80b64d72898c7290e460b349385129820e0b62871c4a521c5449626994dc8097017402550e78bfe1ca2872c03f03e1438ea3a93ec8d6f010435b50e18e020b6286dc061278d4366020862505fe07ca863c23d070119b6336823c8a1317fc2f787288a0b14242828586a14b0e6c0d150a388e22236434888c891312142444ef38332509235bc61f0d6b0bdc0f945e58d6a179435b4eef8c324fb258dc41707f122ce30c94be89030b3419e404991662c6c9a6804921464b9c10b821d256a4c2494494630082120490d4ea38c7a3a8621f865c96370124851822325cd2b7e325820a9167012485188b32512087497349138b9e072a459c04921464c2445992b5042e4b9a459c04921464b9c111934d0c3e518c0f9921b05ee12060b591ce8093012403d848125ce11149a6821911664ad2240c4812685242632e86390de91206973912501e6120490d932b0062119c03d804925ce103c220844526724d3402786e710611206892804925ce4cac240840f088a4d0c9a688d381e6119c92686e72a09120697393e70076120494448b3806e214602b8074909b21e444747c38c4a07ca3d4c03b00f11d0e1cf936c8da3187c0f8460d897e4f0a2f0c5a7286901262f080488bc753ac3fe45e1a5ce1204944803b29ed120610f8211269a4ad4a31930880ff110c03b404980924ce402c8481292a4492024c5e10902449401b934907e6147403d92e700924d3403f8219256901fe9a18049269a486c27c917125ce1b9c0768b3b0de61b049ff4049881e486c27c83f322e20124973934301da0fdc42a885b092650dc40286390bc64ad402b83f30926082ca52827100fd178e02492e704ee18dca7d45e189024494273c03709c3014c03a4481a4364d24240917109ce014c270451f807609a2273c48122e2014c04992e709ce147c99c844326564d349a180d10dce119c59586f30432012c95a451fa692486c27383f309f21474049932b268603442338b2689cf4b9c07993428903486c9a492e701020394273840f0a3e069424094a500924b9c02c805726724ad427c863704ee50fc1fd44818902486a28fc4e7081e4b9c0728081243601249a4851f2672147427c8ab702da04f48e785e10f524ad402b94a48bc300c4995451f8126110c995934d268603441eb803108ce49344848ab3108e04f400344e7a5ce0394060809324364d2428f84e72436150458d81471561147e9a4851f0bc214cc58d45e1a5ce179c1b1836f07960f141358531159e2c3c1508ade8a3f486c9a484e78a3a0164270c077007212060b691ce88f70dbc13543e9807607b2106c03b00e904e6415831681a311ec2b7848080970a44469402d89ce1382001c02d0006012c02b80c900ea00dc85280f322750336027925a805b000c02580d1019a44c401691450272124c7518ea1041a05b4a4891288273000c89e402d800601ec89f8445228e0324025840f00590336001804b019a518c89e40cd8006012c064807b019a451419b94ae819b103c22280cc81a3000c025807b081e032422180cda28e44fc016c057292a429423394b52499000e025805701925254a59804b005a015ca4a863f041609c403d8443088a103c06483e9009a178409c80d10006437c0408467006252ea001c0570c7e082c138949501a201342f18ef3218e39d473b83f710a621549c19437019a05b400190b10a3e439486b82fb041a0f4c1a745e3809a020401880cd29c650dc27c885507ed034602680d1229252741fb45e187d20134064804b005a015ca4a863f041609c403d8445081e518c19b85e121be4a0404086352941178602685e10bc650840d280cf298250dc018885528ae439a2f1d0d7009a020401880cd116650dc268885528ae463a2f0c04d21b251bc93243e9809600b403d844324b2015ca4a90db0192119c207849324721f0ca88926c80ff01341fb891310aa237ca1b807f299d04e603d802d0886124a068d25d09f2475a016c04b00ae01ec20780c901a20fcc02686d128b65254016928721c218d4073808107f22154a1b80cd04e24ffc249402d8da2012c02b949528b60324a8480c901a2013403d840f0c5a0fe442a884d10e650dc42993830da2012c02b949507e621441f494c5228212d42e794c7005a152c266813927fe09c48a480cd00060fba09cc04d0c5a0fe442993830272436487183ef000617a209cc04d0c5a0fe44299383010249342f49260805b18b402b94950bc2178c306860f0e86498c7778eed005a4984106803909d204e28a0c057292a45021f4c04d081e18b41fc8855286e015ca4a945b07d245cc04085e9019a452c13893fea2e7437c3a890e6a2974a2c3a8927ea2831b9c25890d527fe020493c46d181a2) (ReplayFast.packedGroup 6 0x22bc2229440915f39b474085730b023a4427684d1193119f67368e751d020da42b983770b023a7c18484f10cf922b630e865888fb11f449c80271d161b8407a8e812a76184c21488a9aa0a4fb208ac115000d11f62c2857308fa03bc123836906f609aca9d8aca912b061408c8b668d9b134c64c462f86ee160442486cc8c2b24e4007801106d20dec13585850af60dc42b98581112a185414a862f043a088c45683770b0239d474a8e7f0c3e18fc42488a8915b15cc2c2837b0c5e11fc1b4826b01de54ec1238aca91531824366d5330e1118be3178e2d048e0da41bd826b0b0a15cc23f8e4508d65344565462f927200eca9b85730b0a11fc1b4837b04d60dc430a82951d8e06142bd85810c5e3ca4740821f1efa3d64a2d946306163e247698f770a3613ec5b58c9b013e2b3a317c37b06e2185449c803b2a6e15cc2c2847f00720a54138802706d209ac3178e7508d63f34565462f8d9a54ec317467d89a60b74633462f8c26198c0c28b670cfa22a445688af11624ba431586b307e20794313862f023e517475e832b1d913b1e72e8f050072087c7638fc51ed6518c76f830b02da3ee2a68ce2d01e639327e6c0f301913c1672e803b1e093ca6722803b1dd93b8e07a80ef1d151ac619494328c2b1ac430a8ee31c6a550c111820b0c7e3bf2771c6150d62550c10e821f041618fc72a499b9cda05ac73946158d62185473a821f04223a544be8e788c2b15cc2c2893908fe0da41bd826b0d623ca4a9b86cd0c2a3bb42358c59193e09e44cd8ee28c2b087c108861508d63df44be8f128c2b084430a80390d9a198c013818516ce19f464f88af0c56266c0f281191d713ca6782821f04223ca2358c93900761ac472e821704463ca67948fc512fb18fc10546b18ae6161423f89390076009c1b4837b04d61ac471682171cf2082c31f82231d291ac6366824712fa11ac30986b118b2327c456827925d24fb44cd8e3908523c6a4cdc20b131f18fc379497d9c8a085c789820b0c7e088c7be493986d20dec135954712720da41bd826b03120dc42b9818b131e54fca9b897d052a0754012938513421dec4cd497daa6e55140c5818712fa54e4a688fcd04f6038475a54d192fa55142c281890af6062c2348fa7091e09e41ef94d11e3554e6a9d8e98aa6f54e4a9b8e98aa73090c1238f00931f0da41bd826b0b0a15cc7a5898f1cf524e61b4837b04d616142b995391e9639ec49c898f88fa3b9c124954508d23d0249cce7b1e960da41bd826b0b0a06240c285730316074c012847f1e7211ac4c78939013a2432a9cc36906f609acaa3837106d20dec13595392a920a4ca9e85850ae65534123897d08fe55142358f1304ee3ab2aa6ce791cce39d413b824512f9552e1ef8490aa8f06240c59546aa9354f41b4837b04d616142b9847d2a92091caa555499d161b84aa48e75048a552ea9d9544aa9306240c5818703a60094a9d8a370d820382aa3c1f103a617cc01255458312062c4c5898f0049550eaa18211043a38e2aa1cee3042e38d2aa0d541043e086477155419dfa0844790553d86d20dec1358189031654f40128e9903a63c041218185125654fc4c5809f11e154fe2c2857308f954f61b4837b04d63a642c2857308fe3e04a9f953d1e0154fe2f981f0aa7316140c485730316075401285f308fe54e474c953f03e23c02a9fcf812a7b090c4c784671f4554e62b9858508fe54e42b9858508fe09144c7953baa763a042328e8aaa7317cca9c8247131e54ee23584691ee554e60f88e7492fb06240c5897d12f60092a9bc2451ce954d60a381a890fb16a41d1887caa670be40f7553181460652341c6830d1e1822a6cc3fd01be5362a97c82d108154b62c89258aa57054c0ac8024aa53147429084bf0aa1549e25f854509d9539e17f94e6aa4b08e414c552387c211daa90c68d0d021822a8fc7170e3a1822a8ec2b32a3701bc07f55198bf217b439455178b22542aa8ac5b12a1b1a4ca7e4355815e068a12ac57d0aee146a127c25506aa093a9c0c5c927021262a85c391013a0652a84d319211a105c9975507882210a482f53f38b2a1c4c3b593f326cd53ee2828490a9eb0ea43b8538f8b624e3aa1ed43d0601538e1c382a129c553ae02f8520a9cf18940fa429b8ac6117c26b429785360dbc14b54e3845a0942a6ec69308ed528ea518294a99f1cbc28154c78e1e1c446e854c5a586461c91a54c18b464e12a5fc3c3052952f63c287911bc952ee3248208a973131c08854b7873a4e12a5ac05d040d0a96152822d0cf2028c1285143a8e2124a19dd14311820ceaa58c38b03ba0b9aa57c45b0121529e3b8938521cf188487386a48a1717e4285549f83fe0d2aa4ec32900c24e8a894c70522515246267880b049951cea398284a907188c0f754818ebe1d746f254778f7620ac18954738ff2206aa37c1f9050151169e188d9032d50fe1af82e0a86f204c9ac8196a7cf07bc435c6250c461dd22b2c2e3103e209c267886b0aca13629eec53509b14f6e11682a504a14f1e34093cca78719ec2cc876aa71f0ea49c2535d901a20849ae536386be0904170440b8816124a281c4bb0a52140a9aec25106be0b8a9a6c69126931a14304534384060a5295ac3a725694ce61668304a65715dc23e53258b461dc2984c31725cf20b43fa52b58b464992945c6450411)))) (q (q (ReplayFast.packedGroup 6 0x123a739cf5d28c61adc76a816b1d7d13462c281890ae6062c0c38e951caa3e7c7c7841d09a239cc1218efd03a611e42258a17004a0104761821702d63c847758f649ce73a5472a8f9f1f1e134420e8585031206142b9818b043a3bf40e9847908962ec46458a17004a01040f38ec302323492268c4671ef9071e03f88d3038e39540c5818907be13440ea8025043a3bf40208ec31ce605ac76d4e73a3163d920e3c06d2a2201b430d84d100fe16142bd85730b0211e40e3918b1d46212428d8f011dc639cc7d38f9b1dae3ca47d74e738af6160428d8e731f0a3ddc7c48f291da539ce2bd85810a3639cc7488fbd08ce3c12739ce7302de3b82739cf0508ce3a747398f2989f61ddc59f4f05964e1cbc5974f018af6160428d85850ae611e47168e4d1c8a38cca688e511cc6119c27d8b269cbb0da41b883d50ae615ec2ee8737830a061c0e241c78af6061c2688369030a0dc42b994710e6e17741ea81c68e6f0dc41bb873723b60cf2268cf051c7239347168f0100da186c03f858506f60dc42b985812a86390435b8ea308f2391471884ed1ca2119c2689511052a397413c8cea9e0b01b4780861b00fe085caa18f0f0d6e3a8c75c81711e3d3c06469807f1caa085c7904eeb8d623b6a76fc02900563a02764c21d1dd53b1e30d86a50bee196274fc04129cd020604094a091a7234c74f8e4d084e391274fc42f086a3dca469c07f0446234a2ffc5ff0d5132662c2857b091d17a604080e50bd1234e7168e4500fe234c72643fb808e0fea509c189030a010409841eb8cca500a03fc07f1e65026e1ea81c080ff026c03f8f470312061c0f5815f065a1d447aa41eb81363b3c0f58523142606240c285730b0204c4a6f812e83d7026c76781eb0072284e0b68eba83d73b3c0b78e3c813701fc7a38e7b030e07ac5098f3d0c5a026c71e803b1e723b9c20a82151e663c2c7a0945b249a1ac47aa88471d9e4fac02784fd07f5026e110821b1dce3ccc78580411d76061c358809a942707ac03f8f47193238f41108a131dce010475d4c99a8be3d12509c21b1e663c2c8c5809a9273079c13248c581e23d02456c2211e661ad477341eb80fe3d1c0c4818b03d600940e981d51dce085478541eb9e8201fc7a38e7b0b0a15cc1ef8f3908f2109c2338a1702d301d4225407f9cf601b42c281890ae6062c0f588c500fe00941ef8f391e7a3d0423c84670822285c0b48f45088a38f407880472a1e1bb449c8f4e82d3148c7a0857b0ae617742ea8a30819b1a8c456877080ff01fc7a2836906f6074c132860300da186c73d85850af615cc7a08f3908f2119c35286ed1e9e28fc3bb8f550e6e123a03fc1eb142638f4066807f1e79033606684191e81033673d81d31dce00bc06688471e7222cc7a040cd83aa3c2c02886370312061c9f580cd28ae0fec7678f5509ea05a41968f329427074c77381d504263c2a462c189031651620f5cf3903d6003c008806d1cf63d049f484670d9a54447a788c51e823d142bd85730bba17543698df8918b3d3c7a08f4506d215ec2b985dd0baa37f43bb877b1eaa4f1c6fd41eb83d638f479c8e7b00da3d040788429118a10fc79e8047127254447a749398da62112462c06d0c361b3432e48958eee372a366c5850af618e41f8c63d091d07ae03681eb1e8a111479c803b1dce186401c8ebb06d20dec132861b1cf606147a093e908ce0fc40ee8ea31e7a10445d8811b0c3615cc2c08dc11a4a13c438f944108fb17dc35441eb9e7200ec773861900723aec1b4837b04ca39ec0c285730b02148c26884ed1e824fa423383f1177a027459241158c3616142b986ed0cca11e4352406d88fa01b479c409b82d63b3a036c47d1cf63d2c49c836906f609ac2c285730c2611ac23f86cd04923b9c01d80411c7a3aec03681711e8901b60208ebb030a15cc2c0806d03de18947a884f109a634cc08c8bbc80db00ec71e81eb00da10bc20b8f471d463cf2036c0411d7600ec71e83d7004e06149f68847112a284c5d8806d0136045244ac0411d7600ec71e8189030a061c0b58ecf1e6650cc0b083450a8e0712366c5730b0a11fc23e8e7b1e9611ac49c836906f609ac46280411e661b3475d82f9112a3192366cebb0ae616047a884f10d9923162b9858508fe11f473d8f4b08d6184c49c836906f609ac77383f11c7a010c79988c505f61dd493a8f50918b11ac0c38be9030a04cc039821319163c2ca4e8ecf028e05bc64d85451e890fc6773818516ce009c01c8ebb023206140f287ff25d23a7c1f8462f881e225446293ec88fb24e41b4837b04d616142b9847d1d3211fc7c0862f1cb200eca9b8fa318b303cc2338aca915f2b245b2809f191519f62bd84908c5f11f41b4837b04d624e400780110c5e088c7e0462f843a3c0430f858506f60dc410b8f251ed218fc105862f0c1219bc02594968c2b3a7c64c447d92720da41bd826b0b0a15cc30a847d0cfa091c23f88af048e11ac56582a9057e31643608c9e9d3f046c5b34e6d8102039405248afaa763dcc0798aca8c5700ec31584451596550407280f300963aba315c8af191600ec0c28b67004e046408d83f1109e18ac32981e51df922be01d8039115e18e4a2048af830a2d9c1b4857306ee160418484f118ca047c64c467d8b0a15cc716803b007211fca9b8e75043e3a5431c867d2a76) (q (ReplayFast.packedGroup 6 0x5ac75d43719eca088c799409b86ee0da40c28371030e026a1bbc3770c362b7c5698005001207cc02281c5022a00a4a88949b29ae38b436484d1081e0d143a084050b02085c73d8f3d1e82211479c45819cf23c6c78b88451e250dde3668adf15a6001400486d10c3607cc00c81d306ee160464c8e5d05f21c2462c4c998c3616142bd95110cba10fc2474c59a692196a569c03f15a52b7e30d81c50b0a15ec56f8c591c8254447168c991d46123a64cce630e9e394262cc1c515be31647738ec90c3654447168f0719323a8c3a78ef898b30874799951118b238b61bd837105ea4a244244c599eaa31643a38f5098b33d5431f861b0cb651043768c99087e1d3c7a24adfaa863c2c77382131c792b4e311826103e107160e28009006e00120e2c0750b0a15ec02981c4942700e409848c586f60da40c2818b016e02ec01f826680db23140368e9906f60da44cdc2670b0a06142b98477017523160368e99007e15cc2c28477281d01b6049806d1d6a284c462899b1cb1284e792805d000923160368eb501262312036ca131cb203042c280930af6124402c806c942703042c280930af6284c00280650921284e792899b842e3d2a469c5c103592316029806c9127530c9f6481d8cfa2c443c38b448cfb1e143cf8b168c5f019456f462b907e0f3a2efc41b26ad13460c28463830e0702161c2c31e16088c79042c3842e086c7a341c580b2124208ac005001238f408a8e2f00ba07141b4837b0586071400281151c5e017c2c2857b07db544424741c5800a0454717805d1c720fb471e41159c7a001408a8e4900ca38e40e283ed843239520e2ce3d000a0454724806500c60dec7208e3300120da41f6861b038a099475186b71ca205b471843ed9c7a001408a8e4900ca0dec0048369058709ac0e2c6d12a85045606085de8103118c41b407f830a061c0e1402980fe00a40408ee31c59020603f802901e603bc726407f80520014029807f1cce03cc757407f81ca03b47454029800a39ec0148ea701ce3d02014c053118a38f2002c06d0052020400295111f3d00160028115010201fc7b0884900fa3ebc3a48faa80ff0204268807e810318ac31780810836109c7b740818c5e18ac08a80290c8a082c138807f112603cc35681f7038a3dbc1f6862d009a02020e2c18b031204540ea867d004a17cc317807f0c561b9c0148645041609c4a2e804b112603cc0028369030a15ec1b88581030e119c926884b043e207443984b70b9e07141e683d50586212486d8345047e14840fa80028cfb01fc31586e700da00140149511112603cc33e462f80fe18ac373806d022a00140ea80292a22224c079818903160f7c012803b0c5e19f6065803b0cf918be213867c8c5701b408a85850ae600140ea847900525444025807f11260dec0c4836903163df423380310f8a0f7c012803b0072099477e8ec304861864317862b191610947d94893805201b444995111d29224e03f81150052012c00281d50b0a06242bd818b112600ecaa580249127087c73a40299126001408a81d500fe06240c580291f3e32641ef80250076134610f80c88053001408a81d50b0a06242bd818b005200ec268402980fe001408a8893005216142b9847906f60da413288d318b219f67be821f1dd9134601283fb87be123a014c23f07f619f42688029084e3a541218efc805307542688189031600a44cd83df004a009c46980f30486119c77e92732a0a4f8a469ce75043e3a52449c585000a15eca28848e8cfb3a2c12180c889a319f474041c7823a4fca08ac37b06e2062c0c388d3022a0a54070411591a6224c1b4837b09a209940e3807f0316061c25980e11d0a266c36080f315a604543738f8e933716142bd85730b023a141218ef091a701fc1bd836909a2099403685850af615cc23c954128c21252449c3f309a201fc64c81152a8120c658c8a9701462b2208ac06d06d20dec268826502291efe36082948cfb090c77645df8b0a0fcc33e44d1841a0012259c37b06e2062c0c380e109160a521fdc03b2a8d071e78d8005041a01fc052c211019100a61f98c98800b001472681c700fe16142bd848f0922085c0258f1a800b01fc46981c709a216142bd80050052123c248804b014a119c10b8f12814b085c10e8e791cea39fc35b9463133500a60028e2d08ce3912002c06d00fe234c0e384d10b0a15cc0148e2d1c9203cc23c8e451932518411f86e9082200c4259884510e200143df80a48053071c014841d08523dba014c07f1dc601b446981c709a2186c0148e85008e085c73c86d71dbe3a043648830805301fc10e8e9100fe234c0e384d10b0a0dec1b4857b0ae6160401482651de2550c764946310923b2c2908f0709fa4fa464d402980fe234c0e384d10052085c7398f16805301fc77194e100510fb67c283ed1d5900a6748807f1dc6234c0e3802909a10fb60258f12805300a41f686b7008e085c1fd94631092177c76988931f110fee0c481871d7205ac0b88ecd1e3e523c0b08f2d09ea18d41fd45df808e177a36bc63f0cb5177e374883087db011c0148f59042e3c3c1f688710bbe212c9c68e6d1d56012c36b8f6a8bbf06247ac818727da0fac2ef84cd07f6284c27a8ebd02c205ac76843eda7060fb236bc6d709653a4603f806d11a6071c268823f0b0a15ec2b9847928c2) (ReplayFast.packedGroup 6 0x29c45378a6d14d60e7c11f82db1e1a4a6c81b874100f6172cab78381045608d401780c1036e54ac28894a90a2a079c13484932a22111a017c3b5055201bc140914d102e206c0d788070f6e478c112822701ee052409f8095005d55be16882ed0e7e4a6432a875325295596aa58db7073e21bcab2556d8e5a1de2ab2d565189a552c6db839f07aa0f0c68493e92ad7031cab4c2a924d5559e02d93de9ca307a47285565aa9636dc1cf9563878a0f52ab0c8770fb5557e02a94f7001a0592aaec2010529556e14c82930c8a556602b945caaaf08cc1cf80d91f5e24e6a4a89388d773bac35d86bf1dbe3e6e3b18f9aaaab43cc82880e322b1554e00980b6aaa3037ca0a4e998c3200d474c554b879a552a9cfc39f1f1202cc17b8264a6fb50cca7b53618466434a9a1ceeb0466079c17493610ec61d9471f8edf0c124d0c03a4eeb8d223baa869c3cb273d18460568264862b04ec0db42878fee031c40c8280805f1844017937c85070a1c1af8281050603043bb90d3036d0a1e189831502761ddc0db80c1050d553e0a28316aa97552c3c38e289e3f16ac78f554d80a6179a794c3fd1e51552e3c08f0aaa7b4a2ca9e55498b824f5aaa3c061270155160048206aa8702ccaa0c5af286954fe46f8518aa7b4e54a5a8492aa73052c39a8318a9c3044ca70553780720c02a9acd09189a3c4c6bf53e9a7d235faa99c375061154c640887f6a8e71abca3954f597da3d3c62e54ef85f2099a9cfc6c1273d539e1d1940aa9c3024c0c754df8fce063aa68c0c1034d53067408e0ea94319c43b7549d812602840d185af1bf5525e34b8268a8d30ffc224440b8d8a0094933840aa8c73e0428c545f8d2a4e3a2b0c3fd08910c3e9ad80c7061e15840d65459a6d24f32a2bccf703f235d2a2ac79d1c4d51463b08e28a87f0304140540b8d261dca9f9c3891c614fa60fc8d08a7bb0ff424953d3892651c414e53c78b9a1b0406f93a0a78707647d1538d88d64bb2995c56b26554d963b2823707010c3e0bf935b102a0c3c2674f4f8b823d3a9b1ccb51dfa2f727e6cfcd1a0d3e260598f888f6b1ed43fb53578f6e204a7e2c0db1f8909f61af827d06294d261dd81aca4cf0374933528983120b3c9b04faf81b23eba93ac12706a949ce0fc926ba2a252d49464f1b818e0eec78d525990221faa3a2d41700121d12925c0ad004948ee95f87692585451e030820aa24b1c8c18250e38242049c01250d382760c627f9c5a708ed3fc633282669f9b031c6254fc581aa00927e0c1f925193ef60a581769f73024c7244fb386ea0d9c1bd8f6e9f5f034c0124fab808207c27d3ca6514d21822337c4590cdd3e8e16780249f370e7c9b0936f05a21822187c281061e069a7c7c7e526b606b27c4c5af03453e1656983089f0315f42474f7d807e0c227bbc2951eb20a627b7d36f21a60e027b5c2ad056e31727b4c03f0da13d9601f94249ec304ec0fb83189ebb01744244f5980ba51727aad2e706313d4616883809e9f031c0d64f4b85a20c221fdc3e107f53c961cf8f249e8f1c0c3044f4580ae081a79ec233073e07149b282649e7302cc0e54f3386be0a0a796c08b04793ca62a292789e4b099c790c2e907013c7e09581a29de319ec7784f1b8b7e06b278bc3a5016609aa789c0c71c713c3e1e483809e1738a4783c7931b713c160a68f018b7e06aa77ec59d2a153be603781789de302841284eef8d721af43044eed8b921252775c39f03d23b9e11982669dc70284a8e4ee187fa147276fc6bb0d7e182276dc3bb228d3a6625590e2908b10444224e638b563a622efc5c51cc5155e07685de8537155c14d4ed78b164f7276ac38b26c53b4e20d94549637011c58d41c7871e071a768c5bf2a693b3e1c6925890b3016c42c48b3805e22ca766c10b29dd020e0c180828f4b060c3d24ecb87223a9a764c5c527413b0e2e295009c930e547244ebf8b4250d275ec0351ddd3aee31295329d7300cc8924eb587264f0a73fc5cd1cfd0c6e311831a9d5f0e74a604ead8b6253d2460c06511813aaea1f824a9d4f166ca984e9d8b361f9ca984e9995a6188c0f98e958252068a748c59502360e540c94e85870e0adc1e74e818b2e542a718c59b1c6139fe1e580df036d39ee96a816f23d539e60ad94da9ceb4f4c0d54e7386de0d8c1334e6d835a399e8a280fc9cc712542b785dc9cbb16fc0a381aa9cb30a5414c808524d539461cf924b060539262ce81949c832e8404f8d889c7305140d340fb8b36027c07d87cb0f9a4d6c432923b035938be71784949c6b1a7c3b94e3390fa364a718c09f032938bea0b805f091d38b633886f4863700fc13081f486330c6c1ac83189933169c22a860c98b33fcc1088ff095bf44ec8a682131fe90dc62a0853f0a6637520c5c18903160dc2548c62128d10b0e9c182c2915b016c07046cd8d2e02da259c05f0965160600c940a89331bb43634405823a046c54843778232063a1b8c1d3007e0092161c60f27d90716036811581360454161837115a60014032809b022a0dc45698005058601740e2437186e23d1c1108ee686e3088c10e8efc838b04542c2857b06e2126208ac09b038a045471e8e5515a6087c71a437181360b0c322837121b60ddc111821d1db63bf43118ad3000a00240f982f702d63b0a1bbc09b1d9e3d1c1108ee70c462b4c0028009115a))) (q (ReplayFast.packedGroup 6 0x46c8ce554dab4e415c6c086af1af93b36a7b954d00e9089e0178761073e01fc9b795811c6a1aec1c0826505a20bb475687710ad615bc24783df0c12191c31e8ecd044e01bc829874d20b53b360e180b72822004c0db84071d9953bead48d8093f70e7c17489fa87e300bc3b0839f2b3649ac03f936f2b0238d4ada86bb271e1dbca5b94ef0e2e0be42b5856f046e09a4a098037002218241f8806f20a656de8118215206d56d6935802f073e1a54a059581271e1dbca77871705f2075c11b94130022182435e95b38d2a1bd2acfc11b26cd566e1e8926aa9df0e7ca77876ea4d70e7c935959787860f52acac13b1cfd18461cf81e70c21089e1cf81e7044d558ea528039002a04c29afd35f1a1549ae1cf9563073e0f541e0802f03864e3c34a926b270355ac6c0526ba7021aec0fc956924d64a329c0cd0b19962fdc9359380ab030e7c38e869b0edd55ae3c18d7caad3313c3c18c4aaa97004c103526b805e07dc9ca8209251652eca5a82070c7e018437886bb24d6031caca46f18d2a1bc2a9bc63b2a6e1cfa9c0c6bb251a07e49afc7831a0d03ee25280faa687027c0c846bb85520afc683402f8d7600bc1e183cb039147961ca8e309ccf088c10b929e902f56043fa4511872a4d7a112c3ff092500beaa585110d760f4435d83c1005e4e540fb928b297652d41038f4500c20f041e28225199655ac6064225844a55a40639381189e310c0378816844b565c5fb402fa6861aec1e283c1075600bc6658c0d1b020aa406385c11e9e1fdc3e883ab06de0e7c0378e6d01ee024c13586971ade119c825915300a60892017c6bb078a0db4017959f17ee01bc0a291e51cce40e2337d34d0cde1822017c02f03f25682abec06f2b4d4d0e01786bb07820f149a1957d0f2e51440fc80c705524532abec02f0d760f049a180c128a207e4ab448178e6a052c80f46bb8d76205c0e4524b897639d240bc8170466434c3c586bb902e00bcad9959b2afa061435d85fb0c921914101863f279e1bc43388233044a50540ea80d700de492c732874d1cad492e944924b1e791aee1a2945d003207541198f770d764f3aabec1c30372205cad9959b068a3e6c32295509f37061c11990db1eb251747bb81b7003255f47cd85790cca3c92a01c72f1aed3e6e7cd9402ab67205c9b986c1279e00baad8c41520fd55f60048013073e07a413382650d3a02da112c39f0449277e1668338812b08cc04a4817aa9600bc40b89df2afa56be1a28f45040e018449c95a10ef6360462782a92b5b01bc0a2900eab031f740bc49dfaa96144440b802f068a277cac095ab2b42478e03782a903f2569c02a877b23c6051462755a3855207e4ad392990ea61d5494a830b252556061a295ab1eaa5682974c61d0df13d5603795812b4d277e40b8345005e56ac0178817068a568c0e189df00de3d5411f82db25d13d560c2839f03ce0be47aa49df873e08fc16d81d906ea0b3c1748265014e02b401289ab13be56a603787feab470d14ad195a92b571dec6c055a9847e0b6c03792e9ab421ffe15481f92b4e487c03d949500ea103c8748027251e18640f287ff25d222cc94855a7855207e481b55a591b61daaad1c187073e079c17c82e91eab01d47aa82a92b413d560378f54ab431dec6854f559c7e206c4fdc2590701206e82c876920a91b363668264902f552cacd8f552b42072440d82cd13f627fc1058649102e0cf2ad0ccd70552081ca5a806122a2031c2f38c189eab552cacd95a11aba0724166833913f627fc7aa55a1aa96566c66b81f92b3f0aa4946559d9f8a179aacdc39f07a956667fa90a701e2455aacbc06f028a4042acacccb258a1ccc9c08cfe9037017440d55939fea3f64073904eab2301bc824558f80aa057aac6d037229a038c874558b828a56268a8880123d1561e9ef941704d556161fe95838b92123aac0c0552a9955fe1ba8264aafb1dec6dc54638b92518aabdc7d10fbd55e61c08583012155de324805d041555d6029957100e955ce31d873eaae3002c070556f9c924d5407b5565a5064d9aaabc77d14f154de2f8865aa8a31e3c683518f872a463c9af539f90521f929a1c78f1af9399e1cf80551cce01d27aac157102f054440b81ca9ccf079ca9b4939840e52d440dc0610bcd205e0c3839f102e50340128381014e160c0d78090902f0e7c0f38127060114466dc877b005f552c6db956507a2552c6db9565068a35fc5388a6d005e08cc2888c4d038605140c2881b057e389435d8e29102e0a5240dd54b1b6e55941a28d7f0a2231340a2881b03ee38a4aa487311ea9206e01782332a9636dcab283450a22070c9cf8dfb030a35fc62683b7028a01bc5388a6d26e60a4c35d80c11c4a069c2528e668a23552c6db9565005e08cc0378511030e0e7c11983451afe29c4536881b1c521e0c3988e2526861aec132941501b23d74a4a905a9037061c1198a7114da4dcc14986bb1c4a19443c1945125123c94aab951120a5205eaa4873103ee3d52288c2bf21a63892113c03704c9089649c8074812b037c149402faa9636dcab2834500de35fc68493e905520ed40178c4d2a6a05143fb87f5101220b4113874d063100beaa58db72aca3424154834500de35fc7148731005e3d14a5d905a805f552c6db9565068a01bc9f48d09055238a43c18e251afe1cc40dc8bdb030e) (q (ReplayFast.packedGroup 6 0x1bc7aa95a305f21ffa141c19d0386072c1a282832b1624e4ad04e25a06e0bd482d4939878a24e403795a2850700bc0ce81c303960d14aec95c3078a0becad08efd0e321c84ae195a1045a562c1418bdd2b8e38a49e7806f2bba0304ab74283845a570c3bd878314da29c45ed95c927d238941c885cd1dde0a0c4058e2d04a14b865ee811b1c213bf60e595890a76562c77e85cb03661d042a591ed23364b840a5811b0e622f5aac5d5ab1afd3bf6ac483c51dfa2f7408d893903f2464277ec77b17b64fa477e82830fc95626707877b1c21476639991d8aad312fc27854f5814243caa39c4c70b0d51263fa93a78fba05da938c495092611649384f0b92ca4394180496586021894182419d805e06749d383a11e164e3c33889651b72342c65a83af1d0a20fc40694e3014237f4a05945492cb3c2c3c38964a60306cc4534965833a25943c18db492cb067401793a70742502c4b25273a892191c9808777260525966418d9b01422594876806f02ce4122785c19d1e161e1c0ce877b1b6d3dae22c86a89e27018c0b24f0f8f0e36da778c671286925a61668f0e92cb3dacaff8cd684ff38a47788dfc833b4e9c0dc819d2ad200bca39819d2ba24e9c1d083d5018e0f04ac59380833b4e9c1d081b928e606747568717005e502ca7a83d505464e3c1e08f1312ca313c4b48c33181a1cc4a9080a121da1d14962915126e24b04962827f0c924a32789c3c12b9a3c4c3fb87d1018e0a8c93980a12bc153d6ae68bed196a53d43fa87f9105a238443785c1018e31dc0a287310ef20c6413c9588a8e706749d3887d074206e45fb8d0b19ee14ec1ea83c1199651460a2954924971fd491dc7dd1df123469ad8ed08f2f16fc295924a833b06749d381b911a21e5c62648d1805e4e9c0dc819d2ba65144151822d2b9a031c9e78e291c4a51cc7a7430f8ff20d820ced3a70372234491d86712bb64e9c18783a12c120f541b683ab07820c0c18281db03320674ad0822d1e261fcc406824d049e0e4c05093ad1bf548eeaed93a7061e06e4ae5960d24763132ae5c2a32b4154d64708778861f4e9c0dc830f11a3572c626430fa74e0e840dc870b2b420c3c33895db2a6a024c78f886f018e08b415195cd1e260a1c3f987f70726234440c876b05021654a2b5535818e08b415195cd2a6a0e4c128880b10224d6c46b81ad0aa61daaaa0c53907ca13542b1846c861f4e9c18780930372576c050960d2a8230cab06d5a1018e576c1169609274e0e840dc95cd07aa0f0478987f710320a14b05c6ad0de93c4e7a78f131b015826ad0802f05465762a9ad5cd189a38a47a79375818e4dd2143cc4d2a6a4fa4143537580de580a187d3a72b420e840dc83d506da0f04ae69609189a35fca9a8e29061e05143fa873106a64dd2b04c02f2bb20e4cae5830f805e1c2cb0495cd2bb208b415193a707420c3c405824b03b60c040cc80d0ac13576411682a32c12313406390ed0e8a4542b04cef12c0f1dec6fe52739ade30cc0639272ab4356846845605918e0e02b01d14501ed58061ea83c5038557f62d695fcabff0ab41518c82abfb1a4c3ba55fb86060db41ea55f9a4b20942afbc15b13bd0a0e1de881510520a0aafac3cd039557ce037817aabe308b412555ef8b9606daaf6d45524d557ae22a88a6a983320c3c38cb4a74f4e9c0e54efd9dfa5302af4c679222d57962cb95e4abcf119475e55e5823614ec26e55e3813a3a043f587d12bc301bc07b542b8f063892778c3931d6a50ac77855dd87223bf43f588111de21dec53a8a792bba37f2aefc5cb02b606daaeec5cd1dde4e82aedc02f2bb332ccaebc77b19694e9e0e183c5274d0c3e9ad830f1e9e3602aeac6490e7d574e6598cb50efa32c2ae8c2af054632c2ae7d259049556963f795a4a8a3514468455cd87760ef462755cb8ef6313aae4ccb3013a2f6aae3cbdd013a32d2ae2c57f0ae213b2ae1c2a905663172ae0ccf72b7f14ec0bd40958a763832017c095005e51563c39454ab7721dc26c4095812a49ac017c02f28be56eaadec671271d56ee04a81caab731ccc25d8e758b7e39d2adbd35501fd56d68b9817aaad7165cab555a9a82e0024a085553a92a00dcaa95287ab5248fc9439052ab5356dc10d8221243d566e9339550aafb165c1c4956b8236064aaa8d4af0d8a0094101829c840b547c012820502ae277a935d26b1b6955361ba82ef04cd53be1e481c8a6bf038c8245295857a0aa466b42ff873e0bfc13081a2a4d71e0c6dc52499c1a2f6429d8f9b8b2e05ec8b981908d5f1a54113d24907a90256017926b012a089a1f8c761073e3c94133857305f21dd204ac3c300fe19fc0e183c3068a554404a86451f35089e017926b2b3601fc33f95812b6a0d14113928b27de0fc233fc761073e16c4756867f271d0fc635d938100fe00bc3b0823f05b6070c9af83f103f227ec90f92950d5e088476680090ffd1abeabe938087e30e7c11f82db0ede0fc417c800929de56a4ab54227a4d6566c1cf807f005e0d143b08227296a081c004806107e21abc2d88ead0cff0bec176867f03451abe2f381c287e30e7c71a938f0ede0be4a094227a4d6566c1cf807f005e21f4ada83450ec208fc16d83f10d1227ec113825b0d5e16c4756919d85f6068a357c6bb03864d7c037954d2ac63b3400487ff1b0235f45cd8d750d5e) (ReplayFast.packedGroup 6 0x6141d18761033a02540e483cb26de00bca05871d10fa206c89882390b62049c17d81a301720044a9081671b72366c6d280df1cfe39e4ac594871b5a152c6c7872f2449049e0ce827f0ec20e4c75681850e3a21f404a81c907961c5c40d913104720e8c1669465005e4dbc2d88f0b1c22068c0938121040a3b363c38a7890370254af6809504fe0e4c1a6802f033a07241d18ead030a1d841e5936f0b62037c73f85cd0d824da440d81a305e2049c090957900c6124a40dc6c110363c2a708c27f074602541c98ead0e3a1c5c9c781850ec206740e483cb26de21f44ff8da51b72548476f853b01be49cc249481b86ea0db49e943938396025613f83a30ec206741e1881b293a0d1403f936f072606e475682ed28ca02541c0466da09e1b8c829409584fe0e8c2d88ead05f6068c38e802f033a08e404987171e8a21f4336809527021e0c53c8c4f0d8601bc1db8145228603048a240959afa312c713806f012a05143989051201e523c82d466d84fe0e8c2d88ead05f6068c9c7871d005e1a941438717033a525400c8015081616021c9c02f103652741a2827f10fa49247a2819d07860e8c33687710b5a02ec03783928cdb06741e1949d00fe09fc1d1876105da0e041a2866d28e20a2414584928cdb09fc43e802f10363d141d1866d033a0f0c03f87610e3a1c5c008924926de1b0c14b80c10f063842336c02f103652741a2827f10fa49240e18f45033a0f0c1d18f0f1d9a1dc42d6866d1cfe02fc85a878325c13b36017819d293a0f0c1a28f0f103609fc43e92491e8a1c743288ecd0dae43d43c195c687271e0cae38392a49332c45ec809d24913b360ce83c3103652740178f4504fe070c17c871d1d99384613f887d005e32d470895e317b93b3606f8ecd052e4fbc94355ad801204c2785c1991e1556860098009017149265ec806f1c1a046c92453b5803e004405a4ca58b820efc0d548d387461c7c2d48774918f0efc469481b833a0f0c13f83a307aa0d14ac48ca487273f64ab190b525c2231c1c9881b0e624ed408d8d74ab13037c9b14ca584fe0e8c3b0807f26de502c43e819d005e070c2d8938f1d5a1a34340871705f60bb40d1838102ce08e405c8011001250cca8f8edf194a562462795ad1b015626017827f0746502c2d88ead05f6068c0b382f900de5622ac5c65507fe112aac4d0570eee416c424863b250d32961598bed196a31dc0378ca52a92051429d8816a857169c23f857d09e137362a0853b1b994e8636093a088af08e40548456a79f4f3ca158e28aae70ff4a9fc5c92a7d09feae0827f068a1ffa13fc27f0ffd47c606f95989e0f0af41598c8284ff09fc0dc95cb033a47c46bf806f1c5231341df85c12a921cc40a287f50ff21f7441688e11e0e0c643bc914503ee1ab40608296a3e301bc9e795c107a609fc0dc95cb2b92067401795d70ef6562c62781452ae6024cad08f1f024e5624386905929ee47c2ae4c19d2b820f4c13f81b92b9600bcaeb82fb2b4255caaccc6c1052d55ce3bd958b189e0edc0a291452adf03049b1c6c12285451607b9145034d450e8a182969efb1f743fa427fab820f440ce81c32ade09fa463c283118d0e4e87b828320b109feae083d307a2572c0ce802f04fe35fcae4806f1c521cc440d839321ee3f64463c7530eaa43d418590f290370be440d8fd921f24354a2d86fd21d21cfc10a863b21e9206e78782830012416c42486fd2ae64a1a13fd5c107a60f4403f81c32b9609fa1c9cf0f007a3df213fc02f2bb20e4c463806f2b320e04115877b26c61fac40882510ce21da413f881b050643da13fd3cf033a1c2c3bd93c704fd5666acc8e3eab970accaed5579804a3ebc11c9578ab87188435155c1a93a1ffaadfc1d703aa0a52a0dd267283556be22c860cab574afc91a824921d9568e180896503e1568604980a1034616bcb0354658eca5192accc2831cf91b0e36186c50c11564e2fb86a2ab1b055c0a88024aadf0dd4a92c0df1cfe3bf40308292a93b0674a2bc3972b2d506e14b952503fe00927a8c7631ea14ed65cd873117b93d1615982bf19613bf677e82989e1f509405a80130472549477ec2930c8a5172712c5a7276919b67a28b6d013e3272045c08b0cd933dea6184ae918f57243bd95c68fff3bf47874283a92a00dc00980b4833b1ffc0e4828319ee061401783a30ec2067471282cd0792231c1c05275ab26566407180eb21e1478e29d8e04a33b03dc06095de918f16c41d1938f1d5a231c8ce4e258ffe0d340ce4cf783961ffe14183a30ec2067401783d100fe1ffc2d8938f1d5a0bec176960503451ffe017819d050621f467b806f03861ffc43e95c300fe0f441a283a30ec238942d6940b0ee61dc434382ed070208f4463800b0026022c10380752b1a07e49c04e25ab8602ec7a28e249eab046c85a4f45813a506a712cfd91e8a558c87490b503f2515c08d8b9a8fff570c1e88345196a31dc3ff873103f201bc7a28e2499ef2df462e8cf700de046c74091732b813c1e0178cb30742024ca4e8f1f022656fc70742878b5e0e8493a428385060a1c0dc8f071e1f3c3c7144f0785060a1c0dc8efd8ef63c1a49cd4a5292a068a143c02f033a0a0c0e495c307a20d141d095d92b4208b4ae682872b5e562c03781f923c6569ca529495034643a42d780a12c0d1ffe16d8c5d18ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1f563e181f30c461dba3e7c01b002a03823e5d3691e8e161a07dc3bb018e03ea375d18729061db2328d5132479042e08583ef8e0a0b6218bc2c7076e0c5a0fbc38d03ed0b86144834283ef165c8e941df83f23ccc93640999c1a02640e4419d874a3e2204cc19d1c1a389c71a82e1279e58746fe84a5271e19c475685b10ec20e6c0c28c4f057e29d453c806f013208cc1e1838117b20b1404980ad01fe1f2c3ea88bf028636041698e590ca21baa0a1c14503ed02660178d5100de12941cd8c4f057e29cc53b8d0b2b9a031c73680fd0abe154c3e587cd0f9e4d6c43287dd100e069c2368471028604f401880930132001c0d18847022605ec328853b0a8208a40ef83ee9d2b05cc7be81a685c338d40ce8e271d2a32d40178d5100de3ab438585b103ba0e2c1cd82bf05c2024c0d1811305ce209441388090fc208a43ac817a9d2b0674713878f1c5138d60e18e0d833a3834a2a8db89c1b06e4706819d1c4e0afc0178d5117ba0e349e7961d1bfa1294718809f0fd61f44a8d4e0dabda06e4017819d1aa232d471395c705c3077415f806f05c10676017819d2c0936d62d583a5015a3a52683c09f2b6e38c2625c06127490676a2a878303392f660d190d904c929a60638e6c94cb0ef47a746bb823258820cec19d005e36d45328a6907322f640c293cf0ec23ab49c7862118961aec11983c307020f543808d070695312e9c78ead0c4216c40ce83991c6a1d840dc8185033a0e645348a65005e01bc98483c107aa312c11983810e02341e18e963c9897312c2e083bf1bf2341c7e68f4f1cda1fdc3e880f70126119c0d190d904ca412c9fe915297b306741cc8bd9071a4f3c3b08e351bf2027c2cd8e310fd61fa43e887dd1046070c0c383c51c1a1aec0378233023205ec1c08755058a0b8a706c02f078a586c037919d28c932c68c39483285a452ca1547b78e1a34f2187d18729061dba0cec02f1d4e58143c193cf1d5a1c2caf68cb1071607741879381058e0672187ccb103ba00bc7569187271e1d841e0830f078232c40ee838b14d2299431086710e1616c43b0839b030a3d140dc8c4b077e1edc127824d0126028411581a31bf20e0434382d305aa3e9c89881292b351ede6258cb11016203c9ad88231cba52c470c811d2c763832187c39b030a3d1418781b9058a3f341c0913b0cd23cb236cd4a50072005409a42e185c2093c4078813100e1edc11486e32a390b8636c86dd04525304a8e419d85c2207c9ad81b9033a312a187c1b9061d3a9e0179605279e57b47a28783073a2f64658838d013a0774b2d8df91d4e1fac3f4881110463aac127870b2941596e65881dd17b202741ce85ad0ee61dc4338870b049e203c4119659823252c2375c6ad0dd508be1c282e2812f08bc04b8250ab970f2cae5565780820992b2ac15b1cfd594e2628586aca3131428b564f8b561832189d5a1292509ce1398312a7e3191c9f8564d893e03fab25c11d26cd5926aa487312c8f1fd4416954eac8b15040bd5643845a0e2c3dd56418d2e3c5aaa7c2c72a9d58fe1c7876aab935724171563d8d860a52984cd4d189635f40ce82c7077e1cc40a29308ac77183464c84590d4958e641082e2861f1d7c0178cb11a0e3f346a68c4b071608b4ae688c702fe0c3ab1bc0ad034558d61d38380ac67188c3504f07871a3c1c9705631803a005c070562f8e224d9ab16c7111c1d475e1da91d69f7b14cc7de5379a6f23b3a8a2c38103b60b141c68119228a3b3ab15c69510361dbaa36c56b28d958a62648708ac4f1d8c16b8380ac4b006c00680b6ac47006c05b42e58e160b92b10c11d1791587e34b86f8ac3b0e9c71a561b878a0d2c1ea4f07823e3c1ab0cc037016d585e2f686c6ac2b1a4c3b65613828e05dab08c6fd0e7d583e8f883292b113d8673f8f6123e1583633894b6ac1316a43b85607a6f2063ab02c7831a9957fe1ce8770abc7047caf0c71105c5577e31e8608abbb1e1c5ee55db8b5a1a4ca1a55d98b5a5432aebc13321754f6e9ed92591d4d574e1ce83d4aba31bf4a8c873e8f7b208c3de53a7851e063a0fbc3b710524d6c18981a703ee0304149428da74e1fa2045c28d0115572e41484cf045639fc06f813b052607dc18955c98fc2209aae0c22b21a5523e311948eab4b0cbc149557984ce54be01f95258c3e07caa60c8070f9d527611092bca91f00ec0f9546580de386408c8ecf0a6656d28c7c119231d4e4630f8268a6d70f049c852e7a5ce4daaa01c82105c14f4e2ce8ecea6bf18fc7ac52e7aa5e0f3a970c38d0b2e047c0c95273807204ba782c3b71e0949262f68724a47708cc912c3cb2a4945163f4882305bd0c5e0a685bf062e4b9c0d54f0f8c3a1c92785c09f13fd3c1e9bc82e29d9b003400a807493ff16741ca95a51c91206e1358267072700fc3e1427f803a003c05b4205840a500c6c042058e621ccc70e419daa92389a093d0ed26be454204acecd13fd00be13f83931d5a1c749c7818507461d840ce809503920f2c43e85b1005e206c1669465024e08143524e11870e0942102c0df1cfe173473c95ea824f081413f8393271e3ab438b818507461d840ce809503920f2c9b7802f28161c7443e881b226208e42d8812705f6068c05c80112a42059c049822b1e0e19c473f958b027653046e6838704a248ec407420584fe0e4c9c78ead0e2e) (ReplayFast.packedGroup 6 0xfcc3d4876103063d6c7598fc31e921b846ff8dc708963d9c03e943a9d6757141f985830af212440258ec51e1a088c7598e3a9d8b086c10c96bc83071be431195c52d0e3b140c1821b2811060e7628f370432060c72b4ec59e461d4c7958a731e21060e3d482191ece01f435a8fc91ef63b140c18fca9e6f3d2471f87531e6e01f47a956bd9c7e3ace029820c9d53013407388449d4b3acc75482191d495a1e1f996338b0615e4b5e4a3b94861dec51d4f5b8eca1d84b194f15ab8a3e2c7ad8f7f0c3e1d8c3b2863900963c542c08f3b042e08347234f8b87e63e1e2c196869eb73cec11182191eb6391c78a805710923e1c7c556bf809a49bab5ec04b09215ace3b287630ec2074c30f86090c7619543508048ad6312ec4269366ab8b0fccb344e4b8c4a392aa04c2171e91060e0c18f7e9d731d8c324832b0e7d060e75c884727d6060c32494091e45060e3b1873d0e7e13d419581e51e4506060c08183000d50ee3b48fc88d6b010435a4f7b8e9a1d1c7e44e4b8ec61d8486c95c50e451ea63d48e4b1ef6107420b8f749ef7393c2088e469c971ea47bd8e4b1ee210a47c644778b0615c423c8ad308ed1ea63d480530af23dec2c184908f53103c3d44f7b881e3deca1d96bc9ef75ac4b5c8f7f2d6210dc3b18f7b1f0e5acc7c54f878e923d6c5398f86ad7b5ac472356bb8e923982b58d6b1084e10bc207943b1c9d5ac6b5c96b11cae103ca1d56b983a6187caef56778eca1d8c1ef9676ad6f1d8cb5956b58ea63982b59c6470a1a1cf2539c7630ec20be453956b188523e82b57c16b1d89577e3b2876307be577a449c3df27e112de2328613112612da67bd5e708ca33da86fc24521bd53262d394c909e156961ba95a4ad5b046c146956aa80f0514a2493d6a76711549d9439385f20e4a0f2c637280d00d601a81e4ad57077491a56a98aea1772595d6a9163e126c59556a98952128c6e355fb872e57eab53c4a7095a2c62b52c057041556b600a95ac844f0e6411356a383224dfc2eb56a1873a1dba86ec58b0b6e43749b3569f8b4a068ab4ec51128ce06aab4dc39d28155a661c68192ad2f01744be4337aaee0cda9a1c59b2685155e0268556ac53187436b552d871a54b216bc2d72c515a561bd81c50ce20da413554a78b46529a755c38b1d5553ee2e494faa6bb0e2c9ae4e9d87223a7219dc0630675589e1d090e327860c22953c3e5254d4ab610f82112559566e0c49626a07f40fcacd4e518c3a3942b49c50f2cf55a468398427212d5a3e1c88194ad1b1224224568ba09e084c9484253901a094a2dcc5b90b7616dc6245689a592413c20b92d0ad0f15e424856858b7216ec55f568387623972b40c8c109254d260639348acff49d407480e501da3f82b3ec5c90a313f4e07a80f31fa559ee031840cacf3004c00480b4acef192c3045555acf24b527fdd5552cee3fec07790ac98af315cb3c80f51ff519be30482370cdd59e662b916cacef03940748fe2aceb0a8c6445673855a0adc62f42b185620af456b4337866e536ca5d5671a516082c1e481570bcd59be00d800d017159b6108821d207959760e9965cacd716c43ba5455a8aa3cdab34c5790b06123a78fc3a11e3d599e31e9528824b130c092566580e205e2b31c7852c8d5986217931692d3061c4b4565f8b22228aa2ace4304463d9a733ce6728a959760eb8266acb7188c3545647965e126c591563d9f021482a26c621289a1aa2b1dc0f31fc558b65d78da1013e2c5ab10c7332429583656b8ae505422c5ab02c73117313f6e7ed904901e64182aa6c39f2a99571e7f0908f08d641c2ad1c3a32a3e1dd25f9c56b17e5566e91e929304264142733ce672b36086481c559b9cce4192ab8c5ad08ed553e09895a28bff17c42ff554387424f0c182830303a6438a81fd543207e08448165543843a085c914553b8b5e11daa99caa715163b2c559551b813e2d3247bd51311ee0a844785513856e0ab44bd48d191a2226a092c2cf0249180e2fa86030d5111f62f6847ca437002c00480e089cb139490d538da71a4beaa60d32d2676108c84554a1aa7601b2927c39f249d50f61cf943c9e431fc40d54b53814202745a942f385e63c82a32d465294208541109038a943409410d9220a8cb494494f821320c95156946904904364af2a15c40d0bf2132aa09c61f0c3a504c1348267007a54caa0ec61f29ad4ff638689fea7b7027c5b152bb8546335256cd2bb15b1495e1d081851f474dbc7d1838098af03a4076908a95b3495c62b82b315b14aee15e92baa79f17e42f68722a74b1a5caa14bf38ade123a557caaf057a2fca557caa9054e2aba5f9c2a917e54e06879824924794c262c7858d0b1637b2892c3050dfa25964b29124a33747b4828816b23354aee15382b1158139ee73d904ea32f4aec8248171232d495e154829f158d494e929877724ad4b9e051867927b549b61dd8e5ca3a715ccb0681c4a33b16a49ea8770a2d308043628296a2534fbc31c941c9f9b553c163964310553e262998f4f828e512472e4f078e223c1a7a3c3b92c913d1604c8b450f062d02799c381063a0a4a753d129070138d60c28e349cb3051c40b4e358b625162706c3b72c8d29ce31287248f6f1edcb168d4e8f6f1c3c3db48bfa2ce1d4c8b44807a0d61d4c832433380a655c403b410b8666042a1d6c3ad25cd)) (q (ReplayFast.packedGroup 6 0x1814279860a8c0b241c4c48a1712ba3b6c4d345719d5a4e3c34a83a90b623b140d18e9f0bf617cc00c80110c0a522c3058075122e241ca20853f00de15c248bc3df0891184e2cb962e812b184c16d8eb1135617cc0088095271e1a544ca81f5122d25061d386950edd0f8e1d39264812b25041f18094945316b45144e89a5c24a0c26c4ced8a7201cc0bd4a79ad06051ca244917922e006400880751463077403782b3204527160a291349357026448b43e39e8a3c440c68023002204bc4d58a311e22271467685fb0be6006400881f304160f8c53c919f232608448c64a798be61814392872914e316a4525c695296d26ae5188f11031a26aa1f1c3e30e161c3c3888a711d12292a3dec7bd05bd26ae2f9801103ea26544d589c519da008c0ee829f025e460a518ca7914621dec5384a31873a3c444e2818d19da17cc0118011003e07cc7a2969b14623b9c4ca80bd03ba028c09790b09dcf1a547734f1185b6184a74bc8b7034533b60898f11128233b408c8e9713893c567f3907708ce423a788c917022617cc30283e30c2600bc08e8a4b0b5613c439283a90346025404c8ec58022007cb4d945f01713b061d481a29d67413c825846520a93a5e74b8eb194e21dec53c486f868a21ba729c3971ca53a96326844a9d2f0f8c38f8e898b5213c2732d2452462085c81a4e618b5213b272fc761030a16c49b44e53859a0d141824e4b859a0d141e08338921b12b44864ced8236292a675c0c1035133869ad81a893db046cb5146b78d6e27b2539c7870f262a22514c3e129b928962d188c293db230c539860b07be00641f0801f0ad6168c512849107f61b04514878113da06f40704a738b8a17742d18a05940a29f43c18a8894a70064008940f000928163c7877b150526a610f8211255d22ae2e18518912b1dfc505484b87864fd23d4c5a30f4f170c2ee460b8022103c00c80770c151d46121911e8e931d24502878d15051d263d087508c17182c3a447578c0217ec2f986050eae3e9caab8a708eaf1d5c3c4877f14f91d5e541879515111d463c48a108e930f7c3a4907321021044845474987be1d2420e842926191d261ef9317082e4cb2379c5a12a450fee2e283fa8c17182c1ef86f28df710bcad846f38de641bc20c90708de71094209907e8c1710b430546cb8cc6479235bc3df0032004403a84488cc7027c8c446258fd221e426b4613922e00bc4e2460b87be10cc210930a86470c8ca2545e98cca19a414c45798bda17dc3524571a12e40b410f905088ef42940e4437f882251d4af3427b8cca585c35042798b4657fa0c1c5490bb901e60e9818304f659dc30582792d7201e42f487a906fe3dfc7a4802b08ca4fb407a86e12a090dfe0e9818304f659dc31294712d7201e403482231ea6515419587491ead09ee03c81832d7209ec10d82231e1909ee7a482171e4509e613c81832d7201e40e98f491e9a086c31196771e1909e60c196b907be01e423b876303a6088c10b8fc31e463d6c4d4864b2699060e03c818304f23e441118f3e84f301e40c18f71005617a423b87a903a6187c13c8f930c2611949f6884b11560dfc11f857104f63e522b8c6cb29090dfe0c18f710bd209e47c9846500f200ac3d4861327da211c30f83d70eca1d8c0e991490da2004430486631f2e0be47af40798bd211dc0c181d300f2187cb5c8f7104f23e4c232966904f71d943b186390c121d8451d427983065ae47b8861f0bd211dc3d487650ec61d840e98ad31eb63acc7448f9508ce28ec304863b0caa22547cc407980f2060c7c88f3f04f2086478c4279ac6659a203cc1d304f609e403c8e5b0c4659dc71f82191c7501e603c83df08ee1d8c0e98e4b06fe1d5c3a88fcf1fa23d6c4d4864726990dfe1ef87650b060dfc2bc857103a63edc7dd86230e924fc47df407980b200ec03c427984f60f7c2f484770f521d941be876306e615c42bf81d31f863dfc72b8ad30c463a5cb3b86091e92119c79186431f8e0a5413c8cdf0882100c7da8ced1ece14ac53984eb19d509ee37d827a80f3110403c427b84f60f7c3b2876303a6395c72f86430c12189473087490eae3994b5b8e5284f71bec71f85e90df6391c2328e570d961ab4338847706fa0dcc35b86f319e209ec14a945500be212453996bb1cc91bee01d86fa84f71ab41be8373053218bc678827b1d491bee02c80748cc7189c31c863b0c7e3e547cc8f190cc61bec0e787a68d6f09c413c862f1c7517a60c18f8d2d723e8435b85e893531d943b0965a8bd33eb43a487571f625adc7ce4183830617a47d089a91f5a3d0c11182191c9e3d8c78e945b27ed26a67a182231c9e01f47b145e9830617a435bca731ec517a60c187a908ee187c5298eb31f523d0c5698e8d0bd23ac47d686b71ec63d743a38fb08d6f060c7d684770c3e294c7598fa91e8619c478a87a906fa0dcc2b8857f1e3a0a5413c8f630d6e3b0427884d319fa33844d487772d65294e1f9966903063e9430f876506fa1d8c1b581d30c72182400886d104d63d8c0c18f150ae21d842bf86b707263b042788fad09a61da452941839e2a11dc3b2876303a657140c1861f0c72160430480110da23acc1be836b0ec209ac762846514753b167a68f8b00963c9c10b94951cb53ace3b287610dda1a820c1cf15030611942338eb31f862b4c74b418388ee) (q (ReplayFast.packedGroup 6 0x3d3632093850cca28827a1c6650c86182279fc0f726aa065279dc0af08f13cde2e1947a9e4316ec79085d68023004489f4f2b8022550a793c0112c4d19be008866e9e470044ad14f1d80224f0a781c0111f453bce00892569ddf00448ce4edf8022438a762c0112b193ac6008941a8d8700443614e9b8022554274cc01124e13a360088eee9d170044ace4e838022499a73ec0111f89102e008840a9cbf00447d74b2b80223dba544c0111f6507ae00881ea950700449a64a7d80223b7a539c0112a55298e00895208d0700443414a438022547a51dc011273528de008940c945300449ea4a2180224f32304c0110c1100960088024942f106c9a996be942300f47794a0b838606bc29049a1841e0cf410349798eca1d8430d86a091d701e44758ee91cfa09247a649518c7e55624a5c079043e0864772494580f2087c1118e36925b015c2f6820a924f087c1088f2285bb0b74738491b92aa0a7c4a946f38de63e92475c079123623ac781491b848a090c74d490d806e50e2475c2471ced219e108821d1c751d5e03c8f0d1dd2084c71f47498bda1cf2300d4c724d234ba2fdc4bf0a8613aa0c8c11b032117ce3b091d3070115c61ca80a3288915ae0ee824e894f004431181ea831700440c58004891b0034a1843fb8f0a1e7c6d043e187c20fec889846522190fee234846b262d0f8699e911f08ce4c8a04ac87910cd00461fd801112f2025200cc4e91d59004600883fb00320252066c3c101990f7e1a293ba80470f0c9b9401187f602542b58011004656ca0b4c3912ad503361a28480814b0efc72e401fa996290c10f8211253d00663cd848c8023004400c83fb012a007c1fd848d0129006636480a507be006451083fb0e91006600c83df00220fec04a86010bf617cc1f08b2b094e16bc1cd953b019a285a00cc01107be05a400c949282d30f8423c816901a10f7e1fd80950022007eb4d856a802318042f980110d4a0fec01183df121a1d5a008c3fb11d6004400f80bd012a15c448d892d0f0a249a496c78512a228da48dc785134124365f994b691d70fec04a8785145115c61ef802307c2123c2e683fb012a243447585710ad523ae1fd81c28de701e406482451e851ade20d843520dd0fee01183fa85230324b36968a80470a4404a8023037e1adc3b386f28d6f0a4404a80230d6e23ac2ec8e5e91d729cc50546f38ef629cc50840238522025447585a100461bcc34b83e1123523ae53188eb147523d610e8211043e4102475c8eb14c60a4404a86b70c0217cc008801f0bb6176405b8a7d0d5252849b4892d0146027c47a492d928a3a6c2328e8291d7298c14880950d6e004400f85db0bb202dc4758a7d129618042f986a9125a528433d80a11d364da253ec019000a4da41b5837d00f20992531c291012a1adc2ec85db00460064008801f0ec24ad49b480bd0009294e9109235042e4092521d28d042a4af2502d0eb042a44524a8ca4312a2027c49349b58976046c14d8836928b1adc7458e8d0bb617649b442918f0a0a42351d0af08ce45e22bdd0f5042a43a2148c0230af6290c008801f124e251435189b5031a027c05b8290936b173c5028950852315ec5218927094643c41488023128a249c34a89a1054626d2351ca43124e128c008801f0d46284434a89a101720adc05090f0928b25e4011857b1486249c2518011003e28a44a880b7013e294c4d0937b128a43c2529c57b1486128c51bc2b321e128a62e78a058ae20a42437c39710dd26d636089b493db0acc85a49898a6e27b24bcc79f0f0a28424b7c2b303ba43524a2c927055226d22bdc57b0045225606382a322651a8e3518a890f322842351c78d112915ee514856b8f0a0a463c88a8882d318042f98a370d4902962fd85f307be00640088168804702941f083df052212442e28095004612363c28a82852315ac30085f307c21234595953b1cbe1a8a052c5fb0c021b1c758802312de2a0c2b58ec5128a029406088c713121fccb0e93af0fa63ee453e40a59d8a0f7c1f084910b8a2622011c56b0bf6180436383df07c215ec01185c50b421bcc2488671052207149b480a50dd201e41ef8f3f1dd23cec74c8f0c814b01e478e80a51e85008e04a8789012a17ec30086c71d6215ec256856b0be6008c00c83e112f22624a9d8ec50d46268472f82bb0b920584531814723d51d263cd80948af71e0c493456b940a18042fd8a530b8a0254246857b0ad61d2436341698cb605a23a4c7490ec218042fd85f300320f0c1ce94b70d4a08cc1c083d505260c74a2e4a538bf61804363876114a64da42d18e5f1d62070a78cc11b26853c461c892e69dcf01e41be836b04cd3b161f085af016611e2758c3df07c2173406f8490965718042f983e1276a11e40688a378b5a1a8a4c4c3e10eae16b4b0e891ba76a11e2486c90d1236128c51b490d89422432483c5911311129e253891b09522882253c4ad094e241a534cb2b09425a9a50bc3df142e542420a8423884641c250bc3df26161bec99749abaad6046cada49a78bae21a44504995823a501a4c4c5d726fe54b23f8c7f10bad257608c8176922f0eec534460ba6b64d22302c3d1070115c6756938f0d2a0ea42d88ec5034606e4b4d8095003215c4acb86050c16529448b460b9d5a0ea42d88ec50346397c27485c90a95181672f85b5012a) (ReplayFast.packedGroup 6 0x246e2dd93d6920314fc6e642a185420f3a47ec1451f5d0c0e181890091f316b4b0a48f18b86150c2ee47a78a861e9a476c7a10f1a29fa44ac09d031d20ae1d0969e8f7f281c3bd8a0c8cef1d4c85f46038f261e1c54243038f0e248a180c1d503ae1efa16eca010f06283215cc5b11d810916122899711e20ae448c42459202280415d8982817b091405e83c307820f1400b802105ba2674301897485bb181c05e83c10bfa1cfc12283c3078a005c010815f05ba246c0ea81d30e6205148f0821123cd0b7639881d5253647cc0fc814512a9091612280bd078226041e083c3134a0a7c1b181d903a60b7418083d106050b761e086070bfa1cfc4f281d3248e074c3bd82dd0f061d343bb89e31d5e278491f85a78dda490a180c3c10c0e17f439f83c3134a0a7c4f281d50ef60b743c189e31d5e278438f869313ae274c180929b251e1cbc3a783e513b24a4c2a389d086030f041e189a5053e0d8c00b81d903a6084c1e88301294a4122122c0bd078a169c1e1895512a609141e08021002e057c33b82a311d919de1e283c112ae07541e8928d0bfa47a496183112c224b122d3c5a7017a0f0c4ce83c113ca0f1400b80210c07057c0a289b1002e007407088951245169e12280bd0786169c01080bd0782005c1e2815f0786007407083ab0bfa181c39f8603130223f415180c707a24542301c1d50c06031c33b82a32c9225fa33bd14d22c20c4489946038ebe05fc47c88f10e623f322d3c97b07820f0c4d289a30ebe05fc1e280170042057c0a285a70fe632922d3c3c107862694163838b075620843dd8ed507a247a216ec78513b5091612280bd0e1609e41b182dd0ee216a43c289cb0e22295216ec70b13821c44b048a46848b1c2c05e83c307820f141d58fcf137e091430185a7150a27244b889e3135e1d7c163817f2c8620ac3c28fb1221a0b7452e45a78e1e251a16ec5a70bf5091630383c10bfa1cfc12289c705ba19dc4a542dd8f062a12122c3c507820f0c16e83ab29fa091216ec9bf0b3e44343c882dc848b181c2fe873f048a249c33d894b80921c3c4e58731136d249e38789bc907315244614245950a27244b889e3135e1d7c1c5817f0b820b1c398822d1072238cb058778817b091405e891d8f221dec53a40bd817a09143b088eb950a1e1453642dd8f0a2a12122c245124e02f4007801d216206fc05a88eb0ce2247416e877b12450b7616e89478ef6272a16ec1d3128e02744ff82dd1ced251e3bd894c923b1d844e4891d128e027408c8e70848b02f43b08244924f02f41b583d5068a02f430385fd0e7e252c3b08927150a1cc44f1494b83aa074c7ab8f0904223cba493c0bd03aa003c00b877b133a01d449182b30ead09260ea81d304923d2477482151e1909260ea81d31296249c77f424593321dec4ce40bd801e075c00b81d9003a09141ce8fd30702071400286710ee602f2122c24503ae005c0ec83d3049109165278245072e26642fa86070e4a3f3c1cb839b0f22264c8588fcb235109161228a4e84930e040c29047000909161cd8ffd208e074c12490e9048a435a874c67103a656aa124c1d30492091c91a5047801e007405a4a7b83aa074c8748fd904264352527c1d703b229ec1c049bf937e27243888a4e937f1c3c38689be9ffb07149b78ffd223d40be10c902e9ccb39948239299042641628ced229043249ea8c4d285043248c288fcf67072e23e41e9839b072e07540e9911f22f3294c89fd04904264a3288fc1d503a6294c010800f025e07540ee8211043a3f2c7ff4ffd838a4dbc1cd8397223e3d9c010800f025e07540e982b31f9601bc7fe82111ffd3e3e0768f8ea23f0e6c007801d016a3d9c1e990ed03aa074c14880f1209129ee0078017003a061405a8004822b075c0ec83992cba04541c049c7938e1c3c53d510d93821c3c53650eb8d3e0e9cb2e50e3878a0e749b75047843a084482346cd8732003c0eb81d3003a1b34b2e4997856e0b044cb50b1801e00840df812ea157246406389aca14b06940e050418e6a229281ac70b05c540b6037900c8f4f167c3d35007a00e40b48db8429235540b620b841d2359401e80390050822402249ac00f003a4ad4a0580b8925724ac05089349ff314e44d5427f801e007405a961d04fd3f4e0c2876107524dba7e8c0712c893f3e4bf870f13313f2e4bf811912550ce61b18338894f0f1c1198299030a0e941c082d305aa129c05380ad00493f2693a967f1fa63fe407790aa9f8f028404f8b729f8b2d143988b009f8747e48d2816b20c13efe14c81eb05253bf67db8efc9f7700bc58e4fb9853256fc72f4fb78026002405b4fb58b920ff43954fb3851a14427d8c14d0e660edc4524faf8a5256e278bc69f1e2d3eb63ae859510653ea62cd811b03220f943f587e910d221e4237856309ad3e9ea98825099331d8464c4fa387ca164c26e4f9d8b2655026afcd7d1abe1e1c6c24f998c3a4e2a6becf99037e35f27ccc7851b093e5e38884d89f2b16ec9a44f93813a57e4a8b4355875216c409483549f230ff4b3e44a784660a4c9b684a704c93e3611980a701ae52ba7c5c53b2d593deea2481aa9ee30e8c3b8449187fa1242744c597023e3a223cbc1470f2d097e12c825f07013dbe31d87050c113d9e007801700e93d6e46f942e9ea7106c25793f924dd0046042803d0021)))) (q (q (ReplayFast.packedGroup 6 0xf7426a84d70e16046c756893c911f0f5c1ee83db0eba1c34915888e94bb0f741ec81470a012956385827894a720e44fa4a4f8b9649e226ec3972809136e26d855509b9291e0cc965702691ffe3ff879f0ffe1e443c28dbe935326a48ce42f384ae0bca521c02f168528fe03781792af603fa51dc8d30e3e3e12519c2cd21ca0c22514c23306ca0b4c133936d007e00923dac09f2692031c15787b4914b3b3c9cf88a494430f6c1ee8832941b1a1c05e4a0780be22f2500c63b065a584201ec03d2c4604c24ffc69726f513ee10b821d246513de27d84f723ed27ee7dd8d2a8efb1df46ef87951bc927de02095248efb1e243be8ddc93e717140cd49efa3ee47fc27b91fa93d327a408c811d176527a65c1811b1a4d004631086670179003e007801093cb003c7a149e3801e3d32253c00f094d278600795de92eb003c793466f801e19ba4b8c00f1e451f2e00787ca92af003c777492f801e3b7a48cc00f12e1224e007889291d7003c76246c3801e1b0a366c00f125d1a0e0078e8c8c13003c7454603801e3a0a2fec00f1cf917d60078e5e866b003c4ba4303801e2a0a16ec00f14f90aae0078a728493003c53141d7801e1a0a0eac00f1485074e0078a3a826f003c51440e1801e288205ec00f0c1100960078024803b097c0f84017866a1dc2007c017001e255a00bc00f05ba003c00b87610bfa17d40ea81d301c20f4432d801e801f005c00e80bd001e0c0a00bc8eb0c0606fc00b412798b2085c10e9138802f180c05e801704921b3409b82a90556246200bc9e10c06075c00b9495024d278630181d51ece1d5c1e880e093b71694461491d82da05c480748eb923a23aa4ecc02d0a99075e0eb81d3289e02f24ebd04504424ac24e9c3a30e5127461c487e72af91efe2a18ec28c07180c3df41838b3e060a4e7c3cb033d049e0ea81d314a6049c89f44ef808213ba4e5c59f118527260f38f1c86370be418d49c785a652e24e2c61f0c7a110c32e49c18aee15d49ec94e1272d26fe2cb811f09b126f626093b2937316a43e149b7875259aa3e1c61d0c361db2198c2f90f85097612e825706610596006800902c90446194831d022126c68d3816b20c526be1e3837505aa3efa49ac3c71269097e03c825e935b16bc79d48fd876e23f20c8c597032115c62cd85708c27047c30946fb884e1bea4d2c36d2b4924ae025892a93470304b3f48398b3e20e20ecc1d91edd267601c94f69333150c79b49978732565a1efc3c107bd17ee2cf85fa8c33106cb5f40358c3200d2357c36f0d5d264e6af8b9c93170754b3b498380f23b924c0c0791c6d25fe03c8efe92f701e477449758ec251624b8c7611c6925ae1e38f3283bf0ed40ef49558bfa3a6a4a9c39d294d251e1d28bd8926b56fc758492f8b923a62495c6452ce119be746866e875b0e141d6467f830a19fa476c07913f5102e2fe840a84fb0ed413e47378c363942179c07905e51abe1be8a8888c70b54384427f897e15147c8426d8466590200ec3a70039067e3b09634826f26bc4d6877d1361049e0ea81d3022b294c108821d2071038608a80bc803b1a54b2e400f826e1d8400783a7003a4dbc08a87368043027c4a9401d801e0e9c09b81d3003a25c41e883c307821abc4bd90eb04fe038404c89550126049c0108789055e254c4ba40218042005c0af8d7d12d623b44e24127878626c43c489ac803b003c1d3813703ae074c231869504da4e3c13f400f817a003c00e8127017202d40cf940b1255038600b801d036a0382495c13708c5049e09b812712f6576c231c463013123b6855896a88c723b4506878914010c062dd8eda848b0e347184127801e005c03a80bd0602049c2d88244824f02f418081271d8209162318a7a824f02f41808137048a072c0e48fd3036a049a180c2bd0566260a122c0bd026e072c05e813729de3f4a09bc0170b4604dc7e983a9060224d40d181bb048a0f1cb18892e848b04dc1d4830128164ad40dd893512560912093c017294a049a497d4a51f9124ae010801702be1e1c4f28975133a28fc0a282b701424322303c5471dc10c461fe8f5a8603255c122c137037e04dc1d48ead048a24d416e4245826e0ea42d1800f03ae005c0e981a3037e09944c1807500de0acca449048826f09fc1808137048a0c44500892f0c0e43c425293af13dd181e04e809f130658744f7431184fe25ea09bc27f12f64ad413f83112bb6118c18085f5001e0084303892f137224ac394813713e6047c38890c292570c0413f95db13de4ad423185a30bfa181c41c88f1141a1cf44f489f70e5e127c88d4311a56a0c0413f85a30ec20e8c43e940b08c624ac4bd89f3130624bc2fe81d503ae181c1c885c50bba148c0e089692d5a046c4e7873f21660c44862492b801e00840984463928e24aa180c957256a118c1b1830112fd0dde04e837692ff118c1d183cd03aa003c00b81d300ea0d3c8bc446392ae4ad41e6827f0ec2118c9b783cd001e005c0e0807507960f240da9513024f0d34093424583ae074c4bd8245074e09924bdc1d703a60e7413280bc92e3061c3b090e292af1e1c3ce8a7e92ab128c2568a3292a73e5406387b4929b0e242cd819284930e640ea80230786597408a95110491252e1e495f6928f027404f898a91ef12ec7444301860223da493c2151c75248e108821f2565) (q (ReplayFast.packedGroup 6 0x253c49489490b8205fc53647c1837e10e6312843914121dec5074439887218944818625111e27ac24f84ab13e25764501443992c2002431286cb0a8627d444789eb0a460f5c47f8a09087224c4481807120e2524c3e082b892c3189444789eb07ae0f644818071261641c420480768873189444789eb07ae0f741ec85970236135c43d887f10c21fbc21c81690c9e261495a8a0291ff189444789eb07ae0f742ca870d09aa21ec4308e8d12051b2e36586251d8627c447f8625111e15044f5486d893e170443648ff8c4a223c4f58a7d093e240a47dc783140521b62cd886c911b150474646cb93aa170c44783dd07b606fc36585dd0f4e16242d181bd111a05f447d88ef124a243c48f85c10ebe53c474848fb893e256c5118a27290217041df8395032922364b089328d9727541ee83db0d9606f447488ef124a05f42cd85c1077e1d7c41b85690fca051476788ff10de23ea365c9d50b8606f4365486d87ae0f741ed817d013e2232365c45d1cbe2a14436894f0d962a1a436c45d150a0f5c1ee83db0ebe3b140be809f08de218c43688370fde170472489729d8b1d7c44783d707ba0f641ed8d27126605fc2e08071106e217421d89cb0a7224ea365c3d707b61b2a4eac5c313aa15b42ee49d59d8606f44af8ec5028a275409d85c30a361464323873914821e0c3bd8a35147209247574ec59d8606f44af85c314821d7c2e083bf0ad216242ee4a85950a25242cd8a389c770f741ec8e3a9d831c4426d46258c4a3b043c38a409d833b04aec87870f262a1a760c79d0f0e2a02758c93d0a6224ca74dd3d10a013a6634995709cef21847464a458a56286a331c5390a622912312c6631396189253ec3d7262d18963c3862492c3127c474462594ae25844a78625111e14e451349618b4a230c331c5230f0e2584530866314fa25da331c7871cee1e1c4478a270cc62492531c3af14c5198e24f86629d1b0f5c1ec8071087525862a187870a46223c1eb83d907b6289c52b892500e2127c2c986250f2610ec4a78a8710be25849c74e8b893e286273ec5c1106d261e4478a1f14464ad44c34e3788da025604a84d494fb16fc52e93d12d05241624e84a51209298e1c487e71d9d25863388a7c875b052c1d6488f94c625844478e37144a25cc0dd89489c6f223c4b08a631c6e28944b94e37911e25842e38e371cbe247a71bc5c7111e397c2e3888f12c217742d0859f147238dc5284e5f8b461772447c88f0a46152472f87871cf93a0e3888e889cfb223c52b862587ae0f742cb811b0c4a55f272fca631cbe25dc73bc1bb129d397e3c3888e92c31e4c447c88f037a2582728c59d0b2e294271dca21110614024b0c96114c623ba6e6c86908e529fe2ce83d707ba046c3128e9094a74a0cab549c187ae0f745d9496194c638ec4478961037a25ca4b0cdcd037a298c52989610a92167c2ee83950b3a05f43ae83dd07b616d441b87e5138247944af4a538b3a3942447ca0f1c76282453189591cbe27e42de8a5314fe05f42ca8529111d397e53189590a8e0ff42e385dd0ada22dc0d785189c7738ec5078a6312b2171c3af85a307ba0f6c2ee8a530a8e06ec4fc89310b7a05f42cb884d07ae0f742cb853b176538ee2d18a6304f206f4385897714c60f5c1ee83d9118620e42918547037e25844b189290b2e135439785bd09fe220443a4dcd94c6349e0de81bf125129fe0dd89308cc70f5c1ed93f30b36198a531ca630b4629fa5ecc5c1077e2f6262cd40b075207025ecce5d0a56373253ec86508d92236446846e94c7397c5ec8a6314fa20e41eb83dd1cee3164522893d0b2a38ea62cc75d18b224ec2ce8d2698b316fc0bf83dd07b614ac7d68c589cef1d742d281bf0bba16d452b8a61141e16540a383b10ad12f6672f8a6314fa1d740bf83dd07b617045ec8147107229142ca88370fca3a444ed893c97b317041df8a6314fa1d745ec85689cbf298c53e875d0b8617742b6858907fa59f409d8e5f077e17042b44e5f8f4e295c53185c30bba16942c48a7d129e39461eb83dd1c77046c71a8e908ad305fc1ee83db0ad21fec0d54a7d94c629f452f85c30bba1e9c2d085a514a228e44a4891f1c6f046c2c483d707ba4d0c71ac7e910f214ec26b4a7d94c6230c2df85890b3e29442958a5d14fa220a6e6c7f5111229726becca503560ec45074d2782fe0f741ed85bf0a6620cc62cc88314b92f662c488c2832b05fc1ee83db0ad21fec3f781ad01ce0652542c59d0b3224da53fca63118529b62ca888e94c715242a3852314da21dc53185bf14ba222c3fd968314fe2a145c18b9c9767046c26b4b9d87ae283c13c870b2bca06fc4a74b838b7e297444587fb01492a260df89372d36250a542c5470a9229b443b8a630a4616fc52e888b0ff6051c6528a5694ff151c2a48a6d10ee298c29185bf14ba222c3fd968314fa29fc52889f50b3a2a0e0df893a94ff05fc1ee83db1f5a165c50481bf129129f62df8a5d11161fec0bf8a2106ba3972531c52307ae0f745228a6314be29ee386859509a9298e53185930b2e28b449e83a9037e27e4a05879d14b529b62a485470a46220c536855314ba29142cb893d037e27e43c38a6094db15242a38a6d14eb17042df8a6094e706fc49e4a6d9106148c0bf83dd07b62974522888f14be298c43a88370ebe2982531c52307ae) (ReplayFast.packedGroup 6 0xd7629f8018835312fc26a401983521e140d4853106ba025400c8a5881c712fc2d5871f025613c200cc0950cc6259c00c8a4906ee04744e1802f1229006604a866312ce245401789c300323d1c4ee4019812a00643318967077e17040bf875f07ba0f6c07184db106e15a442e813b02d617241ec8f2914390f661eb83d90ca610f226dc0950b56245425f81852a4e13c450e87c1097e025426d8a2f14de127c3b08e8d0b92183422c885d026e4d6c39d8407194a04ec290446f8e7604da071c095003216ac48a866312ce06141eb83d90fc6038c26d8a6f0ec211b438a871b0c1a116405e84072355006604a866312ce061408983771492006448a80e382fe1d7c2e08a210fe6231c1ed83dd106e1f640bd8863012a0f5c3f180e301d611bc5174019812a044c33189670b820ddc524940713ba16ac0c287e309b629bc3b085c90c1a116c0e9815d0812006493c47e3812a1f0664c86cb8ef629ba1bbc5c102fe1d7c04a83d70d9629bc1bb809510fe1f8c0bd806f12291b2e1ee83db0b2a21341eb83dd0b2a135a331c09508e71e1c2394527891214820d4c095035229da26ac545285d11b62d89568835314c40d4879f0f3611b42d58a87141e2a049c78ead03725a6c525867112ee29044cf817f0b7624942c683d707ba0f6c25180a10a4e428c2748f7888db1e6c3cf853103520f5c1ee83db150e283c52b8a81271e3ab42c5969b0ce21c2c52084d510f621a423684a3124906a63c881a88243131c0a9812129a914c604a8531127d149e2c683d707b6149c15c44db812a163c2cc8a2e86bb136c29884db06ba198c31245718ae24eca331c1470d950d7626d835d0a62198c365c1b90f0a25da331c4db0c4b1e7c3c28a0e8ae3130c2fe45318f0a253a1aec3d907ba16dc280888b0ff605fc0d5835d1c7616342c78ca51afa2904543969b09ff1e6c54044db812a24fc53b85bd012a0f741ec872f0f0e13fc4fe888b03721fec052896686ef0ddc26d45278126269c2374473837227f221dc1f906310dde3858eac8353025453b4195823a3b0204ac095032a06a40df843b06ee349c49e8bd9129d10ee0ca84cd012a223c3318a4486ef06a40de843b06ee25da21dc1950b2e05f421d83d707ba0f6c3af883710ea2eca1bbc43b012a29840a383768877025453a81a9037a02544b185bd12ed0dde0ca859702fa06a41eb83dd07b2140471d88830eba21dc5438a5509a906a60ca80950c4a27e444789eb0a4e0f5c1ee81a9126205f42cb811b09ae21d450783dd07b61d7c2de88368353065404a862513f206ec4ac8bd9141d065631281a9032a283a0d4c195012a223c1ee83d914c2289c0de8977124a16fc0a385310a02221c44588610ff63a340d48f1b093e12ac06089b314822a042e293a0832b065404a8625111e0f741ec837713d627e449885bd037625641df81470a623a6c72e4377832a349c1df843b032a0ddc04a888f028e06ac3fa888914ba06fc758443b832a02545394377812a16f42e0893d0372258a0cac17d0c4a223c1ee83d908e606542de872f087627ac4fa86cb13e214bc2ce84ff1412220c3e988fb0c4a502c95a887d12060e0c4c28377137510ee0ca8473111e06f42b885330ef61cbc2de83dd07b213fc443888b10c21fec5c1897311de5a6c21d895b095622322b8c72f07ba28544af852f077e051c73a443b814a25b20cac473012a189451689f9032a06f44b14195812a18944fc888f14361d7c2e083bf12221504038819514be5a6c3c18a5a832b05f41eb83dd07b20f6c2ce83951066065442f843a88e705f42cd857108e605f42cd81bd0d9515c629985708d970254312888f13d627e429785718ebe0f741ec83db0b7a1cbc44244738ebe02544478a1b12c621b448844398e1a15c204ac4730f82166c0be80950d96150c29183d707ba0f6c4878439023623bc26b887510fe1fbcab583571cfa24923e0c473012a1b2c2a1852307ae0f74485890f0b2e046c26b887f0fde3a440b4891f2c3a23ca21cc1bd087111ce04a87c111d1025621c86cb0a86148c47f8095120a11cc5158e8d10be21dc4a1899088e7241404a84390d96150c29184731d1a217c4328a8307ae0f6c04f859b08dd11ce04a84390d96148c239893310f606fc4a18929129124ce48280950d96148c73b4905812a23fc21c86cb0a86148c4478a15143211cc4998a2288e7164c21c86cb0a460f5c1ee83db1d5e09e4338870b1c6d025647f888f012a11cc50a8905143d11ce24f84ab1469025644786cb0a8623fc49d84390d92270404a849f147206fc95a8937131a250c9418168812b23fc21c86cb0a46223c1eb83dd07b6285451189870b263abc13c80a10ce21c2c04a84729383223c365854311fe24ec21c8523138224ce53f81bf1265270644786cb0a8623fc49d84390a46127c53f8991837e24da49dce8b145523fe21c86cb0a86223c47f8a19127612ac526969b14ae1dec528493b8d96150c47f893b149a1e0c52b493b8d96148c2a1888f11fe2864746885f0fa610e4b4d8a51037e24ec7288e492a16024c4c886971d7d23fe47f894310fe1f8c365852312c3046caf949438b2e1b2c29189c091ff1f0422e84390d96148c312888f126623fc746885f10ee24a44a48a890f062e72494c3d707ba29ea47fc88f0f8224cc36584390a4612ac4a181bd2d36))) (q (ReplayFast.packedGroup 6 0x230440188b903fa1acc4eb49779862221461249739bee22146ed49639d5a4e3c0c0870b0ce225b4742883f0f0e37dc70589631a9525b63c38cae92cf1c7c4af854c92c7028408e935c92670f74436884110c24ad4499884110c221b42e285a30bba0f746cc92b51d5a258c0c1887d09d2363415c849f00e25684a49834f20c1258e2918d9919020284756870b271e1a0434686711b4615344af8d1b023a4d743ed95f292bf1c5c0ea86832b1608941ff944300a6123c15c845b125d256e08c94de8c573a0478387d306b218aa4a7c9e305392186430894f0f0e38824a7c79d10c336bc3c18db29083210443095d910d921060e5895b1b5a21840e48df107ba00bc6a2886d0b9a38741d9895f26c239fc06f86c1195604ec15b80a11d0a210c42087d10fba22146ea8225092a116475681371c0a14ec4a7495f90da38741d98df107ba33fc4af8cab01423a1441f880d2b7a538a4afd45f10d9256e3cf89598f0a36ca2f5c0ad00490e161c483851711078e0f081e30bd5253e08e817692931c4408e8ed692871a6c34480bc927f0ffc05e486187ba026443087a10f1a388249ec711023a08ba49dcdb30e62356a499c2bd056632023e0c7c1126524de71087311af124a64948cae9267316c1568c808043128c01049318be252aa431c3b310c517ae3d685ea92531cc463a48ffac0a2f5a27fc4ff189123ce6fb87311ad9223e44780a1013e2daa447cc9b013a2efa43dc795013121b61ee853510da23cc44789291c3e0aa443d8d02911f14d444788f310f623fa494c7831c45223e4368e230f0e21b468188f30a6a0f746d8888f188e031c7118a650fe61fdc3e987d111fe16842e281bf17aa24a40c880f71c1201c40c18dd89253024c04e94350d2e32b247fc86d1252388a479c86d11e636c43c38e2291e721b41ee88f30552340c7118931056632b2479c86d1bea14d41ee888f188e23cc6818e2311fe2f5404f859b126232b405d950b0fca1fac9ad87d1118e22140608dd900de3b8c2528e1f0d823f6437b84450bbd24c648a89298f06387a48ac6c10dea241648a86f691ff06fc29a48f39c4629943f987f70fa61f440df8bd5013e06444428e0910723762477c07b28c9220e3b193bc83030ecc1d88c48803300640c047af80321eba003c019000d17ae00c85ea8f5b00643d647ab80321eaa436c79310d921ee49288f290db14d4441886d11fe21ec4778905124b1b0476193b713e5242e34b94e4920b21ec29a88ef11e623fa481d22702c123ce2e288f291df23fc29a887b037a0f7447783950b3a247c48289251216027448149258ef632ba48fc69712231684a7e490f80e239b247fc91110f614d4477890f07ba47943f788db07860e542ce85c50d821bdc37a86710c361dac48a86a904764d4414a88c103061c3447f49158ce2071430d8399132e08cca0a80230d0a18fc7ac80bd0ec60c8a487c90f12231dec6fb490f87ba027c0de8905072a1674481890b8ef63412481c0c7120524163bd8c48920701bc1548f3e91ff1dec70548fb8b2a1c4cb1f48f38d824e8437b8a0713e523be3bd8bd691d308b41518250911f06f429a488da6aa03e2445c09f093e221e29c8fa88e870f2c0c38697073e08cc77587431ea23b9c05882dd25123ee2442c0712c99220e29a81bf10d921ee3c7877b1c4121d638594b090db1dec6d94863875e3412430cdb30f1236ba42fc2b32d5521767a8873c909b1e1471147c1856e4aea29ac7c10a6a387241bc1451e4120ce15987fb83ba408a3e0c7910f7714d471146cb818e0eec03782a91cd9199e36080228a6b1e143bd8e1a89ff1cc460544ef860628a2239c5b1149509ce3f987f50f7620b413943dd967e1dec59e83dd08e64ad43c18b3a88e72cfc56784730f0e2c3a239cb3f0ef62cf41ee8279037a1c2c55b85c10f062cecb4d8b2708e62a7476587e50fd24d6c41193d715fe21bcb2c8aee88e706fc1eecb3f0f0a2ce21edce0d27ad0f5e4a086952b021c5c341866f0caa1bba0f6c1ed230e13ba04ac2331e2d006604a878507ae1b2c3e0847309fe5a6c52080192d4252dc2d4853514ae199c4e687170d050f5e27f809508e61b2cb4d878514821bd400cc019012a16441eb83db0ce21a541ee45358a6a02523f1c39d12ad14d629a878514ad1f063e084ff812a1e1427f47c188e61b2c34692e90b691b2e365879101291b2e04a8785150d189632b86f88b6b1a34b5044738c4a02521eec99f01463b2c6e687ea812b02541ee89fd0f0e29da1eec095003224541ee859d14de29dc2cd8a2f2d361e0c53343dd812a0f6c1ee8a770ebe00640be85b5106e1f9400c8095005e11ca2dac0950d96292453b80190b6a17042de896714b212fc01789c31d9e04643f487dd1fa228742a283fd285e49e4396813b02b627741dc88a48d97025400c83d707ba165c08d8915005e270c71a92e08ccf00641ee8e828cc711549ec45698fde4b82298c6672709136e1638f0688e73b3c4e1435d87fa1154ac1401986ba025453b835d012a24fc00c847312cd006604a835d0d9602541ae8915012a0d7400c853b149221f44e1893f1d5a1c549c7853314b212fc2a08a1d0a4602641248f4713ba1ceca1744d5835e124a21ec5cb055606da1ecc4bf1f6a11549cb800f27b102be31d83770cb502a605480af00490dde30e861b136d) (q (ReplayFast.packedGroup 6 0x7fc277818b0701129e42581ff094d2736119839913992ce60e28029118b19c446244ef85aa08042774b2783fe212a587cdef1a8609145e74aff8e2230fa577c76115dd28561908a1495df16a43064aedaa32196a4c4c59113112b3e25f8e608123179c0a9843d08b60242528c61b2721147ea54851f29ed0c46ab98a5106212ade0d7921b07322004ab3805b09ba561ca0b9280953b18bc025805d01192a2631795772a5119862f88660950f0aa43e04a859cf2551421e4a83a2c64ae4074906095034b5c84680e922dd29fe25684a30f0a380253ec2d70cdd29ee9d281c294ef131439f4a73897e29cc537807694eb380c1228d5694e700e42764a6f80aa016493c4a6d82ba298a231c4c508c5299e1fe88b694c739e40e189c78bd606640aac155138d118e39c846294c32e4469d809f03222e4252cd4331f6e296252fc785130927369bd89cd04cd26a64d4923d2526085496e4a5baaf209aa3bec5cf0efa296a52ed08b222603bc96a4a5b9bc21dfc6f14a59ac46057a52bc0c920c2084c94e4a5580a6505c0684a518a2a111a526d65524752926119839925024dea30bc5ed0c2d291673c81c2948306bc0e147b183121ec251cd17104d128de7db9492946b33341ed8cc4945f01bc5174207a72a52d494582072976551a3f8c5bb0fe23e524a2c9451cad28be94388f5205e4082516ccfb0efe33f2515c1991f85289e8dd908b02d6482a511c06f1443413c81e82192119287e1328a1b0d6928763e7921b0269286e135862304c92866441868a942b4d9405e4a0f895a128c6784a09815a486c7e44913940627f434a938f1225280e2e787fe8f431e4466d4799858e04641714795823a14dc14ec29d0bad1e3621b842b20e106c60d895728f131e243d0878d0f3238aa3c4c7950efe1e246dd47959b7a1e546df49fd8f3e1e143cd8dbc93f3195c22549f59376180a4f8c5c90cde27ae3418407033527761fe946293af1e1470a4971823637ba298c5ad12e10cd6298833493ab0e9c2b684c50ee2259c9c249cf8466273a4e6c03f2821270e05880d09383120c28249bb831251ca202c4051536046457649b3a0c24a7410b92b8934f016c9d1499f91be14824c8c15d02aa00924c6d4291a421c3468c4987859a0d0a345c69d0d1602f22c0c73b0e7216024b2c965224a13142904423aa121bec211930a812305641558a370121261625484a31b9525de262851a92e700e415c496d898a1c222f5c0a70bd5259e34d87289267162c499496385a6067a499c58d1bdd223e191820106063b9a442c7910f363142431c7850f222d2a401c7850f2231522a7c54f16961e545a4454f8efe1e245a341d1870a21b404b8a4b0b5204f4b0e83dd03a21e146fb809f1c16046c29b806f1f3507463c28bd6827b04f443681d1012e16c452581bf07ba0c6e18d82b30f0a32ba14ac32311060b7414a431b856632aa09ec86d03a2025c2d894b70d023ab4525969b037e04f41ce83dd10c6565c40181992b4259bc18d816102ce153c447486390da074404b85b1296e1a04525969b037e04f41ee880303325684b37874502ce05842a78c4319fe031c4424803900621b404b81d11d5a16c4525969b037e0f7415c8e9f12c624cc4314963805e24ce25188b98f0a37da447c02f1a8a32ac0ee93768a9f153c29f919a900704f404b886d03a25a6c2d88a4b100659bcad08161033252dc34081bf02ce153c8cd891d2331153e2a5854f2b161f8a442d12b226605ac7fa480390da074404b85b11d5a292cb4d81bf073a0f7415c8e9f1006565c17d93c5110a218e6a28cab10c637c2442c785195e37dc29f94f490c7077405090d49007025c0df813d07ba200c2dc878518921b2c6824861802a002409a48418d7a1bda401ce1d188633fc2e086ca8f833e5406396028f5b08cc4a341d1812e06fc1c281d08d67006c08390c6870b1e6c3c28e20853b4f24af94225a2264b54072916c83a338743c18e18827b06e404b40c58a7e478a04bc86d1082168c430950d012e070442085c510da168c43085dd256a0f7406287c123e2037c36084930dee10fc46040c59082218443685c50b4617741ee92b5012e02ec09e829d044a0e149c2836306ce031406f86c10f5a0742062c22510c6031474e878717ad0e16436884110c20f7495a8097017617142d185dd027a0a7433883851072223c35980df0d82124c46091f0870b0e14447854d0f5a03143598d351bce18ac5df47ad81be1b049db84928d670e1443180c5079e3a7441f8b7b101a538a14ec84110c221b42e285a30bba0e8c43e8771270a153438e87170492093e34182318caa1bda112c7871bed0746b40829c8303446488584d3217504f62e285a30bba148c95a888f1b3232045d38ecb07221fac3f487d1102221e44428d8d0306368c08d813d1a3604cc0ca90bb1e0e11941af8250827b0e8c3b893850e3a1c5c33882490d060944112822d01be3352062cc9b16d631a462d859b14c5025e499886d10c2210495a83dd012e0adc4b6409792662104430886d256a3ab49c7868d0d0217142d185dd12ce06ec33883a9030a1b243b083dd12c620e44ab84e509d21af422d82b90126568405c9493004e189c0c0896d070e3a1441e883f10864d6c40687d1012e538c708824f03a208c44b98977118e3294aa480c1018a04f424987ad0c7a) (ReplayFast.packedGroup 6 0x33d252fc9dd035e06844898399078a0f542e58b39001e173c03d8a8914da297c13dc27b0de929b62e789dd035e172c0d0891307320f141ea8b39001e586c37b86f50c362854b33865c8933014ca4a820d294a09a424c86f68f830e641e283d52c361bdc37a96970c36195450a87c10605288e84987472129126632a844508860c0c24c965093bb068400787198dee1bd4249861b07fa101c32e42258a7e3be20d0c913001e29fc0dc83c50e3208942f380db041a01ec19b80c913ba11140d042258b9e2904776845b2c3229fc1128492942b1ce439d8a14941329dc28e47199226003c53f83c50b962ce438c81af066e0a4403c896507fa56142258bf30afa187ca4d852692cb197c511471994fe172c0db87190925251e0f382e905ee52e42fe45b38f36314a24cc73f2c223d2a19bc5c9066e18bcb1e429d802e250a048c6650c721262007cb390122121c48983990b9e012c007807b00a6525403a820d243600e4248826904ca0f140dc8375148209fc14e83430e721cec18186c6853b0e640dc95110b92173cb0d8309053a1af434a83030b664f8214eca7f03d703240d0d2ad128d003e59c8091090e122c2e489130732173c00781eb053a06841ea960110020db41b78373078a2824b27847308965444113826b2a4a511c4b241eb891607ac2258a638782012ca8886571dce1a0c55b87390f830b541a141a1801e0d2c14e83d7001e244c048848716720a7424585c90182173c400827f2612112c32695110cae3b9c34184c50b0e59f42d985230372068413481db14c6128c40187c100de1fdc3fa88090fba08a40bc82a9028a3322531c8030b7626763f885d711364d6c46393d719990a76048848b03d744a4225400f81222ce424389130732173c00783d52c020dcc1e0964f1339003e048848b00962ce42e489130b9e07ac35e800f14c60c0c14e4a6387821d8c39c8ab72a510a7637c865d0c3e297c148400f8122012c59c81eb0b9e003c52f834b12260f4413dc8ed0521003e1a586bd0916172437c865d288217c4528861f249e4dc4007952883d702442458b390b92244c2e7850b053a07ac3b0827b1dcd07ae1e88399156e54a439d81eb2845283e3c88e02938b4f7ca0b8264933b2004245829d0aa21314b3e451f8f361e440388de0853b122c2e49371100254a20bacee707323c941ea409192260e642e781752c022914103834b012218e4a8894130cba0ff414e851f0b9e0e64b00834b16720f4417988e1852201bc2bdc31101da049a188d04d2096415481b837f20450c163c28d0e8123173c489839902ea58042e488e100d201ec9ff830503860c441e88e79036e586c2918545012204ec01d89c507ae267425181790fb61f4c2bd82a901e628b40c88b788af72814a5980e70af5281689d915b042a45324e2ca7f133b03245028947043e03948b74947a522085496b48e18b9e244c1cc81752c022ce47e48fb703860f44531892b2c36238435e86f90606096c7a848e18b9e244c1cc96011f922ce47db8a630386586c1e882f311c20ff422548e194d20a4238cc50f0a7e5552248c2371fe10c167db85c92c3200dc22d849100ed0896287853f044907ae11b86c682eb172459c89130732173c0dc81eb08e61af40ba86ed053a147c4018a35033223841fe865711be19bc4e28207128e128c2ea87c10fea1f744ce952f04ae0b447a883d1060a1c644b2813b1df126762e48399044e099c1a5837506121c649c58521027605e407a80eb22a645348aa913b06fe45724a3c9471339271639c8a0e933b081c148494790060e64a9782571ea20eac1e88fc3027614fc79048e18b92197430f861d044e493c1a58a6314da1024033832b2a51147e03d9495088a0154ab9429d94a23f24134865d0a3e2714222953e82eb05d40498913037207ac23988030b761af459c86ad07321be4181825b0ec6131433f829d0946297c3e083fd0ff2112c47080691d9a251c396870507020eac3bc8a8719e919fe1e08882853b07ac35e86f9060613143b1817504b6098448981b908e6200c59c86ad0732081c14e83fd08963b349be894704fe1cb438286fd0cfe0e041e895fa853b098403d829082eb07ac35e86ad122606e423988030b7617241cc8fc90df201a403d830307fa299c18884c5034624e42918545022621844ce886f0a421cb414e84a30f8205d41df83bb19e91f062dd87c0853b16ec51a829c974f1f74af94a358b1e16343c28e02928f17242f5958f081214820bac7f50ff21f7447081750ef205146b947c19f2a4f5c664467f8b764c2429f87f10bae226c51a88dd077e1de20f5c91303722ce40f586390d8e1d943328459271e593c5d3888483d7142ca0f89130b922ce41cc85cf128e1f043b08ead271e16c413081eb13ca096c4f18bb30cfe007a5d9c3c1226212fc507ca6d0a4119fe1a583d10cfd1f064a38093122606e44428a0f0f8128e62c08342928f142ca0f85c912260e6451c8ead271e16c415c89e5128e278c1b783d50cfe522ca3d87289473507c489839904f628e4135836f046e0f5436386b5080e3a5a59ecb3d11092e9e53f9309167e14dc5cec7f11711283e1548a0f16792e263c8879b1a192e0e1fe85208f8322140378b3d0f82283a5bdc77b1c012cfe3c8879b1c252cf62dd879b0f221b2c6864b3ba70a1dbc2d4951889df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3452544c79b17c12a1e3cd8d84950b1e6c6aa45378ce214da53fc785141d29ee76580a32bf129de3c88d8694db1e4465d4a698f22355a531c79117c5297e1c889aa851f05f4147950a94ab022c9a88f2c948b16a45778311011d28ee0d281c2943b16445e345378e165a82275c1b9187111b6050951a82ab056c0aa860887df1d844f8845b0b5206141888407081204dc23642f18a6e3852056c4a30159054e25f942f04fe16a41ce8761030e0f140a9815b15de0c4422d823d070228741f782f109d528d633f8728945b3f1c55280a315ad287e15182af197128762d4952683cb0e940f24985930a591a4eac4bf13a90f662a283d88a170e8c51d401d8c46007212ec07904b9049e0938ade83f7142c0fd49f1830a593a3ccc38d0f31065629d819489bb0f0426e49bd8ec626f23c5c3b913e11e263c4878a865f0cbc625487b8d9221ea0e8c00f03a1282e29690dc92ab180c4aa49f1829641024eec3911f2517ce1ce85f292330ea448c49458e2a1c6c4a2446f8ec2061cb27845b0b92056c73c80db08dd023e047823c87670ebc1d98ae4938b04ec13f498f877e263a4cfc1192d3926762e4899e932b4e3c340868d0b620f8c75685c912bd263e1fe85c926b623740d681ab018204ec9ee88df0d5a55b429047d587f61f5433ec4a30cf925ce1d181d50ee120de1db883692cb3b2c64448378a7e20da236c1d308d9251e38e8717128b1a0c36649138f0a3372485c79b19b11f562e787d5103911be2d88761097e074c188852708de11b2482c0a3158d231608d8d188fab003c3cf87d507f6173c501853f039622ce050888fa71e212e33887cd9dc616343e687d110ca2284238855f0bad1f563c28c888f8359d466e47ad8ede50e20fac1f5008200fc15c476f806e25ca256c5c915de496a248d39527521af424941fba83e2792007c913095a0e64119800f092207ec437962b10c507ee25684911226173c03f839907860f5411986c11eee17e40fd834a89df08cc27746c78e622a4a333c1c5118a5a52256c913092212b4538800f10c5191659b8af7154a136c58344ad9226124400785cf0cce003c3228913092221bc2e7807f07320f140dc84ad07aa218cb0e8695128214f417d82692aa61e145728b37154a2c1c08d81f91ffe464410e91808c8b244c248800f0b9e1914333c1c308e6218a32ccabf166e2bdc4ca8b068c8b173c4898491001e0e642e581b910c61a544a089d5167619142a8865902b62914a20851909161bc232cc9130732586a322c399078a0f540dc807f0696056c52287c114c61be2256d4b509590ca610385c90c5e0bd419485208a7b23b417c876e8a3f1e1405644ad9cf2552c5424491801e0dde3cd878516910c463b295ae853b51b4278411786ee1962056cb4909422cba007c00f015a242c489800f16720e641e18997015a08cc08b81fb0696223c489800f0cce02b20fdc3c304663bac0ba82dd1209045e4418f51069502b6489800f132e08cc1cc85cf015a045c0e181e5833a02cc50f4117949a003a056c913001e045c06e80df01ae2ce42e780ad00b906864a28e3e815b070c4cb83c304661d842d88ead033e1eb40e180ad0bd63bcc169834a822f244c007884b282a19145268b39078608cc1cc85cf03860174080c761271e16c414e400f9226003c29e851f02021a5c77386f90cae27c408b84c514aa11140c383c5156e3e4208bc00f0202173c53d800f2c3a244c080806f0b9e0e649d296010a3e1a5c22a8ff30a7e1be432b89f1098a0ff42e4853d2d2e195437a8ee7030e0f1455b8a630a42586cb088947249e4e4c148811301260c440bd82a90fb628b43e981910f0a2dfa080c53d0202003c28f89130b9e0ff41ae84550b92014c1cc9575292a08340dc847909220682080c00f2c3a2e24154851f081e14f448984f50b9e0d741fe804b089215140378b3f209e569c81b904d095a07ec0f2885310ae4e0c3eb8101038606746af886f14390406827840f034a0f140d7900f029e040408b8609200202c40208fd9209622cc811451f8a7a01ec007961d0a3e1a5ca3c86bd0df2012c32e861f052212a4a5e451f801e01ec28f453d801e3ed403d800f0a7a1a5c2e785c908aa51e435e872b0df21974317861f1fe60a442a885d518ae16068ac80eb20a114f6007851fac3a2e2415484550b92173c28f8e3f1c7a38942a8853f20a11266104928b131d06862b681a084f71e446c141a18d8e1904505405d8f361e143c88e2a801f0684007827b1226017443782070b9e06840e18499018214f42398803146a29b425185bb0a7e267229eca7f167a4e3c2d88ead05fe0a4224cc00f0e32003c53f8b3d271e3ab434d87170d9909ee03d957527b9017613d81a11672003c2e483fd00ba4f74ac286f70dea02349a88bf32cd2486c54e857d0cae014c02d927f0a4e0a442c084a314d9017613d85cf0342070c489839914fe2cf49c78ead0d36126490d84e124fe271402e805b145e09fc5764499801e4f7413dc5cf0342244c00783990b92126413d921b0dee1bd430d95250cba271431e863b00b654a213dd21b00f629a432f8a9d04f61f545174499801e1c6403d8a69092618bc4b2427b910a28d43be853d1739068659c8913001e0e642e583c507aa06844ee81af14be1f0443794b5093229b4251827a94db01bc3c28d732b4e) (ReplayFast.packedGroup 6 0x380c1ce959701c606e44a28bc71bde0e44aca96ac81c700843c280270f22380c1ce95970ec22cbc59c853f001e05241e185cf038630e4756938f0b7619c4340868d05e2175c1fb80e3052a0dd411242f1ab2e2ce41e1889b113a4d6c40693d71ae621bc14a8d3b04560bc2071c0e306950bc61c582b303ba0932013c0270946147c5368026819f128c4314027804e033c4fe402789d6003c06781a5030e0ddc02e815301420bc43c2879b004d0bc61ce8aef0b521164a5b857912ad009e2c68a9d1c2a0bc401340cf819e173c0e5800f0ffe207441b853f1165033e27580211cfe04eca6c86c101be003c36483cb034a09c42e781b921a602ec1b383d50f0a28b429f8b89128a154489090ad0bca22ec3e480cf00f63fea5c4c53f147a298c43194bd1d9645ccb324b61a9b22612536c4a309d60084a6c966294cf0e2c163811d2bc125160c385a9062225148f8495f9d9e2b0a43dc2b30ad513ae275800f0b9e200c0e1938f0ce221ec4af8a358f0a2afa43dc78517e113ae2e784eb039120de3c2879f19111e562e7939d10f513ae3ca8021146a003c27584a30b1a1e1441b8a8689d7054c02e8761094653e40c2938f1d5a19c431086a5047613743c284eb1509054e3c281528f2b28d40108b390b9e299c0e1938f0ce21e544afc0a1094614fc3e64225878616ec09b894512be1cec1a187f502761f7411247958b9e070c9c786810d1a0e74acb87610786128c2dd800f0b1a1e1429f85d711364d6c9eb8c79068a0a5463783750f2a257c6544a67946a003c51e84a30b76163477187d1114214fc2eb4a3d8f0a29b251ac5cf03920ddc0108a350042173c431839d0386565c2d8938f1d5a1a0438596630462038409b8249098a28f40ea834a947b003c4c485bb10de1e1457b8b370b921b041fe93dd023a148406094b10276338440f4a358b1a0f0c2dd800f0b9e218c3b0839d00fe070cacb938f1d5a1a34340870b13121e1429f85d7113622749ad882127ae2c1c437829515ee0dd4a58895f023a2cda507c1dd019126263c28ad692cb0f1ca02495f87861f8c4a286bf0e760d0c14b813b19d5251643e87e304020d2a490ca8b01462a9a483ca9301422d82118c6bf0461080e1018296915b01e4277488f9b563e746ca484f8f0a1e7c60f484b92ca2eba2d9c7850b651ebe3c28a888cb31e145f146458b1a2a1c1db89068bab0e74acb83c30466250434a881b07e31a541f845d19d9e3b2c6374537868a515a010c0210ba2163429b45d18f0a33d229bc0210faa0c04007878515ca14fc62f84a3014214dc4478b7e8a6f0284251839d1d9604fc3f587d319fa21a444e85a90bae4e142af926089d702841598ee326ae15aa182c79b06090c063c887851a210086010858d0faa13ac18081b90ba6154c3c286cb187113ae2c68785165d0fde3c28932860316342c8829b8f0a2f1a0a4c785194504fe251809f004f046c4c481910abe15743f587e910d221e4238853709b100863c2802116f21e140078021194608b459782a3141e1f5429f8027130a17442548149178e06140dc85b1271e3ab427589950ce21a349a48d3b095a1fcc3fa838b08b620343ee813f04a237bc078811d02f5052651e809d2a160e444ee87e50fd61fa433887d1102221e4a5b96a1049616a4533870b1bde25c406084d92bca03dc2b184bd1d7a00ac035808381061ebc4274027845a0a8c3f88c3903722f1ca8589dd0fd21f4c3388879113a52dcb5085d70b521c2c2ae8def12e21362010c1490faa1e145078027001e02b450f815300420c0454481b90b65008611680210b660f14788839113ba597c33880c10a7e52dcaf785a902765ab470a41538f3632e20a4c377004f1f543c28a0f1712009c05084a302924e3c29f884a82931f543c2802717120a8c00780bb0142128c87840278faa1e145078b89073a003c4af849b130a17442ea8027154a06142d881b9271e3ab44ca86810d1a12b422d823d027e28d432c413f84fe22b44a2402787fa1724490822d073a1d8427a817d031a028c765839101761f943f587e926b24d6c43c8bd5157e061c1e28153166e046c14d8bd9160e19141da96ad0276052409f81b70182036c06a8a550f4a3c0c1c08027058a1eac1b0885307ee3a1a5ecc1870b9239e452a896907022bdc1628f0682a715140a94bd587fa0eec0d681ab018204ec2498a6713c626724afc7d50f0a283c5c48bd5154a06e455f83bb271e1a3433887d503725a1455f8ead0b6206141ce87610a7e175c790889b113a04ec0a2935b10ca21dc58381ad0182257c15c8093119a11c426e84530959257e2e48ead0e164e3c34686810ce216c40c28761001e044c4a28b371f3a3b5c59184b907fa257c2c3899d2a320cd25eac0a31d961fac3f487d310d221e444e853f0bae157c2ae84710ce252dcb5085a90e162cdc08d8ed69713003c56b84a30a7e1fc45f881b9017628b415490f0941f1e145c48a0e90f732ec43d8cb897131f543c28b89001e218c536880317aa06e45314bd58142128c76587eb17671f44a8e4b898f0a003c5c44b9d9c923b2c65d4b8990c60c045364b798f36380259fc1451ef52cf61ce887d14e216a469d8ca30ee20464767870b15db1fa456fc82329612ade4378d72953b2f840dc8c52920f16ec48384a11aaa361408c9406920f16ec7908907028a)) (q (ReplayFast.packedGroup 6 0x265c333819f002e06fc17686c305e20b640069625149116362a385608abf0e9c3ba88d310351556aa6881a8a7b4c6499d842d2119142e11983c712c5140e06f89ae89d74adc95c846721d90a361468ece87f715543dc42a18296051c604429b81c62e1408e8bbc81c7046408d8d32817f02fc04080e2819f027412840bf810202fc28180810f0a02fc067858f1c0624cc1d480211bee14b42aa85891872051c14d8d730a1634ec2e9938507c6328c7318a0e85370edc3998e74819f020405f850301020fec3c2808118720a6c0108df7019e34ec43e82a0819f1e14040829b017e2cbc0108df71872051c2d883e319460ea43b8870b0a5a16dc1c581dd1df213ac3ed898510ee1dfc067450383720fea14dc08114fd033eb258dee817f033c040850307f614b404080210b9e29fc14d887d0a961e144b8886f0e8235cc0a58733017d05960378a5e817f48548e28165017d140e06780810a05147e33888e88a0714b414d87851a762cbca96811909472e9c3f444a195f6027463942a19bde23f455b40cf8042020445c40ad870e0ebc15040818f3e020406789fc810302b40dc8021019e14f4040858d070a054c3d785b71d961f4c44e85d709460dda040c021019e12843cd853d03a216dc2c683770946175c44d889d0fa621dc3d78ecf0102129c43e89d6894f1e1454244a1819e0172056c0cf0942129c3c280ad0042017409e938f1d5a1884352853d0b7216342eb889b26b616cc72e8ed107560eec06085e90609129e067805d0942008429e85b90b1a04f425384a30a3d129e4fe85030bae226c9ad85b30ec2397476893d70776030454384a70609140e2d98147077e3c82250c0cf0b660084067853d0a0627f4010805d09420e1429e878517c2051c2af8a870c8a23f443e8e148abf21bc542952d051b0464146453d8a5a0e12281c5b9070a16cc2c681470bae3c8444e8351077e1f4c5448e3106ed126e1ca867b045a29ea22fc92f03450a660a581471809093e14f95f0844b052c39a8502827f1b0449a40cf85320084067813f044a06e441b853f271e19c42e7881d094602843e64225804216e414c813f0f0a117c4278299106e00844ac853f019e04fc9c786811d5a173c1128d2310fa07542a5824f0936365432a83ff088d093e0a38ead0e164e3c338858d0bae3c8444e83bb10ca21dc66e8231111d08962c6824f1b5604744a295610449093e756870b0b1a14f424d824f1b2914f61c5814703ba13aa22fc0210b72033c2c6813d0a5a117c29e887d027a28d459b88fd10de2c1a22fc021027a14b42dc858d08be14f625185d71142227c3e887dd1165117e01080cf271e1a340fa813d0a5a16e4756870b0b1a173c51a898915ee05fc0a3838b03ba13acb31877f0a962cdc92e8efb023a117cb5844eb8bae3c8444e83592805093e9c786810d1a093c756413f80420a64067858d0f0a04fc2db852d09d6212c3e9889d0cfa175a275c52d0b6e0084067858d0b9e28b405d855f10fa152c7498e8f0a7a14b42db858d09d61f943f487d310f222742eb84a3136a2cda2afc5b70a5a16342af853d96e614f4552455f8a5a16dc2c685d10fd21f4c43c889d0bae128cb318af7128a1dfc59b413f8b1a25646578bd701463b2c29f83dd0fd61f4c251813f10d2227470585d70b52157c93094b68eff0e742d494b70ee21a34340824f8e2a093c09b40cf8b9e28f43ff83f70a5a21342db81b9019d196632c877f14c5033e2c688bb019e298a45dc58d0efe1964067cecb0fa6227406785d6909b28f41fb85b90a5a1634431853d894602842eb8bb31141135e1b383d487ef1e4442643f187ca46ba1abc7132c9503661e483a5030e08cc06c4299853207441ab83e30b5214fc4a0870b0d2a4e3c1f88785175e36ac25d811b1d12282c691849b07ae36521f8c0210b9e0d5c1f185a90a9614fc4a0870b0d2a4e3c1d38187078a58043c283f710de0fc429e823304d21264aa9903e87ef16341fb84a315ee2cdc47b8aa487ef16dc2eb889d0fa622ec58783f714c10d5e2c680210b9e1ffc4368863037216dc29684a30bae226c44e88290fa61e14531835710de135a14cc2990d2a4e3ca7c4299804216e42c685cf0ffe200c3c8884d0a5a0a643c88803109a051c2968a6c91a31e145344299878608cc360829910c6030425188d10bad29b62c683010776033c7904a29873e25a2285c2cd0256142c78f4a1d95363b2c56649958296051c556408182fa12ecab58191023602024a2c7112c9522ee57b952d15491ec65638ecb1529036606c88830d220c0c16e955c89df1ec409a40d984660f241d2818526da099c77380a709de0e0414980d9145122ce771806f17e21f560a381788f93052c77c44eb9d962e740c8887d1951135e71891e506a20d4c8ec8d8686af479453a408189ae0d5c04043f7823a282a178d415004627341008942844b14b4b0941498e66304a013c14b028e1cbc60940218faa008401380e38f0a2de2010c78502920e6c0718021004e003c4c28b2f19461b041fe93dd17e603743c88e0312723ab44ca806f0566461c3fd8d3a8293038c010878516c2009c3c28a1d178e14fc61c85bb02921e446b98e03076e051459e89711ef5052601080270f2221bc7018d3b0baa2cf47678119194637bc3f4871115bd038e0108027001e05243c2853f0f22) (q (ReplayFast.packedGroup 6 0x102a2c5c39d2b2d142e0c4850a8b03061c4e74305860a32fa14ac3c7052915c652381328a4f1724293454f871218aa19bce7f066d14c61938a148203061408043358ade0cd228cc1890d65144e0c38570802f1d8c00b44a9920e2e5a123c4a92702091c86f44a9a4fa1d4496f44a183ba0acc755446d8c421c9221ec4550959102e1df83bb19b90fde47381fb11bd0bf65168b2e82931cbc0a442878b624e3c340897284f711b45a98be884df1b04ac241d585fa09ba090ca1d164902063d88b0a8043027c250400f8b22020401082db001e173c05f94570242070a040c0bf0a7e0204a7385cf0ffe09ec04094e710de12a40ea886284f70204a738021100507c6100898683ab0514925891a810302fc29f80210b9e075404088850f1221bc13d814512361fd43ee817900e61df2040c3a30b5a1dc40ea85cf10fa154421e802105b6003c0e481c307860f54437818d050e01ec32f81f105f60fdc09e8163010222e4909821f23b90fde2d6876106ee0fdc1c2427b8f3609ea11dc3912bf25a3a0eac1d50b9e00840e182870b5e072443782db001e0f0c1cb85131d9a24e4270955b002608ec205897300b9144e1cb85af0b9e01743b986870a2625cc2a594688a2716bc1cb8773087a1a1c4b9840308964fbc1ae445787225ab221ec5ed0bde14c21fbc5c908aa27d21e5c41d266d0e1662b85812aa9048611981e480430b6c00785cf004204841c2887d0ffe06e429680bf10c621bc32c8743095228f421e87c8870b02fc16d800f0242173c3a194e70ffe06e41c242038d7e080a090c12113f909d60c3930083671cbc4b1412180ba02fc16d800f1cfe0e5c0c387610b5a1dc401084f510fa06ccaf54021824209d41fb82db001e09d49e38020870b218c51e865907b214fc0b24275817e0e1402e82db001e037c2d687610b960b6c00783cb030e09d4af7443da2e6545a13ac4550a250536504851882430b6c00785cf012e00840e583cb02420a1c2fa84570879022e0a69620801f1644437800f060a022c2c8854f077639743fa87dd028e14b413a8ef910c509d6045800f09ea058c18285910a9e051c29685cf10fa152c4c480bf04ea0ddc15191ec8a9f200c05f969b0b6502060a5879b1325003e040800f0a9e0fde4c483f68a9f0e14007c00f0f4112a63c28a7687b31e443ca41d590fa0172007c081060a022c0ea80212d36003c18283bb0b76153c1ec8a3d10c652f415180c70951153e010969b10c60084b4d854f0b1e162c3cac7851c2d153e2dd93490fee206400780c700420eec51e853f050a1fc4356835d29790a16151942683ab003c01083bb0b7607542a79349018e1e543fb822d0546206414286ad06ba1df4254c4a9121d075601085cf038616bc1dd85bb04ea0ddca5b8ead05464d24063868703aa1fdc40c94270d5a115420395828f43020404585b300425a6c045880281031e8404089a10f421e7c6cc49a180421e863d089fc922708b414f946e8fe312a43f847a1a9ce280a182c7a1060a1e443cd8cc3131233023d0c3050f3e32f2182c7a113ae0c12485c9a11c951e8648580bf29ce1e7c3d0408b8116244c182490b8f3e242a489c08b1226275e05f969b0601244e045879f122526de2fc92488117022c253808b0f3e23444c489b58f0a348a4d7c70d170d2626b4d80be92c31734317892b033524ee397893a928b1ccc583408b811616441cb80bf128a502c0dc87ae928b06e432c4591928a280a29ac7331b0d09d61d1961d2816054a045c0bf0f0a022c1d1961d0ee6502c338837702a6287c13a408b90c6173c4b081d10a6a017451e82a32a2e1fac3e8809d030e173c3ff83c5072e164425494bd1f6a0d741fe80c10116262407b4591aa2e1fac3e8809d0b22228c07f80c100e23ed4a5e496188aa26bc51e822d2a2e0a8c4ee87e90fba19c42968ff30f22258470b49af80ba14b427a86970b9e1ffca7f886f0932152c53b82a903f24a4a1ecc3d904fd263e0498ef093133d4403489f90d05261635e8455137a25c60eb8ff292c724a43998c7892b337dc3998d72824b0544092494593fa0e8ca0580be926700dca124277aa2a02fa13ac22d13b909ce0bf814504e6069c13b827528ed04e616383b52c8604e23dec2c7076a1ef248ec9310995234e469878d923a1e3429e491d884a10c4219907491ef4234a60841f20fd234eb48908a80c7018c0b0429d91ce0a7245dcbed03ba2ffa45cd19b123a45d40b79000916757745d448a18686187450a489f801204ba44ec69b0e3626da2afc5a90abd226e08d85972ac908962de82248437086c3ad4797877e1cbc3cb433986ca0ce2447c39114f50fee08c817707f60a32435c5792a1d0a961c882a487f70fec3ec484f8e22047c57692e0906b4f5c1ed94070fe61d2c41a484d8e9e491a425c1451f15031629980c4906f0054004954e906b20843cc45138b0e144c395428b87020a2c1a145318d3214c240dc52b2d5907d61d485b110d607d23e6c7871aa1184e1c695e283ef07dc94186128a5312ec2948e828f731d7c39784bb106a1de239ac54324f11a9631c81168cfb281c24a456b856649642b546458e1a1daa2f4c5c1131d174639d85d08baf1c5c12445d384924e122e8c5a312e516e616383b92b9516de05195cf1d950bc6ae587e485b309e47578621073a168c3b083c30466) (ReplayFast.packedGroup 6 0x245e157891697a34f3ca204bc98852105c9554af389161bda534c3652afd12de21484b683e30f1c39d81f082cb14ec0b2490f80e20e447fc46bb94d213b4600890f037a347a276caf309da3552007c00f0d7522ce00788b28f6f003c3db49fb801e27ea5e0c00f1ea52ef60078fc4942f003c50b44b7801e12da5dac00f19ed2ece0078f449753003c94a4ba5801e57325cfc00f27d1155e0078556973b003c9c44b9b801e35da535c00f14d52c060078b0095c3003c5704b97801e31725c9c00f17ed2e360078d089683003c5a04b8b801e37ea5c4c00f17b52c460078b109653003c59447a3801e1e8a25ac00f09692e160078cca96fb003c5cd4b79801e344a5bac00f1add2db60078d6496c3003c6ae4b59801e35fa5a9c00f1b012cc60078b3096a3003c6f44b45801e30ea5a1c00f1ae92cf60078da4964f003c7074b1d801e32aa587c00f1ba92bfe0078c4295e3003c5e84adf801e3872568c00f184d2ae60078b58956f003c6194aad801e303254fc00f17fd2a760078c189537003c55c4a93801e36da544c00f1b352a1e0078d8e950b003c6354a7f801e34da53dc00f15e129de0078d3c94eb003c6a24a6d801e3472534c00f1a99298e0078d4e94c3003c6a84a5f801e2b42524c00f18ed291e0078cb2948b003c5f64a43801e327251ec00f190528d60078b6c943f003c5d44a1d801e2f7250cc00f176928560078bc0941f003c5c54a0b801e2f22504c00f153d12be00784ae9407003c5a149fd801e33ba4fcc00f16f927d60078cd693e3003c6fc49dd801e31324ebc00f1bb9273e0078db8936b003c62749a1801e389a4c9c00f1bf9263e0078e289313003c5a24963801e342a4b0c00f196925260078dde928b003c6e2491b801e2c72489c00f1a55241e0078ce28fab003c64844ed801e241c5c68d4d1226046c69f88391a5a1504007891309da1fd43ee8907171a046c69f8d4d107234b4038891b0faa351a48dc00f0f4e3532276c00f1a9a241c5c6811b1a7e167c08980a51a8e150c25f84ec9227241c5c6891b0fca1fa49ad87dd122634fc49ac53b2be5246e28893431aa634e4b0e8c6d112b0e4444a4913801e353405287a71a8d241e0078d4d120e243e3c38d54920f06fc68f414d829a1af4a3148ff91fe264c3c18b9e91ff2e7c3fa88ff001e2e6c0de8b9f15262d441df85c114ca06b4ab78b7491ff1e1c5c9422191fe087c1108e3e91ff395c10e8f4881c7038c5e38ba30f022f12469c52b1355173e3c9878717c516b62e785ac91a3037c0e048c5810a58620e8c6710d2207140e848bb8a762cfa3fcc7f90b8254d2456c5bf028e14ac7bd48858b36027c79f48638c3640aa23dc7630eca02f21b1c36308f5202602c840c90071214282411fa506047a2c8c59117fa1c3460145918e1e2bfa29ec8d30b22200c29e84292641200e21a96608fe3412495c80f121d91f7e07591508f9b003c45d47b5801e320c1598b108f5f003c6c7879f801e1e1c6ef4773950603b407a8ff68cc716c404cc00f013117d63a993468b9f1e4c3c7877b1b7916b62d687830f0e36ea2d6cdbf0f3a38aa2c7c5c50b0d15ae075902481330f8c04c453f801e290a296c02f1039149600787cc805f003c01744a78e5e2512102c00f040910f6007877b16890f66007809886ef1bfc26542e5801e49aa055c1dd15ad00967738187078e08cc1cc937b070202c405582d30bea2c9c01242e185c2220a13bc3a5030a09da0e8c233078e220c16e81d084ef3e3436081d184660f1c4419373040222b4181826682a7047408c8bce817f27c409e405d84660e649bd96951431003e007805d017e1e7c4da40bf801e02fc02e84a6817f262400788d100bb07442e7858f05b6074402e80bf2c3a09dc3d781f5030a0e742d6877102a61dcc34c837700de0acc0ee90230ede01d4029843d000509de0e8805d073a02fc13b83768497077443d824b0ce20d7c17296a084ef07443b9961d0ce2054c04e856b2a2d07460e882770a5909b69ed8c7c849f02844b74229813a25ba0e8c52503a228f413683d910c6093c15981dd0a7e047403795f30fbe2024114864d24ed149613683d909761494431811d2be61f6c43b894884db09b42e780bf049e4f1c0e4426d8a5a093c331826d017d198e431852d0736093c1e183d505b628f405f86c108aa1bdc33189ad2a5e0d2c49a806f03ba0acc76690228efb01ec845452d817e093c2e793c70385093e12780bf0b9e57643ff424f849e02fa180c77d11fd093eb4d852d049e0c02296d3a50a59093e29681b90a5a1ed42d7969b147a200c1c582a3045a07747ca87f3101a093c4c7824c8cb359e4a49452dad361ed432c838d060254b43f588110a5a074451e82a3045a02743e0c1dd049514b6a9687e90fba046429695f28f6b02fc43185cf2a2a1ec6b4d81ca8f4301540b044a9804212a23cdc6f50c361bda3cad1490df11e4632a86f88f1b1e1446247898e5e1ccc6b04785823204745d2477d8e5e1ccc5cf411f823e1c447d14751a7c20b5a3a1c3c722851c961e394a28aab0dd42aa45b7872216da35fc37b148904061d281008aef59cc3e043358aee0cd2289c5cd0a251ace25287b48d0f0ed4489462b8b2e567a2f7c68f0c4916ee9e389608b6716f4a6745918a461e321abc59506ad05561e481548b1f27f4af6440b8762)))) (q (q (ReplayFast.packedGroup 6 0x12060e5819704fa0e3471887e910461f742cd820f0b961204296cb59131e1e641dc81190f6e3f4439889d7138a2292240c38d1c621fa44118a71149625042b6870b2ba21e645a1888b1f162db409d8b8284fb57d41078a1f17120e7413e86951282580459d961b07af4d841e281871cf2056c06d86f90aaa082c450427d873a11740cb820f0a3a02ec050830f12dd065e0cb843d1405065e40e820f14f60f5c5048119071a0e745d9969b1652166c13e8a710b52297c3b880a30e162bb40cb427d87ae2824b4d8b290b3626243af820f14f604641c68133166214ec38883f129b20ff457083bd0ad2238c464887f137e12e42ae848116022ef416387990ef2159440f882904f9120629d85cb02b614844d5872d00d23a943ad43f1966214ecb4d8b29123615441f843d783722072152c75f0eba263a107c02f0a5a2624107877b14065a6c15a420f931214b4594820f054a2c04526820715c207e43c189a10ef6280c43e83d71662246c4808551254d0ad63c189a0854b0e5c0dc83452c01083e594852d078a0a941a296551cf2056c240894b01b6083a152c52d0372282452f8ecb0fca20a440a8b01054a268415a868716022c465de843a8d0f0f1409d85e701821a1a15acb0116222b82152c52d0372282476587eb10220a94570898916020ee429681b914123b2c3f28829072205f43af95cb06be0ad44d08b11977a3d8215ac679056a223a153cba916220a9c5704b498f3a2682506c69914192d1e0178a6c85e305f416382f11d9d2d063c18c1e967f0ebc4e849f191ee106c84b48f7886e0f2c218841921050f2e21a8433079510de47b94c1086e108499746fb86120b341a644f789ee4bd235bd2a1042a4c12211c9f108461bec35b4409881210042a64b33a00a4024213900a963f4bbc97d846722092c4e282942a96070a840a28c3093e3108c4f884290822420a4f8d075083a4c3a4cfcb1313e22c0c6ce899f1c0206f443e8c35037e37ac1df85c1178614ec08d8b3f10de35c2589cb7b1bfd267e5818d9d13e2267c09d81bd186a051c0a28df31ae2170c1e08b7b1bfe168c13c94b70c422c4c2a189530e520b644ea86fd0e0214843178342962727c45818d9d133e06f461a81471be62dec3d48dfe933f1aec7008b031b3a27c40de81bf186a26845e183bf0b82329408c838d133e1fcc3fa8dff0fa620843ee85a304f252dcab5818f0e1637ac04e87990e2a327c6b889431fa23e246e38df308061cec4cc4b038f0e38024adc38912b52bfe3c38c5295771e1c5f04aa18d7604745e541399eda04e24d0cb410a362aec0de89a08a37146c5af8b46951b12fc26381348a37146c4d0ca8d1625146e57f8b411692170428d83dd028e1cbc29981bf07f62a8228dcb4113422bfc5a0851b0f4e2cca28dc119071a2d042e182790b4652dc310839d05b613349708f8b0a121ca4a8c87e90276038426287dd0a36151c6768b1e95ff2d0435d8b490b820efc5468b1315fe2c0c5af8b4704f21c7c5a68b331542046c45d4b5f8ef62d225a6cb41151a06fc5894aff951a2c4c43786ba951b1e1c5a44a358b463dc24d0c1bf154124ee49d87891b65266e3ce87831b2910e608d843890cb0e247c54833805e297a3a2cc97014a323a2f9c1190946144228ec5f30a3a2d340de8a348a3b2dcc3a28b630a3a1e0c5b748178b820efc0d5c81703551d163a2879d16dd1d1628e85f396c61e1c5b9451d834a147451a87a70e8a17ca28eca8d169a2dac0a38a350a66070428e883916e62d9405287f50fba599228ecb6b146a14745b4879716e517ce2f98b5f146a2da413c8eaf2d36168c3858b730ce22d9c3cb8b6b151a29943f9886510ee230c2a38b65093e3e723a2c74516e620cc3bd8b70906728d43d38b6916ce170c2d18a8d0bba151c5b2807107ca127c838830b24ed1d16b4d85f396e21dec5b9451d837a2d3228cc519196e1dec65c45198f061e3c65d44e3872250dc128437b8232581c5ea4371894a341a0fdc4550b8a07ea1b4c505099507ee46581fb0929093e2f69592849b40448fd817122ed062e516809d178d00160c480050c05004e0a3814b181d0016004800503160dec1b481c50ce2266a005c39b0b624e14340800b0572021c126400b873616c49c286810ec20f4428c824d047a002c0098134849b0f441cd85b10ee24e143108185002e1ca4009c39b0b624e14340969b0ce21dc40fa8761037206144ab834b078206fc126801324361d142708f2d0572508c2f9832309d2138c18f958b207e149c1b8424d8ec2061454d8a7b14be2b844c4817f077e07741c5829f045a1d7c126949110160b149ad83811cba1afc09e4013869606fc0fa81b900de004c1278b9710660c12127c2a920463fd406387cc802706fcb4d85b10ec206e41cd81850ede24e403d8bdd29ee080c0b3801300b2195415482b9047a2814a299423018e26a428e853315fd080e3b7802f1d9a059c15c813503ea0e6c2d8893909c20f649c287710d0204dc1018b97060a093c4fe47fb805e16c40dc89b514c226843fd876f09c22f7404c81f512c2077489d80c712c656641ec49a1857e0aa415989a112c617544b047fb80de16c404c87fa97bb1dbc42847fb94c207d43fd896097b706e454d8b0114f626242e083db977a0f6a269d00109a6412a5ecc18d03952f56163811905bd) (q (ReplayFast.packedGroup 6 0x38e0aa8493035e518c2a381bd0642124c0d780d506d62fcc0c385cb091e15f4293815513e611bc0de81bb26a2518c2a380e30e761ce405e879b0555038e33080e3073e1aa437a85ac81c704cc1a480e3064111be0aa85cb0a86135493c43e38d760464550437d859620c206ac4d501a90cd65d7877b17590bc6551877b1549035606a837d02aa27cc2e58187037a179c0dd8bf3091e518c2be852705e218ec19a85ad0dea1e9c2a3867106420cdc1ebc7930f0e385c5a58e0311162f8a19bc337175a2c546cf888b1b510cde3bd962d1b564ff45d743218622364c3bd8d9486231e4c3c38de485e31bdc1be8bf3030e172c247857d0a4e0554a31854726a205540de807b066e399c1a6834f0ba216b2167c9a10f3a1e0c58b41d98daa1b948e340d5acd203540c3838102aa172c0de81d90bb6124c24781af0afa149c38282cf06420bc2167c187070205540ec8493035e176c2e5848f0afa149c38285430a8e06ec0de80d5059e25a4178c73f0c760bbe37b85ac859f05544f982ce85db2bdc3bd8af4859f04cc10782cf00e2038c03d9060859f1aac09989e90c0246a2071c49f01c6468c20891a0841f1aac099840527f646a20ecc493035e518a0ead2ed25e2105c83040d5830e0e041078f5112d205542d185cb03aa124c247935101aa036c0d7857d1392518c2938a352b02151caea81d905da23ba155c49f0956267a0eac155037627cc05d818707020b3c2d185cb0bba124c51a85470bfa0754177807b0085083e0aa85a3030e0e042e5820f091e1dc49c28017002109563b89385002e259a107c5cb02aa042c2d195190ee1042e2a18999021649e20cbc3a52c6d05663bb907c82ab05640c383d715de116c0aa83ef08de0ea43b085ab06220bc40cb820f0b960f6475683e312ae1c5438d86bd0d9a036c06f8a55036a074c1c082b92cde43820acc1550372065c10783d907ae09540ac834f095905660ac94d907fa05542d88761030e06bc28393dd08b60aac3b7844b01224e3a256c19702aa06e41ec825529b212b41539590895b12b40aa83d70ede1382256c15504aa0ff41eb85b1075226744f193dc82b305542d883a90ac21dbc49c84e102b255ca12ac15507ae16c40cb81b907b2083c2e581870aa224043d78ead271e01c4a8c85090d1a246425682552932056c3d6834920c50f5e0aa81b90ffd0bc622a81550372065c1ec8e990ffd05560cb820f02aa0bc473c815b0182138c296827f0b6e0f5c1ec45b7872a16dc4fd8a7f00e238c404f849f111916de9e987e90fba16dc2dcc77b129116de08c8fd08a5b0554107817302aa1dec178815509c6046410781332caa065c3b387b70d56467c154896289c7138c0aa42f182aa138c17881550a5a15a69e985658fd2208c38787988a5b05543bd8b5289c71dec50e4481aa4a1be2230c68f13d6075a1ebc4550b96061c4de89850336101c4b843bd8ef62582178c20f02aa05ce3bd8a6082ab065c0aa8b8902e60ef450a415582e6065c10782f1039605545c58a7f07b20f5c5388b7509b62d420aac2f1149a11840cb820f0b96061cb0e8a6302320f64a3c86970b7626144e1813302aa2e7c8c8446185e2293422a82f1047e065c10785cb030e58745318b8d02320e341578b9d1dce38943db86ab02662c9c29d856523810bc60b9819705e2027423042f182e6065c1788461948e290c1dec7b107b10c3e08d8a7685e3065c17883d9032e083c9e387b114c62e3415193c7072204640c787eb1022072cb4d8b8d045a1f02178c39102fa05cc0cb820f171629fc08c818f0fca1fac3f4881110460bc412581ca85e3264c3af820f14fe065c15189fd2caa16e45ba4173832e05cc1ec42cb813e028428e42c986ea0b4c133826b007e17f20b9c197041e05cc5078a6314c2078c9b083d7060a0ef41408a6d07124fcc15687e685030e9cb0d41e3841e283c0cb8a850722078c5bc96551cf20c1406082a30501078e1078a0f032e2a1476587d3107e29841dc81e31d0a29b20f1c39d078a083c53083b9141e11740cb8a851d961f94414839101761d7c3b0809f02fa061c0f184cf058a0e0416487311ec10b265428a0f060a1afc15181331eaa29da0f1c22b045a434c1824173832e083c13e838d1c62166c3f487dd104612040f1852d08ba065c05d838d1c621fa43ee87eb0fa2166c04f82c921e204640cb838d059639fc06f94d9027605cc03880e912922db473483b905e10b2e0cb81cb078a0b2c09d8a4102e601a47e442cb832e083c2f380c101f201c4187827f2bad0b260cb838d1c621fa43ee81190b96127c16582c901ea05cc0bd813b0a460c3c0a6c3fd02990c3e3ea82a3120d0b2e73f81cb2c1e162a164c197071a38c43f487dd0232072c1e282c9018203ac2f3813b02e50b263b0845d032e02ec04f820f030e0f141ce90b5214e04cc40084bf0b521afc753852683c711740cb8481017609f41c6820f2caa39e40e580c103c60e741878281051f0aa41148b96850301bc44241e3871a38c43f288150fd6166c04f811914d62e34152898f148e0ef4151822d09c60a1444288a3051e16dc14086730c6601ac23082cb05921e940f14481832e09f41c68e310fd21f7408c820f0902056c1eb8fd113ae09fc59381330f6e1aac29d91c1233e159607a89aa87af072c1cc820f0d2a2504b008b3b07ad) (ReplayFast.packedGroup 6 0x3da09cc2a913f10086010881d02ea008410d826b05d60bf42d8809904fa2d1c16d8a9d147a0d2409c89f501be454209ccb61139e1cc416d83490ebe055404b8741029604e213ec2a503920a0413e42fd8042072a175c1750042072c3318224854b00bc292428182aa025c10283ac84d700840e48155005e09ac07682050e820d2497f426b805e09aa13ec78716a509ae102874106924b12112c2bd0f6905f616582fd148505d60108a930f0e263a07bc225105e54e2010c21b00422d644ee8a030bfa14fc53182c703722e241c6811902fa263c15283b901ee2e340ba836126b2063c9a18093013a2e2c4ff8a4682eb17f429f8a63140603dcae08b8c81ef263c1dc82a5058e06e45c4838d023217f407b8a47073205d4115826b031e1f94414878b02aa1eea135ca470126027c1358b9d171505d61c682c7054a263c1dc80f7148e05f41b087bd26b2076c0c793430126525c5c540f782fa027411693a68043086c2fe802110fa00bc5988b01153606e45048989023603dc41981690fca2204112815507b903de1e281b9030e00bc580887d073a250434a95810baa05d4b008717177a2b8411b82fb017a12641f8865503f21bc43209194804317f410d802108e62504525870b0b1203dc1408ab9153e09069bc879881ef17f401084731496162453889410e165a6c10d82eb155a2dd45bc8b7d1686091408c87e910f24d9c0aa8b9a8043086c01081e301ee2ab40dc8b7c83c729140dc851c81ef086c01081f70bfa0bacb4d81e301ed07de54f81b9141d078e17e80a103722ada07bc0210bfa086c175969b01ee06e405d81e3045608b486989f883c706e41c582c703c619c4b5094b70e1616a4099800f1cd60b8c73781f7103d078e43d969b03722854405882903c507de26783b91439078e0dc827d143a1e2c57840f7871617f4175969b073a1d8455c8185271e3ab4338868101ee59bc87081e31726021c11682a311d20e0440583d11e623cd48eb41e395723ab4385938f0ce20614b4d8ab707160b1c1ce876107860e044da822b0ebe0ee40f1880b101e204c26788231076159c2ad82e308e2047424f8b450efe2b420f1cab9271e19c443d40f795723ab4385938f0ce20e2c16382b902260b8c412881110f500860c681c30bfa0bac07b8b792d362dd412287e9104604640108a4902aa2e6c43a839d0ee216a40fb8b4281ef17f4175969b01ee2a1452182450fca20a40aa89610f162c7207bc3c50bfa5a6c0c680bb05d60bf41208a7f1d961fac3e8806f056603dc06081e30b9a06dcaaf8fd884830e442fe969b031a0bf405d817d073a0f34163811906f6063c3f4935910460b8c38596a10ee216a40998e6f216a0a8c120836107721e8c47288b10bca4304a30867685d75a6c1ce8b0116522f6c53d8a09058e04641c6859b2d321fa441182e30e1625043b88a5f0b52299c598421b8bfa0bac3198319043619842e0969b07b610ec53885a9296e19c41828b75170a2de45248a65045a0a8c050838b1f4d0f6e58083db14f510ee330821b06320c143438b00860b17049eb87f5105a05147a3873108760c12343cb8516f22d0c532811d0a7619ce5d387f48633086c33085c1005e2c04570814527ae1fd44168b10843719842e081a503863ab4385867310fa00bc5988b01177a14ec0a293d7102e1fd441687b304360c62339c34b0b1519860d281c30ff62622319c98f16b2280c0178f4714c518063bc86ad0ded14962928a6c82ff2624063896282870edc0bf84cf0456050a2fec3d9134110de2dc89d6879710dc47b83cb13e2420229ac72f0a6906ce0d9892885432c0c1508d6c8ba31e0c3c78c548b771c445e64153823204740a985b78ef62f322c7c5f10e9115de38787111c25158623d8b2a8a5b260c4bd82171301141e35d81dd17dd138e3bd8c4089ab26dca2044ad82e6298a16bc96d05ae0582237c5a108aa163a1ebc11d0a5657ca06cc0d903950bf617e8b290146282217ec0a1013a28520c5c23f03160bf21bec23f06fa20c404e8bb0876700c4233842901e222a21b3c36702e205b47eb4367a15e05bc7ea43378ec216b2027c04f09250aae29d8dd2829f1e0c5d7404f836a013a08fd2a5042e41c2040cd9f0ef63682027c155037606f423780d506ce0d944f981870926037c0d794630a8e013c04082ab023e0e8c0cf81330176053c88790bb13d201c47f0910b0616105488a414f8596053a155c2ab066d09b6165826d013a2e8a19bc5ad064238b419b42ab86ce0d941d1819f026602ec15590bb0f1a1e145c042ab85960aac720408186ce0d940408b09152a2c3458583b3110e067c482408186ce0d9408f83a3033e04cc20280bb21761e1c17e404f892606bc06a818702aa518c2a3852301be06ec0de846f13e6013c04083b3823e2c543bd8b16823f0f5c190408186ce0d941d1819f01022c24071c787164502060718a95161a2c2c040811f15cd038e1d980e30f0e2cdcb0689d081c71e1c552404f892606bc06a818702aa518c2a3852301be06ec0de846f06ce0d944f981a509ea038c1d1819f009e127c0a782ab98fa365c4878ba2829f1e1c69d85771bde328c2a78bc6809f02ec09989e9055642bc86090b9009e18c41fa88570fae12b45d08d8b1a2e136c74184bd029d12b63c38dd3177633a42bb8b3e85570b2c72087871b95))) (q (ReplayFast.packedGroup 6 0x11bc3b0832083e302b454380e31d8606ec60a81f10d821e0c6c841f18afe12e42e0852308aa17142d7818513e612541f98505018204f446381471d35038e18881f1015a0ab40718d911b2a2c246678d890ef6364c95a81bb18f6305405082a326ea29920f8c2ad03760ab418880e3015a36445848d951b12169460a832107524c9405f88c30a4615340f89451077107c60568d8b07524e1434686810ec20efc2e086c1030a07c468b95190e52047407084c51ef60e1e09d85270e3107c614381f1027601bc40b43138ef6364a188c1bf055b16e448d80ad150e038c2fe894513ae16c423987d501420c4a071c0e30d920dea071c1bf133502b63ce80ad075a1e1c3cf8ce91bc62c8c1d782ad01c60f6c18892b5192e539c04e895b1a61038e05687871bc6545418840ad81c60ec41ed83ad0f0e33a46e587931bca10ec64b8387014202b442188110a3e4e3a1d8c0e30f0e372c1c493f30fa620fc1d883af079d0ec61f883ad8f0e0f3428d87870f263794067879f0a7e372c3d38dd30ec20eb41d881a509420e1c1e68b2303820adc0508e85030a0ea4756938f107a20fc310867126b62034410825104560d7c360893d1a62259438b83b90d9a0514a68453f8f0e1e4c6f283ad034a1e7429f8de28a37266c6f143ad8f0e17543c3879f185a128459182b70b4606ec1ed879d1bc60eb469883a3270a19c428d94e71b95146e74e835b111d0eb615b8787019e1e7c2a783ac89431e1c64b83cd064210ee3c3843b0f3d0d4e1a987550e8e17d21a9c353269e1d3c9a243538e9a1d649a5433b86761d1c3a991ca867747243a691d0817f02fc2e084a10b3e18cc1a9887d0a361e0c276833b0cc60f6c12287e526b6230c2a187448cc712840df86328677117416c92b519ca4d243f987d3067513b663192b509d9146e1a984a1017e2b2495a87830a350d4e1a9877b16410d4e31984a1017e198c1a9877b192a245467343538b3e17041df93490fe61fd43e9882d0ef6230c0df854307b621b41228e311a5e0d4c43791d90771198e3c1877b1bc10cee122833a8c67128405f84f38f0e1e0c1908c7b256a3642250c0bf0faa198c48d85a9013102fe22e80bf12361e1c0508a870cc616a4189c39d13f60b6c48d823f27ce0acc0ee896f2b4252549bb40bf817e1fcc18987a707df0294436431386260f6c76587e9104602fc3f9887d07b602943d380971a5209e408c8874862702fc3f986330ced02fe22e87d31d960f6c3bd8687047e12844fd891b05b607d405f82b9062628c205fc3bf0fa63b2c1ed877b0d0e12844fd8f470772044c7c48b0f02521d8405f83ef0b92116c4c8927909e63ab2250c7d31d960f6c0df87d31d960f6c3bd868710fa1e1c410880d1a2e2c240508ead0e161282343c9d70cef06fc19046638ef6275a319cca50276029409e85c30a860fbc93c45779a4a4b846e0456d837e27a219dc1bf07b508be73f80df0d8259ec24940cf867636541888ddb0aee0f6c19d8d950c660e24067894d031e372cb0e8b23013a325a067c6631a6218cc4a485a307121fac3f487d31022208c41f8b230ada0d6c1ac822f0e161db43b88671074e325c15b80ce8adb15b44a446638c6625242d18389074621f43b88dd30e16165cab2956a8c67046408d8dd310fa34c219dc57707b6376c2998949067634c408c838d0c6630b40a38f8912ba3ecc1ac87db1bca2084330d03504f118ce0de89488677252419d81bd18590cee591857707b6376c2998949028e01ec0378ef90fb21f6c9ad87d31e023c1476883ab06a20ee40608e31059a0d146e590110676232a2bbc9490aee06fc6ca45778aee17563c98de48aef376c4a481bb185a0ec4b41935b107a2c8c2b6ce85192e10ee95a843a8ad315b4b54427b84f6248455945679666159c8d684352361159e21784292379156e1b390bc8a7f5a6c62c44cf8d4645f2187c201119a0c8a007c00f061e283a24cd17522fa45fc8bd8557224d0df61be88ae88771e746f143f18f0e33a21e7c2ad079d0f6e5dd83db0f062eda1edc43b17760fc450c83db17724ad428e969b152e02ec1be807b00de3f6221dc3db1772286454b843b176e4ad421ec2b30a3910ee3c18bba87e31e1c5d043db8ef62eea1dcc3b91ab22be45b683db1ad235ac1f88b95037a301c21d8c71087a359cb4d8d6301763b2c3f2935b14ca231c66380c10d82268c37b8951052d10f63c18d6a88770ee46ac8b6d07b635a46b581bd180e17041f88b9515f24ad4b0e8d671ac60b643598cc687e30ee46ac81bf16d90f6e3bd8d6a87731e1c6b543ad8f4e374a1bdc3d912350d862dc802086331bdc2fe430580ea01ec02c844685fb2f6c0c942eb859a0f04485427d84fa0a0450e427d84fa0a965a982818ef61e0c010427d832600bc1ec86c9004215a40b941938386072c21e819283bf0e543868e910a761f943f489ab102a20a43d981df04461d6a0c9c27d03260d1414080208327280c5048a7b054a1b2401081192d362ca42cd838d073a064c3f4882305d62cc453885a914be21d43b842eb82325a6c594859b071a064c3f488230fca2054388884f0a7614a478382e714be26ac1ee835f06b21754109821d1cf250fc57042a58bfa0a063c1898884fb0f1421e95d3140509ae3648bb2843704ec0ad881b10d907e62bb86ba82eb1dec4b140f783f2) (q (ReplayFast.packedGroup 6 0xd643268600817f0174056877b1b2601ac54380e307b630542e080bf0a46150c6c681470e5e0fec06740bf815a01740358c150c6636247618a8680d701740568a8709e6017405680e307b6362c0358d8d0a56046c2cb8b090946542a041ce7f199d01ae056805d150e05942d18761021630540c38d8b161213cc4cd8d9102d2148c0358083074628d405f871d0e2e200c0da868301a9020e071823f017602b402e8d8907b6362c08d8b090b2e542c3f48879104602741c88d170266065485d86131356119407a835f047501ae07183db0236165ca8587e910f2208c3f2809d072202b402e89e708ba539c47c8d170e16136c74181950772158c25e861305ce26ac73c835f03c23af403580c1010505a6056805d144a2a1a0b2c0ad00ba0c4a085c05d01c64292067c87d1a2d02fe4a38a3480bb07c40de805d017e5a6c06782b5164502fe067824b017e07c402e810b04f23abc0b4824b02ca038c1ed90e70aee1b242cd8ecb1d9e13b2085c05d2c3a033c0b4816501c60f6c08585770b363b3c574410b80ba5874067824b017f2c8c05f8b18819f07c402e82791d5e05a412580e305461c54085961d1286033c2e18543080e266493c873b28661c9c567410b81c60f6c0b2824b03e20174757867102160ab40b482ab18c65a6c1228c8a855b0e4404e950b11d2154c305880a8557324c3c18c96854707c402e816902ca038c1ed856d268622541558576821707c402e816902ca038c1ed810b0ada225415182abac3a32349708c62821701740b4824b01c60f6c08582a3023234c405f8d24854705940f880e307b64d0c44a8cdf05b2322a067c0e307b6033c1df80bf1a4a370c0a1c1191f11042e02e81690496059407183db2d36587418880cf077e042c08c87831a59042e07183db112a3e24647405d82d2092c0b281f101c60f6c151838d27a63b3c97081190ab2166c6e8818f1b92024c1558895192a0e641908ce7078608cc9bd802904ca076c12f82c505be207c41381430fc20ee4156805d0b864ec4085432182ca038c1ed82a327a63b3c2cd8dc925c2374408c824b03e20eec7c487bf1bb10aae0b280e307b60a8c9e98b20854705a4574816901c60f6c0b28d2f1c92027463191e51a4a024c0f88ebf0d2e1e3c69641698546092c0b280e307b60aac1908b231ba6046c0b49343192e58746e54321877e170407183db0642046c45d8360864307c40b280e307b60dec6e08ecb191a4ad4190437bad360c863c18dce85570a8c12582ab0ef6038c1ed816505563a446e942ab9ba237940b280e307b655ac08d886f07720d442e088ba854721bc12583b9062221f44368f050fea1f741dc80cf0ef62c8429987c8849730b4125877b1855092e0b280e307b6092c5fd887d1846046c0b48be72c3a30849a18ab08497059407183db071a3b3c08c859b031e3084b0e8be7013a2ac20b2c1f1049605940de8bfb03e20a8c0b281bd0fd21f7407183db10fa308c08d853b2be62ac20b2c1f1054609e438587e910f21f949ad80e307b60c8443e81651ba60aac08d859709b215749eb836190de0ee20b2c2a306421f949ad8ca50f0604ec0b29549077105960f882790e2e21f475780e307b6392c06686490492250c6e78c9302ca2682190c1f105463abc13c862104961fa43ee87e526b634c405295491a520ee43c186bb2d36349405f95190ada1ca416a86ff064103ee15780fa85470d841bd87e526b60df43bd82a286fb0d840f887a7019d0d861be83610ef6374a1b0c37d01c60f6c3bd853b02361fa43ee836086fb1fa43ee80e307b63744590811b12690dee0de81f084970dec0f880cf049606f41be87e526b602943c18dd686fb1e0c61442ad83e2038c1ed8dd90a6625740a382ac86f707c416d83110ada092c3f487dd06f61e0c4d089351b9d0dee0f882db0ada1fa43ee82ab06c357cc59143118f4e07c2125c1f10622167c478824b0ef6033a188c1f105b6038c099856d07b6092c2ce87670d920e343f788db0fd221e441186ab0ef61c3c6e9963f2bca0b9c5da91c08497092c0f882db0fd21f74188856d06c2374429d95f316410d8616d80e3026607c42b68eaf04f20e7495a969b0b461a3434095190e52038416a86ff064215341be80bb218a1d3c85e432183e20e74757868d0cba168c34080e10782170c461852302ee04ec290834324ee18ba188c1f101c60f6c1c687e910461f742cf831104f21c2c08c82e711865a6c0f892b504f2038c29184e902f60df405d821d21690c460f887e526b606f4151cde5185607c42cf80a505450ab60de8c2a8497092c1dc82c701c60f6c1c682db0fd2208c0f884db055a15b43308dd0855b092c1dc81f10fd2208c3ee80e307b6167c08c87991f7a1c2c13c82a391e23762125c0e307b615941dc41f18496246c07183db0546244c1c6837b27a607c2125c91b01c60f6c151891302320dec3f487dd049616e44eb8a71120257ca125c91b0546244c3ea80e307b602743f488230fd6204408c838d056652c443d824b0ed2275a151c37b0d9221bc1b041f19c62275cb4d894481c707c40df80e2850b05dc2ae95bb0fb5038e48d83d901c607c4b4d843683e302b46ca80ad150e038c0dd8c1516120efc0f88ccf018e29943fb881905461ab414284f2854706ec22a85c50b5e38bc9d641f1815a2a1c071818503e2) (ReplayFast.packedGroup 6 0x1d840398547088a02ac08f4159804e404208fc097081e196ca81886b0dae546411f82ff05b60b3c037811f02b205a615e836082b3412c81b9023209a178c01a411f8fda0d340b1905f20da13f480840ab9d5a1c2c9c786950d02195437682872292246404b834f01564124836906905621ddc1358d2310be2c5a055c06f023e531496292c10eee02ac57b411f856208749298b1680e700449c781bf0b461f0c02e837b0cbe01eca6b865d0d2a18fc0b4811f070e01cc0ac438780e24254848877705660af4644411f82d2047c0ac849f06fb0acc15e8c7c82b30ac45858b17161a0f940ac907885631e1c158416982d25a24214841d258d0dee37686a4823f047c214841d2546085c963411fad12047c10b8bc880233ab49c781bf0bb21d84272887d0a921c54008863d035b01741a7807b03590dde896816d22690d8615f82a919b10d7e2998178849b09344d8816d02de400a18dca27063605b40b8901686ab192c198c63f02110c860d6805c863746ec8be816f20110c5629e845100b90c4e244880309be0dda188c49d00b90bf61fb86c311cd084e82b8213252d0b8e148833113650b862058f4e858b11a49c642c3898613c2147c05d0ace22f480342678b46033a0c7c3fd088d00062578bc110e20004161413785560e3408c818d02fa063c3f48823017652c44b0877b026e291a11ac2ab071a04640c787e90fba08d20edc2ab071a04640c6817d031e1fa43ee80bb005e04cc0ed90c3046b1d54af941db831a00bc09982ab023202ec0be81cb216e0f441e98e71216a2ce41c6818f0fd21f747e8805d10461c2ca8c82e705c6076c162828f24ee195c59586fd218a1d3caf94137855604641ce8025071a063c3f487dd1fa201742d494b70ee21a0409b865505560e3408c818f0fd21f74af985330eb21d3c87a91230e760c6a097c2b3148d00960c68025055a070a012c02f073206341e081c300fe580434b969b05560e3408c80250b3a4f4c09787e9046a1f747e8805d0bde270c17e88eb00de0b82012c2ab031a070c012806f0d2e5a6c1c6826729fe086c593417582ea2e3217ec59d055a1a5c0c3839907820aac0978237017a1e4415593d30fd21f7408c8fd100b90b862f88187073207cc1348093031e1fa43ee817b0a4614cc43685cb0a6225da164c53312b90ab61558119055a5a643f487dd00de05ec2998155018a29c443642ad8b1216742cd82ac84cf0e641e081550bce0b2413342ad94962e2a133c5cd1dce061c1e081190bce1be4b4b83430b1e18eca69866f12821c0c43686f50a66121c0bd85870fb616243e99698825f3b9c8a28266804b061c1cc83c105560464017818d046619fc01280d300de04ba069c2330d2207440698fbe825f08cc1cc937b1dce099c4e695532c4a00fc4b5812f2005009634b802485572f64017818d05562a7c1e282ad14c60f64b4d8a7f0b3601bc0aa85cd14c229d4299872f05be2a141c8950b05661fa444287dd01820c540bc42df94e2250400781330a9654643e391c4855b00bc0b942ab831a28ea151c51d150a17cc52342758232046c633426b97ca32243cb8c7e84a7129c1ee41b58d1e094c0eb41b38e8206d449d82b70365094e23d9652848740a41218fde849741ec98e80f5259d091676781192b6908ee48085510d5604cc3db800f238507c688480f325fd07860f08b4b0f0e2c520f0c77b0f262c5a0eac0f501de43fa0dad2ff01ea41b20d6c1d52a0e417420e92ea832703b407990a882d34134827841120950596039805c82a3113c1e5805c821f2c7c87d846521fd042e4b087871479021e3b386c900420f2404380150012055c30441098896108c02e40878216115434985b10ec2021c2e589bb015211fa043c0cf075257f428495190ece1b2401087c7075257f41e485b1030e1d8413a8151036e161c9f084cb0212043c15c819d07020d0c144808682a315d40a880a9033253320a8c6932655042e34987670d920084085815702a202a42f0410b8ece1b2401083c90bce0d543b0851281c71c0417040cf805e02b205fc3e500b902b640e80bf10de02b205fc281131102b640e819307360bf40dc8a9b04d617f44c4877b140616c452586eb271e1a0453d8a5f03ba02b42c580bf030a3ab43108761052a08e4115838b0ce20efc2e086c1019e092409b86ff166214ec08e87971ef60e1c09e40cfa2d2546406080dd035a01ac3f9809304a502fe070832d065618ec39d91df028e0f72056c19304d617f453d89890ef6280c2d88a4b14be1bac570800b053e5aaa041c3a108bd01ae0e9847680bb02b402e8d95015a01740418d1700d61dec7194083817e1c2c056805d150e01ac2cf8b0901c60f6c1c680cf0a46150c6c6870f023216f439783fb1b2604ec0a38c15264a1db41d3867118f6027444a87eb102223a404140cf80ba02b454389cb00d502fe02e80ad0ef6364c543806b019e042c05f8d1682171c7c2fd40bf80d602fc06780ad00ba2a1c2a181870ef6364c3b0859f0b8e12fc2c380d507722c2407183db02321e644139359112a13ca06ac15b1cf2121452740cf815a0174543806b0b3e230c02e80ad1b1a02b402e806b0a461dec6c980e307b621f468b811901c60f6c056805d00d61dec6c9887d1a2e0e3439785bd16122a1c4cd84f31b2222543f287e911ba208c3d982e30eb6))))) (q (q (q (ReplayFast.packedGroup 6 0x7542e1847515a606d42fc87a70e4628441258307081d162648f94e515b106660e4857522c6039487f807b038206648d294a923f205b497b84450a8e4be43a0874d25fd0eb61d690168aef02ec1198efc8aeb0d341d7456d85520acc5cb456b94c21c3c4c74567817e41c22b2c69729f9156683e84112111151698f9335082e4252125c24b096a03d420b9332896b421c20890928963175c1da447385522dda226c2b3057a0c3495a8c7e881f0af44c6403b806e00ec53440898b8a1cac044940087eb1c1439e43eb857a12d21d9c1f9058226321a0c7330e5e361218cc2bd057e0acc642430d857a0afc6d341fd83fa10cc1fb904a83fb413c02e92c8823f00ac91e84a1005648f4426811f006200ac2268031204600ac91e923502de47540fe8a01248907f601587552479047e015923d0062408c0b791d502e2460c0829235023e491c28a832d1e25047e015874f2479040e0dd80ce8063047c015803108861942018d239006218d431b9247243e516c91a4031a47207f491b80c921aa119c018811f005648f40818853270614ec1f541fd806e07f4a7b91d483fb00ac91e816d23060664a4a81cf09ce109400180cf0b8629ba0e7c1992ac5040e08183f5023d04d62e18e24823f0324015923d07ee48da081c02b0a6648f2026c569115500ce37e80cf0e5100ae08f923f01921b8c0199023246a032408f923f005644ec0758a172472013403288490e9a491a026c11f250d00ae01990230192047c91f804d247200ac91b90d50c1e0eca026c11f247e00cc943804b246a3d74314902306820324023840f07f100ae019811f250e408c91a8341019248fc8c5923723aa00ac2ac845d27c6530c2164033823e48fc1a08441247218b40198547000648dc06484e721aa119c926884727d604d4025804c80670d0401992390882408c064811f247e4a1c23980c9009612c418c4033a46e032408f83f3021200cc001810309ce4352081c11f247e119c081804b026b12c40004103823e48fc926884727d618b41a0804da43e01441fc40338682151427a811f07e6042491f862d246e03242b2913b009a1864769885310b64354402803710a2487c0e780ad00ea3b340178055026a47548c192350066040c1a587ab061a030c0fe4565868213d408f923f0c5a139c86a924d108e4fac1fa4473a27603ac0564341823e48fc0648427246d047e1a09023088a047c91c9237082203221a0c0c90682047c91c92370aca186c92086dd00de11ca2b2c41d27de196c92186270da62c6c207c85510e601bc2074341823e48e491b806f0d9211cc1a092410c62169a2aec1992b591566a23855c86831b2420e840f27f22c6a08fc0c9087e156408f924506821d1c923455d82d6460a2acd023085248da2aac7830f3a36822a9c5410aa31e1c4c9879d133e1e4c3c392b51c0515063c38ca289f3197c27bc47f02ca419224dc9ef08724bcc27e9302887313e427b422d88722b8a090c49b0a7208b40a380a50fe61fd43e988890b660482235c16500f61504235907108d241da235c46708d6423a2a0c16500f615047f0854f88ca3f722a0c07b02ca3f9a29fc1bf015914f60de80ac860b0c1418a422d815a2aa455e8ab3045a19ec0df888f151514e65538acd0f2e2b5a21ccadd151e2b6c21c8ac08a631234b3c89028a5f0324001856b227914ae2998ef88a3f06fc28e451b8232078a289c2ab03ed13ce2a383fd29e513b6aba84930882177a271c07b093e3f8224dcb2f15ae2a94572849b1695023e9f0808f002d0a0614089b487b70f6c0b289aa845708ac276427b8a8e1ea2115c4e3187e310455a806f09e62fac15991d304561e0c61e422b968a09e475786210ce20e742d18beb156a5a6c0df8c2f04f62d54447859b07223cfc115822d01822fd41e180171f7d13ce2798c3d0f063102279cb45256a138c61f44ed982e1e1c62044db8c8659ea262cadf136a49b44b144bd88ee268225bc94304d112d666982a9161912be49191888957128c931821f259d128e95492cd0422497a207c40f09690fae20783ea87f3103c1fc43f5881e0fd2216c40f095d0176216805c885f10bc02e442b8856017224fc49f00b912862a0805c893b12ac02e442988520172213c42700b910ce219805c890b14bc02e44218842017220fc41f00b9107620e805c8837106c02e44198832017220bc41700b9105620a805c8827104c02e44118822017221ac43500b910c6218805c88ff194c02e44778c9e01720c5ca2d0315000620d800085d70d1417544618b921182065c427019511ce01584b686cb0d942aa445f8dda218a133c26712e50ed651a80ce84e70ed4139428b878e0a2a228c5bd0f71113e15b854e889711ec3e5443b8f0e1e4c70144378f263152212c015113d108e246872687ef109402e43f18b2a167450543e5a5724afc36d92bc87b714e402e424182320edc0a282410aa620d2120c241051a1d2c45243cfa70a274c3b643cb80b653aa1e2c61f1f550ee6119839907860e02038c07100b90ec626486c2875f1dcc54187df20910eb60768fee83ab07543f8438ba32e07560ea8fda8317062c6514387ac7629721bdc5db10050d865798108856318f4143c803081900467568011023f10fc31e94408157400480480ed1fd901ce3c38ad680230044756938f037606fc2d187c30bb2) (q (ReplayFast.packedGroup 6 0x127c4cf440f881e40f21ebc3d72591105e20b931720e210849854417885a017420b932c885b41fc209908a877b0ef498d440fa54a105c95543fb8ec23b9c379851887f3120c4e089d887d71e3c4d043b387664fea1ebd04f082e4b421ded331082e423a1d8c54118f90df6397895886ef267c24f89a086d70dac208841d20ed0dae988842921090d96245810886af1bec1a743418dde16b218cd1bd0ea64702186d20d0852480a183c78718a90b260a385bf0a66050c08c82c907f60d643ed87472c710b960b2817885bf1e745a042c58e160ed2125c24b2666424c20b931c857b109c21790928563163ca6b42aba67e10a484e42a7884e10bc84742758b762e3a135c42908664c8a125c24b2626107483d424b885212d211ac341126d043e58f82c5021d08be08d811d169d08965e681190437350408d8b8e83fb09d428e41f1a67a4cc4b49920e83cb127c0f041e38ef636aa0dac1fd25964b542149050836750bc1968f908363046415541999166070c09cc1b1034a02b40178199027206cc0aa8af1143a1cbc29982df176506ce056817d0176043209cc2bf027210f49b085fc833328745d9969b033106c650e81998ef62e220c9c6ab001e04cc8e141838a5a219c3ab416984660f1c3f684ee82af071436f86dd1e8105362e285a127421b04461892501ba001448886f703361a3c4f082b0826f151c76141358aa62a22097c6c900422e24012812e821b02b4289806f1fb23b3493983e9216a25bc28d40d9877a291a06ac2b303c502ce0dc843d02fa08d409b404f821a563a000c2bd056632243bd82bd00720c641128ad90002013c1598c8718fe168c43e834f0dd60704756938f0e361c5416e82490402007c31d8724809f00e42668319044a0acc0378c8704d6025c13d807b038254541be849f0acd00e602780b3057a0acc0378039063232243bd8c870376147408d853b2be626ac3ed83830fa6502c9a1837c81a70f5cab0835680730af405980550376034c9b0803881a701bc15f82bd0166013c02a8187000203640698ee70fda04d46dd85a30b020e9c06a4135a56a34841c6813481a701549b080d9057e0af402a800101a636ea06cc04f072a1d9c02a8001043639fa06ac3650ee9034e06985808167089402a8001057a02ca027c05500020af4027822501670364172404f80aa053402793610619013e02a814d046603542e380011072055c027815b0e69013e00080550166025c2429361057e0af402785f30d7502ce0c387ed01660cda0abc3c9276239fcb2a8157081902ce1e4836b0ec602ca0a6c5c705660af402a8001063231fcb2a818323e2080411740d58b8e0acc15e80d518fe321c43e806f037631841a781830a3a046403d90031132075206ac2bf057a015406a93611b75035602a8233000211342c0855f01a71a6c28140b381a63b9a02ac2bd1752000456c81bb08e605a495a85c707920aa40378cdb00aa334404f91e50fd61fa43e887dd01aa025c05983eb029a03e406081b7027614aa0a6cba90306127a06ace7902b6030407c849f0a8e15a47c840559752000456c81bb08e605a495a82a919b60e5403786971dce015404b80d507d604d629d89aa81ab061c09a854301a9015656c8169175206ec23992b50552336c03780b300aa0faa059c39511a5015656c81690d2e53fa027c1bb00730afc5d54001836a0d340008ba902d200e4027937d2aea053404b874100aa45ac07692fe809f00e40008ba9036a013c0598199032606eca4a8037080202220ccc5470361013e01c800115b22ea40da80db09ce08340c982690a8e0ff42238091009d00e6000816917520d340da8575007220040a680970e82015497f4193869a025c3a0805503e105362e28547029902ce2f384f32abd00060009589244a08cc18c400183260d340da81c1277e02cc18c936301ba20e4000819912720ea41d086ab081e4bf20ccc34d036a16340d940b383264efc0e0834d036a0e9405980ed007200049be89390a9209fc029840122ca025c3a08439226902ce0e083a504664efc1a681b50332037449c81d520c202cca2391a51f8605c40b1854725ed00061a680010071064e1ec95890391015615e8788807315d40f281b5107200e40ea40518c0611bc1d889f28073014402a85a1007205a42b28ad880ab3ce41124039836a249418c961d0b590006028845d01e606d401c84450882092c88190fb21fa1b9c000403981da0154273803922c901560798039220101460da80510a4600e42ba81d5288e09340d781c90b1a058a01cc0ed01e601540c984e1007242dc0b690cb035e4df202ac4e7292a01542ae837680a303b407981b500a20a9c8b284e722010a9e07984450496064c8818053041a087c86b424b888a03b4273803722ce214410c914e80a303d483180f520ba014408494711ccd014607a81d50aea01440da41e5854e037c0e44051887e417c9af90390c6e014437483f910aa21cc216846520ce2b4c1089024836b01ec0da8b3900e215d40f2834d1c86418482e83f7084e1044831906520be176c4018a06836b06d40f2c2a7044a08cc91281c8836b06d418c8169046601ec0599225038102ce0f280b303a906d603d8575049651c4259891f0b420d34a7e81b303aa170c23a84070369092e48f807b0aea16842c486710d1e1a4c0e2834d0366) (ReplayFast.packedGroup 6 0x2692080c00f034605bc285818504660f1c1d28883037607246da889d03e608cca3f81008393003c1d285a5030a0952057c00f03460f1c1d282330b4a0614057819702520952080c955096d02be00781a3256a05bc1a7833f015e08cc1e383a50b4a0404270894e82030404323810883470f1c0d1816f0b59070e216823b02f9068e360937282ff26044938e5682eb4ebc007417384664a049b6416f837e003a0aec397061104fe0a3853323d9045608a9178824f185ca8740d98c5e036408486d1001225f206cc92d228102b600f948f1ccd00be5698f690df1008681882172459003e056813f001e070c010813f00160364017813f024e057400581dd09590576017802107b2047ca418794824f070c159813f0016008406c40fd8c5e5a5c249400f801e057203fd27f09010086010800f07b204fc0e1800b005e09dc0ba8ba5274a01bc1cc82a900fe2774531898f1716031c2e08a6505ca1b2c3f9809308ce127c43b8195164e16ac0d181131d2a3e2409d827f027901fe017817307b204fc010800f0386002c017827702ea0aa40b78ba5274a01bc03f877b132626d40bf856b024e1aac07e813d098a051c0b8cf7d0a55049e8af957520b103f62cc82770b5636d425f8329024e19c4b1f88cf11ae4d6c3e881a701fa04ec13f849e824f3b9c37c86f50c1a549422d8487024e264413f807a82df04fc9b58021805e0f6436480210ece0d2c0b781c302e605c41c7813d054a0b1c0e48175040e0a041ec86c900421d741398fc0839304fc017834b132d06e6208901482e30f643648021005e05cc27a820505020c5c152416f827e05760dc827c827f07241ec86c9001e0ef4010403b80760ee2074c5d118a61dec62840c5894a245a04cc09900d239ec07790cc817301a407780f51456433204cc0f101ea43cc0b790c880d705c4019c03301d203ac8cc4033a25e03d4895400b830a4e3c04c81bf073616c43b886210ec21d9c1bb83c107aa2ecc017800b052a0dd434080b900660574a4f8a38806702e40628099037e00bc5d9839b0ece0ddc9c783c107aa002c0c285b10ee218843b0829504720dd434086710372063401981d300d61f8c0498231061e1cec0388343159e04ec2918179102e1f6c0fb8a45101a21ea06ac3ad201d00ce2d8839b0ee206fc5d9802f271e188439486ff2a3200cc05c80c501321d9c1bb969b07820f540058271040606140fa81b9031a1b0437b87192882038c0d9813b0a4601bc40b87cd01aa491c3bb9056818b06fc3fd40b9813206fc0178bb307361d9c1bb938f07820f5400581850b621dc431087612d3609c4101813f0172152c06295190e520c541c286ff2d1a510205cc18507364e3c2d887710c421d843b3837707820f545d9829504720dd4340969b03721c5403587e305ba02e418786f7091a534c1a1413f802a002409f437797661b2401040998b6206fc04c4311a3d61b8c8f742e78e8e1d3490b42ad967a4ad41568da685cb580c46342c987220dc2156c7831b55078e0f18da885470e9c992938512861bf44bb4247a0b6415c7ec8777031508ee1888376810310ec04041ed88660fdc81382112075076e12383e10761072e219841907ee41ba0d8cf0f08da1be20ccc3a30165022e05681bd0ef6022c1ca8abf160e212c59b408b815a14f455f87a702c60f742998147015a2c1c3a08f0501161fd42a487dd05c905f6597819915d605f4585853f153206c455980ad0ef61e0c59689a110fa4ad45928acb10de0e444258afa8333066459782b5015a06c455981bf153204640e58b2d165e0efc7c483dd256a2b2c3d3884f1649072e3bd8b2e836302b40de8199961605f63c38b2e80e704e40398ac6827302b40df80ad02722b540de8aa715ae0efc2e0813507ba09e4385851d0f062684b4d827b15961e9c2cd8acd023602fc45d95e5158a21fc43787ef12bd04d60398ac7026a02b40de8538826b01cc5638135158621f456a81398ef62b5a09ac0ad0a3e0e3405682c9037a2a9a097c3b71c7104360b590ce819f2cb455180a315a902ce2d185d2804b151c461400f97660fa40dc8139015a0094067819907d206e409c80ad034a144c0d8838d001e5a6c09a811f025e4f4c3f488230e1e0b9a007c1a5019e0fa405681b9001e05f405d80b3021906661f481b9015a003ca1681ef2296461c0f68cb10b6a148c0be82a3036227b209ac4390a261dec0ee8a46801f2ecc0ed8767039606641f88395019e003c09982ad0a2202b43f788db0d561edc09a823b233e1dac23180250ce21be437a865705ba15b2156c3bd03b5072e0dc81ca83b702b40e581b9027210f40ed8025148d076e0e581b902725a6c15681da887b072c0dc8139047e10f4b4d81da887b072c01781b90266003c35587b7025e467a0e5c1cb010e07221f4c08703950ef63b387fe8327187c1ab4155847a3cb4a5641358f6e152c062819282174a1c47a91de8207017c08440a18d6e4952043c1b9014206ec1de80870ffd02860818155014206e41a781bb015a01bc01c9049037629fc0dc813503ba08fc056803907d200c2050c1b9069e06ec056806f0ffe14942d883a90132042c9f381dd014214bc81284e721ad0ef60dd8bb282ab06ec0aa436b86d60ef221cc96103ba298207bcae3160a2d2c07b8b34836306c40cc41619f6e58940b0442d893a))) (q (ReplayFast.packedGroup 6 0x230404a816502fd02560d1807b06f604241a680950792021c0d688c1020a06dc4c381af09b6049443e81f5092a116c475812d053a0be40218349068106de1a683c9030e04140d18197290e191c14381b6812b02540d1807b06f621f41774095834601ec1bd81c1074204ac78f8185069a0b3443e81ad02122304082819709b6190c241823706860dcc272835715a6025211bc58f064e21743e38893046e28ca158c1a300f606b408482b107790fde3978aa487e304f45eb43e9a11a414c0798fe487cb1b0490d43e1a03a1d1c80f43d982de07fc4ca81471ca62aac5458abd0b3a09121ebc2cb09c50dae04081e1093e295a135c26b07ad0aae37c86f70ce207144c242a782221f0a135c26b082210a4826426ba096107496341f98dbe4b5a0f8c6ab03f24032036c1470b210086010836a80bb2afc3bd8abc8043008413582a705550086135806d0042017484783f70252426202ec26b00da008402e842902524cf2036ce5b08523e92010c1f107b2230445e806d00ea067431e865f0812415437a84830d72161c26080bd0c3e00821ecc07500da0f620f2c1e501010f664e083e083e309ac03a806d08520fcc291863d03e206740b591bf0cbe0fe437a426b9f0609ac24183d9264e0f8637a865e84d741dc98d826b07b24c9c8ed9205033a01b41f0867d07ca05ac1fc91b287cb41dc98d812904d50f8603681290a090f6683b843526350ef62a285590852107498a439b87362e621d9c34f130e0d321d8c7870f26385a1d6c11101c10e8e08893848737052c0a28b56871f30443bd8c1286f70d3c27b4377898615321a4c0bb04b604242878f1314520d3a1a3d0172026109c80d42bda13e0af483d428780be0a1a18bc1bb032e29ca187cbf300e90a8e18782a28397105c0e58417062e41cc2089080862f105c20e84292619076e13481da861f0c5c218830e862f0c5c20c83f7261d0c5e18b93188663321404e8baa862f104c997430f8546107c215930a8043008410e8211208507b60da829103da40fa136c273152103d60c5878104d903be18780f5223203bc84940f581ea03cc7f4430fa1ee4b6c078905885470a8c98b930d08364c82151c2a3265a105499d42a38822109c99b400f8546003a0ccc199001d02ce059800e85cb4e1c0074025804a003a026c04d001d05360a6800e84f709ec00742dd89da003a044c089001d0b66279800e80a301440074137826e003a169c37b001d0b1e488800e8023004400742a5a9d2003a14cd325001d0a56a79800e850315a4007427da802003a13cc46f001d07ee0fd800e84e7397c00742618b1a003a12ac2d9001d08ee492800e847327cc00742319196003a103c82b001d0816303800e84071e9c00742019072003a0ffc279001d07deb4f800e83eb3b2400741d58bbe003a0e9d501001d0746761800e83933abc00741bfa56a003a0dec953001d06ee2e1800e835b150c00741a38a92003a0cfc547001d06762e2800e832f167c00741738b8e003a0b4c1bd001d05462ee800e8253176c00741238b4a003a088c5a3001d041e2d0800e820b1764007410191261d4205cd209242247cc2ab9136815f02bc05c9095084e428205cc42f08524d02057d32920fa10d498f40a7801e168434c94fc80c3003c0df8345080901663b086ab2d6a395a020cc1f0ef6307200ac00f0b4a061411983a502de016400a806112720104b4f80a70bd602bc1e3888304020b4c2858561070215fc0888e431ec602e4460841d1ebd02e62d681d10c4902be1aa945c80eb230c0074041801e05bc0dd83a5046651fc132804102e50186007806110c205bc02c81ff068e019400a81bb033e15240d64061801e016402b819d00c205bc0ff8347074a06ecb4f807500ca06140d681090022054200ac00f00b205bc1d281bb0b4a0054b4f819710a202bc05c81ff00c20d1c03a8547035902e605789c706625172057d47100ca271a00ac00f00b20054004806500c2218454685431155005600a85eb074a08cc0b981290ae1005602c816f074a06140068015098e041c0918105015e003c2e186490c961482057c23328ba0f1c44181690ac20cdc3488ee680eb51fc1264059801e276c007807500b202bc0b781bb069204040ce81510172150c35581e100e24184835849f0aa2263205cc00f033a06ec0b18fc303c202e424f82a082a3003c1a485470a92025c0b181510172052c0a382990f26304205cd011017247a20a8c6ab02c64fec4ca91fc8203003c057816f069201d402c81bb28fe07540f04075801e01d403d85490db201640b78547012e111405781bb26fa0d1c00f800f06920e94b4f82610df204048f483e50025040635583b323fa4bf498386e10025025637c85ac80b3003c04a81bb015e0164080407593b6003a02cc00f0ede01ec9be80750a8e01644ea88aa8203003c0b78349256a06ec04b81630e82045c3a08163020247fc96282990582004a080c163127608d401382c123d1025604a810102a2003c0c28011021105460078101015e05bc1a481bb02a2067e04b81630e82126a0a8c00f256a170c0a8953713aa145a080c00f0b4a04044614117894e26548ff410182de0404057843f0692399a080c00f015e05bc1a492b50202045c27b4101869218f427b40af801e068c28583c7030a08cc0cf83a5015e0404b4f85eb00b6) (q (ReplayFast.packedGroup 6 0x21bc19682010ac21aac16b415f833e0094140838b0ade04340d9826f1001043645c831b01e6043204cc081015605bc0108099033e080c099886f134e07ba04cc08101560d9c060802102be0804436808102de02e4ad6821b0a6650840a380992031057e43681130a46086c3398ed08157020405c8fc90042057c0b7816110da086c0a3806f01a900ce01980aa82bf3f240b7819f040600f47db9625070a01ac055816d05360354437815e817300840dc80b9088a110c14a40b9810206e401082290172089417386ab10de0b641be886c85cf0804010422581020894010422981020084396822582de080404081b902d21bdc356821b0df219c401082251c0608a416c886c844b1dec5e38def044a0e5474888d90c8902e6040802106a6068c0b79563010200841a981a30372067c220816f02d20cec14d886f2abe0a8417380b9243106e6010808109c20d6422281b886b302041ac84e08373110c0b481b886b31bdc0b483e4862305f40389009200203cc7ea816906cd0086010817d00f60c4437b86f906c21b047e4862f01910c46040807b02fa05bc010863d06b21034503831086b3008431e8359091651ac37a436782de02ec48a95a886b3080c010863d010205f4038807b02de3f2405d803d01560a6c5e8865d0c36187c9274355a31a464c8e691b9236a0dfc8e042a9832e009c0a8402181020d5436086bd00f605f4084826b0dda5104010824b0ed20aa46794355833a1bdc18786f509260414013861b0afa3dac0b4854d29ae0f2c48a808c86233edc7e440f586221ba4372920c819f03d406743498f061e3c701406b80d60e121a3c2c715a605d21a0c3410da61b8c9714341a5ae1b3c96c4327857e129404f95b726850c663c78783169509d613a870f135d0c5e0bb83592b910c362cd8244860f19c417242ef833e01c2171c16902c50b0e1b784d6819f033c16182cb013a2f12161c0cf0596328215ec4c706ed0ae60d683168563051c0a5838e85570b7c60d4047808e03c442240e782522702036c19f1d9a1e840d186d9012e110422281c1057201b493b957480db1aac3648243117e01b497e910701ce078214ec47d0bfe1cf214bd13300da457a121d1f5219647e48fb8ea9226908de6018ca51aad071e5eb8be3179e071c5c84229877e1fe405242258b3a16645e3410d86ce156c0868fe2843730e43bd8c3683f707ec10d910f08423f8210dc43308323f7a0fdd113222210747f141f98f260c1a0f7c2811f2106e61f2830e836f3f240f041b188d2153a0cdc4b105c9064eb578edc82ff05ac8de842f2359055e22a819d0cfa08e20a1d49302e9004e0098d79028a311209ac21b05b60474112412da40e11949084079873208cc132807926f619c41e18f3d28ad0496299806127f6470a082c19d091d00e69e580388147009c2a640938126395c2138e46812710d42148f7e8073009c084850f0a99009e0d6809310da068c03d8027021200e40b78169020a065c0518021024a0aac37b83612772136c7db8fc900ba051c095c347061a10bc21a9200824b0424092967b0256185a092c16510da04244608347028e04941f58abc82572304b3d84db08aa4eb412780231c5d0496038847f07d203265698a2e8147028c0d1807b004e04240cb8671019215f42c18489058e19c437c807b0386049423f8a80824b19c437c84bd03f22682064c0270ce21be405181a300f6042401c8169035a04140cb8ff303860fec272802d05860c6403180c900e205ac25e830c81930af43a9908c8147009c2c281c50ce21be47f9815716722682049c1a300f6009c084803903fe1c5438d81c913ca19c426f81ad032e1d8446086f7038a122414b8165144207ec0e14027804e00e40d1816f035a01ec0cb80930cba18f4190409380f6186c0498320804f00e40d1816f035a01ec0cb80270c361874049824b0e8e0ac2049c07b140e22f4a7e8fb71f92010e235817c804f024c01c81a302d201ec0d6865d1d46535c1aa83bd02ca010c43e83df10da058c01382910372404a021c0390346197c32e86390dea01ec751835502de05a4082819700860254051947900463edc04640a3847211f204ad69b149602ea021c1a3035a00e41e881050cba01ec75194d7077a059432f863906aa024c0b78169032e025427484d500865a6c525824701460f5c0648bbf1a6a08a464d40c9856614745f48ca318ca0efc0a140a387ba04d41fb817d05c6028c12184111fb902561a5807b0c720d5404a842508460d0c1ba94bf011902560cb8f8109e1024e01c83d10346197c0b481ad00f6148c30f86b5283a19742fc83550c72059437a867115a6071404981ef00fe06fc011848d10da06c490d8fc907b20f82049c87d05f223b4a64847c8073068c04a865f024a0d3c01c81c11e3e024c30f8ad31211024e0d1807b025a04941a7803903823c7c04983a102560d34166887d012a06b404b81050a460c24390944129ae0d5431c83bd03c2066c0b28081093e103c064907f042213f451f412d824a0d3c01c81c1074204ac04a81a30c7a3a8ca208192807304941a68095035a068c01c91db140e536a01cc1a300f604941a7887d03c200e41354125834601ec0d6812511820c82092c1a300f60c840d1809500f6065c31e865d1372186c30f94fd06d502560d1807b09ee068c03d81ad0212) (ReplayFast.packedGroup 6 0x67413184410e56007c12d824f012e01a422284930f8a09f49ff8041004e044c0a3822b02821ab42c18453069e0b6c1a682cd155e059c11f9495008a025caba86f915a608e400183ab039a086c2c98a05016e07841f380350ffa001c00c80c308a22fe2089c097004e148c059822b02f21f6444085b3086e307a059c40b012e16fc0d54041aaea01ec12d824f003e025c131844109264ffc29181c10166044c170811f008102ce03d81f7040e02cca3e806c816707dc103834f0671007eaba807b04c6110424993ff0d7a1ab413e845b0cd6067439587c5116e1114013852304b6093c76680690d9205bcaa98a130df219c40ef801f10da00840598e4b0d56523c0f58153028e164425784ab052e4b4c75490f682a721b424c817902a604d43ec87db11021f4c8f28b870b66071a059c86d01660ac40bc87d926b6220411d8f1b102e07ba11dc22b023616cc5ae40b390da0ac411d401f833a06fc0cd81ff073a1bac059808f07a2007a0efc17d07ba077c0df819b073a02cc11e84050cfe265426741df87ba1b2402e81470932090c40b806103de2a945838b371696094c0ef4263aaea01ec12d824f033a09cc436826308861004317820d0445098eaba829484b73b3403d82d90f41093e0cf9572812b044404a423ba2fa45d407990ae8397072c4d0421d835a01c425084770572197c84b4189828e14cc08d88ad06a25ab2080c18906061a443428100842f0df4479412d8e82267c0098235025a0122108c211042e08749174211a06608448224239919a098a11bc2f31ed1089617b8132844714cc4d442219c8a39342138e5482b30e240ac421f8a2a523210ac6410f8d084e2e7833483f31bb403a8111020e40aa0eec1a305024e5a081c0530205032e37380f30195075e70a8dbd2afa2f820ddce591da100b603d84a1059e01c4016908b004e06ea0e5ccb9056e36f20ddc2cf00e21284016908b0a9a197c042d08d02121d3428680ae805b0b3c26885ad02220cdc24e81c32c3a11540dd819d03a2153443e84e5005a11e47569679010a0a3a0ddc111066e06ec0a885050cbe04220d0ca530c55017e02f8af483273df41af411581460a8a082c2ab05be2bfa04dc7830f3a58b2042c6bb02322aec5d5404b933e0c3435d400d814604aa004c09b022a0034042863f00961b04a9e862f041624ac14a87c50012009c08281c100220ebc0f04105878205bc43783d5073a02247e4820e81370454006819d010a18fc07e86f50c36026c23d81051d4251c403a827303aa048c0cb80df05122344032891509ba04cc1c58405230a04e40ee82ec820b186c07e830f092604149af819311a224542c58f6a8327186c13b80111ed5060e1a79525022905c60b180b510d905ae4d083dd04a62654369921c8057084c0154159872a36ea08fc52314f207e2056c34f015902de2518215251d02d60ac906c8037006c0e28671058d019601181c080370b1c00d82392a2208c408393ad09ce042200dc06503a2009c204800d08aa041c16393ad068e525408a8291030609e42828b13099610fc38392870dd2006c93b869715b223341e9860480cb07440068ecd030609e426482bd087e0ffc163834703d64a1c0eb86e9003728bc4d0400d816e041c0ce8065023e192c0b593ad00360b1c33881c508aa00344c58505118209e431790db1cfe51c418e823b016a13249f080a903820ee40ff8930816b0bf450680230b59006ea4a8314801b0b1c34e86210be2041c9d680b7023e01941a381710036003405a816f12ea0d3a0b8c027058e19c40e28107275a02dc0b5834700ca1154a4a817106d209e20b8c221034200ac111897e82d70744751861b058d047e08f80b70c96067408382c70c363a840a8411f868e02dc0328107010a52549d64085810a409408f822324a102de118804b047102160429065043e4122042c21d2939017e6a48147034a05c411b40598d761e0c6ab4023810a05bc0b4805f0176231405b94472b520d9c1cc8255046600fc4e6861702fe008c0c983150252265c35882250c42072c2bf83791d7213c40ae8059049e05ac19d424f9d6e03d41f141cb800a08cc1cc81ca844b001423d81cb86463d620c9c05f044905fe22f836480bf05a40b782c700be05fc0298933282e1b14137417f80be122c16381090dda08a432f412b8892072a02fc2c708aa041c0b4816f033a08e4717814d000a017ca128933001a093c095861b13c2122412d82808257041c163823902de05a40ce84551c5e0534002805f12665094006824f14223d9418a825b0afe0de43b087652b8613c40ae819306ba143c049812b02fe01620c9c76102d205bc298886d00b2064c1438ed91d6e1b8c1f142878ec2051c074425b85a612241438313040207fc48e424f849e18f43b081ff06260c5202fc3c300be096c9d8826f878605a41cc80b127be1a2cacd86028453067411281d308aa10fc1f682a4844b05a40b7819d01763edcad483670732199c12a93df139a265c30d897908be1a840119351064651c20f7cccd19fa23f468241b983aa0b7410095850f9e486c42c81310499057e0cf804c817300841a4899e815719b437486e5211900860408169004205f204cd1f309f6407a010c0210172020405580c106ce02640af886d0436051c0b88ed0821b0e2c08683d107a60b8c02d8897063e)))) (q (q (ReplayFast.packedGroup 6 0x5a4003c029000e041c2b240078052007c003800d003a01040b786670012009c02d809100c6019c01e803f008e0084037808e808f21b4364817d00ba051c087822500d601fc437874102c6094c023921080d7079c2468405099d00fe0b78367007e022201ec05b0012001c00f8029001a01040b7801d0122199c031806710da009c113826906ce00f47db81610416238402e814700d6392c03086ab27f60d52035c74104a60262033c027033e510432e824b0c3e2944010803d1f6e493c10593fb093e0a42031cee70916120c21f80a3025253ea02dc00900520074333800d000e1be4181876300b6028c073810880b7001c0848009033e1be4014801d001a0674241805b00c604a4080405b803a122c317801f0012067c436800d0052010437c8303004e05bc003805b01923f2202dc667073201740a3810b04b219fc07b808b05e100260038315033a01040a88197050200a400e839902de003400f80070122016c32b866f0892122c1fe886d00121aac0998a5b06ea0b0c384834b024a087c035838501aa05b40194009803e001c014800d0082016c22483fd10da195c337828110de0b44104874102c61c24033800921b20932033c2f90a6640fa02dc65d0256187c31781ec808302042688ef5001a00a400f80070082473c8a3862f2d2e019c004861f0cba067c43681e11f92097402d40678c5e5a5c46f832905ea21b40f0805b80de03540a38aaf0165010600e808101223bd40138029003e001c020800904d239cc148834f28fe07840f2924f00de067c21f8f990766225c2bd40418052007404080911dce07041d284d11dea4efc0138523001a007c003861f0cde3a8432e819f10da016c046947f2a5e095c7a880b505f2508c192804100ce030405781bb155e08ac2699058816b067499c93e103c2121c1d7408d8c3e0e940fb83630d6a27dc4ef8897036d020601481c1074a007c00380810df2399c05681e1145e2b4c17b81f68103001c3178108808339cc1b1839303d229f42f5401d833a007402094ec80b70d343a08163016a01bc08b40418dee007c00e81e10052010421f8081001a195c337801f033e21b4291801d09260674046805b2436030407e8029000e1bd40c1806f28fe2b4c1688ef70dfa06ec557900f0167413427e905a815f01bc0f0408fab8e06c478a40818082001c00e801f033e21b429181e1010201bc0368aaf028e02ca036cfd9209e119c825401d80820034014801f000e06740b786f70732199c37a820101fa19c4181801d0a46067c21f848f092602342be80c12436008c02d95ad00da29a4132836f10da1b241488021015e1d04a698e4b1cca164404793fa815f21b438483430e160ac402384a70a6a3c2c180406d833e21b421f866707321b2403f82591c963d443a083d11f860ac402384a700de05c2023d01f2412481c02390d0803b1bd401483990dee05bc0ce8151061e0754114856f0802486c9ef81b904ca0f4403f82e90039010e0f081e500e2288a020c029001a1bdc32e86910de9003600386bd0082003437b4041800e562a006c19d0c7618f42478493011a15f41e5800c8053007c014802f8d7a17e437b86f50caa11f423081568053006c017816f003e001c05d8041005201d42b78573032e010c03681d50dea486c3e7861b026202bc32e9585021901b603a819702de007c00380af02de02ec7e4802109160b2c22481fa80871bdc03686f880530104017816f0176007c003802700520d847e480ae8053007c017802701421ae4020816f008a010c0cf865710da11ec05e8029015f04e414f822c8053009c291816f0176007c003819d00523f244d1921b090e1f3c09481310da24f842c380ef0e0e05742c8808f80de06ea021c0bb008601c41eb8020808300bc00f80070082023c050c6f7008a1bd2047c007003e00bc020802702de02ec04780a304d61434010846b008a513405787470e9a4b92047c0410d7205bc05d819d033e21b409080291f92008424387cf02fe1be4245885902520b2c32b90c9089643e427e90ee8083010403a819702de02ec09581b504c2122c4368fc9024101b63768314808301d40cb816f03aa486c3e78131036a098442c88b8806b0d3c01a402f803607040ce94ed004e007c0038041069e0e84017806d0df251341ab836128fe06da036c19d29da2b6400f8007008a0784040806f1d6501060ce94ed15b2007c003803507420102022c19d0bfe186c05e8ea1275500be01781f7078a3eac31186f88083002401780d903ee0f147334035804e1aac961904900de4fea00fc007022206fc00f803503361bac0044035803e067413980272bb206fc2fc85ed0d7a01040b786f703fe0e741ea863d0e520db441b808c803f067413980272bb206fc00f80190bf217b42fb8155006a01060e086f7006f1344008403582220f3c338876103fe0e741e881c527ca1ca200cc1bf022206740cd834f039207fc1ce83d10ce21a0400c401f837e04440ce86b90d7a099c1a781c903fe0e741e88671003309240e2808e800f067403d957504c6110439584930d7a007c00381bf0336059c1a7806c800f55d403d825b049e007c04b82630882124c9ff827d08b606743958069008258640b38113000e0e9435e807b088a009c0a3803705620cfc0e7858f0f8e0fd489281f30b220282003c07b2aea) (q (ReplayFast.packedGroup 6 0x8c2013c3c7004d00f60008506802306140084039833e063a01bc19f1f2100d60cf942e806304f45e9402fac3a0952015c0012a0500a6000865e804f1bf407140219f1214cc0a38351062d007e16d81330d56008409a801f178a09d40148bde803f009c16d8021026a1aac099871125c21fa443c838d034221b4015801f133d00ae05c8029894a4702013c2db004204d46f68e13179a01bc193402185b61aac099802102321c3c05c809f2186554c816402180421e3c5e54021823a008447d88d50fba24d2010c0b90e26047416d86ab026619d429d806f01a6470c0f8886d033e01ea00fc53b032a470c0cf80be803b07f420282bb07c500665f080c516fd004e00c87830026007405d818b1bde068c038801e803b004c00c87830a4615540b48ca3178e30e41c8818913560bbc6fb401380321a9c33880bb0596129400984cd002a147415d90f0802700643c18013034601bc5e78ca905760b22009c2cb00321e0c05d80710026007c65440198af21a9c33880bb0a46267c1658019038601c400e801f194e2f2c1c88ecb00961fac13387d11022199433480ff01f223a415b80c119f2488c6d3401f9d8e070c2bc81ad1fc2202408a401d817e442a00cc99f0d4e19c405d819f034600645e58bd317c21e1c3cb8bab02d22d6a00cc1a3033e0b2c00c8e07194e3b2c3f2935b1c2a1e1c0528da702d230f200cc59b0346067c291811b03221f943f4935b0fba21e40bd801501d6005c25d80971c4205a44638c44802f3e5c26c82c50d7500560c887e910f21fac434859b08e2158c291811b09b21c2c1da81330301004e165845d0176129436486790576445c763847721e9001e3a08007002e05bc1cd83dd10da00540a28d7b0f0617041df8013037e5a6c04a84a918ea0a8488d90f91f1e3b2a00ac0151891005e003814b028e304c00ac78300130004009400782c61d048f980090036001a006c02302e9001e0b1874123e605f4908800724321b9c4d086f702de1b0490380cb21a2008c7db84910432479a004d21101e603b400440078e82058c9088001000e26840b586dd2a220122003c0010cbe058c00384a5025a21ac093951104aa0b72003c0010e82058c003800d046a129400d8216801b407c07580f1001344dc01190d0800f01bc80b40059d9a1e82000c007029a001c3608001000a1d0c9cc4005800e000448a936101ae037400281c1000e08cc48a81bf0012009c360812304ee00541a68737125e184479586f505fe0032002d277000d000600386c10dee002400386c10002124c21f863d0cba0a9c05040018012001c06f8005002e006400081e080330014268800701be0704004801701ba035c01386c1069a0d3c1e382cd125e0e8400c82370612513437a400180020c2cac84017806e0702002c007003a162c0ff8ebb00120c2c36086f50d020e743b3861b01be0d9c00283c302de030401385230252007c32e80bd033603840cf80170696038c9e0813b004201841ee81770fb21f6c9ad87d31da254ca010c0070d8200240b78021079a09c436480290eee01bc1488feb01e6091a014c5e50f46224445a4021842200aa00fc0090252067400386c10dea186c00e858b1d46123c2be830b03fe1d8406f8367000a05bc01385230bf2195431d95192916028c29383bd10de09ac09d801f00e20f5c18882b30c29007e039801f08ae2bf43988b36803f1b1c552401d800e1b0437a8009005e011200cc12301050026004819d04e6001c36082a903a6054418781d50ade15cc091927701be2344032891507861bd42ff944d0c361abc32e8f772b0a110c437886d02660434092820e801306741398007001253b448a802e8013001c36080df03a9001e0038173055200641398009279e1af4187863d0c8e0d4a004c009000e05cc00c827303c201bc02a8281003a4144ac884a10a660d340d98096803b5a9400381730032074c043955300f6002413981e100aa0084140801d0cae110c2758295061e0d340d9805303f2025c106853303b5007600381730032074c043955300f6002413981e100aa1be4056818f060a025c01c81e7044500660038009010e007c0cf801d00522b6437c803100320a0c01a81750072066c056403983c20a740678038806b00744204019803a1bdc35e8031003a002401486f70df22b6400d8e67250e006431194188063007437b892b000d00a600e801f033e001c0b982a90012061c0df81e100aa01bc37c8031005200d4829959107920b343a6825f20b60cac5174031803a587c0df86f901721bdc003800903c2015400f819f02e60aa404381871d9a284c9ff9553015a13ac1cf834d07920b3412f8309006207ac10a80b708ce00e687a874d21f100d61a786ab100d00a61a6874120ca1d34836401d803e111400d801d0caa195c23d866f001206fc0f0806f000e01540108187006a5644827904b00da0b441a68465079208e482a401d8caa0024003808715b202ec00e806f03c205f40cd834f09d5007600380870176002456c801d00da008200fc0a300f60024003801f0072042427b862f0a1a0d341e483b2803f028c03d8009003e143431e865d28820a9c00d8042803f028c03d8009000e0c841a6834f0792056c73c9697130e1ce431d819903c20154135401d8012001c0b982730caa11140cd834f20910036a1e86aa8013) (ReplayFast.packedGroup 6 0x19c10080750222007c29d8048803f00448528067040201d408881d1000201641408047034a01bc00f8065068a554c9be803710da051c0dd813f0192433a032c1d100ea044405c92f7018a01c43bd806c803f007c03280f080cf059425081d1021e1df202cc0590f1e020a008c16f002203ca01fc0bf02ca41c2008c011007d014e3c380ae807f002c01640218aaa0152008c123004a04f40a385bf02de01d42918201030a0694010803f07524e3c14c80770022019c3c380532d0601a43fa810911120fcc28084bb015d019e04c8797016d00fe0b780f28043048c012813d028e05bc0d2802101e6048c03a8025040206141d4938f053201dc00880f480431e0c3ce812302de01d4012813d040206140d2848d01e61d841d4938f0532008401f80cf0e2e1884008806708b224fa033d4f7021100866d58d23023a1c44010405f80f600a400d847f021e4232029c14703265a0a025c16502f5011e029805f008e074405181d1008300a402082c6808f036c0b284a1021e063402380550096019c0e481ff10fa004c089406781ee3b2c3f587d101c1011e0b2818d08ee1e0c3c7818b00ce07240238e0280cf128405d81010026447202fc18d00a6017c03c808b01b50186090806100ce3222045c1110392004c03a407980be036c006c1c90ce207fc05384550222003411881f513ca0714065403f88aa044401f405f803602e404f818d0176028407b82011d961f943f7935b11b6017c03c877b1d6a1c340574079816a02441f7405f818a57a2029c01b00a6022c06d80b900a606340d2809f011a017c03c886d033e0ff40488295018a1e0cad491130a76080470b40798b7e0624100809501c633ea02fc08d0b36014c0c681a50786029443681470a660a3402f807928ae0d140118576814b039c1e1823307320ff4052824f05263e1c1978380814b08cc1cc89cd004603bc50d80ac812302d42f487e5024a080404a408d80a6063406c878f0fca1fa49ad87dd011a024443685e9015614dc0528083027609fc00040ab831a069406180b1025e01e40608a59049d029629b808300de463a048c147021902369ad808d10da06249368201012102369ad819f0bd20ff414a80c101660eec0d3813b02bd022e00d80db02ca12840878053031a01ec72680b920c2166c04f83d1048a3f84044808300460d1417980290aee54f4075405380a6036c0e4868900f6044403a816509420224025887d04ce153420380290211022601480aa80a7044407680750346067c07c81c9005e19c4052808d011634146fb80530111022e08d878300aa022c06b946701a902367058783011902960c48147014a1fd43ee810c814b02949368cfc81f30ab40c4809681db06340d2849681b7063485240b18106090406140938346074203bc11108aa26b401fc0cb007d0146014804188aa041c338819f02ea01040e28050808303ec011827d121a024c020405182ea1154083819f29f614140288103021202c403b40a98ec21a7c028c455020e067c0ba80510cb204242828165044101460ba8455020e03b40c280a9020653ea026c3fd009a0b640d78ef4808f03dc1c8806701f10116022823101b6050a01fc0a70ec209e407f8a0d07fe132c01f87ce803f011c02840018002007c028401d8002007200cc05100020062092cf1900a1004e000801300a1005e0008016824300040e5411f80a2000410e404b8002012a02cc00100b1046600081d6822f00040ac402d800200b2082c00102090456000833100a1044e000819d04d9003e0ce800e8017002c02840e9800203a2087c0010385043629580508217000427c410180023b1a07fc00105f900ce019805081fb127402840fb80020cda07cc37100a103de000851881e700042d640f1870a0142077c19d275503b60ce89ba81d728bc02840e796720142072c44f00a1038e359805081c33b8c02840dfabe6014206ed3f300a103668f2805081af4d0c02840d594ca0142069c0012c51033e0ce88a6819706749f0409d813a0142063c0c700a103260728050813f027c02840c5894a0142061c0011b0902de0008dbc816b000471540b38002343a057c0011c2902b600086a081430004353406f80de014204cc0011b4d02560008e128123000467c408f80022f2a046c0011c0d022e0008d00811300047104031800200c2041c0010d7502060008c8480ff000465c407380022eaa038c00117bd01b60008be080d700045ad406785760142031c2bf00a10186160805080b70abc02840558002267a029c0fb00a3000415a805b00aa2d2c0b48abf02de2a9402883dd00a6080c59b405380020674029805b02fa05bc552859b00c22bdc76787e910f20e3402a8b4b02d22afc02883dd03fe1c2c08884cd1f1657940de9519027602fc0cf800e80c3016c437805b00aa2d2c0b48abf03fe1c2c029817d160e0edc0a2816f154a166c1208af710fa2cdc29d811b050a3dea02ec19d0551016e58b80011691014e00082cf000226843c18053026e05bc552805516965874039839104062cdc0b783db1549015600083ea80a700044d083dd02d205bc55f8aa5063201460c48b3703fe21f43858af702320082024c5b7179d011e1c39050808b24340ba40438762078a020c109062a01047d08f9f0a09010602085051c9a10bc7b940419c9e10bc7ba403f80a2))) (q (ReplayFast.packedGroup 5 0xa4006909a80170984001c001001e000c002c1ff002203a2001c00500f6000c0158038800b01ec100800f00061d041e080192a320052001c011002e0014000801b001e004400b80070782033428486ab2a321d8400581c9073a04cc3388621017a0b5419e834300fa214402b80d30416071401d80270516000c01e8341003a076200dc20100f5005e03d81a9002e01ec102801100f6013c01a4017801e0f0400b86ab00330e5c1a283d4802f09ec03d40158d5614241ce83ac800f001c000814909fd004e035878316b900460b4800f800204140438011001e053c03940118002041400780870f0e1e74036400f802e004c008809701e6003c3c1879d003200540498dab0a5206841628d22802b003c3c1879d1912027400980f30222063401080bb018a19e41008075002a36aa00cc00f0f3a005c0098011012e03cc1d382990e16068410082ac802f004404b80f3001e0e0c1c6838907221e0c1d182991a463224385871f0d3e0ab4010889b0249004e00780fd08ee059400980292119004e000800f08ee03f4079818d002600a43ce961d0cb2445404e804517c9004e0c68a37031a00a423b80fd00350046007818d0022005c07e8477003228dc009801b8136445200cc00f002e047c07e80110f061e746d0803f1b55004e00b8028802303cc13d80110052003c23b80fd25ae003c3c1806080235874079400f801e00440094017833e0132007c00f0f0e1e4c05a4011801e045c00887db0fa655ac021400f8022005c007809900321f6c3e981252c3a015200cc00f0027004404c811b0a76037a007c0170222004400c808300a6165c432957d0a7614a4388824502761fa404b81650fba21e40cf8013001d006600b80110f0e58741da82e500aa1c2c38b859b01ba250c3f487dd10f202bc009c8650a76046c26c862b0276004c25c8097033e100cb3e4017822200440c680190132045404085970a76046c0c8839113561fa40b28879002e12ec0128096803300440c683890f0e02bc08c806100fe27443f5809d01ca0d6c4088083060e0942009c4a100950046100802c801b1d4c84b400180360044023800d042600641008013000201644368147021a1f643ee935b1e0a21bc47f4019803e028c009c01f033e010400f819f0052067c0b2810f00f60212006c011034a070401887830222007c0088047034a07240068025035a03f45e7805100262f1c017803f16fe0ccc063805b22ad00360188783008e0fc42df80310f06007c0e48011008e00340098bc7005e01bc00c40318222007c2918011008e01b401b8031028e1e5c40b808f0402059201bc02502ca017a00fc011008e) (q (ReplayFast.packedGroup 3 0x142a680e901520722002c015000a077401440158002003c0b4822b00270054000800f02d200140b780030066046c00940158046003a005c05d001500460018165005211fc846400b801e05a4007886f000208ac29d800b0022165c03780050006400412280830dd24022008c001001e00140b7800300d601bc031900080170004007816f045d00160078169000200140058133032e003c03a84e903fe03a2005c16f001d0016007816f000a002c0078345001b05a4003400b801e05a4002800b040256b4a10945705d6001a005c0a300190016001800b000a0bec085400580020014007400d82ca1284001906305f6) (ReplayFast.packedGroup 2 0xc0008005001a067c087805101a1001600781690002002c008819f000d0006000800f02d201d408880e8800700040078169002608ac0cb80750002003c0b48013045605bc002800b14b2000c0d181ad02ca043c0448009202d00160838075000a067c006c00b001a003a002c001020e01d4007816900ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38625 : (runProg 6 (evenMask 217) (s38625,get4 s38625 0) p38625).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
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
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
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
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h60 h64 h72 h76 h80 h84 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u28 := (R u60 (R u20 (R u12 Z1433 12) 20) 60)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38625 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,(R Z6752 u88 88),(R u1 Z3 1)⟩,⟨Z980,Z4538,(R (R Z7354 u98 98) u104 104),Z980⟩,⟨(R u103 Z1798 103),Z5243,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2516 113),(R Z5813 u127 127),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z6849,(R u1 Z195 1)⟩,⟨Z1169,(R Z4719 u127 127),Z7550,Z1169⟩,⟨(R (R Z1976 u98 98) u104 104),Z5458,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2762,(R Z6062 u98 98),Z2762,Z2762⟩⟩,⟨⟨Z406,(R Z4006 u72 72),(R Z6985 u28 28),Z406⟩,⟨Z1354,(R Z4844 u72 72),(R Z7714 u28 28),Z1354⟩,⟨Z2211,Z5573,Z2211,Z2211⟩,⟨(R u113 Z2928 113),Z6382,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4322,Z7202,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1499 93),Z5116,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),(R Z5701 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3268 64),(R Z6550 u98 98),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,Z6793,(R u65 Z31 65)⟩,⟨(R u20 Z1005 20),Z4576,(R Z7490 u28 28),(R u20 Z1005 20)⟩,⟨Z1827,Z5268,Z1827,Z1827⟩,⟨(R u113 Z2553 113),(R Z5859 u127 127),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z263,Z3761,Z6872,Z263⟩,⟨Z1203,(R Z4764 u72 72),(R Z7585 u28 28),Z1203⟩,⟨Z2044,Z5479,Z2044,Z2044⟩,⟨Z2781,Z6114,Z2781,Z2781⟩⟩,⟨⟨Z491,(R (R Z4045 u72 72) u127 127),Z7018,Z491⟩,⟨Z1390,(R Z4866 u72 72),(R Z7748 u98 98),Z1390⟩,⟨Z2241,Z5606,Z2241,Z2241⟩,⟨Z2992,Z6426,Z2992,Z2992⟩⟩,⟨⟨(R u80 Z712 80),(R Z4368 u127 127),(R (R Z7238 u28 28) u98 98),(R u80 Z712 80)⟩,⟨(R u93 Z1532 93),Z5138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2357 109),(R Z5724 u127 127),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3284 64),(R Z6608 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,Z6812,(R u65 Z69 65)⟩,⟨Z1096,(R Z4619 u127 127),(R Z7507 u88 88),Z1096⟩,⟨Z1853,(R Z5297 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R Z5986 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z300,Z3854,Z6913,Z300⟩,⟨Z1221,(R Z4799 u72 72),(R (R Z7639 u28 28) u88 88),Z1221⟩,⟨(R u109 Z2115 109),Z5517,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2823 103),(R Z6204 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u12 Z516 12),Z4172,Z7086,(R u12 Z516 12)⟩,⟨Z1411,(R Z4894 u72 72),(R Z7806 u104 104),Z1411⟩,⟨(R u60 (R u12 Z2262 12) 60),Z5636,(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z6462 u88 88) u104 104),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4450,(R Z7269 u104 104),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1580 93),Z5160,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z5754,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,Z6654,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R (R Z6831 u28 28) u104 104),(R u65 Z128 65)⟩,⟨Z1140,(R Z4691 u127 127),(R Z7527 u98 98),Z1140⟩,⟨Z1927,Z5432,Z1927,Z1927⟩,⟨(R (R Z2680 u84 84) u124 124),Z6020,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3885,Z6953,(R Z347 u72 72)⟩,⟨(R Z1329 u28 28),(R Z4821 u72 72),(R Z7671 u88 88),(R Z1329 u28 28)⟩,⟨Z2166,Z5544,Z2166,Z2166⟩,⟨Z2856,Z6286,Z2856,Z2856⟩⟩,⟨⟨(R Z560 u76 76),Z4227,(R Z7116 u88 88),(R Z560 u76 76)⟩,⟨(R u29 Z1483 29),Z5090,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),(R Z5662 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6502 u28 28) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z900,Z4498,Z7318,Z900⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5189 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2491 49),Z5784,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3437,(R Z6723 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3512,(R Z6756 u104 104),(R u65 Z19 65)⟩,⟨(R Z984 u84 84),Z4547,Z7368,(R Z984 u84 84)⟩,⟨(R u103 Z1809 103),Z5249,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2521 113),Z5841,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3722,Z6854,(R u65 Z227 65)⟩,⟨Z1186,(R Z4732 u127 127),Z7559,Z1186⟩,⟨(R u103 Z2021 103),(R Z5463 u127 127),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2769,Z6068,Z2769,Z2769⟩⟩,⟨⟨(R u65 Z441 65),(R Z4013 u72 72),(R Z6990 u28 28),(R u65 Z441 65)⟩,⟨Z1358,(R Z4849 u72 72),(R Z7725 u28 28),Z1358⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨Z2942,Z6396,Z2942,Z2942⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4332,Z7206,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),Z5121,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z5708,Z2329,Z2329⟩,⟨(R u64 Z3272 64),(R Z6562 u98 98),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,Z6797,(R u1 Z36 1)⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z4588 u127 127),Z7494,(R (R u20 Z1015 20) u28 28)⟩,⟨Z1831,Z5273,Z1831,Z1831⟩,⟨(R u49 Z2576 49),(R Z5868 u127 127),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z282,Z3810,(R Z6890 u28 28),Z282⟩,⟨(R u20 Z1207 20),(R Z4770 u72 72),(R Z7591 u98 98),(R u20 Z1207 20)⟩,⟨Z2048,(R Z5493 u127 127),Z2048,Z2048⟩,⟨Z2785,(R Z6124 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z503,Z4123,Z7039,Z503⟩,⟨Z1394,(R Z4871 u72 72),(R Z7757 u98 98),Z1394⟩,⟨(R u60 Z2245 60),Z5611,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R Z2996 u124 124),Z6434,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4396,(R Z7245 u28 28),(R Z746 u16 16)⟩,⟨(R u93 Z1536 93),Z5143,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2361 109),Z5736,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,(R Z6616 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3633,(R (R Z6818 u28 28) u88 88),(R u1 Z99 1)⟩,⟨Z1114,Z4655,(R (R Z7512 u28 28) u98 98),Z1114⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5302 u127 127),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u113 Z2616 113),Z5994,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z3864,(R Z6920 u88 88),Z321⟩,⟨(R u29 Z1260 29),(R Z4803 u72 72),(R (R (R Z7644 u88 88) u98 98) u104 104),(R u29 Z1260 29)⟩,⟨(R u109 Z2128 109),Z5523,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2840,Z6226,Z2840,Z2840⟩⟩,⟨⟨(R u12 Z520 12),Z4183,Z7092,(R u12 Z520 12)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z4900 u72 72) u127 127),Z7825,(R (R Z1462 u76 76) u124 124)⟩,⟨Z2279,Z5641,Z2279,Z2279⟩,⟨(R u60 Z3054 60),(R Z6472 u88 88),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4462,Z7280,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),Z5173,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5759,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3390,Z6664,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z141,Z3675,(R Z6835 u28 28),Z141⟩,⟨(R Z1144 u88 88),Z4696,Z7532,(R Z1144 u88 88)⟩,⟨Z1940,Z5437,Z1940,Z1940⟩,⟨(R u113 Z2714 113),Z6031,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,(R Z3979 u72 72),(R Z6959 u88 88),Z359⟩,⟨Z1335,(R Z4828 u72 72),(R Z7683 u88 88),Z1335⟩,⟨Z2178,(R Z5550 u127 127),Z2178,Z2178⟩,⟨(R u64 Z2860 64),(R Z6356 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z564,Z4236,(R Z7125 u28 28),Z564⟩,⟨(R u93 Z1487 93),Z5095,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2312 45),Z5670,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3169 64),(R Z6514 u28 28),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z927,Z4514,(R (R Z7332 u28 28) u88 88),Z927⟩,⟨Z1733,Z5213,Z1733,Z1733⟩,⟨(R u49 Z2499 49),Z5797,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3454,Z6728,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3531,(R Z6768 u28 28),(R u65 Z23 65)⟩,⟨(R u20 Z990 20),(R Z4552 u127 127),(R Z7375 u104 104),(R u20 Z990 20)⟩,⟨Z1819,Z5256,Z1819,Z1819⟩,⟨(R u49 Z2526 49),(R Z5846 u127 127),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3737,(R Z6859 u104 104),Z244⟩,⟨Z1193,(R Z4755 u72 72),(R (R Z7570 u88 88) u104 104),Z1193⟩,⟨(R (R u103 Z2025 103) u104 104),Z5468,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2773,Z6074,Z2773,Z2773⟩⟩,⟨⟨Z455,(R Z4027 u72 72),Z7002,Z455⟩,⟨Z1380,(R Z4854 u72 72),(R Z7736 u98 98),Z1380⟩,⟨Z2225,(R Z5586 u127 127),Z2225,Z2225⟩,⟨(R u60 Z2962 60),(R Z6408 u28 28),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z693 u16 16),Z4343,(R Z7215 u88 88),(R Z693 u16 16)⟩,⟨(R u29 Z1508 29),(R Z5126 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2333 45),Z5713,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z6580,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,Z6801,(R u1 Z42 1)⟩,⟨(R u29 Z1051 29),Z4604,Z7498,(R u29 Z1051 29)⟩,⟨Z1835,Z5279,Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z5962,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z292,Z3818,Z6903,Z292⟩,⟨(R u20 Z1212 20),(R Z4774 u72 72),Z7619,(R u20 Z1212 20)⟩,⟨(R Z2052 u39 39),Z5499,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2809,(R Z6140 u104 104),Z2809,Z2809⟩⟩,⟨⟨(R Z507 u76 76),Z4147,Z7054,(R Z507 u76 76)⟩,⟨Z1401,(R Z4884 u72 72),(R Z7771 u104 104),Z1401⟩,⟨(R u12 Z2251 12),(R Z5616 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u60 Z3006 60),(R (R Z6449 u28 28) u88 88),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4418 u127 127),(R Z7251 u98 98),(R u80 Z756 80)⟩,⟨(R u29 Z1556 29),Z5148,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2365 109),Z5741,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R Z6624 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,(R Z6822 u88 88),(R u1 Z104 1)⟩,⟨Z1119,Z4667,(R Z7516 u28 28),Z1119⟩,⟨(R (R Z1870 u98 98) u104 104),Z5308,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u60 (R u20 Z2646 20) 60),Z6002,(R u60 (R u20 Z2646 20) 60),(R u60 (R u20 Z2646 20) 60)⟩⟩,⟨⟨(R Z325 u39 39),Z3874,Z6930,(R Z325 u39 39)⟩,⟨(R u93 Z1287 93),(R Z4808 u72 72),(R (R Z7652 u88 88) u104 104),(R u93 Z1287 93)⟩,⟨Z2151,Z5533,Z2151,Z2151⟩,⟨Z2846,(R Z6250 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z550,(R Z4188 u127 127),(R (R Z7107 u28 28) u88 88),Z550⟩,⟨(R u29 Z1468 29),Z5061,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z5646 u127 127),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u60 Z3060 60),(R Z6482 u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4474,Z7290,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1638 80),Z5178,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u64 Z2443 64),Z5772,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3395,Z6704,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3690,(R (R Z6840 u98 98) u104 104),(R u12 Z159 12)⟩,⟨Z1148,Z4704,(R Z7540 u104 104),Z1148⟩,⟨Z1948,Z5444,Z1948,Z1948⟩,⟨Z2734,Z6036,Z2734,Z2734⟩⟩,⟨⟨Z366,(R Z3990 u72 72),(R (R Z6974 u88 88) u104 104),Z366⟩,⟨Z1343,(R Z4833 u72 72),(R (R Z7697 u28 28) u104 104),Z1343⟩,⟨(R Z2187 u98 98),Z5555,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6366,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u12 Z580 12),Z4246,Z7165,(R u12 Z580 12)⟩,⟨(R u93 Z1491 93),Z5100,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2316 109),Z5676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3207 u128 128),(R Z6536 u98 98),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z932 u84 84),Z4519,(R Z7340 u88 88),(R Z932 u84 84)⟩,⟨Z1737,(R Z5221 u127 127),Z1737,Z1737⟩,⟨(R u113 Z2508 113),Z5802,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z6734,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3540,Z6772,(R u65 Z27 65)⟩,⟨(R u20 Z996 20),Z4563,Z7386,(R u20 Z996 20)⟩,⟨Z1823,Z5263,Z1823,Z1823⟩,⟨(R u49 Z2532 49),Z5853,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z251,Z3756,Z6864,Z251⟩,⟨(R Z1198 u88 88),(R Z4759 u72 72),(R Z7575 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2029 103),Z5474,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2777,Z6082,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z471 12),(R Z4034 u72 72),(R Z7013 u104 104),(R u12 Z471 12)⟩,⟨(R Z1384 u28 28),(R Z4859 u72 72),(R (R Z7742 u98 98) u104 104),(R Z1384 u28 28)⟩,⟨Z2237,Z5601,Z2237,Z2237⟩,⟨Z2982,Z6416,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z708 80),Z4362,(R (R Z7230 u88 88) u104 104),(R u80 Z708 80)⟩,⟨(R u93 Z1528 93),Z5132,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z5719,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3280 64),Z6596,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R Z6807 u28 28),(R u65 Z63 65)⟩,⟨(R u93 Z1082 93),Z4615,(R Z7503 u88 88),(R u93 Z1082 93)⟩,⟨Z1839,(R Z5284 u127 127),Z1839,Z1839⟩,⟨(R u113 Z2602 113),Z5978,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3824,Z6908,(R Z296 u72 72)⟩,⟨Z1216,(R Z4779 u72 72),(R (R (R Z7635 u28 28) u88 88) u104 104),Z1216⟩,⟨Z2083,(R Z5505 u127 127),Z2083,Z2083⟩,⟨(R u103 Z2816 103),Z6182,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z511 u76 76),Z4156,Z7082,(R Z511 u76 76)⟩,⟨Z1407,(R Z4889 u72 72),Z7789,Z1407⟩,⟨(R u12 Z2257 12),Z5621,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3041,(R (R Z6454 u88 88) u98 98),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z806 80),Z4426,Z7262,(R u80 Z806 80)⟩,⟨(R u29 Z1566 29),Z5155,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2385 45),(R Z5746 u127 127),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z6638,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3649,(R Z6826 u88 88),(R u65 Z118 65)⟩,⟨Z1128,Z4675,(R Z7522 u98 98),Z1128⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5422,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2675 u124 124),Z6010,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z343,Z3878,(R Z6949 u98 98),Z343⟩,⟨Z1304,(R Z4815 u72 72),(R (R Z7663 u88 88) u104 104),Z1304⟩,⟨Z2159,Z5538,Z2159,Z2159⟩,⟨(R u64 Z2851 64),(R Z6264 u104 104),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z556,Z4211,(R Z7111 u88 88),Z556⟩,⟨(R u29 Z1473 29),Z5068,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),Z5653,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 (R u60 Z3069 60) 64),(R (R Z6494 u28 28) u98 98),(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4490,Z7311,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5183,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u80 Z2468 80),Z5777,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3432,(R Z6719 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3710,(R Z6844 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z1155,(R Z4708 u127 127),(R Z7544 u104 104),Z1155⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5453 u127 127),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2750,Z6050,Z2750,Z2750⟩⟩,⟨⟨(R Z375 u16 16),(R Z3998 u72 72),(R Z6980 u88 88),(R Z375 u16 16)⟩,⟨Z1348,(R Z4839 u72 72),(R (R Z7706 u28 28) u104 104),Z1348⟩,⟨Z2198,Z5568,Z2198,Z2198⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z6374,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z4252 u127 127),(R Z7178 u98 98),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1495 93),Z5106,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2320 109),Z5694,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3237,(R Z6543 u98 98),Z3237,Z3237⟩⟩,⟨⟨(R u20 Z941 20),Z4531,(R (R Z7345 u28 28) u104 104),(R u20 Z941 20)⟩,⟨(R Z1788 u39 39),(R Z5234 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2512 113),Z5807,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R Z6740 u104 104),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,(R Z6753 u28 28),(R u1 Z4 1)⟩,⟨Z981,Z4539,(R Z7356 u98 98),Z981⟩,⟨Z1799,Z5245,Z1799,Z1799⟩,⟨(R u113 Z2517 113),(R Z5816 u127 127),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z218,Z3718,Z6850,Z218⟩,⟨Z1170,(R Z4720 u127 127),Z7553,Z1170⟩,⟨(R u103 Z2015 103),Z5459,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2763,(R Z6064 u98 98),Z2763,Z2763⟩⟩,⟨⟨(R u1 Z408 1),(R Z4007 u72 72),(R Z6986 u28 28),(R u1 Z408 1)⟩,⟨Z1355,(R Z4845 u72 72),(R Z7716 u28 28),Z1355⟩,⟨Z2212,Z5575,Z2212,Z2212⟩,⟨(R u113 Z2933 113),Z6384,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4326,(R Z7203 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1500,Z5117,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z5703,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),(R Z6552 u98 98),(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R Z6794 u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z1008 20),Z4583,(R Z7491 u98 98),(R u20 Z1008 20)⟩,⟨Z1828,Z5270,Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R Z5862 u127 127),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z267,Z3763,Z6876,Z267⟩,⟨Z1204,(R Z4766 u72 72),(R Z7588 u98 98),Z1204⟩,⟨Z2045,(R Z5480 u127 127),Z2045,Z2045⟩,⟨Z2782,Z6116,Z2782,Z2782⟩⟩,⟨⟨Z492,(R (R Z4046 u72 72) u127 127),Z7025,Z492⟩,⟨Z1391,(R (R Z4867 u72 72) u127 127),(R Z7749 u98 98),Z1391⟩,⟨Z2242,(R Z5607 u127 127),Z2242,Z2242⟩,⟨(R Z2993 u124 124),Z6428,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z722,Z4370,(R Z7239 u28 28),Z722⟩,⟨(R u93 Z1533 93),Z5139,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2358 109),Z5732,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3288 64),(R Z6610 u104 104),(R u64 Z3288 64),(R u64 Z3288 64)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3617,Z6813,(R Z87 u98 98)⟩,⟨Z1107,(R Z4620 u127 127),(R Z7508 u88 88),Z1107⟩,⟨Z1854,Z5298,Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R Z5988 u28 28),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z303,Z3856,Z6914,Z303⟩,⟨Z1225,(R Z4800 u72 72),(R (R Z7640 u28 28) u88 88),Z1225⟩,⟨(R u109 Z2116 109),Z5519,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2829 103),Z6210,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z517 12),Z4175,(R Z7087 u104 104),(R u12 Z517 12)⟩,⟨Z1412,(R Z4896 u72 72),(R Z7810 u104 104),Z1412⟩,⟨Z2269,(R Z5637 u127 127),Z2269,Z2269⟩,⟨(R Z3049 u124 124),(R (R Z6464 u88 88) u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4451,Z7275,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1581 93),Z5161,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z5755,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,Z6656,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3671,(R Z6832 u28 28),(R u65 Z129 65)⟩,⟨Z1141,(R Z4692 u127 127),(R Z7528 u98 98),Z1141⟩,⟨Z1931,Z5433,Z1931,Z1931⟩,⟨(R u49 Z2682 49),Z6022,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z354,Z3886,Z6955,Z354⟩,⟨(R Z1330 u28 28),(R Z4824 u72 72),(R Z7674 u88 88),(R Z1330 u28 28)⟩,⟨Z2172,Z5546,Z2172,Z2172⟩,⟨(R u64 Z2857 64),Z6350,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z561 u76 76),Z4231,(R (R Z7120 u28 28) u104 104),(R Z561 u76 76)⟩,⟨(R u93 Z1484 93),Z5091,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z5663,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6504 u28 28) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z901,Z4506,(R Z7320 u88 88),Z901⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5192 u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2494 49),(R Z5785 u127 127),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3439,Z6724,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3527,Z6758,(R u65 Z20 65)⟩,⟨(R Z985 u84 84),Z4548,(R Z7370 u104 104),(R Z985 u84 84)⟩,⟨(R u103 Z1810 103),Z5252,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2522,(R Z5842 u127 127),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z232 65),Z3724,(R Z6856 u104 104),(R u65 Z232 65)⟩,⟨Z1187,(R Z4751 u72 72),Z7562,Z1187⟩,⟨(R u103 Z2022 103),Z5464,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2770,(R Z6070 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R Z4015 u72 72),(R (R Z6993 u98 98) u104 104),(R u65 Z446 65)⟩,⟨Z1359,(R Z4850 u72 72),(R (R Z7733 u98 98) u104 104),Z1359⟩,⟨Z2222,(R Z5580 u127 127),Z2222,Z2222⟩,⟨Z2946,(R Z6402 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R Z7207 u104 104),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2330 45),Z5710,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3273 64),(R Z6564 u98 98),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R Z6798 u104 104),(R u1 Z39 1)⟩,⟨Z1042,Z4595,Z7495,Z1042⟩,⟨Z1832,Z5275,Z1832,Z1832⟩,⟨(R u49 Z2577 49),(R Z5871 u127 127),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z283,Z3813,(R Z6893 u104 104),Z283⟩,⟨(R u20 Z1208 20),(R Z4771 u72 72),(R Z7597 u104 104),(R u20 Z1208 20)⟩,⟨Z2049,Z5494,Z2049,Z2049⟩,⟨Z2786,(R Z6126 u28 28),Z2786,Z2786⟩⟩,⟨⟨Z504,Z4130,(R Z7041 u88 88),Z504⟩,⟨Z1395,(R Z4872 u72 72),(R Z7761 u98 98),Z1395⟩,⟨(R u12 Z2246 12),Z5612,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2998 u124 124),Z6440,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),Z4404,(R Z7248 u98 98),(R Z747 u16 16)⟩,⟨Z1553,Z5144,Z1553,Z1553⟩,⟨(R u109 Z2362 109),(R Z5737 u127 127),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3320,(R Z6618 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R (R Z6819 u88 88) u98 98),(R u1 Z100 1)⟩,⟨Z1116,Z4656,(R Z7513 u28 28),Z1116⟩,⟨(R (R Z1867 u98 98) u104 104),Z5303,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u113 Z2617 113),Z5996,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3866,(R Z6921 u28 28),(R Z322 u39 39)⟩,⟨(R u29 Z1261 29),(R Z4804 u72 72),(R (R Z7645 u88 88) u98 98),(R u29 Z1261 29)⟩,⟨Z2133,Z5527,Z2133,Z2133⟩,⟨Z2843,Z6238,Z2843,Z2843⟩⟩,⟨⟨(R u12 Z522 12),Z4184,Z7093,(R u12 Z522 12)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R Z4903 u72 72) u127 127),Z7830,(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5642 u127 127),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u60 Z3055 60),(R Z6474 u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4466 u127 127),Z7281,(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1593 93),Z5174,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),(R Z5760 u127 127),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3392,Z6668,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3677,(R Z6836 u28 28),(R u12 Z146 12)⟩,⟨(R Z1145 u88 88),Z4701,Z7533,(R Z1145 u88 88)⟩,⟨Z1943,Z5438,Z1943,Z1943⟩,⟨(R u113 Z2719 113),Z6033,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z360,(R Z3980 u72 72),(R Z6963 u104 104),Z360⟩,⟨Z1336,(R Z4829 u72 72),(R (R Z7688 u28 28) u98 98),Z1336⟩,⟨(R Z2183 u98 98),Z5552,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2863,(R Z6358 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u12 Z567 12),Z4238,(R Z7126 u28 28),(R u12 Z567 12)⟩,⟨(R u93 Z1488 93),Z5096,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2313 109),(R Z5671 u127 127),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3183,(R Z6518 u28 28),Z3183,Z3183⟩⟩,⟨⟨Z929,Z4515,(R (R Z7335 u88 88) u104 104),Z929⟩,⟨Z1734,Z5215,Z1734,Z1734⟩,⟨(R u49 Z2505 49),Z5798,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z6729,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3533,(R Z6769 u98 98),(R u65 Z24 65)⟩,⟨(R u20 Z992 20),Z4553,Z7377,(R u20 Z992 20)⟩,⟨Z1820,(R Z5257 u127 127),Z1820,Z1820⟩,⟨(R u49 Z2528 49),Z5848,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z247,Z3738,(R Z6860 u104 104),Z247⟩,⟨(R Z1195 u88 88),(R Z4756 u72 72),(R Z7571 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u103 Z2026 103) u104 104),Z5469,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2774,Z6075,Z2774,Z2774⟩⟩,⟨⟨Z459,(R Z4028 u72 72),(R Z7009 u104 104),Z459⟩,⟨(R Z1381 u28 28),(R Z4855 u72 72),(R Z7738 u98 98),(R Z1381 u28 28)⟩,⟨Z2230,Z5593,Z2230,Z2230⟩,⟨Z2965,(R Z6410 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R Z694 u16 16),Z4350,Z7224,(R Z694 u16 16)⟩,⟨(R u29 Z1509 29),Z5127,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2334 45),Z5715,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 (R u60 Z3277 60) 64),Z6584,(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3591,Z6802,(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4606,Z7499,(R u93 Z1070 93)⟩,⟨Z1836,Z5280,Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z5966,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z293,Z3821,Z6904,Z293⟩,⟨(R u20 Z1213 20),(R Z4775 u72 72),Z7620,(R u20 Z1213 20)⟩,⟨(R Z2053 u39 39),Z5501,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2810 u39 39),Z6148,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z508 u76 76),Z4151,(R Z7056 u88 88),(R Z508 u76 76)⟩,⟨Z1402,(R Z4885 u72 72),(R Z7773 u104 104),Z1402⟩,⟨(R u60 (R u12 Z2252 12) 60),Z5618,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨(R u60 Z3009 60),(R (R Z6450 u28 28) u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4419 u127 127),(R Z7252 u98 98),(R u80 Z757 80)⟩,⟨(R u29 Z1557 29),Z5150,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2381,(R Z5742 u127 127),Z2381,Z2381⟩,⟨Z3333,Z6630,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R Z6823 u88 88),(R u65 Z115 65)⟩,⟨Z1120,Z4668,(R Z7518 u28 28),Z1120⟩,⟨Z1871,(R Z5309 u127 127),Z1871,Z1871⟩,⟨(R u60 (R u20 Z2648 20) 60),Z6004,(R u60 (R u20 Z2648 20) 60),(R u60 (R u20 Z2648 20) 60)⟩⟩,⟨⟨Z340,Z3875,Z6946,Z340⟩,⟨(R u93 Z1292 93),(R Z4809 u72 72),(R Z7657 u88 88),(R u93 Z1292 93)⟩,⟨Z2156,Z5535,Z2156,Z2156⟩,⟨(R u64 Z2848 64),(R Z6254 u98 98),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z551,Z4194,(R (R Z7108 u88 88) u98 98),Z551⟩,⟨(R u29 Z1469 29),Z5064,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2297 45),Z5648,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R Z6484 u88 88),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4478,Z7307,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1644 80),Z5179,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u64 Z2449 64),(R Z5773 u127 127),(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3397,Z6713,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z161 12) 20),Z3691,(R Z6841 u98 98),(R u20 (R u12 Z161 12) 20)⟩,⟨Z1149,(R Z4705 u127 127),(R Z7541 u104 104),Z1149⟩,⟨Z1949,Z5445,Z1949,Z1949⟩,⟨Z2744,Z6038,Z2744,Z2744⟩⟩,⟨⟨Z369,(R Z3991 u72 72),(R Z6975 u88 88),Z369⟩,⟨Z1344,(R Z4834 u72 72),(R Z7698 u28 28),Z1344⟩,⟨(R Z2188 u98 98),Z5557,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R Z2889 u88 88) u104 104),Z6368,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4247,Z7174,(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1492 93),(R Z5101 u127 127),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2317 109),(R Z5679 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3208 u128 128),(R (R Z6538 u98 98) u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4526,(R Z7341 u88 88),(R Z933 u84 84)⟩,⟨Z1765,Z5224,Z1765,Z1765⟩,⟨(R u113 Z2509 113),Z5803,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z6735,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3542,Z6773,(R u65 Z28 65)⟩,⟨(R u20 Z999 20),Z4567,Z7390,(R u20 Z999 20)⟩,⟨Z1824,Z5264,Z1824,Z1824⟩,⟨(R u113 Z2549 113),Z5855,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z255,Z3758,Z6866,Z255⟩,⟨(R Z1199 u88 88),(R Z4761 u72 72),(R Z7576 u88 88),(R Z1199 u88 88)⟩,⟨Z2041,Z5475,Z2041,Z2041⟩,⟨Z2778,Z6084,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z472 12),(R Z4036 u72 72),(R Z7014 u104 104),(R u12 Z472 12)⟩,⟨(R Z1385 u28 28),(R Z4862 u72 72),(R (R Z7743 u98 98) u104 104),(R Z1385 u28 28)⟩,⟨Z2238,Z5602,Z2238,Z2238⟩,⟨Z2989,(R Z6418 u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u80 Z709 80),Z4364,(R Z7231 u88 88),(R u80 Z709 80)⟩,⟨(R u93 Z1529 93),Z5133,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2338 45),Z5720,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z6602 u104 104),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R Z6808 u98 98),(R u65 Z64 65)⟩,⟨(R u93 Z1083 93),Z4616,(R (R Z7504 u88 88) u104 104),(R u93 Z1083 93)⟩,⟨Z1840,Z5293,Z1840,Z1840⟩,⟨(R u113 Z2603 113),Z5980,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3825,(R Z6909 u104 104),(R Z297 u72 72)⟩,⟨Z1217,(R Z4780 u72 72),(R (R Z7636 u28 28) u88 88),Z1217⟩,⟨(R u45 Z2084 45),(R Z5508 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2817,(R Z6186 u88 88),Z2817,Z2817⟩⟩,⟨⟨Z512,Z4163,(R Z7083 u88 88),Z512⟩,⟨Z1408,(R Z4890 u72 72),(R Z7797 u104 104),Z1408⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z5624 u127 127),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3045,(R (R Z6456 u88 88) u98 98),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z807 80),Z4427,(R Z7265 u104 104),(R u80 Z807 80)⟩,⟨(R u29 Z1567 29),(R Z5156 u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2386 45),Z5748,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3361,Z6644,Z3361,Z3361⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3651,(R Z6827 u88 88),(R u65 Z125 65)⟩,⟨Z1131,Z4679,(R (R Z7523 u98 98) u104 104),Z1131⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5425,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6012,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3879,Z6950,(R u103 Z344 103)⟩,⟨Z1307,(R Z4817 u72 72),(R (R Z7664 u88 88) u104 104),Z1307⟩,⟨Z2160,Z5540,Z2160,Z2160⟩,⟨Z2852,Z6270,Z2852,Z2852⟩⟩,⟨⟨Z557,Z4215,(R Z7112 u88 88),Z557⟩,⟨(R u29 Z1474 29),Z5069,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2301 45),Z5657,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u60 (R Z3076 u28 28) 60),(R (R Z6496 u28 28) u98 98),(R u60 (R Z3076 u28 28) 60),(R u60 (R Z3076 u28 28) 60)⟩⟩,⟨⟨Z883,Z4494,(R Z7312 u104 104),Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5185,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u80 Z2474 80),(R Z5778 u127 127),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3433,(R Z6720 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3712,(R Z6845 u98 98),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1158,Z4714,Z7546,Z1158⟩,⟨(R (R Z1973 u98 98) u104 104),Z5454,(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2754,(R Z6054 u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z377 u16 16),(R Z3999 u72 72),(R (R Z6982 u28 28) u98 98),(R Z377 u16 16)⟩,⟨Z1349,(R Z4840 u72 72),(R (R Z7707 u28 28) u104 104),Z1349⟩,⟨Z2199,Z5570,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z6375,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4314,Z7179,(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),Z5109,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R Z5697 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),(R Z6544 u98 98),(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩,⟨⟨(R u20 Z942 20),Z4534,(R Z7346 u28 28),(R u20 Z942 20)⟩,⟨Z1789,Z5237,Z1789,Z1789⟩,⟨(R u113 Z2513 113),Z5809,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z6741,Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3506,(R Z6754 u98 98),(R u1 Z8 1)⟩,⟨Z982,Z4540,(R Z7357 u98 98),Z982⟩,⟨Z1800,Z5247,Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z5838,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3719,Z6851,(R u65 Z221 65)⟩,⟨Z1172,(R Z4730 u127 127),Z7554,Z1172⟩,⟨(R u103 Z2016 103),Z5460,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2764,Z6066,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R Z4011 u72 72),(R Z6987 u28 28),(R u65 Z434 65)⟩,⟨Z1356,(R Z4847 u72 72),(R Z7720 u28 28),Z1356⟩,⟨Z2217,(R Z5576 u127 127),Z2217,Z2217⟩,⟨(R u113 Z2934 113),Z6386,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4327,(R Z7204 u28 28),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z5118,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R Z5704 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u60 Z3270 60) 64),(R Z6554 u98 98),(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3568,(R Z6795 u28 28),(R u65 Z34 65)⟩,⟨(R (R u20 Z1010 20) u28 28),Z4584,Z7492,(R (R u20 Z1010 20) u28 28)⟩,⟨Z1829,Z5271,Z1829,Z1829⟩,⟨(R u113 Z2557 113),Z5864,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z270,Z3765,Z6887,Z270⟩,⟨Z1205,(R (R Z4767 u72 72) u127 127),(R (R Z7589 u98 98) u104 104),Z1205⟩,⟨Z2046,Z5489,Z2046,Z2046⟩,⟨Z2783,Z6120,Z2783,Z2783⟩⟩,⟨⟨Z495,(R (R Z4047 u72 72) u127 127),Z7029,Z495⟩,⟨Z1392,(R Z4869 u72 72),(R Z7752 u98 98),Z1392⟩,⟨Z2243,Z5608,Z2243,Z2243⟩,⟨(R Z2994 u124 124),Z6430,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z724,Z4374,(R (R Z7240 u28 28) u104 104),Z724⟩,⟨(R u93 Z1534 93),Z5141,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2359 109),Z5733,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,(R Z6612 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z6814,Z88⟩,⟨Z1108,Z4651,(R Z7509 u88 88),Z1108⟩,⟨Z1864,Z5299,Z1864,Z1864⟩,⟨(R u113 Z2614 113),(R Z5990 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z305,Z3860,Z6915,Z305⟩,⟨Z1254,(R Z4801 u72 72),(R (R Z7641 u28 28) u88 88),Z1254⟩,⟨(R u109 Z2121 109),(R Z5520 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u103 Z2832 103),Z6212,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u12 Z518 12),Z4176,Z7088,(R u12 Z518 12)⟩,⟨Z1440,(R (R Z4897 u72 72) u127 127),Z7820,Z1440⟩,⟨Z2270,Z5638,Z2270,Z2270⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z6466 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4452,Z7276,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5163,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5756,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3384,Z6658,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3672,(R Z6833 u28 28),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),Z4694,(R Z7529 u98 98),(R Z1142 u88 88)⟩,⟨Z1936,Z5434,Z1936,Z1936⟩,⟨(R u113 Z2708 113),Z6024,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,Z3887,Z6956,Z356⟩,⟨Z1332,(R (R Z4825 u72 72) u127 127),(R Z7675 u88 88),Z1332⟩,⟨Z2174,Z5547,Z2174,Z2174⟩,⟨(R u64 Z2858 64),Z6352,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z562 u76 76),Z4234,(R Z7121 u28 28),(R Z562 u76 76)⟩,⟨(R u93 Z1485 93),Z5092,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2308 45),Z5667,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6510 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,(R Z4510 u127 127),(R Z7321 u28 28),Z908⟩,⟨Z1723,Z5211,Z1723,Z1723⟩,⟨(R u49 Z2495 49),(R Z5788 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3451,Z6725,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3528,Z6761,(R u65 Z21 65)⟩,⟨(R Z986 u84 84),(R Z4550 u127 127),(R Z7371 u104 104),(R Z986 u84 84)⟩,⟨Z1815,Z5253,Z1815,Z1815⟩,⟨(R u49 Z2524 49),Z5843,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3733,(R Z6857 u104 104),(R u65 Z233 65)⟩,⟨Z1190,(R Z4753 u72 72),(R (R Z7567 u28 28) u88 88),Z1190⟩,⟨(R u103 Z2023 103),Z5466,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2771,(R Z6072 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z447 65),(R Z4016 u72 72),(R Z6994 u98 98),(R u65 Z447 65)⟩,⟨Z1360,(R Z4852 u72 72),(R Z7734 u98 98),Z1360⟩,⟨Z2223,Z5582,Z2223,Z2223⟩,⟨(R u60 Z2958 60),(R Z6404 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z671,Z4335,Z7212,Z671⟩,⟨(R u29 Z1506 29),Z5123,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2331 45),Z5711,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3274 64),(R Z6572 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,Z6799,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),Z4599,Z7496,(R u29 Z1044 29)⟩,⟨Z1833,(R Z5276 u127 127),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z5954,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z290,Z3816,Z6894,Z290⟩,⟨Z1209,(R Z4772 u72 72),(R Z7606 u104 104),Z1209⟩,⟨Z2050,Z5497,Z2050,Z2050⟩,⟨Z2787,(R Z6130 u98 98),Z2787,Z2787⟩⟩,⟨⟨Z505,Z4132,(R Z7042 u28 28),Z505⟩,⟨Z1396,(R Z4874 u72 72),(R Z7769 u104 104),Z1396⟩,⟨(R u12 Z2249 12),Z5613,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2999,Z6442,Z2999,Z2999⟩⟩,⟨⟨(R Z748 u16 16),Z4406,(R (R Z7249 u98 98) u104 104),(R Z748 u16 16)⟩,⟨(R u29 Z1554 29),Z5146,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2363 109),Z5738,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3325,(R Z6620 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R Z6820 u88 88),(R u1 Z101 1)⟩,⟨Z1117,Z4659,(R (R Z7514 u28 28) u104 104),Z1117⟩,⟨(R Z1868 u98 98),Z5305,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2628,(R Z5998 u104 104),Z2628,Z2628⟩⟩,⟨⟨(R Z323 u39 39),Z3868,(R Z6924 u104 104),(R Z323 u39 39)⟩,⟨(R u93 Z1281 93),(R Z4806 u72 72),(R (R Z7646 u88 88) u98 98),(R u93 Z1281 93)⟩,⟨Z2136,(R Z5531 u127 127),Z2136,Z2136⟩,⟨Z2844,Z6242,Z2844,Z2844⟩⟩,⟨⟨Z531,(R Z4186 u127 127),(R Z7095 u88 88),Z531⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5058,Z7835,(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2292 u76 76) u124 124),Z5643,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3057 60) 64),(R Z6476 u88 88),(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4467 u127 127),Z7284,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1606,Z5176,Z1606,Z1606⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5769,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3393,Z6674,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z149 12) 20),Z3679,(R Z6837 u28 28),(R u20 (R u12 Z149 12) 20)⟩,⟨Z1146,Z4702,Z7534,Z1146⟩,⟨Z1945,Z5439,Z1945,Z1945⟩,⟨(R u113 Z2720 113),Z6034,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z363,(R Z3982 u72 72),(R (R Z6971 u28 28) u88 88),Z363⟩,⟨Z1337,(R Z4831 u72 72),(R (R (R Z7689 u28 28) u98 98) u104 104),Z1337⟩,⟨(R Z2184 u98 98),Z5553,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2867,(R Z6362 u98 98),Z2867,Z2867⟩⟩,⟨⟨(R u12 Z569 12),Z4239,(R Z7145 u104 104),(R u12 Z569 12)⟩,⟨(R u93 Z1489 93),Z5097,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),Z5674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3205 u128 128),(R Z6525 u28 28),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4516,(R Z7336 u88 88),(R Z930 u84 84)⟩,⟨Z1735,Z5217,Z1735,Z1735⟩,⟨(R u113 Z2506 113),Z5800,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z6731,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6770,(R u65 Z25 65)⟩,⟨(R u20 Z993 20),Z4555,Z7381,(R u20 Z993 20)⟩,⟨Z1821,Z5258,Z1821,Z1821⟩,⟨(R u49 Z2529 49),(R Z5849 u127 127),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z249,Z3739,(R Z6861 u104 104),Z249⟩,⟨(R Z1196 u88 88),(R Z4757 u72 72),(R Z7572 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5471,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2775,Z6078,Z2775,Z2775⟩⟩,⟨⟨(R u12 Z460 12),(R Z4031 u72 72),(R Z7010 u104 104),(R u12 Z460 12)⟩,⟨(R Z1382 u28 28),(R Z4857 u72 72),(R Z7739 u98 98),(R Z1382 u28 28)⟩,⟨Z2235,(R Z5597 u127 127),Z2235,Z2235⟩,⟨Z2978,(R Z6412 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R Z695 u16 16),Z4352,Z7225,(R Z695 u16 16)⟩,⟨(R u29 Z1510 29),Z5128,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2335 45),(R Z5716 u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3278 64),Z6588,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3593,Z6803,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4607,(R (R Z7501 u28 28) u88 88),(R u93 Z1076 93)⟩,⟨Z1837,Z5281,Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z5974,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3822,(R Z6905 u88 88),(R Z294 u72 72)⟩,⟨(R u20 Z1214 20),(R Z4777 u72 72),Z7625,(R u20 Z1214 20)⟩,⟨(R Z2055 u39 39),(R Z5502 u127 127),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2811 u39 39),Z6150,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R Z509 u76 76),Z4154,(R Z7057 u28 28),(R Z509 u76 76)⟩,⟨Z1404,(R Z4887 u72 72),(R Z7774 u104 104),Z1404⟩,⟨(R u60 Z2254 60),Z5619,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3018,(R (R Z6451 u28 28) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z758 80),(R Z4420 u127 127),(R Z7254 u98 98),(R u80 Z758 80)⟩,⟨(R u29 Z1564 29),Z5152,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2382,Z5743,Z2382,Z2382⟩,⟨Z3335,Z6632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R Z6824 u88 88),(R u65 Z116 65)⟩,⟨Z1121,(R Z4670 u127 127),(R Z7519 u28 28),Z1121⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5312 u127 127),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,Z6006,Z2660,Z2660⟩⟩,⟨⟨(R u103 Z341 103),Z3876,(R Z6947 u88 88),(R u103 Z341 103)⟩,⟨(R u93 Z1293 93),(R Z4811 u72 72),(R (R Z7660 u88 88) u104 104),(R u93 Z1293 93)⟩,⟨Z2157,Z5536,Z2157,Z2157⟩,⟨(R u64 Z2849 64),Z6258,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z554,Z4198,(R Z7109 u88 88),Z554⟩,⟨(R u29 Z1470 29),Z5066,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z5649 u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z6486 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4479,(R Z7308 u88 88),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5181,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u64 Z2452 64),Z5774,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3399,Z6714,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3707,(R Z6842 u98 98),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1151,(R Z4706 u127 127),(R Z7542 u104 104),Z1151⟩,⟨Z1960,Z5448,Z1960,Z1960⟩,⟨Z2748,Z6046,Z2748,Z2748⟩⟩,⟨⟨Z372,(R Z3992 u72 72),(R Z6976 u88 88),Z372⟩,⟨Z1345,(R Z4836 u72 72),(R Z7703 u28 28),Z1345⟩,⟨Z2189,(R Z5558 u127 127),Z2189,Z2189⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),(R Z6370 u104 104),(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4250 u127 127),(R Z7176 u88 88),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5103,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),Z5688,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3209,(R (R Z6540 u98 98) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z934,Z4527,(R (R Z7343 u28 28) u98 98),Z934⟩,⟨(R Z1786 u39 39),Z5228,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2510 113),Z5805,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,(R Z6736 u88 88),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,Z6776,(R u65 Z29 65)⟩,⟨(R u20 Z1001 20),Z4571,Z7393,(R u20 Z1001 20)⟩,⟨Z1825,Z5266,Z1825,Z1825⟩,⟨(R u113 Z2550 113),(R Z5856 u127 127),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3759,Z6869,Z261⟩,⟨Z1200,(R Z4762 u72 72),(R (R Z7580 u28 28) u104 104),Z1200⟩,⟨Z2042,Z5476,Z2042,Z2042⟩,⟨Z2779,Z6086,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z475 12),(R Z4042 u72 72),Z7016,(R u12 Z475 12)⟩,⟨Z1388,(R Z4863 u72 72),(R (R Z7745 u98 98) u104 104),Z1388⟩,⟨Z2239,Z5603,Z2239,Z2239⟩,⟨Z2990,(R Z6420 u104 104),Z2990,Z2990⟩⟩,⟨⟨(R u80 Z710 80),(R Z4366 u127 127),(R Z7234 u88 88),(R u80 Z710 80)⟩,⟨(R u93 Z1530 93),Z5134,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2339 45),Z5721,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z6604 u104 104),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R Z6810 u104 104),(R u65 Z66 65)⟩,⟨Z1091,(R Z4617 u127 127),(R Z7505 u88 88),Z1091⟩,⟨Z1842,Z5294,Z1842,Z1842⟩,⟨(R u113 Z2604 113),(R Z5982 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z298,Z3830,Z6910,Z298⟩,⟨(R u20 Z1218 20),(R Z4782 u72 72),(R (R Z7637 u28 28) u88 88),(R u20 Z1218 20)⟩,⟨(R u45 Z2090 45),Z5510,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u103 Z2819 103),(R Z6190 u28 28),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z513 12),Z4167,(R Z7084 u28 28),(R u12 Z513 12)⟩,⟨Z1409,(R Z4892 u72 72),(R Z7798 u104 104),Z1409⟩,⟨(R u12 Z2260 12),Z5633,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z6458 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z813 80),Z4434,(R Z7266 u104 104),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),Z5158,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2394 45),(R Z5749 u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3366,Z6646,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R (R Z6829 u28 28) u98 98),(R u65 Z126 65)⟩,⟨Z1138,Z4686,(R Z7524 u98 98),Z1138⟩,⟨Z1924,Z5426,Z1924,Z1924⟩,⟨(R (R Z2678 u84 84) u124 124),Z6014,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3880,(R Z6951 u104 104),(R u103 Z345 103)⟩,⟨Z1327,(R Z4819 u72 72),(R Z7667 u88 88),Z1327⟩,⟨Z2162,(R Z5541 u127 127),Z2162,Z2162⟩,⟨(R u64 Z2854 64),Z6272,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z558,Z4216,(R Z7113 u88 88),Z558⟩,⟨(R u29 Z1476 29),(R Z5072 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2302 45),Z5658,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6498 u28 28),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u20 Z894 20),Z4495,Z7313,(R u20 Z894 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5186 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2482 u104 104) u128 128),Z5781,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3434,(R Z6721 u98 98),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3713,(R Z6846 u98 98),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1161,Z4716,Z7547,Z1161⟩,⟨(R Z1974 u104 104),Z5455,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2757,(R Z6056 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z378 u16 16),(R Z4002 u72 72),(R Z6983 u28 28),(R Z378 u16 16)⟩,⟨Z1352,(R Z4842 u72 72),(R (R Z7709 u28 28) u104 104),Z1352⟩,⟨Z2209,(R Z5571 u127 127),Z2209,Z2209⟩,⟨(R u113 Z2921 113),Z6378,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4316,(R Z7180 u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1497 93),Z5110,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z5698,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3266 64),(R Z6546 u98 98),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨Z962,Z4535,(R Z7350 u28 28),Z962⟩,⟨(R u103 Z1796 103),Z5240,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2514 113),(R Z5810 u127 127),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3488,Z6750,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3510,Z6755,(R u1 Z18 1)⟩,⟨(R Z983 u84 84),Z4546,(R Z7360 u98 98),(R Z983 u84 84)⟩,⟨(R u103 Z1808 103),Z5248,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2519 113),Z5839,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3721,Z6853,(R u65 Z226 65)⟩,⟨Z1173,(R Z4731 u127 127),Z7555,Z1173⟩,⟨(R u103 Z2019 103),Z5462,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2768,Z6067,Z2768,Z2768⟩⟩,⟨⟨(R u65 Z440 65),(R Z4012 u72 72),(R Z6989 u28 28),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z4848 u72 72) u127 127),(R Z7724 u28 28),Z1357⟩,⟨Z2219,Z5577,Z2219,Z2219⟩,⟨(R u113 Z2939 113),Z6394,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4331,(R Z7205 u98 98),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z5120,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),(R Z5707 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3271 60) 64),(R Z6560 u98 98),(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3569,(R Z6796 u98 98),Z35⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z4587 u127 127),(R Z7493 u104 104),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1830,Z5272,Z1830,Z1830⟩,⟨Z2575,(R Z5865 u127 127),Z2575,Z2575⟩⟩,⟨⟨Z281,Z3773,(R Z6889 u88 88),Z281⟩,⟨(R u20 Z1206 20),(R Z4769 u72 72),(R Z7590 u98 98),(R u20 Z1206 20)⟩,⟨Z2047,Z5490,Z2047,Z2047⟩,⟨Z2784,(R Z6122 u88 88),Z2784,Z2784⟩⟩,⟨⟨Z502,(R (R Z4048 u72 72) u127 127),Z7037,Z502⟩,⟨Z1393,(R Z4870 u72 72),(R Z7754 u98 98),Z1393⟩,⟨Z2244,Z5610,Z2244,Z2244⟩,⟨(R Z2995 u124 124),Z6432,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4384,(R Z7241 u28 28),(R Z745 u16 16)⟩,⟨(R u93 Z1535 93),Z5142,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2360 109),Z5734,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R Z6614 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3632,Z6815,(R u1 Z92 1)⟩,⟨Z1111,Z4654,(R Z7510 u88 88),Z1111⟩,⟨(R (R Z1865 u98 98) u104 104),Z5301,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u113 Z2615 113),(R Z5992 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3861,Z6918,Z308⟩,⟨(R u29 Z1255 29),(R Z4802 u72 72),(R (R Z7643 u88 88) u98 98),(R u29 Z1255 29)⟩,⟨(R u109 Z2122 109),Z5522,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2835 u127 127),Z6218,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u12 Z519 12),Z4182,Z7089,(R u12 Z519 12)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4899 u72 72),Z7821,(R (R Z1460 u76 76) u84 84)⟩,⟨Z2273,Z5639,Z2273,Z2273⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z6470 u88 88),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4454,Z7279,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1590 93),(R Z5164 u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2412 109),Z5757,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,Z6660,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3674,(R Z6834 u28 28),Z139⟩,⟨(R Z1143 u88 88),Z4695,(R Z7531 u104 104),(R Z1143 u88 88)⟩,⟨Z1937,Z5436,Z1937,Z1937⟩,⟨(R u113 Z2713 113),Z6030,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z357,Z3890,Z6957,Z357⟩,⟨(R Z1333 u28 28),(R Z4827 u72 72),(R Z7680 u88 88),(R Z1333 u28 28)⟩,⟨Z2175,Z5549,Z2175,Z2175⟩,⟨Z2859,(R Z6354 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z563 u76 76),Z4235,(R Z7122 u28 28),(R Z563 u76 76)⟩,⟨(R u93 Z1486 93),Z5093,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2310 45),Z5668,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3158,(R Z6512 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z926,Z4513,Z7330,Z926⟩,⟨Z1730,Z5212,Z1730,Z1730⟩,⟨(R u49 Z2498 49),Z5796,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,Z6726,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3530,(R Z6767 u88 88),(R u65 Z22 65)⟩,⟨Z988,(R Z4551 u127 127),(R Z7372 u104 104),Z988⟩,⟨Z1818,Z5254,Z1818,Z1818⟩,⟨(R u49 Z2525 49),Z5845,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3735,(R Z6858 u104 104),(R u65 Z239 65)⟩,⟨Z1192,(R Z4754 u72 72),(R (R Z7568 u88 88) u98 98),Z1192⟩,⟨(R (R u103 Z2024 103) u104 104),Z5467,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2772,Z6073,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z452 65),(R Z4023 u72 72),(R Z7001 u104 104),(R u65 Z452 65)⟩,⟨Z1374,(R Z4853 u72 72),(R Z7735 u98 98),Z1374⟩,⟨Z2224,(R Z5583 u127 127),Z2224,Z2224⟩,⟨(R u60 Z2959 60),(R Z6406 u28 28),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z692 u16 16),Z4336,Z7213,(R Z692 u16 16)⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2332 45),Z5712,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),Z6578,(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,Z6800,(R u1 Z41 1)⟩,⟨(R u29 Z1050 29),Z4603,Z7497,(R u29 Z1050 29)⟩,⟨Z1834,Z5278,Z1834,Z1834⟩,⟨(R u49 Z2586 49),Z5958,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z291,Z3817,Z6901,Z291⟩,⟨Z1211,(R Z4773 u72 72),Z7612,Z1211⟩,⟨(R Z2051 u39 39),(R Z5498 u127 127),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2796,(R Z6138 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R Z506 u76 76),Z4146,(R Z7045 u104 104),(R Z506 u76 76)⟩,⟨Z1400,(R (R Z4875 u72 72) u127 127),(R Z7770 u104 104),Z1400⟩,⟨(R u60 Z2250 60),Z5615,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u60 Z3005 60),Z6444,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u80 Z755 80),Z4414,(R Z7250 u98 98),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),(R Z5147 u127 127),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2364 109),Z5739,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3327,(R Z6622 u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R (R Z6821 u88 88) u104 104),(R u1 Z103 1)⟩,⟨Z1118,Z4666,(R Z7515 u28 28),Z1118⟩,⟨(R Z1869 u104 104),(R Z5306 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u60 Z2645 60),(R Z6000 u104 104),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R Z324 u39 39),Z3873,Z6925,(R Z324 u39 39)⟩,⟨(R u93 Z1286 93),(R Z4807 u72 72),(R (R Z7649 u88 88) u98 98),(R u93 Z1286 93)⟩,⟨Z2150,Z5532,Z2150,Z2150⟩,⟨(R u64 Z2845 64),(R Z6246 u88 88),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z538,(R Z4187 u127 127),(R Z7096 u28 28),Z538⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),Z5060,Z7840,(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5645,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z6478 u88 88),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4470,Z7285,(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z5177 u127 127),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨Z2435,Z5770,Z2435,Z2435⟩,⟨Z3394,Z6680,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),Z3689,(R Z6839 u98 98),(R u20 (R u12 Z158 12) 20)⟩,⟨(R Z1147 u88 88),Z4703,(R Z7539 u104 104),(R Z1147 u88 88)⟩,⟨Z1946,(R Z5442 u127 127),Z1946,Z1946⟩,⟨Z2731,Z6035,Z2731,Z2731⟩⟩,⟨⟨Z365,(R Z3983 u72 72),(R Z6973 u88 88),Z365⟩,⟨Z1342,(R Z4832 u72 72),(R (R Z7692 u28 28) u98 98),Z1342⟩,⟨(R Z2186 u98 98),Z5554,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z2887 u104 104) u128 128),(R Z6364 u98 98),(R (R Z2887 u104 104) u128 128),(R (R Z2887 u104 104) u128 128)⟩⟩,⟨⟨(R u12 Z574 12),Z4240,(R Z7146 u104 104),(R u12 Z574 12)⟩,⟨(R u93 Z1490 93),Z5098,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z5675,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3206 u128 128),(R Z6534 u98 98),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z931 u84 84),Z4518,(R Z7337 u88 88),(R Z931 u84 84)⟩,⟨Z1736,Z5218,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z5801 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z6732,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3539,(R Z6771 u104 104),(R u65 Z26 65)⟩,⟨(R u20 Z995 20),Z4556,Z7385,(R u20 Z995 20)⟩,⟨Z1822,Z5261,Z1822,Z1822⟩,⟨(R u49 Z2530 49),(R Z5852 u127 127),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z250,Z3741,Z6863,Z250⟩,⟨(R Z1197 u88 88),(R Z4758 u72 72),(R Z7574 u88 88),(R Z1197 u88 88)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5472 u127 127),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2776,Z6080,Z2776,Z2776⟩⟩,⟨⟨(R u12 Z463 12),(R Z4032 u72 72),(R Z7011 u104 104),(R u12 Z463 12)⟩,⟨(R Z1383 u28 28),(R (R Z4858 u72 72) u127 127),(R (R Z7741 u98 98) u104 104),(R Z1383 u28 28)⟩,⟨Z2236,Z5598,Z2236,Z2236⟩,⟨Z2979,Z6414,Z2979,Z2979⟩⟩,⟨⟨Z696,Z4354,(R (R Z7227 u28 28) u88 88),Z696⟩,⟨(R u93 Z1527 93),Z5129,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2336 45),Z5718,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3279 64),Z6592,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3595,(R Z6806 u88 88),(R u65 Z62 65)⟩,⟨(R u93 Z1077 93),Z4608,(R (R Z7502 u88 88) u98 98),(R u93 Z1077 93)⟩,⟨Z1838,Z5283,Z1838,Z1838⟩,⟨(R u49 Z2591 49),Z5976,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3823,(R Z6906 u28 28),(R Z295 u72 72)⟩,⟨Z1215,(R Z4778 u72 72),(R (R (R Z7633 u28 28) u88 88) u98 98),Z1215⟩,⟨Z2056,Z5504,Z2056,Z2056⟩,⟨(R Z2812 u39 39),Z6172,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z510,Z4155,Z7066,Z510⟩,⟨Z1406,(R (R Z4888 u72 72) u127 127),Z7776,Z1406⟩,⟨(R u12 Z2255 12),Z5620,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3025,(R (R Z6452 u28 28) u88 88),Z3025,Z3025⟩⟩,⟨⟨Z776,Z4422,(R Z7257 u104 104),Z776⟩,⟨(R u29 Z1565 29),Z5153,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2383 45),Z5745,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3337,Z6636,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3647,(R Z6825 u88 88),(R u65 Z117 65)⟩,⟨Z1127,(R Z4671 u127 127),(R Z7520 u28 28),Z1127⟩,⟨(R u109 Z1906 109),Z5420,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2666,Z6008,Z2666,Z2666⟩⟩,⟨⟨(R u103 Z342 103),Z3877,(R Z6948 u28 28),(R u103 Z342 103)⟩,⟨(R u93 Z1299 93),(R (R Z4812 u72 72) u127 127),(R (R Z7661 u88 88) u104 104),(R u93 Z1299 93)⟩,⟨Z2158,Z5537,Z2158,Z2158⟩,⟨Z2850,(R Z6262 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z555,Z4206,(R (R Z7110 u88 88) u104 104),Z555⟩,⟨(R u29 Z1472 29),Z5067,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R Z5652 u127 127),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z3066 60),(R Z6488 u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4486,(R Z7310 u98 98),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5182 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2457 u16 16),Z5775,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3427,Z6715,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3708,(R Z6843 u98 98),(R (R Z189 u72 72) u76 76)⟩,⟨Z1154,(R Z4707 u127 127),(R Z7543 u104 104),Z1154⟩,⟨(R (R Z1971 u98 98) u104 104),Z5449,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2749,Z6048,Z2749,Z2749⟩⟩,⟨⟨(R Z374 u16 16),(R Z3994 u72 72),(R Z6979 u88 88),(R Z374 u16 16)⟩,⟨Z1347,(R (R Z4837 u72 72) u127 127),(R (R Z7705 u28 28) u104 104),Z1347⟩,⟨Z2197,Z5567,Z2197,Z2197⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),(R Z6372 u104 104),(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z4251 u127 127),(R Z7177 u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1494 93),Z5104,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),Z5693,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u64 Z3216 64),(R Z6542 u98 98),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z936,Z4530,(R Z7344 u28 28),Z936⟩,⟨(R Z1787 u39 39),Z5230,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2511 113),(R Z5806 u127 127),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R Z6737 u28 28),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3563,Z6777,(R u65 Z30 65)⟩,⟨(R u20 Z1002 20),Z4575,(R Z7489 u88 88),(R u20 Z1002 20)⟩,⟨Z1826,(R Z5267 u127 127),Z1826,Z1826⟩,⟨(R u113 Z2552 113),Z5858,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z262,Z3760,Z6871,Z262⟩,⟨(R u20 Z1202 20),(R Z4763 u72 72),(R Z7582 u28 28),(R u20 Z1202 20)⟩,⟨Z2043,Z5477,Z2043,Z2043⟩,⟨Z2780,Z6090,Z2780,Z2780⟩⟩,⟨⟨Z478,(R Z4043 u72 72),Z7017,Z478⟩,⟨Z1389,(R Z4864 u72 72),(R (R Z7746 u98 98) u104 104),Z1389⟩,⟨Z2240,Z5604,Z2240,Z2240⟩,⟨Z2991,Z6422,Z2991,Z2991⟩⟩,⟨⟨(R u80 Z711 80),(R Z4367 u127 127),(R Z7235 u88 88),(R u80 Z711 80)⟩,⟨(R u93 Z1531 93),(R Z5137 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2356 109),Z5723,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z6606 u104 104),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,Z6811,(R u65 Z67 65)⟩,⟨Z1095,(R Z4618 u127 127),(R Z7506 u88 88),Z1095⟩,⟨Z1852,Z5296,Z1852,Z1852⟩,⟨(R u113 Z2605 113),(R Z5984 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3832,Z6911,(R Z299 u72 72)⟩,⟨(R u20 Z1220 20),(R (R Z4783 u72 72) u127 127),(R (R Z7638 u28 28) u88 88),(R u20 Z1220 20)⟩,⟨(R u109 Z2110 109),Z5516,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2820,Z6198,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z515 12),Z4171,(R Z7085 u98 98),(R u12 Z515 12)⟩,⟨Z1410,(R (R Z4893 u72 72) u127 127),(R Z7803 u104 104),Z1410⟩,⟨(R u60 (R u12 Z2261 12) 60),Z5634,(R u60 (R u12 Z2261 12) 60),(R u60 (R u12 Z2261 12) 60)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6460 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u80 Z819 80),Z4442,(R Z7267 u104 104),(R u80 Z819 80)⟩,⟨(R u29 Z1569 29),Z5159,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2395 45),(R Z5752 u127 127),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z6648,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3653,(R Z6830 u28 28),(R u65 Z127 65)⟩,⟨Z1139,Z4687,(R Z7525 u98 98),Z1139⟩,⟨Z1925,(R Z5430 u127 127),Z1925,Z1925⟩,⟨(R (R Z2679 u84 84) u124 124),Z6016,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u103 Z346 103),Z3881,Z6952,(R u103 Z346 103)⟩,⟨(R Z1328 u28 28),(R Z4820 u72 72),(R Z7668 u88 88),(R Z1328 u28 28)⟩,⟨Z2165,Z5542,Z2165,Z2165⟩,⟨(R u64 Z2855 64),Z6278,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4219,(R Z7115 u88 88),(R Z559 u76 76)⟩,⟨(R u29 Z1477 29),Z5088,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2303 45),Z5659,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6500 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u20 Z898 20),Z4496,Z7314,(R u20 Z898 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5188,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2490 49),(R Z5782 u127 127),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3436,Z6722,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z194,Z3715,(R Z6848 u104 104),Z194⟩,⟨Z1167,(R Z4718 u127 127),Z7548,Z1167⟩,⟨(R Z1975 u98 98),Z5457,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2760,(R Z6058 u28 28),Z2760,Z2760⟩⟩,⟨⟨(R Z379 u16 16),(R Z4003 u72 72),(R (R Z6984 u28 28) u104 104),(R Z379 u16 16)⟩,⟨Z1353,(R Z4843 u72 72),(R (R Z7710 u28 28) u104 104),Z1353⟩,⟨Z2210,Z5572,Z2210,Z2210⟩,⟨(R u113 Z2927 113),Z6380,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4318,Z7182,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),(R Z5114 u127 127),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z5700,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3267 64),(R Z6548 u98 98),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z979,Z4536,(R Z7351 u28 28),Z979⟩,⟨(R u103 Z1797 103),Z5242,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2515 113),Z5812,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3495,Z6751,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38625 ok38625)
