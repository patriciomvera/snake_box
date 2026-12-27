import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s30817 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408255) (lf 8781713129760258621496) (lf 90117)) (node (lf 8707709974640019669132) (lf 756691604051656734) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514207752328) (lf 8265105225299742343240) (lf 110514207752328) (lf 110514207752328)) (node (lf 69826438324271) (lf 1130537662861443182) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 9961593105864873607183) (lf 774704900767711248) (lf 9961593105864873607183) (lf 9961593105864873607183)) (node (lf 103915996881045) (lf 8264925063722461151272) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 1130537656016338952) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372058511608756486326) (lf 9076861008551869251592) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606860) (lf 900818886352863248) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 9298059827641410191404) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101304989) (lf 1130504671606538262) (lf 15101304989) (lf 15101304989)) (node (lf 3227913) (lf 6789140490831622602772) (lf 3227913) (lf 3227913))) (node (node (lf 57728185999399) (lf 7379454319987958022172) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223011896) (lf 8265060178308352278580) (lf 175926223011896) (lf 175926223011896)) (node (lf 7986864231) (lf 138004279984232) (lf 7986864231) (lf 7986864231)) (node (lf 3178821) (lf 1062946280089419812) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1171593) (lf 123151745048592) (lf 1062977062656868440) (lf 1171593)) (node (lf 131403519221927) (lf 8264925058224903012382) (lf 131403519221927) (lf 131403519221927)) (node (lf 130305886871693) (lf 1135023662652096590) (lf 130305886871693) (lf 130305886871693)) (node (lf 7852679251) (lf 7231790284410349322248) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 810734797835190288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633258007) (lf 7527136365566029725736) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553951430) (lf 1130512367516958732) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2089211) (lf 8781388846397831544844) (lf 2089211) (lf 2089211))) (node (node (lf 15101075613) (lf 1144014369366392848) (lf 15101075613) (lf 15101075613)) (node (lf 9224227824150015983770) (lf 810743595673223214) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6375989279) (lf 1130494776941264932) (lf 6375989279) (lf 6375989279)) (node (lf 3391773) (lf 1071938082557329428) (lf 3391773) (lf 3391773))) (node (node (lf 128104447402121) (lf 7379481341585722294300) (lf 128104447402121) (lf 128104447402121)) (node (lf 97926681115941660810297348) (lf 8265006136212335362102) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 1130531062167699512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424599) (lf 1062939679261392932) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13490266249) (lf 1008900880973791267) (lf 13490266249) (lf 13490266249)) (node (lf 97318457409704) (lf 7822284265248361283614) (lf 97318457409704) (lf 97318457409704)) (node (lf 5302231057) (lf 137999849668635) (lf 5302231057) (lf 5302231057)) (node (lf 16443662517) (lf 6789149491433807593480) (lf 16443662517) (lf 16443662517))) (node (node (lf 10256777044239291965458) (lf 918826688060915728) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 9076653869361651925142) (lf 9371864816135868874792) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761883) (lf 1130512367651176462) (lf 761883) (lf 761883)) (node (lf 115457101795695841518534718) (lf 6789077437138304417806) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88255274414894044026257412) (lf 112155421147152) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 9371846805035894243374) (lf 12685058205) (lf 12685058205)) (node (lf 1990885) (lf 1130538757407031332) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 8781397859094644441110) (lf 3162407) (lf 3162407))) (node (node (lf 8560118009301034107016) (lf 7822284264148849655836) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 12027736550504854511682) (lf 9371909859828724056118) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943819) (lf 108862053744710) (lf 16040943819) (lf 16040943819)) (node (lf 3260771) (lf 8707745999584586399782) (lf 3260771) (lf 3260771)))) (node (node (node (lf 81000834017453136196747268) (lf 1135017065582231619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 64325255864341) (lf 1134993975838097438) (lf 64325255864341) (lf 64325255864341)) (node (lf 16309199059) (lf 96766150270984) (lf 16309199059) (lf 16309199059)) (node (lf 69826975162423) (lf 9076626821371245559816) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1261038683465875464) (lf 1008900880973791248) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 106115288719541) (lf 9297942734051098345516) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 96766553423886) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912193109418018) (lf 1144031961552699408) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12953575607) (lf 9372080992216517935150) (lf 12953575607) (lf 12953575607)) (node (lf 15906709733) (lf 1071947981182058534) (lf 15906709733) (lf 15906709733)) (node (lf 3424565) (lf 8781541974282720559126) (lf 3424565) (lf 3424565))) (node (node (lf 11068532865973856010252) (lf 8265096193911231774748) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729259986953) (lf 9371900858127027437632) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307497500845) (lf 138004682096728) (lf 130307497500845) (lf 130307497500845)) (node (lf 3162487) (lf 130853695766616) (lf 3162487) (lf 3162487))))) (node (node (node (node (lf 548883) (lf 3539327) (lf 1044942872669519940) (lf 548883)) (node (lf 61026049810471) (lf 6420241643651337650206) (lf 61026049810471) (lf 61026049810471)) (node (lf 127556839309448) (lf 9372081006510169096264) (lf 127556839309448) (lf 127556839309448)) (node (lf 139654017663206) (lf 792710509358055432) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1140973581) (lf 864776894657298448) (lf 1140973581) (lf 1140973581)) (node (lf 9002857885867424759956) (lf 810740297138339880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098999269653250196) (lf 1130481581190922252) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023657) (lf 792716007184711692) (lf 2023657) (lf 2023657))) (node (node (lf 14832345229) (lf 963869282075574288) (lf 14832345229) (lf 14832345229)) (node (lf 1548443) (lf 954857684640317484) (lf 1548443) (lf 1548443)) (node (lf 16980353229) (lf 85222218203158) (lf 16980353229) (lf 16980353229)) (node (lf 3195149) (lf 8560027921910960783380) (lf 3195149) (lf 3195149))) (node (node (lf 57727112224777) (lf 7895963154052764991516) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953526449) (lf 1135006070466002996) (lf 12953526449) (lf 12953526449)) (node (lf 7986798631) (lf 130853696135278) (lf 7986798631) (lf 7986798631)) (node (lf 3342661) (lf 7305739405685070168100) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1237135) (lf 139646432993296) (lf 9076870070726705397868) (lf 1237135)) (node (lf 131403384971431) (lf 7084360459103108497438) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472097464516) (lf 1144031961552699470) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443662515) (lf 792716006916276232) (lf 16443662515) (lf 16443662515))) (node (node (lf 116560313417877) (lf 918821190502694928) (lf 116560313417877) (lf 116560313417877)) (node (lf 93696104730989123407855654) (lf 7527172394363048755240) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553853078) (lf 1130531059214909452) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 14020088513050675347548) (lf 96766419206156) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123158188507292) (lf 954868679756480528) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 17114587351) (lf 1130504672546062372) (lf 17114587351) (lf 17114587351)) (node (lf 3522845) (lf 6789140491931134230550) (lf 3522845) (lf 3522845))) (node (node (lf 101716168319113) (lf 9297942725255005323292) (lf 101716168319113) (lf 101716168319113)) (node (lf 125908377247941) (lf 9298059833138968330294) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638257865) (lf 1130537659237564472) (lf 15638257865) (lf 15638257865)) (node (lf 3391835) (lf 9003074047650059616292) (lf 3391835) (lf 3391835)))) (node (node (node (lf 15944059559947) (lf 1144013269854871604) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466419) (lf 7896107270340352737310) (lf 1466419) (lf 1466419)) (node (lf 6510206993) (lf 138004682096667) (lf 6510206993) (lf 6510206993)) (node (lf 16980549813) (lf 828759097586679816) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429905047) (lf 1008898681950502928) (lf 14429905047) (lf 14429905047)) (node (lf 1515577) (lf 1134999473396236328) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 1130533258372415502) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114718399) (lf 6125057700878335901710) (lf 17114718399) (lf 17114718399))) (node (node (lf 125906229502117) (lf 1135019264605519888) (lf 125906229502117) (lf 125906229502117)) (node (lf 16980091037) (lf 954858784151945262) (lf 16980091037) (lf 16980091037)) (node (lf 133056612319460) (lf 138000521805862) (lf 133056612319460) (lf 133056612319460)) (node (lf 3326247) (lf 1044931880640380950) (lf 3326247) (lf 3326247))) (node (node (lf 7181033515) (lf 900805692616146972) (lf 7181033515) (lf 7181033515)) (node (lf 15503909063) (lf 7527172407557188288576) (lf 15503909063) (lf 15503909063)) (node (lf 8389501035) (lf 1062958374113345606) (lf 8389501035) (lf 8389501035)) (node (lf 3211625) (lf 1071947978161979430) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13691617421) (lf 963882476215304259) (lf 13691617421) (lf 13691617421)) (node (lf 93091568025198314593337364) (lf 9371900839435329765406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327403610181) (lf 1130504670667014152) (lf 64327403610181) (lf 64327403610181)) (node (lf 17114783987) (lf 8707745983091911983112) (lf 17114783987) (lf 17114783987))) (node (node (lf 1261056277933621256) (lf 819750793317302288) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 12953526455) (lf 9297969755648862617644) (lf 12953526455) (lf 12953526455)) (node (lf 1810525) (lf 1062934734143586324) (lf 1810525) (lf 1810525)) (node (lf 3227907) (lf 891790797451083790) (lf 3227907) (lf 3227907))) (node (node (lf 12282306727) (lf 6198817663272125448220) (lf 12282306727) (lf 12282306727)) (node (lf 12819292335) (lf 8264961099116549947444) (lf 12819292335) (lf 12819292335)) (node (lf 16443613413) (lf 1130538757541249062) (lf 16443613413) (lf 16443613413)) (node (lf 3277113) (lf 9076861016248450646038) (lf 3277113) (lf 3277113))) (node (node (lf 130303739125925) (lf 9298122869240100470812) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 1067481769849749676) (lf 1062977065811017832) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3449251) (lf 1071986465498316908) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 2483101701) (lf 100060054863888) (lf 9003074065242245660740) (lf 2483101701)) (node (lf 11142328850567594852390) (lf 7822194193255813709854) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1679437) (lf 1135019264605536332) (lf 1679437) (lf 1679437)) (node (lf 139654017630382) (lf 6124958618387998687240) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1543675923) (lf 954848888546885648) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 9371756729744811786280) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 1130485979237498892) (lf 65426915254295) (lf 65426915254295)) (node (lf 2007225) (lf 9076473701182937939980) (lf 2007225) (lf 2007225))) (node (node (lf 10551960965571011592206) (lf 864791188308672528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 1144008871808450604) (lf 1564827) (lf 1564827)) (node (lf 6510338135) (lf 1062934734277804054) (lf 6510338135) (lf 6510338135)) (node (lf 3244303) (lf 96766956077076) (lf 3244303) (lf 3244303))) (node (node (lf 10920940896786378424328) (lf 6715389547731715719196) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 581699) (lf 8265105214304626065460) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 135251742646390) (lf 15638257863) (lf 15638257863)) (node (lf 3260743) (lf 882795692824231972) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1630359) (lf 864777994370547742) (lf 1630359) (lf 1630359)) (node (lf 8781505959783715651726) (lf 7379517371482252951582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854107422429315212) (lf 9371909876321398472788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224480056519836713138) (lf 8559964864919107715080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3691175955) (lf 1008893184392282128) (lf 3691175955) (lf 3691175955)) (node (lf 135802102669479) (lf 8265042157312772997160) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510288983) (lf 1130537656284774412) (lf 6510288983) (lf 6510288983)) (node (lf 114852565098911132447113276) (lf 882782498684698636) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 319523) (lf 1144019866924613648) (lf 319523) (lf 319523)) (node (lf 4094009373) (lf 864786791201767470) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401457348696) (lf 90170356072484) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 8560027923010472411158) (lf 3473695) (lf 3473695))) (node (node (lf 128105521225897) (lf 9371756723147742019612) (lf 128105521225897) (lf 128105521225897)) (node (lf 125358554284229) (lf 954863182198456374) (lf 125358554284229) (lf 125358554284229)) (node (lf 15638241449) (lf 107762542116932) (lf 15638241449) (lf 15638241449)) (node (lf 3375457) (lf 1044931881714122790) (lf 3375457) (lf 3375457)))) (node (node (node (lf 24740152582149) (lf 918839882200670272) (lf 24740152582149) (lf 24740152582149)) (node (lf 16308953267) (lf 918821190637289502) (lf 16308953267) (lf 16308953267)) (node (lf 630801) (lf 698136016694919176) (lf 630801) (lf 630801)) (node (lf 139104664461525) (lf 1062946278210371592) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5972877333) (lf 810742494416699408) (lf 5972877333) (lf 5972877333)) (node (lf 35737953558569) (lf 8265105207707556298792) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056413) (lf 1130493676355878932) (lf 2056413) (lf 2056413)) (node (lf 2089185) (lf 738668410120208398) (lf 2089185) (lf 2089185))) (node (node (lf 125356406538405) (lf 123151745400848) (lf 125356406538405) (lf 125356406538405)) (node (lf 4362592287) (lf 1144009971320078382) (lf 4362592287) (lf 4362592287)) (node (lf 7047258181) (lf 891803996086911014) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 7305739397988488773654) (lf 3391789) (lf 3391789))) (node (node (lf 15772016811) (lf 918820091125661724) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 918839882334961728) (lf 48933166964805) (lf 48933166964805)) (node (lf 8389500973) (lf 1130537660177088582) (lf 8389500973) (lf 8389500973)) (node (lf 3285391) (lf 1044936280431722552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 25840603766799) (lf 117653516173379) (lf 25840603766799) (lf 25840603766799)) (node (lf 99517816152213) (lf 9298167906335885885470) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762089264516544363790356) (lf 85221278679048) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783959) (lf 8781541966586139164680) (lf 17114783959) (lf 17114783959))) (node (node (lf 221203) (lf 95662746484752) (lf 221203) (lf 221203)) (node (lf 12953526441) (lf 7896026213243641315372) (lf 12953526441) (lf 12953526441)) (node (lf 6241820749) (lf 1130538756333289492) (lf 6241820749) (lf 6241820749)) (node (lf 3350935) (lf 9076861011850404134926) (lf 3350935) (lf 3350935))) (node (node (lf 127005875364007) (lf 6715326497336932417564) (lf 127005875364007) (lf 127005875364007)) (node (lf 17114325167) (lf 9371810779537410097204) (lf 17114325167) (lf 17114325167)) (node (lf 16443547813) (lf 138001058758712) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 747687704002871332) (lf 3350935) (lf 3350935))) (node (node (lf 130304812916909) (lf 9372080982320913285148) (lf 130304812916909) (lf 130304812916909)) (node (lf 5973286921) (lf 9298077857433082495048) (lf 5973286921) (lf 5973286921)) (node (lf 1957999) (lf 1108013062084804712) (lf 1957999) (lf 1957999)) (node (lf 3391869) (lf 8560181064089500958776) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 4630618117) (lf 5234778128) (lf 1071965570348023878) (lf 4630618117)) (node (lf 97318524510375) (lf 9371720695450234617886) (lf 97318524510375) (lf 97318524510375)) (node (lf 7315496973) (lf 9371909871923351961676) (lf 7315496973) (lf 7315496973)) (node (lf 909417) (lf 8781289765007005958152) (lf 909417) (lf 909417))) (node (node (lf 3557007381) (lf 1144000075715018768) (lf 3557007381) (lf 3557007381)) (node (lf 65424767508519) (lf 819747496393097256) (lf 65424767508519) (lf 65424767508519)) (node (lf 135804116164807) (lf 138000521592844) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 7231862344203410636812) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140077751713934) (lf 954863182198259728) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056371) (lf 9298122878036193493036) (lf 2056371) (lf 2056371)) (node (lf 6376054863) (lf 1130537656955863062) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 8781478922788425629716) (lf 3277079) (lf 3277079))) (node (node (lf 128104447402149) (lf 8264916049926136627228) (lf 128104447402149) (lf 128104447402149)) (node (lf 46734412128261) (lf 7379562420672666271798) (lf 46734412128261) (lf 46734412128261)) (node (lf 16040911015) (lf 1130512370469748792) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 8707755005684329529380) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2751602697) (lf 900812289283219496) (lf 2751602697) (lf 2751602697)) (node (lf 106114751783085) (lf 9371765731446508404766) (lf 106114751783085) (lf 106114751783085)) (node (lf 7449731087) (lf 9298167937122211463254) (lf 7449731087) (lf 7449731087)) (node (lf 13724936101522781798484) (lf 738665111585325064) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30238650327059) (lf 810740295393411088) (lf 30238650327059) (lf 30238650327059)) (node (lf 105015642742935) (lf 7822338313941447966760) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288969) (lf 96767426281486) (lf 6510288969) (lf 6510288969)) (node (lf 14093884496544902529118) (lf 9076861010750892507148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 29140078370853) (lf 963880277192015888) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559213) (lf 7527172397661583638574) (lf 12953559213) (lf 12953559213)) (node (lf 942147) (lf 1062939682415673380) (lf 942147) (lf 942147)) (node (lf 3227941) (lf 792724803948953622) (lf 3227941) (lf 3227941))) (node (node (lf 8560118009301034123428) (lf 8264961085922410414108) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 98531217821735768226848834) (lf 1144014369366589494) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 1062957274601717828) (lf 7449976939) (lf 7449976939)) (node (lf 3514795) (lf 828753596807315494) (lf 3514795) (lf 3514795)))) (node (node (node (lf 42333143932933) (lf 1135012667535679552) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987412517) (lf 9371864810638310735902) (lf 64324987412517) (lf 64324987412517)) (node (lf 794641) (lf 738675560167014408) (lf 794641) (lf 794641)) (node (lf 2023543) (lf 828737104132898824) (lf 2023543) (lf 2023543))) (node (node (lf 3825377289) (lf 918828887084204048) (lf 3825377289) (lf 3825377289)) (node (lf 4362543157) (lf 9372080988917983051816) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 96767426330644) (lf 2056415) (lf 2056415)) (node (lf 2072769) (lf 792724803412082702) (lf 2072769) (lf 2072769))) (node (node (lf 56628540203047) (lf 1135023662652096528) (lf 56628540203047) (lf 56628540203047)) (node (lf 8523341879) (lf 9298122879135705120814) (lf 8523341879) (lf 8523341879)) (node (lf 7315693605) (lf 1044926383417786406) (lf 7315693605) (lf 7315693605)) (node (lf 3408175) (lf 9076626829067826954262) (lf 3408175) (lf 3408175))) (node (node (lf 11068316684945203691532) (lf 963856087936253980) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7047028807) (lf 1008911876090347584) (lf 7047028807) (lf 7047028807)) (node (lf 139104127639725) (lf 138004279394392) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195253) (lf 108863463030854) (lf 3195253) (lf 3195253)))) (node (node (node (lf 43433863667727) (lf 1144030862041055299) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447573) (lf 774711500119310376) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 1062934733338279944) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 1098953083654438920) (lf 16577650871) (lf 16577650871))) (node (node (lf 1286173) (lf 1135002771930857488) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 8265006130714777223212) (lf 1007677) (lf 1007677)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 3514795) (lf 675621313871790100) (lf 3514795) (lf 3514795))) (node (node (lf 31338833174565) (lf 8264852999531353325596) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 7896107282434980642868) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 138001998282822) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 882802294994272292) (lf 3473729) (lf 3473729))) (node (node (lf 6936768500368374268044) (lf 6715371534432717832222) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 1008916274136858696) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927727) (lf 1099008061853302892) (lf 7449927727) (lf 7449927727)) (node (lf 3506557) (lf 1071957873766629432) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 9076861034940148318264) (lf 548869)) (node (lf 8707709976289488437388) (lf 7895963155152276619294) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1044945627757707400) (lf 9298122893429356281928) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 69826438094895) (lf 1108016360619688046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11745353871) (lf 783712100156669968) (lf 11745353871) (lf 11745353871)) (node (lf 134702322458773) (lf 6715425583125804515368) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 1107970729612066824) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023669) (lf 792711609138135052) (lf 2023669) (lf 2023669))) (node (node (lf 85837127663780156267462668) (lf 918833285130780688) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 9371846803936382615596) (lf 1564861) (lf 1564861)) (node (lf 14832804045) (lf 1130511268676403222) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 7231862348601457147924) (lf 3293449) (lf 3293449))) (node (node (lf 57727112241161) (lf 7527028272577902870556) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581247) (lf 954862082686828596) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 129754184122395) (lf 7449927751) (lf 7449927751)) (node (lf 3195205) (lf 1071953479344177188) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1237129) (lf 123151745310736) (lf 1108013059601662040) (lf 1237129)) (node (lf 131404458762415) (lf 9297942726354516951070) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306960629957) (lf 1144030862041055310) (lf 130306960629957) (lf 130306960629957)) (node (lf 7986896947) (lf 666607517547266056) (lf 7986896947) (lf 7986896947))) (node (node (lf 117110136348821) (lf 819741997224149008) (lf 117110136348821) (lf 117110136348821)) (node (lf 65425170161703) (lf 864783492666884136) (lf 65425170161703) (lf 65425170161703)) (node (lf 999917328870719638) (lf 85221547114508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056435) (lf 792724803277864972) (lf 2056435) (lf 2056435))) (node (node (lf 12886196380) (lf 900825483422728208) (lf 12886196380) (lf 12886196380)) (node (lf 4362575925) (lf 8264952088618760306734) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 96768030367780) (lf 8523603999) (lf 8523603999)) (node (lf 3440925) (lf 9076861015148939018260) (lf 3440925) (lf 3440925))) (node (node (lf 101716705222821) (lf 783712102304301084) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747322053) (lf 9371810780636921724982) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 1062950677531951160) (lf 1908841) (lf 1908841)) (node (lf 3490135) (lf 1071946878650351652) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13423149193) (lf 1008900880973979692) (lf 13423149193) (lf 13423149193)) (node (lf 105564995961004) (lf 9371810767442782191646) (lf 105564995961004) (lf 105564995961004)) (node (lf 647241) (lf 16845766683) (lf 647241) (lf 647241)) (node (lf 139104664576213) (lf 747672310840082440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282224791) (lf 92364211552272) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 954855485617061928) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778323) (lf 137998239465486) (lf 778323) (lf 778323)) (node (lf 17114783983) (lf 7305586271203111387150) (lf 17114783983) (lf 17114783983))) (node (node (lf 99517413531813) (lf 954875276826345488) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 918829986730311726) (lf 16980091061) (lf 16980091061)) (node (lf 1925351) (lf 96768163627035) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 828759098526203926) (lf 3211559) (lf 3211559))) (node (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943787) (lf 138001997561926) (lf 16040943787) (lf 16040943787)) (node (lf 3309923) (lf 891803991590617126) (lf 3309923) (lf 3309923)))) (node (node (node (lf 112711552966797) (lf 1144024264971190339) (lf 112711552966797) (lf 112711552966797)) (node (lf 64324987297813) (lf 1144001175227056158) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 96767426232328) (lf 16309215443) (lf 16309215443)) (node (lf 69826975031351) (lf 7305793433487435923464) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1261056275651919880) (lf 1135001672419213328) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 101717107974313) (lf 7379508371979579588652) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056395) (lf 1130512368053829652) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1044931880103510030) (lf 3187075) (lf 3187075))) (node (node (lf 100617059377319) (lf 1135030259721961488) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575599) (lf 7084369478396991160372) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1130534359494672422) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 1044917583902081046) (lf 3359031) (lf 3359031))) (node (node (lf 97318390292621) (lf 9298113862040845713436) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286981) (lf 8265105220901695832128) (lf 5973286981) (lf 5973286981)) (node (lf 139104127393965) (lf 138005084799064) (lf 139104127393965) (lf 139104127393965)) (node (lf 3252619) (lf 135251742343256) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 9518817198302440800260) (lf 85766403489808) (lf 1062957271447437380) (lf 9518817198302440800260)) (node (lf 34637770711055) (lf 6715389548831227346974) (lf 34637770711055) (lf 34637770711055)) (node (lf 5302231115) (lf 954875276826361932) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983726) (lf 630578720528236552) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1140973577) (lf 900805692213133328) (lf 1140973577) (lf 1140973577)) (node (lf 9002839869819446395028) (lf 7896017203845363302440) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1761367) (lf 698139315498287116) (lf 1761367) (lf 1761367)) (node (lf 2023609) (lf 6789077436038792790028) (lf 2023609) (lf 2023609))) (node (node (lf 8117414155484147122316) (lf 1008905279020367888) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056381) (lf 963864884029276204) (lf 2056381) (lf 2056381)) (node (lf 14832738461) (lf 137998776336406) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 8707601874500905631764) (lf 3244301) (lf 3244301))) (node (node (lf 57728185999369) (lf 8264898035527627112476) (lf 57728185999369) (lf 57728185999369)) (node (lf 1581241) (lf 1144013269854961716) (lf 1581241) (lf 1581241)) (node (lf 6912794663) (lf 138004682637422) (lf 6912794663) (lf 6912794663)) (node (lf 3162439) (lf 828752497295687716) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1368207) (lf 864776894858919964) (lf 9076897092324469669996) (lf 1368207)) (node (lf 7010555477762724118670) (lf 8264952079822667284510) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990904631520952460) (lf 1135030259721961550) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577880275) (lf 6789077433839769534472) (lf 16577880275) (lf 16577880275))) (node (node (lf 14228553877) (lf 86866653331472) (lf 14228553877) (lf 14228553877)) (node (lf 93696104730989123407855638) (lf 900812289685913640) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798001593970114710) (lf 1062934733606715404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020088513050675347516) (lf 1044931879969292300) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15033958558) (lf 963875879145439248) (lf 15033958558) (lf 15033958558)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 1130511269615927332) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 7231862349700968775702) (lf 3359007) (lf 3359007))) (node (node (lf 128105521160357) (lf 9371729701549977747484) (lf 128105521160357) (lf 128105521160357)) (node (lf 1026937276964864197) (lf 9371846809433940754486) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638257833) (lf 1130538758749208632) (lf 15638257833) (lf 15638257833)) (node (lf 3440987) (lf 9076861023945032040484) (lf 3440987) (lf 3440987)))) (node (node (node (lf 24740152582155) (lf 864791188510081078) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691421747) (lf 8265042151815214858270) (lf 3691421747) (lf 3691421747)) (node (lf 647185) (lf 138005084799003) (lf 647185) (lf 647185)) (node (lf 16443547861) (lf 891809492369981448) (lf 16443547861) (lf 16443547861))) (node (node (lf 117659959279767) (lf 1134999473395925008) (lf 117659959279767) (lf 117659959279767)) (node (lf 35737953558581) (lf 1144006672785195048) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827037) (lf 1071941932995690510) (lf 1827037) (lf 1827037)) (node (lf 9408965512754617893054) (lf 792723703900438542) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 98967590600869) (lf 1144026463994478608) (lf 98967590600869) (lf 98967590600869)) (node (lf 1564735) (lf 963865983540903982) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 828753601303609382) (lf 1876069) (lf 1876069)) (node (lf 3457321) (lf 1062946279149895702) (lf 3457321) (lf 3457321))) (node (node (lf 90068884478223274941366282) (lf 8265042150715703230492) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 126458200129735) (lf 900825483825446976) (lf 126458200129735) (lf 126458200129735)) (node (lf 68726792478765) (lf 1130533262130511942) (lf 68726792478765) (lf 68726792478765)) (node (lf 3260777) (lf 9076861025044543668262) (lf 3260777) (lf 3260777)))) (node (node (node (lf 112161730035853) (lf 1144026463994478659) (lf 112161730035853) (lf 112161730035853)) (node (lf 93091568025198314593222676) (lf 8265105202209998159902) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48933972254741) (lf 1130511267736879112) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 891787498916200456) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 864786790262095888) (lf 1269787) (lf 1269787)) (node (lf 12416639145) (lf 9371756731943835041836) (lf 12416639145) (lf 12416639145)) (node (lf 6510321749) (lf 1130533258775068692) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 9076689875064563744782) (lf 3293443) (lf 3293443))) (node (node (lf 127005875314855) (lf 6346391615862070296604) (lf 127005875314855) (lf 127005875314855)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 15906676933) (lf 101166881374235) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 792724804888477732) (lf 3359035) (lf 3359035))) (node (node (lf 97318390243469) (lf 9371909845535072895004) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166948361) (lf 918844280381472840) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930401964) (lf 1130533264412213352) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3187075) (lf 1108015262517346412) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 4630585349) (lf 105557613084688) (lf 9076861041537218084932) (lf 4630585349)) (node (lf 11142328842320922066958) (lf 7895981169550786134046) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 42336231399437) (lf 1144026463994495052) (lf 42336231399437) (lf 42336231399437)) (node (lf 1144045712696983726) (lf 792711608869699592) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 963856087935844368) (lf 1220629) (lf 1220629)) (node (lf 65424767508531) (lf 7084369471799921393704) (lf 65424767508531) (lf 65424767508531)) (node (lf 65426780905495) (lf 738675560435449868) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443580601) (lf 6125057699778824273932) (lf 16443580601) (lf 16443580601))) (node (node (lf 10551960982613777399830) (lf 900819985864507408) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 8265096202707324796972) (lf 2056383) (lf 2056383)) (node (lf 6510338127) (lf 1130533258909286422) (lf 6510338127) (lf 6510338127)) (node (lf 3408145) (lf 1062946279015677972) (lf 3408145) (lf 3408145))) (node (node (lf 97318121824421) (lf 7084324429206577840156) (lf 97318121824421) (lf 97318121824421)) (node (lf 614467) (lf 9371909858729212428340) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 135251742384246) (lf 15638257831) (lf 15638257831)) (node (lf 3293511) (lf 8707745998485074772004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630375) (lf 86866653634590) (lf 1630375) (lf 1630375)) (node (lf 8781505959783715618958) (lf 819741998834958366) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1062970472097415308) (lf 9298167936022699835476) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 3691241495) (lf 1134993975837704208) (lf 3691241495) (lf 3691241495)) (node (lf 135802102669463) (lf 9298059825442386935848) (lf 135802102669463) (lf 135802102669463)) (node (lf 5973401673) (lf 698140415144149006) (lf 5973401673) (lf 5973401673)) (node (lf 16980549869) (lf 891789697939456012) (lf 16980549869) (lf 16980549869))) (node (node (lf 352291) (lf 918844280247222288) (lf 352291) (lf 352291)) (node (lf 8389107757) (lf 7822284274044454305838) (lf 8389107757) (lf 8389107757)) (node (lf 1843423) (lf 137999715860516) (lf 1843423) (lf 1843423)) (node (lf 3490079) (lf 8707601875600417259542) (lf 3490079) (lf 3490079))) (node (node (lf 128104984289417) (lf 7379517370382741323804) (lf 128104984289417) (lf 128104984289417)) (node (lf 125358554316997) (lf 963870381587415094) (lf 125358554316997) (lf 125358554316997)) (node (lf 128108474212521) (lf 138001863344196) (lf 128108474212521) (lf 128108474212521)) (node (lf 3408225) (lf 1071953479478394918) (lf 3408225) (lf 3408225)))) (node (node (node (lf 24740957921293) (lf 105558351306816) (lf 24740957921293) (lf 24740957921293)) (node (lf 133053122248883) (lf 7896125284738862252062) (lf 133053122248883) (lf 133053122248883)) (node (lf 794697) (lf 1130481580922486792) (lf 794697) (lf 794697)) (node (lf 139104664461493) (lf 1071953477465128968) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3825393673) (lf 819749693805658128) (lf 3825393673) (lf 3825393673)) (node (lf 4362543159) (lf 9371909852132142661672) (lf 4362543159) (lf 4362543159)) (node (lf 1810587) (lf 747682760227078164) (lf 1810587) (lf 1810587)) (node (lf 2089153) (lf 8560027918612425900046) (lf 2089153) (lf 2089153))) (node (node (lf 125356406571173) (lf 138546787237904) (lf 125356406571173) (lf 125356406571173)) (node (lf 8523358271) (lf 8265096203806836424750) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 1130512369261789222) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 828744800714293270) (lf 3457325) (lf 3457325))) (node (node (lf 128654538801323) (lf 7896125283639350624284) (lf 128654538801323) (lf 128654538801323)) (node (lf 57729259987013) (lf 8265060184905422045248) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315497005) (lf 1107994370387132486) (lf 7315497005) (lf 7315497005)) (node (lf 3408241) (lf 1062950678941237304) (lf 3408241) (lf 3408241)))) (node (node (node (lf 43432789811215) (lf 123151745400899) (lf 43432789811215) (lf 43432789811215)) (node (lf 134702322573477) (lf 9371954882630858309662) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632852) (lf 137997836812296) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114783927) (lf 1044909887320686600) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 954858784151683088) (lf 221195) (lf 221195)) (node (lf 864792845495992488) (lf 8264961094718503436332) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 8389369941) (lf 738675561106538518) (lf 8389369941) (lf 8389369941)) (node (lf 3416479) (lf 6051207677487115059220) (lf 3416479) (lf 3416479))) (node (node (lf 15503581351) (lf 7379409283991684235292) (lf 15503581351) (lf 15503581351)) (node (lf 17114325151) (lf 7527172400960118521908) (lf 17114325151) (lf 17114325151)) (node (lf 15369543845) (lf 107763951951940) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 8560036937906308562980) (lf 3375425) (lf 3375425))) (node (node (lf 130304007577741) (lf 6346436652957855711262) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028745) (lf 9371864833728054919240) (lf 7047028745) (lf 7047028745)) (node (lf 8523735147) (lf 1130538761970434152) (lf 8523735147) (lf 8523735147)) (node (lf 3416479) (lf 8781541992974418231352) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 2483200005) (lf 5235040272) (lf 1098987168514900038) (lf 2483200005)) (node (lf 131403519221931) (lf 7379481342685233922078) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 9371954907919625748556) (lf 59928551661581) (lf 59928551661581)) (node (lf 893033) (lf 5534689829625983565832) (lf 893033) (lf 893033))) (node (node (lf 5704491029) (lf 756691601501437968) (lf 5704491029) (lf 5704491029)) (node (lf 65424767508503) (lf 8264961092519480180776) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 828747552983023628) (lf 118211661586583) (lf 118211661586583)) (node (lf 1024123) (lf 7305649320498383061004) (lf 1024123) (lf 1024123))) (node (node (lf 12953313437) (lf 963870381587218448) (lf 12953313437) (lf 12953313437)) (node (lf 1400987) (lf 9371909854331165917228) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1107970730551590934) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 882786896731209748) (lf 3375385) (lf 3375385))) (node (node (lf 101716705222823) (lf 9297933718055750565916) (lf 101716705222823) (lf 101716705222823)) (node (lf 97926681115943860034904130) (lf 7527136373262611120182) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577781959) (lf 101165472350264) (lf 16577781959) (lf 16577781959)) (node (lf 3391829) (lf 8781541981979301953572) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4899086345) (lf 918826688060915747) (lf 4899086345) (lf 4899086345)) (node (lf 106114751783081) (lf 7379562407478526738462) (lf 106114751783081) (lf 106114751783081)) (node (lf 61028197523471) (lf 9371954913417183887446) (lf 61028197523471) (lf 61028197523471)) (node (lf 13724936101522781798452) (lf 8560027915313891016712) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 47830836371475) (lf 819747494782369808) (lf 47830836371475) (lf 47830836371475)) (node (lf 135801968320663) (lf 7896125290236420390952) (lf 135801968320663) (lf 135801968320663)) (node (lf 12691792317210438565960) (lf 138000521609230) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 14093884496544902529086) (lf 792714907807285262) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414894044227608610) (lf 1008916274136809488) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953559197) (lf 900815588220796974) (lf 12953559197) (lf 12953559197)) (node (lf 106994141370981130044981282) (lf 1130534359360454692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 6789149499130388987926) (lf 3260709) (lf 3260709))) (node (node (lf 8560081976655523119240) (lf 9297978754052024352796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12027664488512367419458) (lf 8265096208204882935862) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 16040960235) (lf 1130533261996294212) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 8560118003799113007142) (lf 3539297) (lf 3539297)))) (node (node (node (lf 42334217805837) (lf 1144019866924638272) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538930286629) (lf 954849988058923038) (lf 33538930286629) (lf 33538930286629)) (node (lf 12396644405983100600336) (lf 1130493675550572552) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 69826975260759) (lf 8560117987306438590472) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5972860937) (lf 94563234840592) (lf 5972860937) (lf 5972860937)) (node (lf 3825639465) (lf 6715398563727063498796) (lf 3825639465) (lf 3825639465)) (node (lf 1826971) (lf 96766956363796) (lf 1826971) (lf 1826971)) (node (lf 16980385985) (lf 8560036925811680657422) (lf 16980385985) (lf 16980385985))) (node (node (lf 10846928735012546469922) (lf 1144030862041055248) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 4228243487) (lf 9371909855430677545006) (lf 4228243487) (lf 4228243487)) (node (lf 7852564549) (lf 1130531060959739942) (lf 7852564549) (lf 7852564549)) (node (lf 3457327) (lf 8560172038198548529174) (lf 3457327) (lf 3457327))) (node (node (lf 11068532865973856059428) (lf 1008892084881047580) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528713) (lf 1135012667535769664) (lf 4899528713) (lf 4899528713)) (node (lf 130307900154029) (lf 129752774836312) (lf 130307900154029) (lf 130307900154029)) (node (lf 3277173) (lf 1107994371796418630) (lf 3277173) (lf 3277173)))) (node (node (node (lf 9961448981879765196810) (lf 1144031961552699459) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 101716973625493) (lf 8264916056523206393896) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330671253) (lf 1130533257969762312) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 8707908112678497615880) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478020865789331144716) (lf 1144009971319816208) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516147) (lf 7527172396562072010796) (lf 516147) (lf 516147)) (node (lf 8389369885) (lf 96767426347030) (lf 8389369885) (lf 8389369885)) (node (lf 3547567) (lf 8559964871516177481748) (lf 3547567) (lf 3547567))) (node (node (lf 22542605918217) (lf 9297870667660967264284) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 8265042163909842763828) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7986815079) (lf 11812429912) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 891809494249029668) (lf 3506497) (lf 3506497))) (node (node (lf 8707709976289488486564) (lf 7084306415907579953182) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128106595147913) (lf 1135017065582280776) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523735119) (lf 1130537662727225452) (lf 8523735119) (lf 8523735119)) (node (lf 3539325) (lf 1107986671322464312) (lf 3539325) (lf 3539325)))))) (node (node (node (node (node (lf 155659) (lf 3473791) (lf 891820484265033796) (lf 155659)) (node (lf 1433647) (lf 8264898036627138740254) (lf 1433647) (lf 1433647)) (node (lf 1044945627757707400) (lf 9298167929425630068808) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203773485231) (lf 1130538762373087342) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11678236815) (lf 810733698323546128) (lf 11678236815) (lf 11678236815)) (node (lf 6936804533563976614036) (lf 7084360464600666636328) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1098995421161226388) (lf 1130538755527983112) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577896681) (lf 6051198665889813790732) (lf 16577896681) (lf 16577896681))) (node (node (lf 10537312397) (lf 98961281417232) (lf 10537312397) (lf 10537312397)) (node (lf 1548467) (lf 918828887218683948) (lf 1548467) (lf 1548467)) (node (lf 16980353237) (lf 891797948437413910) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 7305649324896429572116) (lf 3326217) (lf 3326217))) (node (node (lf 31338833158153) (lf 756690504540028956) (lf 31338833158153) (lf 31338833158153)) (node (lf 1581245) (lf 963869282075787316) (lf 1581245) (lf 1581245)) (node (lf 7449927719) (lf 129754184507500) (lf 7449927719) (lf 7449927719)) (node (lf 3227973) (lf 1098975077108449316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1368201) (lf 138546787147792) (lf 1108015258624950360) (lf 1368201)) (node (lf 131403519221903) (lf 9371729702649489375262) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 1008923970718318670) (lf 121509793800333) (lf 121509793800333)) (node (lf 16577896691) (lf 8559955857719852957704) (lf 16577896691) (lf 16577896691))) (node (node (lf 12080873621) (lf 864777994168942608) (lf 12080873621) (lf 12080873621)) (node (lf 65424633159703) (lf 8265006128515753967656) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951382) (lf 137998105247756) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056427) (lf 828759097855115276) (lf 2056427) (lf 2056427))) (node (node (lf 15033680028) (lf 918839882200645648) (lf 15033680028) (lf 15033680028)) (node (lf 4362575917) (lf 7379517380278345973806) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 138000521789476) (lf 15101321431) (lf 15101321431)) (node (lf 3473693) (lf 6125057705276382412822) (lf 3473693) (lf 3473693))) (node (node (lf 97318121808009) (lf 7895990175650529263644) (lf 97318121808009) (lf 97318121808009)) (node (lf 125907840344261) (lf 900819986267308086) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047028777) (lf 1130533261190987832) (lf 7047028777) (lf 7047028777)) (node (lf 3277145) (lf 1098968476817227812) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1006739467) (lf 864790088998453300) (lf 1006739467) (lf 1006739467)) (node (lf 105564995961000) (lf 7527172388865490616350) (lf 105564995961000) (lf 105564995961000)) (node (lf 5302198289) (lf 138001057775643) (lf 5302198289) (lf 5302198289)) (node (lf 139104664576181) (lf 8560036922513145774088) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429708439) (lf 954855485616750608) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361651826838) (lf 963862685006020648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 1130531059349127182) (lf 1007711) (lf 1007711)) (node (lf 17114783967) (lf 675618015336906766) (lf 17114783967) (lf 17114783967))) (node (node (lf 125905692598437) (lf 963882476215304208) (lf 125905692598437) (lf 125905692598437)) (node (lf 12684992669) (lf 7896125293534955274286) (lf 12684992669) (lf 12684992669)) (node (lf 1990887) (lf 96768164585510) (lf 1990887) (lf 1990887)) (node (lf 3227943) (lf 891809493309505558) (lf 3227943) (lf 3227943))) (node (node (lf 3154485291) (lf 9298023790048298139676) (lf 3154485291) (lf 3154485291)) (node (lf 14430052551) (lf 9371954895824997842998) (lf 14430052551) (lf 14430052551)) (node (lf 9224444023324234301610) (lf 1044943975603830854) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342691) (lf 8560181054193896308774) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11544002701) (lf 112155421147171) (lf 11544002701) (lf 11544002701)) (node (lf 93089501971846011145191444) (lf 8265096195010743402526) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 133055269994707) (lf 138000521560072) (lf 133055269994707) (lf 133055269994707)) (node (lf 65427854778423) (lf 882780299661443080) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1261056277933637652) (lf 1144008871808172048) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12416639157) (lf 810742496161595436) (lf 12416639157) (lf 12416639157)) (node (lf 1663131) (lf 137998642118676) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1071953477867782158) (lf 3195139) (lf 3195139))) (node (node (lf 11745435815) (lf 1144037459110920208) (lf 11745435815) (lf 11745435815)) (node (lf 12953575583) (lf 7379517383576880857140) (lf 12953575583) (lf 12953575583)) (node (lf 15638241477) (lf 1130537658029604902) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 1071939182068957206) (lf 3408183) (lf 3408183))) (node (node (lf 130304007577771) (lf 9371900838335818137628) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028805) (lf 9298122889031309770816) (lf 7047028805) (lf 7047028805)) (node (lf 1135037413930598604) (lf 135250333057112) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3277175) (lf 1062977067220303976) (lf 3277175) (lf 3277175))))) (node (node (node (node (lf 872488965) (lf 86865915133968) (lf 1098986069003272260) (lf 872488965)) (node (lf 61026049777679) (lf 7379472335485979164702) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772262603) (lf 963882476215320652) (lf 15772262603) (lf 15772262603)) (node (lf 131407344877742) (lf 8559919828922833928200) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1140957193) (lf 918820090991050768) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 8264952085320225423400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 1130484879725854732) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577798329) (lf 7305586270103599759372) (lf 16577798329) (lf 16577798329))) (node (node (lf 1302559) (lf 1135006070465789968) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 1008900880974069804) (lf 1564851) (lf 1564851)) (node (lf 16980353181) (lf 1044920335768289302) (lf 16980353181) (lf 16980353181)) (node (lf 3326221) (lf 792724803814735892) (lf 3326221) (lf 3326221))) (node (node (lf 10920724715757726105608) (lf 9297915703657241051164) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1581233) (lf 8265096207105371308084) (lf 1581233) (lf 1581233)) (node (lf 16040927463) (lf 138005085290612) (lf 16040927463) (lf 16040927463)) (node (lf 3211591) (lf 8560118002699601379364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1630351) (lf 85767142006812) (lf 1630351) (lf 1630351)) (node (lf 8781505959783715651750) (lf 9371756724247253647390) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1062962225558880396) (lf 1144037459110920270) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 7231799291609604079624) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 954849988058529808) (lf 1237015) (lf 1237015)) (node (lf 93696104730988573316399126) (lf 7822320299542938452008) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287348821) (lf 1130533258238197772) (lf 53332287348821) (lf 53332287348821)) (node (lf 14020088513050675216444) (lf 1062946278478807052) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15033958556) (lf 1008911876090232848) (lf 15033958556) (lf 15033958556)) (node (lf 4094074909) (lf 9297978763947629002798) (lf 4094074909) (lf 4094074909)) (node (lf 17114587295) (lf 891802896575283236) (lf 17114587295) (lf 17114587295)) (node (lf 3408159) (lf 7305649325995941199894) (lf 3408159) (lf 3408159))) (node (node (lf 128104447385737) (lf 810733700068573212) (lf 128104447385737) (lf 128104447385737)) (node (lf 116561924391109) (lf 918834384776822838) (lf 116561924391109) (lf 116561924391109)) (node (lf 128108608430249) (lf 891820488761327684) (lf 128108608430249) (lf 128108608430249)) (node (lf 3539291) (lf 828759099599945766) (lf 3539291) (lf 3539291)))) (node (node (node (lf 42333143932939) (lf 1144014369366499382) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 9298059819944828796958) (lf 12282405043) (lf 12282405043)) (node (lf 630857) (lf 138005219033115) (lf 630857) (lf 630857)) (node (lf 16443547829) (lf 96766150770696) (lf 16443547829) (lf 16443547829))) (node (node (lf 1543675913) (lf 1144006672784883728) (lf 1543675913) (lf 1543675913)) (node (lf 31339772813353) (lf 7896161319033439420456) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810643) (lf 1130534357884059662) (lf 1810643) (lf 1810643)) (node (lf 2089213) (lf 6789140487533087719438) (lf 2089213) (lf 2089213))) (node (node (lf 1026919682631073957) (lf 116553870327824) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 4362592311) (lf 1008901980485697582) (lf 4362592311) (lf 4362592311)) (node (lf 7315726437) (lf 1130504672680280102) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 1071953478404653078) (lf 3309867) (lf 3309867))) (node (node (lf 11745468587) (lf 9298059818845317169180) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 8265042170506912530496) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1071965573368102982) (lf 8389501029) (lf 8389501029)) (node (lf 3309929) (lf 891813893100847160) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1171471) (lf 116553870327875) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 9298122870339612098590) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327403610133) (lf 891797947497889800) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577880247) (lf 8560181037701221892104) (lf 16577880247) (lf 16577880247))) (node (node (lf 237595) (lf 900815587817930768) (lf 237595) (lf 237595)) (node (lf 12953526453) (lf 7379517379178834346028) (lf 12953526453) (lf 12953526453)) (node (lf 8389402717) (lf 1130534358286712852) (lf 8389402717) (lf 8389402717)) (node (lf 3318163) (lf 1071934784022446094) (lf 3318163) (lf 3318163))) (node (node (lf 15503532199) (lf 6420178592157042720796) (lf 15503532199) (lf 15503532199)) (node (lf 17114325175) (lf 864790089736650804) (lf 17114325175) (lf 17114325175)) (node (lf 15906676901) (lf 101166882185272) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 6789149506826970382372) (lf 3391803) (lf 3391803))) (node (node (lf 130304007577765) (lf 9298167905236374257692) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259970569) (lf 7822338331533634011208) (lf 57729259970569) (lf 57729259970569)) (node (lf 9298226494919463764140) (lf 1130534363923857512) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3219847) (lf 882806687940509752) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1409392645) (lf 109955995164688) (lf 1044943972181147718) (lf 1409392645)) (node (lf 11142328850567594852366) (lf 8264916051025648255006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315497029) (lf 8265096220299510841420) (lf 7315497029) (lf 7315497029)) (node (lf 7449976937) (lf 6789041405042750504968) (lf 7449976937) (lf 7449976937))) (node (node (lf 1946329107) (lf 1008892084880637968) (lf 1946329107) (lf 1946329107)) (node (lf 65425170178103) (lf 7379517376979811090472) (lf 65425170178103) (lf 65425170178103)) (node (lf 103366625961301253300994070) (lf 1130493675819008012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1908921) (lf 792723703766220812) (lf 1908921) (lf 1908921))) (node (node (lf 10551960982613777399822) (lf 918834384642424848) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 9371900847131911159852) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 1071941933532561430) (lf 8523620447) (lf 8523620447)) (node (lf 3457297) (lf 1071953478270435348) (lf 3457297) (lf 3457297))) (node (node (lf 101716168335525) (lf 7379472334386467536924) (lf 101716168335525) (lf 101716168335525)) (node (lf 680003) (lf 9298167918430513791028) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 138005219508342) (lf 16577847527) (lf 16577847527)) (node (lf 3342663) (lf 891802892078989348) (lf 3342663) (lf 3342663)))) (node (node (node (lf 891803995751956616) (lf 1144001175226966046) (lf 891803995751956616) (lf 891803995751956616)) (node (lf 8781505959233624260750) (lf 8264961087021922041886) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7449731143) (lf 9371954912317672259668) (lf 7449731143) (lf 7449731143)) (node (lf 68727329300533) (lf 792723703497785352) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 5838725143) (lf 1144001175226662928) (lf 5838725143) (lf 5838725143)) (node (lf 100617327796375) (lf 9371846801737359360040) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510288981) (lf 738675560569667598) (lf 6510288981) (lf 6510288981)) (node (lf 9335178535360133824700) (lf 9076689873965052117004) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 417827) (lf 109956397858832) (lf 417827) (lf 417827)) (node (lf 8389107741) (lf 8265006131814288850990) (lf 8389107741) (lf 8389107741)) (node (lf 827459) (lf 1044925283906158628) (lf 827459) (lf 827459)) (node (lf 3178789) (lf 9002749780780306956310) (lf 3178789) (lf 3178789))) (node (node (lf 128105521160329) (lf 819740899323330588) (lf 128105521160329) (lf 128105521160329)) (node (lf 1630279) (lf 1008906378532208694) (lf 1630279) (lf 1630279)) (node (lf 15638012073) (lf 1044942876092203076) (lf 15638012073) (lf 15638012073)) (node (lf 3440993) (lf 1107982276497424422) (lf 3440993) (lf 3440993)))) (node (node (node (lf 42333143965709) (lf 954868679756505152) (lf 42333143965709) (lf 42333143965709)) (node (lf 1482805) (lf 8265060166213724373022) (lf 1482805) (lf 1482805)) (node (lf 6510157841) (lf 698140414741495816) (lf 6510157841) (lf 6510157841)) (node (lf 134705544077493) (lf 1107982274484158472) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5972877321) (lf 864785690750451728) (lf 5972877321) (lf 5972877321)) (node (lf 3825655849) (lf 9298167911833444024360) (lf 3825655849) (lf 3825655849)) (node (lf 1827027) (lf 1130494775867523092) (lf 1827027) (lf 1827027)) (node (lf 17114603713) (lf 9002749776382260445198) (lf 17114603713) (lf 17114603713))) (node (node (lf 1368103) (lf 139646433083408) (lf 1368103) (lf 1368103)) (node (lf 4228309039) (lf 9298113871936450363438) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 91269867700262) (lf 7852630117) (lf 7852630117)) (node (lf 3506477) (lf 8560117995003019984918) (lf 3506477) (lf 3506477))) (node (node (lf 1417261) (lf 8265060165114212745244) (lf 1417261) (lf 1417261)) (node (lf 40136939708425) (lf 954868679756595264) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792233005) (lf 1130538759688732742) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457393) (lf 1071957878195994680) (lf 3457393) (lf 3457393)))) (node (node (node (lf 43433863553039) (lf 138546787237955) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702322573461) (lf 9372080983420424912926) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974708232082422267924) (lf 1044920334828765192) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 1062924286098604040) (lf 16577781975) (lf 16577781975))) (node (node (lf 1286299) (lf 963865983540641808) (lf 1286299) (lf 1286299)) (node (lf 516157) (lf 9297978762848117375020) (lf 516157) (lf 516157)) (node (lf 6241820701) (lf 1130493676490096662) (lf 6241820701) (lf 6241820701)) (node (lf 3449251) (lf 792716007721582612) (lf 3449251) (lf 3449251))) (node (node (lf 1035927981531660455) (lf 7822131141761518780444) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1581121) (lf 900818886755680308) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 138001864065092) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3408193) (lf 8707610890496253411364) (lf 3408193) (lf 3408193))) (node (node (lf 130304812884133) (lf 6420223629252828135454) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745161) (lf 954873077803106376) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449960495) (lf 1071986464089030764) (lf 7449960495) (lf 7449960495)) (node (lf 3441021) (lf 9076689898154307928120) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 4630683653) (lf 116553870237712) (lf 9076843028238220197958) (lf 4630683653)) (node (lf 105015240155303) (lf 783713201815928862) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886871749) (lf 963886874261880910) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522370664) (lf 792714907404632072) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 5704687637) (lf 774706000279355408) (lf 5704687637) (lf 5704687637)) (node (lf 30239992635415) (lf 9371765736944066543656) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804653068487) (lf 1130504670935449612) (lf 135804653068487) (lf 135804653068487)) (node (lf 1040507) (lf 738667310608580620) (lf 1040507) (lf 1040507))) (node (node (lf 15100797085) (lf 1008906378532012048) (lf 15100797085) (lf 15100797085)) (node (lf 2056363) (lf 9298167914032467279916) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 3424537) (lf 891794095985967124) (lf 3424537) (lf 3424537))) (node (node (lf 97318121824393) (lf 9371720694350722990108) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926090784102505085681668) (lf 864791189248278582) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16577781927) (lf 138001058037816) (lf 16577781927) (lf 16577781927)) (node (lf 3424597) (lf 9076689887159191650340) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899282953) (lf 864785690951942188) (lf 4899282953) (lf 4899282953)) (node (lf 106114751766697) (lf 7527136360068471586846) (lf 106114751766697) (lf 106114751766697)) (node (lf 61029271330831) (lf 9372081014206750490710) (lf 61029271330831) (lf 61029271330831)) (node (lf 13724904574675183108148) (lf 8707601867903835865096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 47832446984211) (lf 864783491727163408) (lf 47832446984211) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 8265060171711282511912) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778333) (lf 1130504671069667342) (lf 778333) (lf 778333)) (node (lf 14093884496544902398014) (lf 6051207674188580175886) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88255274378863047984037892) (lf 1135017065582231568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 8265042160611307880494) (lf 16980123837) (lf 16980123837)) (node (lf 1892581) (lf 1130537657895387172) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 7305658333195195957270) (lf 3309861) (lf 3309861))) (node (node (lf 8560118005452542083208) (lf 7379562406379015110684) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12027736546106405347394) (lf 9298113876334496874550) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 15906726091) (lf 1130534361507938372) (lf 15906726091) (lf 15906726091)) (node (lf 3162467) (lf 8707691956389057855526) (lf 3162467) (lf 3162467)))) (node (node (node (lf 81000833945388945089052676) (lf 918844280247222307) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638464533) (lf 963857187447881758) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167571) (lf 747682759421771784) (lf 5839167571) (lf 5839167571)) (node (lf 69826975260727) (lf 8707691939896383438856) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 5973155861) (lf 954857684640038928) (lf 5973155861) (lf 5973155861)) (node (lf 4362543145) (lf 783720898397323308) (lf 4362543145) (lf 4362543145)) (node (lf 1728715) (lf 138000521658388) (lf 1728715) (lf 1728715)) (node (lf 1843393) (lf 828759097989333006) (lf 1843393) (lf 1843393))) (node (node (lf 10847144907794660253730) (lf 1008923970718318608) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 8523341871) (lf 9298167915131978907694) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1062940781927301158) (lf 7852564517) (lf 7852564517)) (node (lf 3506479) (lf 8707745990788493377558) (lf 3506479) (lf 3506479))) (node (node (lf 11068532857727317475340) (lf 1134992876326469660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 57730333745223) (lf 1144019866924728384) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127590605) (lf 138004547862616) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309941) (lf 127555160834136) (lf 3309941) (lf 3309941)))) (node (node (node (lf 9961593097067841052682) (lf 1144052852273938499) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 134702591025317) (lf 9297933724652820332584) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470204565) (lf 1071941932593037320) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805995245751) (lf 8781695088973470040072) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164980977407000588) (lf 819754091852234768) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516139) (lf 900814488709169196) (lf 516139) (lf 516139)) (node (lf 15101305045) (lf 138000521674774) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 6125057704176870785044) (lf 3178761) (lf 3178761))) (node (node (lf 57727112241189) (lf 9371657643955939688476) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 9298059832039456702516) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047274567) (lf 16845766744) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 96768029818916) (lf 3522881) (lf 3522881))) (node (node (lf 8707655931444491223180) (lf 7379454321087469649950) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 1144024264971239496) (lf 128106595131529) (lf 128106595131529)) (node (lf 8523735087) (lf 1108015261108060268) (lf 8523735087) (lf 8523735087)) (node (lf 3359103) (lf 8707908139066776682552) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548875) (lf 3506559) (lf 8560181070686570725444) (lf 548875)) (node (lf 25841409253391) (lf 9371702681051725103134) (lf 25841409253391) (lf 25841409253391)) (node (lf 127556839325832) (lf 9371954905720602493000) (lf 127556839325832) (lf 127556839325832)) (node (lf 140203773452463) (lf 1130538762775740532) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 9346855575561) (lf 819740897712504848) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759972) (lf 7379508369780556333096) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002017000365523092) (lf 698136016963354636) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577896633) (lf 6051207673089068548108) (lf 16577896633) (lf 16577896633))) (node (node (lf 12684861581) (lf 954862082686615568) (lf 12684861581) (lf 12684861581)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 14832803997) (lf 1130512368188047382) (lf 14832803997) (lf 14832803997)) (node (lf 3178765) (lf 738671708655091732) (lf 3178765) (lf 3178765))) (node (node (lf 57728185999397) (lf 7822176177757792567324) (lf 57728185999397) (lf 57728185999397)) (node (lf 12953526449) (lf 1008905279020580916) (lf 12953526449) (lf 12953526449)) (node (lf 7986798663) (lf 138004548419692) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 1107982276363206692) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1630345) (lf 139646432731152) (lf 9076861061328427384936) (lf 1630345)) (node (lf 96218744414351) (lf 6715425577628246376478) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1135024762163740750) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662547) (lf 8781316786604770230280) (lf 16443662547) (lf 16443662547))) (node (node (lf 14228357269) (lf 900806791724777488) (lf 14228357269) (lf 14228357269)) (node (lf 93694038668630720082395158) (lf 9371810772940340330536) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1108003719927611542) (lf 1044920335097200652) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2072701) (lf 891809492638416908) (lf 2072701) (lf 2072701))) (node (node (lf 123158188507292) (lf 105558351282192) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362575901) (lf 7822239238048180518958) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 828752501791981604) (lf 15101321375) (lf 15101321375)) (node (lf 3490077) (lf 792723704437309462) (lf 3490077) (lf 3490077))) (node (node (lf 128104984289445) (lf 8264925057125391384604) (lf 128104984289445) (lf 128104984289445)) (node (lf 125908377215173) (lf 8265042165009354391606) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282128667113555558440) (lf 1130534360702631992) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3359067) (lf 1107975676206186532) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1155085) (lf 98961281417251) (lf 1155085) (lf 1155085)) (node (lf 105564995944616) (lf 900806792127774750) (lf 105564995944616) (lf 105564995944616)) (node (lf 794703) (lf 129752774959212) (lf 794703) (lf 794703)) (node (lf 16980549845) (lf 8707610875103090622472) (lf 16980549845) (lf 16980549845))) (node (node (lf 118209782210711) (lf 963862685005709328) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 1008898681950814248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778267) (lf 1062934733740933134) (lf 778267) (lf 778267)) (node (lf 17114718431) (lf 9076473702282449567758) (lf 17114718431) (lf 17114718431))) (node (node (lf 125906229469349) (lf 1008918473160097808) (lf 125906229469349) (lf 125906229469349)) (node (lf 16980091053) (lf 8265060175009817395246) (lf 16980091053) (lf 16980091053)) (node (lf 1990891) (lf 96768164323366) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 96767090294806) (lf 3309863) (lf 3309863))) (node (node (lf 7181017131) (lf 7527172387765978988572) (lf 7181017131) (lf 7181017131)) (node (lf 15503794375) (lf 9372080996614564446262) (lf 15503794375) (lf 15503794375)) (node (lf 1941613) (lf 1130531063107223622) (lf 1941613) (lf 1941613)) (node (lf 3178857) (lf 1044926379995103270) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13691486349) (lf 954875276826345539) (lf 13691486349) (lf 13691486349)) (node (lf 93091568025198314593337380) (lf 9298113863140357341214) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 828747552714588168) (lf 1744981) (lf 1744981)) (node (lf 13798700558169410289718) (lf 8560172030501967134728) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1261056277933637640) (lf 810743593928343568) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115288719529) (lf 8264952087519248678956) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956932425629850) (lf 1130531059751780372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3219847) (lf 1107982274886811662) (lf 3219847) (lf 3219847))) (node (node (lf 127005338443943) (lf 1144052852273938448) (lf 127005338443943) (lf 127005338443943)) (node (lf 17114341567) (lf 819754093462863924) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 1107976778201088038) (lf 15638241445) (lf 15638241445)) (node (lf 3424567) (lf 9076843001849941131286) (lf 3424567) (lf 3424567))) (node (node (lf 95119232770189) (lf 8265105201110486532124) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 9298167925027583557696) (lf 4899512329) (lf 4899512329)) (node (lf 1135037413930598572) (lf 138005219033176) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342711) (lf 1071984266475061352) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1409359877) (lf 92363473354768) (lf 8707908145663846449220) (lf 1409359877)) (node (lf 11142112669538808283150) (lf 774706002561171486) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15705145547) (lf 1008918473160114252) (lf 15705145547) (lf 15705145547)) (node (lf 139654017663150) (lf 6051171642093026263048) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1224988445433233416) (lf 85767141687312) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9002857885867424645268) (lf 9297969753449839362088) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 698140415009931276) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007273) (lf 675616915825278988) (lf 2007273) (lf 2007273))) (node (node (lf 10551816850382935736334) (lf 1144013269854748688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1564843) (lf 1135001672419491884) (lf 1564843) (lf 1564843)) (node (lf 1826911) (lf 1130531059885998102) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 828759098391986196) (lf 3162383) (lf 3162383))) (node (node (lf 10920940896786378440712) (lf 9371702679952213475356) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 565315) (lf 9298113875234985246772) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 135251742343195) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 8707691955289546227748) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1368215) (lf 1144000075715338268) (lf 1368215) (lf 1368215)) (node (lf 8781442908838841073806) (lf 7084369466302363254814) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1062970472097464460) (lf 1144052852273938510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16309182643) (lf 675614716802023432) (lf 16309182643) (lf 16309182643))) (node (node (lf 2080563219) (lf 963857187447488528) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 7896107275837910876200) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401685) (lf 1130534357749841932) (lf 5973401685) (lf 5973401685)) (node (lf 14020088513050138345532) (lf 1071953477733564428) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 303139) (lf 1135012667535654928) (lf 303139) (lf 303139)) (node (lf 8389107765) (lf 9371765740242601426990) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 1130512369127571492) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 738672808166719510) (lf 3440927) (lf 3440927))) (node (node (lf 101716705222793) (lf 8264952078723155656732) (lf 101716705222793) (lf 101716705222793)) (node (lf 125358017413317) (lf 8265060179407863906358) (lf 125358017413317) (lf 125358017413317)) (node (lf 15638241481) (lf 1130512371275055172) (lf 15638241481) (lf 15638241481)) (node (lf 3318163) (lf 96768164036646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 15944059559941) (lf 900825483422752832) (lf 15944059559941) (lf 15944059559941)) (node (lf 16308936883) (lf 9371846796239801221150) (lf 16308936883) (lf 16308936883)) (node (lf 794701) (lf 1130480481410842632) (lf 794701) (lf 794701)) (node (lf 16443416757) (lf 1044931879700856840) (lf 16443416757) (lf 16443416757))) (node (node (lf 3825393685) (lf 783720896249823248) (lf 3825393685) (lf 3825393685)) (node (lf 3825655861) (lf 8265096200508301541416) (lf 3825655861) (lf 3825655861)) (node (lf 1810635) (lf 1130485979774369812) (lf 1810635) (lf 1810635)) (node (lf 17114833121) (lf 7305649321597894688782) (lf 17114833121) (lf 17114833121))) (node (node (lf 125355869667493) (lf 117653516173328) (lf 125355869667493) (lf 125355869667493)) (node (lf 4362592303) (lf 1135002771931119662) (lf 4362592303) (lf 4362592303)) (node (lf 7852597349) (lf 1130511269750145062) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 1107982275423682582) (lf 3375405) (lf 3375405))) (node (node (lf 15772000427) (lf 9371846795140289593372) (lf 15772000427) (lf 15772000427)) (node (lf 4899528773) (lf 9371846814931498893376) (lf 4899528773) (lf 4899528773)) (node (lf 8389501005) (lf 1130534361642156102) (lf 8389501005) (lf 8389501005)) (node (lf 3342697) (lf 101166881636408) (lf 3342697) (lf 3342697)))) (node (node (node (lf 17043571204107) (lf 117653516173347) (lf 17043571204107) (lf 17043571204107)) (node (lf 101716973740181) (lf 9371909846634584522782) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327135043605) (lf 1130512367248523272) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 8707754990291166740488) (lf 17114783975) (lf 17114783975))) (node (node (lf 253979) (lf 918829986595848208) (lf 253979) (lf 253979)) (node (lf 12416622761) (lf 819749695416352812) (lf 12416622761) (lf 12416622761)) (node (lf 6510321693) (lf 1130537656821645332) (lf 6510321693) (lf 6510321693)) (node (lf 3326211) (lf 1107963581578280974) (lf 3326211) (lf 3326211))) (node (node (lf 12282355879) (lf 6641539521041959993372) (lf 12282355879) (lf 12282355879)) (node (lf 12819226783) (lf 8265006135112823734324) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 101166881923128) (lf 16443547845) (lf 16443547845)) (node (lf 3522875) (lf 7305658340891777351716) (lf 3522875) (lf 3522875))) (node (node (lf 103915728511117) (lf 9371954881531346681884) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047159881) (lf 8265060189303468556360) (lf 7047159881) (lf 7047159881)) (node (lf 1135037413527748780) (lf 1130537662458789992) (lf 1135037413527748780) (lf 1135037413527748780)) (node (lf 3375485) (lf 891813887195267128) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 2483134469) (lf 112155286593552) (lf 1062958370959065158) (lf 2483134469)) (node (lf 11142328850567594819598) (lf 9297933719155262193694) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5167947789) (lf 8265105227498765598796) (lf 5167947789) (lf 5167947789)) (node (lf 909421) (lf 8559928836122088685576) (lf 909421) (lf 909421))) (node (node (lf 1946329093) (lf 1134992876326060048) (lf 1946329093) (lf 1946329093)) (node (lf 31339772698647) (lf 7527091329569755938856) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 96767426265100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135256306679992) (lf 6789140486433576091660) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10671546511) (lf 100060793061392) (lf 10671546511) (lf 10671546511)) (node (lf 1466523) (lf 8265105209906579554348) (lf 1466523) (lf 1466523)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079)) (node (lf 3178773) (lf 828743701202665492) (lf 3178773) (lf 3178773))) (node (node (lf 92919941079177) (lf 774704903049543708) (lf 92919941079177) (lf 92919941079177)) (node (lf 1613893) (lf 9371954894725486215220) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 1130511270958104632) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 8560181053094384680996) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1122313) (lf 819747494782369827) (lf 1122313) (lf 1122313)) (node (lf 97318524526761) (lf 9297978755151535980574) (lf 97318524526761) (lf 97318524526761)) (node (lf 5302181903) (lf 9372081013107238862932) (lf 5302181903) (lf 5302181903)) (node (lf 68727329169461) (lf 6789140484234552836104) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5838921751) (lf 783718697226534928) (lf 5838921751) (lf 5838921751)) (node (lf 135801968418967) (lf 918826688195428392) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973385289) (lf 1130494775464869902) (lf 5973385289) (lf 5973385289)) (node (lf 2089087) (lf 1107962482066653196) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 954873077803057168) (lf 1351717) (lf 1351717)) (node (lf 12953559221) (lf 9298023799943902789678) (lf 12953559221) (lf 12953559221)) (node (lf 843843) (lf 1130531060825522212) (lf 843843) (lf 843843)) (node (lf 3195173) (lf 9076536757075279380502) (lf 3195173) (lf 3195173))) (node (node (lf 6789194545579406164104) (lf 7822239228152575868956) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 47834058006599) (lf 1135007169977630774) (lf 47834058006599) (lf 47834058006599)) (node (lf 1049465172316979368) (lf 1130531062973005892) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490145) (lf 7305739406784581795878) (lf 3490145) (lf 3490145)))) (node (node (node (lf 42334217707533) (lf 963875879145463872) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339638579237) (lf 9298077834343338311710) (lf 31339638579237) (lf 31339638579237)) (node (lf 598033) (lf 1130485978969063432) (lf 598033) (lf 598033)) (node (lf 9298262528114529304756) (lf 7305739390291907379208) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5973155863) (lf 900814488306286608) (lf 5973155863) (lf 5973155863)) (node (lf 35737953542185) (lf 9371954888128416448552) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827019) (lf 96766955577364) (lf 1827019) (lf 1827019)) (node (lf 2072801) (lf 9076536752677232869390) (lf 2072801) (lf 2072801))) (node (node (lf 30239724216359) (lf 1008922871206674448) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309023) (lf 8265105211006091182126) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 137999850078246) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 8781478923887937257494) (lf 3359023) (lf 3359023))) (node (node (lf 59926403915789) (lf 954848888547295260) (lf 59926403915789) (lf 59926403915789)) (node (lf 5973286983) (lf 963875879145553984) (lf 5973286983) (lf 5973286983)) (node (lf 139104127639757) (lf 127553751547992) (lf 139104127639757) (lf 139104127639757)) (node (lf 3482023) (lf 1107986675215024184) (lf 3482023) (lf 3482023)))) (node (node (node (lf 43432789794827) (lf 139646433083459) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916265447589) (lf 7379472340983537303592) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762974726248130400518164) (lf 1130531058946473992) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 1071931485487562760) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302683) (lf 1008901980485435408) (lf 1302683) (lf 1302683)) (node (lf 499755) (lf 864785691690139692) (lf 499755) (lf 499755)) (node (lf 8389369933) (lf 747682760361295894) (lf 8389369933) (lf 8389369933)) (node (lf 3482023) (lf 6789077440436839301140) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 7895918118056491204636) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 7822320306140008218676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892455) (lf 108863463579718) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 828759099465728036) (lf 3440961) (lf 3440961))) (node (node (lf 130303739076749) (lf 6641584558137745408030) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147973) (lf 963880277192065096) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523735143) (lf 1130534364192292972) (lf 8523735143) (lf 8523735143)) (node (lf 3473789) (lf 1044936275599753272) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 4630814725) (lf 117653516083216) (lf 9076861042636729712710) (lf 4630814725)) (node (lf 97318524477583) (lf 7895990176750040891422) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 1008922871206674510) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986913395) (lf 6789068426640514777096) (lf 7986913395) (lf 7986913395))) (node (node (lf 46732801187861) (lf 783713199668314128) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633258023) (lf 7379562412976084877352) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 891797947766325260) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072827) (lf 8560027917512914272268) (lf 2072827) (lf 2072827))) (node (node (lf 15101075615) (lf 1135007169977434128) (lf 15101075615) (lf 15101075615)) (node (lf 2056347) (lf 9371954890327439704108) (lf 2056347) (lf 2056347)) (node (lf 8523604047) (lf 747687708499165220) (lf 8523604047) (lf 8523604047)) (node (lf 3375389) (lf 1044916484390453268) (lf 3375389) (lf 3375389))) (node (node (lf 128104984289447) (lf 6715398554930970476572) (lf 128104984289447) (lf 128104984289447)) (node (lf 97926681079912863791333380) (lf 7822284278442500816950) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15503777959) (lf 1044936279022436408) (lf 15503777959) (lf 15503777959)) (node (lf 3359063) (lf 1044925280483475492) (lf 3359063) (lf 3359063)))) (node (node (node (lf 9740205152083120300036) (lf 954857684640227372) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 864788446912544936) (lf 864777995108745246) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 647245) (lf 9372081019704308629600) (lf 647245) (lf 647245)) (node (lf 16443662549) (lf 792724803009429512) (lf 16443662549) (lf 16443662549))) (node (node (lf 47832447049751) (lf 900812289282998288) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 9298077839840896450600) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 761939) (lf 1130511268139532302) (lf 761939) (lf 761939)) (node (lf 14093884496544365527102) (lf 792716007318929422) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88255274414891845003001860) (lf 1144024264971190288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 9298059828740921819182) (lf 12685058221) (lf 12685058221)) (node (lf 1925349) (lf 1107975678689460260) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 8560036930209727168534) (lf 3326245) (lf 3326245))) (node (node (lf 8560118009301034123400) (lf 864776895597117468) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 12027736550504451858498) (lf 8265105215404137693238) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906726059) (lf 1130538759554515012) (lf 15906726059) (lf 15906726059)) (node (lf 3195235) (lf 8781478932684030279718) (lf 3195235) (lf 3195235)))) (node (node (node (lf 81000834017446539126980612) (lf 109956397858883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 64325255864357) (lf 1008893184392675358) (lf 64325255864357) (lf 64325255864357)) (node (lf 14430150867) (lf 1130494775062216712) (lf 14430150867) (lf 14430150867)) (node (lf 65428660084791) (lf 8781478916191355863048) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5973155849) (lf 963864884028997648) (lf 5973155849) (lf 5973155849)) (node (lf 11511056563710617616424) (lf 8264925065921484406828) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2056403) (lf 828747553519894548) (lf 2056403) (lf 2056403)) (node (lf 139654889996480) (lf 891809492772634638) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 10847144912192706764834) (lf 1135024762163740688) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 8523341855) (lf 9371954891426951331886) (lf 8523341855) (lf 8523341855)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3391797) (lf 8560181045397803286550) (lf 3391797) (lf 3391797))) (node (node (lf 11068532865973856059404) (lf 1144000075715428380) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933166964745) (lf 8265096213702441074752) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127590573) (lf 130852286480472) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342709) (lf 129754184122456) (lf 3342709) (lf 3342709)))) (node (node (node (lf 9961593105863934074890) (lf 756690501989793808) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134702591025301) (lf 9371720700947792756776) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269653364932) (lf 1130534357481406472) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323415) (lf 9076842994153359736840) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020038606868) (lf 864790088797028368) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 8265042159511796252716) (lf 417835) (lf 417835)) (node (lf 15101305037) (lf 828747553654112278) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 792723704303091732) (lf 3211529) (lf 3211529))) (node (node (lf 31338833174537) (lf 6715371533333206204444) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028280) (lf 9371846808334429126708) (lf 175926223028280) (lf 175926223028280)) (node (lf 7047274535) (lf 127555161251944) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 1044931881579905060) (lf 3547567) (lf 3547567))) (node (node (lf 8707709976289488486540) (lf 7527028273677414498334) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 127556839325892) (lf 8265096218100487585864) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449731119) (lf 1130538762238869612) (lf 7449731119) (lf 7449731119)) (node (lf 3383707) (lf 8781695115361749106744) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p30817 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46268378376877f0e441df518788ca139a887c105071a04b223dc47b221d4616098820d02b90e861c783a0a2d704c40af515d826215fc8ae5139826245ac1069138a307021c01f5181820a02921dfc48f077d45fe2a79114a2fb16ec3618608893b16f42734499893a12628bdc361058145e62c685b6a2ef0dd4091470f8fd61c3a3b5c7ff0ed60c028bac387048d45ce2d88548a2e3018c05351638876458c8b5516f82ee010a8b6c0a70746019a8b5c58308760ef28b4c5470c19459e14b913a8fcf199c3f38748891319e41614485890a133424451658cf2129a8b1c07f0e221e3a8b0c53f0c19457e26e84d70941457614b815e84f309e41378320a2b744d48acd12d21f5455e0828122a2ab0e44152870322a744ec896d12d0f25454621383ae884b109420f84e689331264273514f820a019a8a6c6690a91452e1fb85b68fcf1dc43f347bf870e09123c3c7ed0f7e14ea31cc01308d2135431c86ed8dda1e1a3f0c7eb0fc143ee098858921f545261c780130741451e2dd860ca28b163430651438e421cb28a0c1d1064144fe00984d4a27b04c42c482a502bd44ee098858b02bd44e63c9912d02b944de08280a6a26b0e442c3848d077d44ce0d78042a263187c333512f83de078c190512d8f5e1d1a895c205048944a60f9842700d1449e2a685a68c27165434085470c2544962d39123a1b61f1a26ac38f0ab611a41d044a987f20ec2253c4a709aa12a2890c45f09491896312856f0a91447e23583a0a23b0a9438c511b870e048a381c58709260efa162c7af0e050b0e161830d0589434609790d08e3304c438c5119840a183a757c7450e231f8c38847198afe057a147c7d10e310a2e147830505153aae29584a495d30ca4191832515d127d6039807513e917be75586191d5d17ae2f7853f0bd5445e27f84328ea71f5c3a951158afa169a889c1c5042944462b98152a21f11e4273510d86d20af2885c44b08b211446075047842a1a7482351098ad6423209ec12f002e075c09e510781460a22861c36321854416404876f86021dfc3b751038556200c3b3c7e90ecd440607a8066a1ff118431847d98fb21e3287ec6390f921f663f687d8a1f70a640af50f98b160ef61c883bca1ef0e441df47db8fa21f6a87ac5990a9143ce3a086fc8d8f1b1c30750f18e821f1a3cbd0db0f2d43be1c883bd0f1700fc3c587eb0df943b61f983d918dd43ae0e6822aa1d3111c22c88c2a1cf36a412e8cee8f3b1fa43ce50e58a921a8c31584e6a1c704bc00b85530281438618087730ffe1daa3f8c34f06f11bce3f886f321bf1ecc29850dd86521aaa354c4ed0d510e7e1c7839e87730e441dc50db8fd61e2a86cc12f02791aae34d86aaa1af05940dc50d58d360cbc35546278d46189a869c38f0aa20f941cf47398e161ce2313c62709cd434612e8553003604fa867c55107d2169a863d0c70a61433628183a30855432e07783570166044a855c0ef06b601e408a4651869e42aa321c6510c861522864c3330baa1aba863c37d218b1edc3dc877aa187073411c8230a1831a7c28286470d6942fe24b86f50e5d42f620b805c8dcf15c413e81a902a11b9600586e70dc942ee2e0840ea1731ff43d8471d8fd21c7285bc3710d950eae2b283aaa16b154c09e50b384a20c82858c503085d42be3278696a15b093415f50ab86520df2854c47d0155429e19290308d971a8436547698fa21da23eec45f09cd1bb637687dc9997333466584e6a14b1cdc3e450a38ae60eba39fc50b02591cde3f687368de31bc439f421d843a086419047a58fa21e92314c2730ae218a432b509b89f613bc58e472ba1361caa850c5f104611aa634d86a8a13f16ec304509d87163d0a84dc7ff0f6142662818480a12f1b4436986cd17cd1c2e3f1870aa12b13fc21547838fda1e0a3cfc7ff0f3d1e8e39087b28ea31fcc3a847a18f721e8a37ac6f50f41424e3c387af0e79424619c9074a11f1e0c3f687c8a11b16ec2f3508b8ec21fa43fa50898b2a1822843c1cd045942162a285470c11420e29e853f0c1142061c087f8a0ff011c2e390748fab0d7c51846f78dee1f5282fc33120bd41f63fe87eea0f71a7428f85fb0d7141e61639077862a08d2839c69d0a3e0d4c2fd907306f541d60e681fea0631a7481850738e261afa818c5fb206141c634f83470bc61ad2826c69b2099413e1a6904ea0df1dd4390c7f30e4141b68298378a0d7050c19f81f896030ca41928b00a0d309a4833c7750ebf1fcc3af506588ba125a831c0930c66120a830c5d103bd417e27d85d10d5d41761269056a0b70ca419389cca0b301cc290903ea0af073419f8320a0ab03b427d80fea0a741043ba5051867e08040ff81430489413e12582aaa09b13ec356504b8ade0ec23a0c7eb0e81184638982f48c1f183c2a18610947728ec824c07320711ef6404877d86f21bee37d877c8dc71b8c3de853aa08f1afc822c8050eb71f5c3ad47578ffe1d5a821c45f090541063f987f0a0731a7481c503f81de0d441be8115207b1dcc81dc7ff0e5540e629080ef0bf60d7c35f8115206f201c399c7b90e651ff63ff87fca06b011c0ff5033867e07ea818c3530a3e1afc393c37d0e271ff43ff87728df30c9c076837d00a61dec08083818df21c9a1bfc7210fe61c4a17ac38105ea0dfa817c40d085140b6169834d06fd) (ReplayFast.packedGroup 6 0x1fe1e68f711f3e3e548d88437234e1ee43c783870e22186c7d091291d3a0224022912b00fd1ee67b891a721b61f1c21b8f9f23563e2c2d38fa70a9e1a0c7d241f1804e459c3e883cd03e23b247698ecf2362008c75e848f21ee1e543a487b8928b29740598bb28f7345747668387048a08140b0868b054a3b5a3a2d0850d0107c63e8802707fe07c47b98f6f086e186c7ba80231e4a1d1404491291d251d168e98f6e83e31f4401383ff22ce46c43dc81f11f2e10dc0118f31091e253c0448e9f01a245b478441f18fa2008c3a284371f363cb40f8808901a23a6a0f8c38701a23c146978d2d087e186c12282471f32073411181f1064209bc055868b07463e744a24745870e0f343a2808908b23c2c0688e9b234e123c3c887a50976119c30d8e85014e02ac07a810504de325430c8245233a088c7504e9b9d3645b47824f0b8c364722742cf0b22523a123a2c387079a1d148d3878f0f2a1c443a4861b048a081403f808102c2011405991c99d0e44a47994745870e3cb40688f050e8a3a6c8b6c10522d91d16022894f016e02d403e87110e8a473a79ac46707651ee63dc8f8d004647323dcc7d1004e0f3401187b9086e3e2479a8f2c8f731f4401383ff00461ee47c48f29091e253c04491c91d2d47562b583b28f730f340c08f350f71474e247894ea3a3034474251cfa25605828e6c0d71e613cde7b58f7b22aa3cda8e5c38b02593cde3458f869e6b45743a38793234e46da3dcc3cd1e5a469c86d87c7086e417c79b8f311e5e1ee43418f34a24b15f41de855122494726894861b1f1d471e27f8428a383104420a8069237f07cc7d0516780821f42827c55102bd1f4601287d09e03470478080d11f153c0e78180d11f213bf62a785a69493006482747d18fa2008c5248efd22ce010a898c68d1dae0a948985167804e3b3c764858b1d7a05dc0da8ecd22ce1d1c3c990f7091e3b4277eca490fa2008c77e91bf008547162ad83a0a37f05dc0da91bf086e3c9c8e28f6d01ae3df28e2d1b31eed46fe0da80271e5a46dc7c44efda36a29265248efd1d9542d605b90f69dfb292401187d100863af476480271d9e05dc0d78ecd1dfa46ca524c043004e1f440118a491e4e06e40bb8f7f1ef63dac8d3915521b63e1c3e386871f0a1ee47be4a49804e1f4401181af238a292421b8f6f1f123bf614b844b1272244c05a88a706d604642938447127529260d787d1004624d485a8bf7016e02d45d28a4906d60464293845917f129260bb8a49016e471c08291bf20be3bf47b651bfa37e3e228e3c123047a019285ac08902ee42d474d91b31d2d47160d781771e5a3cc47928f29086e469c2be905f21b61f1c8e280891d0e445489385511e66454479551c585a60e3449151c39efa034477f51c1819e035c78351bf819e3c128dec303058d3bf60678efc8017002c03f51bb8aca0eba8d8c57f0b163e5a3e8c0270fa246d48d851b98f2602d41e051b781ae3e528dac1b3008546ce14b905ea3633df41eb8f7a8fc71f8c7bb400b8e22002a8d7c48109ba10aa7cec48f09223e728d6ce87091e3a728d5cf8b1f3e06047b84f9b887210dc7cd504b88fa412a8c9c52d023145666968d2f09cd41e61b490789e6f0a5c14c8f36a273105c1cf50c981123a5285ac0891d2a06747495061a076044a82fd15321f1413e20b90d29f4f3dc47d3915921f13abe00a846b082e0e723f2c7e521f11ffe2b583ae8fe716342db86d121051fb640087eba0821dfa3f4c07f1d5e05723e8c7d11f2a0f647cf47e58f2a1d240ae47e39efe06047b547d78522032a3e8c3ef07ae3e5a31cc3eb0c711f162bf91928f87160c89c47c1866641823dcc3dd22fd1c0e1c887028f6f04bc85a47af8d36432207fc0ed01fd043e077810e822b03bc08a46b18d361ac209dc12f027505060978140827f04bc09f410181da0402081c0ed020503ee07680fa81fb03b407e439b871e0e6a1cec38f07391eb6165904e822703bc089411181de04420b0c13102c1056e098815a82bb04c40ae46bb8d3a1aea360c69d0d811af634e86bc8d731a7435c477f8d36417a356c69b0d590eee1c883ba87830e441e046af8d361aba35fc69d0d7d1ca63bf87288ee31ee43db46ef8ee21bba386c7710e191c163b887048dd71ebc37547938f5e1e4a3a5c7d70e951c563eb87148ec31fa43b046e98fe61ba2180c7f306011d363ff874c8ec71ffc3b147ab8fa21f923ccc7e30f311c263f687088dc31fac370453b8f8a14ea3d4c7c30a751e9e3e0853a89931eb4264476d8f5613223a6c7a709911ba63d484c886031db418041cb8e9a072a005c6e900151b86370800a8dd71bac00546ef8dde002a8d4c5470bcd469e2c58437077946962cb83caa1ff0f7c89a45598d4643fa09ec559027942ae29090aaa1a3061c86846318d4618c2085c0f50215171635285c4823303dc08c46b58d3e1ad2826c335209941c62849070a3470c5418782bea23f0fa488f42038c8e1b7a0afc57f026246440af41fd83fa0c1c10151a18b7617928cfc10d025545462b59150a33b091482b8246a0bb0da482e519b84aa02aa3a4c7710e9145760c0915ca3330dbc0955197871604aa8cac529216d447e00e90cf211e447a8c9c18121f6464687885a6a31f1b943c642b1856246362ce8174a3171ecc3cdc7f30f35447e1c78551223d)) (q (ReplayFast.packedGroup 6 0x407e81b8114a027166c1e550038c061afa7f5c09901fd3f2e84582689f570c540fd4103808e040a7d4c6630d793e96125876a9f3b420c8bc47a18f42201a7b4c0ad0cb20b02785c163045505362b3814c9e1315948a54f058ac615948084ed7803e3e4484984d49d03162c0ae420b8aa6004437f86fd0e6e1d043db813f08660cac0e28ef282c33c2410581611d023fac1128085022e3b5a779c57f086645ac12583551de53c0e1aa81c51de70c043ac82149de311bc8e2420b9de6082a75cc57f219d082e7b48f0302c23a04778820b2026004c785803f0dfe1c2478280f9020a3ae402290bc9ed33c0c0b08e810416404c0098f0b007e1bfc39b87831e0a3da40538e8508ce3eac1d082830ab640aa7b4c0a51e093c2e778816101163a02781c1611d02082c785901284173bcc7819024840f154c008857f0dfe1bf439b87410f6e04fc219916b04960cac103820b0ed61d3c0ef4ef39e0a3bcc7e581611d0205ec0bf81831f56400c7cd90269e073bc40b08e8101163e747b48f031d723c140b08e81007e037c00890031f4a3eaa7b4c6fd21b63bcc7e58ef102c23a047ce91a71ed2407a781cf051de63f2c77881611d023c0c81381830afe42a4825902b0a9e40941fa8fa8a1533bcc7e581611d023c0c8138ef103060f3489582c50f9a42a28b4c54522d142a67798fcb0afe058474081831e0a169c2a9854f1f5640ac14190a89e073bc40b08e81010e00347798fcb204a460c80f858b07be10dc877817b1e063eaa8c1d02502c23a047b4c03101aa3da28b6c5730761459e162803e9d0b157c74251398ae20a0c0a851318ae60eca779cef3005e3da27d4cfa9225700348c15129811a00fa814c1a304fa05427d4c2c50f9a169a784cf09204e18648144fa7841a10ca7d2c1051e4709ec0524f059e0a3c8a7d0c55f073e436420881d500d13e760b08e8107e240927cdc1ab0ace3e6613d81509f23097c7c84f958abe0e7a7c8c55d027d3e0e2af91389e6f160c006808d086a43ba79ac40d0b893cce12682c09e5f04140324f2d822e455a784c1611d021a547844f2b840a1f92794c5850116083401f8f25a1e60572785c3eb20493c160b08f051d013c2680180df20493c1e2c885b69daf3b5c7b44f0382ee0584740856702a23c0c7b4802f1f9605fc80181611d0209ec7918f0581b64092781c1611d02034c066900304f63c8a780c3f7075d3bce0b08e811daf035481247078dc21c1c02f4ed5852e45aa768c57102a13b3e00f83d3027e429488a4ecd849a0da41604ebd867e41d2757c567029d05860b08fea9d43123c1eb90f69d3f15cc0a84e9d861e07fa74dc573029d3a660f5814e82c340940b08f23004603447b44e978722463c1df416182c240926ffc29702bd05860b080231ed105860b08027203d05860128fcb0b1637fc0d78043079a0efc3ca87490f221e941c380ad076a129c24780211de205848e7852f00860f3425d84670166029c082811d1d72022445741619bfe06bc1c38161025537fe06b900282c302b40128fcb0b1600846ff8dfd00860f341df87950e92035c8018387048a04b4123820506de07341a2810502c2046411a820106420a44296908504f6094a743c5530b4d3a1600f83a1027e119c8cd44338afe060c0ae442d885a133c2194c958afa1f243e3878321b6434c22083bc800b009400247d1891e3ca21cec6191f050e6e1268284851f04b4082828a83a707442a440c18f2e0ef203fc5c303a50016002807f1d95001603f80051ed50206327847e800b1f4400283fd079a32548d3878d0f0601fc0118f7d1ef23c9c04090c901a2035c77f8f77020a453c05280a7082209fc2338f850ab60e6a040cc9500fe008c7938f7d091e10dc4a740058fa2325403f80231e4e00148648f7f076a0ffc30d8f81084e453c8e1400580fe3df403f87d1192a3dfc1da80231e4e0ffc24783cd234e1e543a4915d1eee1e443d2828f0f1e1c4421b83b50c363cdc7c0856b073a3a14086808100fa055c00280c09d0b1e543a4915d1eee0e2c697c52f02550e761ce84bb08223cd264ac07f004e3dea3ccc48f1e4907c620a90d280ff1f441e6807f07f607c47648ed11d9e162c0118ebd091e43dc3c887ab01ae3b3489886931da90e7687c879708b507c603f81f11ee2008c79280d70d2a3db20f8c7d100fe459c1e681f1086e469c3c6878f0f061c2438887991a5e0e7464a8e9d00463cbc8e08e85020a029c032846703e60e6c2ab8fa09d0b3c1c780801d070e0e7c1238557237d32560448c94873b1f441e68d2f234e1e3c3cc87110f1a1c243c180231d3202241ce8e85020a0294053806700ca119c20881f30736155c2ad864f1f513a1674380d70d2a3a5a1cec7d1079a469c3c687830e121e3c38887991a5e008c74c80891d0a0e7434a8f009d3310dc3e883cd192a3a6474d810500ce104422d852f221d3a6e8d6894e9d331f441e68e8523a60e76779801d08d60e74208841500d207cc7994e85a3a23a1c7578ef29a5f1f441e691a70f221e941fe8f911a5e022474c80231e56123c74284bb1e063a4e23391369d0b14bc8878f029a5f1f441fe8f91086e008c8e98f2a83e31f4403f83fb00463cb48db86951f1101fe0f88ed103e2009c8b387d100fe0ffa696c38d048932560228019082e01f402e845b021a03e43dcc52f0249) (ReplayFast.packedGroup 6 0xff46f48ddb004a008c0208d5d1a22128c0be848f158901360268cab01720c6c18480bc82b7009c075c04d0416331c05c8d39188e03ac63c80110116056c38c80331aba06c46d18f01007e1bfc37e82070e6e1d046f48f9121f637e43428dfc836331e492f8789009a056c0198d5d18f21c646c2820b198e022c05c8d390022311c075803f1e52081c6fa8de90b2e06c4784415b9b0a082c6638c79011602e469c80111b9210dc1ed89ff1b460ac4877817b02b63572158c57d0b06162c2c38de91bea35746fe81b104420ac24ffcc791b920f6c1058cc7086e022c05c8d3900220614877858b2486357238cc0b90e3234e23c4c4d309ca10a4026910119551c660bd80331ab9082e01680b91a72008463c802b1aba05ec6c280f704160894042420b9b92162c0108c7907b603dc6fa84351e56021205ec1fb01ea019205cc04d195603d46c281eb00c9013605c8cc71f0636e438c8c7902aa082c05c8cc7009a05fc92c8da31f3633a401480cd1a210136105871918f2023405c8cc70f1237a4006803f0dfa436c3a086ff026213942698047085e03d407b802d0052372468892390722162c89d90f7035602fc05e89ff12d2013437247898e3231e4046800d007e1bf486d87410172331c2bf916b005a00a46e490b51a21082e38c8c79001a023405c8c4701d634e43c48de907e606247438d5d0c32082c01f4e87817200ac66347898172331c3c48db9805635723c4cd390f1236e47c1831b008e0c24100871918f205ec7434f838e323c0692f8c789d0f1c6463c800d011a02e466384e509a6011c21780f5007e1bf486d923f07ee37246ed858b1d4200a468847898e3231e4006808d0172331c1f38f830f1200ac3828d5d0fd305ec01f47198172008466340b9817231e438c8437004e372238cc0b918f2022426d84e1004e008c6e48d110946474c6ed40b98172056e0178ddb01aa344205ccd5d02b6497c89590f3008a02246ae87e91bea4884688800d09ca134c023842f06220c5c89586ff0dfa0b143c1873721b602e43e691a71b9236142cb8e8722d61c642c48de902c21a346d182bd1e0234e40d38f09152e105c6dc4f0189ca134c023842f1f063e446dc8f051e013a1e27284d3008e10bc14b8159054a368c0b0868d1bd229246dc92631d0e34e2931c4d309c2068c2b9913124c340a492ec15104f6120a910cd5d2442497c92e912aa4bf0fc46ed525d8dfa436c8d380311b911fa6106858508721fa2910cd5d02b705fc92c817b1b4634e47cd922119d102e6098870f0e8205740ad807b0a6e02e4370525b8a46045292ccd5d030637a292bcd1501aa377a92ac4fb066a1aba929c4351aed494605f86631a35493e81e837aa49b35fc1f08d769b9b10e421b8dcca497076c924c7530ef1491e07a80f7024549166a281831afd486e90d88b6a48700bc0698d10a4830f6c79b52399a22034c6d152238b1a48e2791c5bb0b320c4418b8561247243d433682c09b6b15842db4db188762d2a645cc8f01aa328a007c0f5001e48cc7918c8a99a7081404249a581ea03dc92043c181a2334a057c31b01ea136c18884e101ee325c6d88cb9010e318c0118025004e33ec6a2822b1aee35ec25181310b16123c0578a1f00ea2972057c391008a01cc03883c1134a1e34057804f0dc936c601080292446318a6d6cdad24860f4c1f48dc09b5b36b46da83dd1b61490e6e283d11bad49061c58122a28b16ec8a2523f9266222c02d88d6a47b00bc68a412781ea03dc093523b9a4e037c69852398ac20c5c27085bb0a921a4c3468630a46f03d407b8124a46b0b94144523380220034649478b8f1643fa918c58d0c1148be2ca917ca14b42949154e039c0616642ca8d669c07380c2ce8d60a45b16ec87a522b8af6169a914c177031606246b68f991a45489e334868f0c6118e62ad8638a44b0a64541522399f603546bd499591ae265402a8afaa443036c6ed521f88360fb41cf521d8c820a22395c5170e55486e03c8cb8a4330d441bd4111816a044290bc05b020148562b5856908fd484e2958679018e1292908c37b0ece1dda907c6a50b82139a906c4ef1fd5194e22f84808c8b19143298548a08f071403a835d0c06411a905c4ef240a1e8c29852098216412c216520789ba135c252472b822a0786395853083bb078417b81dca40b0cc40298100a40705a4161520188ba12bc23950bba176139a8ffc32523c908ce2b88152845f08cc187822ea3fb058c16151fba34608b28fcc56702a547de38986bca3eb1d5c10751dfa3be1fd28f9c5fd23e30d7c29186bea3df15b40a750278126409a8f6c4f70d5d47ae31584648c5b18b412950a180da42823aec7330eb9099e09c81db05fe099a8f4c1630459479e2b8856d0d6947960e281dea3c71ff48bc47af89ee1eba8f0c6371f95477e3ce8472a3bb02b424b51db82de44328ecc3530d7945e628f9178a3af0cbc31b86aca3a31e8424b51cf8a420d7c8bc51cd8bfa1afa8e4c143036d47161268288a387135c21751c18ad60ec28dfd06d0d5946de32c80ad058546c60b482bca35b0de48d5d0530d5d467626e842e9f970cbc7e586aca33716640ba518f8ffa1afa8c1c17b1f6145e62fd86bea29707e485ec56d02a142a619a84fb0b8e1aba845c143050d40ae22f84a2a04f18cc14447458b2a1d12812c35f0d7a))) (q (q (ReplayFast.packedGroup 6 0x1c6203dc04d00f6161a0dac04d22a206d4026807b004e36b42c341b5a202013407a80650bc216dc0da802319f635b406b8d7a8b0f348c6b9801f0b0d191600f855f21b113966bb8d8901ee00840118cb90d0a33ec21d820d0e8e46e450e407b81ea1392035c5830b16358201ac5610b7616342a48609062e1384913400f801e0b3402686451aee0f6c035807b1b121b9401a4587859a013407a806700ca10440ea81f71a46157c2c3407b809a01ac03d86451aee0f6c16680f50b06494c79b83bd192e1e348a880650f061cdc6b981f71f42348a035c00d00d6325a2c3c39f2126436201acd91006a022c65c802b005235148aa8cfa806b36442c3803f21de1bf421b90db197200a401a407b809a19146bb83db001e00dc1668d7b080201ec0578c97001a3cdc3c58d891b221b962c6917c80f701ec02646459af600c406a8cfa8af3162c3f240bd813a026c442400f801e35fa03dc4272201003e00785790c8a013407a806500f6424c05e4645a202003a2bcc00f00d60132272c1f700c902f6208842721a635ca03dc2cd009a07540fb87b71a4501ae07a8013002235cc691842703ee01aa007c00f00563514007807b09ca49346bf85790afe02bc166803f0dfa1d0421980bd1aee17fc87740bd8052495a03dc4e5249a003c02685bb005200ac27280af059a01ec05e8c9f1aa23414006803f0dfa1d04219911d040a082c6e940bd859a02bc272800f005600a402685bb00f6322c16680f7001a00fc37e874121b602f467b8cd3086502f62be804d0b761c0c1df80bd086608141058de4817b17c40268e0322fa359a03dcdc5194e3564686800d0b16455401f8df10dfa02f4105403599f61c0c6c8400f89ca35dc03d84e5015e0b346bf83e10afa00d4017800f001a00fc87786ff0dfa1c2486d8cb9005e01342b680af062e1384022843b0dca34542dd859921ea1834304816502a2053c0ea805f0822179432286c30c611b962be8155009a1c0c1df8e031bbe45f46f2400f8afa0f841668c87191e003c37e90db077e328a007cc8f001e034c64d4035806a15e60068c96806b0f842be80af059a00fc37e90db21ee122c3a08037006a03dc6a287d7227502ee2a8839e80f7139418d8311249a35dc2bc8205045605bc01781651afe0e4405782cd246600fc37e870f21b615f487b86e5196a324c679804500f602ec05f88370dc11b9605782cd007e1bf486d857d21ee0e4438786ff025e32e464b8cfb008a1b9405d807a8af3269401b81bb02da02bc166923309ca15e48a3804c8af349346bb8cb91afe36242bc843b21dd269605782cd01ee230c90d889a8d0b16140ae820d1971003e01f912b001d1396188802d063600cc1158031059a01346a28cb91afe325c67d800d07e63ca48958d890dfa16ec2cb8741223a3644361860a8783165c30642cd809a0b341e08685248a00bc27246858362318a272c3c119f635fc0c48d230ada48a40668cd889a735fc0c58d6c878306c4631869507821a140698cfa878306c40bb83c10f12318c01780310052134c911803d1b1202bc6a28c971972083402291631aed134e6a2817f1ad90f060d88c631a46061434a8d6c859b01341e08c5909a605dc2728ddf059a035491e44e58b2608840178f2302e9134e0bb8207059a134c017868d0d0a061491d44d38be205dc4ff83cd00560b3427284db0622134c27086cb188e34c465a8d3f006612844d291591926123421d8087008a30a42fe9162988f00bc16681850d2a1a1667f80d51b350b3634a8c5903620b340178c54859b06c4633817718b2164c0158c5118e20c2426d831709c202b46238291059a0a6c0198175190631b425182210d0a123c1038c7d050e32aa623c0ad02ee31642c981b10056314463884db09c2311c019817518da128c110848f18fa10ec5d94c47815a0c4418b8c4698f300c42504c59836205dc103869518b10f0602683c10362331c6598c791a2132ce6338cb318e9331e0bb820698bb331c63a8c5d0302319a62ccd1b18b231740bc8c66934b03d44d24cdf9a12337c63a4ce98b3208848a34cc7998e33a268dcd1b030a05fc68f4d1b9a9605ec6934d119b3e06246934c79831631e2684cd091ab205ec69a4d098306062468f4ce99b3e060c6a54cdf98ba05f462c4cc7831605fc6ac4cb3830e062c62c4c7998ea061469a49ff8b2636d24d2c1f300c91e262b681f7029d06c601189a502ee1e240d88177008603d405280a709a613841fe8080836326944ff802502ee31e40d8817901ae35ec1038d30995710ec5c24c7982ee33dc0bc8cfb040e33ca623c689058127fe67f8cdf01a2366a3c4c7891b3e35fc1038d3502f200946ac4789934a1e240128d45030235b23c4c9a502ee081c3c4818702fa00946a547899a4e06040128d1e8e33136c18d8311046a13842518d09196633dc6828d151a3612341068db08e03158478343c181ea03dc88d42b189b602b427084ab06220c6c1158cb91aee35146c48d911b9a08342498b4a84171654306420783da47ba0d8c3c11aa9056e2b89028817b081405e40eb8b223c2205ec74102b902e602e870b0e01013605e80eb009a02e48da8de8817303ac0118d11004a357405e804d0416331c0ad8dc9086e02e469c83d902fa2aac8d981af1b4502f61058cc702b6372421b84db01d61e2405c8d3909c2) (ReplayFast.packedGroup 6 0x176c147450f9b0a0ca428781cd1b921a841b8917d232216a433790b709b64174814837d0eea410434b91938c66193c356904d09e627828c8c3710d4246443eb90b6a323136c89f450f839a3724147c7d71e0104a614781290ad615847914129824e0a3c2f285bd237204a435080f520ba464428790b70d061a2464b9192a32340a4194837d0eea41048c88dad207e01cc60751b9839a0dc435080f70a5a3c0434186891e46464c23d828b03da315264bc33f0146141c08581f705150a3e0e6833f192e0524100864d051d46563389194982f36b460b4c97824e04b435081cd065203d482e85c5216e3c04287852920520df43b98775207641048c881150226411c03980bf1849171634487d70b8a137464b919387663c8a8c8cdad14a936160a485af0c9a36128b1d163025545f60e6833f01ea142c0319057040209c408551638c0a181c1b886a101ee44fa093c6050c0e0dc435086c3024d45362b485610d2d049e093868f0b5e44fc27083170c621522093c127227e451e3268696a27f415c1278548a25b13dc892c4f3182937962818de4a203083c14e810ea1e73c0409550ef8a16042a869c047021542fe3c4828ca1730594041822ea16b0dcc095508b83a60c82823cbb500e628d2814c351069a28d2813cbb500ea2caa7f5c34f1fd5063e36f818f1bbd409683782f49fd70d345954fab849e0c827d4c0710229359e6b3828c9f430c840e785489f2b493c86549f593ea2b1a7c1c0230e8d063e0c78f2a9e6f00843a34f2b88962f62791c4091bfb009c1ff418f831e171c19482c905ea1dd482086ab0d5e18cc2798dfd0bd63b3e7678da3025937f609685c705de0ca416482f50eea410435784e90d161aac31984f31e460914007833f0ee61d5c17286a11e16018c6d1810b02562eec5678b5304de14b41b9834d02ae0c846fe86ca9e170cfc2e386af09e613dc2748c1501463c2c0854f238d420dc4785812d067e03d4085826f20ad3c2e885806302593c261d184289e0f01cc29081149b6b140c6da4f05839e18324eac26d0641063e0c789d49e0314b41b986ca93ab0ca416482f50eea410409689d50d22368c75c85d11de31abc76ac4f31d9f112c60f4eb988962c32743cacf14f613cc2e886ae93ab36b458385d11aee1abc4ea84e909e601a41a08c151bf3028c085418f85de0b941648df9048a0634096833f0a16018c085827b03f9063617a87790e961dcc3ab833f1d0e2af45d78b4700720d340ab818f031a04dc0fd81c30c320842743c2f50eea4104742c3291b5937e63508371221637e40964e038c0e15226fec5f1038608426fcc1cd067e03d4031905704da08023e7c1cf1e691c362d3870d0f9d37d63198d7a9be3147408a4de986a204526f2c3a31b7211fa6efc44b170d376e0968dd3868a018c0ff4dcd80e202cc0874dc98c0a3cd26e2c1cf0b89370605f851d022536e626e84289b6b04b46d8c33f0146018c0854dad8b9e47b26d1c0a31af5367e0a381c09b3713ec9024d898be208426c2c3a50ae935fe0498d7b874612126bbc77f09f642049024d7385ba0bd26a5c3290c9e19343208d4b186a1fe43fd83810df619441be8b5f06960d441a68a73178a03dc12681710d4a16fc82e8321163e0d0464d89ee82e315246aa8171057d359e18a82009ac309c41004d5d83fa08040e682449a9718cc3278d4b0d593566142813703b9355633686770a91354609b8249050d352e2798c349a8b050c0e04d3f8a16482264ac3cf19291c261e987088b0f162c2c3478b87be1e2a69cc55f1d9d1a161f486849a6b0f4c8924cb58c9e32d2698c35d2399325e2838c9698db14446364d278a9e48aa691c51f208d044628e81109a3f148c8124d1b865a3faa68ac1811d71344619f908a839704cc0e54cc78662331a659c5231965328e1ac8ca2943b0cd450e4d0d803e3e524ffc19f13fd34262b08f049a0b13cc8eb4cff87d644fa67dc01d1de133de83690d499e706b47574cd98d3e03d41a486b50bba175c27384630a91334e1af903b0ffa148c65981130cb202b42524cc789f2485a65cd0a322a207e265ac24d014648d2659c35f0d7932ae19a84fb0e42410407f90272099329e279809b066a03fa652c1632219328e28d8fa8993f0c941bb4c9b89ea48123f2c4f90fc9325e051864f0905324e28884ef0a61323e6528ca309cd322e85f8112990f1ff435f86bb098e0a7c3b54c838a3a02d408947d586b21f5263ec53121721af2636c4ad20c9319e1b48f0a98b30c54182814303f53156116802b0461314619f8fab050d311e19f82ef02863eac8454a1d89f604024d2c48d1d8920de23d91c08fcb015408047d78cde45323a3c37323251c660d282068e1f107421184e68e1315f42a8911500261f243e3878321b60e8425790f68dcb1e0c39b8e848d0b06048274587877e44b476a44e586ba0852188c5bb0563165c30441b5886a43e2057c1a3051101ee29786de80d70e8c2044035a3220572007c00f18c600d41e682cd009a136c27080270082008c251806b015e4404213807a80d703dc44d88c7016a33ea01ac4db09c206d405780270046128c01a8d7f1aee33ec6bd806b091e24e2035c3d907de370201ac2cd009a00d418880250636008411580271aee351403584e4836b01348a881b5004e0094010802300f636b42c6858f0562)) (q (ReplayFast.packedGroup 6 0x10c0c6832905ea1ddc38e8dad157a00e463486df02561f4c22b8bee8fa70dc48be87d30bc2458c78041e38a3634c20c6c18d03671adc36f418d825a0cfc12a8127031a050c0d9824d05c6344414280930146078a222c169057d078e19481e30fea1fec38e86fb0ca20df45af8b3d16a60d2c01d84b70ce6470c07141e38c661ab435584e909ee13cc2e38c1500c648220d9c255024e06cc1698ba7088a2ed20d9cfeb06520ddc3ba9041031a04b40d982ef02860cfc36f812b0a5a0dcc76a81b90d1e311c8a38c97225906ce0c682ef1fd60ca41bb87770e3a1dd482087730ec640ec0c6814304aa049c09680f5067e078c0d980370dbe00ec3508dcd1b5a14b41b98bef1daa0c8403181bd049e41442d885ab03cb176c2a441b38286078c60b86df036604aa0f1c33f03c607948a38df90c661ab46d684e909e6482460a41b38d4203d419f852d06e63b540d98320982f0cfc5d38dad175e43bc2858db101263c2c5dd41b38286305c0d98e410d1e1a241458e6101260a940704c1784924a1460b86970c66193c3568dad2249305e32c8671055602dc60b5285867e43bc031827520a21f4c34b418d84aa049c0c682dd08ae2ac20c6c18d05ca093436f812b06da19cc939c0c30581063617a87770e3a1dd48208255024e010c12283290d3604b47f59273031a070c55e803918c204ac18086df0d2a1a2c8a68e4f1caa38fc14f85a5174d2af619f8abd156243bc2858db10076024c5678f0b896e03a20c6c24505ea1dd48208329025a4a14785818ca50b0cfc877806304f607e2941c36f20ad4a06041822aa25b07e40fd80630b8e44b4357527f815a41962579064a4df180c937527d8cf249ee06382c09bf3141c6fc52798a46432a20cc4f708321aba93bd18d006649d601784a69b9b2e9c59e8dcd149549ce0218e4924e300e401d8ab0a4df01d410b4c9b849a487482e86a3193549b616e82d3153549ae3ba8650a47b48f45e1526986521ab2933d17914bd49963f29205160d498e4cc8d2313b50aa615486ba9937093482e83690d4a05c23aac05301da1d540ec8137050a0a2c124864f0ed630cc38f8c9a8eab03b43a787550ed60e041248c9b0512193c619525f8b2a1a0292cc6070c0a44fa92bc64d028e0a2a8ffc44b185544068ff83250ea247b2262d03b00e2440426281149e133c243f251dd8cb24772929c137050d4936359828aa48b3c1c6155243864e1f9291ecad502ae2d72801c51f200548ee1a88f0692f328546bb8978a4730c3491ac31518a948ce6599229a06e044a7b4ccb31ed2044a55ecdad157942868f890a124b5489e02392238d5e420450e51c3815a0b02265c4cb2385434e27490d2a4431a940e78320a43b0cfc0a4864d050d4406077903b0eae44043b54fa98a463ea2643cc870421486e56f8d77134d485e2e881c503b543be03190eea3df3c2482a51ed8eea0df28ebc24f2439474e0a4864d0515473656f8d9b134d46e602390b085530bfc10482a8a32b1cb427990410d5d464603a8bd8a2c313ec19a90f301fd3ece59a8aa5048a055c7d9510f9dba00ac7d65107804604626f8c07106b637c2879d081209942ee3a987248ca70e8c32941098212018c85d4f09a0de0df2782c5031e11377e81e837c9bb70d04883473f8b8e1aaa362c5bb03f50b4619f831504e207e2093c127031e377c36f82d11bb6090c87986c50d061a24095914d0e7e01040df473f8ce645341948feb06fa1dd48208dad1e0a1cfc35080f70cd219c4887828b22c2139c23280a30259458620687d7074a3c8a887ce9b1e45376e19490f30ce63fac1be877520821a0c344833f1bb609146888143062a0a2c6d6910f0402112c3e98c0ea29b00bc85bc02b0e8d376e8798673216e0ca47f5837d0eea41046d68ddaa16f050c02081c09bb719cc33781751e0a1f4c6288ddb0292073c3eb47d38bc2176c3eb46c98a7a45822e2c15521590b4636f8ddf031e049c36486c30be20ca42e282430fa63fac1be87790dee42dc2d185b50c3a466c2e88adf15e60b4453d50b786523fac1be877520823a1c34b4ed5805600bc08c45c58d921b0c2f883290fa63fac1be87750ef2410437b8dad1daa168c2d485b50c3a171c2e24f05975e2d1c1688abc8b8b09142e28f051bb517162e2818c9dab0ca47f5837d0eea410434b86330c9e3b5435647d3849a0b0401782be8b8b0b4c5d742d182ae0b447d641278fa61b7c6ef818f21e6049c095442382ca01040de41278d061b14093842306e217141238147216e451e18a8307050d42de2f582468b8b0dc404185c50231108e09384228b8b00bc11744238cd21a2434186c5232a1a843eb84230b8917ae0418165046917163eb81d11e6a171409644238bd616f485b84231e4542de07b84e7025a368c2324bbf977e02d451a4e878c66193c743502989e61aba767c24f0c613a1e35586ad0ba213cc58947d38dbe377c0c78605024e1b0c3e9914d0bcd1f4e36f8ddf031e1b0c3e98d858b5e451a3e9c6df1bbe063c361910b0c0a181c2f881271b0a1f4c34b4dc9829e0a1a3e9c5b5048e16d42d183291d72174430e8fd30fa604b48208da305ba3a1a6c2c6410a91143e1a6837c82530b4c5794127824e04a42878d850bc2176c2e383290d42464433790b709b64174814837d0eea410435786ab09e618cc7674d858bc2) (ReplayFast.packedGroup 6 0x63654d8ad706b20632741c38b1d0605a411c9027028606e48d88124a04f05a47418239039a08ac36990450042409c56b92991789409e81380391c920b5451a90b786be45f2822c24d250e0afa813ca0515360d5c8be4f37849a0af2741c169047207349404e1988962ed20c6cac71316478c8c9416982d20e2c095818d02d23a0c177838b166a38641578f37216e2fa279bc15524e53b8e1728e189d073b8c741812a9dc7063474190d702d22cd477182e518a22e82771c18d1d062a9417781689db3008c79b4e83871605a2628c03902ae0edc01180211e72046476c80b70a5601d46124abd808e49124fac33509f6488a1dbc1571c7d05a686b818d13ea0edc55e816913ea04ac0c689f5166a2e841aa83b702aa45345f4802b005e04642958bd917c6198c8224abd804a2af4095824d166a0554015802f0e8e0b045ec8be90cb20d748224abd966a2a940ba802b0b26464477143b7831a27d41db8ba10256093406182bc876f06344fa8b3521ae2af40a181b7025606340108041004e008c08c8bcd0a562f645f18075076e02dc7614abd831a27d459a90d7252e2a924fad0d718a227d455e8143004a07049468125062a41ac031910a957b06cc86b89f5244e314408d8e8301ee2af2741d14d13de05544d389b906aa49644ed4b579c26023474149f5867e2d5c86b8c51024a03d401289f5049a4884017919a93eb05540ba918d0056164c01789f515022cac510803905aa02cc71549f593ea409c038929914693b8e7098ee31db93b9e6328d71031636024faca9b13ea3afc887829b1dcd398670980891c112d5e86b8c51067e03dc5ab824d244239848cdd209058139860178c5096af05540ba919b231a0094015914d0b2600bc08c852b25222a045958b5f16ae00e416a86631cc14a46948902700ea30b401c85fd1ca5409e709910f1dc7062c7714c51a1ae409c0a181b923623144092522782860cfc19a92271a220a143198093209a420482a522789f60cd418a8c5920d6171c91351b1a3624a363478d10a363050c18a906b020a1a3c1454c51a1ae409c0a181b90236050c2d58c50a04f409c12682bf23624a1a944cd711a9205fc6325287849a0cfc90e86770cda04942a480f5244146c6126833f01ee48841269209057d409e86b928d204e4a6a8c9c4fb066a0cfc38f87ef20aa28748c986af0126011c14485c7062a07fa813d0272512409c8d89286a53b163c36552898da64a22813d02725372a04595929980724a4e16a8e48a04f4a4c94c90271db94a668138e1301be3b82949c11725262a6c01c8e49252b38a406b8e4ca5271b4c94981571c7e3eb479c818b05363ec43448fb4a5272b5c2fe860f25223f5414b8f4ca51b435c9498023251a2a045958a2105aa02cc7a1528da50e1b4c944928d25294a4e0118021023214ac9498a8116562d5c16a80b71e854a4e9499027a04e01d4563929782ae4a5616a8faca5273b7475f80d71dc149ce1ae92729c3300ac012919b154a2cd40958039229a2fa470c8bd89b63141c6d85209849a4822948ca8115362b5c563835524b14a3e9448b2aa50f1b4c943437f943a0dfc047528d82ae4a22945cb2b16ae2d7c51080bf8a3a0d7c65180bf24514a2651a8bc5188f0d6c623528795022a6c5028ad706aa311a942c5ff185949be1388320a36300e48d850d7871a435a822c6030a3e49bc82286c0a4e72f6492cd26f208a400a922c3811439386630180751c31435e86b8244a41348746aa51b182ae0b547205163849a19cc15f50d7847a11160c68f2a836706345f3838b036606345f39163088a05bc5388b5d06b6435a222c18d17ce458c1b08445049a06cc53882bf0cb246c45ae80711a3e470e3698c3ea36319640e6908704561b0c0368d1f187d458e0d98a71031a2f9c8b186d3187e46c4861806d207230aa8d8cbc3036629c41ab818d17ce1b4c61f85f123e2201c3999244a2fb0734115908700da17c460b925aa2c72f0c1ab8b5d21af1b4c6238c3ea12f008c0108118836706340d98be7067e0d9407b8d4b849a488490e8d5524e511160c68d4a836706345f3844506ca2b545e18d4b00720b540d981cd1c92020c6e6c025045506ce0d98e489a970e345f344459a9606345f38361049a344434184449a973734538818d17ce2f0c1ab9097187e311c5ae8363047a07340a18d4b004a435a6a5c143067e07340fd85c7001e06e484385b10b5616ec6a586a3227d425e0c69096a25b3aa472680871dc137360c68be7047a046c0a18dcd036e07042c98c518b621a3c688914718a2093c83585490bb6019a6e6c18d17ce08f40a18dcd0b6a115c6025125879a169a55ec24d1a220cfc90e8641157941460e6814320a2435e0e0868f1a22093c6a58c54a0a3073482881a1250141460e68143067e07ec0dc8167213e315276ac1c11b9b00940dc4d4b828616c42d5868f0a9216ec6284c97987e29c4623c5fd1f52305e81b91f0957b48842a48d5502d60afa3fac0c3236106361ba818d23fd1f4e1b89258836748f40128fac831b06cc3e9818d025a1b7c07a833f0d420dc482b826f21de442a3e9c18d039a04b407a833f0fa6050c11b81fb20d6018c86b85610bca1a942dd923920ae34441b88d4a8fa7063409680f50fa61fec37d87f505e91f4e0c6812d01ea1f4c3facc9b24d91f4e0968255024e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ad42e387c10d3e03d434e8d5910860c9442087730eea1ff43a886bb04920c042638d309ab307140ec80490682143432486b50b8e0c3414381371ab20c9492588409ab31f04421429b8536038a0acc5fd02b21dca094c04913ce35440ec83410a1a192435a87c102d2090c57c8129049a1fd43924129963e17f409490b49aa305a43e08b3516be2b7c51ac32520622d324f3c7c102552106192837c8f831b640ec45c38682011c0828d5883b305a40ec89e7146a090c2e18b1d17ce07141a7832506fa1dcc3ba8757108214b41b987c10ce6458c36581551b111f06192914d17860b4c6b58fad1ade0c0491e829f053a3f5c7a18689004606fa2e1c1d910820dcc29686a100920d0407a87c1049a19cc8b183210d9616642e1860c8f8301240ec89e7146a21046a881690486174419981c50d360d048a68e411bf208446ed80470d5e1f04260874f0ea249ac9484e4183b221048a689e7146a35440b482430ba20ccc12a8ddb0d5e13cc5ef812708ae2ffa6edc3330fee1fec3a986fb242e194409b918d154a3b640db4d5182d2095457c812708ae2bfa64bc72f190f1c740724a358da607624f3cb5d00920954420811b166a049c22b8b3c90830764401c6d30255076602481d90eb3046c36f475586d649f2274cbdf17c6131628d8663194612bc22e80b723a108463278dda841f193c283884083b301241a081690dbe1d542748e45098a0ccc0ec824d06c232d41078a73186a174427986af0fde1fdc81d87531006485c3199252841f076419981c51c8a083c53285d10bfa13cc10887ef0d5d076602481d9251d13167228c9683b3071472283410666076453984c50ba21d3c3f791e50d5e011c2798df918690766199869b038a17442fe815903b21fbc10a86af0eb612f44028d3089d305a43aa86df00920d045ae8a2116be0ccc2e884e9049a0d8465a89a716a61fbc81444e9944205a43aa8b5d0ba20ccc36f80492516279c3ac872d0c6613a24f3ca2116be49e4595420f80e2083a4d3c52306be40ec3fe8f6892f30a142b882889087348c5ec47f586d61fd235dc287064204dc0e181da8b8b14742578a348423391434d87fd0eae056435d8211251e19642e244e9a0821abc27484f316a6210605190428d6313dc2e786b090070ccc03881c5022a043c25e80ad0ba23cdc358815523ea1fba3accb5d16be0ccc291835f0ba21aac3f7903b0ffa49e40898cb3165602b432c917a8eab414456f4725850e15b46e446219aa2076a156c72f0e3a0382154c03915a9012609686d90091077e85d81de809304b402489a702d21b4c4cc89ed0ba20ccc0e289ef12f20d742fe8365055208543ac875b2082201494386ae855317f434d8333038a01b40ec87fd02b2078c4dc928113cd07663a791cc82b30d743ab8c86812f0d4c1be4049809204b204ac3550ffa1d8c154876a8093486c19b90f302d201241268287051204dc0498095163a39041989228812b0d8419a812520aa1c7c39287fd0ea61b4c04a8053038a076204acb1f06ba17f40f186bb24f62c5a024d21b066e43cc02481c5248a2f0c1aa80950d3a470a04ac053066203b43aa809301f61c7c392876b0ea6092492981d8809305a490d8337163a426c3698b1f02d22bcc1aa833521e601241458093253e4152024c16915e60d5419a869b1082210c07690f3253a092413892a120aa28748c19265012e02540248b130a064a6c400880320820c043b386f50d5e41340e485cd20862c5c28d8663016e0aac15680dd02b2125c37786210a754a865798355253f1c7c3fe929aa53b0d540b48cab10024a6e8bc8b0ca453071491480faa4f7196493d521b82d2486a94cc52b02314a5e16a803901c14a4e33982c0a5230924126876b06aa2e8290dd21b16b943ce879812ca51b414c1be5263a0a64132879c6490da643ca8e6c0890f8143ce8e690f313de05a49315287897a1afa940c52b018e0462879d1cd250218cc8798c3f1a4630aa940c169163a2c7c1ae81690c6641343f787fd20062c32939c35506ba2f12262d03b098a3ea45e2517b849a45ea92cc381100d25e68288979248a311c4f75245838a014c6cd87250ea61f02919c7ef0ba21aaa828cb1f188e2852107d0511f52055410750f3a1e6366a914d0bb03b1473631981692399489e0c38fb092f325e4538437f80a60dfa8e6cb5d134e43cc8e64e4586b60d74539420f8eba083a720cb1d00a627b2719ce411c66061c722522389be134424052098b1a4a72645c51d1915474e0e6823703f5460e27a91d2a21f443c7bf91831c9d443e887818303123daa6fecdfd0085478e27a832723a7026c07f416982d219248d8d0712215466e0108dcca3270c5413981faa323021c724518da52e2e828bec039076d443e71a817d1c7d435e2cc860aa16b183c7ea50518a460d7c12682bf1e6e411e32c80ad24651f9619a87e498c717c48f8416982d2318c1b390b4a08b0cd482a4c6398c61b7a741c4630cd619047674c63870605a251ac45d1915134e3458f00888b0d7c291922923e105a6222838b02d106362698c6282d305a40e68239031a049451a8e830da600ac1189085245a374c8854a35867e05248e9810503f106ce51a8bb5208e40e20c6c169031a08e43699050831b05a411c8e83004a046c07b81b30da6326c0c6803925263862813c35923c5) (ReplayFast.packedGroup 6 0x4ac1b7808318c61ad4093823502ce442c274c5d70bba15220b4c04917a604ac1b78c5101ea012c1a1869f0642070c28685e91bf2318c35a85c702d2049c36682ef050e04dc2748a6b05ea1dcc3ba87fd0ea2351c58f8b0d1aa30d4c8bc4d47864a076a535c44b14d502be057828c8bd3012c1a18c510a1a318c35a8105024e0bbc92b816900922f4c095836f05120c540418d470516064c11a85bb0bd2109c0d387190d9a0c442018a729a8f012c6288c6317a6049c024812b01060d0c28686b506de1b346a38315046208ac2dd81670c11351e1b780f50c420bbc85c8d438c1216ac2ca86969a473a948c88edc96af08c42dd8b5698c719240254c618c0a380a093c04917a604ac0c78126946b1664304412780961b340248c5106862f4c095850d02d2318408580931bf2049c27482f50eee1c7451a8bc515ae014494b80b7187528d65e9812702d20124628812b00960d0c6308df90d9a13a417a87730ffa0d4c8bc8bb5194628d2274c05109d131861a1850d0c921ad4123812b06de318418a824f2216175c2ee808316ad318608290be98a32f4c0964c17814e04a25e9c6d900952d5e11590f504612cd6291835f02252be61af925a94e7112c22b8bf894d72ed41698bd893cf0f34686429d86f640f493c4127a4da2e8416a8aa48097012c0938049031f0934172829c824f063c095404ba3fe012c0c782551e56049c225803b17f1012e70c8049031e04ac02582ef04aa1b7c0418747015a03147958329069a049c1be8ed900621ddc38e89e705a6385421b8e5693cf30945fc82d30966039a025c18f009605a412347c18786101a0c7c38d0095014606289e6809747fc02887c105de095402580510d2a1f041778255031e010c7268e4f07de112c5fc4a35946a03146124a35984a279e1b7852b0fbb020c08c47c1871601423b7c0b7016629aa3b4c45f0b870e8c84c42a1849a0a7606191da80a30a840288049053a0c5409585c301061d66115802f0e8d1d3e04182308b87014436f429d8542014414e8341009204ac2e18289020a1b7c76c80830129170e024834101ea1b7c3a786070c9a19042e1474f8d063c0239dc5d11b0d1bde2b485e689d32e842748be88c3b1ef435f45c38c421522150c05123320122028c049053a0d041b180f500a2093431086d305424214841817085430124126816f23b600a4117405180a20a7408d8a710da60a8461f42df8a521b2a14ad1f106be148c80f415983123922094c28512f2053a028c04906c60a7408d86d302520ccc02885d1052a028c0ac87ef1de10a562e8833306820124145813702b20ccc3a787ef03ba434c35741b3982e49e20acd03b02b22f1453981d9185905663fe81b306b2056493342938ada179a028c29d02520ccc02483630d3605a432686830d1e3a1c3fb87fb0ea61bdc2e8805104ea09cc14985f1211a18747e981611e263e0422b90d1030e154c8524293862a3154024405186c60dd41a080f504aa170c31085e71b06361c7568fd302c23f9419080510386076c0c38553027e1cec3b482df05260a543b741298da6046c0b4812914291b062f886b88d77198c36046218d4a4502272c4af1fbd089e113910c853b47fc14e8d770896276a263c45f076f140c1d1847e8553150c2f342a1a09230aa0acc7fd18c61a741ab80ef20761ff492d815900da1dac0e18230853b05a475c41d986ae3c1a0bac503208505661ac852319660a84089412f8d463eaa094cb1f20922c32058c5030fb9012e154818f24e101260ec86cd00920b9402540959cc2022c5ab404b8d7649cc0ec81290a1a05a4263834300920b2432482ef0d6a1a543ac81c5009600e45528ad715360c94420869d02b1012e26381690d760764094864900920b2417783430a1a1ad434a8759038a1a2c11f92730f82011c025805700a237e40858093012a2e845e288410bfa1dcc3ab808909c902560e285c724e60edc19288410ee61dd43bb87510e3a076c07080e9025e02c404a8621006600940ba8e4b1c9e15dc1ee8e96812b055c152829d15ae364c6c780948c43351c6a186211f690ede5528be917a613a42fe85d724ee3ecc30583b70b2e210e01184a68f8307641a181290a1a192435a85c702d2131c02482ef047e1aec8808ba1154a1f040ab8e09004a3a8a3e0c2ef025604143c4828d061a0bbc5528ee318a11d6611f9273163e2be45798a7b05ea00e40ab85fd0ee61ff43ab8ca3042e2c5c044845124ee3a8c58383b7084e37f235dc1d90d9a2d7c0b48adf098e28d459a44c7871601220ecc04905ca131c35d914d06e605a4094811b00920bbc11f81d916ba2b546288bc283b305a409484c702360124177823f0d76453416482550d36063c021875903b20ca47f583770ee61dd43a887c1038a49c471f8c610ed61a2c34a8e551c9e0a7c90b817d15351f060218af314f649c41db41d983b22e823acc2c915be2cd45408b3d06663fac1bb87790dee134c2f885d10b4a187235dc1290eb2131a310c2a10ed5131e8cb804883b345f45524129a39601260ec86cd1aa21f044f38129009209343aa84c7089630b2263cd2306ba30945ec81e30e262102024cd510252071402481d90682143432486b50b8e1f040b4824324e6131c5f48bc5064a210416987730eea35bc6b587510c421daa263c1c5009207641a0850d0c92)) (q (ReplayFast.packedGroup 6 0x35c48ae802319f918960d481a5032e06b40bb87c71b0235246b892d51b2a35f42bf8efd1b1a1a9468a8d750c4a165496bc6191b154b562bf85a70aa235d49688d7d22b64b4e30c8d790b2e362a968c6a50d4615cc2a452cf8afa15fc6a952cd8ade4852965c5d30ba22522964c55107a64452963c58d0b3206ea962c4690ab618f2961c27104a54b062bf85a6990f026c643918285ef0d3c1be82f704291f4e35087d282d30ce40b44e5d813641143d18e5ca57f10342174f03834e3c0a3f4c0110fd147de0f58e9a9e0707ac75742598656096421a8f02a3df162c87b4fbd840a3a020a0c01f02813e3e400904124a93dd619491ee9cbb12b46494e4786a6146c8fb91928f7b1ef48ec44cf89ba133c23f4e3d9eea38f472e81791c8d3dd67c7818502fe3dd27c7cf8f02f63ef295ec50308fd33de19185d119ed4aee059835703c14ae6280810aa42b13f48214d67867e050c6b3449da42a1794352849ca28741148a18112a56f346c8a18c82a56b092c6c952b3865217448d58840a50f192494352b18b220f2a957c5a907fd4ab627792ab888e223a882c69d038a441469851df9a0a18dc8ef520d86ba31f26e0c2e71b81458e17291628bd70dbc2f54da38c9e368a801c35d200532d61a08cb486370cb490643098636003c2e3830903fd3bce0c18ef299b3143466c42678656099a950c3272541463e28a918f0a612a9e5538a93017e27ea954ce6507ca39ca953cee11fc33f847d752a586661ab2951c33102014a868c48100a53f1c84653529d8ade0eca929c07124a54a6e28a85171169437e28b90dea52f00bc2d047afa1021eba948c351190540d66558a1d062a40d2947c59f0a914a3621391d4918b12d44625271a4da39949388e72a51713742678482a50f0d0c35a518fa31e1ec2942c30d06060a1a940d0c505e949f628686b4a4f7443c13b8d8118ca060c6a44df9868237e2939c327020149b6936900907aa4052938c3d31cd549b61f083ed200949ae7e78e4d030a3df28c9c329012d158e2b18567050d3eee2b283b09f430d4c92b4f8d867e464a7b9c4b5115931f628a8c7c9edb0c6412791869cb7142c2144e3b86a20df232ac655050d38de19f8fa093c713b427784eb13c5275619383250652266a0f0c51703c2044a13bc27713a938ce71d8e5b1c6e05f40c48e329cb738ec0c581811c6538de71b81831ed938ee71d8e5b02f206147194e5b9f7605ec72d4e3b9f1a3dcc0bf8e3aa4cf499c935817d0312390a935ce3903063dc2933cf9f1ce605ec7e34fb1a4ce3eb47d8818b1c7d499e9338e4f03023922933c18302fe3f42932c52f02593cde014802b1e6d496e82982f49fc308347f0525786524a34934525386b61caa925c2dd05a622ea922d2291c9a0364788523d9e8e39340668f10a4533f3c72480db1e1d18fe192832911c5012e31f804aa437331c8378840a42f0d6c64152118e6649e28ffcd3120fa36b28fdc45f19a542fe83e86ae977f18cc85f476f8ede2efa8fac56121194786194903ea3470bac0b191a318cd47362b681529dbf123c76f464b869a192a8e5cb8d095e2e428e1c7bd194543be1a290eea333031c8b25197864640c235dc3590d753ea61ae8fa89ed302647b451918a5644826acc3691ab1463681d8c82855b0ab40894269864609a28bec375025545ee6828c1ea2830c8c1928ae6a21b0ca435751038cd6118c25050e58b364392879c35706be2f12869c1c506560c0285fc09304d142ee1678268a08f0da40b1835f0a46329482382bea16b410435590a58ea20c0412c81daa1431304357509b8c4e195a83fc2d9204a346a3d6c40d2161192e16587ac8aeb05143258574a0ab15b42f250518ce24482365c6730d95082e907820a9d5b1d1c75682c2a03f140c273841f090d3e961aa8fa48bd30cd42f4462f8c5e094a10bc23906c60ce410b4fdf8126099214ec35f05393f5e12882be9f6b08dc0b18369216d18761a9861c8feb40ec3fe87f49f6718dc279809d1f951aee28d86ba9e130c9c7844fab8c8e41c2704d055209a024c7044f69813a2782795c32f1b593c4e04f90811a093bc616c91891a353ab60368eac9dc73b8c9428b5e9dc717f42fd8b4c9b2702dc6c94eb98e42346a756c15504253a8e1a683531789398681d87fd15f247c40368e609d2f1c3c23f4e87846606e2730c5f10469336e2c8854899af335c66d83009c8b0dac9404e4182c641e270cc5b5037d38561b4816304760b9c70a8733100e32cc8f886590be247ea70ac2e704760d7c2918af9022601b40568e039c06319a704c6332085380e18a8ca4990f321c3914ddb88c2094a6e0c23b02c6468c8fe811718cd364e1ac86632206328a6c7c16f045536262b381509b07094431f8558843308648d14d59a0761ff44d383150fe9085e0e6816910021cb43fa4213842e0bf41094575875215d23d6d2110f59350e325863f18c1318e0528f0e98a313ec68d409f865a13d404f80fe97a713ec04f91e08fcb117c3f24a6b869a0dea0b4c33509f61c8482081688feb0d7c85047e58cb212922f4c7e5210236b2137c3571b8105a650e907f0d5d049e1ac91788097192c2a4404997a604ac0938049049a0b8c3fa404998a2012c1a1850d0bd2042c0b4826f18c61ad409386cd009216ec6a1404998a2012c1a1850d02d2093c18a804917a6) (ReplayFast.packedGroup 6 0xf8400987410f8e05740d181770d2245fc6c6427b80261d0c3c181a702ba068c13d92d325a109ee3488d751afa33fc6c64013834e05740d1801307ea35f2009c17702ba068c0d3840b0afe35d40098551092e36342d385510f921e0c8a48cfb08ce337413d80aa892f1544351869f04fa15c432b84670742423c960440b834e05740d181770d4a138c18f84d909a215cc205849721ca365469386911b19125e2058d7922fe36342b986a30d3e09f432b847d19ba036c6be440ba5a21f1c86d840b1b16165c2ca8d791b2a43fc6be440b9f4e32ec3e390db0ae615fc8b586a509c60c7c26c84d1005233f488e80b71b2a43dc8728d78834f05740d581a31b010576205815d034e2ca406f8dd8881716ac97341a782ba189463b81a718c90a0e35286a319b5057659485870c4a15341418c5f02ba31aa1e9c1eb00d10576312815d18de15fc0bb86a30d420f4c3e3874121f645ac642829125b10f4e3128d1518e505762a8857f0c4a05dc1e987c5190a057477e8683190105762a883d30f8a32142bf86a10f8e1d0486d815d22d643dc10282910916184c63f87c30052314a141c54d0c4a168c0df8b290b0e02b40bb869905060e442be83e10e06004c2a88709259234d43e487c70f9a1e0c3a090db22920e7c87b84f108ba102c28c8c410eda1bd424b90fb1aad310607880f3188204c4375470387c215f46a787031b7e315c1f0857d0d421f1c3a090db02ba45ac87b82050522122c3098dbd0f8600a465f4703a1f643c464742838a9a161c1418702991f15fc62bd1271a3a36ea381c0311b5d0a0e2c381770aa20fb414187830f92169c01892ce85072ca490f855100260fb41cf84112292119c0bb8b290506315c352869f01be02ac0538147028617b46478dcb020a1c0c6504c8f8d4a138c18f84d909a243946f34c5787da15442bd85a70f921f1c3c1874121f6359467f8d5685070fb42a881770d461a7c2b88c570af6169c3e487c70f061d048a490fb08ce195c14191b298af15c41f685510d4a138c351831f09b2134434f8c570a9243942bb85a70f921e0c8a48c8f08ce0a0c32b4c8f81b233c22a6cb290a9a37fc96f858702ee45546478cc30a9e4ba606f8de299870f8496087cd01be0b14895802919854b7e90f847d25bd323e59486250b4606fc6ff921f09c6136426884df01be323c0f58f2ea5bf15cc351869f0cae0a0c90fc0df01b23392112c2250c1d46ce06c8cd49bff153431285a3037e2ca462f862525a205dc63983dd22b632142ca8dfe8a9b4b4431285a3037e153463785971bff37fc63f454d965218942d1854d037d455606f8d5698af037c6e1454da5a20e5c68e91191aa6372c2a686151b9e165462b8dd4a2334b442b986a509c60c7c26c84d121ca165c88c8e050c2a058288cd2d10b2e0e5c88c8df71ac6153462bc7c507ea315a88cc61501be3772594c62522aa365c96891191b3216442cb81bf1652368288cd1551b2e4b4488c85ab1b4144668aa8d9725a218946348d4d02ee168c1f09119037d44a60069128a23315dc3508d1d1b4a18546d391270f8e1d0488c815ca2ab45546cc91b31b42189463481770e1236728d9c1a71ae1455601885869653369c30a8d1d1b49161e312858718d2340406a8d9c8e0700342a6921e8837106c1cf4587a5d2069c2c38b2925be4ba42c387031a3a2ca430a91548e07161c9748b2902ee1c0a8aac0d31a251c0e2bd8d1d22aa357c67c8d630a9a4bb42d387c721b61c0c8d952ed87c246ce8918d52a2ab34742bd90fb0e821f1c0698d171a26449c1f091231a0d3476352869f1a39448e35290cf8d420ac262bcdc31b6637842cb92d09653069c312817718ee317c62b8b291bfe31fc2cb8c6f22aa0f746394dff8d4a1a7c30a8c7b1a3b07b41494b298c4a1a9435186a10a9215b463d86150c1231fa2c3d2e9034e18940bb8587165231dc62f8c57190a15fc8ae859b0e824b443e38c6b219e31ca594d1b31a3a166c5944d1d8d4a1a8c96885490a9615c468e92df0afe37fc2d38d031a32342c89187c8a5bf034c68751238f0633fa68ecd1d1b6e413e1f58dd89a3b0fd41f68db28b0f4ba40d3831906260af431281770b0e4b4496f8d1d224631dc62f8c6b052e413a891c0d31a3b1a8c3508d0f1a3a341c68192cf0d02122c87b91232591161e312858718be46ce0698cf88b0f18942c38595190a2ca60698d1c8b0f189497481a706320c4c15e85a10b0e0a5c62b80df1a15161e26c84df094605dc2bb916b0e821f1c29e81a70c4a1a9434f91b31652161c11b85e701a631dc63f861518f546ce2bb862502ee371c8d98efd0d0637428d9cc6f07ea370a2c3c1770aee45ac3a087c7034e18942c38b2998ae343c1f08efd0d0634622c3c6a116520f348d9858725da2cbc2fd8de0a5db17fc9774b2996524bb4977c0d318fd4bb635085fd17824bb45d54b29964a2ca4976c48f25d737641f08c72a5d318940df85ab0c4a06fc973c56725cb1a943518548a5c735346808d9922aa36aa970c6631b5635a414b8d1ca5bf4b7c6398dc307aa36ca96fd2df18d60f7c6d752df87a20fac63752d58d4a1a8c2c785488c4b069431292d525bb009c6bc83dd1af94b6e96d83d307ba36ca96dcdc307d236ba312c62525ab06b40d28d808c4b18940d481a5032e4b5296cc59b093e1a0296acd490e82))) (q (q (ReplayFast.packedGroup 6 0x105400e92d10c260c7c1fe858d0c2e31fa18fc31f003a125c898861325a2004c74f831d06260e64203838d048a42bc0128595004208d22b8c69f0d4228d21e9c18122b50c7e00e84972262004c74f85730d4a138c18f84d909a243941e94415803a4b4430d8415090f185c6c0858d1b15105601b801d25a2184c24b91310732185c20a84070b2e017a20ac58d090d0f4e8578399803a15cc00984d109be4982106c037063a0c7c189927b1dcd017e30d86171bd9007600e803300be00740ae8587073236dc20a9123005a33146ad831d062637b411a820d08722d0a1ccc61b00bf161c02f86e31b76105c65683d31b0d017e02f8037003a0574204801d02ba017c2c383ed00262aa41cc85711bd6060c0198d5e873300740ae805f1b02361c0c1856d07c2352200ec587003a0e646e585711af10e6600e8daf0732371c02f80370806161c1f680130d4a1a8420a8aa9030635e46a98c41083718546e74399803a1a9435185670836372c30b83991b9d106e2c38c8880bf007402f815d1af2017c00e815d0b0e1a9435085711b96185c20d405f803a17b46378dc70dc2328400e86e31b96008402f8cc08dc31e04370405f803a36bc20a80130d4200645248089008a1e14385805f0c2e07546e79083029d1b8600e8d788bdb17b43b686e08f03161c1e9476d8c321b8c35290cf1bed1b8e2c389788dc317b42c38deb0ae236022f6c0270aaf186c63b44879bc2037c6d3446f9b9634746bc441ba462373a00ec6a50d42121c918848708de007420a84170b0e004c35089791bd632b42f690831d310076243846f0b0e00746c089791bd61a841128c571ab6155c1f680130d42331484191a71d321e3465487830835007624386e118ae161c4bc801d076a0fb430d8d5f030631ec0108cc9086e0ffc5f546e1890e17b62f685998d4a0c7418986a10c12183c2cc822a8bdb00ac6a4801d030600846324487890e11bc00e85870bda37b46c5856712f237dc20a855707da004c18584d10d3e3a64657801908361e1438586e118fe02343718ccd0056358c0bf8da71f36042c67680cd1a2e045c88d46e3886e011460885d100bd1b8600985671d3232bc27184d909a2137c67981d50042332c044804500bd17b6243858712f2186c6fb448788de161c243861712f218646f544878d4a1a8c2b385490ace10d41f680130d4a1a7c2f286171b0e3a6465684170b522faa237c5870d4a1a7c2438db70ace11bc2438db70d4a1a8430b92311b79121e2c38d75090e15c6352869f0ada07b42f644878c3636ea237c5e51b75007600e85870d4a1a7c23790551b7511be00e846f0c3636da237c567003a1a9435186171b7a0e662c68548803b161c1f680130d4a1a8c370801d0ace10543b68aa8803b1b841cc80930b0e004c26884df003a15c4243861b1bde10542378ab8803b1b842ab8399003a161c1c883ed00261a94351869f0d421e4c20a8abf10762b041cf85c90a921e0430b85770e8237b437190f50b2a356c6f9865d22751e4e30d86e18732024c2c383b507da004c35286a324461b842b8898308d61e4c55649838d4a1a7c2f28ddc8dc30e6404992230b0e0ed41f680130dc232342378aad189e0ffa370c09300260c2c2688047082e042c55c809b13050e6600984d109be1b8489c847f073132360098dfb0f1232c2644c5670d4a1a7c2f2441b8032106a4bcc6a50d3e41521ccc6e10b0e25e420a84170732313e0098567189e1e2474c8d86989f159c352869f0bca32b21ccc41700260fb46448aad0732154489b8ca9189e4b243e68c9522cd32261da8403014e105c01081051952322421b8d3492f3004c2c383ed15520ed435286a307fe159c3b646e18b0e0ed41f6801312f22aa491186e11572339420084690dce33ba4bcc013082a105c675878919191b866728ce1076a0fb4009830b0d3e0c6491186e10ae2159c4bc8cef07fe03ca370c3b50d4a1a8c26c84df0dc21284678848d155e1e4e95785488dc31e4c24786e1199e162c0178cd48f270ed435286a309b2137c64784a3005e335496a91ef19ce1e4c3e68d14991f2abc2a4858f07fd1b8635186a10916123c667802f19aa1b841de905f0f260a443e686811a2a163c67346e18d4a1a8421a908919d903ce5598aad0c6e2a1a078c0f101e61b8262bc6a50d42310611090d6965336940c58c7a946b0e3436f493981be36aa3e2c69525111f0e2468aaf007224e23b6c5a90a91161e00984e309a210ac3c4842887db161c1f687038e0631bc1f88dc28e070f6c1eb8c728c4b31dc6e383df25d5184e24b90a28b0f0f342a8c013008515361f783d71b8d102e6e183d91bb10fb61f6802708150fb61f6815d079a0fcc6db90a3092e13c60ae8d80892f004c27184d1040e47dc217440b87da31ac968859718fe057430c8c7687db102c1f483ed004e31ca205c15d209e064e0138c7682bb159c141401382ba102c00981931af1102e00983e10ada167c0c981991b02361c35286a10c2a18246c543e18d4a1a8c947415d8c4a0574009819318c905760098193033205746c042bb8d4a1a8451a415d8026064c35286a302ba15cc13dd0f525ad065635186a10b3a0aec340415d802606540ae8d9701a6068e0178d0282bb05dc3848013032635f2009c15d0346004c6a441a787de31ca009c62502ba068c63281a704f6) (ReplayFast.packedGroup 6 0x4c34c85a70f8e1f343a082c5086618040e48d3b1892004409f87b704f60cac779457b8c32358a2bcc01303060624690454d844a064c34a819b006a004c2a68d3b1ac6154c0af454d8c32089221ac399044a1a540cd80350c3231fa1ccc2250d2a066c01a913325ad089634a8d81044a44cc63b42258d2a064c0cd8d5b006a37b46ec80131a6e05ec0088f29198a00a406a8d0e83271a541128dd903261532112c3992266069a01ac0351b0208941ccc3ef1af9089601a8d81002634942a98d4902fa15fc2f8868b0b4e36543e38741223a33f401187cd058a1f1c3a087c90e6e36040098d250aa635240be8c430d321a7c63281bb002210cc559827b0f6e04fc0e283331de500d635086910d1644cc11280348577004486c42058026154c2a78d3c806b004c35080350e06183c10282bb073231bc62d8c5318be10dc0be8578806b004c35286a10b2e182c102819305760e646428c5b18be15ec2a9817d00690e661cc85530022062421a92c10b4e15ec6b444358f8e1f343a082c5086609ec65b43998026348469e8d41030610cc8788d268577004c69b8d5b1be633142c48c7702f6022c3ef4193857637641f881928577009c0d3c3f3034d066e15d86950336087e96b8d8083371a543128389033600cc345821f073210d42c386191b9d087e10f8d2c886b37b421a8dc68733137c26c84a10d3e1a845fe8bfb17962fdc72383990c32371c2468dd88c4b00cc01290ed0c49328665483d9194133061ec8cc08fd3004c18e830b03f2454466447df9e4a1fa2378c61f0aba4b143ef86f10ba205026d3c25f150d363e16c8c9695a3117c23f40fd813603f2567c651207a3ea21b3c369039a3cdc6c742df86ce0b7a0eec13903b92b365688acf09622b32568c4b5095e2b426c5c2d705e935e680190372155359612689a69abf17f48c74ac186462b026a7c67919291066193841899e70d846794d3585c242b268ec5151a6133ee1b18239210d33ce1708f3299df0d7c6414ced871a0e2c7bf8e4f030a3f4266dc38d071607023f1c7e319b605e49134ceb86ba4412673c6f30d5d332618e8cc899bb13cc22e809d23bd336e7d6817d1fa13356055810a999b42fc8f84ccb869e0df2664c01303f5330e1af918e997f004c18e830b047207ea65dc2390dcd32c606c8ef8995f0c8c656c2d914d5325e948903d2431325617591fc991f13b495d4c8d8a5e200a644c52f22f9078625880b503c1313e862837a8f471e8c18d4c41816e321a594d291016a325a560c2d906f51df67e587fb05f61df255fc349021525e619b8978957709341b6929295730ca48df4a97865e41b46824983a0de03fa4bcc24d05c20a2241dc3290a1d1f66177814305151f161ae918e8f5f0d4c63e4793815a196425347858f664104682478186da458a3b6c239212109f613e8fd88e17149425146e786c643aa371c4931d1d1b8693683df07ea0fac80346138a52139a1e8c3d107ba399a1f6c3ed2089155e3d78cc68aa304cc09a830089e301cc57c4497a53e1eca243c093208911be391879d08e110661a9837a882b0cd43909041083228721f6d08124a90f86319809322c10e8602389f484fb3f8c2498f4684f7022c1f9803e841b0ccc2e884ed0d5d05a611c816882bb007c1d0405f8b3a1a5a00ecda11bb2037c63b4013841a017c00e92d1002605741f0859d04f609f410383b484f700740ae827b00be004c74f83ed0d3e1a8418c841508de125c108848715922b2c54c89851f1e328a243c20d002600741f092d10b2a166c02f8487040e4b5a254caa105a62a5a24bc01d25a219dc1f044879b9610d46fb446f955e2b141d18abb0882231a20ac01d25a219d41f0c15d04f608342d1801d002642bc74f43d3866a41b492a43b59a9206046b8427d9abe06046d2415d84f6057400e85730026134426f86e724b909ee106801d0ae61a943519131092e09ec13e43999b9e38142468de0863f35e46ca848d1af909f600e9131092e083496b801d2262125c6be801d0ae64b442ca9131092e08342d1801304fa0e6466e91391f321a5a13ec01d0ae6057425492d10b2a44c424b820d00263a7c12a83ed063e09f21ccc01d0ae605742549131092e08341f6846d1b1a0c7e3738d791ae235241e98d9484fb36342a78d791b2a187c89a87d90c7908360ae805f003a004c10683fd1bd6081c6c0420d8aa2057602f8013041a09f4237815d09e2081c6f5427d8026083402f827d1b96081c6bc427d863e007413e8398863f0c7c10683b509e235e21dac31f041a35e41ccc01d25a2165c96b431f841a017c00e85730026081c6e58c7b1b4a05741f091191bd5083602f801d25a2004c1da820d0c2647dc1038c7b195a0c7c6d283991bee4904594817f1bd6164c6af43998b1a101a18fc01d04fb125c1cc9130841b0ed400e92d100263a7c2b986a50d46134426f820d0b2643d418f840722da1054773827d24b9105696b805f002637ac6f68789248232a218fc6a5003a1a8c2b9820d21ea4b442c992d718ed0836632831f00be007496880131d3e0fb43508d871a921e2464c800d082a360496b820d007e1bf43a08fbd0c1d10562c68d8b0f8a490218fc05f002602346c387891931017e20a84870aae0c7c02f80210b31017e02f8487803a0c7c96885a3090d17b61fe80428b0f10dc21a8ccc863f)) (q (ReplayFast.packedGroup 6 0x154c351869f0f061cdc0ae8d0d0c8a04fc23382550cae15a42e98dca8393154c35184d90d3e137c6378c811a72445412a87c90f061cdc0ae8d0d0c8a119c32b85690d0631ec2508c850baa123460141c78f9248ac3418dd4836b004c27184d909a2137c6948d2b22b206d40ddc02518b506d60c58708834f00cc00b415f803a005c1f780330b46102a00bc01d002e069c00e85a3006a004c00b81bd00c20c2c18c815f036a00742d180350026005c0de86a100c22ad418c83130d060afc54a83590c66057c34f8ab30d4a06ec54f81c70fd229dc37b873a838f1a7c559832909c6071c3fd86fb0a1d071e82686b10d56260455485c71cb506ee3508ab50d3e2acc00e830b0dba2ac40dd820d0d5229dc2e38cc8837714543f787fd0c321afa0afc69f0d4228d41c6801d0b4600d40098017037a1a840308ab50d3e2acc1858319153e057c54382870c9e18cc55684f31f41057e00e85a3006a004c00b81bd0d42018455a83530d3e2acc194852f0376024c0af81c7152a092c1658fcb1b3a353454b83790a9e15fc3b985a70ffa1f2c65187a50975071e00e85a3006a004c00b81bd0d42018455a869f15660c4c18c82bf0cf219647238aae82bf1a7c01a801d00c2168c0098017037a2acc19486a1156a13ec4c082d91a5235342a9815f023a0a744fe41bb803a168c01a8013002e06f43508061156a1a7c559830b06260c641428a87041218cc34182bf152a0d642b886dd153e0b2c55c8cf709f613dc53b898121de2aa2030c01300c2071c69440618026061c0c08d20802f00742d1803500260c2c18c8017076a06e401192dd00c21a0c0dac287044a2a1a05dc027094501863508ab506260c6415e8a9509b2137c25292e1155d005e00e8035002e008c03081c70d4a1a7c05d8d9d1aae342c8ae87430f061cdc8688ce5209636cc00f864503aa1bdc0f88ddc817702ec6a680d719f102ee03081c7017634040da80d119c106d68258d9707d21a0c01392e28177035c06e8ccf2096340c68a83e9003e1f243c180bb0822453c5248c9080c3004c6908d291a6601840118cf480c3004c14b86851a56412c0678cd0802f00d400b80131a5234cc01180d719e9005e0118027006a0c4c18c82bd003a071c102801306160a1c2d1831d0d46136426886a109be128c1c686970d0214f42ca81b525b606ec1d883af0906104401080a5046a330407c8105048632840ea8017008a438c39c8060836b4b3c2d387c70e82436c0e48259036a18646f042599b32457468341c99aae06d46a941c7830e05f46a641b5877e33e40da8d168377067c1ee80f2833f367412f8de281e7374412f8d98803b00740dd91b5003a06ec01a80130616134434f831909be03cc6348c5b18e6067c344868f190a0a1c640825f038e164c4ff85b718f6159423f8c6b08d21bc45c741c7990a004c62d8c6906260c6462f82bf02f248920cfc6a50d46071a079c035002609ec00e81bb006a03cc0cf8177053e0a8c34481c904b21a24162831906260afc009830b050e0aac6ce8d5704be0a645b242ab8b22037c15542c5a5d236a2155c0111b520aac37f80d5058a3402155c6a50d461e0c26a8d970aca152212cc0110d320aac06f8c451b5236646a6855d0b16035468082c50dfe1bf439b874121b604fc86c8e8122d6469c12c90f8858b036c01f912919c2022c64e8cbd071a3cb2155c0111b3a378c6e18d571f221cd439e90db058a43e4225803e85471a3c00e429f8e06007401a859101e61a94351917281e71a24347829f01e61c0c1f883e701d636ca079c01306320c2c14384e309a2137c15582a301d61c0423f842901e606140bd80331a9903ce34f8ab301e62aa42e78dfa8557004c18c830b050e36746f181851b4d0a8e26f84d90942004c18c830b050e0a8c0c28a87155e097c703848d1ba10a8e26f84d9094236ac3e18d98853f004c13dc27b1a51072649c8de6837700740e4803503761a3c26884df053e159423f8d7d1b1a08946328d7508d20fac5bb429f8d461a940e3868903761a3c26c84df050615242508593044a0c7c9448a8a84f7037c699426385a60a72112c0131ae2349412f8d8c8413004c1048d291a7a09846684209a1ce097c1318ce083af004c6928c9903ae361a0e4c01d0d4a1a8c02181c78b5645ca0ddc01306160c6434782868337048c0c9c6dd024904c60098d4104ba33c200ec035003a008c01a8d0f1b42035c6ec4035844a00d43488204806b10d40cd8695006a064c11285790a9a15ec16480130d3204c496087c90f8e1cdc3a0843306aa1a2c6a08c4d002204fc3db824b21a61d9415580d51bcd04c6112819b0d2a00d40c984350af215ec09887c9258104c60dd81c9044a066c34a80350af615fc0988737038e1e1a0ddc19b0d2a00d40c98225086a15e42a6857b054615fc1cc82c900261a7c350883910c621840dd83890b4e213c3e3832906f21d043b984330ffa400c42f41c983361a5401a8193044a10d42bc854d0af60a7c151857f05921a6434f86a10c3e19742d38c09156a1f1c34882f10e82312c7008bcf0866082419490e106f1071e0cd8695006a064c11284350af215342bd829f05460e6416480130d321a7c350827b18122ad40dd8389179e0ca41bc87730eea41040e38b03046e2d040e485f518921daa0e3c1c70b9642843b5427b8afe) (q (ReplayFast.packedGroup 6 0x18c22b8c6d9025515be242915107b915a627684591195157662785308aa70dc4190454d8c2247ca134c2cb049609a22a5c6d7025504ee193813a89c713b40e444db8bfa111226cc7210f6607a221ac633086913561a792b289a3496c3bf414985c6052217dc28707c20a120fbc1f705f63eca241c51721951206276926888e70d340ae4469a4c60dea0aec32702b910d604992148867027466b441b8a2a1afa205c05301f5017e25a805e87d3041c19043dd8a1a2afa1e8c6170d7d0efe7bb8e4902f63eb21dac2d920e50e6627e845f20861a1c2524389821a048a1bcc5c3020a433218fc4af18810c7627a834d04e90c261258fb285a30bac2da8696858b0d4c0fbc1f71a090aae01d8f0a853f191c8214275865a3bc20fbc7fb0df62b020ebc52920a106363b984bd20c105a62298447126905260b190ac80cf4b2c46c85cf11c5003e0338363039a0cdc18b8c55001e0a2414281430d1e466c14f83670d0636440c681b90da61a0c2f880f509b60c5c27080f7066e05240b48a07153a2b4c137872d19561b6456c41b989b6138425041698d06136c27080f702d227e433184a1140505a62f884db09c211148f880ad100e12ac399816924a222ec2788a9882d3231c2788ac48293263c4b4897f088a02fc05684ab1311019e0dc8363039a415c82e824903ae05a40fb903318b23e340a48c550fa6019c0319071039a0d8c13a8083045600bc08c852b08b2111c8748955122e0aac4a7427588b2111c455888f12a6085c4aa406783720d8c0e681f7206605240eb8c550fa617c40b4905d00ce111c2278bad14a206cc60940678236019a0fbc1690a5e075c1b181cd066e04bc00781f7051615a45ab8c5503ee0a2c2b486b30b7617940418063024905a60eb800f02d209d40fb924c84eb0d8c19b816903ae06e482b8f8d0d6a41c4286806682d30d8c0dc905d039a09d4819814918aa1f4c36e816885570b546c94169809224744b2816912a2049c08d8807242222c20b4c04912c624744b28951112a049c0b4880084eb075c1b181cd066e04bc0dc800f03ee0a2c2b482ab00c6109c2ed8c55227e466c14f922d0fa6163496384030dce1f8c041818b04e90aae00781d703ee0a2c2b483630372415c2f285bb24690a8e024893a84e748bc34b41d7866e07340fc83630372415c1398ebd0ada075c0c9d0c3005633ea007c1cd03720cdc1b1800f05a20c24190400f83720d8c0e68337020a003c8198271064203dc0c9429f805a00cc115427584ea27f20c5c6e124e20f8c1e88e62801f003c1b181cd18aa1b4c841415999da062c0c38158831738d40c58f7684eb2ad455982171301003e1b181b90b8e003c82b8275039a31540ebc5bb227e16542c6869683730cdc18c831d00260a140dc81f9020a029c19b83190026193c14341b9866e0c6400982851e5e0c6419b8013050e0a14352869f06c61a3c37b864d0c9e075c053811b0372004c18e86a1053e08ac3f1806d14fe27cc81c8a78853f1a9435181730a9106e600986a50d4606e40b38548853b493c0894299849a476a14bc4fd0746425426e848084f71a6c27986e884b31c848f14225a07a42aa104c4b10a61081632c8c8a83eb144402f41f18cfe19ec2a441e98962324a0e4c32923560df20e3c51509d61bcc682413da40204f464141bba31611ca0dac3531581069e19389830831068e39090411c11067e0528482833b0d4c0cac32309f63bc20afc7212082411483186ac82bb46248c1413f816a171209ec79d0e5d02e60f481f50641021e0228087017244aa09dc09905b2409407d41318b76165c2a440f3865238ea02fc4eb0a6100d62de840e803f0b94856401d89da1454673401b89e6477a00bc01b002e007401a8013003e0724694401f8026061c0c581ba8037005c019815d003e057c00b801d0b4600d400986a509c61a8c26c84d109be006c8ac857d00be03cc2ce85490a9644543e390db21ed03ce0098d290d2e412c06e8cd080bf004c245848d091e35040ca8cf4803700d400e8017003e057c00986a50d460c2c26c86a10632137c2a9805f0ade412c2a482850aee16742d384a10f921cdc0798a8716fe2de409f816b00362d943318cf081e700742a98035002e057c35186a5003e017c2b785490aee169c3e390db209616740ae80f3226a366412e8ce281e704c46d5405f803a00d400b801f0b461a9435180f30ad6017c2a440f3806a00742a9801702ba057c2d180f31b9615f488a87c721b61a5c1df8d1321ee122c0ca40f380260c641858035050e00742a9801702ba057c09d80f3041215f488a87c90f8e1cdc86d813d077e06748c08c9c833b097c0178d188277004c18c830b006a0a1c00e8553002e057c0ce813b15c61cdc66487c918ae445420d419d82be1a7c2e88b7c82bb007c0af8017003a00d4009830b063234cc6ce8553030e069c6e191150f921cdc8688ce520960a1c6f1819f1f222a1c0088c73033a35f200fc15f002e007401a801f1b6600cc0098d331b3a061c2a986a30d3e370c69c911504aa067c3e487830e6e0574686864508ce195c2b485d31bb9007e0af8017003a00d40d381b50aa6007c6cb8daf030e15f488a87c721b60efc0d1401f803e36640e381c98312009463441c78afa154c88a911f0f921b94670401f8aa6061c76b802503921c246e881c7003e) (ReplayFast.packedGroup 6 0x21ca1c9d1f108722be21c8c40d0a910e3e8208721208a10d482643898a4a4482001c00307122054221881a8713000c22b844b10bd09ee1e5853d075d09661d78594814313e413a405d821a45da004c0b70af1000e0018009101a112c419400980120474405844b1059002602e80090dae1b4443e40098012017419386d7206221d202ec27b014201740048259065240c44364259a32609643ba405d84f602843688009000620d443c8f13109201748f184af0e4221ec3ba883b05ea21341648297849a1d52050c0a104f60a5c368818d0ec90a5e27e8009031a13ec076832908a213248c9851b0eea068c434427b8da209ec4178009065240c4416427b80120ca4001811d106a40c4419418d8746130c3198de5099e171c1d090cc8143000c40680a1103a047440584fb01da0024368882906a6132428d881f0f3a117c169921310210286001880d023a202c27d80ed00121b4441483530d360e541c9809b23c605748b0871f05ba0b4c319874d101e204416886790a36207a004c0a1023e0024001880c8143204c004c6d10011017627d838f072a026c2378ca680131b7436b800310b2216c41888530012147c02e844110a1017627d839507261a6c076874d0e3e104419a84fb143a03fc023809301360a5a004c11d1055001e07c812280071b5c00186d110fa001c399880723e217ec43a400780061b4443e835f10ea3c1c41240038da21d0c36e86d100120e240c683510652000c6ef87c6800714cc077869b07321c2427b8393072a09ec8208351015a02d400187c90ee640ec0038f071052207c8fd881c800f1ff443683290c8a02844384003816a02cc05680ef0d360e6438484f706a20ca43e182c905ba035c06980031bbe0452001c105079a001c00185370a6a0e4424283f907ee382c73980890e1a0172242c38f1cca3ac40448025103e1224408439986a20ca48f6439187223acc044881f22ca20420c6c7c31056216c1af869b01de0e541c9818d208209ec384885509ee028c4288845065e028442b8c830e66201c8e7885281430e8c2ca8633020a1aac2e3911680131b443e1869b01de0e541c9800910b60d7c05086e9031b1cb442984f110250286415850109ee13cc4288855090a194c3f7918d10ad00263688009021a06340508122831b0d4434d80ef072a0e4c3a686e90ee61cb43e4839902250286368800909ee13cc050886721de20fc0c683990f921f2c3b940a189ee14041a886d1001202843998113190602b41cc87c90ee61ff43228653103e3c1c4384399871e0e4406b80d31e3a3c6c1fc8e2281430d44194877b06f900263e1869b01de14e40048003072a14dc1c9809307321cf43e3872d0e5e40ec399904104f61c2437a8773100e13dc242832906a220ec14e8ac101ba028439d87170fc2199c8ec882f10f22124107887a890b20ac42a829710a20e8c2e18063090a137441e86331e0a0ccc39f473d87321f0c1ba81210e7a11142fd882c8733034406680cf0f6e0e2c06880cd019e1edc05a80b3015a024c3e6884b10ae0e6442a809d05ca21121ccc52507311f3634d80ef072a0e4c19492190ee61dd43fe874d04f613dc3e58645071e0e441d19005004e39923e5d03b10f221b4278881c8c8b21ac434864523b10a5e42a829710a11f2619492188f871a6c0778395072613ec19a874d0dd21c7c3b987ef0e5a41148c18d1b0d5a432c04986330f861f1c05a80cf2432215490a88568f8f2cd4089835110b51f0e04987c3166a21244bc884c8f87034406680cf07161ede1c783911fde3fb41fc8e588f3b0cd4234837b07a618cc3ba85c70e4237948228093242a173c43447878922391a3b2c86b08a220a23a1c5210a4621da3a0c5cf24a91cf641586d5105d132634d83950726132437d91928e770e541c880b509291ce6295902a88ef00e416d80e88433058c17583692346086411a447588ea12fc23b4737986a30fc4f78f13172d17962f2896e8adf191c3008d7b0add1c261c983950dd11c0e1918099231203ea261c50322c2413404987f9157a46ba00dc4b51a0a006c3fc84c30ee2017a37fc23718cd1b061b0823b194a47f40b183150cb21b0411646fd8716003a379c491091a3d42151c2a316f51bc606e8e1c8dcf1b9c72c817b1f151b9e0bc817f1c711b967b881851f71138e0e68234861b0c3483b43d18ee61ff41a9851507a2138a370c7fd1aa119ee2e7867a8d6b3d447ac848d1ea515663188559099a137421791308d63034406e8f428d53034406d8e288d3319c47804225844a1942343d0cb207a40b2342c4fb039119fe1a692b28cf713dc0e4465d8a4201cc8f0464b8ffa40ec291864b02250c0612583008caf173c27b83530391193681d87fd166a192e8db8cb28c8b14943f242b98a121ad2022c2b9056a0c82005c045001518962b98f988c17117c9094601869249f22fac33324b61aba0c6c3511082063495945e592f634144ba44d989b20c6a2eac327218d172e05684448b8b3c5c0668e588173004c05c45bd8646363a07ec4f501f916ee07b92828b4f0b3c95a429f8a0a0a7a2cec3611a69165627e8ad08abf0b9455d41418abe050201ac4210069164e2ed87ce8b0f0cac852457f866a3822084c0f5021105c61b481708af70d3c8804317862e3db22bcc3230c9515de1728c9a84ef004c13b425184a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x111c4a0483388b220c62238926905f10fc493429785ca0a5a416cac111f920ae25a895a905312d44ac482595822432411c51312a9207e4a989050036253240ec3151ac107962f081e4902b13b427589588c8714bc40a8642886342f4218481b839a08dc0fc481580f6204e3249070885710ac41b842e85131a0c34582889023004c93747e188aa1f82407c4cd19a920362d485af0a911f761b787dc90170b4c16c8b6a8037027400d447f9d3e3b4423f47e98d12129a3f0c44917f9190e321807a8fbf483c2c9473988be012c29a83a92579190e877812b015641c434f850b0a5603d422f84e7081a031432183c90e711f6e23184a48bb3176430047cd88c618c20abc157054d0c2616783088f97002c36c85de8f9340948f147c7874610023d5c34920e2018c2f18d3e8bbf002c36b85de8eab00bc11545df8eaa177a3d4c0c30e8d1df604e80e48bbf2f8c1e8804917220c8c3be8c3b206230922ecc5df0bb215223cec36923d11cee2a091a88ccf187c37587a889e31c8481a44319d3e10c2005c00b07a213c4536877d0e7513c600584c10f922f9461384f12062199a278c32709e11cee39d8c3c8efb1b4426046678da230f2278c11d13d107661a8867a8017002c2c383d109821df436884f107a21eac42087730fd240ec3ba87211b361f1c3f090410ffa1f2c8e785d10f9a17cc2fb81d90a461a1c659886f21ba32d430f8b850cce18d43ce44f19636464c3b9903b09e11df6260800b0ef91f3619485d10f9a1f3e279910c89e313c4509465795e2098c509400b87a213042c3800b0cae1b443e783750fb61f7c09147e9a0761ff43f086bf23e2147c52e47e194de3c1c61447df81ee1f3c19487df09f641fc3f083530aee2e4a3f0c4fb20fe0ca41be87750e42478c19487cd031a005c82e8b8520622e4a3efc9eb206227623edc5870982002c32b86d10fb60ca41e8837d0eea1c843b987fd0f9e1f7c8f187e08fcb147c30e47e18fb60ca41be8775208249542e3904d0c661c84822809309f649cc02384ff0f9a4a2c21747db86a60d345e047a78aaa18f631e87db0f4d1f7e4f58d5113b11f4e35190b28f9f04743d5832906fa1dcc3fe903b0f9e0da40e687cb1e0e30a40b78e608f9f04743d5832906fa1dcc0ecc7fd207607643e5ca6f1aa229723e3c9771e0e27621b8c3710d4207346e9823700c60d1407a86e10402150409781508dc303d41a2806321de0c8496182008caf161c32b84c10da20f4437087ab86a60d44537479d8f561e9a370c32906fa1dcc3ba903b208236b46068f0714a5195e260811d0b0e1b441e886570f8e0d4c8c98f090ee61b84606465793a6195c4f5477d87a20474225877c897b12f4323400b8f3a161c19484c107a2002c3e58b4b20b2287a3e5c00b07a21b443e58c29159e29723e5c329044a40c4537400b8652002c5a590310da22d6a005c11d00161b4419486510eea1c848f187cb031a1f3660e903118611f2e1e8845708962fda005c32913b240c436889ea8007000c00540f1800603c2377c0030ddd1ea600187a88a77000c29d47a780061e9a375c0030dd51e762c384c107a20ca43ce85e9181a40c436887c68f3b0f443e583290da21e743ba90411b5a2d1460c8acf14a51f2e1e8811d08a2274a2c3c7c90b0d13c658d84f116151f2636e84c083b3076493c84f1176507665e081d918511f1e2f48c188f870dbc08c435786ae02cc3dbc09b2285161e1e8844b17ad13063aa83d1089630921bbc329069e0ddc3ba869b256617440e28cf70982161a3cec65123262d6a3bec9d91aee2c2a3b6c2d31f291c361268caa85c30b84386476580c61db23aac45907a11cee8248c268e1319642ceccf3005e16722b8c77f20a6327a17dc33f0286093417d43d18ae2257436b83d08c8f0d4c3938d3087a30f44457857112ba1c244af857112ba191c4958755066a1cea3aac6d112c1191e1e888af0ae2191a3a1c20320e11cf61a983250e4e400a1e8c73d12ba1b441e8473d821a14bc09586d307a11c1e39090410e0d0f464b083d111ea35e44a7470780060cd427d9045020236b404880150e0d1c3619b824d1956192a329c24d05c6411a1e8c96107a2194c1af890912560c8c1be870d0ee5194e39e85710ca51cf61e8890912c2224c196879d0e86257444989610e7a1b6c4af473d842e1d922b8c447129d0f464b0873d07a225742b886d712bd15c629181211256464c19482630ee6246c1b4824d0eaa269a1e8c961021a14bc1e8857112bd0f463be892b07a2464a3bec71711be08343f790412076192c93c891a8e7b2584449873d11be0cc43a1895d0efa257c36d879d8e7624aa3bec73d0ecb237c3bf87ef0ffa473c4a7475585ca0bb448d868712551d3608681248e8704343dc473d8e2e24ac193873ba062253a38bc2390df91c363fe8d51129d1c2608e88928d570c0c4d3465382422572325c72d100232cc59a8659015a33ca323c11f12b90e560f883948c8b0c9c28745f58c9e131a29cc64f12f114de01687468a6b19d4335854883ef0b640fb44f78a361872264c52b0987031408c4485a0ce09a21d0c84107421dca240c4cf085511be2e885f487330ca4276877d09010e5606291908007000c1ca839910450e5622c8003072910d634f845f0c8e3a5c86043a19ab2192c0b182468733111c40d43958896) (ReplayFast.packedGroup 6 0x12bc3be4a29a4b2049a4e9c9d30a91289605a8444943f14ac21a41d183a242223aec75d2225280e089903b0ee621024ffc4af190d276616c90691581143619289d882a70d2428691e702a527be18a8725849e2d5a365c13915351ace19486468aa30d4c8e144198d661c92001c0ef0005016692c8d508007148c19383530d3a106430e87750bf61544291832709f20d4c20c92a1053a069c3b98059012240ec0018114826b0db43654133826604d43b549eb8bf633324ecc9d923c927a62fe8ccc93b349240f849d386d2058c1758d551fad057e19a815e931f190405391c4931310242c8840086030cbc1804981815a0e22495c33f125512fe369812c882712c428a83590cc6104c25f8c7c92ff18742fd894092f341f41064977871a4272209cca3016e104a386c2e50e1925d605b80b5145d25be05b866320c909be1378bb892d30cfc07b836b05ca352a4b0c45911f1257e5db8449123d0826288820892bb35cc53e475986e61d624a7c34f15810d5605b80b51145055e1aa8156927312c42ae492b8286206a17fc3230272351c17f82649237020c37f48b78bf6249a0abc2d502ad215e05b88b68827198c8e841dd882611c20edc32b05b604e40ee81db008e0bfc42b41e186be0782484c35b03c123d6172886a918b17ec222476d86a21db245bc03905aa039a457c13903b51df6167877c80b7174c02d487b869a19ea43bc32506462342439c0c71a9d21be29788698db204b2360c2e70d81016e192921b05fa016a433c3531081218e02f88ac90bf155c45948579fbe0f7242ac2e51d990d9e172836690a3111c57741df94ea29a451683091471016e663805b03bd1b9e655897c82d31b9c0b441ff868a07fa381c2d90e05021e006808682b30e2c0ac4811865a217a140c2811021207619f881c83eb12b40fa484f895e337240fc35110a11f3605c87ca8dff073437f414986d20522007c239001d068e19a81a288d30c9c2344159871a056214ec35105391d3e1b7874e8f8b0d3c1a988fa8dfb13b4194855c8c8702648a1456d87864592278c4471641130e0488002889f0cfc0a241fd8c3e18f20f8c3250fe1073e47885fd12a906663488e8683271a2c25340bd8d16129205cc643017a02e4174886a8173190c36980bd0a5e066443e83630472073419c9237024a43bc0318dd3032607e484292c30171066629580f70332117c32180bd10fa140c3ef84c30e72219a0ccc643017a08e437e84590c861b64223881e82ff239c6bc890482d323ec45a807912a9051682090a909e102f60a285b3106e190c1c5838d08b2051487480bd02d220dc05e86430da6183c22c8199089e21dc39c856c82d33ec434784c7089d02f60a2852f02d2049405e8033233249da05ec8370a5e05a4092864307160e3436c80bd0042031443740bd88b2051432186d3102a073c7d8860f089e164c4068e83017a02a40bf41698a5e48dc321838307160e3422c81450da61b6440a81cf0c1e0ce40cc844f21de018c0b481f103fa16ce0199277019245920fec7e30156004c13883c51d0648744578e3683e31a2440681fd1d0636220e7c8b7119a23140dcc5fd0f89066642a844e82db00ac161414582da00840a2416d8c86051443e852f10f6215a0a2c1450c860b9c33c8868828b20dc020887d106e190c29787cd02da183c2c9838b0066218c66d8405028a0e8c29a8873109e129a0b6c38b006608f419c802f037205b42d98199039e07c23e6c7cd106d237e45991f312cd18362da81c0839f073c30648c7888e23c2457c6750b41224e8518cb903f51f363e68643047a386243ec459089d07fe877806303fd1b16770808b1c99073e0e786c48dd701bc375480f8942117c40744c386c6130a309c16f19750b7e350861283e3164c0f882de90f7046c04248798046009c81548698192480a427c23d21de02ac01791c88957118c43441b98a520e0c11e833919b606fc6a28145109e05b40dc84aa90d319f4128486780521292255c8670955210e7be8faf02fa3f72039c07100e51b9e373807110d11b9e5318075144905fe70e8f0f02fe3c32372c8430dce1b9243bc4c70b26012a43ac02b004206fa0fec68f0b5207f2378d2452452037c37844e18b6a101a26fc4e109bd1f361c5864280e701cc5a741fd83fa07e40f283150f9921be09283832531215e369886f0d1216c42d5885708c6049408b8eaa90e704941c184c890e3050c8a3906a90df08f4178802b037d21b67888fcf019e3d1a421c6e71c850e9e1d3840487930f244069297094d15b61e4884283ff07e47cc81ff0ada07e2435c16f0192122226fc4df0c5e0c82434c07316a1219e231862f24421522431c03310c31a2493a485f8496026485d408188be020224bc49700bd216e2668db890b30d341a788e890af152442ac60f0b25163e2cd858f080d213e361884e90a7117c2508031224121461a9834d1471213e2c981f0909b2dc48248a2887c3131c1f087688e7319d439c484b91fe24a44448f13125d21264ad8899121e3c4c4b3484586520c9c44b483f8c5a154a41ed1d50401190e3219264817b02f44488099120d20e647590ab124d154e35081cd0aa520d603185e30859190e297812b1072190c3388834907314bc062812a906f11640b441d783ae19c4294845f18f120d629b84a68c871164321844f889e)) (q (ReplayFast.packedGroup 6 0xc543aa4395943a4a8c47142df88be03dc28182df081a0e520e9c22b210a420c2cb81d2892f451c115436588b22a2a11ec5410a7a1a020a6ccb11c5d0516278814d034602a40a2835b1212320c399880709da1b64369845911bd05160a680a9034613c40a286d3049a1b6417684b1066e08f465a859d092e196410485b3241a1b9c3d9423d8da6093436c82ed09620cdc1b282090b661ec43d98cab0ffa08f439581e312f91cae12682ed243a0d8419b80f5244235542ce423d84121ecc82081b9041a28620dcc2090f621ff40f1414590fa053405481a309e21b6417686d30fd613b410487b320821ec43b184b1066e1cac0dc8a39016e083450c8db112fa0514655823d0492055c50347eb946e104c53a472b89620d9410485b303721ecc3da8a6914721e6c820871d1cba08344be8a1921de018c45a809310ae48045038633047a21c2325c20d142116fe1068a0a89e31f2c2df814d034602a436c852f024a1b4c10784f10c9611644158d79096a2532325c35b24a61cac03c8169039e330a2dfc14d034602a436c86d30c9614bc092820f0b7e06e422c8f728b7f29a425a85be8c970d9410784968b7f06e422c88b48b6706e453a44f189da13ac1208d79186d130603c807112a5125e27684ef12f5120e530844911650dfe46d92b312a50d9627684eb14cd0d0e2e8833313d1090627684eb184107a622c84471155068e27880a9029a1b64369834303d2090425a84b9096221f436c81e912c20cdc29784c10466068c53b864b0e1a0d1e22c8882834712d425c84830e5a2a5c32785030346131c4d0424192c213b428b853125760d1c597824103c21f321a3c7b30f620bb419b8361049a1c344d389aa83d321f429781e9068e12c425a84c1041e2a5a1a3c4ed2576145c27685310f6240ec119835f18fa2cd432c80ad19e6116447441e98a2e1b641768b6111f20d1c3d8805f03d22d541078b58868f40ec2418b2d06c23592120c4ed0a2e4aec298824115b61fac3d9434388b2227a120c96d1352323c4cf423388b223ea0a6cd2f015302a42788aaf01522ad443e86d9066e14bc22c88fb11f213b40a688cf0172046c26088830412104c3d9870d11d1053636c88f909da083419987f907021dc408d888301fe08240a6809302eb05d41e8414d91e6125c47d40a981521b4c1a18347029a49920cbc447120902a61a18347157202a436c87cd14f213b410487b10ffa11640cb40a9868e0d0c55c86d90151065e68e890e81530d0c1a38ab907160d0c1a38ab901520d940cb838d1da9065e120834314f202a41b284ed0c1e21f41a38ab9222220dc05285bf006e06940cb82330d2e35ec32c85b3096a3f84906890f15d60dfc4d845bf880a0e3401981be8b672e0c224890686cb16d441b424186860d1c0a6c11b157102a61a38343157202a45448241029a052c0128158829b052c3f140a986860d1c55c8241029a0e14054414d8d1216cc01987cb005e12c413e40a986860d1c55c824102362a24344852f0d1e053443e860f06ca02a4021802107f60ff403285af254e10b425885e70b7e13042958e4509be1282054c87d0a5e1b9437884b9096202a448084c709812406480844916e92a2645c844915112ae647f844916d919560a3865486870d0c55ac6d3155d2ace76c8fb0956301b42644aaf868e20ca556c44b17392a7622c88bc92f3236c3bf89528b1f163c340434386860d1c41986d900f6046c54e8aaf01722ab42248978955f2a741ae800b09622ab43018449255a463a556c459111d2a7608d8991932222624bcc897110225e468e4509912e08344404343888e21f45568a9d155e12d42588ab50a120d0c07b8a1f0f952a76556835d0a5e2a7455884b5096212e42608ab3156b11644a64ab388b217d449a4ab18a2a13bc8c7920b039d2a76556852f155e12d425884b90f9a130454e8b0f07c22bf2557c35d09de357a556c45912a92a7e22c8966953b116446e439587520e5254cc4b90a61125e28a8496952f111c5a44a95888e275a543c449169d208e28a8822932311244ef4859933a328c4c845d58cda360a1a3c87d10b211641a388e710261b3446788fb0af70c9481888f0868f116442c887d069e15ec2ea87cd068e178c25890c10d9a241c48784eb1abd17561a7887706fa1dcc3fe8d1d0d9a243a2bdc34f10fa14241ba88130d9a4a1c2e38a950bbe144425885d5150e239444c83250af6431c02384eb1bf2256a543c4b10a220d3c2fe84130c8e2a1c8c78325255a32d44694a9590fa14243668813068603dc2958435150e2a2e2238954950f14546988647100e0c943b8805f11b924e63668b8a90b329f422c8a8711ce216446787cd127225a4474485989da14bc959820d10b21fe414b877104121302543c4ed069e1944959877b0ee2082422387cd11b529e653c890c94fb1164223895282eb193c0ba45d589de17520f4c45503ea07a459f8b551b4626a253cc449171129de59385f5164924e61698511069a0ca427689388307060c7644a63865e1a6c85a4a5d89f64aca383c5c7237101de03b8706872310b485883a90721294e4b792a894930c148de496f87c60fbc1f88e668f431e844b780dd01be389a4b7cf2101b239da3d0cff91e32036c72f46bb92de1e8435d46a9a47a1aa477a80d51c3928d6246849301c925be28d896e8efb) (ReplayFast.packedGroup 6 0x10341e0915e85bf0db441b4075916601d4511407380e610620ddc4eb03ea117425681ba8413116421c8447191a10a4369887d05b2114c10485df08be0b7a229c4ed08de10d2223c7cd041310a421c84ed05b24a0410444398d9a29f221ac01b11b910a63698832873302b464a42df81ee14a435080b105be133c84c80930c660e62139c00f04e501d603a807114c1106626088f888271c8c38e847684d70cac09c82db04d50a8616c82a0826b14b409a43958a860e521e4c1a316450e562a283c88727140c21a428f92a60a3c4b3436d831a21f214dc8b307c20a6a057d03b01de0d7c57c80af0ed50cde3f7903b0ffa2be48f8843912990a8628a82a085ff121465642d785ae0bfa163c78503e90a861a9855c8537217c4544293937634144db428f8e3e40ec3fe8392851b0db416342898d06350c780427388b2065a12ac5fb039d09062248c228453328c3898cae8437409c3f7421193ba112444b41ff88b2074e22388da83971aac3864167a082059c3bf895e82cf08344dd4145817e2e7a094c81f06f902be37581ca81472ef46518c3680cb0b744fc400f801e14bc095806504aa1c5c0a24087853603a2032c06510f901ee206880c80cb003c697806501461f2c258808700f613b40f0820925761ec43d9879f208208340578cb510a102be05a88510da604a458a407b80ca028c3e5808700f602bc6d1845908a624f2057c0af08b22052057c0b50962078410492bb0f621e7c05786d3186e04a63848c6c815f1b4c5e340a380ca021c03d8255028a1b4c10788f5014613b4057844708b2245a057d2bb096a116437340a3814613ac40a8c3720920902051c95f2576116441440878a5e003c095806500f6003c12a8145014613b405787cb04121ec43d987fd0f3e410410680870b7e328c3698a18810f1444176824d196a021c32540af801e1b4c10780af08b22272057c0af08b24a6a057c20d0ff21dc422c88628147003c24140878b3a196493f91da80f71b64297800f025501a6817860880cb1ee4007c87d04aa05140328717001e14bc6da406590fa01a4007864f04aa051429780650682046c6fc80a3010601ec12382ef015e0a2c18a81a51e0617ac09486de80f714bc12a8145001e01a40328da3010e0bbc00b80a31bf2046c1a085030c9e03dc03d852d09a61d5480f8605051a13741498e9b0851021e08d821101061d5436f40658a5e04b41c6852f025a003c19b8255028a0bb402887cb010e1b4c034806502ce0c5426b874f2106423485880470a2212c41ca853108b24ab20b3c36f0106019427887dc80cb0dbc07b86550c42179c03290b12172135c30487dd0046059a043c2ed04aa05141508255028a0dbc00786d3010e0c540e980830e9e420c4f741d3849e0c541b780830e9e08ac84190f500ca1eb2043c255028a003c176833700a21b4c3278dc9010e08f434b4069801e1b640e9926500d237e20e9c00f10de028c2b741ad8a0a03dc50f416782ce16ac0df400f801e21f20c7c3db2029051e266919c825f07340ff40878ac63722007c255028a063c12a814506de03dc297800f071a04b41a08087039a204c03190ef046e04bc14086df1aba14b43ee81e5005e00c4303866f24121682043c255028a003c1c6836f048e021c2968083023200c401184e1106d04a61b780f70436088409781bd028e3182043c255028a003c297838d025a01441238083106e14bc36f864905de05dc3e5834108220f342da80410d2e19642038031078e1a04043824f0511021e25880f9020a11640948087016e248448c84eb0f5d021e7178ec5010e3a3a094c911082624c2007c255028a003c35080830eaa16ec12a81450a5e003c369812d00a21d1c01887550f961b3409488370e8e0dbc1a080f70d421d541908621004616d41778e191b3e08a414741298e8e02b412a814506de0d0407b86a106421b4c7c181290d221a542698229035a3a6c2028836835b12c41a09267051a024c0d64129896202b41a08129012600bc0d68ab31d5e1b920d6c4b1153a15a410487b50e3a039422c924a801f09540a280830a5e074c08d86df0a164a1c2ee85d7001e204c324875904aa05141b7841905de42e40b28497035a09ca24bc1bf0b56182220cc255028a27bc1a080430832053c164828d020a12c41ee912d0126125c0fa8453126d125e3d887b50ffa1c742d980e501d202dc01e8912835b00940d68496801f09540a28083001d074e12a81450eb212c4297812d0e561c5c36c87b320821164284844712f1003e3ac84b104aa05141b7852f001e0d0408d850b0dbe192494388130bba16b416482ef0d2a053c0e980371b9a009418a8843051a024c074871b0ffa11642d941d386de074c20345ad8c920d0420c81650082386220cc14f0832451c392400f84aa0514297812d001e1a2419b836f03a6101c0538dcd062a0a22007c255028a14bc09686d905da0cdc00785b50d2e361432080410b590e563d984590729003e09686d905da0cdc38b836f001e04640e98d850c52101c0538dcd062a04a2314c68f1b9248e48468065099516b61b780f719b616b4009862921151d663e5825500a205120e9c03303a608ba1cad0410e424ab41ca85088eab0c543ac472b83ea324c54a46e7888e25322d9c8bb194623322d6c1670b5a06fa007c00f066e0dbc08d8c1709e3))) (q (q (ReplayFast.packedGroup 6 0x3c5da4447801e2f6221cc00f158d10d600789508853003c4b14423801e2d1a210c00f1699106e0078a5e8833003c5c3440b801e29c21f0c00f18090f060078be88743003c60d4393801e30fa1bfc00f12c90de60078b5e86cb003c58f435d801e301a1a4c00f17f10d1e0078bee8687003c49d4337801e2dea18dc00f16790c0e0078afe85cf0cc420542df86be148c1c788010e5a32cc089865913010b2e16582df05ce05f47aa848f1fe10bfe6878dd9091e371a173cfb7091e3cea16fcff702fa3ee2165cf8b0fa23e22163c9c717e62f245b9819d17e10aae17582370dfe00a443a868919290a862e584a4853715848d04293a4960b54488428f801e24b448e82cb121509ce1818e9c84d7003c539407780ee044a128c00f13963c4c5ff4241a0622c3a11dc00f15ce2c746828b128467003c615917b170d08468bc88090df6327a104c601084233620ffca5312de0fcc1f3900883d3022c76e41e1801e45020b3c00f1216059c4b141db86460bfa0e9c4f32565071e11b8e18837719b412841b5947a110451f419786a60e82024c00f0091059e682895681531744472405f801e1b2c579401b985a003e00784590036065a00ec3c3255d006e22c801d0036076c43e805f09621f3418d87290ff6495416f85d10869017e22c8209096212d425c831b0f9a002c4ac893d0e46238c22f84c70ec218cc14788110536484c48f401d88b2017c955401b837614540ff81bb0a2a006c0ed805f036a13b419785310f6641043568633003a002c43e8503014a410a00ec01b03b6071c0dd81b509da0cbc28a85310f66410435686330f621ff400e81d300be0824651888703c225c4054816710b102a607b887d0b8e02a41b1805f039a0ce465f83210c5e11541db89b28377006c0ed805f0412074c1ba81bb04221364005887d07c21f8421c41c7838e13bc0f4801b03b6071c277821109b2002c43e845f0a06484c0af90df068507a628a81e88423082454f41c783a6071c0ed81bb042213b428a85310f66410422c805f0a11084602f80a90a5e021a0e3c1db036906ee02f8209132106d602f8210810f0834092401b803614540ff805f03b6278c00d85150a621ecc82081b505262a5402f89e30a2a14c43d887fd194606ec3e6835918fa092c3da871d0f661d7c05481c7112e266c04e82cf065611dc04382ab04ca263401b89cd026e08ec178860c8377017c1ae41b580be076c4f1801b0a2a14c43d987210636017c54a81db036a002c02f89e3003606ec28a85310f6a1c743d990410152071c44b89c5013a11dc4c68e1510e617920dac05f03b6278c00d81bb036a2a52106c0830c2506d6245805f13c6145429887b50e3a1ec43cf87fd207602a40e3845d112e2714677809d083211dc0da86c123ba370200dc1db041a082402f884903fe144c617801b0481083602f820913ca006c4f841ff89de07a63d1853083b71b640e9c05f24c906d602f8987058e26320d6c0f506920e4a05cc5b50845017e22c805f001e065a02fc1db06ca017c0e981b50ee61ff41a98d5108b202e4214837e80bf076c02f887d069206b40f441db83a60b643e5851109620d941a986fd14fa074c3e583650a2206d43b987fd23b219642d382d90646187402f837510fa02a422981e9036a1dd43af87510ee61ff46a884590c2e07fc48b81db037243a20f4cc8903a5017e1b2851503a606d43bd877100be1dcc3fe84591aa225320e9c4591066046c0f4883310fa08cc25887cb02361f341358365096a09cc0e9845f041a20dc3f78cd309ae0de2139c435115a0cdc106426b906621f411984b10f96046c3e684b906ca02a413986d9127a238c45989530ed2131c2fd91cf012618cc222880101661d7c48f826b1c2a232a139c833046612d436c8958846720cc1b2887d015208cc197801d0b8e1d9428a84ed0a621ecc820820d03a508ce41986d914f907d63b48bbf098d06e617580c323f9068e11d82e71c0502a613980a9037221f40d182a1046613640058a870036115422483c103e908ce0dc8233068d0a8622384ef0542145413980a906361c843d98531097213640d1887d0372106c47c83d107c223b2223c2330372220a150c209037223ea0d1c6d9034508ce139811b034507d60dc8449169106ee19182a0834708cc0d181b90f9a06ea0d1c1a3046606e40ddc45911d615ec46741a38466082443e852f0346114c36f41a390fa06e413980a9088e07d40dd87bb0c661bec83881b50345111e5999197169108ce10481b90465106e0dc8273015223e400d88f2837311640dc435d8f661eec39086fb063606d44e0801b138906e6242848306ca0d7413980a9041206e422387cd08362004390904106361b64284448584e6046c241c20906ca0d7413980a9088e106c40486fb036a20c20dcd2ad0371114e104852f0e85111e30181ce887313b4104887d1046226426c831b0b0e1c841f087b3153224fa0ddc09d03750d961048364883325ec26c8a6c87830f8459d4343841222d4516887d003613645348a6f07c21154527427383d2003c13941a383462cdc00d8b3284e7116446382731af224141398d79078210641a1842989da254a1a1c7cd14fa0d0c0e944198a2e34c440388090e661bec0da86d910710f0613985fd144909ce5458209841209ca1b6c52d01ee1a8433886990162) (ReplayFast.packedGroup 6 0x1dd43198721090e1f620bac12d02ea125c10d85430da60dfc3da87650e2e1bfc1768d3110020e34227421b84361c2424b876518a21c7c3fe853c851f187c2dc86610f4d086e0968175024a125c36982e906fe1ed436c8429071a086c4008d31041a1bfa10dc721089e31442a1417582ea10a436c81750852155c28a41758a2a125c0ba86ff04361b4c1bf87b50fda34c210dc49709f6135436541758a2a174424b81750436150c147812c8663354421a428f8a720fb210dc1250a2a05d42e88497066212fc1bf84350efe1fbc3fb87fd0ea635448bc907b0d960bf432c88af1b8211da0bac4970a2a1c240ba84350da60dfc10d876482eb05d43848515092e1b2c147834d0ae210a42abc6cd0aad05d6384817506b70d341ac835b0d95155e1bf86cb214e10d20bac709092e14540ba837f0d9a10a427d92b30da61b2a0bac515092e05d4434842882eb17443bf855707da1fbc356809301361ff43098ca302e914e6049809b0a72184a374c14303110be61ba819683bb13e43cd87212306026c257845d05f2077437444398872106409c85088f6f148c343405f80be19ba3dac51f08690c3676e81171e850aee13282bb01c10afe1b582c3057e045c1864227862a089a3b5cfcd091e3d0a3b4c5a70c95063e3b4818f0ed639aa1cec0b5016e28ca115c39d1efd074611581d1045d1ec63d885628f673f9430b8fe68a17142c22283648f63174429447af8b0e111428b4483899a458424147ad88b2112c21447a38896116202ac1d500aa48fc02989c68b0b16148c246b190da1ac477a80d71e1d015602a923e8f3f38c40688e248b071e7c2c185851e7a3f0c06b8fb68f3f1e7c2c58f411f7e035c7e4479fa0323d8406b8ff28f0b0b4c16c866e8ce33c4c18486708e7b1cf42f34057813614c202ac05500ae01723bdc69d0d360e4a25cc52f097217ac789856e8ee30c9c4c18cca8edf16d41d1840481730bac05c470d8d9616962258446850f12741004015866a1c3400a40038a9a000a00ac5230d3a13e42e7833513d600520c8c03d0b4a0642127c24f2002186c7ff424f8c2e18647fe4189867e093c3208286822b178408a41838306385c76d817b1da5060e0c18e1102fa383a0c1c18903051dae3b483d91ce504561d29116818310dc06081148ed3063c1f783d71cd9063e1f983f1031d04561ed81148de71bcc7fa475d891a123c7b3470d8a4647fa254c4a905ba0b545cd46f786a61ef234fc45f0155195e32792148ca70b3c28b45d38ac60d942eb85a70a251306093864a8437086c3bf401581da173c00a42418cb217c472041cb8396174c36b84c113aa0902260c5d30dae2c64260811d142e02fc6778af52076194c3b9895c898313042e9c0490a29130636b8b1915c2078c08e8807142e1ccc90b41cb8396017426086a70d6e0dd408e86de89830ca41ba84c11426146c3238a09113a391c32c866314160b941b48149003e091c4f9802500720b7472444c186ea177c8c98773207633ba0e5c32906a613042e9865703960df232bc3292062283a0e5c2e5049a1dcc0e587748ba70ca42e9865689830dd426085df0ba70ca472390310cc62bba260c353098245e41ba85df03c6146c8ec86bf0cb217c456e82e506d6093416083750292091c8c987750e1a0c1c08b823089830ca41a98726882712bc2e9433d8132104c822405d898201744c9833d133a1b5c4ea9031132d017602e896b023e130202ec4c100ba264c34f86d513391a7e4409049132d174e16c809d16510cf636884c085730c6434f86a51b4a1bdc14340678b8e145403385d108520cf415c453d886a049c1adc6d306fd0aa629e82a8829b0d6c038875d1be103762e9814d01be037470d45d39c563d4c06d8ef680d3427c034406780ce1b6c35685d30a291d9636c84288e83046c2bd870901661b4c1bf88c508691cf637386ab06120f22261c7750eee410438e80e5012643bc1ee86ad1d0a10a219bc73d0869045621b845a802b0cd43a083ed13ea1fbc00a903b0266044c261811484a30f8412883368ec3147405a87b6801f003c7b44759801e3b8a39bc00f0e6d0a8e00782a28eab003c3b7474f801e472a3a1c00f21e51cae0078ea28e4b003c7f54723801e2082384c00f12391bfe00788f68dfb003c56f46eb801e2882373c00f16b9116e007845a8dcb003c4f646cb801e24b2360c00f181d1ab600789468977003c25d46ab801e2caa338c00f137119be0078b688cdb003c5d74655801e2e9a325c00f174118be0078bc28c53003c5e24613801e255a306c00f182918160078a648c07003c5dd45eb801e2f7a2f3c00f16a517960078c328bbb003c61a45d7801e2c5a2e5c00f180116fe0078be28b67003c61c45ad801e292a2cec00f14a9161e0078a2a8af7003c458456f801e2f9a2b4c00f1799158e0078ae68abb003c5c04543801e242a298c00f171914be0078b6e8a53003c5ca4517801e2e5a28ac00f11c1144e0078af28a23003c58e450b801e2852284c00f161914160078b0689e3003c58944ef801e2a32276c00f150113ae0078a7a89b3003c50244d7801e2a6a269c00f154913360078ad48983003c4cc44b9801e270a25ac00f139512c600789ae895b003c4f04497801e2252242c00f15ad120e007898a88ef003c4644459801e30aa22ac00f13b5114e0078c1e8893)) (q (ReplayFast.packedGroup 6 0x351c13382d702ce0bf43198093193e35ec3bc804f0e960642099c5150dfe10d408086cb0a860b640f887730ffa400c1bf83770d9a10a2080c49702ea046c2bd82e90da60dfc22786ff086a17ec22280b510d61f2a057c383070a0c8202fc137015e136402484ef00be096c12f84eb06721b4c36c82cf090a133462384d7071a13b41b081cd0fea07ec3f7873e815f046c05784ef04ba097c36c8482815f046c243405f89de075405782cf00bd02be277825f04ae02bc3698484815f136407784ef0656148c675838d09da13bc19582c90db2356491984cc8123140c27d83350e4241040af810124aa1374383404f8122013c26a40918dba0d0c04884b500920a8c04c86d907c209448228d770e3e0c0c36987fd06ba02bc25f8127069102be04881250c1608342e581e306350246057809102360d0c2d686d306ba41241a440af824202460278091179e2f2c4918569023a28ea048c04f0da215a203bc35114ba1dcc3ba903b00ed013e0278091127e112c5fe409f864e1d0203bc52106a201dc6f440918da209aa037c2e305f501561a98ac10ee61ff416c83750a4616f465986b70539013e3ea804f00aa1f8482d4055809e09ac1a3835306fa1dcc3fe877520622fec02780f7002e0dd427d839900aa177c65181e3097e2cec82e907f16e90156390826b071e329c5fa404f815e013c3d388d700de24f43d584b5064e0152037c04f065201568188934809f1f540278a4d06521952027c04f096a1f5402a85232092311c32e8bfb0652027c8f082dd0eca187425f806d053a1bdc2f880ad0cb241e401984a6809f1f541939031148e0d4c193837d0eea410439080ed0d3a1dcc09987fd207640c42918de9022632cc8f88bfb00de17dc2f98a1d208a4954826804f0122173433340af86a61a7413582410aae0b1425a83271e120df442e82c7148a1dcc3ba8523188e40ec3fe87bd20821afc35e903f02261be43dd927301fe17dc2f9806f17e2013c04880af24aa1bbc31185cd0a750b162ab824100aa0d4c1358d730ee640ec3fe854b148a148c62387650f6e044c6598b39097e02b432c838917da1b5c17c8bf1058a2dca2a5c55704d609041a9854b0dae19822abc24104d624cc45381d90ea509061a9826b048224cc33d8752848304341a9826b023a12d478482c70fa1015602a88bf04d62aac824903113fa0c9c1a3405586a6015425a821b0ee61ff48bc82410faa0e661a98bfb14ba2bf2120c4b50faa0d4c10d87730ffa45e43ba90410e422fec50e904524aa413402380930b8e18cc6b3819d16e9086e193809680ab015412087ab0732155c824821b15f9155e3f087ab0f72283210dc35304820e6442087730ffa40ec8538523188e49e46f48113196647c459d821b097d0e663d587a711ad09061358241073204744534399848224f419485230c8e23b449a8d510f9a201c7da873324f212fa120c2410fc229348248bfa848309ac08e809f097e464c3b987fd20760ca48188353148e148c5678de9022632cc8f8865d043701b40568240813f0ca481887e104c6291a02ac35304d61f5402a84b5013e1dfc5f88329073212fc131821a8733464c3b9903b04d60d4c3f08a450aae148c56781130cf20e6459c47e1823a09aa3bfc26b06a6152c10dc11d0cc1027e1a987eb127901563ea83530fc2027c25f87eb06a61f8452e867b00aa2bec567877e813f0d4c52e84fb04d60dd43f6867b00aa3e841638afb017e3dd4319821b0bbe024c90a809e8fdb0d4c3f5c67b1265015627d83530cf60b1c02a47e186a624f47848bf08fab1b5c13547d186a603e478487bd00a91f36580903084d709ac1a1428f85a60d4c194819502ba0f4c23486f7051e187235bc0ad0cb20e242ef4347823a12d2163c7210eea1adc36b834680ab0d4c19380f9248649cc1a38a4500aa0b1c3dd837c858f490c35b87750df61f3440482c68f9b147c5f542c797e247641638ca717d91ade8c98bf0858f2fc41a386b701f20dd41c785df0cc612fc4b482c68f7b0d1c25a84fb0dae2fc23ddc7750e4212d492187bb0d9e2fca3ddc7750e4212d4921832720622faa04fcb73013e2fb23dcd0a7148d1e9e85389348ecb0b741ba87650bbd1dfe55482ab16711d961af8c8320761dcc17a47538dae24f23a0c0b705a627fa149c293117915c616d82d516c5134e06a8efa80af015c16e82db0a5d015e26982d909dd003e00780570961015602a89948a97152c1a8867b08822fea17cc0f511ea0b942bb82f90ae1152e08683750a95197659f8a1b11da197459d4661949a19ec52244b5896a198436b89cc8cc31d0433089cf111625cc82489c88cc312d433086d513791d0625a8661023e26f2330c661139e1a9c82d90311391198636884b48aaf0ca42ab86d1149e19568188a468ae31b440e58b028aaf0dd42ef853d86a20ca46ef9290897f12fc5cc86550a7a1b6c5d4453d897e2e6432a853d024226ca29ec4bf1732195429e86d5175514f629e8a3109f612fc5cc89130faa2e947838d790e5a2c943908217240a2bb229ec4bf1732047c32a44bf8a7a2ea432a86d117560ca425f453d8dae195229cc3af259a0eb226ac92308962f2a25fd0311749125e3a08174890f01240ba444f9af210d2176c5210869040e193926924aa18cc2e387d91a22024c081881c843713ec193837d24ae) (ReplayFast.packedGroup 6 0x3dac2c580c0858f1a347c340c1845638d401c80c107ad06461158e351efa0b1c2d18190869300c47bd4339801a44dc74a422b86920f5411583f91ef60ff47bf857d079e3df41e68eff06721e443d2834308da1a447c243cd80460f341ea822b07f23dec1fe8f7f0afa0f3c7be8f271d421e443d2834308ce02aa1e6c34907aa08ac1fc83cf00460a8c0c9800a86933df47bb80d7079908ae7bc83cf07aa3df41158e95004e3dec1a483390f221e941a1846708d644dc77f4339879e0f547be8ea106723c9c1ecc43707af00a47654349804e3dec2c580251ed50cde3d28e93068508ae7bc822b00423b2a115c417008e0f3c1ea806d21920cdc0028f7b07f63dfc115861b1f0201d41884337886e0d2419b43cf891600141e7802d1ef50f3e1e78f7c87ab3df401382f91ef502c629280b0879f123c1e6c0231e4d0a9689e82a50fcd0d263cb834887831ad41e08fef09263fea1e0c48f0de50ef60908010877737f40c743b99d36471c3c49094873f09ac73a439987320ee452043998c0a1b5c5338399073e29a21dcc6dd0c090e7e368860487330ca48188a5a872b1dcc71d43858bce400c229437fa2a60cf21b9c6cf002109ce187914b04e50db64e8867b13b90d762488e8c86b73aa4744848f1d4d00fe1e6803e86930f3422d4347879a0e7a1a1c3cd09750d061e690f6867b0f341de4339879a0ee219bc3cd0775013e1f5804e866b110c027433188ae013a195c3e7009d0c6e1f2804e862b0fc4027430d8966013a181c3df009d0bf61ed804e85f70f6402742f987ae013a176c3d5009d0b5e1e7804e858f0fd402742c587e6013a15dc3ef009d0956172898e842b095410a410b81ea042a079c0f31fa103061ed80c0839319d41ca40cf819e0722151c6d7003d0a3619189d884fb0b7416c82d31505075e7708edf1d7d01d636881d680e701cc03a426b87c6013a0ebc1d704fa004440186cd04d60a8c722878505190a8e401827d04d6045c15182c90f0a00ac24442a384fa0044366826b051b0bd43ba90410503112c119427d80221b4c2d2426b8da2007a133cfd30c363f4212ec4b7009d096e33587da84af09f4247848d1e9d09563ae8f630926408a128cf4504fa12447ed4241839a0ce41b18320842b3d7c80a84912039084601180310265081646185fb119900ee01d804e83ff12ac33e86270192481a0eac1ff0f65037606e81d482170d04140810a83ff186430d8fe883d307a472440dd819e03720fdcaa108822a8a0e7c255039e17fc47d41f1816a23120eac0dd0393171406880d51c3d06f694a80df01a63d1a0c7c1ff0812013a0c5c44d009d033e06780d701a6388a079c6191fa901de03b80f282eb032c3aa8f4a82cf0124225841882bf01742758563067a14420abcea501120c3201ec03d009d04ce203818f009d040638787fe81e314bc2df876907810146201818b009d007e024801180a2004400f855f005e1e02033c34f0391007e080812b02021b2c1bf8353003e1bfc008805112d20cdc28a401f802201441728175196a184c47a836907a20a64061816f095e1174056857b040a007a028c05102660f42028c0f1085205d4008820f0c2613cc03386d30d960ca4741870906b61a84169815706e61a642f884350cfe145402886ff087e1fc48d686ad0ee6171c370875703862ac410a41578e12019c36986cb01e210a4194857b05da1db2099c70900220d6c078842902ea125c365813306520b4c309837b0eea410474286ad1b46013c2218434826712bc078842909e61c24365867f0a2a04cc43d86ac82671c240ba86cb05a603c42148329016e0d6c03184c306f5019e1bf813301e210a40ba80110e12046c2bd81570c2613cc93c872d2082057c28a8333254a1abc319806682bf05d408d857b00221c5c22786fe82af083c05f83d082670dfc36581fb01e210a4365883b0e1103c638486cd0db20dfc09980f10a2904ce36582d306b207c2078c0110c9241c4356843f0869004608086cb0a860b64191801106fe0d4c1bd801106fe04040fd86ca80230044078877520821b340b340f182021b2c2a182d9064603c43f886fe81e304040af81330d96150c16c832314d635cc384891b08ed0046080812b02021b2c008837f06a6150c16c8323042100460ba813302021b2c2a186cd0852090437f894f0eea410400890ef01e1004608086cb0a8604cc12086ff129e1ddc38e877520821d7c3b986cd08520044078cf2b0d59004637f83730d9a10a41b683d101e21a843348673002103c60ba836d07a20d141b9810501261bfc36684290d420404365854305b20c8c07a8f010d9245a400880f104920c54132813703f208041228ce9228a0bac76c81bc81e33c041b9922121ea030c146401181261d8c08086cb0d3605d41a281d50a860b6419180f50e461c24129824b04d202dc190815704ca18d407081c3057600447d280f10e6909060ba8133068a14b4350850701ea154c1448435010609043d48ddb1d2e0dc2120c43f0d5908461bd81fb8ee61ff419841f1842210d2099c54302021b2c16c832302660dfc3da861d0bf610d20afc101025504ce080812b02be11dc2968133086a110c02785b50fba01040c8c031080d057e36684290a86145421a81010d9610fc356815f0eea362a0afc5430ba21a9c09c81010d960b643a8875f2082)))) (q (q (q (ReplayFast.packedGroup 6 0xe3403f811b01da00444b4816706c20ba40ab800f02a61212007c07f01da003c30587cb0022046c19685e902ce314438f87fd06c20fb42e3820d026a0ba430785930186480c6aa86890ae9055e03f80ed001e182c3e5801102360cb44b4816718a21c7c3fe820d05d2146c69881570eb21ae406186592405055e008836109da054e16d8c62826b108c0f183a081db01fc07681350022003c36c811b065a007c2f485050c161f2c1c6836122c218cc18f801102be0c340528d7a826b046c07e832c81db01fc08d832d01da03f66bb801081db1bf41b2800f0c16175c28d807f02360cb427d8d31003e200475c856281730cb40ca816680ff003c10186df0c161f2c2ea812d00ae0bac03f80b901da176430786770b5605ac2d08031058503b600f870d03c2054c16c851b0c8e0f2205cc12d00fe015c175801f001e182c3e5870d1236058c0a981e1055e1c4c0ee407f825a015c17580110dbe003c1018601003e182c3e585d500fe1c3448d816305ea07843b987fd055e11441d084e90cee06e203fc12d00ae0bac00780110dbe1d643078fd504863eac88540678896006a007c0ed0172003c33981b900ad003e05c86cd01da019c008800f0172007c03a800b00fe04d416c845101f904d6007801f017201d4005807f01da019c17a8775208204d42948e8501fb03f42ae4135801e007c05c8075001601fc17a87770e3a1dcc3ab81350be219cc076805705d6019c0ab85e50dce12bc04e80e5015a3ab20abc77520823a14427860d01fb02ac877407f8bd614bc427856e80cf003c00f80ed00ae090c38680fd05d6019c16c82f51ade35ac3ba9041047601fc12481570dce0fc42f34157869e434a03fc01f01fa003c38680110172019c16c824301da015c17581350ce61a841b580f7058202b403f815680cf14c429487b1079213cc033407f80fe0fa207ec6cd017302e400f80aa8173003c076805705d6007c05c80fd0e1a21cc48d816303c21f2c0ee87730ffa0abc176c5dd013a145a157c51b06a6021c35f86590be20afa0eec37d05ea0d4c0a9c2d90a2d03f607e800f01da015c175824303b902e600786df01da03f40a980b883bb030c35840b981fa003c0768057027a02e4157413d84861d643078f1481fb03b400890ef221503b6007812c810f146c1a9872723b1003e08d832d0da61b64007801102ce3c4c3d1400f803e003c00885e51aee4114278871f010e1ff412b4019895e13d404d845d0a3603b405a835f19de4adc09f813d0e5a1cbc32d87210f361c7437a80fd08e2038c24a81dd0ab6006417683470dda18ea1c2c35f0ec1095e1c285dc80af047400f80570296046c08e8011048e0004225843880af101408e84070236018c8778057082e10b441a85e10bb61b7c03a83d70fae1f2c12b8f01048a181c1a480aa882f101c20290ef074602aa202c11d055f0cc400842578022095c08b80231a460bcc34a82af0809095e12b840f8d16094212bcfcd081e3d0a128c25704a11016202912d1d3e0e8c8878acc881f123c7e74293a4960a4a204c0750dbd101e08e910b002109f613e80d482730d9424281390a2d0d861b0832c8807403480d82ed1cf10a962c482a4875702dc07340d187560c5417c826b1cc6388401880d11c590fd616280cc87e70ebc1d4847a87e313cc23743ef8a4a0fae250868902650f9e344885287cb304c6698a50819b3c7c0668f6287c70b146eb43e19586478c4c243df8646325a1edc3db1ce90aa671782c51ec50146028842d212a063c39d807a80a310b484a82a90e7610341e580510a910f6e17e901687b30cac18a900a875314fc1d4840e86c302640b340e7861a00ec073432d8022112c22a431f86c2058c6e0808303a10c76225841a846708cc0b38010846721a418e83d90ce218bc37282cf065a0c7c8c185b30e3e1ca403a87fd0ff60e4c093823287b3179425686030a62314438f87fd0da61cdc0938452863b12e43c2831d0bca12b43018531069a065218ec31d0cde11cc258431d83ee18bc18e86e487af00c429b43d587463c8a1e7c027031d01462b08050879b417405543498746012c1a1c50309010d0609c800086731e1432582cf0a5d0cde16782db09ad0c0e00f866e858f0da4159c1cd23350ac615882b30922124c77442b3934a3b0a158ceeb1dde123c763427f820a0372115c5bb0245064601480dc81bf018c09140d58ae22a4c1678a8481830dbc293910680fb382c15d8e0c809f0354744403f812a0042006c6c3056100061158e3500023c9c06a8f7c800308ac71a8f7d01b6037c77f8f77000200c47bd81911efe3df424682c6800300c47bd802f1ed6162c1158e351efa00047bc804f06821e343c887830f4a33fc1a18f8508ce09fc0554001845638d47be8303000208ac71a808b07ad00060c88f7f07ee3dec060822b1c6a3df406d8eff005e3dac2c5800d0f2a00043828467067200fa006c3d9067900061158e351efa037c7bb800d1f0e0acc3c787910f2a1c443d28705068600fc2458001019600a40868ecb086e01f2006cf7d045638d406d8eff0f1643fc246800d0f220cdc74a40c183223dfc2b2822b1c6a3df4060834907ee3dec06f8f770766119c3468f8721fe12343c887a506850d261158e3506063df2060c22b1c6a3df4060830386060d22060c41103223dfc1fb8f7b005e) (ReplayFast.packedGroup 6 0x1a9c17a87730eea1ddc3fe875f0e3a01c40338229016e002413480e101ca197c33284af0c72039c2ee81770b6a023c7ad83a3013b11441d0408f8a9e43f48924067801e18a4033844880e30c0c651851680bf00fc018802300ae1384198403f825a007e369801f00920494007823307160e0c1c6803f02ce0d84196801b0f9621a402f916118a235dc2f486330e3e174c3fe80711e1e0b3c07686291af6078c01d86ab05663872038c01f0092029202fc3930816169c027c00f0c5d00fe3a6801f803e006c01f401f82360c7200dc01b001e01240278339003e202437d82f50b49007e02784090092006c0078075003e024c14f805f00ce0bb202fc419013a114a00fc01b0092003c0278409003e017c03384490832111c125834d051a18cc8d840679aa2130202fc07500cd013e024801b0a56003c03a86d902360cb41b0823308be013c047805f072645842f4863300e20e82047c01b001e012408d823308be0d8419686d908b245842f486330d8201c61db833080bf41ec32c8852809f006c08d8167065a1b64400872118a21e8a00fc01b001e01d400f86d902360cb41b08167009e03f4173839308b228a4317404f86ca144428985091452314200fc01b001e01d4386801f0e561e140f0837b0ee61ff4885804f0606145c0938418809f102400f801b0e1a0784007878500ea1cac1bd87790e2a1dcc3fe886900ae14ac0d6804f07ba031402f806d09920dbc09e809d04ad017e023808f066200dc2da827f0f821a44104404f803614ac204801f10d206b4055401b863a013c086812b00ea0e2c225801b188e21ac210404f80ea019c02490490832013c93c872f0ece02cc22285f10e5a4124086812b00ea1d0c36c877b07060e3407782cf04960a9c0aa875908b208b40e18300809f01d43149049089101162888563061213c201fc6d301ea046c36c838d007e017c00580b50a3a0124027874319061cb48208071017e01141c98517055a3cac04990ef074101c636c800b007e02d431488c50891017e065800b016a0e2c07780490da61d0c2e98c830e5a3d0c67e80450cde18bc2e8817514c61cec0e18253015d011605f8652807f00fc02f838b071a013c36c811b008a04e40388e15034647f4113879d0d86019a038c29102ee002c05a80491e86038c6f880710e620cc4225875b03420b0c79c81b71e9a0534361850a836f17e41bf80271e8906860aa81a1042618647a440e3816a1bf41e486e70da617441bc8cef0e5a1cbc39990410e3a201c86a8cb30c66098432c80e305a20c3209cc045007e017c36c800b016a0aac09c86d306f21d642224139871a01c40108ebe808b008c01fc6d900be04e408d833b009e0e3400581b7037200a41c580f5007e16d4198403f838206fc009804503ce00fa0dcc0b51c5106de05a81fc827304e402f86d9001602d41c58049071a013c08d81b9036e07f60658e288373002c05a80491c5200a470980710dfa0f2437386d30ba20de47288cef239a1cb4000904104be43520dbc163036d04e61c5838d009e392202fc38b071a013c0dc8e4903721b4c36c800b016a0e0c024838d009e0cec08d80f503fa032c632823b0296000402f813902f20b6c26d8e3f02de0f2211dc23b05b6145c3d784db0be20f2467d82b5048108ee24284db09da073402290b683fb02d41c6804f1c5106e636986d9001602d4024838d004606e40fe814b0002017c0c38f49004e0836344825083fb01240fe82db0a2e231420c41fd809213bc242833709b60b1c27641b980461b6400580b512ed06de0db91f9037d013e090838d037200a40fe8105011a013c75441fd806e1aa20eec08b1d7506e601b803f0d8a041404580db1d75069e72783151fb905b618a82f904d6398a0b5ca0119a62b2a0afc15f062a0aec63a415f87c631c209ac011026a24940af86d51295057e0b58903054625240b68915026a2494008815f1152148c1de888d017e0f4416f8357128505b60b58903026a24941de888d02be0b8445441358022069c0b5890305462524194815f1152098c48a824d05ca05b481d89a715f20da409a416d82d6240c151894902be22a4194839482d705ac4a4816d0db600420b6c16b1292057c4548925064605b40dc894b0a4625fa0dcc16b06e625220b5c01102d6069e368894a82d70cbc0af88a9002205ac49281f700aa250a0b5c15f115200440b583d10242223416f8f13128505ae0af88a90a460d7c00880b50c860484446415f82be05ac4a5415f80221b5c0af416d924a0b640b6415f8022047c492835302be245408e888d1292067448181a705ba23040378a5d11b1069e4a484fb033a0d4c193881700220f4c0d3815d08d2155404989430c664854005851b09ee1bdc2dc858103f9057e008811d111a047c4928817069a05ac169894b02be252441d828f02ba1dd428d8943071e0f420afc15f02db0a8c481415f8022047c492815f12921b5c008415f82d6252c008819d02bd05ae368801082bf0474446415786a2280a0a9c153032a0b7448788cd00de2974472415382ba00444ad832906f61dcc3ba903b071e0f440a99291032a22d44b4890e82a713444724079922e01e44744135928201e447740ed8b3a003c336407f8dd61aac007c00f0da6003c3d4800f025a015c08b867305d605b2007c07f001e1b643d6400f80fe)) (q (ReplayFast.packedGroup 6 0xe429280af003600c434f83ea8037039c004805f015e00e429284a50d12023c0468011068a073408e9157016e063c00d80711079039e34f8038817700e402f80af032200a434f8009005a1c2a022c009007201d4046804f0022047405d8a4314ea207c02290ef0cf62962022c009007201d408e808d017629d40088a43009e28e441d87750ebe28b412583291016077c1a281cd0126099409b9157103602dc02240bb801202ec01c805f015e02340278011023a039c11b86f081cf43bc13e80ed01ce01d440f832906f61dcc3ba87fd208245e47428a5081770024046811d016e02ec076c8b308a2295a05dc009016e004408e8039009e01d4073881f0175039e0da88a481770ca4818867b14a102de0048011023a455c01c8525015e140407a80b7002e10ac26e840d07de00c42528739015502de00480390a4a017c0578345039a071c08a801b0402176c29a83c5101d00e6004805f015e02340278011023a039406585df0072039c05d80b712ea289c51b8a3905b21e1c72c4039816a02ec07680bf19de0d7c81d8773007220b44884039807600e40e38a930b7a2a0a076c0e701d200ec01c81c7152216f455340e9921e16f449840e781ce03a445a88a504522282074c03b0072071c4fd89f70452281a073c8a3007600e40e389f881cb1b4400440bb9c5638bc13e81c70619017e057804f00220bcc072805f001243bc1a292b9046e047405d80090d22485406586a881cb0024008804f05e608dc1a281cd023a455c0fc81ab001202bc0998011023a455c0168009026608dc1a290750da20c4411740bba51a44c48e940af801202340278011068a047407a8023015e177c05d823705e60084013827d078220fc17980430bbe0f043a2823d02a2039c0728f5081cf02dc05a8975073a28dc5138a39065e40c2072c58307823cec7ab8ec108760cf43ca87490b0a1a2416540bb801200440278023068a073408e80bb05e6466c13980d5a2ae1ac205dc0090022008c1a2811d017641d48e9915703521ac205dc0bb002202bc2ef8023004e48bc12840bb804208ba057c00900461494057869f017502be004804f004602340088345039a4ae487780af046e07cc02180270e16137426f84630696088c6e2880d01a9038e0fd88bc81ab0bcc12780d509520b7416c867b151d02e6149824e815f008c01384a7013b1a2c358408f846e06fa046c6d70011013e00486d70012013c87782ab06d20734368808d0a4a032433c84a710a60f14013802d075a08d47ce818e811b002400885df009e43bc08e808d0012004402790ef055604d408e85df087e249c461890511560b6c1ef408d88a2112c6088a510a7a2f4203fc331031604d202fc695031d013e155808d0156013c0478d89001203d40e68369068a1f4c008811d005208d42c6807f0536017a047c023068a073407a808f0d2e11f41dd408f86d21f4c15b8621064205c401883a7002d0236004804f01ea07341b483450fa6004408e82c3057a19dc3448319079a01fc155915707763a7c23c807180120d1428080f500e2080203fc06303ca0e42033c2cb030e05e479f404f85d6013c34a83ba809f002402782eb00220d140e6811d1d3e019c1d9856b00bd019e0048479009e03d4280806700e314cc24e4067801207341a282eb1d3e004408e805fa2ae0802027c00901ea07341a28063009e0804055805f074611e400b85330e1d017e004806305d6140424086930775013e00482eb025e018c28080f50026056c74f8431099e0f32024c1cd229641d2022c009068a140407a85250d3e11fc1434011824200260048010807f009c011819280571a5400fc001077e05e40c28e3e80373a7c6c4818e801f10dc0158edc8013007c8cf801f0e1a002400f8049007e0bd43ba904102ce011402f86df0256003c0338289066235ec00d804f1e5619b200dc01f0dbe04ac14482f50eee1c74004801b0f9602dc0738d7b2215019e024828080bf059c024801f007e0bd43bb871d0012006c3e5805f0d9a019c11480b701ce01c42ee807f013901c605b877c80cf0bd43b987fd003e019a02fc01f0255011600f812b001e012400f801b0f96002401f82f50ee61ff43bb871d02ce442c03880e7008a1b3403f805f03c618a43be85dc80ff080c6bd404580361f2c024801f007e0bd43bb871d00e2039c88581670eea1d7c00486df0256003c8a6807f011a43bc02b8045048616d439e81991af5023619682331bea2042022c24b0dbe04ac0078725229a0c8c8778057048616d40cc8d7b008a0ddc0e284330bc901fe392807f009e02e41bb808c80e3442c0b38049003e00fc004801b0f9602dc03f834f00e2013c09580b906ee003c046d0ef0a2501c600d87cb016e01fc056910b0092007c01f812b069e0bd43b987570ffa002400f800f00ce1d1c096806d21de0f7428980470a1a185c889404f809e102a02fc07f04520de201fc33905b2003c2c34009803e04ac01f8093003e012400d87cb001e015c19c800900be14bc18182f5069a02dc3bb871d00e2038407280370e9e1b34294867b07ae1dbc2ae405f80be003c225844880e300ec18680e880bf017c004803f020a012400f800f0672024c00d87cb0e1a02dc3a382f50af21ddc38e80e1146a00b40468e8c8013017c024801f001e0ce401f80570126006c3e586df01e2) (ReplayFast.packedGroup 6 0x3cc20acc07f0e1d04c617a90530f9d01ee1fb802d80f6039a005c00b02d600b4098815902da00cc0bb8247221d05b60bb83f91bf90566013816b005a05620b5c08f026200b40bb82470066009c0154131801601a4098816b0b220794817880c82d7009c0c78131804e00b400583f7074a0f140198cdf074604561e380eb80fe05b2016c17702623a6c0b591f7084e002c08a80eb1d3e09b431283a50066004c0d1804d005a069c87780e50456183a0d3ccbb016f02dc30741a38b2e07520b5c17702623a6c00583a5078e053e034854903ca4afa098c00b02ee3c8c08ac0690b220fdc2b38549081a40bc3c480e681d7009c005806902ee063c01983a51d3631747d88e99040e051c26587df078e152203ec1ed03d610b2026c5490b26053a005c04d001605dc021818e809b002c0bb87010229002e0bb80eb02ee068c00585970262013403e8069085e00c400691a480fb009c0198e33006246940718177070e1efc12387dd01bd01362b9916d1d320e42005c1a302ee002c02685731d3e45b474c8df9099600c41c6817702461f74122404d8016009c019926705760c5473e8027072e185c026400b82ee009c01982071c66171c166915124ce00c4005802d202601f40b583d080170c5401382bb18ee00c48a8841d00d212648ba85e3062a0aec63b806902d6002c071842b02b5068e01381a2826315ac09841a38346069a030c06105fd06b697283a5002d06ae2f88163057d04e620081388353077470e41a385760b14726416d80d24b942a4840d230d005609a88cb10fe226c00a88cc81630e744a2403b807602c2088cff70c323fe2070c4af0126038438d903b022205b20d0c4af016a05b61cc80bb014d05460c7815102650516018825a822b04540a292b1006205b20ccc38d01b7018c12340cd819a036c26941978e664a420c8c09507f20d6c04481d68307060c0c886e31d650646246835c83073a4475b848f1d6905ae18a816b05761244718407d80fa060a0c5c07f08f505ee73882f91ced022e17c8e5880fb0224045807c825f13ec27c8c10824b0234047812f031605ec21f845112a622ac0ec80110249062e05d80af025f04940bd843f08a2254c44785cf00b610541f688db0eea02643228d73120a245c037812e82f705ec09280af026a112c6088a51031600444e8418b9aee2c1405b8c13188e085c5a1417b826a112c608832902f629441a88e3b0ee61dd481d87fd2082320c00580e301ca304c1f291f108be185c8148c0a82f70dd40728125026a112c608832918260d4c8c987730eea1ff405d90410e4204d42258c1113a2495430b86bf0a36002c0849183181504be097843f08a2230a0bac927032e236a0b9c0bb110905c644c8663110d012602488c282df2f6c2e88af682c3163484f414193ce424c0a0410f848e138c12240b1807a230a027c04f01620c541ed40b1809e39bc17c83da809f01341cb83d9073d01360b7804f009a0c54810404d82c2043c0b78171009a4ac40188fbb02da02c20b0c16f201e16440188f5d2562122c02780331f82043c0348171009a05b424c816102e616dc0bb82a50c3e1a3c80841738ace34247c9861f02f60a920b6c689240d043e0b78171009e01341ec827b01c605b408741719bd636ec2b28282809f05bc7348e7b0aca4ac402783b082df0b1415d8e7482db0fcc1d6416b85760c5473f4167864e18720b2c36903a1056e15d83150f3d0556217840d0c110206068808082a346ec1d6827b002e117c07180d102be139c1d483ae8257038c43c4051825601420a2c139028a053601187e8828b04e48da81390f96008c106413982da04e473282d71cd504f619a8331118504e617e832b200904de42688fe825f04d42258ab6801b038c26e92070b820034251412d8c32185c810412b85760be41359006824f112c51f4125824a04d42258bd0824b1144417412188962982028c051200a0bec804405185ae0c6c80a400980a20022060c0c10011047e1dc8008823b1c2c00440b18162002202ac0550011046e32b8008822b471c004410f8a720022086c115001104261c78008820b0e2400440fd8b2a0022078d215001103be95c800881db1fcc00440e7a12a0022071c5250011034627e8008819f149c00440bb823a002205bc6d5001102be08f8008811f1b74004407f8a660022038c501001101a627f800880bf148c2908c28809f002429283e6808b002427f858d00d100d60a28be0803700240088035003605bc13e82f302e600940178033009e177c1a2811d01ea039401c83c1008a1a0431686a30439013e0048035003600441a2811d009e4ae4012816f005e0bcc01c404f8012006c019802f0d3e1c2a024c2dd124d011601a8345009100e68ab80dc806b059400dc009015e02341a281cd00be00e403a80450176006c87780dd019e00d411b808f038e16c411788930d1e09642f8844501a200c4362840312b6243c31b8966806b02bc02f801b21de02ec0228039011a013c008827d00e2362403f80090d1e48541a28501019e037487792b900ea14940e6811d01ea16bc2d492e50766100424d84e7021200d43d08235069602dc30b8e3c816f002429280e305ea1dcc81d816b021e10f40894071801209f428080dd21de149407a818f026614e424f849b07861a5c94e804b093a483c127401b8012))) (q (q (ReplayFast.packedGroup 6 0x33404780bb011a0a5c305884a808b02b40638044819f01fc231867d0541033604780cd01ca24c2066c08f1222249c28f85fb06b2023435f892f1002201c3999279114a033405d809111110336493851f06b217ec35f88070e6649e445288010e4224bc4948ca701762222062cca71251030e4438919194e247a05ec8a3118a245a05cc0e51132054c4b340b7817622ca058c92b0035028e03f87c2813b01fc18b828480af0bbc02b408b80d20552024c0d1033d004e009804880eb175412a405187fe0142033c2ef0dd1017e28e805e80c301a4817405789f6040a026c0d10afd012618582b8807f00fc1af8351126100fe4528353116900661c28018807b02548ab86f0806b0c9c1a990311e122eb2017c0e5011a023c05d8399006a4a4481d87330ee6201c0518329025100b68ba801b048900ae00283c50325003622580b0800b1a54002813300860bc400685df004606bc207400d8d2a001401f8132800b1a54013818f0056003420e815f000a00c48d291c1002e1f2c0c5830d0d2a00bc1fa86191ced0036002802b0f960c34013804f0d2a00c41e585450002003434a8335027a0bbc17580a5017602c4154402b8d2a009c0a84005804e0012006c61b005d001634a81510d2a063c00682ef01c601a43458017005600b401e83b102be139c24d80ab00ea420c0ad83f5000900f634a818f0d1600ac8e0804e805f056c0668e72805b038c26e8031017900ae0718852801b038c006813d028a0002006c69500860542005c0b502ad001673b86151ce50006002800b001a04cc09c8565011e16a4000802b004a048c002800b001a04cc0478069000200ac40687c701ee033c3ef802d0bbe03143f4402d89161192015c133027205dc1238e9b00550006002800b0266023c00088610bbd0006017800b011e0034002813302721a5440680e5005a164c3078221026604e40bb800102da0d9c74f402d82ee091c74d8000804b018c0a7401f848e0942007c03d000a002c0068133004a00b42fd80e50272023c0bb869500923f547e68d6d0c1e10dc0078edd003e3a6c74f8577005205b2024c00b011e00340028133007a1a54012802d0bf61f1c16e86f1037a029c05680bb008b1114452403d800a002c00681330b52009407281390aca1f1c0478177048e053c78181ef22e200f4164817705260b7416d839b01ba030c09b403d801a001400581330b5204e42b28177011e091c0a78245101a164c92386a5044644bc12487c722e2018c781808d005a009401e8889125e24a45e986950d1e0a2c47f403d908a41ca016c0e5000a002c00681330f8e023c03481771262256c16e85a9005a05840aa803d048e018c3e48898807b0034002800b0266039401681610b5201a40aa87c70d2a44dc378402d800a002c00681330b522034072808f12620b743e3895b027215940bb8593009a091c4728341121e0a8c1f88966804b03944aa808f124e0014005800d0f8e25340bb80490f92223c05d88ab0a4635cc3b9903b0ffa4a4459a91d90f26177a006c08f001a0cc40058005007a05dc07680e502f61a54012804905ba17ec49840258116395a006c005001604ca002c00d019e05dc02180050042008c08c802506260c3c3a380af00ae03dc00582450c1e00b41ff83a3074a029c022870f08ca129c0e4868b009a1f8a022cf350a9202742d0402d8fd21a24022400d82ee00340218005001600b41ff83a3004a008c2328067024602dc03f87cb071a0e2c0ea806103621c3a033c06902ee03d43e58011048a094403386c70415019e0ea807f043e1c3a016c177005a010a022c177048a0602016c1770bda00b40bb8023011e1a5406f80d4801b002c0a681770086023c0bb8005048a011400583ff074a008c253811d028e48bc00685930a6900360058177004a0ffc74d800c808b002c0bb83ff000a455c091802521de3a6c11f800d807e1f8a002c177001601a40068005008a0e3403381230042009401184a7023a137405c80db085d02e6103922f0d06091c08792850035019e07180b8808b011403340b986de425a033c177001a010c03385ed0172037c21682470b52079206fc0df048d02e61c6800c80cf05dc0068023000a010c00583ff004a02e411c8e9b00ce1f2a05cc00b001a00140bb802300860ffc01283a5074600dc03485df048e019c0e68e9f0e323a6414c812321de042c1b882230172030416e82d5145e2e748248ba2818304440d080e101123a2a002c177001a0e1c1238005008b00840604005801a0e1c0058021007e177c01180050d160ac4091808900c6060a002c177001a008c1c385df039a002c0228223004a1a5434582150c360b34091801b21de09dc1728279000a0d540be8cf8808b164c34a804307fe0e9401285490d161682006c18502f205dc00580450086009401083a5045e008c630800d0bbe0594128400d845e002c034817701c6129c00687dd024648bc21780631d36064c3f1416582ca497a0c2c36302f205dc0058043004a00841d2822f004631840e884a7030309443e5417982ee45bc00583ff008b17b40bc80450042009411741798b5e010a022cc61008905b63f485df0b1e0942000c00124d61dac0c28e4b091e38a20b5ce4b091a3952033c2cb00ce061c0c08f710f323dba033c16b00ce05e47e3848f1f8905ae7cf8f97091e) (ReplayFast.packedGroup 6 0x4d40018e850ff61bec02d86451ae6194446888fd11720aac473403f800a04d40018e850ff20e046288015817600fa001c04312b2011448f80e512ce000c44b8cb5121a02dc19180548007011448f80e512ce0d4c0218959000a04d407c80a100b62434471864f049a0b944b48d111166005416e8002808b010c4ac8005026a0d340228845112e13e40508645121a1dcc3ba864f0ffa1c8407f809301e20f4465180e512cd011605d88b3016603944b382d3008625641ba8523017e0a742ef8323041e2432021c005026a00648f187290ff63a143908775064e039404b89668033006401fc005026a225c74287fb0df621142878d730ca2221c43f888301ca0aac44c886700b90066072801900860d4c01f4043800a04d421f89528033259c00c803f800a19ec09a401986ea006201dd05d0035006605d803e801f22ec49588e8800b0394002400ba3ea44240284005811a003c005800512ce006405d818d11310066054800f801602ec0228375001e005c0468353001603dc00280191032254c4478a5d11b60674482801d122e01bc82e8043048a00ec0e7860f1ca500761ba8645051e1dd428d81090bbd00660228d5110121bec8c98897064e40c2007c08d008a002c00280bb003235442fd800f100a2024036875b0df60bdc00e808311f100760228329206100664a9818d111d003e0028045011a002c1d180bb06a63544853880110121c8482086fb001e171c00c8d7b01fa0edc23080a503960e8c0f292af004e262200cc6330c9e4374412400f800a01141d1800b01763794216806110b6012c34780470b860074108809307a2028c067832701f5002e02f804506ea00fc0058955116a14840078045000a14843438cb51241003e487807f008a00141ba8ac10b7a1dcc2ef903b2196044c49080ad0cf24482005c005008a002c0078325214e22ac02a8904801f003c00d81cf00f20b640bf88a0801f21dc44e805511a1002e0228db10016083c0e5400ba14e22ac3db8cb5122d001600c804500d221dc005800511b60ed4468400580fe0164022800b000a219c8538773115640ec3fe8cd304c62be459a8cb323e647c4231891700da02b432c88f10be2003c7208204803301a402c800b008a0dd400c8243010a073c3078ee5054618fc0398353206225340e988da803301a4022800b000a0a8c47a863f003217ec85387e505a6234a034c069008a0164005800506ea048c9238063003624ac2bb8e83001e226c10281b3117501a603b804500b2002c1ba80b90246491c03181cf00d206cc04f40b980b2011400581cf0172027e04f88aa8173011429182950a9a059c30e888306521eac039407980f2148c2a6861d0646239a03cc8ab11420c8c3f24077808a0164005800505b20b4c03b80b9039e183c03c80c3017a2282061c085008a0b4c03c80bd11560e6444f851f04ba0a8c3238eed065201ca05ec445015a035c0699165004e39da05cc017008a0dd4091924700c6006c82e892b249501de02282d300b20dd4091924700c601a400d892b0aee0a4a034c07f0016016400281cf00f20434034807703fe15b40a74079914601e414a4077815a032405e405981760114005835300b201dc04fc6111aa101de4a6815d111d0166002804505b20b4c02c8917052e241202cc08d001601146a888090df620143ad88010e4217ec16982d905ba02ec00280c3018e391403682f7052e19e445c8c9511cd00664a68953122e236c279867e80170234022800b000a02ec4ad889923c6212439082970eea1914490400b92b601141ba803f0016239402281d3011a259a005c08d000a256c0058899116a01144b38955104e01da005c08d12ce018c45a804503ee243c741800f119a24ac47d822512a900161e8804500b2001400c851b017203d406280bf019a027c48b800b11b625342098577120903360f883d0818b01141ba803f082222ac1cc8d510bf6429c26284af1002202444e88a30f361bec87780631ae62b04049889b11420934171892b028634443078fa30c66050423a40b980b2017e8bb8044803301641e888b512b6017c45a804506ea048c94880e9001612bc81d88e500321dcc0318d7312562332002c00501530cd44aa4019810a073c30781691dd9001619a804506ea005c02c83d11156253404f80a91946245c0028019111e03d42de817520ba2412054c8ab018a0f4204fc3d1039e03148f8405981ee0f4402280bb011a02e402c809f111e22644488897214e17ec35d81f700ba0334443409f81ee0c9c043895b12ce212404d809f0aee02a41f640b98f8a073c06780d10172027a068c3270a361afc323880111f24a7c47940cf911e226444188970a321aca02cc0f700b2223c44c8891112e05c485381f700ba03362bb888480b31964066809f0cc6245c02c80c2813f256c04f8920819b03dc19380cd012e40c43ba8953253e2532066c95b12ce21243e4809b07da15dc0a482dd0ba229fa062c197100d0116022808f066a249a022c08f011a24bc02283d101ca24c406688eb0bfa078c0678801114a1c8405d8889031a0312066c0cd011e023449780d101ee02ec444818d1252212c04d857707da174446a40d1811e039449888a5116e033e02283d1011e03945128930808b033404780e51262034445289270bf635e402280cf11d6003c6a788bc81a3)) (q (ReplayFast.packedGroup 6 0x26d4169902d0ee61dd43fe875f2082328c2ef8007135a092c4d68323001600364eb81f7011a2772005c1f500f1001e07b82a31d062774000898505de001c02e81d30ba2275c009845f0bea020403f812b009d001e7418001130a0a8c4ee80f7000e275c27992690c66002605387d8800f0bbc327845f023617d40408d11002e01540ac881c800b000c05d80af064e001c004800b011a0014006821b0eea1c848f1800f176e308416985510bbe17d403c400f84361dd40488327012e1dd4390904123c6015c5d883e105a615440088000801b00340ce884716ce0b4c00e87c9170500360468327176e2e24169855101321f242ef81db1842117c3198048800b001c0468009064e025c3ba872123c625a40068099033a00146108b4f0baa0aac0008ac8801b2e240488b828017000c057800900160d4c193805b012e21943b987750ffa1c848f18c0b011a182c0978c110bbe09d47d086850a36021c32d85550b921afc2c0863c80170d4c193805b006a025c16985510eea1f242ef87212082302c026808d1821002605780bb000e023400480e5185e2e2c025833f1826002c5dc806f00ea0004565400b869a20ec169815d0eea1ddc611871d031a042404485de801341fc27d8008800f001c006800b054604ec49c400d807e0032005c00b001b0394588400b808a00260728c2e800f0d4c04680070012016442084fb09ea04bc3ba8b8918421c8432780851afe01e2004c353000e2c3c572919303961dd4084872123c62c22003c703032a00fc5874003824a066c007800900f203d403880070016000c006801b074a10741e383c5035a03ac00c80430c561a5a00dc3cf000d000e0038003001b009c0354003801a0b2417a87730ffa40ec1ba800300561a2c348800b000e0234072801b05e602ac00f84270775007e07780331491003616480030056002c2e382e51b460bd43b9903b06ea177c0469291005e04c4047400b800e000c04680e501ea0034010800b0d221a2c0158de5003e0bbc1dd83a50229007e1ba85df1bca000417a87730ffa40ec00f85f10b2e022c0318ae909ee4a4450382d103bd007e6f2837503aa00b400dc2d1103e0dd42ef801b22f2328c00f4021811a039403b908503aa093c348868b1bca00840a38ecf0c6202ac18280ee80430dd42ef82f50ee640ec031819905a20bbc574801b0aa240c400fd2911465006e01e81de801b000c04680e501ea01c41ba82c9001615042a2854700ee177c00d800d020e455c8eb8ae9003e1a5c021841f1e45007e32c8d55010e202a006c3750bbe0394045834903aa091c12189d30019006e1ba85df0a8e1514072806321de051c1a480ab0c82019c76781bb0cb2207c011802e8017001c001800b074a0f3a005c37500160f0c2cd859f0b2e177c16183d5001b00bc257812d001a3d92005c0f50a9201841d183c501d5001e0018375026601441d280070056459408e8053094e13743418675004a002c8ab84270082066408f8267051609f2005c4a70cb204748b2802b026602340728375028e002c00d8041048d006e07985ef00760b4c00a8bb91a3e28ca003c00300a20e941d18133011a0dd400d801f00821a2c32c83750bbe01441d283a3026600dc072802123d6024c00382471aaa43bc40f8745005e0254011c13f05a6019200fc051074604cc07a837500c6109c020802123d6091c02a859903a9006e2ef8051026603d403882510036060c08391570332107c0d281af013a01b434b401b8bbe00ec01082b08013003c0cd800306ea1a54344868f00f216d42d785a90012129c2ef801f04a2018c8778025048a006c0c4827100be01f2004c68f0d1202341fd83f7078a008c00480e700f60d0c87784dd1d9e02aa011c37500061a5401c400380f20dd4001400781ea01c4352840d0031000e10886950b6a16bc2d4802307ee0ff40038053004a091c0148002800f16d42d485af25ca032c00385df00460ff41fb86890d2a00a4023807300d2455c0b580d90105001e1228007048d008e01180310801017e1038558807b017c1374003807a000a01ac03500050036006800280ff01fc08040958182000a049c1910005023e090800281130eac001408585ce000a041c1a9000501e6198800280ef01fc12d407383d2000a036c07f213501a6362800280bf48ec001405b9e12000a02cc6f90005015603f842480a701fc881404b8bd2000a023c095000501166bb8002808701fc313403f80a6000a01dc0890005006603f84e6802b112c00140119d06177a007c003001e066c0088126801f000c0cd8011001e0054072844b17b900560018011188e4124598400f833600440928003011a0394225833100322f740078aa300023a0c00d8b6d0296091c1a08af6801f2f6c00785b515ee05bc1ea833317aa005427982eb02c61abc32687ee8033000c072844b17ba000c2ef808d0896006405a8cef088a1ccc2f88617100e32cc32c803b1546000435185d5000e2f54123873b09c900ee10c80291929006600185df017e2ab200ac00320922bdc5ce8bdb02de2f5493c83332329003e03180b0800f03d401d4005864e12f43b84003811e0014001882f0269000e04683750006001c00c4003800a04d40018e850ff61bec2e7803f002a016c32289f51ae619440238005026a10fc46d8969001d00fe01f8173000a) (q (ReplayFast.packedGroup 3 0x2ec00389be800326fc000800797a2012c0468bda800326fc003808d17aa2f6c04d8f1322c20fb45b6863302de3a0c00080091545001e0038683098d001e26381050d1e0842002c015000602ec002800701ca277c1a9808d06d9001e05d80af01ee03944ef8353000e0dac00582a3052e27742ef83292326146c04387730c8e19643fe89a310aa1afc2bb8149022e17c412389850462000418380748017001c05d89ad00160bac046898513ba00040fb85d513ad002e05d80e513be0d4c4d68ac10ee61ff416c8323000e003405d80af0baa182c00085df130a078c04384f7134619640d54007817603944ef8353015e) (ReplayFast.packedGroup 1 0xa000c00a8079015e02ec4df80010bbe001c072808d17ba2f6c0c6804517aa2bdc2628f13173a25a45b64007815e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30817 : (runProg 6 (evenMask 217) (s30817,get4 s30817 0) p30817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 23] [12] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 58] [60] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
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
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h67 h72 h76 h80 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30817 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,Z7723,(R u1 Z4 1)⟩,⟨Z1146,(R Z5200 u103 103),Z1146,Z1146⟩,⟨(R (R Z1866 u104 104) u108 108),Z5774,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2802,Z6692,Z2802,Z2802⟩⟩,⟨⟨(R Z325 u3 3),(R Z4753 u72 72),(R Z325 u3 3),(R Z325 u3 3)⟩,⟨Z1350,Z5335,Z1350,Z1350⟩,⟨(R Z2184 u108 108),Z6020,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3051,Z6876,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u16 16),(R Z4828 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),Z5471,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2359 109),Z6252,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3353,Z7204,Z3353,Z3353⟩⟩,⟨⟨Z998,Z5078,Z998,Z998⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5620,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R Z6472 u24 24),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3632,(R Z7507 u24 24),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z115 65) 67),(R Z4029 u72 72),(R Z7818 u108 108),(R u67 (R u65 Z115 65) 67)⟩,⟨Z1181,Z5230,Z1181,Z1181⟩,⟨Z1960,(R Z5821 u103 103),Z1960,Z1960⟩,⟨(R u49 Z2901 49),Z6754,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z484,(R Z4771 u72 72),Z484,Z484⟩,⟨Z1376,Z5364,Z1376,Z1376⟩,⟨(R Z2236 u108 108),Z6068,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6955,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4848 u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1499 93),(R Z5513 u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2397 45),Z6352,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3452,(R Z7274 u108 108),Z3452,Z3452⟩⟩,⟨⟨Z1025,Z5105,Z1025,Z1025⟩,⟨Z1736,Z5658,Z1736,Z1736⟩,⟨Z2626,Z6512,Z2626,Z2626⟩,⟨Z3719,(R Z7547 u108 108),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u67 Z177 67),Z4349,(R u67 Z177 67),(R u67 Z177 67)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5261,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u40 Z2034 40),Z5902,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u124 Z2976 124),Z6807,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z538 u3 3),(R Z4790 u72 72),(R Z538 u3 3),(R Z538 u3 3)⟩,⟨Z1409,Z5389,Z1409,Z1409⟩,⟨(R u45 Z2301 45),Z6136,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3237,Z7057,Z3237,Z3237⟩⟩,⟨⟨Z908,(R (R Z4868 u72 72) u103 103),Z908,Z908⟩,⟨(R u93 Z1532 93),Z5550,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2508 113),Z6396,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7328,Z3498,Z3498⟩⟩,⟨⟨Z1041,Z5141,Z1041,Z1041⟩,⟨(R Z1791 u3 3),Z5697,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u113 Z2719 113),(R Z6574 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3771,Z7592,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z272,Z4583,Z272,Z272⟩,⟨Z1323,(R Z5290 u103 103),Z1323,Z1323⟩,⟨(R u109 Z2115 109),(R Z5981 u24 24),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3017,Z6837,Z3017,Z3017⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4808 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1440,Z5429,Z1440,Z1440⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R (R Z7111 u24 24) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z962 u3 3),(R Z4893 u72 72),(R Z962 u3 3),(R Z962 u3 3)⟩,⟨(R u93 Z1580 93),Z5586,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2549 113),Z6434,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3566,Z7366,Z3566,Z3566⟩⟩,⟨⟨(R Z1121 u24 24),Z5173,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1828,Z5737,Z1828,Z1828⟩,⟨Z2779,(R Z6640 u108 108),Z2779,Z2779⟩,⟨Z3850,(R (R Z7669 u24 24) u108 108),Z3850,Z3850⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3886,(R Z7748 u108 108),(R u1 Z16 1)⟩,⟨Z1161,Z5208,Z1161,Z1161⟩,⟨(R (R Z1870 u104 104) u108 108),Z5788,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6719 u24 24),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4757 u72 72),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1356,(R Z5344 u103 103),Z1356,Z1356⟩,⟨(R Z2188 u108 108),Z6032,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u128 (R u124 Z3083 124) 128),(R Z6920 u24 24),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4832 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),(R Z5481 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2363 109),(R Z6266 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3373,Z7209,Z3373,Z3373⟩⟩,⟨⟨Z1005,Z5082,Z1005,Z1005⟩,⟨(R u128 Z1650 128),(R Z5630 u103 103),(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2590 49),(R Z6478 u24 24),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3641,Z7513,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R Z4047 u72 72),Z7844,(R u67 (R u65 Z125 65) 67)⟩,⟨Z1187,Z5236,Z1187,Z1187⟩,⟨(R Z1971 u104 104),(R Z5827 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u113 Z2928 113),(R Z6767 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z508 u73 73) u76 76),(R Z4775 u72 72),(R (R Z508 u73 73) u76 76),(R (R Z508 u73 73) u76 76)⟩,⟨Z1382,Z5373,Z1382,Z1382⟩,⟨(R Z2240 u108 108),Z6080,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3179 u64 64),(R (R Z6975 u24 24) u108 108),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4852 u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2420 109),Z6360,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3458,Z7309,Z3458,Z3458⟩⟩,⟨⟨Z1029,Z5113,Z1029,Z1029⟩,⟨Z1755,Z5670,Z1755,Z1755⟩,⟨(R u124 Z2662 124),Z6524,(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3735,Z7558,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z249,Z4467,Z249,Z249⟩,⟨Z1254,Z5271,Z1254,Z1254⟩,⟨(R u40 Z2039 40),Z5938,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u124 Z2985 124),(R Z6818 u24 24),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u67 Z558 67),(R Z4794 u72 72),(R u67 Z558 67),(R u67 Z558 67)⟩,⟨Z1413,(R Z5395 u103 103),Z1413,Z1413⟩,⟨(R u45 Z2312 45),Z6152,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3246 128),Z7082,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z927,(R Z4874 u72 72),Z927,Z927⟩,⟨(R u93 Z1536 93),(R Z5559 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6404 u24 24),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3506,(R Z7337 u24 24),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z1057 29),(R Z5149 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u67 Z1811 67),Z5708,(R u67 Z1811 67),(R u67 Z1811 67)⟩,⟨(R u56 Z2736 56),Z6582,(R u56 Z2736 56),(R u56 Z2736 56)⟩,⟨Z3794,(R Z7614 u108 108),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z4599,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨Z1330,Z5297,Z1330,Z1330⟩,⟨Z2150,Z5988,Z2150,Z2150⟩,⟨(R u124 Z3026 124),Z6843,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4814 u72 72),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u124 Z1446 124),Z5441,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2329,Z6214,Z2329,Z2329⟩,⟨Z3321,(R Z7138 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u67 Z970 67),Z5057,(R u67 Z970 67),(R u67 Z970 67)⟩,⟨(R u93 Z1590 93),Z5593,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2553 113),Z6444,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3585,Z7390,Z3585,Z3585⟩⟩,⟨⟨Z1128,Z5181,Z1128,Z1128⟩,⟨Z1832,Z5746,Z1832,Z1832⟩,⟨(R Z2783 u120 120),Z6654,(R Z2783 u120 120),(R Z2783 u120 120)⟩,⟨Z3861,(R Z7678 u24 24),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4003 u72 72),Z7760,(R u1 Z38 1)⟩,⟨(R Z1170 u24 24),Z5215,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1924,(R Z5794 u103 103),Z1924,Z1924⟩,⟨(R (R Z2838 u103 103) u120 120),Z6735,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4761 u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1360,Z5351,Z1360,Z1360⟩,⟨Z2199,Z6040,Z2199,Z2199⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6930,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4838 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),(R Z5487 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2383 45),Z6274,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3385,(R (R Z7231 u24 24) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z1015 u24 24),Z5090,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5638,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),(R Z6486 u24 24),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3647,(R Z7524 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),Z4211,(R u67 (R u65 Z129 65) 67),(R u67 (R u65 Z129 65) 67)⟩,⟨Z1198,Z5248,Z1198,Z1198⟩,⟨Z1975,Z5842,Z1975,Z1975⟩,⟨Z2942,Z6773,Z2942,Z2942⟩⟩,⟨⟨(R u12 Z515 12),(R Z4779 u72 72),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1395,Z5377,Z1395,Z1395⟩,⟨(R u12 Z2249 12),Z6092,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3183,(R Z6994 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1508 29),(R Z5534 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6374 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3464,Z7314,Z3464,Z3464⟩⟩,⟨⟨Z1033,Z5126,Z1033,Z1033⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5680 u103 103),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u124 Z2669 124),(R Z6542 u108 108),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3758,(R Z7572 u24 24),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z259,Z4519,Z259,Z259⟩,⟨(R u93 Z1293 93),(R Z5277 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5958,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨Z2989,(R Z6824 u24 24),Z2989,Z2989⟩⟩,⟨⟨(R u12 Z569 12),(R Z4800 u72 72),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1418,Z5403,Z1418,Z1418⟩,⟨(R u109 Z2316 109),Z6180,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7088 u108 108),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z4878 u72 72) u103 103),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u29 Z1556 29),(R Z5565 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2525 49),Z6414,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3528,Z7344,Z3528,Z3528⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5157 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5717 u103 103),Z1820,Z1820⟩,⟨(R u56 Z2749 56),Z6592,(R u56 Z2749 56),(R u56 Z2749 56)⟩,⟨Z3823,(R Z7637 u24 24),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z308,(R Z4627 u103 103),Z308,Z308⟩,⟨Z1341,Z5305,Z1341,Z1341⟩,⟨Z2158,(R Z6002 u108 108),Z2158,Z2158⟩,⟨(R u124 Z3031 124),Z6852,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4818 u72 72) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u124 Z1457 124),Z5448,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u45 Z2334 45),Z6228,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3328,Z7165,Z3328,Z3328⟩⟩,⟨⟨Z980,Z5061,Z980,Z980⟩,⟨(R u93 Z1594 93),Z5607,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2557 113),(R Z6452 u24 24),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R Z7494 u108 108),Z3613,Z3613⟩⟩,⟨⟨Z1136,Z5192,Z1136,Z1136⟩,⟨(R u40 Z1836 40),Z5759,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2787,Z6666,Z2787,Z2787⟩,⟨Z3874,Z7699,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4017 u72 72) u103 103),(R Z7778 u108 108),(R u1 Z42 1)⟩,⟨Z1175,Z5221,Z1175,Z1175⟩,⟨(R u40 Z1940 40),Z5806,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u56 (R u40 Z2846 40) 56),Z6744,(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩,⟨⟨(R u12 Z471 12),(R Z4767 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1369,(R Z5355 u103 103),Z1369,Z1369⟩,⟨Z2229,(R Z6056 u24 24),Z2229,Z2229⟩,⟨Z3105,Z6949,Z3105,Z3105⟩⟩,⟨⟨Z776,(R Z4842 u72 72),Z776,Z776⟩,⟨(R u93 Z1495 93),Z5497,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2393 45),Z6284,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3427,Z7244,Z3427,Z3427⟩⟩,⟨⟨Z1019,Z5097,Z1019,Z1019⟩,⟨Z1730,Z5653,Z1730,Z1730⟩,⟨(R u113 Z2614 113),Z6500,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,Z7534,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4275,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1229,Z5257,Z1229,Z1229⟩,⟨(R u40 Z1987 40),Z5855,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R Z2967 u60 60),(R Z6799 u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z524,(R Z4786 u72 72),Z524,Z524⟩,⟨Z1403,Z5383,Z1403,Z1403⟩,⟨(R u12 Z2260 12),(R Z6122 u24 24),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3232 u64 64),Z7029,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z894,(R Z4862 u72 72),Z894,Z894⟩,⟨(R u93 Z1528 93),Z5542,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2502 49),Z6382,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3491,(R Z7320 u24 24),Z3491,Z3491⟩⟩,⟨⟨Z1037,Z5133,Z1037,Z1037⟩,⟨Z1786,(R Z5686 u103 103),Z1786,Z1786⟩,⟨(R u49 Z2682 49),Z6550,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3763,(R Z7581 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z265,Z4547,Z265,Z265⟩,⟨Z1316,Z5284,Z1316,Z1316⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5974,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨Z2999,(R Z6832 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z579 12),(R Z4804 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u12 Z1425 12),Z5417,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2320 109),(R Z6186 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7095 u24 24),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z954,(R Z4887 u72 72),Z954,Z954⟩,⟨(R u29 Z1566 29),Z5575,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2529 49),Z6426,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3538,Z7351,Z3538,Z3538⟩⟩,⟨⟨(R Z1116 u24 24),(R Z5166 u103 103),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u40 Z1824 40),(R Z5727 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2769,(R Z6632 u108 108),Z2769,Z2769⟩,⟨Z3843,(R (R Z7653 u24 24) u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z320,Z4671,Z320,Z320⟩,⟨Z1345,(R Z5319 u103 103),Z1345,Z1345⟩,⟨Z2171,Z6010,Z2171,Z2171⟩,⟨(R u124 Z3035 124),(R Z6866 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z671,(R Z4824 u72 72),Z671,Z671⟩,⟨(R u29 Z1472 29),Z5459,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2338 45),Z6244,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3337,(R Z7181 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z991,Z5068,Z991,Z991⟩,⟨(R (R Z1628 u24 24) u64 64),Z5611,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2576 49),(R Z6460 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3617,(R Z7502 u24 24),Z3617,Z3617⟩⟩,⟨⟨Z1142,Z5196,Z1142,Z1142⟩,⟨Z1848,(R Z5763 u103 103),Z1848,Z1848⟩,⟨(R u56 Z2794 56),Z6678,(R u56 Z2794 56),(R u56 Z2794 56)⟩,⟨Z3878,(R Z7714 u108 108),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7725,(R u1 Z7 1)⟩,⟨Z1147,Z5202,Z1147,Z1147⟩,⟨(R Z1867 u104 104),Z5777,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2807,Z6694,Z2807,Z2807⟩⟩,⟨⟨(R u67 Z343 67),(R Z4754 u72 72),(R u67 Z343 67),(R u67 Z343 67)⟩,⟨Z1353,Z5340,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z6022,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6889 u24 24),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z696,(R Z4829 u72 72),Z696,Z696⟩,⟨(R u93 Z1484 93),Z5472,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2360 109),Z6256,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,Z7205,Z3357,Z3357⟩⟩,⟨⟨Z999,Z5079,Z999,Z999⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5625 u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2587 49),(R Z6473 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3633,(R Z7508 u24 24),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z116 65) 67),(R Z4031 u72 72),(R Z7821 u108 108),(R u67 (R u65 Z116 65) 67)⟩,⟨Z1183,Z5233,Z1183,Z1183⟩,⟨Z1967,(R Z5822 u103 103),Z1967,Z1967⟩,⟨(R u49 Z2908 49),(R Z6757 u108 108),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z504,(R Z4772 u72 72),Z504,Z504⟩,⟨Z1378,(R Z5365 u103 103),Z1378,Z1378⟩,⟨(R Z2237 u108 108),(R Z6074 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6959 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4849 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1501 29),Z5516,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),(R Z6354 u24 24),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3454,Z7285,Z3454,Z3454⟩⟩,⟨⟨Z1026,(R Z5107 u103 103),Z1026,Z1026⟩,⟨Z1749,Z5662,Z1749,Z1749⟩,⟨Z2628,Z6514,Z2628,Z2628⟩,⟨Z3722,(R Z7548 u108 108),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4351,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5267,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5906 u24 24),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z2978,(R Z6811 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z4791 u72 72) u103 103),(R u67 Z555 67),(R u67 Z555 67)⟩,⟨Z1410,(R Z5390 u103 103),Z1410,Z1410⟩,⟨(R u45 Z2302 45),(R Z6144 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u128 Z3242 128),Z7059,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z920,(R Z4869 u72 72),Z920,Z920⟩,⟨(R u93 Z1533 93),(R Z5551 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2511 113),(R Z6401 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3500,(R Z7332 u24 24),Z3500,Z3500⟩⟩,⟨⟨Z1042,Z5143,Z1042,Z1042⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R u113 Z2720 113),(R Z6576 u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3773,(R Z7598 u108 108),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z293,Z4587,Z293,Z293⟩,⟨Z1327,(R Z5291 u103 103),Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5982 u24 24),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3018,Z6839,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4811 u72 72),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1441,Z5433,Z1441,Z1441⟩,⟨(R u109 Z2325 109),Z6200,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7112 u24 24),Z3318,Z3318⟩⟩,⟨⟨Z967,(R Z4896 u72 72),Z967,Z967⟩,⟨(R u93 Z1581 93),Z5587,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6436,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3572,(R Z7377 u108 108),Z3572,Z3572⟩⟩,⟨⟨Z1124,Z5176,Z1124,Z1124⟩,⟨(R u40 Z1829 40),Z5738,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2780,(R Z6644 u108 108),Z2780,Z2780⟩,⟨Z3854,(R (R Z7671 u24 24) u108 108),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z3979 u72 72),(R Z7749 u108 108),(R (R u1 Z18 1) u3 3)⟩,⟨Z1165,Z5210,Z1165,Z1165⟩,⟨(R u45 Z1873 45),(R Z5789 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2835 u120 120),(R Z6724 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4758 u72 72),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1357,Z5346,Z1357,Z1357⟩,⟨Z2189,Z6034,Z2189,Z2189⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6921,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z722,(R Z4833 u72 72),Z722,Z722⟩,⟨(R u93 Z1488 93),(R Z5482 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2364 109),(R Z6268 u108 108),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3375,Z7210,Z3375,Z3375⟩⟩,⟨⟨Z1009,Z5083,Z1009,Z1009⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5631 u103 103),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2591 49),(R Z6480 u24 24),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3642,(R Z7515 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z126 65) 67),Z4147,Z7846,(R u67 (R u65 Z126 65) 67)⟩,⟨Z1195,Z5242,Z1195,Z1195⟩,⟨(R Z1972 u104 104),(R Z5830 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2933 113),Z6768,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R (R Z4776 u72 72) u103 103),(R (R (R Z509 u66 66) u73 73) u76 76),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z1383,(R Z5374 u103 103),Z1383,Z1383⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R Z3180 u64 64),(R Z6976 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4853 u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6364,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,Z7310,Z3460,Z3460⟩⟩,⟨⟨Z1030,Z5114,Z1030,Z1030⟩,⟨(R Z1759 u97 97),Z5671,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u124 Z2663 124),Z6528,(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3737,Z7559,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z250,Z4471,Z250,Z250⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 (R u40 Z2040 40) 56),Z5942,(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u124 Z2986 124),(R Z6820 u24 24),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R (R Z561 u73 73) u76 76),(R Z4797 u72 72),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,⟨Z1414,(R Z5396 u103 103),Z1414,Z1414⟩,⟨(R u109 Z2313 109),Z6154,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3263,(R Z7083 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),(R Z4875 u72 72),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1553,(R Z5560 u103 103),Z1553,Z1553⟩,⟨Z2522,Z6406,Z2522,Z2522⟩,⟨Z3512,(R Z7338 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z1065,Z5152,Z1065,Z1065⟩,⟨(R (R Z1812 u97 97) u103 103),(R Z5709 u103 103),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨Z2743,Z6584,Z2743,Z2743⟩,⟨Z3797,Z7625,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4619,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1333,Z5298,Z1333,Z1333⟩,⟨Z2151,Z5992,Z2151,Z2151⟩,⟨(R u124 Z3028 124),(R Z6849 u108 108),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z618,(R Z4815 u72 72),Z618,Z618⟩,⟨(R u124 Z1448 124),Z5442,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2330 45),Z6216,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨Z971,Z5058,Z971,Z971⟩,⟨(R u93 Z1591 93),Z5597,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2554 113),(R Z6449 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z7489 u24 24),Z3589,Z3589⟩⟩,⟨⟨Z1133,Z5182,Z1133,Z1133⟩,⟨Z1833,(R Z5753 u103 103),Z1833,Z1833⟩,⟨(R Z2784 u120 120),Z6656,(R Z2784 u120 120),(R Z2784 u120 120)⟩,⟨Z3866,(R Z7680 u24 24),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4007 u72 72),Z7761,(R u1 Z39 1)⟩,⟨(R Z1171 u24 24),Z5216,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1931,(R Z5795 u103 103),Z1931,Z1931⟩,⟨(R Z2839 u103 103),(R Z6736 u24 24),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z459,(R Z4762 u72 72),Z459,Z459⟩,⟨Z1364,Z5352,Z1364,Z1364⟩,⟨Z2209,Z6046,Z2209,Z2209⟩,⟨(R u124 Z3093 124),Z6946,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4839 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),Z5489,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2384 45),Z6276,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3393,(R Z7233 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z1016,Z5091,Z1016,Z1016⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5642,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6487 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3649,Z7526,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R Z4223 u103 103),(R u67 (R u65 Z130 65) 67),(R u67 (R u65 Z130 65) 67)⟩,⟨Z1199,(R Z5250 u103 103),Z1199,Z1199⟩,⟨(R Z1976 u104 104),Z5845,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2946,Z6793,Z2946,Z2946⟩⟩,⟨⟨(R u12 Z518 12),(R Z4782 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1396,Z5380,Z1396,Z1396⟩,⟨(R u12 Z2251 12),Z6106,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 Z3195 128),(R Z7002 u108 108),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4859 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1509 29),Z5535,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z6376 u108 108),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3465,Z7315,Z3465,Z3465⟩⟩,⟨⟨Z1034,Z5128,Z1034,Z1034⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z5681 u103 103),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2670,(R Z6544 u108 108),Z2670,Z2670⟩,⟨Z3759,(R Z7574 u24 24),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z261,(R Z4523 u103 103),Z261,Z261⟩,⟨(R (R Z1304 u73 73) u81 81),Z5279,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5960,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z2990,(R Z6825 u24 24),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z573 12),(R Z4801 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),Z5407,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2317 109),Z6182,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7089,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),(R (R Z4881 u72 72) u103 103),(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u29 Z1557 29),Z5567,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2526 49),Z6416,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3531,(R Z7346 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5159,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨(R u56 Z2750 56),Z6594,(R u56 Z2750 56),(R u56 Z2750 56)⟩,⟨Z3827,(R Z7638 u24 24),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z309,(R Z4631 u103 103),Z309,Z309⟩,⟨Z1342,Z5306,Z1342,Z1342⟩,⟨Z2159,(R Z6004 u108 108),Z2159,Z2159⟩,⟨(R u124 Z3032 124),(R Z6863 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4819 u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R Z1460 u76 76),Z5449,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u45 Z2335 45),Z6238,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3331,Z7174,Z3331,Z3331⟩⟩,⟨⟨(R u67 Z981 67),Z5063,(R u67 Z981 67),(R u67 Z981 67)⟩,⟨(R u93 Z1595 93),Z5608,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2558 113),(R Z6454 u24 24),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,Z7495,Z3614,Z3614⟩⟩,⟨⟨Z1137,Z5193,Z1137,Z1137⟩,⟨(R u40 Z1837 40),Z5760,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u56 Z2789 56),Z6668,(R u56 Z2789 56),(R u56 Z2789 56)⟩,⟨Z3875,Z7701,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4019 u72 72) u103 103),(R Z7779 u108 108),(R u1 Z43 1)⟩,⟨Z1178,Z5225,Z1178,Z1178⟩,⟨Z1943,Z5810,Z1943,Z1943⟩,⟨(R u56 (R u40 Z2852 40) 56),Z6748,(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4768 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1370,Z5358,Z1370,Z1370⟩,⟨Z2230,Z6058,Z2230,Z2230⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6950,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4843 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1496 93),Z5498,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6286,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3432,(R Z7250 u108 108),Z3432,Z3432⟩⟩,⟨⟨Z1020,Z5100,Z1020,Z1020⟩,⟨Z1733,Z5654,Z1733,Z1733⟩,⟨(R u113 Z2615 113),(R Z6506 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3708,Z7535,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4277,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1232,Z5258,Z1232,Z1232⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨(R Z2968 u60 60),Z6800,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z525,(R Z4787 u72 72),Z525,Z525⟩,⟨Z1406,Z5384,Z1406,Z1406⟩,⟨(R Z2263 u60 60),(R Z6124 u24 24),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z3233 u64 64),(R Z7041 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z905,(R Z4863 u72 72),Z905,Z905⟩,⟨(R u93 Z1529 93),(R Z5543 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2505 49),Z6388,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,Z7321,Z3493,Z3493⟩⟩,⟨⟨Z1038,Z5136,Z1038,Z1038⟩,⟨(R Z1787 u3 3),Z5688,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,Z7582,Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z267,Z4551,Z267,Z267⟩,⟨Z1318,(R Z5285 u103 103),Z1318,Z1318⟩,⟨(R u40 Z2052 40),Z5976,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3011,Z6833,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4805 u72 72) u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u12 Z1427 12),Z5419,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2321 109),(R Z6187 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 Z3306 128),Z7101,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R Z957 u3 3),(R Z4888 u72 72),(R Z957 u3 3),(R Z957 u3 3)⟩,⟨(R u29 Z1567 29),Z5576,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2530 49),Z6428,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3540,Z7356,Z3540,Z3540⟩⟩,⟨⟨(R Z1117 u24 24),(R Z5167 u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1825 40),(R Z5730 u103 103),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2770,(R Z6634 u108 108),Z2770,Z2770⟩,⟨Z3847,(R Z7658 u24 24),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4691,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1347,Z5322,Z1347,Z1347⟩,⟨Z2180,Z6012,Z2180,Z2180⟩,⟨Z3037,Z6869,Z3037,Z3037⟩⟩,⟨⟨(R Z692 u16 16),(R Z4825 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1473 29),Z5464,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2339 45),(R Z6246 u24 24),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3339,Z7182,Z3339,Z3339⟩⟩,⟨⟨Z992,Z5071,Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),Z5612,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),(R (R Z6466 u24 24) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3618,(R Z7503 u24 24),Z3618,Z3618⟩⟩,⟨⟨Z1143,Z5197,Z1143,Z1143⟩,⟨Z1854,(R Z5766 u103 103),Z1854,Z1854⟩,⟨(R u56 Z2795 56),Z6680,(R u56 Z2795 56),(R u56 Z2795 56)⟩,⟨Z3879,(R Z7716 u108 108),Z3879,Z3879⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3884,(R Z7734 u108 108),(R u1 Z12 1)⟩,⟨Z1148,Z5203,Z1148,Z1148⟩,⟨(R Z1868 u108 108),Z5781,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2828,Z6696,Z2828,Z2828⟩⟩,⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z4755 u72 72),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨Z1354,Z5341,Z1354,Z1354⟩,⟨(R Z2186 u108 108),Z6024,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3080 124),Z6903,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4830 u72 72) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1485 93),(R Z5473 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2361 109),Z6258,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,Z7206,Z3359,Z3359⟩⟩,⟨⟨Z1003,(R Z5080 u103 103),Z1003,Z1003⟩,⟨(R u128 (R u80 Z1648 80) 128),(R Z5626 u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u49 Z2588 49),(R Z6474 u24 24),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3635,(R Z7509 u24 24),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z117 65) 67),(R Z4043 u72 72),(R Z7825 u108 108),(R u67 (R u65 Z117 65) 67)⟩,⟨Z1184,Z5234,Z1184,Z1184⟩,⟨Z1968,(R Z5823 u103 103),Z1968,Z1968⟩,⟨(R u113 Z2921 113),Z6758,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R Z4773 u72 72),(R (R (R Z506 u66 66) u73 73) u76 76),(R (R (R Z506 u66 66) u73 73) u76 76)⟩,⟨Z1380,Z5368,Z1380,Z1380⟩,⟨(R Z2238 u108 108),(R Z6076 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6971 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4850 u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1502 29),Z5522,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),(R Z6356 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3455,Z7307,Z3455,Z3455⟩⟩,⟨⟨Z1027,Z5109,Z1027,Z1027⟩,⟨Z1750,(R Z5664 u103 103),Z1750,Z1750⟩,⟨(R u56 Z2647 56),Z6516,(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3729,(R Z7549 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4427,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5268,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u40 Z2037 40),Z5910,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2979,Z6812,Z2979,Z2979⟩⟩,⟨⟨(R u67 Z556 67),(R Z4792 u72 72),(R u67 Z556 67),(R u67 Z556 67)⟩,⟨Z1411,(R Z5391 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2304 45),Z6148,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u128 Z3243 128),(R Z7061 u108 108),(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩,⟨⟨Z922,(R Z4870 u72 72),Z922,Z922⟩,⟨(R u93 Z1534 93),Z5553,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2512 113),(R Z6402 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3501,(R Z7334 u24 24),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z1044 29),Z5146,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u67 Z1800 67),Z5701,(R u67 Z1800 67),(R u67 Z1800 67)⟩,⟨Z2731,Z6578,Z2731,Z2731⟩,⟨Z3774,Z7599,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R Z4589 u103 103),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨Z1328,Z5293,Z1328,Z1328⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z5984 u24 24),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3019,(R Z6841 u108 108),Z3019,Z3019⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4812 u72 72),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u124 Z1443 124),(R Z5435 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2326 109),(R Z6208 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R Z7114 u24 24),Z3319,Z3319⟩⟩,⟨⟨(R u67 Z968 67),(R Z4897 u72 72),(R u67 Z968 67),(R u67 Z968 67)⟩,⟨(R u93 Z1582 93),Z5588,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2551 113),Z6440,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3574,(R Z7379 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z1125,Z5177,Z1125,Z1125⟩,⟨(R u40 Z1830 40),Z5741,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R Z2781 u120 120),(R Z6646 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,⟨Z3855,(R Z7673 u24 24),Z3855,Z3855⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3983 u72 72),(R Z7751 u108 108),(R u1 Z36 1)⟩,⟨Z1167,Z5212,Z1167,Z1167⟩,⟨(R u109 Z1905 109),(R Z5790 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6725,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4759 u72 72),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1358,Z5347,Z1358,Z1358⟩,⟨Z2197,Z6036,Z2197,Z2197⟩,⟨(R u124 Z3087 124),Z6923,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z724,(R Z4836 u72 72),Z724,Z724⟩,⟨(R u93 Z1489 93),(R Z5483 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2365 109),Z6270,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3380,(R Z7215 u24 24),Z3380,Z3380⟩⟩,⟨⟨(R Z1010 u24 24),Z5086,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5633,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2602 113),(R Z6484 u24 24),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3644,Z7516,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z127 65) 67),(R Z4159 u103 103),(R u67 (R u65 Z127 65) 67),(R u67 (R u65 Z127 65) 67)⟩,⟨Z1196,Z5246,Z1196,Z1196⟩,⟨(R Z1973 u104 104),(R Z5831 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2934 113),Z6769,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R Z4777 u72 72),Z512,Z512⟩,⟨Z1386,Z5375,Z1386,Z1386⟩,⟨Z2243,Z6084,Z2243,Z2243⟩,⟨(R Z3181 u64 64),(R Z6977 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4854 u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1506 29),Z5530,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2424 109),Z6366,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3462,Z7311,Z3462,Z3462⟩⟩,⟨⟨Z1031,(R Z5119 u103 103),Z1031,Z1031⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z5672 u103 103),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨Z2664,Z6534,Z2664,Z2664⟩,⟨Z3741,(R Z7567 u24 24),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z256,Z4511,Z256,Z256⟩,⟨(R u93 Z1281 93),Z5275,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u56 (R u40 Z2042 40) 56),Z5946,(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u124 Z2987 124),(R (R Z6822 u24 24) u108 108),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4798 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1415,Z5397,Z1415,Z1415⟩,⟨(R u109 Z2314 109),Z6156,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7084,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4876 u72 72) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u29 Z1554 29),(R Z5561 u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2523 49),Z6408,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3524,(R Z7339 u24 24),Z3524,Z3524⟩⟩,⟨⟨(R u93 Z1070 93),Z5155,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨(R u56 Z2745 56),Z6586,(R u56 Z2745 56),(R u56 Z2745 56)⟩,⟨Z3799,(R Z7634 u24 24),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z300,(R Z4623 u103 103),Z300,Z300⟩,⟨Z1335,Z5301,Z1335,Z1335⟩,⟨Z2152,Z5994,Z2152,Z2152⟩,⟨(R u124 Z3029 124),Z6850,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4816 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u124 Z1452 124),Z5444,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2332 45),Z6220,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3326,(R Z7154 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u67 Z972 67),Z5059,(R u67 Z972 67),(R u67 Z972 67)⟩,⟨(R u93 Z1592 93),(R Z5600 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2555 113),(R Z6450 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z7490,Z3591,Z3591⟩⟩,⟨⟨Z1134,Z5185,Z1134,Z1134⟩,⟨Z1834,Z5754,Z1834,Z1834⟩,⟨Z2785,Z6660,Z2785,Z2785⟩,⟨Z3868,(R Z7690 u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4011 u72 72),(R Z7776 u108 108),(R u1 Z40 1)⟩,⟨(R Z1172 u24 24),Z5217,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u40 Z1936 40),Z5797,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u56 Z2841 56),Z6737,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4763 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1367,Z5353,Z1367,Z1367⟩,⟨Z2211,Z6048,Z2211,Z2211⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z6947 u24 24),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4840 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z5493,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z6278,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3395,(R Z7234 u24 24),Z3395,Z3395⟩⟩,⟨⟨Z1017,Z5092,Z1017,Z1017⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5645,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6488 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3651,(R Z7532 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u67 Z139 67),Z4251,(R u67 Z139 67),(R u67 Z139 67)⟩,⟨Z1200,Z5253,Z1200,Z1200⟩,⟨(R u40 Z1983 40),Z5846,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2964,(R Z6794 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u12 Z519 12),(R Z4783 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1400,Z5381,Z1400,Z1400⟩,⟨(R u12 Z2255 12),Z6114,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3209,Z7007,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4860 u72 72) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1510 29),Z5537,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2493 49),Z6378,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3488,Z7317,Z3488,Z3488⟩⟩,⟨⟨Z1035,(R Z5130 u103 103),Z1035,Z1035⟩,⟨Z1765,(R Z5682 u103 103),Z1765,Z1765⟩,⟨(R u124 Z2674 124),Z6546,(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3760,(R Z7576 u24 24),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z262,Z4527,Z262,Z262⟩,⟨Z1307,Z5280,Z1307,Z1307⟩,⟨(R u40 Z2048 40),Z5966,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2992,(R Z6827 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R u12 Z574 12),(R Z4802 u72 72),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1421 12),Z5410,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2318 109),Z6184,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u128 Z3300 128),Z7092,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z936,(R (R Z4882 u72 72) u103 103),Z936,Z936⟩,⟨(R u29 Z1564 29),Z5570,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2527 49),(R Z6422 u108 108),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3533,Z7347,Z3533,Z3533⟩⟩,⟨⟨Z1095,Z5160,Z1095,Z1095⟩,⟨Z1822,(R Z5725 u103 103),Z1822,Z1822⟩,⟨Z2754,Z6596,Z2754,Z2754⟩,⟨Z3829,(R Z7639 u24 24),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z310,(R Z4643 u103 103),Z310,Z310⟩,⟨Z1343,Z5312,Z1343,Z1343⟩,⟨Z2160,Z6006,Z2160,Z2160⟩,⟨(R u124 Z3033 124),(R Z6864 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4820 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1468 29),Z5452,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2336 45),Z6240,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3333,(R Z7176 u24 24),Z3333,Z3333⟩⟩,⟨⟨(R Z984 u81 81),Z5066,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1606,(R Z5609 u103 103),Z1606,Z1606⟩,⟨Z2574,(R Z6456 u24 24),Z2574,Z2574⟩,⟨Z3615,Z7496,Z3615,Z3615⟩⟩,⟨⟨Z1139,Z5194,Z1139,Z1139⟩,⟨Z1838,(R Z5761 u103 103),Z1838,Z1838⟩,⟨(R u56 Z2791 56),Z6674,(R u56 Z2791 56),(R u56 Z2791 56)⟩,⟨Z3876,Z7703,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4023 u72 72),Z7785,(R u1 Z44 1)⟩,⟨Z1179,(R Z5227 u103 103),Z1179,Z1179⟩,⟨Z1956,(R Z5817 u103 103),Z1956,Z1956⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R Z6752 u24 24),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4769 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1374,Z5362,Z1374,Z1374⟩,⟨Z2232,Z6060,Z2232,Z2232⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6952 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4844 u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1497 93),Z5501,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3434,(R Z7258 u108 108),Z3434,Z3434⟩⟩,⟨⟨Z1021,Z5101,Z1021,Z1021⟩,⟨Z1734,(R Z5655 u103 103),Z1734,Z1734⟩,⟨(R u113 Z2616 113),(R Z6508 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3710,Z7537,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4327,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1238,Z5259,Z1238,Z1238⟩,⟨Z1997,Z5862,Z1997,Z1997⟩,⟨(R Z2970 u60 60),Z6801,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z528,(R Z4788 u72 72),Z528,Z528⟩,⟨Z1407,Z5385,Z1407,Z1407⟩,⟨(R u45 Z2297 45),Z6128,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3234 u64 64),Z7054,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z906,(R Z4866 u72 72),Z906,Z906⟩,⟨(R u93 Z1530 93),Z5546,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2506 113),Z6392,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,Z7323,Z3495,Z3495⟩⟩,⟨⟨Z1039,Z5138,Z1039,Z1039⟩,⟨(R Z1788 u3 3),Z5691,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u113 Z2713 113),Z6556,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3765,Z7583,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z269,Z4553,Z269,Z269⟩,⟨Z1321,(R Z5286 u103 103),Z1321,Z1321⟩,⟨(R u45 Z2084 45),Z5978,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3012,Z6834,Z3012,Z3012⟩⟩,⟨⟨(R u12 Z581 12),(R Z4806 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u12 Z1430 12),(R Z5423 u103 103),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2322 109),(R Z6188 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),(R Z7107 u24 24),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R Z959 u3 3),(R Z4889 u72 72),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨(R u29 Z1568 29),Z5579,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6430,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3542,Z7357,Z3542,Z3542⟩⟩,⟨⟨(R Z1118 u24 24),(R Z5170 u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1826,(R Z5731 u103 103),Z1826,Z1826⟩,⟨Z2777,(R Z6636 u108 108),Z2777,Z2777⟩,⟨Z3848,(R (R Z7667 u24 24) u108 108),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R Z322 u3 3),Z4731,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1348,Z5325,Z1348,Z1348⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z3041,Z6870,Z3041,Z3041⟩⟩,⟨⟨(R Z693 u16 16),(R Z4826 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1474 29),(R Z5465 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2356 109),(R Z6248 u24 24),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3351,Z7202,Z3351,Z3351⟩⟩,⟨⟨Z993,Z5072,Z993,Z993⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5615,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2578 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3619,(R (R Z7505 u24 24) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z1144,Z5198,Z1144,Z1144⟩,⟨Z1860,(R Z5767 u103 103),Z1860,Z1860⟩,⟨(R u56 Z2796 56),Z6682,(R u56 Z2796 56),(R u56 Z2796 56)⟩,⟨Z3880,Z7718,Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3885,Z7735,(R u1 Z14 1)⟩,⟨Z1160,Z5207,Z1160,Z1160⟩,⟨(R (R Z1869 u104 104) u108 108),Z5782,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2831,Z6704,Z2831,Z2831⟩⟩,⟨⟨Z354,(R Z4756 u72 72),Z354,Z354⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨(R u124 Z3082 124),Z6918,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u80 Z711 80),(R Z4831 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2362 109),Z6260,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3372,(R Z7208 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z1004,Z5081,Z1004,Z1004⟩,⟨(R u80 Z1649 80),(R Z5627 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2589 49),(R Z6476 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3639,(R Z7510 u24 24),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z118 65) 67),(R Z4045 u72 72),Z7835,(R u67 (R u65 Z118 65) 67)⟩,⟨Z1186,Z5235,Z1186,Z1186⟩,⟨Z1969,(R Z5826 u103 103),Z1969,Z1969⟩,⟨(R u113 Z2927 113),Z6760,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R Z4774 u72 72),(R (R (R Z507 u66 66) u73 73) u76 76),(R (R (R Z507 u66 66) u73 73) u76 76)⟩,⟨Z1381,Z5372,Z1381,Z1381⟩,⟨(R Z2239 u108 108),Z6078,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3158,(R Z6973 u24 24),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4851 u72 72) u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1503 29),Z5525,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),Z6358,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3456,(R Z7308 u24 24),Z3456,Z3456⟩⟩,⟨⟨Z1028,Z5110,Z1028,Z1028⟩,⟨Z1752,Z5667,Z1752,Z1752⟩,⟨(R Z2652 u60 60),Z6520,(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3733,(R Z7550 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z247,(R Z4437 u103 103),Z247,Z247⟩,⟨(R (R Z1253 u72 72) u120 120),(R Z5269 u103 103),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u56 (R u40 Z2038 40) 56),Z5935,(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R u124 Z2984 124),Z6813,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z557,(R Z4793 u72 72),Z557,Z557⟩,⟨Z1412,(R Z5392 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2305 45),Z6150,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u128 Z3245 128),Z7066,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨Z924,(R Z4871 u72 72),Z924,Z924⟩,⟨(R u93 Z1535 93),Z5554,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2515 113),(R Z6403 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R (R Z7336 u24 24) u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u29 Z1051 29),Z5148,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u67 Z1801 67),Z5707,(R u67 Z1801 67),(R u67 Z1801 67)⟩,⟨Z2734,Z6580,Z2734,Z2734⟩,⟨Z3793,(R Z7612 u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4595,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z1329,Z5296,Z1329,Z1329⟩,⟨Z2136,Z5986,Z2136,Z2136⟩,⟨(R Z3023 u60 60),Z6842,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4813 u72 72),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1444,Z5438,Z1444,Z1444⟩,⟨(R u109 Z2328 109),Z6212,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3320,(R Z7116 u24 24),Z3320,Z3320⟩⟩,⟨⟨Z969,(R Z4903 u72 72),Z969,Z969⟩,⟨(R u93 Z1583 93),(R Z5590 u103 103),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),Z6442,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3575,Z7386,Z3575,Z3575⟩⟩,⟨⟨Z1127,Z5178,Z1127,Z1127⟩,⟨(R u40 Z1831 40),Z5745,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2782 u120 120),(R Z6648 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3857,(R Z7674 u24 24),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3987 u72 72),Z7754,(R u1 Z37 1)⟩,⟨(R Z1169 u24 24),(R Z5214 u103 103),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R (R (R Z1920 u69 69) u97 97) u103 103),(R Z5791 u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103),(R (R (R Z1920 u69 69) u97 97) u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6734,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4760 u72 72) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1359,Z5350,Z1359,Z1359⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6925 u108 108),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4837 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1490 93),(R Z5486 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2382,Z6272,Z2382,Z2382⟩,⟨Z3382,(R Z7227 u24 24),Z3382,Z3382⟩⟩,⟨⟨(R Z1014 u24 24),Z5087,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5636,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),(R Z6485 u24 24),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,Z7517,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),Z4187,(R u67 (R u65 Z128 65) 67),(R u67 (R u65 Z128 65) 67)⟩,⟨Z1197,Z5247,Z1197,Z1197⟩,⟨(R Z1974 u104 104),(R Z5837 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2939 113),(R Z6772 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4778 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1394,Z5376,Z1394,Z1394⟩,⟨(R u12 Z2246 12),Z6088,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3182 u64 64),(R Z6978 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4857 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1507 29),Z5531,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,Z6368,Z2435,Z2435⟩,⟨Z3463,(R Z7313 u108 108),Z3463,Z3463⟩⟩,⟨⟨Z1032,Z5122,Z1032,Z1032⟩,⟨(R (R Z1761 u66 66) u97 97),Z5675,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u124 Z2668 124),Z6536,(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3756,(R (R Z7571 u24 24) u108 108),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z258,Z4515,Z258,Z258⟩,⟨(R u93 Z1287 93),Z5276,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5956,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u124 Z2988 124),(R Z6823 u24 24),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4799 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u12 Z1416 12),Z5398,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2315 109),Z6172,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3293 128),Z7086,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z4877 u72 72) u103 103),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u29 Z1555 29),(R Z5564 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2524 49),Z6412,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,(R Z7341 u24 24),Z3527,Z3527⟩⟩,⟨⟨(R u93 Z1077 93),Z5156,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1819 40),Z5716,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u56 Z2748 56),Z6588,(R u56 Z2748 56),(R u56 Z2748 56)⟩,⟨Z3800,(R (R Z7636 u24 24) u108 108),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z302,(R Z4625 u103 103),Z302,Z302⟩,⟨Z1336,Z5302,Z1336,Z1336⟩,⟨Z2156,Z5996,Z2156,Z2156⟩,⟨(R u124 Z3030 124),Z6851,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4817 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u124 Z1454 124),(R Z5446 u103 103),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2333 45),Z6224,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3327,(R Z7156 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u67 Z979 67),Z5060,(R u67 Z979 67),(R u67 Z979 67)⟩,⟨(R u93 Z1593 93),Z5603,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2556 113),(R Z6451 u24 24),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3596,Z7492,Z3596,Z3596⟩⟩,⟨⟨Z1135,Z5186,Z1135,Z1135⟩,⟨(R u40 Z1835 40),Z5756,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2786 u120 120),Z6664,(R Z2786 u120 120),(R Z2786 u120 120)⟩,⟨Z3873,(R Z7698 u108 108),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4013 u72 72),(R Z7777 u108 108),(R u1 Z41 1)⟩,⟨(R Z1173 u24 24),Z5220,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u40 Z1937 40),Z5802,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u56 (R u40 Z2843 40) 56),Z6742,(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩,⟨⟨(R u12 Z470 12),(R Z4766 u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1368,Z5354,Z1368,Z1368⟩,⟨Z2212,(R Z6054 u24 24),Z2212,Z2212⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6948,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4841 u72 72) u103 103),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1494 93),Z5494,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2386 45),Z6280,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3412,(R Z7241 u108 108),Z3412,Z3412⟩⟩,⟨⟨Z1018,(R Z5094 u103 103),Z1018,Z1018⟩,⟨Z1712,Z5646,Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z6496,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3689,Z7533,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z141,Z4265,Z141,Z141⟩,⟨Z1228,Z5256,Z1228,Z1228⟩,⟨(R u40 Z1984 40),Z5852,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2965,Z6795,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z522 12),(R Z4785 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1402,(R Z5382 u103 103),Z1402,Z1402⟩,⟨(R u12 Z2257 12),Z6120,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3211,(R Z7020 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z883,(R Z4861 u72 72),Z883,Z883⟩,⟨(R u93 Z1527 93),Z5540,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2497 49),Z6380,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3489,Z7318,Z3489,Z3489⟩⟩,⟨⟨Z1036,Z5131,Z1036,Z1036⟩,⟨Z1770,(R Z5685 u103 103),Z1770,Z1770⟩,⟨(R Z2677 u120 120),Z6548,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3762,Z7579,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z263,Z4531,Z263,Z263⟩,⟨Z1309,Z5283,Z1309,Z1309⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5968,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨Z2997,Z6830,Z2997,Z2997⟩⟩,⟨⟨(R u12 Z575 12),(R Z4803 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1424,Z5411,Z1424,Z1424⟩,⟨(R u109 Z2319 109),(R Z6185 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7093,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z941,(R Z4884 u72 72),Z941,Z941⟩,⟨(R u29 Z1565 29),Z5572,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2528 49),(R Z6424 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3536,Z7349,Z3536,Z3536⟩⟩,⟨⟨Z1114,(R Z5165 u103 103),Z1114,Z1114⟩,⟨(R u40 Z1823 40),(R Z5726 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2768,(R Z6630 u108 108),Z2768,Z2768⟩,⟨Z3830,(R Z7641 u24 24),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z315,(R Z4647 u103 103),Z315,Z315⟩,⟨Z1344,Z5317,Z1344,Z1344⟩,⟨Z2162,Z6008,Z2162,Z2162⟩,⟨(R u124 Z3034 124),(R Z6865 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4821 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1470 29),(R Z5456 u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2337 45),Z6242,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3335,Z7177,Z3335,Z3335⟩⟩,⟨⟨Z989,Z5067,Z989,Z989⟩,⟨(R (R Z1627 u16 16) u24 24),Z5610,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨Z2575,(R Z6458 u24 24),Z2575,Z2575⟩,⟨Z3616,(R Z7501 u24 24),Z3616,Z3616⟩⟩,⟨⟨Z1140,Z5195,Z1140,Z1140⟩,⟨Z1847,(R Z5762 u103 103),Z1847,Z1847⟩,⟨(R u56 Z2792 56),Z6676,(R u56 Z2792 56),(R u56 Z2792 56)⟩,⟨Z3877,(R Z7712 u108 108),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4027 u72 72),Z7789,(R u1 Z45 1)⟩,⟨Z1180,Z5229,Z1180,Z1180⟩,⟨Z1957,(R Z5818 u103 103),Z1957,Z1957⟩,⟨(R u49 Z2895 49),Z6753,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z478,(R Z4770 u72 72),Z478,Z478⟩,⟨Z1375,Z5363,Z1375,Z1375⟩,⟨Z2235,Z6066,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6953,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4847 u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1498 93),Z5502,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2396 45),Z6350,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3451,(R Z7272 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1022,Z5103,Z1022,Z1022⟩,⟨Z1735,Z5656,Z1735,Z1735⟩,⟨(R u113 Z2617 113),Z6510,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3716,(R Z7546 u108 108),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4343,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1248 u72 72),(R Z5260 u103 103),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5868,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨(R u124 Z2975 124),(R Z6806 u24 24),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z531,(R Z4789 u72 72),Z531,Z531⟩,⟨Z1408,Z5388,Z1408,Z1408⟩,⟨(R u45 Z2298 45),Z6132,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3235 u64 64),(R Z7056 u24 24),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z907,(R Z4867 u72 72),Z907,Z907⟩,⟨(R u93 Z1531 93),Z5549,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2507 113),Z6394,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,Z7326,Z3496,Z3496⟩⟩,⟨⟨Z1040,(R Z5140 u103 103),Z1040,Z1040⟩,⟨(R Z1789 u3 3),Z5693,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u113 Z2714 113),Z6564,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3767,Z7584,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z270,(R Z4559 u103 103),Z270,Z270⟩,⟨Z1322,(R Z5287 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2110 109),Z5980,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3015,Z6835,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z585 12),(R Z4807 u72 72),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R Z1435 u60 60),Z5426,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u109 Z2323 109),Z6190,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),(R Z7109 u24 24),(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R Z960 u3 3),(R Z4892 u72 72),(R Z960 u3 3),(R Z960 u3 3)⟩,⟨(R u29 Z1569 29),Z5580,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3564,Z7364,Z3564,Z3564⟩⟩,⟨⟨(R Z1119 u24 24),(R Z5171 u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1827,Z5733,Z1827,Z1827⟩,⟨Z2778,(R Z6638 u108 108),Z2778,Z2778⟩,⟨Z3849,(R (R Z7668 u24 24) u108 108),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R Z323 u3 3),(R Z4752 u72 72),(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1349,Z5326,Z1349,Z1349⟩,⟨(R Z2183 u108 108),Z6016,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3042,Z6872,Z3042,Z3042⟩⟩,⟨⟨(R Z694 u16 16),(R Z4827 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5468,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),Z6250,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3352,(R Z7203 u24 24),Z3352,Z3352⟩⟩,⟨⟨Z997,Z5076,Z997,Z997⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5616,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2579 49),(R Z6470 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R Z7506 u24 24),Z3620,Z3620⟩⟩,⟨⟨Z1145,Z5199,Z1145,Z1145⟩,⟨(R (R Z1865 u104 104) u108 108),Z5769,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2797 56),Z6684,(R u56 Z2797 56),(R u56 Z2797 56)⟩,⟨Z3881,Z7719,Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30817 ok30817)
