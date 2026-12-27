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
private def s34267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 6789140490831622602772) (lf 57349)) (node (lf 12416589991) (lf 1144019866924638272) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 954849988058923038) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 138000521658388) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 8560036937906308562980) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 774706000279355408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1044945627757707400) (lf 9298023799943902789678) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 16845766744) (lf 16040943819) (lf 16040943819))) (node (node (lf 46732801187861) (lf 100066497314832) (lf 891813887195267128) (lf 46732801187861)) (node (lf 1499191) (lf 109956397858832) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 963870381587415094) (lf 64327403610181) (lf 64327403610181)) (node (lf 13724936101522781798484) (lf 5534689829625983565832) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12684861581) (lf 819749701120606252) (lf 12684861581) (lf 12684861581)) (node (lf 1466523) (lf 9298023790048298139676) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 1008923970718318670) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 738667310608580620) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 1335443) (lf 3227943) (lf 7305793440084505690132) (lf 1335443)) (node (lf 828759099600830600) (lf 954875276826345507) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 125908377215173) (lf 8264925065921484406828) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 1130504671606538262) (lf 7852564517) (lf 7852564517))) (node (node (lf 95118293049477) (lf 3539297) (lf 8707691955289546227748) (lf 95118293049477)) (node (lf 131403384938639) (lf 864785690750451728) (lf 131403384938639) (lf 131403384938639)) (node (lf 7315496973) (lf 8265096203806836424750) (lf 7315496973) (lf 7315496973)) (node (lf 139104127590573) (lf 1062950677531951160) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 2080563219) (lf 117653516083216) (lf 1098986069003272260) (lf 2080563219)) (node (lf 93696104730988573316399126) (lf 1008922871206674448) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990909030104334484) (lf 918839882334961728) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69826975260759) (lf 675614716802023432) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 15101075615) (lf 918829992434565166) (lf 15101075615) (lf 15101075615)) (node (lf 12953559221) (lf 8265096193911231774748) (lf 12953559221) (lf 12953559221)) (node (lf 8389369885) (lf 137999849668635) (lf 8389369885) (lf 8389369885)) (node (lf 140204310388959) (lf 1062926485121859596) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11074084997) (lf 3424567) (lf 9002749780780306956310) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 138551552344142) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575462789314) (lf 900814488709169196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274567) (lf 1130511269615927332) (lf 7047274567) (lf 7047274567))) (node (node (lf 43432789794827) (lf 3277173) (lf 1071946878650351652) (lf 43432789794827)) (node (lf 12148170899) (lf 963865983540641808) (lf 12148170899) (lf 12148170899)) (node (lf 7449731087) (lf 7527172400960118521908) (lf 7449731087) (lf 7449731087)) (node (lf 7449731119) (lf 108862053744710) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825393685) (lf 900809546141335580) (lf 3825393685) (lf 3825393685)) (node (lf 35737953558581) (lf 8264852999531353325596) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804653068487) (lf 8265060189303468556360) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 8707691939896383438856) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 1008913530995081268) (lf 1351717) (lf 1351717)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 6376054863) (lf 1130512367248523272) (lf 6376054863) (lf 6376054863)) (node (lf 3219847) (lf 792723703900438542) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 8560117995003019984918) (lf 2617434119)) (node (lf 103915728511117) (lf 1144052854756982908) (lf 103915728511117) (lf 103915728511117)) (node (lf 5973286981) (lf 9298122878036193493036) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 137999850078246) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3359103) (lf 1071964475265761348) (lf 1204243)) (node (lf 99517816152213) (lf 918834384642424848) (lf 99517816152213) (lf 99517816152213)) (node (lf 794697) (lf 8265105214304626065460) (lf 794697) (lf 794697)) (node (lf 202317522370664) (lf 1062977065811017832) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 253979) (lf 810737553727979550) (lf 253979) (lf 253979)) (node (lf 499763) (lf 9371729701549977747484) (lf 499763) (lf 499763)) (node (lf 12691792317210438565960) (lf 954875276826361932) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2007273) (lf 792711609138135052) (lf 2007273) (lf 2007273))) (node (node (lf 30239724199943) (lf 900825489529700416) (lf 30239724199943) (lf 30239724199943)) (node (lf 1441187619047702584) (lf 7379562407478526738462) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 843877) (lf 1062934733606715404) (lf 843877) (lf 843877)) (node (lf 3244301) (lf 828740402667782158) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548871) (lf 3408159) (lf 8560027921910960783380) (lf 548871)) (node (lf 15637880999) (lf 109964249645128) (lf 15637880999) (lf 15637880999)) (node (lf 1630403) (lf 1144001175227056158) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1130512368053829652) (lf 1990851) (lf 1990851))) (node (node (lf 24740957888523) (lf 3277145) (lf 882802294994272292) (lf 24740957888523)) (node (lf 11142328850567594819598) (lf 864777994168942608) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5302231115) (lf 7896107279136445759534) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 129754184507500) (lf 1941613) (lf 1941613))) (node (node (lf 117110136283283) (lf 109955995164688) (lf 1044936275599753272) (lf 117110136283283)) (node (lf 31339772698647) (lf 1135017065582231568) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762089264516544363790356) (lf 8265096208204882935862) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662549) (lf 7231790284410349322248) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551816850382935736334) (lf 918828892922937388) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056347) (lf 9298059818845317169180) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 1144037459110920270) (lf 2056395) (lf 2056395)) (node (lf 9335178535360133824700) (lf 891809492638416908) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 872488965) (lf 3375405) (lf 1071938082557329428) (lf 872488965)) (node (lf 1044936280432230536) (lf 963882476215304259) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 117111747289221) (lf 7527082324569524437036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1130531059885998102) (lf 15638241477) (lf 15638241477))) (node (node (lf 774704907278172292) (lf 3260771) (lf 882795692824231972) (lf 774704907278172292)) (node (lf 8781505959783715651726) (lf 954857684640038928) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886871693) (lf 9371909855430677545006) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135037413930598572) (lf 1130537659237564472) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 30238650327059) (lf 123158389325840) (lf 1044943972181147718) (lf 30238650327059)) (node (lf 100617327796375) (lf 1135024762163740688) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653250196) (lf 963875879145553984) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 9076473698983914684424) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 123158188507292) (lf 1008901984982138926) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 9298122869240100470812) (lf 12685058221) (lf 12685058221)) (node (lf 15101304989) (lf 138005084799003) (lf 15101304989) (lf 15101304989)) (node (lf 17114833089) (lf 6051198666989325418510) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 13221601413) (lf 3391803) (lf 7305658333195195957270) (lf 13221601413)) (node (lf 59926403915789) (lf 1008922877850550356) (lf 59926403915789) (lf 59926403915789)) (node (lf 126458200121538) (lf 918828887218683948) (lf 126458200121538) (lf 126458200121538)) (node (lf 7449927719) (lf 1044925283906158628) (lf 7449927719) (lf 7449927719))) (node (node (lf 81605370723237347941498886) (lf 3277175) (lf 9003074047650059616292) (lf 81605370723237347941498886)) (node (lf 16308920467) (lf 819754091852234768) (lf 16308920467) (lf 16308920467)) (node (lf 6510207053) (lf 8265042163909842763828) (lf 6510207053) (lf 6510207053)) (node (lf 140203773485231) (lf 1130533262130511942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 5973155863) (lf 89620667285532) (lf 5973155863) (lf 5973155863)) (node (lf 1405158271937331252) (lf 7084324429206577840156) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 999917328870719638) (lf 963880277192065096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204310421687) (lf 8560172030501967134728) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 9371729702649489375262) (lf 8523341855) (lf 8523341855)) (node (lf 6375989279) (lf 1130531058946473992) (lf 6375989279) (lf 6375989279)) (node (lf 3350935) (lf 738668410120208398) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4899086345) (lf 3162439) (lf 8560172038198548529174) (lf 4899086345)) (node (lf 130303739076749) (lf 783712100156669968) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 9372080991117006307372) (lf 48933166948361) (lf 48933166948361)) (node (lf 1621353597059760200) (lf 1130534359494672422) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 3473791) (lf 129754184122456) (lf 12013707411)) (node (lf 101716973625493) (lf 1008906378532012048) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644405983100600336) (lf 9372080995515052818484) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 111830139851395719213236274) (lf 1130538761970434152) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1302683) (lf 900809546275553310) (lf 1302683) (lf 1302683)) (node (lf 516139) (lf 9297969746852769595420) (lf 516139) (lf 516139)) (node (lf 778323) (lf 1144026463994495052) (lf 778323) (lf 778323)) (node (lf 135256306679992) (lf 8559955859918876213260) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10847144907794593103878) (lf 918839882200670272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 175926223028280) (lf 9371810767442782191646) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 138000521609230) (lf 942183) (lf 942183)) (node (lf 3244303) (lf 1044913185855569934) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178789) (lf 828759098391986196) (lf 77978150488493595035746308)) (node (lf 15637815461) (lf 1008916280780783688) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943860034904130) (lf 8265105202209998159902) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1130533258775068692) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217707533) (lf 3490139) (lf 1062946280089419812) (lf 42334217707533)) (node (lf 131403519221927) (lf 954849988058529808) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 918829986730311726) (lf 15772246155) (lf 15772246155)) (node (lf 8389501005) (lf 134152231018612) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136283269) (lf 112163272884240) (lf 8781695115361749106744) (lf 117110136283269)) (node (lf 65424633258023) (lf 1008918473160097808) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 9371909859828724056118) (lf 134704470319301) (lf 134704470319301)) (node (lf 16980549845) (lf 8781316786604770230280) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546511) (lf 1008900880973791267) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 7896125283639350624284) (lf 4362575901) (lf 4362575901)) (node (lf 6510321749) (lf 9371954912317672259668) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 1071953477733564428) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 6125057705276382412822) (lf 1409392645)) (node (lf 7181017131) (lf 116553870327875) (lf 7181017131) (lf 7181017131)) (node (lf 8412670170696942895236) (lf 9371756731943835041836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 1130537656955863062) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980775231620) (lf 3260777) (lf 9002893903664964468772) (lf 7527046286980775231620)) (node (lf 106114751783085) (lf 1144008871808172048) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097464516) (lf 7379517383576880857140) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135037413527748780) (lf 107762542116932) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 118209782145171) (lf 139646432731152) (lf 9076861042636729712710) (lf 118209782145171)) (node (lf 135801968320663) (lf 1144052852273938448) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254343) (lf 8265096213702441074752) (lf 65426915254343) (lf 65426915254343)) (node (lf 13798700558169410289718) (lf 747672310840082440) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 303139) (lf 864790095440904244) (lf 303139) (lf 303139)) (node (lf 16980091053) (lf 9372080982320913285148) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 1130484879457419272) (lf 16980353229) (lf 16980353229)) (node (lf 2072801) (lf 8559955861018387841038) (lf 2072801) (lf 2072801)))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 96767090294806) (lf 7231862348606289805445)) (node (lf 11068532865973856059404) (lf 1008923977362178134) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259987013) (lf 963864884029276204) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1130534359360454692) (lf 16040927463) (lf 16040927463))) (node (node (lf 11678113930) (lf 3219847) (lf 1062946280223637542) (lf 11678113930)) (node (lf 31339638464533) (lf 98961281417232) (lf 31339638464533) (lf 31339638464533)) (node (lf 647241) (lf 8265060178308352278580) (lf 647241) (lf 647241)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5973155849) (lf 963859940924637212) (lf 5973155849) (lf 5973155849)) (node (lf 12953526455) (lf 8264916049926136627228) (lf 12953526455) (lf 12953526455)) (node (lf 9076798001593970114710) (lf 8265096218100487585864) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310192311) (lf 1044909887320686600) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12148056197) (lf 100066497511478) (lf 12148056197) (lf 12148056197)) (node (lf 17114341567) (lf 9297969747952281223198) (lf 17114341567) (lf 17114341567)) (node (lf 15101321375) (lf 1130537656016338952) (lf 15101321375) (lf 15101321375)) (node (lf 3514795) (lf 9002749776382260445198) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1138699) (lf 3293511) (lf 1071939182068957206) (lf 1138699)) (node (lf 8707709976289488486540) (lf 900805692213133328) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7047028745) (lf 7822239238048180518958) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 101166882185272) (lf 15638241481) (lf 15638241481))) (node (node (lf 14161436819) (lf 89620666875920) (lf 1071984266475061352) (lf 14161436819)) (node (lf 134702859460757) (lf 918839882200645648) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 8265006136212335362102) (lf 14430150867) (lf 14430150867)) (node (lf 16577880275) (lf 1130537662727225452) (lf 16577880275) (lf 16577880275))) (node (node (lf 10478020865789331144716) (lf 86866653634590) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1548459) (lf 7822239228152575868956) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 8265105227498765598796) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 7305586270103599759372) (lf 1007731) (lf 1007731))) (node (node (lf 15503581351) (lf 954868679756505152) (lf 15503581351) (lf 15503581351)) (node (lf 12953559225) (lf 8265042151815214858270) (lf 12953559225) (lf 12953559225)) (node (lf 1892581) (lf 1130531059349127182) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 6124994653782087483412) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1597573) (lf 3309861) (lf 7231952420594004721684) (lf 1597573)) (node (lf 12416589961) (lf 1144024264971190339) (lf 12416589961) (lf 12416589961)) (node (lf 97926681115943859833552900) (lf 9371954882630858309662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 1130494776001740822) (lf 7852630117) (lf 7852630117))) (node (node (lf 81000834017453136196747268) (lf 3408225) (lf 7231952429390097743908) (lf 81000834017453136196747268)) (node (lf 131403384971431) (lf 1144001175226662928) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 963865983540903982) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127639757) (lf 1130511270958104632) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087049461892) (lf 13086867472) (lf 8560181070686570725444) (lf 954862087049461892)) (node (lf 93694038668630720082395158) (lf 117653516173328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 7527172407557188288576) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443416757) (lf 6124994647185017716744) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579343) (lf 1135001675037114412) (lf 14966579343) (lf 14966579343)) (node (lf 8389107765) (lf 963856087936253980) (lf 8389107765) (lf 8389107765)) (node (lf 8389369941) (lf 9372081014206750490710) (lf 8389369941) (lf 8389369941)) (node (lf 17114783967) (lf 8560172032700990390284) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 7305649325995941199894) (lf 4630683653)) (node (lf 15772000427) (lf 123151745400899) (lf 15772000427) (lf 15772000427)) (node (lf 98530627489893313900199942) (lf 9297978762848117375020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 96768030367780) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25839664226315) (lf 3457393) (lf 9002902910864219226148) (lf 25839664226315)) (node (lf 1466419) (lf 900815587817930768) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 9371765743541136310324) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 1062957274601717828) (lf 8523735143) (lf 8523735143))) (node (node (lf 117659959222418) (lf 810737553593761820) (lf 9076861061328427384936) (lf 117659959222418)) (node (lf 9076626847213796245654) (lf 6715326497336932417564) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 9298167925027583557696) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880247) (lf 7231952413996934955016) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 98961281417251) (lf 1351843) (lf 1351843)) (node (lf 4362592303) (lf 7895981169550786134046) (lf 4362592303) (lf 4362592303)) (node (lf 6510338135) (lf 96767426232328) (lf 6510338135) (lf 6510338135)) (node (lf 139654889996480) (lf 7305586271203111387150) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 1107982275423682582) (lf 4764803079)) (node (lf 95119232770189) (lf 1135030262339436640) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 8265096202707324796972) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 138000521805862) (lf 16577847527) (lf 16577847527))) (node (node (lf 1140973581) (lf 3441021) (lf 1062950678941237304) (lf 1140973581)) (node (lf 93089501971846011145191444) (lf 1135006070465789968) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 647185) (lf 1135006070466002996) (lf 647185) (lf 647185)) (node (lf 7449976937) (lf 138004547862616) (lf 7449976937) (lf 7449976937))) (node (node (lf 1261056277933637640) (lf 1134996726765027356) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 12953526453) (lf 7379481341585722294300) (lf 12953526453) (lf 12953526453)) (node (lf 5973401673) (lf 9371909869724328706120) (lf 5973401673) (lf 5973401673)) (node (lf 16577896633) (lf 1107960283043397640) (lf 16577896633) (lf 16577896633))) (node (node (lf 125906229502117) (lf 1008913531129298998) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819226783) (lf 819741998834958366) (lf 12819226783) (lf 12819226783)) (node (lf 1843297) (lf 138000521592844) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 891809492772634638) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 6789149506826970382372) (lf 13624254603)) (node (lf 25841409253391) (lf 963856087935844368) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595147913) (lf 9371765740242601426990) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 138001864065092) (lf 7449976939) (lf 7449976939))) (node (node (lf 1946329093) (lf 86865915133968) (lf 1099009162774216814) (lf 1946329093)) (node (lf 9002857885867424759956) (lf 1008911876090232848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9371846809433940754486) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 792710509358055432) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 1134996726899245086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564843) (lf 7527136358968959959068) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 963886874261880910) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 792723703766220812) (lf 2056427) (lf 2056427))) (node (node (lf 11879637157) (lf 1008913531800387648) (lf 11879637157) (lf 11879637157)) (node (lf 12953526449) (lf 7896125284738862252062) (lf 12953526449) (lf 12953526449)) (node (lf 1876131) (lf 1130494775867523092) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 8559964871516177481748) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 7231862348601457147924) (lf 90117)) (node (lf 11879637129) (lf 918844288233209928) (lf 11879637129) (lf 11879637129)) (node (lf 614467) (lf 963857187447881758) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 828747553519894548) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3424599) (lf 8707610890496253411364) (lf 1155085)) (node (lf 11142328850567594852390) (lf 783713199668314128) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1044945627757707400) (lf 9371810776238875213870) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 127555161251944) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840616371454885892) (lf 100060054863888) (lf 8560181064089500958776) (lf 83418980840616371454885892)) (node (lf 31339772796967) (lf 954873077803057168) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 1008906378532208694) (lf 48933972254741) (lf 48933972254741)) (node (lf 13724936101522781798452) (lf 6124985639985762959368) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14832345229) (lf 864785697394393132) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 7527172387765978988572) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 1135024762163740750) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 8560027917512914272268) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 1597587) (lf 3260711) (lf 882786896731209748) (lf 1597587)) (node (lf 1044936280432230564) (lf 954875282128011340) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111478853765) (lf 9297942734051098345516) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 1130511268676403222) (lf 6778560549) (lf 6778560549))) (node (node (lf 112710479093893) (lf 3162467) (lf 9002839860469435924516) (lf 112710479093893)) (node (lf 7010555477762724118670) (lf 900814488306286608) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928551661581) (lf 9298113871936450363438) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307497500845) (lf 1130533261190987832) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 3691241495) (lf 123151745048592) (lf 1107993268392230980) (lf 3691241495)) (node (lf 105015777091735) (lf 1135023662652096528) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653364884) (lf 7822338327135587500096) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69826975260727) (lf 8559964864919107715080) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 15101075613) (lf 95668451000366) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 9298113862040845713436) (lf 12953559213) (lf 12953559213)) (node (lf 15101305045) (lf 138001057775643) (lf 15101305045) (lf 15101305045)) (node (lf 9408965512754617893054) (lf 1107962482066653196) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13221568645) (lf 3506487) (lf 9076536757075279380502) (lf 13221568645)) (node (lf 1417261) (lf 139648916504654) (lf 1417261) (lf 1417261)) (node (lf 117661167575234) (lf 8265042159511796252716) (lf 117661167575234) (lf 117661167575234)) (node (lf 7047274535) (lf 891802896575283236) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 3309941) (lf 1107975676206186532) (lf 43433863667727)) (node (lf 16308936883) (lf 1008901980485435408) (lf 16308936883) (lf 16308936883)) (node (lf 61028197556295) (lf 900818886755680308) (lf 61028197556295) (lf 61028197556295)) (node (lf 69826438324271) (lf 138001997561926) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 5972877333) (lf 900827138327379996) (lf 5972877333) (lf 5972877333)) (node (lf 3825655861) (lf 9297870667660967264284) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 9298077857433082495048) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 9076626821371245559816) (lf 16577781943) (lf 16577781943))) (node (node (lf 10773348927599370608674) (lf 1135006073083625524) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341879) (lf 7895990176750040891422) (lf 8523341879) (lf 8523341879)) (node (lf 8523604055) (lf 85221278679048) (lf 8523604055) (lf 8523604055)) (node (lf 3293443) (lf 6789140487533087719438) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4764917767) (lf 3260741) (lf 8707691947592964833302) (lf 4764917767)) (node (lf 130304007577741) (lf 1144052852273938499) (lf 130304007577741) (lf 130304007577741)) (node (lf 7047028805) (lf 9371909854331165917228) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1130531060959739942) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3383707) (lf 108863463030854) (lf 1543675923)) (node (lf 134702322573477) (lf 100060793061392) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510157841) (lf 9371909858729212428340) (lf 6510157841) (lf 6510157841)) (node (lf 1990771) (lf 1130533264412213352) (lf 1990771) (lf 1990771))) (node (node (lf 221203) (lf 819744752982736926) (lf 221203) (lf 221203)) (node (lf 499755) (lf 7527082315773431414812) (lf 499755) (lf 499755)) (node (lf 778333) (lf 963882476215320652) (lf 778333) (lf 778333)) (node (lf 2007225) (lf 6789041407241773760524) (lf 2007225) (lf 2007225))) (node (node (lf 56628540203047) (lf 900825483422752832) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 7527136360068471586846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 1130493675953225742) (lf 942181) (lf 942181)) (node (lf 3326221) (lf 882783598196326414) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3440927) (lf 9076536755975767752724) (lf 155659)) (node (lf 15637733513) (lf 954873085252239432) (lf 15637733513) (lf 15637733513)) (node (lf 1663171) (lf 8265096195010743402526) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 137998642118676) (lf 1990819) (lf 1990819))) (node (node (lf 24740152582149) (lf 3359067) (lf 891809494249029668) (lf 24740152582149)) (node (lf 97318524510375) (lf 900806791724777488) (lf 97318524510375) (lf 97318524510375)) (node (lf 99740291179273090748661770) (lf 8265042160611307880494) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389501035) (lf 138004548419692) (lf 8389501035) (lf 8389501035))) (node (node (lf 99516339626117) (lf 109964249595920) (lf 1071957873766629432) (lf 99516339626117)) (node (lf 65424767508519) (lf 1144024264971190288) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400632852) (lf 9298113876334496874550) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662517) (lf 7305577260705321746440) (lf 16443662517) (lf 16443662517))) (node (node (lf 10551960965571011592206) (lf 918841537910636588) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150015983770) (lf 9371846795140289593372) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 1144052852273938510) (lf 1663131) (lf 1663131)) (node (lf 2089087) (lf 96766419206156) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 1098959680724205588) (lf 1409359877)) (node (lf 1044936280432214152) (lf 1008918477656555596) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8412670172896167502018) (lf 810742496161595436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1062934734277804054) (lf 15638241445) (lf 15638241445))) (node (node (lf 918820095354028164) (lf 3342691) (lf 8560172045895129923620) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 963864884028997648) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306960629957) (lf 9298167915131978907694) (lf 130306960629957) (lf 130306960629957)) (node (lf 1067481769849749676) (lf 1130538758749208632) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47832447049751) (lf 138549404860432) (lf 1062958370959065158) (lf 47832447049751)) (node (lf 135801968418967) (lf 1144031961552699408) (lf 135801968418967) (lf 135801968418967)) (node (lf 1761367) (lf 1008911876090347584) (lf 1761367) (lf 1761367)) (node (lf 65427854778423) (lf 792723703497785352) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 123158188507292) (lf 1008913530592428078) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058205) (lf 9371909845535072895004) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 138005219033115) (lf 14832804045) (lf 14832804045)) (node (lf 2089185) (lf 792714907807285262) (lf 2089185) (lf 2089185)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 747680007421476886) (lf 11074183301)) (node (lf 11068316684945203691532) (lf 1135023665269669972) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1646665) (lf 7822338316140471222316) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 1130531060825522212) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3342711) (lf 9076861023945032040484) (lf 96217938911371)) (node (lf 8929043885775664726162) (lf 864790088797028368) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 647245) (lf 9298059832039456702516) (lf 647245) (lf 647245)) (node (lf 140203773452463) (lf 1071965573368102982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825377289) (lf 85767142006812) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719541) (lf 7379472334386467536924) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951382) (lf 1008916274136858696) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 891787498916200456) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12148121765) (lf 864791188510081078) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 6715425577628246376478) (lf 12953575607) (lf 12953575607)) (node (lf 8523603999) (lf 1062934733338279944) (lf 8523603999) (lf 8523603999)) (node (lf 3416479) (lf 8560027918612425900046) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9740205138888510980100) (lf 3211591) (lf 891795195497594902) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 810733698323546128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 810743595673223214) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1130537658029604902) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161191059) (lf 3506559) (lf 130853695766616) (lf 14161191059)) (node (lf 134702591025317) (lf 1135007169977434128) (lf 134702591025317) (lf 134702591025317)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 16577896691) (lf 1071986464089030764) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 94905178124558540946620442) (lf 9371756723147742019612) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1007711) (lf 8265096220299510841420) (lf 1007711) (lf 1007711)) (node (lf 2056315) (lf 6051207673089068548108) (lf 2056315) (lf 2056315))) (node (node (lf 10847144912192639614982) (lf 105564055650368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 175926223011896) (lf 7527172388865490616350) (lf 175926223011896) (lf 175926223011896)) (node (lf 843843) (lf 1130504671069667342) (lf 843843) (lf 843843)) (node (lf 3408145) (lf 1071934784022446094) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 96766956077076) (lf 1138821)) (node (lf 12416491657) (lf 1135017068199903304) (lf 12416491657) (lf 12416491657)) (node (lf 97926090784102505085681668) (lf 9298122870339612098590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1130537656821645332) (lf 7852597349) (lf 7852597349))) (node (node (lf 42334217805837) (lf 3539291) (lf 1071953479344177188) (lf 42334217805837)) (node (lf 105015240155279) (lf 963857187447488528) (lf 105015240155279) (lf 105015240155279)) (node (lf 1053954476615417994) (lf 7896125293534955274286) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8389500973) (lf 138005085290612) (lf 8389500973) (lf 8389500973))) (node (node (lf 810733704834072708) (lf 5234778128) (lf 8781713129760258621496) (lf 810733704834072708)) (node (lf 65424633258007) (lf 1135019264605519888) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 9298167919530025418806) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980549813) (lf 9002677715489687502856) (lf 16980549813) (lf 16980549813))) (node (node (lf 12819095703) (lf 1008900885470511148) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 9298077833243826683932) (lf 8389140541) (lf 8389140541)) (node (lf 8389402717) (lf 9372081013107238862932) (lf 8389402717) (lf 8389402717)) (node (lf 14093884496544365527102) (lf 7305739392490930634764) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 792723704437309462) (lf 2483134469)) (node (lf 7181033515) (lf 117653516173347) (lf 7181033515) (lf 7181033515)) (node (lf 8412670172895966150788) (lf 7379517379178834346028) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 1130538756467507222) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828892453707908) (lf 3309929) (lf 891802892078989348) (lf 918828892453707908)) (node (lf 12953460911) (lf 810743593928343568) (lf 12953460911) (lf 12953460911)) (node (lf 990904631520952460) (lf 819754093462863924) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1957999) (lf 138001863344196) (lf 1957999) (lf 1957999))) (node (node (lf 118209782210711) (lf 139648916504592) (lf 1062977062656868440) (lf 118209782210711)) (node (lf 7010591510958326464662) (lf 6346391615862070296604) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106488855) (lf 9371900858127027437632) (lf 48934106488855) (lf 48934106488855)) (node (lf 13798732086115580952630) (lf 828759097586679816) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 319523) (lf 864790088998453300) (lf 319523) (lf 319523)) (node (lf 16980091037) (lf 6420241643651337650206) (lf 16980091037) (lf 16980091037)) (node (lf 14832738461) (lf 1130485978969063432) (lf 14832738461) (lf 14832738461)) (node (lf 2072769) (lf 6051207674188580175886) (lf 2072769) (lf 2072769)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1044931880640380950) (lf 1006706695)) (node (lf 11068532865973856010252) (lf 1135024764781297750) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 40136939708425) (lf 1008900880974069804) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1130537657895387172) (lf 16577798375) (lf 16577798375))) (node (node (lf 11678236815) (lf 3375485) (lf 8707691956389057855526) (lf 11678236815)) (node (lf 64325255864357) (lf 954862082686615568) (lf 64325255864357) (lf 64325255864357)) (node (lf 5302198289) (lf 954862082686828596) (lf 5302198289) (lf 5302198289)) (node (lf 139654017663150) (lf 127553751547992) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1261038683465875464) (lf 963856087936163868) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 12953526455) (lf 9297933718055750565916) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348821) (lf 9371900862525073948744) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372058511608756486326) (lf 1062924286098604040) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 15369412773) (lf 954863187500105782) (lf 15369412773) (lf 15369412773)) (node (lf 12819292335) (lf 9371756724247253647390) (lf 12819292335) (lf 12819292335)) (node (lf 17114587351) (lf 1130538755527983112) (lf 17114587351) (lf 17114587351)) (node (lf 3547567) (lf 9076536752677232869390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3342663) (lf 9076843001849941131286) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 918820090991050768) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 7896026214343152943150) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908965) (lf 101166881923128) (lf 1908965) (lf 1908965))) (node (node (lf 7748434236364146507923) (lf 85766403489808) (lf 1099005864239333480) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 105558351282192) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 900819986267308086) (lf 16309199059) (lf 16309199059)) (node (lf 16577880243) (lf 1108015261108060268) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164980977407000588) (lf 954852741804097566) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548443) (lf 8264961085922410414108) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9371909871923351961676) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 675616915825278988) (lf 2072827) (lf 2072827))) (node (node (lf 15503646887) (lf 963875884313002048) (lf 15503646887) (lf 15503646887)) (node (lf 12953559217) (lf 9298059819944828796958) (lf 12953559217) (lf 12953559217)) (node (lf 1925349) (lf 1062934733740933134) (lf 1925349) (lf 1925349)) (node (lf 3277077) (lf 792716007721582612) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 828743701202665492) (lf 1204363)) (node (lf 15637881009) (lf 1144024269602144328) (lf 15637881009) (lf 15637881009)) (node (lf 117111747322053) (lf 9372080983420424912926) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 96767426347030) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049483) (lf 3440993) (lf 7305739405685070168100) (lf 95118293049483)) (node (lf 131403384971407) (lf 783720896249823248) (lf 131403384971407) (lf 131403384971407)) (node (lf 7315497029) (lf 1008901980485697582) (lf 7315497029) (lf 7315497029)) (node (lf 139104127639725) (lf 1130512370469748792) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957683957892) (lf 116559171977232) (lf 9002902928456405270596) (lf 7822230220957683957892)) (node (lf 93696104730989123407855638) (lf 123151745400848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 900825483825446976) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 792716006916276232) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 8191210140077751713934) (lf 1144008874291871788) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 1008892084881047580) (lf 4094009373) (lf 4094009373)) (node (lf 6241820701) (lf 9372081019704308629600) (lf 6241820701) (lf 6241820701)) (node (lf 17114783935) (lf 891789697939456012) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 738672808166719510) (lf 4630814725)) (node (lf 11745452171) (lf 123158389325902) (lf 11745452171) (lf 11745452171)) (node (lf 98531217785703672605851654) (lf 864785691690139692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 138000521789476) (lf 1892455) (lf 1892455))) (node (node (lf 25840603766799) (lf 3482023) (lf 9076689887159191650340) (lf 25840603766799)) (node (lf 3691421747) (lf 918829986595848208) (lf 3691421747) (lf 3691421747)) (node (lf 1062970472097415308) (lf 864790089736650804) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7449927727) (lf 1130533261996294212) (lf 7449927727) (lf 7449927727))) (node (node (lf 117659959279767) (lf 819744752848519196) (lf 9076870070726705397868) (lf 117659959279767)) (node (lf 9076653869361651826838) (lf 7379409283991684235292) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 9371954901322555981888) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17114783975) (lf 7305739390291907379208) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 954862087988478004) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 8264916051025648255006) (lf 4362592287) (lf 4362592287)) (node (lf 6510338127) (lf 138000521560072) (lf 6510338127) (lf 6510338127)) (node (lf 3162371) (lf 675618015336906766) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 7231952421693516349462) (lf 1543626759)) (node (lf 130303739125925) (lf 1135030264486920288) (lf 130303739125925) (lf 130303739125925)) (node (lf 57730333745223) (lf 9298113870836938735660) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 1130504672680280102) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140973577) (lf 3473789) (lf 1071957878195994680) (lf 1140973577)) (node (lf 93091568025198314593337364) (lf 1144013269854748688) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 630857) (lf 1144013269854961716) (lf 630857) (lf 630857)) (node (lf 909421) (lf 138004682096728) (lf 909421) (lf 909421))) (node (node (lf 1261056277933621256) (lf 1144003926019784732) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1515701) (lf 783712102304301084) (lf 1515701) (lf 1515701)) (node (lf 6510288981) (lf 9298167929425630068808) (lf 6510288981) (lf 6510288981)) (node (lf 2023657) (lf 8707908112678497615880) (lf 2023657) (lf 2023657))) (node (node (lf 125906229436549) (lf 1135007172595253302) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 8264961087021922041886) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457348696) (lf 1130504670935449612) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3326217) (lf 96766553423886) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11476787339) (lf 3391829) (lf 7231871364596804927524) (lf 11476787339)) (node (lf 61026049810471) (lf 1008892084880637968) (lf 61026049810471) (lf 61026049810471)) (node (lf 128106595131529) (lf 864786791201767470) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 108863463579718) (lf 16040960235) (lf 16040960235))) (node (node (lf 3557007381) (lf 94568939094032) (lf 1108016362028974190) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 1135012667535654928) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309182611) (lf 918834384776822838) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415221) (lf 630578720528236552) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10537312397) (lf 1144003926154002462) (lf 10537312397) (lf 10537312397)) (node (lf 1564827) (lf 864776895597117468) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 1008922871206674510) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 6789140486433576091660) (lf 2072701) (lf 2072701))) (node (node (lf 12416508069) (lf 1135012670153392192) (lf 12416508069) (lf 12416508069)) (node (lf 1581241) (lf 8265060166213724373022) (lf 1581241) (lf 1581241)) (node (lf 1925351) (lf 96766955577364) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 9002686729286012026900) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 7305649324896429572116) (lf 155653)) (node (lf 15637815463) (lf 109962102161480) (lf 15637815463) (lf 15637815463)) (node (lf 680003) (lf 1008893184392675358) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130504671472320532) (lf 1925315) (lf 1925315))) (node (node (lf 15944059559947) (lf 3490135) (lf 9002758795676143108132) (lf 15944059559947)) (node (lf 11142328842320922066958) (lf 810734797835190288) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 127556839325832) (lf 7527172397661583638574) (lf 127556839325832) (lf 127556839325832)) (node (lf 15772246187) (lf 138004279984232) (lf 15772246187) (lf 15772246187))) (node (node (lf 99516339626131) (lf 105564055535632) (lf 8707755016679445807160) (lf 99516339626131)) (node (lf 65424767508531) (lf 963880277192015888) (lf 65424767508531) (lf 65424767508531)) (node (lf 64327403610133) (lf 1135007169977630774) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724904574675183108148) (lf 792714907404632072) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 8117414155484147122316) (lf 864785690951942188) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1400987) (lf 900805692616146972) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 1144031961552699470) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 6789149493632830849036) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 873787397950750852) (lf 3309863) (lf 891794095985967124) (lf 873787397950750852)) (node (lf 1044931881714614408) (lf 954875276826345539) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 125907571875973) (lf 7084360466799689891884) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906709733) (lf 1130512368188047382) (lf 15906709733) (lf 15906709733))) (node (node (lf 112711552835717) (lf 3195235) (lf 9076626836764408348708) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 918828887084204048) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886871749) (lf 8265105211006091182126) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127393965) (lf 1130534360702631992) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5838725143) (lf 123156241842192) (lf 9003074065242245660740) (lf 5838725143)) (node (lf 101717107859607) (lf 1144030862041055248) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098995421161226388) (lf 8265060184905422045248) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 65428660084791) (lf 8781325793804024987656) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 12886196380) (lf 954858789453594670) (lf 12886196380) (lf 12886196380)) (node (lf 12953559197) (lf 9371900838335818137628) (lf 12953559197) (lf 12953559197)) (node (lf 15101305037) (lf 129752774959212) (lf 15101305037) (lf 15101305037)) (node (lf 2089213) (lf 9076861010750892507148) (lf 2089213) (lf 2089213)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 792724803948953622) (lf 10000375941)) (node (lf 24741897609229) (lf 139646433083459) (lf 24741897609229) (lf 24741897609229)) (node (lf 126457260597442) (lf 9298059827641410191404) (lf 126457260597442) (lf 126457260597442)) (node (lf 7986864231) (lf 1130512369127571492) (lf 7986864231) (lf 7986864231))) (node (node (lf 81604190059559036492267526) (lf 3162487) (lf 8781695104366632828964) (lf 81604190059559036492267526)) (node (lf 12282388627) (lf 1135002771930857488) (lf 12282388627) (lf 12282388627)) (node (lf 43435743043599) (lf 7822320306140008218676) (lf 43435743043599) (lf 43435743043599)) (node (lf 61030076637231) (lf 1130531063107223622) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 3825393673) (lf 918823944650850332) (lf 3825393673) (lf 3825393673)) (node (lf 4362543159) (lf 9371657643955939688476) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 9371864833728054919240) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 7305793433487435923464) (lf 16577650871) (lf 16577650871))) (node (node (lf 10773348923200854310916) (lf 1144013272338382900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228243487) (lf 8264925058224903012382) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 137997836812296) (lf 6376054815) (lf 6376054815)) (node (lf 3318163) (lf 7231862345302922264590) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 9076626829067826954262) (lf 4765048839)) (node (lf 103915460010125) (lf 711654505045000208) (lf 103915460010125) (lf 103915460010125)) (node (lf 4899512329) (lf 9298167914032467279916) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1062940781927301158) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 1071965574777389126) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 954863182198259728) (lf 134702322573461) (lf 134702322573461)) (node (lf 598033) (lf 9298167918430513791028) (lf 598033) (lf 598033)) (node (lf 7986913395) (lf 1130534363923857512) (lf 7986913395) (lf 7986913395))) (node (node (lf 221195) (lf 864780749256523806) (lf 221195) (lf 221195)) (node (lf 1007677) (lf 810733700068573212) (lf 1007677) (lf 1007677)) (node (lf 761939) (lf 1008918473160114252) (lf 761939) (lf 761939)) (node (lf 16443580601) (lf 6051198665889813790732) (lf 16443580601) (lf 16443580601))) (node (node (lf 10846928735012479320070) (lf 900827140743299136) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702584) (lf 864777995108745246) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 1130494775464869902) (lf 827459) (lf 827459)) (node (lf 3162383) (lf 891790797451083790) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3473695) (lf 747678907909849108) (lf 548875)) (node (lf 12416589989) (lf 963880284506996808) (lf 12416589989) (lf 12416589989)) (node (lf 1728707) (lf 9298113863140357341214) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1130531059751780372) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 24740957921293) (lf 3391835) (lf 96768029818916) (lf 24740957921293)) (node (lf 97318524510351) (lf 918821190502694928) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 9298059828740921819182) (lf 15772262603) (lf 15772262603)) (node (lf 68726792478765) (lf 130853696135278) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 117108525670533) (lf 112155286593552) (lf 1107986671322464312) (lf 117108525670533)) (node (lf 65424767508503) (lf 112155421147152) (lf 65424767508503) (lf 65424767508503)) (node (lf 102762974708232082422267924) (lf 9371900852629469298742) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 134706483601589) (lf 666607517547266056) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 10551960982613777399830) (lf 94568939372588) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575925) (lf 918820091125661724) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 9371909876321398472788) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529118) (lf 1044931879969292300) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 8781695095570539806740) (lf 2483101701)) (node (lf 1400875) (lf 1008918479804039244) (lf 1400875) (lf 1400875)) (node (lf 7822338331541218279556) (lf 8264952087519248678956) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1130533258909286422) (lf 16443613413) (lf 16443613413))) (node (node (lf 918828891447050372) (lf 3178857) (lf 8707745998485074772004) (lf 918828891447050372)) (node (lf 8781505959233624260750) (lf 1008900880973791248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121509793800333) (lf 9371954891426951331886) (lf 121509793800333) (lf 121509793800333)) (node (lf 1135037413930401964) (lf 891820488761327684) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 100615985488019) (lf 138546787147792) (lf 1098987168514900038) (lf 100615985488019)) (node (lf 105015642742935) (lf 1135030259721961488) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106587159) (lf 1135012667535769664) (lf 48934106587159) (lf 48934106587159)) (node (lf 13798732086116386390070) (lf 6789149491433807593480) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 15033958558) (lf 1135002774548742190) (lf 15033958558) (lf 15033958558)) (node (lf 16980091061) (lf 9298167905236374257692) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 1130480481410842632) (lf 16980353237) (lf 16980353237)) (node (lf 2089153) (lf 6789068429939049660430) (lf 2089153) (lf 2089153)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 828759098526203926) (lf 13221666949)) (node (lf 11068532865973856059428) (lf 1144030864524427348) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 4899528773) (lf 8265060173910305767468) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 1062939682415673380) (lf 7986798631) (lf 7986798631))) (node (node (lf 95668115988618) (lf 3449251) (lf 828759099599945766) (lf 95668115988618)) (node (lf 1482805) (lf 900818886352863248) (lf 1482805) (lf 1482805)) (node (lf 5302231057) (lf 9371846808334429126708) (lf 5302231057) (lf 5302231057)) (node (lf 139654017663206) (lf 1130534361642156102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5972860937) (lf 107212853329948) (lf 5972860937) (lf 5972860937)) (node (lf 12416639157) (lf 7527046286976412385308) (lf 12416639157) (lf 12416639157)) (node (lf 1108003719927611542) (lf 1135017065582280776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310323415) (lf 8560181037701221892104) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11611185285) (lf 900827140072210486) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 7379508364282998194206) (lf 12953575599) (lf 12953575599)) (node (lf 15101321431) (lf 1130533257969762312) (lf 15101321431) (lf 15101321431)) (node (lf 3449251) (lf 8707601871202370748430) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13490004101) (lf 3227975) (lf 8560181045397803286550) (lf 13490004101)) (node (lf 8707709976289488486564) (lf 819740897712504848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7047159881) (lf 8264952088618760306734) (lf 7047159881) (lf 7047159881)) (node (lf 1908967) (lf 1130538757541249062) (lf 1908967) (lf 1908967))) (node (node (lf 12013723795) (lf 3539327) (lf 135251742343256) (lf 12013723795)) (node (lf 134702591025301) (lf 1144014369366392848) (lf 134702591025301) (lf 134702591025301)) (node (lf 7718232147) (lf 864791189248278582) (lf 7718232147) (lf 7718232147)) (node (lf 16443662547) (lf 1130534364192292972) (lf 16443662547) (lf 16443662547))) (node (node (lf 1269899) (lf 918823944785068062) (lf 1269899) (lf 1269899)) (node (lf 1564861) (lf 7379517370382741323804) (lf 1564861) (lf 1564861)) (node (lf 778267) (lf 9298113888429124780108) (lf 778267) (lf 778267)) (node (lf 1024123) (lf 792716007184711692) (lf 1024123) (lf 1024123))) (node (node (lf 88859811120685952352403462) (lf 105558351306816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575601) (lf 900806792127774750) (lf 12953575601) (lf 12953575601)) (node (lf 942147) (lf 1130511268139532302) (lf 942147) (lf 942147)) (node (lf 3457297) (lf 1107963581578280974) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 1062946279015677972) (lf 1204357)) (node (lf 15637880997) (lf 1135017065582231619) (lf 15637880997) (lf 15637880997)) (node (lf 97926681079912863791333380) (lf 9371909846634584522782) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1130538756333289492) (lf 7047258181) (lf 7047258181))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 1098975077108449316) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 1008893184392282128) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 8265060175009817395246) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 135251742646390) (lf 7315497005) (lf 7315497005))) (node (node (lf 954848892909928580) (lf 10939383824) (lf 9076861034940148318264) (lf 954848892909928580)) (node (lf 65425170161703) (lf 1144026463994478608) (lf 65425170161703) (lf 65425170161703)) (node (lf 134704470319253) (lf 9371954895824997842998) (lf 134704470319253) (lf 134704470319253)) (node (lf 16443547861) (lf 9076464691784659927048) (lf 16443547861) (lf 16443547861))) (node (node (lf 14966579351) (lf 1008900880973979692) (lf 14966579351) (lf 14966579351)) (node (lf 4094074925) (lf 9371864809538799108124) (lf 4094074925) (lf 4094074925)) (node (lf 6510321693) (lf 9298167937122211463254) (lf 6510321693) (lf 6510321693)) (node (lf 115457101795695841518534718) (lf 9076626823570268815372) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3457327) (lf 6789140491931134230550) (lf 4630618117)) (node (lf 11745468587) (lf 117653516173379) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 819749695416352812) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 747687708499165220) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3342697) (lf 8560181053094384680996) (lf 1171471)) (node (lf 12953460909) (lf 819750793317302288) (lf 12953460909) (lf 12953460909)) (node (lf 1062962225558880396) (lf 7896026217641687826484) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735147) (lf 1044942876092203076) (lf 8523735147) (lf 8523735147))) (node (node (lf 100066162565266) (lf 139646432993296) (lf 1108013059601662040) (lf 100066162565266)) (node (lf 9076653869361651925158) (lf 6420178592157042720796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254295) (lf 8265105220901695832128) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114783987) (lf 96766150770696) (lf 17114783987) (lf 17114783987))) (node (node (lf 352291) (lf 900818886352863267) (lf 352291) (lf 352291)) (node (lf 1564735) (lf 6715389548831227346974) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 1130493675550572552) (lf 16980353181) (lf 16980353181)) (node (lf 16980385985) (lf 792716007318929422) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 1062946279149895702) (lf 1543577607)) (node (lf 97318390292621) (lf 1144031964036055126) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973286983) (lf 1135001672419491884) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 1130538757407031332) (lf 15638257863) (lf 15638257863))) (node (node (lf 95668115988618) (lf 3391869) (lf 9076861025044543668262) (lf 95668115988618)) (node (lf 64325255864341) (lf 963869282075574288) (lf 64325255864341) (lf 64325255864341)) (node (lf 794703) (lf 963869282075787316) (lf 794703) (lf 794703)) (node (lf 139654017630382) (lf 138004279394392) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1261056275651919880) (lf 1008895937198424092) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1515703) (lf 9371720694350722990108) (lf 1515703) (lf 1515703)) (node (lf 5973401685) (lf 8265105225299742343240) (lf 5973401685) (lf 5973401685)) (node (lf 2023669) (lf 1071931485487562760) (lf 2023669) (lf 2023669))) (node (node (lf 15369281669) (lf 963870386754863158) (lf 15369281669) (lf 15369281669)) (node (lf 12819292319) (lf 7084369466302363254814) (lf 12819292319) (lf 12819292319)) (node (lf 14967038111) (lf 1130485979237498892) (lf 14967038111) (lf 14967038111)) (node (lf 3178761) (lf 828759097989333006) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9597722763) (lf 3244363) (lf 9076861016248450646038) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 85767141687312) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128106595147973) (lf 8264961095818015064110) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908937) (lf 138001058758712) (lf 1908937) (lf 1908937))) (node (node (lf 1220629) (lf 107212852920336) (lf 1071986465498316908) (lf 1220629)) (node (lf 6936804533563976614036) (lf 954868679756480528) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 8265042165009354391606) (lf 14295916691) (lf 14295916691)) (node (lf 16309182643) (lf 1130537662861443182) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038606868) (lf 963859941058854942) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056381) (lf 9297978754052024352796) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 9298167931624653324364) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 9076473701182937939980) (lf 2089211) (lf 2089211))) (node (node (lf 127005875364007) (lf 963875879145463872) (lf 127005875364007) (lf 127005875364007)) (node (lf 1581245) (lf 9371846796239801221150) (lf 1581245) (lf 1581245)) (node (lf 1990885) (lf 1130485979774369812) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 6789077440436839301140) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 8560117993903508357140) (lf 1335435)) (node (lf 15637815433) (lf 112155421147171) (lf 15637815433) (lf 15637815433)) (node (lf 125907840344261) (lf 6715398563727063498796) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 138000521674774) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093899) (lf 3490145) (lf 828752497295687716) (lf 112710479093899)) (node (lf 105015105872015) (lf 810742494416699408) (lf 105015105872015) (lf 105015105872015)) (node (lf 5167947789) (lf 1135002771931119662) (lf 5167947789) (lf 5167947789)) (node (lf 130307900154029) (lf 138001058037816) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519248516) (lf 116553870237712) (lf 1044942872669519940) (lf 954862087519248516)) (node (lf 93696104703966975552176150) (lf 138546787237904) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 8265042170506912530496) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 6789077433839769534472) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12953313437) (lf 810743601377476654) (lf 12953313437) (lf 12953313437)) (node (lf 8389107757) (lf 1134992876326469660) (lf 8389107757) (lf 8389107757)) (node (lf 8389369933) (lf 137997836312584) (lf 8389369933) (lf 8389369933)) (node (lf 17114718431) (lf 9076689873965052117004) (lf 17114718431) (lf 17114718431)))) (node (node (node (lf 9463472261) (lf 3359031) (lf 8560027923010472411158) (lf 9463472261)) (node (lf 15772016811) (lf 138549404860494) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 8265006130714777223212) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 828752501791981604) (lf 7449944167) (lf 7449944167))) (node (node (lf 43432789811215) (lf 3424627) (lf 1044925280483475492) (lf 43432789811215)) (node (lf 7717969971) (lf 95662746484752) (lf 7717969971) (lf 7717969971)) (node (lf 7449731143) (lf 8265006135112823734324) (lf 7449731143) (lf 7449731143)) (node (lf 8523735119) (lf 1130534361507938372) (lf 8523735119) (lf 8523735119))) (node (node (lf 963870386419851410) (lf 864780749122306076) (lf 9076897092324469669996) (lf 963870386419851410)) (node (lf 9076653868811560468630) (lf 7822131141761518780444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164807) (lf 918844280381472840) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783959) (lf 828737104132898824) (lf 17114783959) (lf 17114783959))) (node (node (lf 1400995) (lf 963869287243235380) (lf 1400995) (lf 1400995)) (node (lf 8523358271) (lf 9297933719155262193694) (lf 8523358271) (lf 8523358271)) (node (lf 8523620447) (lf 1130504670667014152) (lf 8523620447) (lf 8523620447)) (node (lf 3187075) (lf 9076473702282449567758) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7305739397988488773654) (lf 2617368583)) (node (lf 97318390243469) (lf 1144037461594194016) (lf 97318390243469) (lf 97318390243469)) (node (lf 48933166964745) (lf 9371900847131911159852) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 1130511269750145062) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 3506557) (lf 1107986675215024184) (lf 1140957193)) (node (lf 101716973740197) (lf 864791188308672528) (lf 101716973740197) (lf 101716973740197)) (node (lf 794701) (lf 8265096207105371308084) (lf 794701) (lf 794701)) (node (lf 909417) (lf 138005084799064) (lf 909417) (lf 909417))) (node (node (lf 1269787) (lf 1144000075715338268) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 8264925057125391384604) (lf 1581241) (lf 1581241)) (node (lf 5973385289) (lf 9371954905720602493000) (lf 5973385289) (lf 5973385289)) (node (lf 2023609) (lf 9076861008551869251592) (lf 2023609) (lf 2023609))) (node (node (lf 8412526040113556504708) (lf 1144014371850010678) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325151) (lf 9297978755151535980574) (lf 17114325151) (lf 17114325151)) (node (lf 1843423) (lf 1130512367516958732) (lf 1843423) (lf 1843423)) (node (lf 3178765) (lf 1062946278613024782) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13624270987) (lf 3424597) (lf 7305658340891777351716) (lf 13624270987)) (node (lf 34637770711055) (lf 1134992876326060048) (lf 34637770711055) (lf 34637770711055)) (node (lf 127556839325892) (lf 7822284274044454305838) (lf 127556839325892) (lf 127556839325892)) (node (lf 15906726091) (lf 138001998282822) (lf 15906726091) (lf 15906726091))) (node (node (lf 5704491029) (lf 95668450738192) (lf 7305793459875714990136) (lf 5704491029)) (node (lf 9002857884217955877012) (lf 1144019866924613648) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8929188018558074372242) (lf 7822338321638029361206) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 68727329300533) (lf 792711608869699592) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 12684861589) (lf 1144001175226966046) (lf 12684861589) (lf 12684861589)) (node (lf 2056383) (lf 7822284264148849655836) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 1135023662652096590) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 7231862344203410636812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11208532105) (lf 1135012667535679552) (lf 11208532105) (lf 11208532105)) (node (lf 1581233) (lf 9298077834343338311710) (lf 1581233) (lf 1581233)) (node (lf 1990887) (lf 96767426330644) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 6125057704176870785044) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3359007) (lf 738671708655091732) (lf 548869)) (node (lf 12416508041) (lf 109956397858883) (lf 12416508041) (lf 12416508041)) (node (lf 1614019) (lf 1134993975838097438) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1130511268542185492) (lf 1925283) (lf 1925283))) (node (node (lf 42332338626571) (lf 3211609) (lf 828759099465728036) (lf 42332338626571)) (node (lf 11142328850567594852366) (lf 819741997224149008) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 127556839309448) (lf 900815588220796974) (lf 127556839309448) (lf 127556839309448)) (node (lf 9224444023324234301610) (lf 129754184122395) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108525670547) (lf 105557613084688) (lf 9076689898154307928120) (lf 117108525670547)) (node (lf 65425170178103) (lf 1008916274136809488) (lf 65425170178103) (lf 65425170178103)) (node (lf 64327135043605) (lf 1144014369366589494) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549875) (lf 6789068426640514777096) (lf 16980549875) (lf 16980549875))) (node (node (lf 1302559) (lf 900814494413422636) (lf 1302559) (lf 1302559)) (node (lf 2056363) (lf 8265042150715703230492) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 1135030259721961550) (lf 1728667) (lf 1728667)) (node (lf 16980549869) (lf 828759097855115276) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1089541) (lf 3326247) (lf 1044916484390453268) (lf 1089541)) (node (lf 1044936279761125512) (lf 954875284275494988) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 125908377247941) (lf 7379508371979579588652) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 137998776336406) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552966797) (lf 3228003) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 8781442908838841073806) (lf 94563234840592) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 112713566560397) (lf 9298122879135705120814) (lf 112713566560397) (lf 112713566560397)) (node (lf 1135037413930598604) (lf 1098979474550980664) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 5838921751) (lf 123151745310736) (lf 9076861041537218084932) (lf 5838921751)) (node (lf 135802102669463) (lf 1008923970718318608) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002017000365523092) (lf 954868679756595264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975162423) (lf 9002686722688942260232) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 15033680028) (lf 963865988708352046) (lf 15033680028) (lf 15033680028)) (node (lf 16980123837) (lf 8265105201110486532124) (lf 16980123837) (lf 16980123837)) (node (lf 16980386013) (lf 138004682096667) (lf 16980386013) (lf 16980386013)) (node (lf 17114833121) (lf 5534689832924518449166) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 11074117765) (lf 3359035) (lf 6789149499130388987926) (lf 11074117765)) (node (lf 59926403964965) (lf 1008922875703066708) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035945575462789314) (lf 9371846803936382615596) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449927751) (lf 137999715860516) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370651179753903570950) (lf 3252619) (lf 9076843009546522525732) (lf 81605370651179753903570950)) (node (lf 16308953267) (lf 1144009971319816208) (lf 16308953267) (lf 16308953267)) (node (lf 61028197523471) (lf 7896107282434980642868) (lf 61028197523471) (lf 61028197523471)) (node (lf 69826438094895) (lf 1062958374113345606) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 5972877321) (lf 918841536836894748) (lf 5972877321) (lf 5972877321)) (node (lf 4362543157) (lf 6715389547731715719196) (lf 4362543157) (lf 4362543157)) (node (lf 1108007568553951430) (lf 954873077803106376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 882780299661443080) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10773348927598900822020) (lf 1144013269854871604) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 9297942726354516951070) (lf 8523341871) (lf 8523341871)) (node (lf 8523604047) (lf 1044920334828765192) (lf 8523604047) (lf 8523604047)) (node (lf 3326211) (lf 7305649321597894688782) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3342661) (lf 882787996242837526) (lf 1122313)) (node (lf 130304812884133) (lf 774704900767711248) (lf 130304812884133) (lf 130304812884133)) (node (lf 57730333745221) (lf 9371954890327439704108) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1130533259983028262) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3441023) (lf 1107994371796418630) (lf 10134659219)) (node (lf 103916265447573) (lf 963870381587218448) (lf 103916265447573) (lf 103916265447573)) (node (lf 794641) (lf 9371954894725486215220) (lf 794641) (lf 794641)) (node (lf 7852679251) (lf 1130537662458789992) (lf 7852679251) (lf 7852679251))) (node (node (lf 1286299) (lf 864777994370547742) (lf 1286299) (lf 1286299)) (node (lf 516147) (lf 8264952078723155656732) (lf 516147) (lf 516147)) (node (lf 761883) (lf 1135019264605536332) (lf 761883) (lf 761883)) (node (lf 1908921) (lf 7231790286609372577804) (lf 1908921) (lf 1908921))) (node (node (lf 10847144912193109418018) (lf 918839888039215168) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 175926223028284) (lf 7822284265248361283614) (lf 175926223028284) (lf 175926223028284)) (node (lf 827427) (lf 96767426281486) (lf 827427) (lf 827427)) (node (lf 3211535) (lf 9076689875064563744782) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548883) (lf 3490079) (lf 8560036929110215540756) (lf 548883)) (node (lf 11879620745) (lf 1008916278633300040) (lf 11879620745) (lf 11879620745)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1062934734143586324) (lf 1876069) (lf 1876069))) (node (node (lf 42333143965709) (lf 3440987) (lf 1044931881579905060) (lf 42333143965709)) (node (lf 97318524477583) (lf 86866653331472) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 9371846805035894243374) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 138004682637422) (lf 8389501029) (lf 8389501029))) (node (node (lf 117110136348821) (lf 112161125400592) (lf 8707908139066776682552) (lf 117110136348821)) (node (lf 30239992635415) (lf 954875276826345488) (lf 30239992635415) (lf 30239992635415)) (node (lf 102762974726248130400518164) (lf 8265105215404137693238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549861) (lf 8559955857719852957704) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551960982613777399822) (lf 954857684640227372) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575917) (lf 7822338307344378200092) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 9298167936022699835476) (lf 1810525) (lf 1810525)) (node (lf 14093884496544902529086) (lf 1062946278478807052) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 9076861015148939018260) (lf 4630585349)) (node (lf 3154485291) (lf 1144026463994478659) (lf 3154485291) (lf 3154485291)) (node (lf 8412634141899923931268) (lf 9297969755648862617644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1130534358420930582) (lf 15906676933) (lf 15906676933))) (node (node (lf 918828892453707914) (lf 3211625) (lf 8781532974780047196196) (lf 918828892453707914)) (node (lf 11879702701) (lf 1135001672419213328) (lf 11879702701) (lf 11879702701)) (node (lf 130305886822541) (lf 9372080992216517935150) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 1130512371275055172) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118208171532435) (lf 138551552344080) (lf 9076843028238220197958) (lf 118208171532435)) (node (lf 135802505322647) (lf 1144037459110920208) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775720983) (lf 1144019866924728384) (lf 52232775720983) (lf 52232775720983)) (node (lf 13798732086116386258998) (lf 7305658325498614562824) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 15033958556) (lf 819754099167117364) (lf 15033958556) (lf 15033958556)) (node (lf 12684992669) (lf 9371954881531346681884) (lf 12684992669) (lf 12684992669)) (node (lf 14832803997) (lf 1130481580922486792) (lf 14832803997) (lf 14832803997)) (node (lf 17114603713) (lf 666610816082149390) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 891809493309505558) (lf 13221798021)) (node (lf 11068532857727317475340) (lf 1144030862041055299) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48933166964805) (lf 954857684640317484) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1130533259848810532) (lf 6912794663) (lf 6912794663))) (node (node (lf 10604372106) (lf 3187075) (lf 96768164036646) (lf 10604372106)) (node (lf 64324987412517) (lf 918833285130780688) (lf 64324987412517) (lf 64324987412517)) (node (lf 6510207049) (lf 7822338320538517733428) (lf 6510207049) (lf 6510207049)) (node (lf 1144045712696983726) (lf 1130537660177088582) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 5973155861) (lf 954852741669879836) (lf 5973155861) (lf 5973155861)) (node (lf 12416639157) (lf 774704903049543708) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553853078) (lf 1144024264971239496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204310323383) (lf 8707754990291166740488) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15369347237) (lf 918834390481076278) (lf 15369347237) (lf 15369347237)) (node (lf 12953575583) (lf 8264952079822667284510) (lf 12953575583) (lf 12953575583)) (node (lf 17114603743) (lf 1130534357481406472) (lf 17114603743) (lf 17114603743)) (node (lf 3482023) (lf 8781388847497343172622) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13422895236) (lf 3260743) (lf 1044917583902081046) (lf 13422895236)) (node (lf 8707655931444491223180) (lf 864776894657298448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5973286921) (lf 7379517380278345973806) (lf 5973286921) (lf 5973286921)) (node (lf 15638257865) (lf 101166881374235) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 109962102112323) (lf 1062977067220303976) (lf 14161207443)) (node (lf 103915996881045) (lf 900825483422728208) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 7822284278442500816950) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 1099008061853302892) (lf 16443662515) (lf 16443662515))) (node (node (lf 1286173) (lf 89620801503262) (lf 1286173) (lf 1286173)) (node (lf 1548467) (lf 819740899323330588) (lf 1548467) (lf 1548467)) (node (lf 104576584825608356753915930) (lf 9371900864724097204300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 6789077436038792790028) (lf 1040507) (lf 1040507))) (node (node (lf 12282355879) (lf 954868685058244672) (lf 12282355879) (lf 12282355879)) (node (lf 1581247) (lf 7822320294045380313118) (lf 1581247) (lf 1581247)) (node (lf 106994141370981130044981282) (lf 137998239465486) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522835) (lf 9076861011850404134926) (lf 3522835) (lf 3522835))))) (node (node (node (node (lf 1335429) (lf 3260709) (lf 1071953478270435348) (lf 1335429)) (node (lf 15637717129) (lf 1135017070347386952) (lf 15637717129) (lf 15637717129)) (node (lf 97926681115941660810297348) (lf 9298167906335885885470) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 1130493676490096662) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 3375457) (lf 1107982276363206692) (lf 81000834017446539126980612)) (node (lf 96218744414351) (lf 1134993975837704208) (lf 96218744414351) (lf 96218744414351)) (node (lf 5167996941) (lf 954858784151945262) (lf 5167996941) (lf 5167996941)) (node (lf 68726792233005) (lf 138005219508342) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954862087519248530) (lf 5235040272) (lf 891820484265033796) (lf 954862087519248530)) (node (lf 65424633159703) (lf 116553870327824) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206597) (lf 9372080996614564446262) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547829) (lf 6051207670890045292552) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095695) (lf 1008913530458210348) (lf 12819095695) (lf 12819095695)) (node (lf 4094074909) (lf 954848888547295260) (lf 4094074909) (lf 4094074909)) (node (lf 6241820749) (lf 9371954913417183887446) (lf 6241820749) (lf 6241820749)) (node (lf 17114783983) (lf 882782498684698636) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 2483200005) (lf 3506479) (lf 7231862349700968775702) (lf 2483200005)) (node (lf 11611234443) (lf 123156241842254) (lf 11611234443) (lf 11611234443)) (node (lf 98531217821735768226848834) (lf 8264961094718503436332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 1130494776941264932) (lf 15369543845) (lf 15369543845))) (node (node (lf 17043571204107) (lf 3285391) (lf 8707755005684329529380) (lf 17043571204107)) (node (lf 105564995961004) (lf 864786790262095888) (lf 105564995961004) (lf 105564995961004)) (node (lf 1062970472097464460) (lf 8264961099116549947444) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449960495) (lf 1130531062973005892) (lf 7449960495) (lf 7449960495))) (node (node (lf 117658348609682) (lf 783715955829489692) (lf 1108015258624950360) (lf 117658348609682)) (node (lf 9076653869361651925142) (lf 6641539521041959993372) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 9298122889031309770816) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577880279) (lf 1062946278210371592) (lf 16577880279) (lf 16577880279))) (node (node (lf 417827) (lf 918833290969448500) (lf 417827) (lf 417827)) (node (lf 4362592311) (lf 7379472335485979164702) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 1843393) (lf 6789077437138304417806) (lf 1843393) (lf 1843393)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 1071953478404653078) (lf 2617319431)) (node (lf 130304007577771) (lf 1144031961552699459) (lf 130304007577771) (lf 130304007577771)) (node (lf 7047028807) (lf 1144008871808450604) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 96768164585510) (lf 15638257831) (lf 15638257831))) (node (node (lf 9346855575561) (lf 3416479) (lf 101166881636408) (lf 9346855575561)) (node (lf 64324987297813) (lf 1008905279020367888) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510206993) (lf 1008905279020580916) (lf 6510206993) (lf 6510206993)) (node (lf 1144045712696983726) (lf 129752774836312) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1261056277933637652) (lf 1008913529384468508) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 12953526453) (lf 6715398554930970476572) (lf 12953526453) (lf 12953526453)) (node (lf 6510288983) (lf 9298122893429356281928) (lf 6510288983) (lf 6510288983)) (node (lf 16577896681) (lf 1098953083654438920) (lf 16577896681) (lf 16577896681))) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325175) (lf 7379517371482252951582) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 96767426265100) (lf 17114587295) (lf 17114587295)) (node (lf 3211529) (lf 882802293517877262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11476770955) (lf 3178833) (lf 792724804888477732) (lf 11476770955)) (node (lf 1433647) (lf 954848888546885648) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 9297978763947629002798) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925227) (lf 107763951951940) (lf 1925227) (lf 1925227))) (node (node (lf 1946329107) (lf 89620801110032) (lf 1108015262517346412) (lf 1946329107)) (node (lf 9002857885867424759972) (lf 963875879145439248) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 9298059833138968330294) (lf 16309215443) (lf 16309215443)) (node (lf 9224480056519836713138) (lf 1130538762373087342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606860) (lf 1008913529518686238) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564851) (lf 7379562406379015110684) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9371954907919625748556) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 6125057699778824273932) (lf 2056435) (lf 2056435))) (node (node (lf 1035927981531652258) (lf 1008911880586788928) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12953526449) (lf 918821190637289502) (lf 12953526449) (lf 12953526449)) (node (lf 1876163) (lf 1130493676355878932) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 675621313871790100) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 9002839851673342902292) (lf 1597579)) (node (lf 15637880969) (lf 112161125417036) (lf 15637880969) (lf 15637880969)) (node (lf 112713432342661) (lf 783720898397323308) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 828747553654112278) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835723) (lf 3514795) (lf 8560118002699601379364) (lf 112711552835723)) (node (lf 131404458746023) (lf 819749693805658128) (lf 131404458746023) (lf 131404458746023)) (node (lf 6241755149) (lf 1144009971320078382) (lf 6241755149) (lf 6241755149)) (node (lf 139104127590605) (lf 1130531062167699512) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1237015) (lf 117658683621392) (lf 1062957271447437380) (lf 1237015)) (node (lf 93696104730989123407757334) (lf 139646433083408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 9371846814931498893376) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 7305586267904576503816) (lf 2023543) (lf 2023543))) (node (node (lf 15100797085) (lf 864786796906020910) (lf 15100797085) (lf 15100797085)) (node (lf 8389107741) (lf 1144000075715428380) (lf 8389107741) (lf 8389107741)) (node (lf 6241755165) (lf 137998641618964) (lf 6241755165) (lf 6241755165)) (node (lf 17114718399) (lf 1044912086343942156) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 10000343173) (lf 3408183) (lf 8707601875600417259542) (lf 10000343173)) (node (lf 15771984011) (lf 138546787237955) (lf 15771984011) (lf 15771984011)) (node (lf 127008023060679) (lf 7527172396562072010796) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 1130504672546062372) (lf 7986815079) (lf 7986815079))) (node (node (lf 43433863553039) (lf 3195253) (lf 1062939679261392932) (lf 43433863553039)) (node (lf 12282405043) (lf 954858784151683088) (lf 12282405043) (lf 12282405043)) (node (lf 5302181903) (lf 9298023803242437673012) (lf 5302181903) (lf 5302181903)) (node (lf 8523735087) (lf 1130538759554515012) (lf 8523735087) (lf 8523735087))) (node (node (lf 1543675913) (lf 864776894858919964) (lf 1543675913) (lf 1543675913)) (node (lf 1515577) (lf 7895918118056491204636) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 7822338331533634011208) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 8560117987306438590472) (lf 17114783927) (lf 17114783927))) (node (node (lf 1466531) (lf 1008905283517022260) (lf 1466531) (lf 1466531)) (node (lf 4228309039) (lf 9371720695450234617886) (lf 4228309039) (lf 4228309039)) (node (lf 6510338079) (lf 1130511267736879112) (lf 6510338079) (lf 6510338079)) (node (lf 3195139) (lf 6125057700878335901710) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 828744800714293270) (lf 4764852231)) (node (lf 130304007577765) (lf 1144037463741677664) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 1130512369261789222) (lf 16577781959) (lf 16577781959))) (node (node (lf 1224988445433233416) (lf 3539325) (lf 107763951403076) (lf 1224988445433233416)) (node (lf 101716973740181) (lf 900819985864507408) (lf 101716973740181) (lf 101716973740181)) (node (lf 630801) (lf 9298113875234985246772) (lf 630801) (lf 630801)) (node (lf 893033) (lf 138005219033176) (lf 893033) (lf 893033))) (node (node (lf 237595) (lf 783715955963707422) (lf 237595) (lf 237595)) (node (lf 516157) (lf 9297942725255005323292) (lf 516157) (lf 516157)) (node (lf 6510288969) (lf 9372081006510169096264) (lf 6510288969) (lf 6510288969)) (node (lf 16577798329) (lf 6051171644292049518604) (lf 16577798329) (lf 16577798329))) (node (node (lf 1368103) (lf 1144014369366499382) (lf 1368103) (lf 1368103)) (node (lf 1581121) (lf 9371765731446508404766) (lf 1581121) (lf 1581121)) (node (lf 1843421) (lf 1130531059214909452) (lf 1843421) (lf 1843421)) (node (lf 3195149) (lf 1071953477867782158) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13624500363) (lf 3539285) (lf 747687704002871332) (lf 13624500363)) (node (lf 61026049777679) (lf 1144000075715018768) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514207752328) (lf 8265006131814288850990) (lf 110514207752328) (lf 110514207752328)) (node (lf 15906726059) (lf 11812429912) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704687637) (lf 98966985670672) (lf 882806687940509752) (lf 5704687637)) (node (lf 9002857885867424645268) (lf 918844280247222288) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1744981) (lf 8265060179407863906358) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 6789041405042750504968) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14832345237) (lf 810742501865848876) (lf 14832345237) (lf 14832345237)) (node (lf 1466539) (lf 8265006121918684200988) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 1144030862041055310) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 7305649320498383061004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 15637733541) (lf 1144019869408149568) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 9371864810638310735902) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 96766956363796) (lf 1892547) (lf 1892547)) (node (lf 3440925) (lf 792723704303091732) (lf 3440925) (lf 3440925)))))))
set_option maxRecDepth 524288 in
private def p34267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b22968c78b259f09dc36952cd90421fa646387e8a597005409a52c98c8601840f544418812110217fc1d102220bee17f836f05f54b1e2ea854a984b30bc65f839d184930be1c9838d071e30ba7c6c0e702251ac67c686dd1f211ab635885f30d594b162d284baa5871db42ce809124861a5c12892c191b620b645d882ca57f190433452bd845e0a1a95dc63703b94ae6198832704454ade289858ca56b01d405441f787aa0f640fb52b3880e18dc0ee8105021e009404e8432a5630f4c19952af81ce04da956c62f095e1ac2955c4d909ce137c6b2515d850e1dbc8ae52a98c5e46ca0e2c1b1006609240e252a781ce0462952c10f05f14a8e03a80cca54301d4056529f83764a7633081f6a47b0f3491e529b81a208dc03a8272a533101c2d185a50865212e1b5885b10954a5e18d929591ce21064668840a5271dd48cb529180ea02aa947c16d02ce02aa946c4f30ded22fe38088af11a222fa945c075019d4a260de8237004949ce02c9272a50f0c2c0f552858c9e10ee200843aa5071004032843ca503205c460c8b7118149fe15f838aa4fb013408a527b837619743065279a2c61f5293bc1b90c19204e035881311a21f5a93ad163115921de92f8876a4e7100421d927180d621a446787d4a4df12fc580526d9d520b44709526b91b221f6466887ca4d318343bb86f10b19499e1b5884f11c6211a46ac3b907c51f2e46a87cb24cb22642ed526387261dfa20ac3ff08293d9e019803b1ecd49862008436a4bf233c434525d8af2162c259525b836207123bfc76d0efd4966037822aa4af1db41cc877e8ddb1ddc376525587fe18542318414a4a71b44928c23507151bb6376858ca49f0b4430b8037038d493630a84670cd1492e11a807b019902ce0738114815f02bc00980b2a48349042ed52498b56106c259524782c20f04091818ca48b05841e280c3031d487e1dc921ea4870e7434b8782a4830f9c91fc89d113e215a91ec23505620aa208ec7730b5a1c443c441178a761f34405400b822e005408e4005801600143e0c49d01291efe00887c10f7d48ee3408492a473238444b47f9919a1fe2224c4090a8a197c224523787b61e8a91ac629085548ce30b81c48a2f1b4433d82728a23144428b858ca4631cc42f18668a45f0644916c1372457006c06751fb835a16a40d24009801200048fd5229858e0e2a913c5ab096d489638c8768a4470afc19a521b8322486c0665221809a046290fc39307cd487628e8118a437006c09b5219919e22b2442c1671109485e0738138a42b0e3c8a247a38eea1e8a422c8b71089484e20381b9009e0092461c4f10b191f163e288c2a423480c457520f8c6e013c217520d8b6606ba905c89510c948260c89207826a481600d80cca407234440952018322034a8ffc65523e947f6074838aa3d3012c1798118903706448f447c98f92206a040c16d010147ee30a8669236e105a444c8b7111147e603e80ce910b16341ba8184900f221440350fb8c7a18fc87d44438812110a8fbd1cf090547d62048444a3e7196c33182a4a3c310248f051f185c618d4377871ca3df073401251ed8b42165463251d7a3ae201a8f5c6b305511df63b6877ca3d3033c00d8134a3cf19ec36651e587f641328f1c77503ee197433087a2a3c3198c22251df837607da8eec0ed0269476e0738134a3b305bc0d751d791c6225a8eac10d020e00928e9c5ab0a41474632f91cf881211228e6c4090cc611228e5c1bb0cc607da8e4c7ab0f5a1e9469c47e1918e1f823f9c8b70fe5471e2d284b290bf234442f488191c622028e2c7fd113120ae46b882a910b238c4694883913e22123e6c7cd1105470e4328895103147061d19194a37f19d4243488790be234444351bd907623343ff51bb8012000430a8415237319a48dbc85f11a222ba8dac16902da033a8d9c67b0d5146c641d88cd11b146be32c86cca35b08d415251ab8a2a16328d4c5fd0c061b328d3c5f10be61b328d2c7d111b9468e0418689232946861e48bd69173044421485288f9f1f3c45c5179873645e28cfc8e111a546763b785c70d7a1e328cdc33d23330dfc1565197837a06fc1c551938ede171c1de86bd23260f928cac23504e145163b79144a327200c3c951458d7a45128c8c48f0b19463e3b983b10d4a1e228b3c76d22cd463600980cea2d30edc8b4518b90a21ff646b87fca31345b41f1518783960ea41354c4587260e3c622518585b6460e428883991ae20e28c0c40b081a16328bfc4eb0a7545f607a86f90a4545ee3498250a2f316843498782a2ef0afc8b8517587260e445c45173817a17248a95171846a0ea41c5516f82be16840ba516da2aa21428b5c3a9039609ca8b4c2bb0635459e2d08780a2cb18cc2185163919e207236ac80307d11b4e36985fb0da945865f0915f817a4532451c8ed10b30f8c3e9c7d310b11ef63de88a30bdd45763c9915b91d220d645d88349063238c418515981ce00928abc4f10a45455646b88d4a29b1dbc8a6515382c20eec1f3818f22a3213c8a7c8e3100d45362e481610d7a0f243c9818f229723ac407c89f101d238647188e0a293020c1385147875209b28a2c3bd0b8e1e4c8a1c3e710072384471884e8fd70e440af83e7011a215c0bb87d18fa2200a1f5c7fd11ae1faa1f4c3eb06be0fa28a0c48d096144fe1a283b707d1) (ReplayFast.packedGroup 6 0x42aa97ac079094e48ea96cd07725b24b0c7ff92f38602485a96cd39508023f0483b8f7903664a149618073006221cc18092f30f8d4b4e8a7818ca59b190421d52c3a50a4ace97492f8a487127492a5233a166053c80251e388ae113485548d791ae4a128dcc62f085d45ee4729179a2aa223a8b4c49d006a18548dc925491c712fc25e8fce8193032496681e891af21cc41381e891a32344859844d215123462308455214d233e32a8440919b46049b3470188d21c02464c1b92565231e32193708c8f191c97a48bd873a4b0a45dc1bb23c522e61ce917a916f116c9ad48ab86164ce22f3c0610bcd1bae20386ea9153019499048a788024b4a44fc065267d22760d89232912b1db492148938b5622e20bac15f02e906260b08188831f05840c747858eda1e120e1c1b1038507260d881c8838f06c40e3417782be05da0bcc15f02f105c60af817082e7057c0b9441187fe1042209c3ff082510661ff841891230d048b4418d82c206320c5c161031507b60d981ec83cb06cc0f2443d880210f20f4c1b303d1079e0d981e68f1f1dbc3c747958ede1e523c8c76f0f211e363b7878c911f1db48bc47818eda1e0221cc40108711e0e3b687828f271dbc3c9485b88ce4b62072c85b01c9201642d88048fdf227c3f7484d913e22723e3c84d0f8d1f8e42687e28fb721343ed47c3912a1f0a438c89510e11fb645d87ec8dd32334374483b919a20ea3ddc8d70f750dae46b836a9093238c424483d91c620f2277c8b709dd223645b88c88917231c24547df91a21f7a008c8cf00211ba645e86e88bdf22ac2f7488b915217ba43cc8a70bdd15be449856e90eb223c2b74849911615ba3f7c8910add1eee446856e89df21e4277448b90ea122a1b5c84906d503963f780e480231eec00847c38f8600423e3c7c700214e6630186a8a72f193c03284bf08754c5632d8440a5f3019497c52bb88ba4c520fbc1bb03ed4a360dc92ba8c3b1ddc94641c58c3a0712942c06525093d9e01b8f66a477102c91d52458b92491291ac407246903ce0b580f28def1ddc37b4241837a0902249c40b092506160b3818483bb06e40ee442d880e10b2219c40708651a1e3bc8686859706fc16544fd881a13f20cdc16903351e263b98788a2cf0e7c8b3442f880e10ba215c4070855111e32f8446a41f101c907518f8b62463a9cac05f00ca3efa9c9c37f06f20cd29c8c133271f07bc06944378c82100496f8436a71b13c42a3538b82fe146c059537388ce4dca9c4c7110f7107ae32181b326de07aa13ac2e5071509be137837104e94e1e23b91f4a70b197c8fa52d980724b629c1c65b23e94e0631f936f25a94c7633d86a690d721ac21d5303830e06b2197c32f25d7064c09a52198c824c0c90c92be90d318bc98e481d8366190420092bf115a233c40e886925d607aa8bbc3d322ed4dee073937aa6ff0b3408c4827909a209a9bec3d903594c0e0d98401103a21a40f5930308794dee1988138a6f3123c25b5377802603429bac5d3246d4dce01c924d236e4b629b8d28726df49d4334536d913221ee46b887aa5b30ffc30a92d8a6d74bb40545369a3160f829afc40126bd4d9e376858d01de13f2956c26325594ade0bd83fd035d146628c92b6919718fc465441787fe105a9a2c1b303d54cbe0d98643265d4bd60d9934504fe4bd29b2c659260d4a7606b806aa46306ec198929c919722d44659230a6c705ec0895361895e1a9a9afc53308794d7603c858ca6b7184c95f53598cf61e5c36645418cfa163229ec5410a79111e2048545088d4d5e2d58522a673015c3269338a6ab0f2c19b535387be06923f2c8cf0fc94d460c88136a69f010c037484791c6211c1b5534d8ce618329a5c3a905f94d260538114a68f0eac1c553458c8e131c21d53438c061b429a0c3ad05e94cfe18492f8a67b00fc037533b8cea01ba222c4090caa11e42225339a50e1b94452c731114a209a294c7450671149629285730a514cae032932aa66f1d142a64431880e10c299ac5f30da14cce2c1857d0a8d4cc601e806e8bcf179c2f0932f861207aa98ec40700924c72996c2e705be0e2a995d2ef25d24a1a994c19123b54a1e0d99286a64f05ec0d253258322033a991c5ff0c020092990c401062e4b4c97c92e9a5d221c298fc4090c4a012423a931d895e10ba256c4ad094e163229ec53d0b194c6e13b80d0a63305ec02280aaa62f1cd4306531580b24bba989c67b0f0e1aa2452c84d1195219646888a50bdd1c0601785010a9e1c043e2c7c510c9231646788c4a62301d4068530f808a05ec03b825501514c361fe81aca61706cc02b92878c9a4a1a984c3ff005e105a983c67b0da14c1632886d0a60714ac980c30102714bfe3fe88088e6708f41c5472f8e6617a439752fd805e153a97dc1b30c9a0c5c0f552f98366193c0f552f784ee035297ac87125d207a2979c0e102714bc60bd804501654bbe200864b0a6210f2976c26104aa0e2a975c127087921ae42f886aa5d3225441252e784c612bc05652e58c2219a2971c6590ea64b8630186d6a5bf19a496ed25f1159153e1ff861f0a02105a2a6c54d0af6153a96dc4f10a951bae37586330c194b662818416a2cb101c8b252d7808a05ec94852d5862e4b22969c64b0a6e10f23ecc195255d0cee44a87d886730ce41bb833aa49f06c492752c98366)) (q (ReplayFast.packedGroup 6 0x19a49c088ad214a497c9cb91d121351f6602d844b0612052485590a884c70864225847704c6426c84e88a9272e429492f88ad116e1d54851426380b64cbc4128871272e4eb2002cacd000a3ecc7df8fcb04c63f1c9ca82191f86098c7e3864308963f249958fd30fb21f9c456916324be07a4942827711c61e5c97147e7a6563f4c45b87551fa11f6618092c303d6238c30886591f9a19ec39f86cc84c7190c22584771f923f149b9924d1f5222bc073885f02723f3c1808f5f2156002427f92f0800b08645668005206240d4131844b20724e5c92f88ad097e4b0c9ce903d207622dc3aa904084c70864225847723a24e92002cacd04c6001423e47a18c8210ec30a92de83271854334400584c6001410c8acd00da112c0c98e4b1c9242d4840909f217a12fc02f932b272e191c9d892c3218e21cc8628301104e04e409d81e9003603b4077827725c64bd41ee87a10fce16320c9c21900da112c0c9909b20f212fc96183010272006c97386df2141064e225819320fa41fc25f805f0c8210ec92f88ad116e4b9484288212105064e036844b2762064c85984bf25860c0409c801b25ce1b7c85f419388961f64180819302711f6602e81eb268a1f64309882510e24e5c85c88218f0e4ab20c9c06d0896006c0b580ed01de4b9c3ec8301061604ec0c9939724be22b497288b721961d5486441939c8a064c0ca92ed015202b40c184a7273d1f6602e81eb268a184441290b710e24e5a131c00504322b34036844b08ee098c83c909f2132017430a900101ce04e42f4c30103d5098e13190bd029e402407392af02f6044c09c8193057e112419a426384c638d471b907f20f6053c30a8ffd01ce4abc978817b02264c3c09c819309fe0b3415f838b25da0bc40579085092a1044431885f118222bc38285e92499098e02e86430fb242a430a90ab060204e4334801b01ce22bc131900710be00e492a47d980ba053c3ec8615104242aa3ecc7d925e6400a430c5a50961098e24a849b015a098c85f4821918e0c0409c80e70892402a3f3c18326d51f660f587d90c2642c23ecc1eb0c1e184485682630dba4c4c857400584322b34225800510422c0c3ec8b050fce41f4435907a8fcf06cc3f3886107fe429a582cf7f1eee3df49cb861524be22b495f486180e601749d887e7214e00d47b547d9889620840368861029e1f647bf8f771eca12fc073930125851f6606c80730fb241f47fe84bf00be190421d92af10da061c99c47d980ba1f9c7218e452466039c3ec8139060207ac30786130c2242e485b851d271610cc25288cc9607426c83c87e71ef52186859907f0fce3e02410d0b521023e0c3f3c05d00e6036425f9397258621b418087e90276061c063400584322b342258477160a001407392af0272061c1808b030fce036498a90048fcf21848408f8300ba01cc01a87e7018e13048e7865b21891f9e3f387e910be208420a85e12689218643093211eed218630a8fcf10be22bc334863b239d00160029169207d00161ff907f200e3e0485e81b300ba00c406c80731f9e217443080110fc203dc0025169829e3ff47b290090c8645a2582d0992152053c80180e7255e04e40c3830116094c8602e90aa96072c0c24e931580ba3e0c855c61503d52c16855907b1efa0174321934501b201cc41087e9160a031a81fd0792003427c32190009ed73f3c42e916300224d140709300960b13048e7865b215d2b365668b051ed6081c101903f210d490e30986689f9f00d49214f6b840640ca582d321159a2c147b588cf1f8e3efc3278fb300c2087c7e1889f104a21c421e85331f913dae5829321159a3dac7e750378c3e105a7e7c21f1f9e12fc819903720f240fe0a4908ca06f4eac8434fcf843e233c81c93ad21353dae10e8b059ed63f047b58fcb159a4c847d98fbf1f9e3f1c10c8fc3160a4eaa7b5c44326422b347b590330446423c8459077272e22a492f9097115a1d6484a88b721193dae2219321159a08647b59037097e41f484d8b05861213645828adf024a2a2c1ea819b0ba21354583503784324c84580933101b240147bf93ab1ef53dae10c9039207a40c481a84bf272e1904961925f115a4c5406c8f6b257e4b9430a903f10d240da98ac34507fa2bba7e7d3150dba3f3a9d8c6430c9e42d29d7c2bf05ed4eb60a490b2a6434d3c99050c38a6e430a821d03b0a62410a9d5c3092585400684c9001213e4dcc84e53a9858203ca9d3c5210b0612ca435c641097e017c01a886b248542ee299853521754e9681e9035206e410c818861500ba231a990c8d1119e4c8485484632179459628e9164a747175c0cd53a1891e02029cfce431c8a16328cdc3d323354e76184830b20854e6e9a287c310494cfe24e8414959b2b34467821d267e422c25f8fc0a6e3067c538533f959a082c10e806f002a04e41809371119e00f484592c3267e3efa9b8cacd119e01bc02188d0a6cf03647bc4acd80de00f40218027002a04e41808443159a3f2c7e38f5f1f8a490c42e916325f23efc8f1c2031f812b36221806f008600f400a81390602478c01f8acd097e4b0c99fcb01200b03647bc82031eed2c0e7bb849d20f52b3601390b51efe429c80280d900e6127492188610fc2025407d80fd159a2c0c1a6871905fd478e22191e3216a118c85353398fd2031a990c46d08c2) (q (ReplayFast.packedGroup 6 0x3f447ae8fef00a609f4893802f213201ac3eb920310be40bc2f3804b2196188c20b8acd038d179e8408fd11eba3fbc029827d224e00bc84c806b0fae480c42f902f0bce051483a80e701663f3427f90cb082e0bcc30f913c8bcf42047e88f5d1fde014c13e9127005e426403587d522c61f5c42f902f210643540058f8d09fe41d42f38416a1333fbc7e880db1eb942067e88f5d04fa4264893427da10244da13cc617005a190c02987d70faa480c8b1889d038e12ec9a282bb072a09e413e884710520942840cfef1fa23d7406d90b12262431c7d2902f009a3f447ae8fef00a601ac0a38151005a41d488a908121954596053800aa263420c86a8fd11eba3fbc02987d50676458c45991312272190c2399165268a43dc919921d222944c63ea925f210643547f790b1272e4a748985165867622cc84190d51fa23d7432184730cd1431e817804d210643547f78fd11eba49cc89c8643255a459489e8613226e11cc86352ada10643547e88f5d24e644e43218fef089643143ea916300a64d1419d88b3243a4ab488a52c38bfa4d0a90ed08321aa190c817804d061241d433480e70c2e184c865913d05e64872956d08321aa3f447ae8fef24e644e432190c521ee0cec45992330cd149ce7f78fd11eba035c014908321aa44dc94e91310c9e117425f9272a53b11d48ff523b909e0f9a919c617041a432a85fc637217d3f363118fcc8ddf1bbc1655083a10643da8f1c543239d46ae31b804f086545a603c923aa27721441f250c984820e2a841c201222a3f448418f5ca18f42f4862c02900a64a72861c0dd00d542fe0278430a17b0cec4598668a10b421489c86dd227540c6022817b25e23e3427f82cd2062105a85dc27f097542060bd80e705d2044a817d081205d42e642f88af249942de1d28184a16b01348b250b19fa23d742379136a15f05ec95a50a985a642a2856c623082942a631081c6a14f188c99f50a5891a1a1a851c2bf066d42860c89326a10b3f447ae87672109427e0c8928aa13b192402b80db04fe01ac84dd27903d142662349136a1033f448408f5ca10b4454841c151226d41f683e9074a103053489b507f88ea10ba83ec147226d1f769bb806e812f00443ee8096a0f701841849344a08721f443a503f807611440e39211257d40f615f83d3066d40ee2b8854aa07317c48fa500b8076188c80582d12063219c3e481c69fa33f4487b500b8a06105a804c53308aa10f2802c04100dd4006020826e9fa7188c92d91c3082d3f468028fd31fa240bc10e8219041e44e488a90cb0c86493c90890009fa7112c7e98fef00ba3f448179137043a44e422d86432262086410791152196493c408916303d209fc9c1913a9fa33f4489b5007861207aa7e8c03f1fa63fbc803907501ce3f44898805f00de112c10e8203041e44e486a90cb0c2e48627e8cfd3040601bc86a821d089611dc7e89138a00f08640a491149fa7087489c9007224e3f4c23391369fa7401c7e99126a00f083c865821d2272185c8038219222a080c86a934f089611dc898900100ca07ac45683091f9641d400d9218a00f190c802c20321a93f4e10e91391fa63e9410190d50c863f3c42f88af2001400e00d8118a003083c8658ffd8c2e19a27e9c6dd227643dc14a93109fa301b489391371fde43dc02e86150c86086488a90ab26e619a4184902f115e41d442f920301ce083c8658fcd8076105c0e384ff26fd12ee32181e8896b12d42ba84ba9f97193c0329163263607a27e4c2a11f8f19748ef4fc5a08614cc8614fc387aa0cda7c1c75309f61bcc0794f7b87fa06aa566c4ff059a002a21ac06326bd001621a91e3000910d6002820b000a081c21a47d98bb61eec44c44359f063dec02f84bf086a2b34225847d00863f0c9b3908f211a190421d886f24be222445686df212218bc257843309fe22dc27387d90a6215827e1cfc3213e42f47bd84bf000a052481e8b190a62053c863937b20113f0e7bd8435159a11f47c1908d1f7e001432e8f7b097e017c566844b0c8210ec92f88ad10de22342038f8303761b7c95f88b70bc6183c3ec908721224254298867b0e6218341a1870b15a93efe36e90929ef73e0c7bd908a9f6708f43064fa9a71646ac4664f83840600127c0c32502753dfe28e84329efb17ec3534f7ba39a00127bbc68300ee09027b5d0bb20713d9638c851e9ebf40cc724c149210d39162ec81ac9c87422c23c908f0dba20848494e3589364952582c3d707152c0e2ec81a691c7300c0918d0090d746a43a948218cb6473a3f3c061265d098e176851e800b2b3433a8005211e00141118acd04c6112c4109077211622a43f34821889611dc410907690c70fec0d74821a11218549c087e78eba425a131c00504c62b323ecd0970eaa4252131c2230896098c7e0903320ee0174321908b097e4e5c32392d924be424c456866925ca183c309861521224254844867b0f0e4d82131c06d089611dc1318fb31f7e3f247e286430c2a4dcc7d480e7242e0c041a681eb023213fc0044263a0ee4234844864300ba18549b981eb060240cc90b8ffe800b00141318219217a052484f4263800a0864566844b04c63efc7e180610c864cbc184882510e207ac22586151f8a11dc7e4935f1f8d098e0028acd04c6086483c814920fd098e13187d90432426430a86430896) (ReplayFast.packedGroup 6 0x5ac0b68e1b0dc61c042038089004a06ec72b47018e02098e0b581670af2161c08a82630225022670d806100a23a0c3218e7f0dc611b46eb838502d60dcc0b68407242600941358e390066185c04481471b7211dc40e8e7a811301840d9816702d223bc4a0898712d20224090812327351b8e3718e7e8f9311cc2338db9008639da371ce1b0dc600fc380c1431bf91b8e70d81471b71186e021803f1cee216c6fe44a38bf61aaa09ec6150c2e39dc0278e3881ab18fc33440519bae01442c5816b0af205b406a813d004a101c73b84b3093a39fc2038e770c0a18942bc85870d4e1e1c748851f0a02289a1bdc1511b7104f673f8dd7037238e40198373070a09ac30381bb01aa0144312837b08961aac92e93f108f639ec6dc8059027a03743ea806a86f706ec72b81b91c720dcc1c2826b0c0e18941bd83810d561aa492e84310e223a443b3875b1ce20cd417b8e9505a60c2c4d7413d8376395c032864f02d605a48b1925f086a10f470d852b027a0c0497c441982d605b499140d5883239dc30d8db91cfe11a40138017003201443128dd724ba127406a84a30cf6183435386e30ef61c1c74886778c3e1c02251ce7f1cee0ffc31285790702161c74687610eb63a4428f86f71d2a187c280854f0dca18343228a2110ba19dc3de40d58c36106432a80d51cf611fc25140d5870a0dec0b681690ca2195c15280d48c37106473f8e77008238e4311803f1bfa0dcc1c2826b1bae059c2bc85870a06148492e849d169a2e3c0468b0e8a0f05346fe44a39b7211646eb80dd24de379a028c91100a239dc20cc0431b72013420c40519bae3a244888051049238e4020804b1b7210666fe814d1cfd01462bc858b081e12e46eb8e89094624441b9838504e20144020804b1b7237f420c814b1ce1106620c8dfd05d6262c61444199bfa103c2bc85871d22149c28340518af2162c20784b91bae3a24251861b1222009c1b9838504e238e45a680510f92106408882ed18963a442808e7e8f9336e471c84a30c36071440c822b24161054225845323fe39ea20cc4a30c36059c00584ff0832219c3e481c4969b38e40b38b4d004e00fc6fe80fb02ce072440c920b27e610625a5caa31696023c61f53f7a36a37ca9f9c0fd1699475e251846b0829262e0b380fb1699141e2838c4a928f16fc8eb491186e60e14138858b0af23a246eb8911096e38e412484a127e524466eb8e8906e60e14138858b02d6059c2bc816d0372484c01284b91cee128c4c58947011a24429fac3bb07c94fce0b5816d1312262c01253f188ee11d411250bda17a01aa9f7c12503154fb60498176a7d710342048548a7d318bc316851ea7cf17543a281330a954f961db831927c70f944208852a7c31de4340858ca7bf06f40dd82a2a7bb165484253db825e00929ecc4f10a414f5e17982aaa7ab08ec15453d3880e102c258515d845e02fc8ae53d1890e11fc32a91cea2bb0f1c363915ca79f16549e391c50bb54f360c290b509694f2e0518184a793160c2be854aa3af063c129d1d70bb5093e1298363049d4f1e1cd808d02ed1fbe3b687eea4d7166437f878524d64f0a9e2c67d09254f0e27585550a1545a68b4858ca7830e3c99c43798c5a1aa4301871c855718d40ee42a785560de415353bf83de0ce29dec71f06691fbe3f78782a77707bc9dcd39305494ede31581dca76b200c3c853b390620a029d8c4f901e54c5698a88d8a75b1afc9d2c3c90b961e4a86ac0f521a94b862fe92e0a73b16743c153958de213f29c5c32523b54e063798fd0a3d702d48f5537f8e260bda9b5c28726c3203c41b535f83de0a929a1c6350c621e2299cc22f04a14cbe34b859d0f094c864709126912b167444a531b8dfe420a98ac87d0a154c4e08f853aa61f0ef43c853018cf618b435351278b8e449a97ac3990dfe1e02979c8830a754bb62e483c9224d4b9e35f8792a5bf0afc17c52d98afa12da956c62f08611fbe3f788dca53b46243c052958e3e047c19c527387c648ce8b68782a43b160c25b51b18636459694a8790a1070e648418780a27b210440551398c6610ba89bc8e10f2544c616284f501e521fe402887ea24f1af43c95125873e16843448782a22b072c17b50f789e2152286ac6f905f1432e07a82fa90d7196443550c787921e44858d14b031d42663638792a10b03ec0ba5083a3620b6a840c37f04d905e60418178a0fb1ca43c850498576211a3fbc7f702a5220e44188ea8fef1ff43fb4acd80962b32797c11f0e3e0cda78cc1ef0545015602a8f2f00ca018c78c4f2f80aa3cbc0308f1e80ab015402b8059209141d623c88cea06f189c3149124a05f00ec85491c30a9d3fbe32781e89fa303a41654fa5a2ca07727aec191240a04f2566c0eb0225064e84281931fa23d7487b829501a6064483e45e78c86015c25d934505760efc2f347df877e08bc2f3c36b10660a1a13ec507206d064e8408fd11eba3fbc029827d224e00bc84c806b067622cc56685e7032644e22f3cfd11eba3fbc029908104fa449c017909900d6179c3eb885f0fbd2b362f390811fa23d747f7805304fa449c017909900d61f5c42f908321aa190c89c87df9fa23d740178765226e153c89e47c18c8649322f3d1150bce42047e88f5d1fde014c13e9127005e426403587d70fbe40bc0b7817b1f4a01cc3e045e7a102)))) (q (q (ReplayFast.packedGroup 6 0x3ff40c6871f023e152a83dc59f27d940de907886904d540c6086818491970afc08788ca9ffb0f243c84fcd873e16843fe915502ea43548b34f7f8b3203f41cf81749e3307bc9584ef38b8641f2777c38f07c13bae2cd93c69dc3172c8a788e1031a0c343c84e1b8b3e386a76bc10f0e32148a763c2c11ced3b062dc85950bb5045e08b818c9d7323843c9878f0ada0c444234eb58b8a04940c64eb187864682756c5db24721e42750c55322fd3a261e98f189d0712242cb856e9cff0dfc1b78e7b839609b273bc2a900ea0092732c3a91cc939c61d4835b0396399684091149caf16840bb4e4d8a623eea715c04d0a324ab270dc08f02ed383e39d93169bfb0bd408292889be70f749d14de1894a12ac2c64dd78c5a022218fc6410c2a4afc01788af115a217c92f84170aaa1b8a18ec31f06ce0c726e5c0e90ddd12ee02b84ba9b73217c9018fcc9b4b01347bf4a1f886a4ba483d441982d605b420c4a058cf6250632d86cc91af0b5c0e3475f897a4a12323c5d90f7102c69b781e8804f009c0588db884c7098c76084611d59098e22684551d6102c632380c50ebe112c028928f095e031405882628ebf4cc40284647807a0142283c06511ad098e71c8e770076098a0f2c0650c8d04f601d862324b502c60b3816d0ebd009e02880c5027a009c0f280b11cf611644348e7704c703140b3816d015602a424a824304d238e43118262804f00a40138dd684c710548e1925a827b02c4033847f00a203140f2813c816310240f280b1018a05ac0b68051004a009c98f8e77128239fc13181471c35098e73f8e77037238e4311805104c639c480590311bf9098e73f82630a0d25062348e7e83cb01440228dfd0162052c0f248d78c9e235a409c6a7014a1aa22bcc0ff01fa29aa058c0c500a202c422588691cae02c402880c5089621a475a84691da502c60588e82883306e40238024827b12bc94740b180a2204c05880490832011c0228e391cee04f46fe89411bce014c03587d710be480c2bc8416928305a4945441982d2036c9458de6816301444098941018a059c0b680a90162470c20c4941a51e0142409c051004e03123afc269015115e607f81c68833125425792551ced02c6062824304d2227471c402782ce05b4013802f005a39dc71c84af04d202c213cc6150829097632d86d083cb1d9c738415d8cba0a44983412982d605b430286070049046e01f8114818b05ac0b680c51bc246d46f98579080e012408d815d1d8e12fc0f2825d004a281410e812884bb046c2bc8941089646d46f9815d1d8e12fc02f811b0af211ec7708641087621cc4138169037624544b78e65017607a20f2c0c51bc209741c283730ebd05762bc80c51bc2012408d8477083247d208dc0c51bc215e40248407236a37cc12e8e4d1b4a05746e5802d01b6014c3f28e6503ca3a8408d806b0fae1f5413c920322c63b8485492871dde1d5c77941e59b9607942bc8407018a378402487e51cca372c74491b51be6014c06d825d1c9a00b46d2815d00d609e410d8ee08fcb05ac0b681bb0049178601e80aa8af315e42c584b11d7246d46f9825d1c9a03146f085e1251e090c01e8dcb01b6119402986230076204c92d475f84da17862c581670af205b405780a9009212c212ec0c51bc2011c0b3816d1d120974054411b83ca372a062d3f70b1615e404184b702d605b406c80c51b96046c26084bf1dd63b1c204865b0bc247d475c849d00da243c01245e18086250423b85f9085d04a622b8ee0823703146e580d90b1615e404184b702363ae424e8b0c8237020c1c2816b06e6059c0b689412426252450f827301262632062c08300a204a475080c5005205ac0b381e503f208148628e4d1dc21f5c30b885f2406071c85390a9249e0b3475c8eef1c1e013428e811a82530804062c1e5218a49e403980d900a639940948e2b036600a486287d70faa0cec42f920324be031445993971d8e3a242f09345259217ac3268ee10f7e064c071875f1c1e3a843f282111c991f962c58579010612dc85390a91d7240dc026907e8bc30c240f183171d42064c3af8ee1041a3ff472641299cca00a402981e5218a1f5c3ea885f24be4e5c76385e122c64d1418081288bc31784321864d1dc23bcc2238475267e3ae20f2c46f1dad04a60b581690269032613f864909820322062c1b30fca458c0f481e5018a17ac09480109d2b172c0c74e918b420e7c3c14e8da2a20f9272bc46b08e63ac2625c24d185320b442a4b4d82ce05a40d24a278cb64c1a510c3fb0349262e07f926a930f11dc9c149698cf64c124a0c16b02da101c021802492232bfc5388093154506a60b38169035123be0b38169034d232e1a782f890cf012c9eb485d80b249c495d485b8cb24d6240ec04d1f191f2690880d48dc7016421e437b82d6059c0258114811319ec93d40519cfe0224738837b00a202243718701837206ec11146e380a23a0c73f80891ce211b4371816b02da0094203840908fa01447418e7f011239c4236806f0dc7010c020803f1cee38e48058dfc8c37101c2048482811339fc0288e8302d605a40448137026a0c0419283271cae3a5437187c9027a07ac06a8057115e36e442f861a8dc7161c2c0854708123a54321852b02d605b40b4846d004a06e471c861703d6232c02e88271bce4bdc0f340899cfe) (ReplayFast.packedGroup 6 0xdee17c82f706f60e2a3ced323189a5014a1b461b87261c2ca1788df0fa6487c61089ab0d264ba430680c516ba1a0c9a341298f3a1e7c3cb8775025219d41c9942707ce21448aa861b0ed1375e35380452691186e37c871928161e02094c3a9057e0cdc19a81cb201219d417a87190e1604a430d82031f5104a632e81bb1bae183411c838b04e601140944fa981ce19d4115806d022a059c1c59289081a102c20485471f5129461a28cfe835749ac3dc93ef285a06aca1f473b8f06383c2c79180835706b439f873b0eb61d549ba81ab07b650ec0e982fb14a251361bf837105ed29468e78a510c5e5052a25c0cb004929460e985f90bee18e4212848504062944156543b8bf217dc0e982fb045601b490b8df314a3032ca1d81ae835705a40d583db0eea39ec39f93752896008c302899713b2294409c86a90d260d140939062a8971cd439d875b0eaa1e649ba83db0eea383ca258e0f047a4294a2981aea8971ab433e944b09565052a25c1690b1a06bc1d5931f1f660b0427e4d0f9a1e04945ed542f8df21c64a1754438b321e0aa1cc2c30ded50be3bf87810d26166462c526b8f724fbca1686c903561e5c9359409a8861aa2935c7b927de50b43cb926b274719c4a25526b8f724fbca1687970d921b2c0d583db0eea49ac9d193f18cea1da29d1c3930df21c2c93b8693018a1dfc73d88df0c1a1f4c4ec92fd876e0f9a93bc993132e1832935c79707b60afc19a829903561dd4a038693018a49aa91bc345186d39ee4c9919725d20eac4aa45818d2631320d5d27703560ea497e8e7b0d461a7434483930eea4fc439d92370b0245dca1783e710a245543c1877f0b321be4a044e7b8d461a749ba8e7aa5fb4bf41c99439046a4e8c3ba83db289a4fc4335873b246e16048bb942f07ce21448aa87690df21c643c091670b322e829f8d3f107b61dd4a2892370eaa51629f8c97727e2172451d545987520f6c3ba94491c1e0e040dc82f6a8a316042db93f1289150e611a93a326ea0ea473dc3db0eea05a4a0791970eb61cec7078407282906ae93b8e7b035617c4317862526ea50520d5d2771cf61a9c2fd867d28b206ac9ba877502ce45dca2885b7246e1d543ad945528715146a17839307ce21448aa94512646454c05e8d64a8b34dd43ba81690bae503c3aa875b282a50e428c945783960beaa2ac3a9021e16bc0c2826905f54dd639e93749ae34c8c6b84e7b855e39eaa29c75b0e761cf470786870b063b5ca1cd415287210caa28d32317f54fc61c98a3b27e225da73dc235075239eaa27c2c100494bf60ec86710e2e4bf2a26c2350752059c2d980a722e209cc1708184a4ef1b2436583db0eea1e5c93b54438c5a18943b452778752510ca2687610ce251242c383810dee49dc17b544d83525124a25c7170ed151261d49171232e0b0c30654478b3a51162cc8d6aa887136451d53f38b564fca9b5d245078a4daaa20c281061e0622a1fd40f035950f62d98184a7fb020c0c2474f8e9e4ff2a1dc105004950e6a0a8043239e1212a1bcd6b112a3162a1ac3dd035950ce02484869f67465c7d9838aa863340c05e8bdaa85f0eec1db8bdaa84f0ee4a13542d86b64fbaa15d18b07d150a692592a3230d509e1db8c74a84b0b0c1c554238176063a947d28f05f950867469246a83f4604944541d809210ca378c6f10c19506e26c8d2aa833175c0d6541789be3492a0ad1cf08f95026a04931f035d504e20d84b0a82302f42e4818ea67f16ac99f540f8bae0f743d1540d8f06502e2cc940989b235eaa03c4d918a550162cc86930f05500e0878184a8030e4c99153ff8d96183216ec2dd04e54ff63a4860ca4df1a5c93748b5847242923f1c6690fc622d29fdc6f925e94fe62e2818ea7ef0eec0c753f388364d6428f53f1817a454a9f7c4d919ad4fb61d780a704e14f5e05d812303114e8e36490a4a73b0e4c44a88bd11be0da43e983e6a7370f541c5536f825617140c653598b0612c299fc1af265f0ea408780a703094c8e348939ca63f043c97a53178b424f1a982c6b305054bf620e8638a5ef03d497ac41b0a494ba644785a1234a4f1a92ac39314be297438c87170e1649546c888dd11be1f443e9921f07ce32b41da83bb076e306468a8169057e4b9c3bc867f22ee0e2c63383ab1dd62eba973c60d24e207d419a52c983a61832947c37f04e54a361708272a4ab1be438c92550f0149e617a81c1049d49c639c87430c1949be0488250a4d74d1c0d7525d83820ae417b4fc3857e3f0a92ac5991b2148e60e5822aa42716cc9e64fa5808a3e9218fc451063d287e3278a1e81930174064485d88ba217281fc623207d484623390aa8f4311443d048c9809a2322465c7191195482e1e392e69daf16bc76b4ea18b723a828aec61301a9235e31088d693170e644c551158b8e4572863c5c527dd42ee2e590c6a10b0e5c842500987524452031c06320113f4e02b90ba8ee300ec7e940e582c60392277c40509dd1ba63b886e88917100c245507b873641ea7fec5cb1ff93bce1e18ef29caf0e7c72b50ad807642b27f7c0651fdd46862cc92f484fb11a497e4039807209f286ac65b23c543161ce932e914f018c45350a7a312495a6e5c2e51b9536963198da48fcb10243f25081809e4a3283fc77302ce0ecc3c4869f0d32163427b860ca0fb0f248a788e10b96)) (q (ReplayFast.packedGroup 6 0x506a872c0a121c94386a4a81389ccb210418e4de7807a09aa313c2551a720fec31348378f5a366a3a7c235054646b405a86b31ce23a52313c2551a72296c52c8e65182e189c6cd83c921f5189e12a8d39056a43841e58e650396296c3ba91c9044207bc87082bf2012072c12a8d39056a296c73283cb07521dd48e4822b0c4e08840ef8c1714b232ac1e280bb2852379ca31838b0e9e08b419b8281023e20da8e4c1cb07520afc17a803f034e059c0829289071543867328c1714b6296412a8d391a260f048708d9b21f73cb465583cd056a08d48c381cb24b208d48c3803d0396069c872c3a902f6026ca2782f4a1c309548e44e6584aa34e452d8a5902d20f3c6b88e649f8f3e2c79a80d71fb5399612a8d39056a0f3c0e58a5b14b23f1c110822b0cae1d84804944d05f60b0c1609187008a399473b91de9f8f095469c82b5079e1eb452d8a5924aa095469c82b50f5a366c0e58243059a32ac35f8fc70cea13946ad4fc78446472c7e3929f21ca43c484990fb207e185c87081c30086480c03788af279b112c3344d71857e40241d494610e1635c296cc235230e072c92a925984561d8480482fb05860b040228e651ced495611a9187007a4cec11a918703960ea41368169044607c48f38e771d8e504ca3094630eee18328b5d29f044539960e586730cda1d84306867b1cc93d0e6cd8c171e5b1afca118e71a2964e926b8d4630c1a49c40f9833484ab0f7c12a944089a70f6ca43425589a635c412a81af0f72059c1d4877507b645c416f943d255535c6166812904aa08d40d781670752072c157826d230e029c05092590c4a1a9c3bc86050c0e19ec763917120120f6c92a48d98b86482a12ac25509a71e2c3dc4255835e0ea416681290396095415f834d20120bd407a810f0726134c46c88df0ff21f4c90f83e7195a322c65083b500d2157439f92d902a9134e37c87810efe163c2ce85990d1235ac05393cc84ab0b340948255068a33d42698d028e77047c6f94255a84e0e4c1f0885122aa06bc12a835b03960ea43dc81ad0bae0f7445d82230ec239c4a269455288d09561ad942707260f8442987f910a24554427883d229e072c1668129035e059c1d482550e76019c3dc80690eea283c50893d72646175c1ee8d4111760e2c0538227058645ac339866d0d3a183239dc1cb04aa35c43dc873b035909561d4825504ae5134a0186f90f024c8c2c78599279a35aa39dc77502ce0ea42eb83dd1176465c39d838a9ae30ea467a932319fe50f42d9932f01ea529c684473b83961cec10e8f2d0ec21d6c17d8f4301ea0c5c0a9473b85721cec6b887690df21c643c09323288935c638f873d0636049c6b8473b82ce0ea4a1e80a705ca45ac39d8768a94f15740ad544784d609b40538689288e1e0aa52c0a104d545fe2aa917ea9331b1ca4c54a38e8a52860998336a93f461c1bf82f4a80716bca01549d8b96491aa4dc59d09421e0a9ebccf519164f5c5f85499817e0a22775c2bf28c245dc3bb8eeaa5034a04382549790a2487aa4ac2c101ce0bd2a49c3930f0152463a887a2a91f07f4151548da24e3012a45ce1b278e3132a44cb51222a2e6a775c2bf22ee0f4c3bc92e6905f02340af882f0496070417a82fb05721c644238d8f0ff63baa417c15f105220bc42387d105723bac17c87191b1d4fe69fc824aa90f1b2c3649448a90b020c04881850b6635d2a41c71703a60beaa20c4d91b0d4f069e0838f1056514a2b5d14f017651042b5818ea4d749ac70d53138e3e4c4aa40c1d105e951fe0e082f6a8fb0f6c36582a50cc2503aa3dc3dd0bae22eaa3cc78705f551de1c88e1aa133171c84c547583de0cd2a39c3bb28212d065dd92e916813b1e1bb837f1d8d51c67fe946fa2960632797cffd1e5e0632a36c5730b0612e2a35c1bf289d47ae9d291eb1d2951a604194678f06469472b52d9823e0cda2b8c57125b151962c793fca8c71de411c838aa8c30ea40ec871705ed51060b0914f1062510442354238b96508aa2fceb90505517661092e916b9516e349822f049950f6053943ca8b349ac8b7545390a20f9aa28c1d90e2e0beaa1fcc21262e2d72a1dc083244d50de1e2818ea85b20242cc91550f05504e0b582c122e1502e2d0839f269205d241bc837101e0622a02c10b27954fe60e082f4a7df02ec1e293f8a69346948b35347905a200299ac41b27b145a60c180a722d14ade082810b00494a968a88188a4d7462c1f3520d8b56504a73dd15107cd1e6e1d592a48f331a243bf41ab87520dfc170826a825306aca1693ef0f7204a493582b7287e1e6c3cc873d0eaa1d6c39f8393284e0f9c42a87ed10a2455439a8775035a05a445d8e7b044608a40e98067256e4cd490691811c1e12342c681af07564c7c17c810509f94cd61c993230d5a2944626869321b14ade1b782c105c204e46f980b5035e037c04181850b5e16cc3ce526b872650fc39f942707ce21448aa879b0f321d543ad83a9035249ac80481cb06fe0bec3cd8775232e4c8c3cc92b704e6136439d8d64a4d750fc39f81cb1176088a39dc7750d121a8c34e873a825306ac094879f8be24cd230dc1df244504a63dc93ef285a06ac3cf87970eea04a48d9861b0cea0e4ca1383e710a24554a1787688c370afc19a81bb0cba19d430d87689f530e4c3ce88df0fa6487c610939d1929) (q (ReplayFast.packedGroup 6 0x3bcc2aa84eb024e4bca30dc167230216cc516456b8e321e6a140c7190b5e26420f1c0850756062c3dc882f106652bc2b5839d03c60afc1e588cb050230646c886930b321e0c46988db229e20b441b945b0df251fa140c1e3073a08bca57828118161a4c35f85990c36234c3c141e3810a078ca2a456ba95e3d0a0f1c22f295e0eac1ce81e3183215ac349882911a64ce43c180830b32500c6c841e3873a1db411786930d7e03e40f188d3050e1e0c41a856311d2482a419c18b105e1ee404283ab19562f14656839d0d2620cc15f83cb11963cbc65088d3288520ce5e2818b105e32ac349839d0f72021465292a31066202437c8994a5472f14656949d18e90a0605d82809e5f172c1e4914f11c23cba937c2f50c6a0be292ec3d5066947b61d5808302f64fe23c2d1151a5509461ce825125821e125d3c2bf27352d76117936a96830bdc1c581c1045a09323c7c10f0f360bec16192c8822f17142aa81168c3752bc3b688e1106203e43c7828328aa1c7c30d4995a2aa1e0c2c78599194226460879156906f0e7405d822f031e06242b1811f0d2637f43c281df2766234a419ccab195a0e742e583c90d261dfc469914f11c252740c68ffd18ea047c38f9354905f52cc6104801a4ba09323e3c80b0ff2054a042c1af0f660212373c3fd1f1d1a3e9a38250810b02140d7424b8c6246ca042c08516ba062c3d6824a8bdf074c17b424b96a22eb4349839d045e2ebc5a083c70d7e0f3c1258287106620d48aa88e924de1e0a125c6bf0eda0e7411780b503c6238407c88d916e652f45d341e3905250fa07cc3c71062517a07bc3bd07cd02160d7945d07424d240c58085057e0bdc17c81c101ea03dc63292a3073652c207bc3cb073e069c8b787fb1002238441687ad01ee0234117824a81ef319c1e386bf11b21e3ca508c5e810b51741d09349010a08bca5b8d13077e03dc3b7883681ef02341cd815f105e03d40b887fb1002211c41682b928fe092a042c18b28ba0e8463291ed0f5a319c0c58c37077e0e7c9a4808505f603d4a66916e810b062c61b83bf073e1db44c8899502be4d24a6582b905c2533c8b78e5728e2522c07c80f7010a31642d594c911ca239c8aa836b10821f343c1916704661a3c8ab8c5f0b861ca4093831b0642053c0f181e10a761f1c37385eea99f30dc1df94cd8ff62384a6454cb877e062c7e688e52993449c62954b1845e52c40b854a18e3e5282a2ec18b28b9531e2ea819aa98b1cfc19b54c385720afc42383bf19e15176a2e8caaa6934d240d754c1a2da0f9aa5fd16d22cd4d263899348a91316ac25853498f5a4d22a1fc0d911714d26a1f9349175e062ca44526f8ac61e4a862c39d218a4b0493754bd8baa04cc0cd5349a87e52f437c93491b3644546c354bd8316319463383c703161be48b388d311c2426462954bb877e0f1c68a536b8d824daa2b5d14f0ad6508c68a5355857e4d52a5cc7d111d52d06a598b41296e511c5d754b7845e023498b8801105a22e2a5ac6930efd52ce633944717750a06990942303be0a029a4d349262d52c69a3824aa87f1be40c5943e84ab201412a4b419682305a1f5c08d07d550fe6558b5d269250faa57c3c5078e3062140d36105014a8e632808d1759194632892a2a95b08d4157826ca8e3166ca38541f832a04b4a0f54a98b360e44a38c0fd02e9062e0c5871328df463c955546981ae3ccaa33c0fd278550d62ff86050d99379e1d481d71bcd50c632e86cea7af1b4c86d53218b960f2415f83351bfa4b6638f811f28e149661cf8e1aa1cb1acc9d2418b831643941e89434a2b70e7c8b750e5a1ca1ee287dc4f70e6e1c2ca1c50e587de062a08bc4eb022d189e1e485cb28de4e920c5d0fb07f6456c0dd818b056208d41d486270396461c13681a721ca029c2fb86050d4d2f6e5ed8d0328624532313c18b22b6067431382b128d2255c0dd87ad25b147261e193208e9f0f243a7515b83160ac41ab94ac9bfb0afc1994d7189b2340a0c5c35b0315201e04193d68efb0e7c2d0946684ab237c3c2418ba39209541d4818b13f227dc0e58807057e0bd40d7810b0ef9201e0c591c91ae2072c403822b0caf195c8ef4d71831647240e58221100f52a412a89f713f206bc3bec1cb075237f20c5d1c90c4e0ea4a5781cb1ae2456c15f900905ea1be40d3816724b205ec087817f020a461c137838725121a243aa89ab12ee46045248337017616dc2cc811f0316201c3be515b8396456c11594b1034e0dfc8c380a72555456e0e581bb075252a48ef85ff034e37f6872918706fe37f26b8c627239251a4a57819d22b651a40ce81bb02d2255c6b8515ba8f62ebc0ef8b5d16e60efc8ad8b9a9ec33bf406e8f609df33bf406c8ef8a8d3072c1d4839f28d2402417a86f901ea459c8d2916ea8d316841cf837f1cfe461c3449468a9631d8480454afa39252b60e58221044652a499d52a38ca61e8a925d24b254609c2a55cf1b02923cd2a54c1cb293f0ea401f803d293d4cbe2d7932ea9330e2c2c48080a8ab515463a549589fa16321f5ce5707d6037aa43c80f11d63ff2652cc75194a32b45e2812b8b8a0f24779812b28dd51565ed8d15288f0f1479654458d8236223fbc39f0fee45baa14c2e10715456ea4c915b21314f5e3e88e56a4b30ea40eb810b05e9495615f873f0669472615a90fb84aa) (ReplayFast.packedGroup 6 0xafc4fb89f907560f4c0b3873325c20be408581052896009411d8e88810b022c7c8807b03160d240428c651a2634e41db81ad068a3bbc427883d04960ae41bf87b91b0e22f41518df303be047c18c424b8116021469c8d13076e062c63283451dde21444158e75071e296c52c83491f220eac0b3807b071608b411d91ed1f0e4adca4240858692022c7c8807b059a092c0df837f07060b0c16081ad04a2506c042873b0bae51f409487c90d924e7430d860d03b601bca258b4102f6520a3e4c5d706fe01ec15488db25551cee04587b8810b062c03d825128360e4c1bf82b9010a30dc42282a303be1ee439d93e484a30b0c1c1837f037e01ec0c587c904a21ee42eb947d18321b2438b884b0c191f261728c3d13f21a4c3e4901521b2053c87447c985ca06fc1d586ad0c5a16cc0f191b31d8e0612125c34901163e441d5816700f6062c1668733035a092c3e782f905ee042c082817f02f606e462582e30f921ee42eb8129230201bca258b409897265c0428e75071608ec01247cf831601ec1d581670e661be45ed82510f920e2c11690c50f72175c30d8c190d961c5c38587ce98331d54a0747c98d263a2a128c6f90e321f22125c1ad0756059c61e89f913ee1a4c1288c1905f20bdc085810502f6092ca258f8f01b23f7260cccf113f21ccc5ed90d91d160e2c14c87170e1643443e7830b0cb2064a128c9f713f20eac12882f902160414a2593d50049094661e869313ee27e41d581670e661be45ed8e8b071608b411d87850ad643140128d311a4a04142cc85b327fa09425edc62d0d5122f603d8199117a236e1608383037e12540f1861b2895076e08581db05f5212e9ce861a908b0b040df89972896042c0e882fa905f33c44178d3a905b228c3c947cf8e6618347d989f713ae0d1473a47c9987a021461b8c59076e0e4c2cc929c8693022c9be807a81173e4404583488dc34adc17c437b837a06ec152408b80f63e441d583cd02ce022c15f819d0f5a232c37082f90216041403d87c9057e0bdc0dc873318961a4c012823b194a0dec97386311d151f264bb8f6114bd1b8615f875528e9022e0458f910693067460b87ad21ba366a187d13d06310c169d283c90b9642c2127d28b0551022e03d83cd1f2206743d69321073a022c349824f021e0c14469940c849f1a4c1ce83ab00f60bec0e08305073a20a4469824f28ca1e0a183ce7129390c168a783051a2a30647a18d88860b23845ed83c3219a5232171c6310d51022e7c89321073a01ec1e6876d03161c5c3aa8761285e236c46f87ed105a1f3c349808b05ca0b8c18286b323661b8486c8193202a4244272924f0c2e1f22182c37f075601ec15480b50456019c06f8083030a16cc955408b879a0f7c1d58167059a0c3c39986a91d0e3a2c7c790d9032643bc1c5808b045a093430b81c7102e21141a48305060e212a990c7ad033a312e0c58c4b17751e36359878ca60b1ca43ca52e1857e1c5c38592e68e671de439952c9852e4ac27c8d4411f224ba426c8b9aa4f313c491bc5ab0836147a872c5fb0d5143768af8d86a19b2384872876f078205848a788e11d2a0c4c05a8847045a0aa27d4c12d00493e460c594069ec307bc9904f438782504277cc5ab22ad0c4e1e185cb1ffa0c4c0c64ca58eee509263fc045008e0bea625cc6722be314a461c5ab11852d0677c80db1ec122f62668d7491730eac037810b007a06120f1c5b30756501203dc35b03c61e9403d480189f216323c2c3ab02165202042d237187901ee63f88bd194a01ec04282bf106e1e1426c8d888f0b44541e38d811a5623642b6c8031329021663f807b045e02140f183ab0b6a1c4c3c48689117a062c15b94bb0ada34ec68a838f132a0d1442788511ce639bc4158801108d15b6117808503c60eac2da87130f121a2445e877302ce1dbc45c8785071e2654427885111c220ac5a082b906d615b490548b9845e078c04283ab0b6a1c4c3c4868906ee0bdc0e088b9071e312c4ca48b9917a1e12186c30d02a901ee0428ca518fe078c1d585b50e261e2445e818b056e1dcc0b389971326319c61e86bf1e860afc1ea82f907160bdc085810502f6074c01288b900f63e4406c8fde9e87319c35f923727ad31fe0c588bd18fe32b4610838f228a326a652c8bd035926561c783e6917b1ecc0f148b98cfe4b849b2927b27250c3e1d5808302f649e20f1c0850316078c6528f43056e22e46328d39045e0ee41c783e7109e214441889950bae0f74187873f24aa1e8c0ef9304861f20ac1c783ab28f6344c1a28e6f219a39cc1b582b906220c3c8f690dd209a3e1c39e9217290922e60f1899507ba175c3ba80850756059c45c82bf0e7e49541c587a30cba1a0c36848b9810a078c6528f43132a4b240c582b70d260e74117876d075651ec45e85af280615ac9a380830f0622e42b388291056525ca6148bd83c62654a3d8085194a3d0c964818b056e1a4c11788bd073a0b347d485b3268e1e0c2cc8d31025213946a85347873a08bc1d588db105a22e4a2d80830382061408582212676088a7d4cfa91a494b260c582cd187a04a42728c42a583202c951c7f902ad3d0e3d681e2994b32ac04282cd132a067463f812909ca322a4cac1e313231eb40d641e3810a078c0ce87b8906f0f54a514833945628b4012482f9a6234d43cdc5c30e52))))) (q (q (q (ReplayFast.packedGroup 6 0x3d416d545586860b6a801c013200551160508184a5b30f4c0f783c90b963c6496c8334905745543bf824d90560dac167824ca883159c3c1543fa34e4c726bac6ed0e3916062c08d750d2a31922c0c6910b0150d61a3942b21094ffe0e693fea85f01f4913542586aa0cd2448c341112118e60e787150c71506e135867b0c621a9a080c397020231faa0bc01b01a1503639e92daa80f1cfc3d152559be6495419c5049877e412239dc39f0e7550160228112a7ff029413553fd8dea13e4165428985620f341d1828882530f2409453f9858e0cd23a7c2af03de0f4c3a753e3855e07bc1e991ac905b0ef441644fb89f61bda9ebc2bb27ad4f7e1ec86010c0e1b341bd533ba67608829ebc34127c94ee63bb82c907154ece30086070d994e6e00d801501554dbe00d80aa8f3b453c470879ca6ab1bfc2cc80ff21054c162e19304a4d70e44935516f8e22463a865d16f22ce03d4865534981fe2e829a3c39926454c8663f91a523414c6e1a393692109495605a9254a53b4a74a228cac832b0fec86d410182020652951c1cd014a09ba94ec6bf0d7a326a7a0c1271e814a5e1628336a4b31ff4842525583be0a128f6c3b7077a34528ded14f11c222e49d280b5237943668a790d8a3d7378428f4f8f84463e3c11451bd8d660ab28d1c3d7292137fe32a860c9bf737ec6ff836aa27b0f54a5e50dd83de466a86cc84f1ddd434633a8228a19b0f4c0f782b306a2433440788eb1ffa4e9438f86b3277143361a882b30792172c45c818d016a047c862d0c51d11432e37c9156a18b0dfc78c50b1a5461ffa80ac295056d3f7627a84f305953e461598f609f1f0104155428383be0a0a7b0c1ef27264efc0c88e889e830f0c39492971de5187616387090c390a2e14593929dff453c4708f2f06fe1e72144c2350d562394404879c850b0a241b482849dc318ac1374ec78116160c9244639884e18e2448d3e3112139c638a87091bf934962d0908498ff0e5c2cd810102e9312e2d08101263530663fe885118211e16278878498230edc1f246ab873e16843fe91550d551e761e491ea8f0b1c7c2a5473ba4b2469499146e187824dba355ce5723461e0a12ac3c3224d066615d85a101f642140cad1bd05b5062e38a860c810b16841cf82551cad01ee04283ad0ee601ec6258d2502ce16d40d683d9232e062c15f834d1e320e2c3c28195025a08ec3ce418b9a4a02141d685b50d56061439d82df1ce21e243d2818b0cf63b1a0c5cd25010a0eb42da86ab030a1cec161837f00f61dcc0b38c4b035a0f648cb810502160664a018e710f12062c15681f125561a6434f88450dc2183493b8a5f242a28ea3ced18100491cee03d8c4b035a0f646928167010a0eb43b9838b047608b48cb85b50d56061408594031ce21e24344818b0f4a0d6c17b8c1103821b8439d83e9109e2144470882b0f3a319c62989d9877a449a3cec38f04991cee26c879c8d5702141d68d250b6a39c43c4817b06b6520c0c5807b189606b41ec82f906fe1dcc0b39197058231fc0cc873b05f607e4156867b0d5612bc108820f0f4a281424087c88e7702141d68d250b6a39c40c58c4b02ce1dcc03d81ad07b2465c60c8185021604140cc83ad0b6a1e243b983d90f4a1cec1bf82a9054619ec0f886cc8e770d6c0c281050216500c0b383d9232e0e2c608823b0dc21cec52f89d9286a28ec1a286bd21b51cee1ec81670e753b1e3668e958cda19643b44e879f0e51a47ea4c19810a34942da8e711896059c03d81ad02f60eb43c4877307b2465c3d2835b29060be463f837f05860b040cc82a90cf63062738c713010937f636493fe905f197436646e193f21b844174d7183f20ab2692cc4b035d313617c804b05ed312e3d98084987b00fc1104c1985460aa4a1a927a833306648c0944a98231ccc17b81d30d5529462e583c90319236e1d6871b0b5a1e2245ec3c91dc122e61e48e94822310a408891d28f9313642728d4a8f3b340c1a28d2a8d5b112c856412987ca4544a4e4085810a0d3c3e4807b07a607bc92a87b8810b510404287c9059a506c09484d900d2352a042cd7100f6021447787c9035a06bc1d5835b07b20b343dc87750bae465c35684950b66078c30d879d1be6211408f93db28360e4c1db812907ce22e422188530ff222f41a28eff097e3cea45ecd811a960d142ac81588f3b0f641d5828d11791ab60c582cd0d5a505c1c983b702520f9c4289155264629443ce8c4d0b5e1a4c45c8f40917b236c1c5484b887e1212422c23b013a4e823e7c6f921951f261fe80848dc34f6c370408586b60212370c3d90baa066c06581e311b6009408293b08693049c0918c1084a31fe4405424b89e2022e20d91d2810b01ec7c881670756022c04282bf07a61ccc1258a5914b606b497087c884973e44045808500f60f4c15f83ab02ce062c12581ad0f921be412887750bae0e2c1168349132e431430d4349835a0afc3e483490dc11f261a482bf07a60eac0b382f9021604140bf817b0e763c640c881951d120e1c8c0473b804a512c11d949884a309441a483930df21cec52f80f710a24554a5a473b857e1b861d583d302ce1ccc970434987a606ec9ef81911bf909461d583d302ce0afc39989971326094411d92e10dc109464c9899707a60afc3998ca525c217bc973424b9f22022c042807b035a) (ReplayFast.packedGroup 6 0x3b52184c47308d63aca02ac0c904220e0c1be833300121544aa8865300aa38cc7628dc91b6e36fc18490aa9d8b0514719c7770eea38a47198e251c4655343a9852b087a4b74aa44551801215446db8c73828a38622a8c0090aa219646e98a1f828a38ca2a8c00900aa0324108838306fa0ccc3328551061236cc0a88e268aa315fc2c285490c764d148b188ad0be2084400487790ee631cc50f8551055e1aa40a28dc91b9e1b646e64c738c7600247628c7324861d547674c739b8211cc76145518c764d148b188ad042200242a88a1f9b6638a422f92430eaa38c22a8c7750aa2112c9d58a1f18e631e435e8eda98e71b049f5455198e615449f5c1451b9d15463ba86bf1a22154467c4c7398de31cc2a8c5331daa117c6e240c9801208a433681b907060df41998009045218ac06487790eee554430684090ca619d42bf8585081215441c1837d06661dd44e68a0d14361ca47558e6d061238ca329c6531b8a3b0c2298eb28ca7194c6df845d1d5d194e22784691b8103263bc87770afe1dd4329875327d61832039c07301914016802845108b63aca802cec308ce3aba004c00908964012004c009042e083c7424009aab2084c10781fd00114a0e32f85450ea5261e74d80651cb5104619a92088013458c1be83831cb239d432187e71c3a5554457885f08220cd474b830b250e4be40f38e7d0eea3a040048e7908ee261c67c8e8f0d8e33ca004c00100824dcc004854f1c0213fc74982f3254d10468b18e752aaa22bc42f925f0ef216241c4857f0aee06e474092831cfa102432f92692aa218c431a8e791d16104474952839cea1f9c70e87751fde4be49418277060214ac9718e8f03ca48bc6f4555583725552aacc213041e07f410b81b9115a3a1472c8e752aab555474b8e810c86490c74987790f8239e437586592aaf1b7474755558c8619a430a8e792aa23a0499595538dba39f432d8e8eaaa31de43bb81b9080e18dc30644118c32140424d8410aa9f09dc36b554d8c82190c72f554b8d2a1a4c58955498c2a114495f464b8a62192c398554785c23f42aa2c6430cd142c607e90b128e1550e1dc83e706c60a1a5aec0c316b9134e3ba84d28d570e8c355553b81fa456c8e2953aaa830ea48b894630da154fe24684b6aa7b1d1409a47df805a01aa167c395059e12f43ef52838c9e4a0a0e4c03b039151661c99458aa77154c76053b5877a170c9da94faaa731ff48ad48a391464c3aa9bc5830aea147aa9ac5ab0a3d429e1c68693214d54ce09183c104a554c62d48184a7d3168c8ab528f8752072c94742dd87520dfc16e4541a7d21a9c3bc8540a5ff456c97f818caa5f421497f8eb49e830aec7a0552d87261a4c9198994aa231c4ca88552b87be538aa94c5952a4f135453a5315a3421bfc98a53dd878e3ab27c8c3511f214c7e38c931ea1330f1c84c48cb8756232a46bc03711ad13ee1cb93dc85930b2427d4373870a009c344837304e148660329218a0ff16d483f4e7786f639da75cc3c31d711fbe1c987eea77305ac9dc51378b7a44dc2ed552586fa1632a91cf4708c63d42a6dd0b505e9433ea6d90ceaa430e743c0551f80360452a8ec39b02ed546e3fe8f7ea9ab02eca6a55198b7a16fc54c52658b7e499244ad1a51129545e1dd8eb4a2933f3472b837f229150de05d9436aa2b198c306541d895e5072343c23f0d0d5406a7f8f472a023d42a89c5830aea148aa88c3ad0f1144de89b8896aa1f0ddc1b682f6aa1b48fc1f4550b80360054056550981d60452a81c1b92a05541e2da8788a8070eaca014ba782d22e9aa72c0a529ca12d2a82c39102ed53fea7f911d08a644a2a81c1bd04d954062288f4aa9ff117c2359116a9fb111c3b454fb872603daa7cc689004d459631484308643459419054f7877a5302a7ac3cb079a472aa72c04f29c952562ad8a909d5b16f475642c385820e0c1619494a9e70eaca3582f905ee06e495b54f1837206ec11354eb837253aaa77c3bb07cd53b600980cc9747164c2ca8591174553ae0dd8220a83b18bca0e54e987ae1d249fc54e787220e3c1c98b5284a716fc129818c960b1dd415f8b04a9cb0ea4024804d251d538e2ec81aea9c30e3c1c98998a9bf0eac0b3944fa32e513c1c554dda2da0fa2a6dc27f21d553061c994c1292553668aa8894a9af3e2c124908ca9ab0f144a354d3a99e3cd40a59012a9a3414479a813f2025533e86b8f33029a4042a66c38f07262aba0c5c7090315532e83d918b132953261e28eb4865705a4195819aa987203ca4e54bd89e241f2a2dd19f0f05343e37c945a86930d2468754bb8c4a46ca8a9c39322a552de1aa81ef27263a22a58c63103b93f662998fd886570cac1c554a5839a5292195c32b296122461db8890a96b00f494846f1a3021bc42c654b3837e008409b833ca96303b437954af99ba155467046f38de60b2aa51c62d0e3950f64518ef284a30ebca1e418982a609440c454a1871a4512818c5af075e0284818530587864c12a11c3c728454d2607d9348a933175496d4eff87a63bfaa4bd14f1d691f1e3e3818c82030aec0805491871a0b6aa46c3df0359522e025826aa90b46846bd5483871a0e3c6165481858a5172a3fc3930f0551f639b84f70a8d51a627c80f307061632934c65f24d151961e083c91a29517e117839506d551761aa8f18a8b7)) (q (ReplayFast.packedGroup 6 0x8343b1935b1d2502e601c881f10be032402a820d0172554caa840b98ec639e4740827d1d25021e30a846b261100e60648055041a00e42398e808073015410680c90326190c02b84bb036639e4017861503ca3a4c3348615005e0ffc45788b310be0cec13c9309007201ac24a84ff1c02012c174811901c21efc05c80871bd24b5c6ec41e58c2a1ddc3b982eb0c6a1c7427f8417236e55120c9c0c900aa08343bc8589071215fc2bb81b9080e18dc0c981e524d23a5c8ae87631d2507960c98e7d26b63a4c31b87770ee60bac38e851d1c0205347404193aaa222b492f81931d1e196c32c8e7d1d2e4aec74041939fa637a4456925f0c6e101c3218057268a0c0425d82770ef216241c4857f0aee06e49048e1d25aa049c74b86e324d239f2064c055042a08347424055819201540c9830902a23b52064c66d037218ac064821103260c243bc87772aa2183473e857f06fa1dd41c1858503ca114c3ad83351d2e19d450d89cd0e52151c50641e583ca1d6c75f41e59cba4c2c412887125763aca0c9c055001237241088dba81cb1d6c6e940c98ef21ddc2048dfe80ab0c2402a800906fa0e0c3338229032603246db8dbf0c2a03946e081e5000201746d78449066a374c185825f2a8a112c17193831b9d097e0048dd30c2a190c3bb8773115e22b442f9163118a079c13b8f5d0a561cc46e286e508ce4dcc6e884171b6218d463941e5801203946e086430eee1dd40f288ad22c64a1c9a28dd306024a0a0f2c0090f823712072c6150c8600240328451118e374c07292430eaa3742072c61508a201944638dd307fe190c0d98d9d023e1dac3ba88af115a22cc42f916324be07a49a2843d259a09dc18083030a5617049718dcf03ca130c3628daf10ca4c447e584ed1b5a01c401a87c3082e10542cb8e8310ea039401c86e88193064c004866704520c2402a811f0ed60324200864100b2117c12f802f0c2a0c7caa487a1115e22b4459885f22c6497c9848415087a165c27584890b82103c43a87cd0a764c2c730440f82c605946d081b30f85097e22f86411cba103c75f825f08be01643208775115a458c92f81e9268a10f413b83010a564b8c75e81e51eba37b2207d30b24ea17a2064c1930012199c114830900aa06e40648e5d00ae103c9859163115a17a42398eb28bd3190c12fd2e504be3aea207ceaf0eee1dd475f86530a8a197c223860f0ea6112c2f440c98612015430a846b081e229c064885f115e19a4aa2954d089239b2064c30912821854017846b082a125498484ff00aa0c2420788a70ef21dcc0dc804b01ce054408c811503a6072c3578a1f1d9205ec0648ddc943f1de42c483890afe15dc20492691dbd229e23586150c7e19a445788ad10be458c9858e6b04fa3982207c46b0c2a1ddc3b98635081e18fc33488af115a217c8b19309261613fc38e82f3114d103e31a846b0c2a1de42c48777071215fc2bb87730372103c204860d24d218ec33488af10be4c2450f8c7389fe0bcc38e4a1f82963852329c7790b120e242bf85771d7e3abc2a8c40924d1064e18481930ca6287c02a894101ce154463986131b67054476e4c7388be486250fc9410a3a18dc3bb87730e3a0bcc4a0c1510296382a14ac2950da5229e0a58df88ca7064c004866704520c246db80092aa2371422d932b1ba619643294193aaa2002433382290326370432d865385c6373a0c9c3090012199c0c982288aa30544730440f82a23b0a0c9d551081e097c0c98e5f1d92015c30886d91d9a19642a88ed08327554431b84070ef216241c4857f0aee06e4934865b0ca63bdc36c81928ca7554432d840f0ca63bb4734861100ae154646384730aa1194e36c81511db10c2600483091d3255443298e9b0caa196c11488a71d3d194e1848e992aa2194c3368e9e8ca70c2474c9551001236f472d80570cce117c3298228915300a486146538c761dd412f8ea30db23a9497288ad22c64b3c0f4430986123a6c3298e9f001236f418f8e9c8ca7084473a43098ef21ddc0dc840906123a7c3158dfe8613396c0dc8055001236f402b86531d56102433382290612196c453cea50db2097c75143098c2a19340048dbd07fe015c0d987790eee1dd40dc860d0c6218d47518ea906121b9445788ad10ca458c33c81e92a9e3a92329c4090ef216243bb83890afe15dc3ba84470a8a197c934844b0ea6183c339830103d63a7a02ac00900aa36f471081471d390c2630a846b0cd10326014861123ad0156064821100aa0c2432980c900aa229c12f83090db222a2453c0550192229c18448a9828a38b2453c63f04be25047338e191cd2184450f8669115a497c45388a8943f117c454c8a91cbd250612f863f00ae4a1c8b188ad028a38bc71692e508be22a4712425f8ef21dcc12f48a98ef21dd44a045519d863acc76d865b2aa10c2610880091b9236dc6d9830905c6373c32d8dc11152116c6e242e38ef21dcc36c8dcd04bf097c1714309a5aa458c45680090ef21ddc3ba81b92aa236fcaa48dc1081218343188dcd0db21b346e74055819208440048055061237246db8db31ba6190c3f3865f22c655444568dbf249a3712184cc730612197c50f430988121de43bb81b92aa2183430786350612194c3218057200e19a47118e311c4e15444574653828a38a22a8c85f04f90c261848eb708d2) (q (ReplayFast.packedGroup 6 0x12ec93a915c8fbf00247258e631dd237c4326805d1b92036c3ef4a4981723b542378a418432372205cc21908e202e20c9c1930ece080451dd5571d0928b6a6c8850943f307c54d80bd17651f7e84d87de94370d1c3ce4a1789e2147a508c1850a42148c0248633094e10ba0b9c0fd02e5283690f91512845282e00c827104da01d48f7437186fe0dc417a4a09803218c40444a038032106402849f9802a04da4f2c01929d237f224dc9e50942126c7cb49e59f42127488f49cda132452c92249c1857e3cba4d5c71f1d41265e35f913680470e3401149778e8a1b9a36bc3910dad25361e5894c92d716f49054957879a0ac48d6494d8696428a4a1c3c91d6925061fe83fb045524be3e5878290eb0e1c43a49298b3213ac07f9314923304640c2490ba8b64e9247ac6a7295923461dc83e690eb00241364609879244da01cc009070e0dd4158826c803300e430480188297052c7fb4859871a1ea61a38c108f3b545c8a893f48dcf0d549df46af8b2654ca30dc5d91321182626a84e7123118162ec948c84a7155c09282528bef48fc1f244b1a38a13ea205c1272161101ea8b81252581008e1a383e4803f420c46f836710b1006600c801f14b60e64357401f803e1ea44fc401f80320e343574019925218244cb86050bee008c00c801f08161aa452d84070d2620cc056939d01221b9c4fc440b8f661e944fc88d114bd101e43a89570b6618242fb86050816101c35484b08c1324a435782cd10ea255c0b380230c120ebc30d87ad0f66297c52d83fd033a0fbc4bb9447135608d43ce88d3264628b4053826b00120e2c3a782ca8c371abc4fc834713f221d44ab83e9109e214447091550c3623d452f461b8eea1e9452d93232832186a3d4c92910ea255c3d48a5f1476457c0ce897691eb276451d48d1a28a28ea43ac87523b1231e1d981848b4f0e842d348a7857e0f5ca6248758f6621d2355c399231246822ffd18b02e9169e15f834b05f1165e1c992fc8a770afc1a584cf87960cca264c35b28ad10261e3913680731ec401c40858562470201cc4cf010a00e450484cb140500e633a8038810b02142fb86050d52101c2d2840b0966029c204853b125e1364520440991ea13644a64039880e102423e84cf007227940d189430f6a1322131c5cd0a8d00e626782631436169c2cb81670f4e00e2264c4c9142d169e2d385a90073285c01c894284c7282430285ff0f161af44ec86cd11da1f4c13186ab0ee653ec50b4263881205a41318eca898f131c87148958b9a152243ac03914b51f0e29b8f72899f1f0c267482fa9fe1174239846922311b8e2e9858c8ca7113c22d8f48899f133c20484070ca621d47a346538812101c4174263943628244b584bf097a0c12042c5a527a500e626480850812101c01c82630d5500e62048407007102162648409080e0214267865308c211b488c821f042e43f4468876122360b4c27086ae8ca7115426444cf88de10242038894810b132404284cf09c62462042c8a709921024226865302de008c00c801f10661b8c042811501fa4092453c409080e445c2648459080e1f0c7a3489588c211547a24875889a3d2a417c46508b2445a31ac63522b51f0e22587c2904b225483d47c3803201ba3dfc0bd11711e8637c940a8ee3546c44c46c581ea456a264c6c509911ba63ff887d0a111b8e524808514591b5e1de83e48d8b101c204867508f91abe494807b13811aae2ee85df230117a61cf87fd22aa526c72b44c98bd228442d086ab113228242dd84c90bb6280c042855b14151aae1cf84070ffa455472b8e910106526c34484b51405194e24e849b0ef918d68d28e908bd317a4501853b8b4a14ea315c6f901ea502a2f4c73b1215165e3ba85cf230114ee205840727a612cc344840d81061df2042c40b080e10342d5851f291212cc37c868901060212276c03d2865131e876853720a1128e2f884a2898705ec98c80af0036090c08a84ff0ee1014e02980db08e201aa244c39d0d26164c3c1445f85621aaa228d0b70359105ea079206881f148489c8522871300ec20b43098e82151a181c6610ed10bae21a8e2085d33a7c76a81511b910b8e1cf91891d210a467668ef70a623b6a13ec6df0db63b920b2c6d91d99058e85c854e8023058c0b2801084bf1de43ba8291286108460a88eaa83cb07946e0846f1d85079622c84551b89015676184571da900e601c8461089a3b0a01cceaf08aa3aca004c00900aa00e40fc8e7c80ab06e401c80550c62198c0fc81ff1d0a3a2c3bc87750db21b3474740558ef21ddc20495148013002402a803903f236ea02ac03903f207fc02a8e8483271de43ba882e80ab00e40fc87790eee0154203863724f6555a02ac03903f607e473a805508be190402c876b032600bc18f81e51b52052c10841e583ca0bcc18f802f08be190402c876b0296367c108d5490f4222bc456885f24be021c13c86e30b2e13ac28584890b82410a0f2c6350eee1dcc38e84ff2a9246dc043419382a23aca064c7770eea1984198875280ab117c3208059007207ec0fc8055248622b492f86e3087614ac74c87790eea052c0a28e071c464dec07392af02724d447b081f31bda1b5c2638ebc80ab0c7c01c81f91d0100e602a820d0072396205cc46d1b8900e60048055041a36ec06480b908be00e48b188ad00aa) (ReplayFast.packedGroup 6 0x14c0f281e903d64cf402e81e71cb6053c6fc41e783d64cf40f4805d0c86079c9a7820483cf0e0c1be81eb267a00241ba82f50eaa0cd40f4805d029e079c9a786430eee15dc3b985851c0e1484233921123761c7467b862d0d2238420f3c30b0eaa385202ed33d1d3a3984705924f1022458c02e830b0eaa3b7a02ece610c860df41c192f9268a079c761805d04ee111c2088dee83d707a43bc877303d63a747308e270fce207c42f9203249e382c85a8eb3007604f41218bdb1c6a3b620f5c1eb1cb6052470c41eb83d207ac710933d02863812102ce0526e63a620f5c149029e37d401f90b51c461f04233803b115e217c13c849509863f3c6ea41e9801238dc3218e47267a37dc9b9934f1c810796058805303ca07a499e831483d3002471f8e4703d2052470b41e98012394c723838306ea0bdc33385890afe15dc2c2933d0a4637dc2828cc508b61da4223939e83cb014c058866703ca084499e831503d61da422381e91cd614146fc41eb8aee16141c1933d0a460c54004837505ee199c66294fd040907a6058864300a6141c004838306ea0bdc3b587730eea0814aa28ccd199622bc456920322c6071c0e18033073a1a4c00081e903d64ce411786bf1d7220a2108c66701ca1da42238ec3207e4d3c75941e580a602c40f28667270a1da20f2c05306fa0e0c19980b10a0e199c3bb857f0eea16142a487690ea619640f28205a69e40120f2d54d0cd222b48b1925f040a08440f286dd1db5084674d87e71c4908167308e5f03cb10d470c875f1c5d039674e82d31db902e676782d31d3502c605880b9043a02c405c805303ca081407287611ba103966db80091b6a36f43bc877706ea0df41c186f905a60bdc07280190e3e0c2c19a89af04f50796029800907f202c405c8053040a07942f3875b04220b3c3ad854f07060df419a800906ea0bdc1748e9d1cc20b4c1858cb085d319540a882e88a9f36cc75442e9805a3aa472d805705d21f5c0a386b71c410ba600c86210ef21ddc3b9885f2406153c92d8e99048618a4174860d1d461a4c50942cf805a1dac32481511b463aa474d8e5b130e188432781471c421adc3eb87d52406458c92f81c724b63fbc9a29397059e4a1235bc14d00d622a470280db1bb637ac1fe90a08c9300b474e8edd1d86398485480591022206492f833b250a136403545e78ec202c20f2c1e5016202e40298761040a1d6c467852b08de3a7476e8edf115639821fcc3f91c7d08461088ede817302c405c80530eee1de400c94eb04f50fe60a88e4687c71de43b986250d4d0efe1a281288637002473a8e3b05a63a4a18ac009062a38fc72982d51bed0c5693682d305ae3812174c6250d5109260048e3b1bb2092474540b98162082c05c427d9abe2e2c66693211aa502e602980b906fa0e0c13e875b06690a565f98b3b179a4c845f7427d8afe16143ad91ff0a8e04e400a806e81731d6c105857f0b0a152c029933d017109ee336934c84671d8417b4231834a06c63db81a68173002405c81b11c42385c1688df48363002473a81491c160b447234193801239541688e14817300241c1837505ea0df419980b91d563a7472d8e210a6a0c5c65a40b9817205040a48e0a817337d40a78e268163014c17480531d3e01bc01f8e0d029e3b52029c1b100a61d8c2834053852a064c3b380b1017206c432487df067e00243b580532a8a22bc456920322c612ec1df875d1caa36ac01681c7113a0aeca2f883f0636051c76f40538362064c3b380b101721f7c02988af2a89014e11982310362064c3b380b10fbe190c0d9920300a62192119c1930ece02c405c81b1052a19243ef83150c8609f419f80090ee61dd450c8a15044a0fe433489e3115a0e4c1f19163109e12ec4709099140d08c60c98767016202e40d882950c921f7c18883150c860cfc3b587730eea1b9439186691abe22b43b1835d22c636a477a8d1f097609ec1c9926707c5014e0c98767016202e40d882950c921f7c188831504fa0cfc004876b0ee61dd40298d5f044a0fe468f839307c6213c42891550462311c1578c8f04661adc6d38846846308c43469441108d014e32180090ed619a445688b322c60cec25d86c3046639446d3802d038e227402983950bcd1f7e36e8e688c930a540d880b90ece064c05880090c923944734861700ae07aa324c6dd03610a5613e81b10ece064c05886dd1b9d09f60d88767032602c410c955683631d9c7428a410ece064c0588ee50012392c73180b9005a42746f88ed50eea1d747748355036233e418b814d1c524ca470641b18ece1dd405c819301623b940048e4b0362398c32480570ec63b9c310875d1dd21b9414a8ddf00ae00247258ee50c9206c413e86b50d7e3b8c0f48869103e3adc1ff8864852b03744548b0b12121f5c35a886481731d9c05c8a491d0902e605c87de816302c474282950fbf11b4740429581623a140048e3b0c2e396432187630cd23a4c457920311ae380499e8009044902c63ba87630eba086414a80b08d9f00b492d45078012185c3098e5281631dd405881e50da609dc3ef8a5b1b8236bc6db84bf0a0d02c600487790eea196c367827714921f7c52d8dd31b6a36bc6db863f0c2e01740584a5b94b6185c0168a5f2a8a19a431f8e6c94bf22b44599163067612ec0298de494b7002471b8e531caa)))) (q (q (ReplayFast.packedGroup 6 0x465a40cc6931385204e427856325a5194e8fa854c88bf270c1a389fa85c326dc37f8a2283d70db41994101868204020f3c4e109aa2c020ecc1ef244506c6aa58aa50d222aba013c1b106e60e841c0802703ce0bd20d8c819079a07ac0ec85d903620f3440c823507423294013941304d20bec316825f05c209a417d862d0f0e465ca09867b10261a9c13c80a7034d097e1548089054507660d8802703b2097c134947884bf0f3440c81eb9cfe45c20ecc1b1079a20648bb9413046a194c8a381d9008e07ac12f87b700f62ba4597845f163609540ce88eb29862a5222fc07b165a2ba45978b1b14f6095422f88e48ca706c41e6823507422064329809f014a0c2a329c027036209a417d862d079a206411a94130d4e19ec170c1eb1bce1d8491c41b1846a461a0d5c07b160d009e11a881907420f3401381ab06e60e2a013c819079a08d41d0817b004e451c170838b02d206c210ec82f2a0211843298f44804f009c1e68235008a2064a0981eb0f5a469a013c3cd10321a24013917105ca08d4022941303d619ec74a821c90330e0c1d0800905ee1d8438b80090ef21ddc111870103e202e21bdc2a906f609e23f3ce8d03191f7e2d1841b238e160c29047d78eda16643dd47d5877639eca1b47cb8ffa52a23e0d15124891ef62ab85da8f1f16e4216476b89f204bc2a5474d80360c823a3c74d0e8e02e23afc5571d811c8e40186d68d870e4c91983e68d6f0ecc2da810d27951a5e2de85910f964682269d3c309a63ad2285d36d0a151a361de80228cd308d41519195141209aa324c3910bfe1b5a31dc7fd22aa432a314c0f52a71183e291881d0a3d183623a87688bf70ef42f3c38d0b424c6a2a7c7fd22aa456c8be87808a0f4da4a384117824a045a269c87d1015096e12d8267071507162fd834f057e17f42f881c4898750ac9e3445b81f60d1ca158170888f19ec32d80b8886f1bb4288871c886b0e4ca77442d8b22176a20cc3830ee60dd400482f50e3910462e6938c87f30124a0e84330c661e221c4c67d00f2124a00cc01922b10c8600c94f2863f0064a35430b8032513a181c01929bd0bae00c92b6831700640c542e980323ea2168c01925c10b3e00c8dfc857b0064738427b80321e3a13cc0192895097e00c84d2843b0064a24421180323eca102c0191dd507ae00c8e7683d3006470741e780321062044c0190111071600c92e68387006483f4193803249c209ec01927b5039600c91d481ab006494440c9803249ea05cc0190c19009600c8024816347d42fd849280bb164c2de892e80ab011485740538b324c5201dc0430859000602e91e10032035401d805500ba06ec058866700a600243bc85890eee15fc2bb858500024e7c32080b901920394330860d0dd6183c18a92bf009a22b492f8435087a385c02f92310662039c6f1944b23b503960048e3f0ed242d40a78df68193017406a80010b0a1624004857f0aee4e7c05c8053016200ec02a866706ea0e0c064871f0a8e331ca6d87688193006402e80d5000216142c480090afe15dc9cf80b9016219042008053007601540dd81df0ef21ddc1ba87730eea0e0c72a86610c1a1bac307862f05ee4afc21b8e4f136a332c6668cc7115a171c2a48745023e48c465894ad0786309c190868d057a1ef205cc0090a5614c42998e550192385a000c01900a602c402e803b00aa06ec00487790eee0dd42bf87750706161430b80b90c6642d430682f50c7619843348547115e480c0008ccd198e071c0f9803719621ca470a4001803202c430b805300ba01543bb8779037600ec05c86330c1a18ec33488b1111222b492f88af24061dcc004838306ea42d417a871d09fe16142bf86610a8e1be406a877501ca04f49778531000235646ab84370ac222740f885932a42322446988e1213104f674d82d11c1103960c98eaa81730064058805300ba00ec0dd86670ef21ddc05c862f0606183205cc0530162185c02e80d500aa199c05c8ea31d923bc432092bf05a622bc456920324be1da40e38435000238b421e852b019102e6004838306ea014c17b80b10c2e035401d805501ca02e418a8641257e013445788ad2406497c0e28435027a376c710816581ce4d8a09ec2d302a201bc6e840e580120e0c1ba805305ee02c430b805d00aa03940e18c27240621d4457825f257e0592072c0550ee61a4c66540d58076015402e80b100a600247238e9d0c2e079c76192bf115e480c9278e0b216a3b74854802d1b8a080c740403b80aa0174058805300763acc8f080091c8e185c3bb87731d8640fc95f82cd01ca22bc42f9203071242b409e84ff0e3a18b434a8ed88077015402e80b100a6079c0f4861700763a6475792bf115e480c92781511c0e4cf46df403b80763a6c3208617063e4afc9b98dbd115e22b470281eb24be0baa01dc617205e0814108831f1d9e035401d86170eee1dcc42f9203071242b409e81c709fe0b3438e862d0d2a3b22108c6170eee15fc3b985851b82374481f92bf059a22bc42f9203071242b409e84ff0e3a18b43aa8dcd0a8e374c34b85311aad035645780d50eaa3b42102d00b267a080c70041eb81ce00fc6dc41e9801216242bf85770b0a39049cf831f1b6a080c71d41e7a3c2017202ac0b100ba11b48f0866700a90176058866700a6002402e822683cb1664a7b405d8162) (ReplayFast.packedGroup 6 0x6ec0dc894914c227744cd876d0b420edc0939065206a411c18883e102be213c42888470ffa0914a8e4949877a0e441f2884f11c23bcc4ed898112c20b8a49dc1bb069e24ec19c44c3898624ca454c8f1129222a44aa494992b20e4c4a491450f56256a454c4d712910d9e454836726a927260dd81bf07ae50924e2c5bf248d270e2c99492937b0edc28349bba97e0f92463c169118d141e1c88506936f20740d7496387760edc4b149af875626ba4d8c0f527d126be0df81b9021e0bf24d3c0ff1bf509862de879281f309841ad810106aa269c19f8051120a23ec48081af124a06b41db80f9135e24aa07cc905076e23ec1c7881d0f4a0f641f2893311fa213c3b7822f0d7e03e24d7c5932a59269e130835b0202139c26c8a36933b297426b8a4288ff02340b8442d8ab610b210fc47f043e11f24bfc3ab2a61231e3ba83dd232d20be0c0838a903316d44634701905e26bc1a389c884670d74130405187de0fec11980510e02181c2fc87730d521d844bf877306362064745497f863625fa119c05106ea06fc0dc899d06b208ca4cec3570e0125d636d879280a30fd402849618d26276a028c1bd037e0e2c00b801d02ce02a40284951837a06fc1d1950329f20e2a4a7c3cf074e465a4a2c347232524ee0dd8021037e04dc92e813892734c8c4b64937936e25ea094c1bb037a00749d980cf055a0f4c0948962923f168c27891570eb2152a3d0c965123e27fa36bc3bb224d133e0c381a484c306ec00b81b926761c02080c7b7020106660dd81bf099d04a64ee915f13a104063d8810104c2173409489bb1362270c2788393033225841dd87ab138a41f491d419993621ec44e183930b46067c4f08939135e20bc1db863b227504a613081010f62005c01087a1071a0d1c094819f13c2044c3d589370b46455c37c86d712b629840cc89dc8daf168c8ab86f9068e0e342e6893b12b2276c07d82bb05b620e442886d692770ef42788347071a18042fd893b07ca0aec42891552926158c2ce88ab128a022c8fa49379496253c2fd8a4c82531e841a3838d02021ec449b8a4b12e6246c0dd81bd0f564fd4526884f141a04a44d28a5b13a524de13091fb126e13c430091f512a21484291847508ee1d8ca78495184c217348fd87b10f42069449b87ab276618048fa8347071a117c1f288530ff213c40b380f502f605f44a8841b142e1d543b0854b090e047c033815292a3007406786070bf206ec0de81b90d4e124c139858d06fa0ab415b8de91cb23a3c124827f143d24de2e6802121ee54f420847a184c204044f784f10b461ec44fd801700421eac4ff8937033e044c49e852301f61e8249bc90512ca247e8af89ea8f3b022c0bd924884c31ec40dd8021037e09840cf81370f561e7448f890512ca27cc4ff812b288e27244cf83d325621d7419e491f804204dc0dd838d068e117c1f2884f229e238449b897514aa4e9445c81291ffa1acc05a89d50e3e294c8cd891f141a269a49bc45f071a0d1c1f2884f11c206ec50d897b1e82170c46c8963261e257c38f83d329651e760108137037606fc47f89b112c2270c4de89c507261e74506812b133a26bc19f92b090fb42644b7445f87760ef44bd42618f6209844ac89fb05c30e443d58a61228a28f2130c1a5037606f40df82e104c224f44a883470f56256c1de85c31e82008c49d93b5109e0f5438f88e1067a1e4c46c81910d660ab449b426185c2008400b8113020203ec2d090850ff6201447088df08be27bc3d585a313e624140d2816913fe3bcca058e9113921be434488d90e764ba41ea85232a26267c4f389830b0a12dc9ef8261232d117e2d0943485c306944d889bd05c226bc22f87ab1389117e39493b485c306ec0df83d50f5627149da871f284904063d885f90376005c010860b037e13fc38e811914320b840d2887d02020f543d589e108be16645208939137a2714a5485c30ff61924470833f277a4c3a520c3470dfe0d5480f445f837606fc4e1845f12b2294c1cb85552162047c1aa83328817155420541018f62286417081a510fa040452083930dfe24e44d794a9105e3062520c7b114320b840d2887d138625644ed8a238b360edc49741019446270c4ac810113b5288e511940b1271288e511940b1275288e1a389b585764d5243ec4ff136224f44fd89b50b361bfc3ff887d278627cc4f089c9105e0aec62549e1837606fc1ea81330e8a0cf2170ca19002e008427f81190bf2182c3d8871d033e0b8452089fb12ca1bfc5118a5f1ff604dc3a2902b0aba27845d9c35527e1297e0dd811f024a27cc1aa852894472594010813514462722520ca4112f224ac52f87ab14c1297e2e583bb068e0e340dd81bd004604a43ea884f13b626b452dc3d32379290652087ab12f629261de88a894830eec454c8a92341288e0918ffa85c3067c00b802109fe04643d882e09433005c01084ff02321ec450c80ff033e0b864d8896113860eec2cc952d29821b0c4bf869104a20b8250cc0fd01fe24e250aca1508b211948104a159e1611347844a1380d2529a504d0d92821278e7e28f6b216526de4999411148526d649e8c7f13dd261e3889156925f0e5c98d48ab8a8e152438f811f236122a646f87d3004520fe2e9940c905f0d0c1a289b09053005c01081bf03720bdc17a8719022920760b387730766)) (q (ReplayFast.packedGroup 6 0x45541b185630b3a166408083d1265e25cc48d87d513490f461c989390f9e454a1b1c2450d86130ca60427f8f0a0ff498688c7075e06ba0ccc3fd04fe06640d7427f87fa1e140b383af04fe066406287b884ff1dd41eb919683331e14080834f105206641d481bf03720bdc3d580c50f2a067c4a883ed04fe0d8c1c983d10c510d8e4d6897906c628f21f6c75512750666080834f07da06640d0827f255d1e1e0b383af232d130e37c86890f0e05ec261810087a30f4422f83e7109e453c4708937117221f44af48f1818a0ff44fd48bd833e09123d0c959033e29623c2c3fd056d091e12382b7018a0f6c1ec893313fe2984521897b07ef172405e9152848f1e2c1238905130627ac88a899f07b21e82123c247056d0c4e470914f0b960fdc0c64247818a53841da83e7109e23848a7876f0c0e17e40dd81b907b20f4c3548785133225e44ed81610b9622f40c68ffd06260c5c4239079048e434a3c2c3d9076a0db447888fb0c521a4c3c248f1818a53841f3884f11c220ce4ec8128903b20cc9918693131104a63c58129077e25ba1b5c2bb06d51926348859d077a1b0a314c1bf03720bd417b86490df223c40b3810f1236166431494f7076a4a4c499462987260f9c4289155037e06e42cc91a1298223fc37c835b0c520bda3c3c1bd03720ebc1394785820225b4492471ba29e238452883f7a52a3ff2062c051018a0fb448287b1035a0f541ee890112660d141f4884f11c2264a062c81d07ee03121f9c5cd0f09031640e80c507e6274a062c81d002e00840df81b9018a1c6c4e840c580a223fc47e8773232e207400b8021018a044c70140c580a22074478839702d223dc47e81b91c7a0b5c75383fd0f0e3dec3d38905018a24cc2e586db105923f6028899b120a0acc4a782b511fa23dc47d8b5d1229266e19f805107be266c59e471b85ee1c6c08a4b3d920a0d1c47f43f787ee274a52fc5af01ca455a52ecaf915d226c456b4a5b8b621e2252ac0cb004a0ba4a40432d845201041114329865a0ca41c54a53858a4ec2525c739058e0cda520c4f127cd28de1d99506943f0e74a6e878290270eec4ca88132a59286e5a191a116790b8617084fa94330e449204a17a03604fc79e42d1869e0b4220cc7770831096e004825a93e70e3450d41738b3605ca4f3c3431e81266e1d6899a93931cfc4e449878b5a261a3b5c5d50ed51d3600a874c914f168c50b4165808a0592311c34f114d072631181c8871312a41c4487586ea21d245ac69d116927860048e3a85cf0b9c0be800a849b0e5412649dd873e432a1c2c385283d26de0b3916885a30f4c168438187724f02161c381058522461c6889093630e349eb4205869e08124d4c2c70ded268e3d981ac9343149443488188bef17dc2ed499d875e540c13580a70c0e17e435348a987b60e2a419c017004206fc0dc801d0efe51fc37c85930b3a0bdc08088328c531dec0dc83ab0c5222a24cdc1bf03724dfa4c9c05107b223f44b587b11249260636a93ac92b70d0415d949092a326044d8899e87a30f4405f80bd12bd0f464d180bb12dd01463d8877300a20ec41e8919703520ff44a843d187de27541ec83d5076a139c3d889d707a2297403d89bf13ee0e341a083e1109e23844db43d180a20ec446387b112b60f444ee495b80a20ec446389d480a31ec400b801d133602a40c0881d00a2256c46381ac92b726843d8895b132628dc4d4911514b9256e00b801d133602a440e805113ce005c00e899b015220741da87b1133a256c47687d3132a27ca4adc7b112b526de51b90991351268600b801d133602a440e80510f624df2028c3ed00a1266e27389e1134226dc1ee899a936f26843d889b693e7135c4c649e789ae27aa4f0c9d513431ec44a789a107da277640e81a693ab1ec40d649d38f6206ba4e8c1bf03724d024d8c3c512c9116e1c8845a934306f40dc83a704d601424a7c1690ee6253a4cdc7b113ee297403d89bf071a451451b4981933e24144b28f2d13fd25b62c986c286c70ed492280c3229e213c1f3836326d5258635f862692b727644d1896b146d25661228a588adb15b432483a1130520a60df81b907520bd23cac3a9069e20a2170c7fd11321d7a122c8a9048a0b8213fc1bb037e1d1419a424591522524122810103721eac3ca827f076e117c4f089dc92ab1be44d8494986b60402314c5a107220f9c31494c084ff06e43ca827e8f9f26844b680bb121d1e461dc952c8adb0ea432444c3837e06e49a541d9869a0762122c7ab0202091419f88290752130c3e78a531332170c1a289db12761c7c1de856d0f211f3e2618101048a0cfc45481b90f2b1684a7b94fb0c531be4428862905f5130e0808245067e20a41d488a914c2266c2618e57100a237c447427f8b4254b413f8649837e06e4188c2f70c560bd213fc3a91335091608088a90c0206ec30581bf048a1c7c3a9834f10520db4199827f06222982261c08d12650c462d0810110520ea4261899a84ff008409b810110520ea445481b90622294c2e18999037222a40808311077a20a41d4836d0376005c0de801d0c9202a47c28eef0322213c7b188e10f2a1acc13f82ad13591926046892a86230ef41c885a106210916080835b0042040449d813911520e440dc88290752091452989d514aa16841db831193761f3c32442458722) (q (ReplayFast.packedGroup 6 0x2472006c8e114620e4c1f9858f1469001e0928123023e05843b6877f0d3216741dd83930faa0cfc0a48145000e39ec0c7400782f6112c00680070bd61794200878508ee11d477d8f5101b21f8c04a478587fe3d1c7cb90df01b2080c490852912051dfe1dd839328a510062008f9b01b2248499b89028bdb1f5449f8a0107921db40b08405080617b48aa87d70d3227c42ce810f13d226cc1cc858f13ea3ad440788eb25da27b22c7c41b114e1be40bd877f0d124b12007c7ab0faa1db40b084050806003c50083c90b1e1eec2f6c80913da1efc483458f927e16a42ce859913d227c43cc933511a6525c4fa400f8f56003c0c385ed0b1e06922f6c3bb0eda0584202840310921eec4278809105217b40c6458f8f56003c2ce85990b1e2894128898f102617b4414881d109d163e2ce85a907761eac007858f101e063475a811f0bda20a442788e107e64cd44909411146917b61ff840102920514812902308ee3c322c7c3bb0726215c1f3400f8faa1db40b085ed001e001c20285eb080603d42c78787100e2024405914f101e45543eb86990f9a213c475859d0f320e4c1dd85970fce008c0a781030f0a1fc44628731261e257452789c70502295a3ccc93f13e220cc4f4841b0116029c2928583130a1be4906839d0f311e1e2c787d507be068c3c386270d7a252a2c7c7d5028604fc0a087cf07f6050c09f81410f9e0494091811f01ea1f7c2c789cb13ea22f44f880ff069e26ca45ec5cd123d163e3b68161080a100c1c993f5109e214447088490fae163c2ce881d07e64cd4045895309ea21f604e80a3004920768a7887c8fbf0504092811f01ea1db40b08405080620743eb86990b3a20cc1c993f5109e453c47087df10fb293c51887bf12391f7e3ef83f3945e28a41f9930e906727c43ef89e8903b0504092811f01ea23944288829140227d440e8ffd0b9a03fc38f92db13e120a61c993f4903b24fc4bf89b28fab1db40b08405080616841cf88490f761fec42788d31012456ca3890850f02491c07a86f90faa201c092814127ea27c49f489f4900f29440c683bb14011f5607a87d514a2271c2d389de8fab050c09f814107f61f3e1ff8401220243fc23b8f3c8f830e7c4dd83e505c61be442886890ffa4fcc8ad80f527d21a4451447a18a6a4ed23caca2f09be24d23c6c5c90b9629123c3c93f0f5e25722b7c76d080a100c2b787d329f51e162028401024a14e23a3c5d521ed143e1d0927e851707bc1aa83d3296e0a2c156450d8a1a1594287470182f6522c08c46f18df245544e146eb8386066a293c5af01ca149a36bcd911b362ebc9908ce68d57286c59b46a98e2228dc97a89a08d33100c20287ba82e30e3407d936902e118a62d5940b22ce03d446e8807274d15a634c80b880a7156c8d0805311ba15a4426842c8c1701149b781148c0f0abc744460185424c422fcc3cb05663c649df81ef06fe1c7c3c682a48adb0fec01345518a6a14c482e41ab83563322261c14f1e09117e1bb9198888f213c47083bd0b7a25d44b643d191c2276200ec69100390d8e82e90650a62417a0e3c2d72502071a00bc01714bd0bae00b8a5485d3005c22342d1802e1d1a0e2c01703890b3e00b8a0a857b005c4f24019802e006213fc0170de109ee00b82ea8317005c0c54279802e1542123c01705d1091600b82d08467005c1674205802e0af20f4c01704f5070e00b8278837f005c10241bd802e07a20dcc0170385064e00b8192827b005c09e40e5802e039207cc0170dd502e600b80b8804b005c012406180c24bea028c143029e4132010c143029a3c6a00bc0510042005c11981ae80a3008400b80f9037a06e41d7826b014e06fc028892509ba243a0dfc01701f206e40de899c80431ec401041018b9a473a010c01701f2181c2fc81bd004206fc0dc8101129240248a38829230e1c646eb41bb8e7a503a0d4c7c1243d06669239151227d04a62d086c2818b0edca96401d8b3a1b0a00bc017018a04a4273892a802f130c09485d907be06b409483df0bb203143dc81a903320f640948017037a00743ba83030f0e27241ef870107d221448aa84d5091226320d4d52b02530ff409481af07fa04a40d481bf0c0203143dc87750bf2182c0cc83db0422249403d89bf14b227dc303878702fa49dc9ce89c91456275c1a083b70d56429c52386f925ea1394507412987fa066406281bf0f56040409489fb14c21e844bc83d129c20d6c96c83bf13b504a606287ab020209fc12288bd08be091c1b185990252293438c89ae825303141b185990b3a0e4c1f3884f11c2091445e8101033206ec1e9856d0dae04a41df89ce82534cbc094891a8adb0e4c41988f6837706ec0de8787237a161476b8972848f09fc1c980c5117a1eac22f83e710a245541fe8101048a0eac2ef86070bf2005c0de81bf03720074354835b048e0bd440e830302f6162425b427f87fa03143d58101033206ec00b81bd037e00744ff83d104fe260c1ad819f048e15ac1908965237a27bc37c88d30b3254821e8c2af033109fe122893d1306241497489fa83330ff4062827f0f72031413f81990f0a090c1e888f112a2067c49e810106b615b213fc0c50f0a066413f83d109870ff448284d913d50f4645e896307a224ac4d6897913b602ec1f6d13f02464a921e8c245117a258c1c983e710a2) (ReplayFast.packedGroup 6 0x1eac4938393012e0f9c42887fd109e238448f8925295224aa496c5c7105924ae493839307ce21448aa8e910d12459c37c87fd22b603d42d095050106169448b9513096d249e1de83b71a21230630c87058e0a23044454925975627645cc491f8726067c48283e7109e453c470891f0d662474a0893a51b0924863bb9228923f4f8c0cf890507260f9c427890791c2453c483891d982a2764601491b967e50445cc4915846a0abc9f6464982ce0ebc05382510716551c13943d191fe0f442b387ab012e1924482c3bd0776305247dc88d111519261c983e7109e21448a791552646358ca088bf887a3159c0cf88ff0f56025c3248905077a53ec935884f07a2358a324cb910c922eaa47bc097033e136447b45638ac61792008c8fb11fe0e4c2b380970022245464c91731785245600880970f5624546c28a0d180524561c981a9228a3052008c393002232648a287ab195100460cf80110f560e4c90f88510ffa52a448a83ff122f35e48a28d8c922b025c27284d91a910b7616e954080230e4c5cc91450f562eaa003c007002121e6003887890cb001c432488b800e222a487c237048d23ee47f8567012e0e4c47d873b1ac645143d5890491f7025c48783930f5623ec42891552646324c6b98a0d17f1243e04b819f09be2e4247fc90911fd1efe63187bf18a124263db8566920f241ca4e87bf1a01241e6888f431b09241639d8d7292070f04091890181fa4bfa47fc09709b234a247ec47d0cbe50522b3c87f012e13646c0424d87260ee41f088510eda54b4349822f214e159c12648fba43e53ec65448f983c60eac1a792df0e9a09ec0e1884491ef2e649748c5091e70d14a1048f1858a21f2463c2bf1f991f7e1a587de918b029c042487f89ce025a419d15f1b05201e38f87f1a55e25323ebc88f22da3bba0dec1bd281d0c461d481cb057e0c4204bc807164e1ec404b45e5877a450c9054097812e2a4c4038b270fae2ca44038b270bca2bdc419839f0fe120ce3d58b2a8bcb025c54988070bc9204e9c4918e888f03b409c40e3877a0e3c8a19098812f038c59387ab012d038e0c385d9035a1eb404b40318ffa455401840979656111c56089cd163100c6003839f0b42456c0bb932301c600c404b47df87420afc7e687ce8fab0afc1a692d8888f2cac22387d507922b5457b838d07ce1f7c42747d59026201c3ea4829820e022a409c44715aa2cac53c8397118a204c5938a79165620a43da8b2890530a24419480789aa2c62223cb2b100e111c59388290f622ca2414c5cb03462bdca7d8393077e213c57383d3057e20a479744479656061c2ec844713462ca2223c87f15ee111ca7d487f8fc62aac24488d322aa453c3e7949d15cd201e5958a79100e2aac1cd8813164e21fc59487b5118b1fc457b487f900e20ce555888f11a623849768b1890530d3c1ac8ae703322bda40ec187034d204e0c38b02900f1f8c57b83910fe3451458c47e3856215b23efc8e113b22c623ebc19f14f11f560d18b268f9f20244728ffd14a21c7c08f894c8bcb068459342d185a217923e5c39125f91e363c680b88f831c6493c47a38e32169a3ccc7410e6e02e23cac23b048d1c8e391930e8e930f5c3a487a28f1b13dca1c47898d421e223c3c4f10bae152a3c2c07900490d9e1a383668eff170c4164711868e0eec50446e98baa04f40cd4699a306256a189c9950626213a10dc5af027a039410d45eb8d26287a00fc3930b26007c4e145e5827a5262003c0070bca17ac49345e589ce001c2f2462989f204bc08293a88bdb1dcc278871123d60472189c1ef062517ae26a891687f30ecc2da83f9103201346d284330c5e28da2f2c4d91471163e9d284c1117115be24680b8899f45543fe915b12aa459a211c5cd25b51036000858c800f001c206890909a2245a206c00709ca13645034405885e229a200c59f125d0fce0c39352801f049c4484007800e003c47c84d912e1003e007819f11e613644a5421b88464f620c7c21b0432121a007c18f001e1ec43d58a62801f003c0c783910f62451451f418f88020fcc0c7800f080a0e4c8a28a30880b53ec3e58850831f10041f987ab001e001c4be8a4f2642271c0c794a90aaa1ff452b88510b2e0fa44ef833f08070afc41b43f387e6100420187ab07fe1e52201c5a3001e0ffc2d0815f0726137c2b794fb0b86214431d8a2888031eac200895d001e0e4c8a2894a8803003c1c98007033e25f48a2897087ff106c31486f927e654dc344840d24910fce00388f907e624740cf88f30b42057c00787ab126a0ef42b785c312421f04278834527ce240a1f9c00711f2067c47985a102be003c3d58935077a1db4202840301fa52a4283940b0ff60d1437c884912062ecc3a285c31241003e1f981a1001e001c47c43f3920e003e3d5800e831f16841ff840501fa1ba47bf409590fe51c2007c7b70f62001c4fe8a0112ce27b400785c7012a13344f440958b421014201876d02be21243fd8495073e168472b8175010603d407e8832801f067c49f400d82de0692003c7b1000e1eac531800d101e23ac9d286bd147d003600387ab14c60f2451f94111259001e3d5878d0f6e1eac00784cf0bda0eec1c980071cf6201a003c5dd02c21db43bf86990b3a100c20287d722aa0eec08f8125000e20a4427914f001a504449a8921297a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17541e780d512ba25d42a549d1856a0d744f68675247208a411581cf139e1d141e58bb31496274438e49f18be23df24f7c675090927b60c881a693d70fec0de49e9846a25f433493a1039a4ee401249cb817a327241fc7ad13961d6c339866d107e13dc0d38191258d272e4e581a693cb05ac8fe49df834e0fbc37449db8b1a275e33e86a693a7072ca26918693a3069c0c89498939f472c94f854c93970ad41d1835d079e06442ea8169247208a406891e1046e152499b89749393404c86b814120a1271e34e8272938708e4012849112e126fe90294ed023118c6138863104d526d63b4851d096526ce490869c935f4ee434e498d879a0ac411a81670746255c127826b04e206140ff825b1b964e043b44983846a4a2c13582710c621a9c33d93ba92eb16149fe838a92e3009447b808092c702f464f495d8f321bcca314653844608843ad86750cda01bc965865292b30e641cb8b8092a30aec07d9454929f13c47b247718ee210b24a5c47d008612124a4c57326b124f60988516923303249c948a9876e0ee455a483f81721b4c45a4801877a0edc5ef462ba4f218ac12547898e822542387cacb15ea29bc9908afa8ddf2c9453f8adb26422cc2338c393072229f2306c16b100115e627b869c8a3f0ec43878788837b06f4a7145179296027c01242e58af229dc07d8ad285bf2adc9228af285bb1dd411a88a883cf1c743b441bd8bb2252428f85d9035a06f44a4873d0a2e253a0dec5d9035a252439e940f025e0f742e98775075e059c0de81d70ce2246432d922108ea550417282df0ed1075e27381e6837b139c4a487a512f61cf4a078133127a04bc1ee811f0ba61dd41d781670bb225c42b985751036151c4b193830cb61bbc16e90fb2a82075c1bf82730cf6289c174866b037a109419f848700ce05643fc885311360fa42ed85bb15e50b7632d873d0eea0ebc0b3860d05ba11d423c91be8ddf139c128855b09ba2c3a306c5f50be60b2c92942dd875e059c16e86ef0ed1147e41f873d0ba613c42a381670eea16bc2c69031075e1e944ac843f12e2041c07280d511ee123c248818b0a82147c4ae860c92e30ebc4c6818492b3174c278854702ce1dd42d7858d14224e0c08391a3281e04d24a7c9af0a991bbe38e86ef24a24b0a16ec65b075e059c16e89272586256436842dd8cb643ec17482dc923319d4243803f01aa0464996838b05ca1da2338c133127a1dac1d781670a8e4ccc2b981850322258c085947d0ce20b2c4c145178e7a1daca0783dd0ba60ebc4c7854b0a9a37cc32d88f7030a253c28b91bf009a1bac4b8451791ee0ebc01f891901aa1bac0e58516929f0ebc4c781850a9613dc2a689750d3a253a4d7d383281d26b609880249293139c4a489a589ba135458649a389ce268626a8af2933f132c5794403869e100a4cec0231591266e2ad8b249333156c59149938b762c7a4c7c5732075263649e81ac93132c745688053162d26161bf928c8d3b1a8c34e80b89297252c0124983a8c619aa4bdc5930b222c8a4a4c5d912f625224bec235055e09aa4bac251020a078c1d7816712ea0354652497b8c8e25e6389918e92eb078c12880a70b660ebc0b3827b01aa123c4b682730d461a7405c843f000225ce2598e2b096d25c621991ab0c5e4a6a4b7c7550eba0be24b6c0092851259e04093c912cb12443cc4963827a0354040493d813624f24aac4e312a924662b984f9123119c6910803f090519ae335867101711bae1ec86ea92bf0d141a38cb880a703fc029495d84e6083413849598596518a4aac4d71a9d02c6058858c929325243234747a9321d1c32f895092a74f8445a495189e2062c3cc84272a69252e06a93a09293094405381ad1292252c4a8494f8baa253a4a8d18f0d4a17543aa894f8ed6152c910946c929709440d689490d4a029c0979221096925263b982510b6617540b384f10b1a24fe24780e4927b028409e493b8b0a151a49cc4f70a95249e11a82af124d24de01f88188d431a8451b4935847209ca499d377023124ae1aa8220924f0ebca5248f7813623da492c04b04e5247e1a189b4923b00443d9887e9237006c07490c8922f50aca5449098766463c05386a5242521fe00887b110fd23de050802490ff21fc47b482989ea20a2483cdf3120b211412348fb81fe055a47bcd35012e01ec670838d11ee365c8a28d808d431a8434d80b891cf0f4c9af48339cca239a398c5f5273108ce2c686f509f906f611a83d902d20ea46529451046606f235cc7fd2291004600880970d72304c47b88328d7300442b389091a6e360c35c91450e611ae61c886b8906720cc6cc48f78f56159a1f6c3bb07d91cc63d58d988d73067c5d443d187760072008c01111fe025c2b388f70f560f4404b8905132a213c499914f10a21ff498b891b12564554470891d25da1a4c48b86b50d72241c2e581991ffa28cc93188cb0dca335439886fd11f50f4663194fb109e453c1e848f78ace004447b491787261a4c48b87bf8b3251fa1e8c7bf1771004604b856711fe00441e887ab123e0f7c4928927034924ce8a788e112561e4c9d285c7180524ae60a94111b09249e0b4891f0726249c2d0943512560ef40df8ce292571684a1a839307ce21443fe94a90726245c1ff800122ee33548a28ce2924f2eac8a28b98924b23fc2b3801107a2) (ReplayFast.packedGroup 6 0x17c48d9482b87321db441540c18b4254b202dc689287500c6060805b006115be25a9227084e15ba644cc732a4503ce1b780f298e71184236846f1e9131ae026842e9633039c93e48839632220c9824021a9a200847f981471e09318e8068ff1028e3c0a628c5310a6e055a58cc5c31631312e34080c883d70dbc0f548fb8aaa23ea623d4b904a930a65d780b8984f04943134c258baa17b260cc23d235d1d269618748981312d425b8429091e0092601d36125792fe60c6914f109e26525f7c55521612f561a3918500452ee61c78bb8808f0ecc2da9343008d2f361c985e497930ef4a1e4847a9722762141c22d05064e4a0dbc3d7280d06d60da81b7108d2f0e05d8fb497732ee499c490b8d7e242a5dccc2912b12ebe1e981ef06aa064c9fc454f873e153a5d5c65b23c20a9a1b5c39906d52ea681880e5226200925d3c11f0845297e1d48a5e97331764310c7ad035d071e31081c694c3059c16e82c514c1293e07d80fd199d15962ab85bd07861ca452785651d592e4641686bd16192d768cf8488967f1be44874b3d87fa4792527cef3024e293a59bc2ef165708ec01248c7869e231a594c27b03092c9e093812517a92c66093872922fd1b863708d06921f0ea40b483d5069e0afc96f8c4d05ee518ca3082ef0326243a57bc4e715892b9e68284d715d51ef62dc87bc95ab27940124ac1888e37ca555c3b900452a4e53b907b155129e611d8a0e94c7155c2fb4a61924e070c30347958f2a2e9a52fc1cb12f9243e4878fc294b3249c175860694af4a9c94b811894ab279408c4a538d7a2bca527c72925e5126624c8508949b09c4137837f046e073412383369497336c4948d7e948f0f241294a01878a094a0edc3bd07762ffa0e2c74507a6059c1d5834f038a0afc87d8a010e6602e4098824524de076c522c02505ee08ec1774a438d7a189a479c3bb11e523ee1a188fa81271a540494a3f876e007251ec38f071a2a7251cc13312ed28ae2ec85f98f6606ba29dc50f052e14ea1b4c3510bf1024e1c794cb06d2024a512c3bd1329287e0f78226943710b45484a0f87a649fa505c825152d28061a7903c93f70d145e549eb89aa30d2013c34b004d27a630680248d1f306c6078bd3123e2f7a049d07b01261a3a4b8c4370ed1258e7e68b448d0b124c342838a8caf258c32b496d81aa25c24a8c16b28d105c61a3817092770e5c4a842ef85de25b22bfc57f127526161d489848f1f154c3c7450f8796143a494c555125120061dd880093bf06f448e49cf88ee4d3a303c2350c0d07661e981d8804f0ac401341c587a60712455c3c3115510de31984368c770e7c31d49bb872226ea3f3c3bb0fcd0e161c3838486f70f641bd416388ce058a4dac3b9077a2b1a4c6c0fb25fd262621f933693071354635495d8752194a4acc38f11a924de55e86bf163d23be3b18f8e917743ec38b80b88d0f1244343404783ba012c0238818907f00f449b47dda9ce256461247898cfe28da334c75d0a9915b63ae854a839f174c8d18751145506f60de81cf056215b4334478782661d443c346698fba13c40de81cf079a0ac411a83a30bb21ecc3c483530e8a4f9c47781a7124216bc334928b130647e404281850d3a19b44da47898fba06f43d681cf0bb21e244d285ab079a0ac411a83a307f623bc0d38251014e4fb44c6826b2352551c12d47898baa05a43ee84f1037a073c2ec89a50b56254c4f4878913f51f760de81cf056215b427381bd0f6613544c446b9956627345684657958e2a640618b1e8ca74554329409b839648e4a4f83210136274a329d1250d71102635f8408865723dc0bd93b0839f06f44d281cf0ca60cac0e781bd143e2572329c2b507460f2c1a880d30e8a064441b833914960dfc16281f327fe2892195c32b0fba073a195c1bd039e26942ec8a1f107d073e4d281bd03ae073c1e58351065601b43a28a0a865726940eb81cf037a0d441e586750e8a25040e68a0a839f075c4d281bd0bb20cac03681cf0a2e006c1f789df12ea09448ed89ce839f075c19589a5037a1764036851709f205ac00d82b507460fec1f78a0113be25d412891db01d2518c32981cf04b61e642b8854a865726940eb81bd0bb227ac45d86d3116a0fec50791cb0cae25040e78a010f320cac50d854c91770fbc2e988ba93d727ac0eb4a35952e4eb45984a338cea08aa518c4d5157909b6907903704d927ae4f581bd056a43424d2c4e7134928be7ed80db1e69281e1e589208cd30f3415883a3247a281c33449e9879a0ac41d1923d140227a2515c2a106711b8e3ba86e2945318947704a278ba6468a512c69d13f9287e0ce80d28a4313c40378043007e1482505c93d1415283e15a81cd141d286e0ce91db04a128463a580b893ff13dc4ff4a0f9282088433791de94170cdc1628516941347849c2833894030294500432b87de0ad41d189df034e08dc04085d5230e16241959332940f44f40d388f702f6280e0988a529403027c05389de93ff1d2c4d449fd81aa0b3a4fbd2cb13ed27ee40d854a939702ec4e5496393f602ec4b149fb981202fc5e4497580360054a0b86e88de70e2c4ba86f30a9527de9b7813493eb1ddc34e887493db47fc2a349d180122502261d4d3299e0544261495d8bb206f43d989d100da0e8c15a835d13da19d44e782230396073c50180d3282e)) (q (ReplayFast.packedGroup 6 0x18242de84e70bb61b8c44c490baa3a395c62d421187b205a44a08357001247c410842a9847a0aa2181c1e30605222e107821921c11f661a690c48dc745543fe95290dc6122a3d1c2bf15811bd63c78ec119610dc626a8b1683a3074461e83708cdf448c29b906686af07c4337822886170d5c1d089d106151b8e72b951d155d0b4627881690b561b8c24682d08ca7123c374430b81960f640b4822b04520a5c0e8830a8c5308ec9d0411189e20442304c4e7194915961ec862903c6070c42286e8859717d42f887528297052c79042b58c120b2c1f58041056a0f145008eb5101e23ac2c987b30f5a139c51a42b5859601041f58609056a1eb415f87b306b2155c1d0852b0aca1e8c46587f10fb21c7c3de888b27ba258c44c45658f5a0afc4d287b306b2155c1d0852b0dea1ef4445889711323f3447085650ca623645a24653857e0d64a3083cb0742059c128946303261fc22b2c7bd113245542048489177d10263de889711c2236215ac9a5059601041f586090f660d643d685650b261ef444c91550aae0e84485840909122efc9978b45056a194a2b2cbdd0aca306a485c5570dea1ef444584091132303c43d91552a7612245a28bbf04a2029c07a93c30df20ad44e9486789122ed2304c91d12160b2c1f580410f6617640d387ad0502219c30484e7133627342ad8b168c130f14a6a89470186195c49b860892170b2c1f580410f661eb44b585d9034e0a04485840909ce5252485cc0f0ab6242a4b5c6f505021f62485c40909ce2a62445c4091835219e2c985910c7627346c94837818602ec58e47d98b2616545a147cf980e135c54b4771954e54b458e46f58b26164460646af8d260e74485463b8b2616446be456789ce135454743eb9306010416587b30f5a1abc37a83eb0ab6157c2ab89a50f661bd457b83a10bb2159c1d6863b18e21f3c463875f89ce29a231dc55b0abe27144048cb50e3216ac31d927916b10fae57b85930b7e176ca99875f18f20fac52389de8ebf226444b835907420f2c15f88c71e5e2d8237ac9a50bb21bd43af85570ab6159c1408cb48ebf164ca9985bf0b26176c44b914f075a0f247568a510e3e047c4a684e715691bd62df87b306b232bc56286f5112e10b43af8ca30502329a37ad14f138a31dc1e589c087d7164c2df95330bb60fac60e917911311abe2738a8287d72cd45af86af16ad0eb62738ac685973914020c04113061f64020888b134a1ecc1d085d909ce2b1c562859305962a6c0de819d0ace29a43de85651132231c55a42cb8f662b142c98489073a23743e8884d033a29a40ba87bd059603d41bccc99012d0b2e55f8771158d047637a82ca808301043d683ad023a2d74a7142ab89aa2b42020c3ad023a265c02087b313be324c2c987bd112e238427382aa808304741d689970f660102155c96b15b501061d6811d132e0fec1d68cc51926269408e8997198e01040eb894100da0ff411182ab08fa47348e585d50e8a44f409993e70ed24ad496d837928d90aae1d68477083a106c66582ab123a54ec273952685571754a3e871d0ed21d148b54041998a0eb46498cc70b261b4c4d2811d132e42040eb8867106e019c107804103fa0aac3b492f50e3e332c2ad90cf27ba2b6c61883eb16d520de24183fd045247348e5824b106e1d148f88bb290cf42040058867159a54d2665ccd309ae2b4a663c67503ad33161d6811d16bb06744cb4acb8be609024cbcacb09ae32ea4bcd1d11042503a1d6c3ad11171eb43ec4879816a1ba23ecc11d134513be553888f16390eb61d6811d13461ecc27746478d8234ba277c647033a1f6444581bd10f2135c277488b8fb20f1c008855710f21b1c26b9529226d21e62738a748fb306742d8c97914fd13be53e8a6716ba25aa245ca7d0912299a1d6c4d5075a2692213c88b10f213bc24587d8875b331421389970ab6155c66785b1075a05a4612891c884f33141e385d9084e331c2ad85570abe159c6658ccf89ce2c5a665c4e70f822c02663c5bd0b2a44dc9e78936884f33142ec89970ab6155c2af89df0ace109c62a862b1881265e1e38595132d33162738b1e8853139c598442789ce2aa2168c429084e0b4265cc55f0bb51dc62de8770996b135464b4cb189aa2e5a654c2372741298e38c810989ea04249ab4a1989ae32724c9c5bd132500f601e92b492f3135c5cf46f196aa3bcc5a346a5a8c6064a30ec7390c3904764d286f109ce047455989790f4a2a6c5638381871e451455e411d89ce1bc44d283b9070228644ef83b10d4a155c08e87a515a62b6c2c8899694330ee451e83e7109e23844b587a515b50e061dc89a50b620f7c4bc87a52a221a24654887f0b72155c50c8a63156229fc1c783812482020c2c894031649298e2ab85b907721afc2b285e514c644dc1c7952911962a7a654c9a50b621e944bc83ad02d217542f68a63194b135458f4a638b7a482c2f288eb071e21342168aa891531e9466d46f1993e164c2738ca5156622a454d89df14c61ef455a88990de2243a454c5930bb254b424488a911ba100c42687bd0acd32962c983b9243e54b442b884d0f7a13544ef8aa69927324c56c4c9f89ce135458e4c998e323be250cc59514311d7e271878f0ebe3234651931f16bd324e26b8cd898e331c43e08c6e94c70d142dc83b70726164c5314c8fa60e) (q (ReplayFast.packedGroup 6 0x14c5c0426190261f6430483c705be010400f84090d8e277c13088e50ffa455427d87b30915204e16f819d0fb3007c30483c705be0104363826111da1f4c34689a0881354a420447cf803e176440946c78d8e24da3dec593003e26944c98a7f05c213ec47f87fd0c56226465c8b0a8a1703fc2854609803e18223d4cb4305c2304a2dfc62b190d15ae00f8a9917a6269402982e1181e305431584e317e90b7e2b3810f05bd0fae1f58c8100a631f216fc4e7146215ac4e68ad10ad627343d482df0b7e1abe2c98b1c8b7f277c64f86af06190b7e2df920b11d623b440787d30d1a1ecc16f47a98ad61afc613456b994a007e00f856a84bb175c0b487750e7a06ec461848d04ba4cca00fc01f17311a6634c81d68c372a5c3e78bc68b23272c3d445538d5201d4a17450b8b221e3c27585530a15007e2738833106e186c2eb87d902ce1eb43ba89a5068e21643de887f09e2230c247801e90b3164c2f58806906f277c3dec7d91066164c1a3950d0f7920ce3d28c9e900f014c55447d98f5a268a168c11f0dcd007e0b485d30eea230c168953723a603d437c801e8ad7043c2b54373846a0ac41d1808506e626ca3e7c0bf0176301a3d4c83715891e8e25793a08bef0d1c2fb476b8bae06da21bc4a5086d191e35f864686bf1ca41af47018b56302237ac3af14c117be1aa85ee8dc7166ca3345f58bea2eba08ec3eb18d903c6078811c8d53027c65445ed8e02002a0b5c16b1235071e2d585ec806f00dc0e343d7963a0f5c598469987fe2692335ca8b09ae2fb22d3ca970c56169a260c8d3229e238445c93a509822c5a329d4d721d117de2de85f68c771a643d445f7877a17da2f7c3db0e7e51d22d6c36f0309169e5058a8c8b1f2dd48d08b7087af1fec8a788e10b1d0cf61eb833c840b1d54102940e8ad7139c15544e18d7a24da26ac4d71afd128e779880310b10e868e488d286e32e7426b8a7c86bf20cc779430d89aa2a9a185d1550616223c573430b89122dd217fc12b19dd0be6335876885e320041f342cd82da29e215ad18d055909d6178827484a7342c7798d9283d32a4c587410f821e17640d681e9059a1f8c15a4211861a056a0f4c9a5021e391410882ff123a155c0f4810f05f2164c52382530f7a54cc1af8897113222048aa84890f021be418588cb13d50c2e09289eb0f5a169c62e89ab0fe10be610882ff123a07a417c830b263e139c2708b0886170c2c273897a861704942ab82cd056a0f341d58167021e291c3de9533112e220418582bf0f5a1ccc6c982451d42201c2d3430b8f5a345a17fc21103d20be416682b50f5a0a040e282ff0b260c2c26a84e715c50c2ea99855b09ce0dc217fc2ff0b2225ec6c9915f0c750bfe573953309ce26620f4c5d9021e06b410881e305f2043c16682b505fe164c185891d0f7a225c44c88e122aa12240f488671de61eb45df41e9879a0d641d58167057e1ccc0f4430b821e1eb4140830b09ce2a02185c30b09ce5462185c48911ba21342738a1a85ff043c3e741e9848a07a43a68b2a85f31ecc2ec810f03590a6e99984b2847b45043664211821e2c0a0f4c2bf141e002417b410f934a0b3415a810f0fc608442ec933e821f26942ec82cd056a084408781e906b6078c140819d0e321d342b581c30f461ee20f4c5d9035e0ff42ec81af04221c6416682b506b2298c11e821107420b3415a835914c607a417f891d0f5a043c17c829b06fe15f41bd91a72366489c04185b90aae0c2c2ed84e72a510a6e0f4829b05f307a438c83d902d2291417c42ff8e320f640b485d50f82042400081c30ca6230a11ec3a107b205a415f85a705ee313459b41e98e32224a087c2110f4a236c3d98719059a0ad41ec81e906b60bfc11e84a329c6479ca01810f0ad64a8417d837f1ae108f610885ad145507a610887a511b61c6416682b51456500c2d684a32a16479c1ad82ff03d208f41bd45ad821e1aa22b9c5ad02d2309229dc1f10cda08a2108c211134913be22c9128888f3d6479085371e950c7e2b9921c84230b3415a85d9042213bc18f83fd088e06ba277c7ad0c4606bc0c881e3120d0c7e18f819d088f23e438987b8863f0d3c15f816907b206bc1d08733048a169c17b8c4d0166002429d87d88537111c3754211859a0ad42ec821107fa06bc2b283ab07b20c7c2eb829b033625e444589ef03ad0c7e16682b5042217641fe81af0f720d6c389874d03c6070c422832084230b3415a85d904221eb40d784ef0537078c1d5877507b2032c13d8303063e25bc14d940e89df0b3415a85d904221eb40d781d70aca37cc4bc83ab02d21dd42d985d70cea04e490b80ef030a12b423e4211859a0ad42ec8211033a078c3dc87130bde1764108819d0f721c4c0f182cd056a211427745ef819613be1ad832084230b3415a82110aae17640d786f50fc61ecc44c915509ce122c26a84ee8617226427386e28423075c2ec82cd056a24742b281af06b20e841ec81690cea0844065830b00da070c18f876b0e661d542f78798842319d448e85d9059a0ad42b281af06b20f64a63812f04221d542a2848500da1ba408a823b291e0bea108c91d059a0ad41ec86750aca17640d787b317460d641d090fb13be4e8c3b486f9042201b4374862927aa020c35989410ab61824658890b0ff6201447088df04c2459c1e18ae69283) (ReplayFast.packedGroup 6 0x322a14ac01f188509f61cd847e84df0f242e584cf11ca20247fe818d0e3e2e9a132c5cb07760d1409183bf248e0d841874053a7c60abc132805309120dbc157860703de0d5433a832d05d60a52029c26527c60abc24483af07460dbc11a91870c0e07bc1e99383091612c4514842d085e09bc2f7835505d65174a1280530eae085c7c6852504fa130426a8a1484fb08d415791870936135c26e855904f913762658d7889af157413e44b1855e122c25844d5949e2e545bc8b9316c629245c744c19706351468c8cc10bf6350a258c06f03de0d54114448b8c0e4f8c13282af09120dbc0e6826f03de27c48f3848b10b60cf2245c01326490a560f792b107a6014c916427d852a1d3c13e42cf8bbe1632132c26514b24a2c30342658c0e0b3c13282af03de52d449542cf855e4f8c30381ef046a01d49cd92910bc20b3c0e6931d0c4a0892244c23528364652216c625263910a63bb877901710d0600f8af915d20d0456b4427803e1f22018c0310319102600f8b87264235421f5d48714a10f5e8a28c54878f007c6168c65234231621d6c01f1b0e521466b4395a24e23b43e98eee837328dc25481b886e33224639847108ca4472189cf3301ba3e1a186c01f29050c2e1d780d511ee09aa087c01f15ae043c59642e1871a18ea159cce9228a3362158c5992a590aae15790d084371ce44d4421197c613345f24121877a0c4a03dc01f00f5043e8d08b20816f1a4c55840a5963e13946a7405d803e3622029c74528e9010635f86c6803f043c00f40398072027a00fc4e70556139c02980410562269400f855713be13ec40288df1d221a643498806803f139c00f85570ab6157c27d89df00222c8c58487ff155e13c493c883b0df20f5c49d85a727ce2baa029c4e70242549a020c2e10b7a0fac17085bd00a60ac405284ff0242010410d82110b260e6402e85db0d12226444d91550ff21e0437c86fd0df60c2c4ef8011134a13c493c85ab22ae54d430780f521020134089801b01520eb405b82b307860d0c756815b0e3e01a4a4c866a85672d1c15986528617014c15880a505c208442c983990b7a176c44c91550f021be444b88e100ba086c090801f1de629b45238b39061a0c2c378430d82d226943448041079a048411a83a300720e2c07884e3246e2db2170c0530562048400f821b07be0dc41ca82e10022269431589550f7902960528595061a014c15880a50b2a0e541708011134a13c42d593e70a9e49942b5430d8b7a0c321cac01f0851029610d839507320ac41b8805d014a164c2de85db1132455427383ad8242122a052c689024201042ec80a513490e56158821083eb08d41d18a0703ea1a7405243718242007c2d840a580720292108c12106e1029604f81a680a7014c2de83eb02420ac45d180530b7a176c44c9155014a163c6588121174616f42ed889711c23bcc1d689df07863ab415d889b0ff2226441c80410d2e29f45a980ff06860e541088a1305b2019c5c481c105660d7451943ad82420f1a052c12105622e8c02985bd0bb622643fe84fb024232c415880a5002204845d18053075a16f42ed889922aa010434b8b81219a28e435540a582420ac45d18053075a1024658409f82d20f4c11a83a3010a0e2c052809f058a0092204c52b02422e8c2de85db112e2204470914f00821a5c2758b8112861ea41b4c36926263e42029c2b10812007c09086ef07d616ec6c5805309a91026090801f174a014c5d843eb8b2a0c3625885da85631ecc10dc12129c5071e0b383b3038d075e0f78675044e01b41239481004904862738121021e0aaa0dacbd122be3362090c2b10c1204840da41bd8baa086c96d41b583ae1a3442788e1077a276427381b48197032c42241b5837a1abc3b84121856204844d283b30ae606d2158c1d7123a18242dc868d109e2384987871f13ce048402081b5134a1a3442788e113b2139c1588ae2836b18140eb41218c1216f40eb868d10ae2134216884f11c2139c4ec8b16816f16f42ed889711c2453c3b784dd02c20f2426b88b914a24e947fe81b5016e04843228679084d075e27389a3033a159c4d189a507d6155c48e819d13be1024304855b09820c34278848903ae234c83e857d0f3913064038a9109821222204c9a3033a182402087b3152e2c7435e86270246433457543eb934618244d2804107d60e6402e8689118a16f42c985db11324554244830c87d7268c3d98c9e8703092c687927885630f4c2d981ef05be5094051810d0b59097e1e983af02ce08d44908251014e0ac4042837304d618c40fa800904be255c4f2935106a2216c9df42df86aa0bac48293be84c30acc1a890c480830b7c0208261134a0e04204850b05c2004450c805309c6135c2df83ea8a170984285875e88131e3c2ca85f70b7a0b7c02084fb0ffa22642ed855f05c20e044d2826108122b1404b862b15711e3e285826114d117de00f8261158d0e063d983808a170b7c0ce838087d7098426b8c96875b0e342fb4381875a0fac13089df07010fae1f583ad04c20e062738ab707022a6a1f5c3ad003e26942ec83eb0f9e1ee21f5c9a504c20b7c02087d90f1e142c45086f90fa6463c34683ea8fb331f4a508c96875b007c13083ac8d8f1af463d440984c20b7c0208ac500a62afa130c4e704c10f1e44c88a10ffa1f4c27d868d16fa)))) (q (q (ReplayFast.packedGroup 6 0x1ffc1cd868d05760e349f246c58e721ffc1af848a8cf3082410384ee8c4325040134595939a159a24cc5c90acd05e61c894931d221be434484c9201203d40bc8984868316841c883e72982214437c87fd0d8a1322013c1af06821654013863b0f5a135451689470fc6225c1ac920b11ca0ff44ae4027804e22642ca89471a4a1fec470896287431b9433c87271181009e0d78341034e16543d6835309aa28b43d9855f07fa0e84472920b112e009c31d80fb0c6a1a2401c892a87431ff44ae8d250c750d061a0855f0f660d042af84990bed0d062fb85950682225c1d087ad09aa28b48bd920a874316542d0879110ad0de64ec85668683069c2fb83410b2a188426a8567111e234c47089d9233a215c38f8f90868316542fb88990682159c3d684d50742251a1a0c379113217dc2ca885706820edc3eb855f09331e9424c437991320de43ddc3b70786255c42b449989aa215c90a856686f322642ca85f706f213543d2855f0b4254b43d6885686f317dc2ca83790bf2157a1bcc693111e209431a88d3107603d407e88e10f7a3bcc1bc43658b3e21ec3fe947101fa1554275836509321eea518c5cb03311e363c6888b017e1492516c5c70acd28ae7ea81912099289e84f814a8f1b02ec05e85568d9f0b643678152839b19b40e682268ea30f5419c83350322117a32ec3ab02ce0afc5828751144e4e4c32e868311761e3417b4a2986fe4b2250dc9e70fb1269611d93d501020a8c8d391a9189524d65d591f489df24d427789a51e9528668f991f4942b04940938bd894273efc8474a0f854630641534a0ba1e61b7487c4a01940219aa503d0ef0db643c22edc5db0c4e126a500c6930c1127262c984d90abd244626c8592811f090c0478911011a2e0a202ca01080901464e480511fe605248084a01914e01349f4408f811e24424f7cf2302863c3a4f5d3312001277e4ef906b220205147a549df93be41740a38f3a93bf05240a88f1e93a70d141a3881293a30ebca2249cb856e0082419d321123e20ca499c9330eed27169048b40812303f4315408f811e02441f949c1a416225a3b7c76f0eda135a468c38f145a0f9234fcd23011e2df22b4c69f0ad116ee31285bb0f024c8434b45ff872217fc46849b38cea106c24141d786aa075a4d5c857135313642b549a39346444c36f911093471b6c36e910e8d471a8c4d149a5926a115c7a849a3883a4b1249ac4ef08da11547a644ef88e211bc27745518aa2441a482c5310a6641ca323c62f12090106020864719050ec61d8869b1269228e1de88a2934313c427c811893371c649f44999848e4a5c0124997868618124c9c66b09361d5c4f385e0930709543ec497b89a2136c42643a18742223a4b5cd851496362a3eac71f0b7b1acc86e43d78b7a25ec3d887d529ce0f5a3eac97b0f6231844b5819f177a04ac3ea8c3892d725ac4bdc07b0bed25ae3d88c61184623640cf88eb177a203ca6445bd87be16f443f8393276a45143948c348b7b0ef42de912707be21fc46c85c3261e1c7c0ec8c1e8b7b0e4c1de9142880f155420343f38b7a0fcc5a4896b16aa1ec4a739145169d0fce1f98b33034216f24b7c0f10b190fce2de83f3169225bc3d78b5492df299c8af8b4e880f0d1c07f840692d71eac2de43a787061dcc3bc8ea317b60bda0d8c6890bee06c4349855f074e296a4b1c56704aa255e3d684d48d2b17c487243c5878a02ec60193ee82971a540a58151029e3c0234acf1d20be05347fa423da3ce08f20d8c1b10f6a20ec34a85f692ab0e0c00482f4928f1ecc2af4941833a1a6444c81230f5a135452185669267219c41b891f023924ae2af86911075248e428885322aa1fe40ab80f504a2206441d94010abd246e1ea913d12ea24ca485c5730686142a071c0e30acd07460e8823f00491e360e9878c920b0134219440989ce10241cd49018b8a0494480401f803e4d2247fc01f25391b5e00f86d68357007c0d548f9803e29721a4c01f0691236e00f94ae918b007ca324581803e1602461c01f23d9228600f94269137007c4914899803e2ba244bc01f1585224e00f8c209117007c5e24867803e32aa274c01f09d1216600f8bac90af007c57c484d803e359241dc01f1621158600f8560906f007c63a4833803e2dca409c01f196d201e00f8cfe8fff007c67a47d9803e33c23e7c01f1a251f2600f8d148f7b007c59047a9803e35aa3cec01f18151e3e00f8d088f03007c6984777803e32823b8c01f1b1d1d7e00f8d908eaf007c62f4739803e355237dc01f1a691bc600f8d948d8f007c5f846af803e2fea355c01f179d1a6600f8a948d2f007c69c468d803e3472335c01f1859194e00f8cd08c77007c56b462b803e3372312c01f1979182600f8ce48c0b007c67345f7803e2ab22f0c01f186d177e00f8c648bb7007c5dd45d9803e314a2dfc01f18b116f600f8b508b77007c5bf45b9803e2e1a2d8c01f16cd169e00f8ba08b2b007c53d4593803e361a2c7c01f173515f600f8d7a8ae7007c681456b803e34aa2b3c01f1635157e00f8b2c8ab7007c64a4557803e326a292c01f1809142e00f8cd689f7007c60b44e7803e356a271c01f1a75137600f8d7689af007c6cd44d5803e2cba258c01f1959126e00f8c668917007c6ae4489803e352a23fc01f1a810e8e00f8b068737007c664430f803e) (ReplayFast.packedGroup 6 0x4e442788e1224e07dc1e083bd1a9a030462041f7837a0f041de8139109e2384893885122aa1ff46a68e5722b63a448b3808301ea1a2437c928f0bf6330a09cc39101ed023e047813912120804124915f03ee3102124c34112120c745db41f7877a04e41008995109e23848a792150b96511ca4e93f7031a3ff49d28c8703ee0422100c90905fa2a8a09cc39b027208040cf8a8a840304e458483930b96179455c8b0113b20e84475874f101e5274084413982720d045f9915f1a9904e61cd819f02720424a7d884f11c2453c1c99145077a2fb42e58a0d27ee06347fe93a5040207de05a811f0fa904e61c9914506820efc5f6408f877a0e6c1e0808f037a0b3c1248d43072604e408483bf03ed04e6a7d884f229e0e6c1de834117d604e42e58a0d031a1d141688c848683067c1cd424987360ef412481f7833e07da167c3bd07d62c22047c3c1077a0f841a0810907d60ef41f080c1003a023c61f8a0d059d0d061de80c10b420e6c1ef83f1003a023ca7b835f187e04aca2c86f9068221fc07a93e906b10fc61de83eb803a2bfa047c5a1077a00741af808e87c30ef4584926b1a850f063d8839a874331148a2439b884e0e8a1c3c345077a0e4c2f3850705c626ec45183a110590d8608f871f084621fa1afc7fd10a20e1c3d8847e811f0ef41c8816f28ee541423f8beb011e0d841af83e686c351dc1c388510fa60e6c47683608737171c69e43619a864c3c1b08f7f1a7d0e1ea7d8d4286c3350c23f878b02de0f7c8aa84cf22ce21fc37c87290212243c260435f90a21ff40de947706be1e9c6a2435f90a21ff40de94770722451469e4359998231fc69f431da42a2fb217ed21516010b3e0298c848553049c1a28bee8123051c7fc401f803e02442d8408f811e2d2a132c6831231092612483bb003a13346a64249830e0f7c4ea4201991a2f0455c83f7190d07de5f9801d17d506f62dc81bd0f622e220dec1f7037a2e2c5388b3b22be2e120dec5b9037a1ebc5bb41f78b7206f40d08b76837b06f45c5877b22ea45145c241bd8f5616e209cc39302721eac5fa914517d904e61ef887f025f0eec1c98e7b2a2d04260848ceb0ffe04bc3da8cf6825f042467587ff025e068c5b6412f821233ac3ff812f0f5e33e2097c12f17ae16840848ceb15be3ac46799411139a202463787fd05124f1c619412f821233ac0d087fe8213042467b87ff0f5633e41c987d682131ec43ff4079840e0d7c0848209064a19848ef820103f604e424284870a8614fc03c83830ee615dc1ba8589070e1de4214862f083a1084212863310ea04bc8ed813524560bf4a858b41110a09241728aa9155e2a7437f8e12825f04bc366837a830750741c4851127d102ae33e860c80f30c9403c8135037a08241038139090a04242a28543090e198405585a5083a183424680b90ec60b22055c209040e04e4242810900f20c9409a922b23b606f42a1866103f608048ef80ab1442006c2d495310c1a0db415440ab93ee060ca8581810c1a0e24a564079837a0c9410482070272121413281090a7e150c243819f063a07dc27680ab00f20b3a0fbc1090272081c1048487090a150c29f832504ca06f418e866123be07dc10083590026064415482ce86b30c9433082010212477c09781f706be04f40e189a4863b107c2d284ad1bc24de409e41bd864a08241038139090a0994084853f0a86121c33091df037a107c256831d025e04f40e18628863b0c9410091db026a0c742d9818507e206b218ed22b1682009a132c16925961f920dec8630412081c09c848502120c94330820123be0d7c19f826503ee067409784850a7e15142a1848703220c745a0883b09aa215c1de89a5004a06f449383f90bee23442af42a989261a04154431d89da060c9ae813c84cb0c948ee8135245606b41f894f50716188411a950b168104e6103820907c2478419281df023e09941ae8139074509960848265064a0d7c19f875d082206841ac426586c20c941af810903be047c132871f063a2f5c1f58cf8863b0cfc18e88431082203c429839b078229440c685c91a9d0e6e1fd87cb17c10d86192835f0212077c1b0875d04c90d861b0937107450d86084832506be077c08f833f0cf20d8409cc07b02710d862ea819f17162db45bb8b850b8e0e6c27888ab06c2451233cc19d0cf11986103835f0212082419281df067e212c331866109de09942ea854709e20fec1ac4679834216e21acc359033e0e6c2dbcaef09b2346a1cdc39b0b6e2e2c5c286d5224d16de1cd83910a0e354c8a28d4687370edc1de8cf886b31224346848b294206aa132c11f067e04d407785470b6e1734363848b0ffe2314923880b10820c6415d839b06b20994346435f840e0d7a20bc0ef02690d7e1ad835e87c34784277435f87f60424192820106be0f843d581ac87c3077c08f87ab025e06bc47c8b4110fa4aaa1afc73d1f924dd420b41398ffe1a344d8839a82134734104832503be047c19f8679040e121439386c51f02067c33c8209040e1214393832503be047c19f882506be35645858b8b0342347c1db839107c2213c428883d0ffa0c6470d82bb1a8a333409c876302122fbc6a9435f83420d7c43f482599f220943d88cf6904b067c5b6839f07f633ac3ebd14519e51c9e1048207090a19e419281df023e0cfc1ad835d0f56)) (q (ReplayFast.packedGroup 6 0x1f94331824903220c3c17e424980aa168c003414b82960922188c26706510bf629191e305f90c3e27891ce85fb47e428842db8dba1b7c87a41018cc6040202ad1e103f6198c9c381f903fe0b6c02a82fd0985015602a81fb0cc64e1c0fc8f3321ae051c826405585b647840fd8663270e07e40ff8055145e053c0a88f05046e0bf60bd92f102ca106c91c80ae80ab015416dc1fb0cc64e1c0fc8b410626473c11b93911035052e0f0814a80ab47840fd8663270e01540f08a2680ab01d431b931900aa106c0e58fa485a313c4999858c859b138449b86c1158d0a567d681431f6d0a1e35f8b9e84bb049452142498296091650b8143028e3c1a11bd4ab02a20514828421d9eaa3c440a18f2484370dc4243808e83cb136c04741e1828205240a28f0c806300c421a41c3805e185423590bc837b04ec1a4905483631b4c47f90da82bb01ec26c850a82173e1c06c8a2a820b1c2410d40e5890a13bc04740e39bc246e201bc6e5006d035631286fb1436138a064c481005b0874047402780f6001e0648857005a009c00383ab02ce232c1a787bd01c61dd458287a50c46157c32e859901ca042c08292af01aa1e542fb8791112d043e1dc86c281cb001c013802d11961ef41a780c901c61e9432e80970aaa157c2cc873f02ce0eac5828857057e4b7c93786f90e160994a49940f11a6039434c40e38192215c26a8007004e00b446587bd035a038c37c871303ca157a071c0c910ae13540878897000e00b448780e30bed043e003802d069e0afc01383ab02ce0f4c3998245189a001c016834f004e0eac15f82f700120b3419040c9804e067434c80c9123a1eb426a8007005a1d140e2894d112e047c4b040e58b321db427581250b8a05848a788811092431c29c84c50acd0326013819d0d3204942e2852b000e00b41a583ab11961ef43d684d50792294408b8809101e1c7c8aa88eb0fe24b7c37c8007004e1ecc2af802d11961ef42cc920b2a42225c3f185f6805b00b40728096805b00b42af8027000e0a043de859901921eb442b839321f622643dd8775068a05741ee81bb0d66159c06285f7021e225c26588d524e620ec427868903c61924418822d046e21e4143415d913203243d68857005a157c1c98699093223ca087c567000e009c2b2830e81cb226400387bb005a157c013862110ae03941c983450f7a0f944289155280220ec98f808f09a2159a072c555005a157c2cc889910ae03142fb80e5147e20ea072c899004e215c1a2802d0abe0e4c09387bb014e248c1f240c989aa0324016855f004e001c44c819d0d3203943de8599293a20248aa810f0bee0e74a9087830df206c2087c027033a1a6400387e30b2a225a072c2810256025a064c4d510ae0b44016855f10ae165c44c402d91321e943d984d5019200b42fb40c990ae0d141e18294805b001c389918f1076132c2b34007837a215c31d8347071a001c26a83bd07ca001c26a81bd05a2215a003c007005a21448aa87a5021d00b60de88570c760d1c1c6802d11aa225a016c1bd0492009c07288570c760d1c1c68c110dea2262003c1bd035a06f442b800709aa0ef431d8347071a0bf2003c02701ca06f442b863b0f4a157c0e18897155621448aa800704a200b2003c1bd10ae18ec07281c3112e2aac42987f910a2455441c884f0f4a157c003802da68e20ea003c89707ba1e942af825d012e00b43ba87350e7e001a016c02704ba025c1d783dd02f603d444b87a50abe1dd481885af037a215c31d8347071a059ca07879f2586001c01682b906fe0b6c16c86f9038209ac139815d12d22ecc1aa806f044d00b6a0783dd0eea518c1c580c9070a0cf2003c0f5107a06f442b83b90eda009c1d782430c760d1c1c68167113622647e882bb12b6049c1c582d90dfa0c640a9822d0d9e07840169049000e20420e1c02701ca0ebc2eb8775206216bc0b382dd040a159c188810703860c3c4838fdd23d62452188c02704a20c3e265883a85fb0f94168c84f11c20de214ac3950acd039631d81bd10ae0d1c1c680e509aa28b441686bd0acd09260de81ac81cb06f40d68249052a17dc0de88570c76009c1a382d10df21bfc3de85eb0b3a20ec065856709a2023c07292f485a31a4c0de88570c760d1ca6e9262852b17dc44b8567037a215c31d834712b2213c470909909aa0934124c7a50abd06f631083cb004e067434c863b06a606f42d787b307fa157c3d684d50b2a225c77f88d3268e20ec2b386bd229a189c05a811f024a211448e8745066e23c40bb41bd87fa18841a98027033a1a643d687b309aa172c08788d311c23bfc4e041ab87562ca20bbc0e508a1027e1f783f50715016e2d585a1073e1ff48aa854f02ee3a442c1805a811f027c04785b6813f1edc04f4109a736501204fc3a3049206f403d81ab01f61ecc273840922b64ba439d86350ff60a5423f86890f5a2384245809f02120954244409f800209240d38a41013e1ce446c830e84930b44124819d07461b1c3d6848b22be1222168c1a304910b3e34a87310ea5092604782491a3e346c577868d033e4582124c08f0f561a32018c3bb0182213c428914f0061023e0478249161613646a742a987220aa2018c5c9077600c49fb42498f560e6a100c34d062107de1de8023109e23841a383df0b9627cc7fe83610fcd023e1de808f037a) (q (ReplayFast.packedGroup 6 0x42340028479211e3f3c42f88af249a284c36f863f2122216c84b4005a11200147e0844b088e422c23e821f0416421c83b80650c9e0e6c439882725f23fbc44f830104ee4824819405f87820e82002c49d0106111c22580b526ce017c002908b08f2423c50986df2122062c502405f80be12fc1e6837e8783221c1e044478a56112c721852b000a111c846444ba11a112c198908a889747d48468655211e0dec9a79088888f14cc9179032887b018418b88a4879b21dc1e6432386464cb21b1c3630876440429b910c887714cc2a8443986b2111a21ac20704120392219c1a3000d109e79f811b1e7910960dd8f3c882b104c2128be688271e743d88c0d0826105460744258f6e1e7220ac7ab0f39104e1c991451801104642794ee881f1ddc84c857c88134acc1ca40f98cb203e21fcc7a7000d0fde5c6801d17390fc629a8f7087d7168c20743e19f163db42998f8887bb19bc88b406b889601aa1e6c44b09d10f0622584128747112c20a43a1889615821cdc44b08790e56225843a870b112c930437f889610e2047c469011d0dee233808e86f31344047437389ca023a1b8c465011d0d86231808e86bf11bc04743598ab2023a1a5c45d011d0d0622c808e867b115c047433188aa023a197c453011d0c76227808e86231134047430f88e6023a181c471011d046e236808e820b046c08242f387aa2662122c3cd06e507860f0824485df180c2fa42e986ea255216dc7b1004d0a7e1ea8a4c85330e345ea427f885209fa134cfdb1fb23ed20c5c7ab0315073e2c8861a83771184047418b9322073c2e9873d09e2151c0dd938302d2001c0c5808b2555062e27885470cb609a40c5851b27c109a69c1800724f24aaa0e7c299000e26443d28269039e44f44e982da839f1eb40d7899107ba06ec14c82690e7a064414f82e9067e274c29481cf066e246c30085ac85d30a6400387a504d20b6e1f4885122aa0b0626c83ac853f1cf44c74299800e1eb44d442698f56009a12dc97b011d092627889ec83a7157404741d18e6e24e20c1c4c70a6614c482c411b920a41bc29b91348227413c263853521cd041683691290a6a44ba03fc6850b1901a603480e701ca121c0268025020a02cc80185a9033e4abc05785cd00fe1da2082c06901ce121c0268025020a14743b480131f1a067c057410580d2489422480e480d31edc073803f004a05b43d580690236044c1ad8719244a02bc2e8832f0322041490b88a721f61d0421084290172124428c410586b64894057871901ce00fc012816d08060afc4878331020a083c15b944d05ee0ab41ba91a702da064c248851911f90416198835b01ce4ae40e982ef03a2064a057c0e7026a1d14957406981ce01a41aa80ae80d3039c03480af833e04d2034c0690e8a067c9574069833e1da42d480e7007e00940b692af0b9a02bc08c89a1020a104438a843f085201a405c40afa55e17343b485a901ce00fc01287b707560714179807f266615fc0578223056e034c4b640af82da07cc194823f117501fe38b816d087e14fc45d842900d312442c6405580d2023a027c6630c6e013c0ff87e503f2002402a818304ce09240039299020202bc8e5825b086609a433e80b9239e124c4ff874b00fe1c349e4831103b909a6187858c84b74a648e7823b017212343068025047e1e8c343423b93fe1d2c37693c9091e26b20c1c0af0cc61b440c18055000e040431b804f253200243f280af23960924331848d0cf61a0c9f084b7239e13e489e851710fa420428781a48307015400381010c6e013c94c87e5015e198c21986d1061e4f82057c24900aa002402787e50c6e096c14c8433015e0ba427980072532040450287a70a8102be004804f0fca0154124825b0532198c0038101047609a405788c90306473a11dc1f9049207bc331829f239e08ec027801b06f618dc09a8966853f015400381010c6e013c94c80090fca092412d82990866009427a93c50b190a6633184af094a12ac3148007063a009212dc055000e18dc02781ff0fca07e413386632532040412d8433239e13c49f087ab0d99096e0ff81f90492099c14f829904b600249f688450606420212dc663239e040431b804f253200243f281ff03f207ec1248267053e0a649c3825b21020bbc160858d0a7e052a160c48d091e1b3437487af0349096e35485170dd218342538085034909260fc81ff04b60a84124826785b6281a124c663239e09248d584ab04b60a5c14e80550012013c3f281fb0c6e198c9c382fd068215ec19e82c103ba099c4d742c185820bbc9d8434189561294004858d09ee1a7484082ef02950c768e781010c19096e12491ab00aa07ec004804f0fca198c31b91cb063a096c1a084a5239a14f406985d51f8616342bc81dc868318dc02a824923560c7412d8663239e472c3319311063e15c425b854b091a284218ed1cb0cc60c7409891ce863b013c3f28249235601540048663004a01d412d9379239e0bf629f85431bc1096e2d2800684930154004804f04920bf4289825b01ce0cf212dc2fd0a260924004804f0fca01540fd86370cc64e1c0fc81ff063a0a8414e829705de077412d833d8fca009403e80070202163212dc0e904b608dc4d1431d8012013c3f2824905fa14740fd81ff01a2198c8e7807d0a7a1da217ec1fb0cc64e1c0a58009009e) (ReplayFast.packedGroup 6 0xd2e04e92aa86830adc47f86d3202d0cee0b9800704a24aaa0fac2c50d4905ce00f81ae822f170c1de9143261d007e0ce80f902d21eb43d9811702660d4c294801f000e05749908910803f009c00f80070ee21cec974915b0f5216fc3fd81f511c20c9a08bc0270f5a06743d986d7003e03e40038011022e1dc439d92e90c6a456c3d485bf0d121fec01c88e111b21dda08bc19d01f2001c0ae83970b864c84a3884eb0aaa1fec470888111b20da443340358aaa166c07e84eb0b86057c09283c9128654bc08b84d31012202c39087fd10f61fe43e681730a12055429c83650c3e00d419783a30f8a1c0a196c3c912010c9e207875e83070dcc00341138306044a192c18b0f71058e0b180f8864716949bc42fb85f62614804430fa24244b41978f5685fb4a2c8fc84b885ef193421e42ef824e0562176d23506be0cc40dd91ff1e890bae181823885cf16642f542a18b9a151c14fc75b01c909263ad824884e335a483e8bf68473409c09f906e843f0c0c76941ed86061b747884073a01e3ec47b48073205905f60be8f52838711248e6833482fb0d0489541659fae06ec7ed416381f605720acc35900aa056207cc00709b2163a06bc351079607bc7c88a0f0eb60cb417540c789b21492059c0b302ba001a059c5f90166031c41987cf10b20d0c1cb840b28e21bc43fd88050316238446f84d704aa0eb2063c7710b4e1e3c3158d250ff623843d686d704aa15f2059c5bb13a602cc3b885a70f1e18ac1db85e6816702cc40989bd0b6102ce1b387cf14462162047c41b1052086c036887d004a492403e8628810f08d41e9917714a901fe15783550c0e0bbc0f782eb25460cb4336869c80ef274c3ec83430c4901ae138823906aa064c14f406389ea148a02fc027102501660918d0680af015c02c85350a6e3f9202cce4d1f71015e7f38fed0a663ef2021c17b029500be40d814a80571054866875e8053051c7b640059682001a001c0051e56000c81981472119000e84680051e56000c84489e11c7205340a88fff210e00ac7bc849d005100ae073804502ca009403b932d06464baa014c0051e5642340019089011e4f440028f2b211a054484380032112023c015908f005e14ac02f85010eca4252001c02b211e0014795908d0086000c0028f2b01ba036c1e68f78800700ac8478475211600147958059211a05340a88fff210e039c03c90770c9e00a443980030fb613fc031806a805300147958059072a0e6c25f852b26a23f02001c0051e5642340a890870052425c193814d1ffe039c02c886d10de21cc3f488890fb60e84035852b000604ec9a881871f8212fc0634029a11a0014795814d1ffe217495d8531005221bc7bc888925e213fc1d04043869647fc845402b810e010c03f80b3115a22cc8b1802b00ad02ce0438043000a3cac846830f00fe106c33389e11c724f343098611212a424424282fd094a12ac46690d51425010e00286670c8641dc03c822a80570014795908d061e106c015802900863ffa02bc33b010e01fc02b9077000a3cac846815100f2421a02bc0051e564234187841b00ae053425d934500d63ffc13b8301163205ec4e2408780fe12540028f2b211a0c3c844817d005e185492691b7074501fe0028f2b211a0c3c33380b32112120c017817d249a058c9b988af115a42547ff885f22c6021c27f807f20ee015c9a281c30602476c97881911ef2035c7e0407f800a3cac84680f913c238e4192938b05da485c8e58dcb0baa0f64801800b0a7e0b9c0bf807e82fb199c0028f2b211a0c3c241863f0892425a059c0051e5642340598da5029a3ffa059c0051e56423484a8613016603e60a8908681670014795908d061e01e483b80570c864f3445688b122c622249a2814d06023ffc026921723b614ac1d084ff032202cc9788b41033e001a031c02900874bc47bc400580c6010c18080f90896001423b908b08f6423c320844700f20c9c83b909700ca0e6c7df886f10e62234413872f25a207b2021c0f90896001423b908b08f6423c3208447211a010c7ff81432066087c4378889074214143b1909480870014021844b08ee278471c817d00c6485c8ed8f8d254e175409e85af084214644b282d080c703e4225800508ee422c23d908f0c82111c846903300c621c4459891d0a9a22dc3ac909482fb03e4225800508ee111c0be82db0cd200420bec0f905da4254225800508ee422c23d908f0c82111c846807920ee01941cd8871116622da07cc44b000a11dc845847b211e19040218447211a421c0a4814f20663ffc10f80e710de22241d084ff24fa4a9c07c91db033e009a07cd087211a053c7ff81492066039c002844b08f6423c22384772116190410f886f11120e8427f927d02fe05f402192a725e221c4459888d004a0c0415f82f71b4a4de47df867b01f2425c32585e32799087e223844b070a0e6c25f84bd00ca3f04849907705424802002d089088e112c84680051ef20dfc84583c1089a21bc44483a109fe140c7ff92f1043e3d7a226c447089642340318385206612fc1e6d09f1f810f062259089000a3de41bf847d2116193c105907686ff112c8468479211e0dfc321863f20ee425c10384491ebd0dfe2258479211e111c8469373249a3ffc458817b11120e8427f850125e2002c84a903305da3922002d0890896))))) (q (q (q (ReplayFast.packedGroup 6 0xd440f9415184be014a0a2c029074a0674957818481b72cf40d18029033a05141a4814706a20ff486b4029834601ec1fe81510052019c0ce835101b607d49c782210452012c9db41f586a20ff40ea40db80ce00a40a8805503460ff403d80db0f66067402980d281b70d440ce80db014e034c1ab824481b716cc1d2819d01b6280c43e818481b7036c025908129620bf206dc351271e0882014c1a307fa036c40d81f502f603740148f8a83eb019c010415187fa019c1fd81511f8e075e0bd84c282a30fec1fe815103ae07ce0bd81d483af019c74341d580ce130a06dc067000a28bc0bd80db029a3eaa0dbc6af09ba511c2ad407580fa01d48e3416b89f22252096c12d06be046c6e3412d843e370a065c00701962bc409687af162904b60b58acf05b62c4c0db8ae101962bc4003812d151a172c2198a730256025c1378903161d06de0b58acf01962bc42198a73025a1f7c54640cb800e07540b58acf05b62c4c1c9812d151a0efc57082bf069e06dc8a78f2f11720f4c06541b782d62b3c16d8b13025a2a341c9841082d705ac58981b70f6a001a0dbc16b162604b45468af1071a06dc0eb8b150b962e420ebc16b07f22c4a0b5c00702d607563d58b1482d70e640968a8d000e05ac578836703ee2c3a0b5c12d151a001c0b58097034629cc1379321161d05ae0968a8d0b960f240038125131a068c539412d825a05ac58a412d800e1ec409641b795e20d1c0db412d800e068457883bd025a2b840cf8a73162617ec567820101822a92096c007033e29cc0d08af1121a0edc0b58345162a04b45898597070e141c42885c3161e133c04b412d825a06de16d8ace825b001c0d08af1025a2c4c3d88006825b05ac58a80070bf604b20b5c7ab000d04b60cf8a72821f0eec5fc40d78bce2b6c10080c11561030e57180c31569032e58680c315750226357801f100d01ae445801f106d01960328408807325c410d401f80721eb400f803900d60224102873f1766096a044c06b007206bc3b587970d961b242f78c2906de0b14065406b803e00e40d787870bae0f544bc8749011237cc09687a50e7e06dc1aa879f04ca035c1d7903111ee270c28b80b90d4e19440358273041e05aa06bc0390bae06dc0d787a50112001c64792ab007237cc096801f10fa1c02044c039035e175c06b83af03224ddca0b87490e7e06dc1aa83390f3e022494d81f913f9035e00f80390f0e25e448e82b70e7e06440894039821e00e43d989c880ff01fc0294039821e0ff408780d7003e290448e80070f66067407c873b02ba34943fd88e102c618d4344803903060d4c95186d30aa622d417981930eb618e20c1c55b11b2137201cc03900a5035e087818307fa035a0c1c10f033a03e40c181cda5d2001a0c1c8930936007c52087570b86043c0ce80f90b42482c01388e524b219aa0b9c0f90bce05720b5c485085e0322087c01f27121ee4520891d0c3a06bc51b8355021e05ac0b986a10d361b4c3a1866d03e6199417c844282e7009c4d5830d06760d1c2e185e5023905ae0d7810f06aa009c00f8a41123a26ac52c81ef06760c341b288030695043e0d78355000e1ee400f9389146e009c520891d0c3a043c4d58a5903de0fa4186884f11c20d9426f84dd0d6e15a43a182de821f0d5400f80070f7223fc36990db056e45bc955410b89b2017200fc173000e009c0b585d7003e1bd40f783550f4a1cfc0c581b70bde0af4488801106de0b1426f80cb0b021ea44c5865281970d5433985b305be032c43e81d5030a075c99e8a1e803f05ac3d2817302160ebc003801f02d6009c1ea818b00221dac1aa873f0d66043c0c183470c56182408e921f0b32137c1dc884f0d86194c41881cc8307007c013816b03160044087876b0d661cfc0b9835502160ebc1ea83e9109e21444189155030618ac304811d280216641dc86530d8607361418251014e1a244928a568307007c013816b0316004408783e910a61fe442788310ed61acc39f817306aa042c1ea816903061dc4433855501fe055c08f9254830721448aa884f10620d541d7940112521ea43bb8251014e0ee452b8283009600fc0e68921138d043e3c0862512521a5a085c01f004e0adc4d5818306aa043c1a383e91ce639bc4289155078e042c15c81f510ce0b9c3bb41f58772517a085c0270306007c4d5800702d6043c1a382b702e60d543b5873f0eea0f540b48337023e07d4085410f8c561824500811d0b32043a0facf77105d060e3d2816b804e05cc00f83d50306091c0b58173003e1ee42da83b306aa0f540b4851f03ea20fc05081cd00960ec405c82c704ad07361aa81f30399095e00f87b902e616d428f83b103260ecc3b9835507aa05a41c58337284a06440f980b90e0e28dc12b800483eb04640fa8a5682d7001c3dc83b30ee60d540138047056e0dfc41f811914ae27940b587550f110dfe5198372848f009c0c19003003e05cc3dc800714b2011c0eb83728307007c0b98355004e060c12389ab147229640f7830d123a0d2c42788e106ca0da63af80ff0c090d962e183bd022e1e4c38f86b30ea10d2e1f383e9077a0cee1a38604848f009c003833b06e6001c00f81730f7220641aa8047056e28cc41f834b048d060e00f87b902e60cec0238182848f091c02841838676007c3dc81731032001c1a0818303ae) (ReplayFast.packedGroup 6 0x1ac1dc805f008606b40b9824d003e019612885e080bf001448e812700d6047c955807b004e00a40d683b907d2213c41888e1001e009c00f80471be606bc05a8251103217840418bb90db64af2021c04309f5017603584a3096100a603b8347003e1aaa007c027035a03d4013807b000a247400f8077001e00a4312805f07d20edc09388530ff201740a9815700ce236c3d28609003a25e44d98652805300a400f84d90ae5017602a835902b500a602e800f005205ec03d8027003e01dc07a8005123a26ac09383e91122214c38f87f9281e054c628882101ba3dc2007c05d00f6009c00f807701ea001448e87b901aa1dec1f4884f10a2214c47088390ff2019402384a3024e003c4ad815302ae1c9439585550cee05643af8675010a41a420d808989be1372042c613117e4f32023c01f0f92011c2b9406580be3bcc302405d803e001490b4029835e009e3d6802700f6069c00f80b307f60ff4014815d02c603e4002891d0bf20174a05863525d21cec37c868913260194808834301124a8c97a805500de3c12032c02701f201ec0ae8005123a00a40d3801f0bf2017469287fb11c24ba44c981630c6a1a2439d8065021202140c14065800a009c0d3801f00f60ff41fd815d01f2058c48e80290bf20174a0586f906364ba44c986350d1202cc1fa83ef00ca009c0d3801f000a01ec07c891d02ba00a42fc805d25d2264c0b186350d1202cc1fe85530da623fc06881951fbe0d0c48580bf00d5019604282350aa6011456a405d89ae13ec4f38043803e1f3a014c81d004f009c0028028804f0674063400580ca007c03d802700ee001447687d307d226a2002c027064a01ec032801f0316001407a89870086011c1b440438a1603fc2be400580ca01ec00f8027064a001402180470ae6142c2b582bb076e0a6437c946e808f27644c140438316042a013c07b000a01942ea801f031601743d983cf033a03e40b180b309e2009c045804309ae502c39d86f9008e1372045c065003e01ec0ce80b309e2058c07c87b30b26502c39d86f9109a011e91b8372808713c43d98255213246743e7883707fa1c7ca05873b046a151c37c8089246e2862013c065033a057407c87b311ca1ff46928910800b019400f818b000a1ecc0ce80f902c6057401381cd04fa135c2c98c470f9d009e24d85df0bc217646238d24800b019400f818b1356009c46189d3061a0f9442788e12556001402f860504aa142a002c325004e01944d5830d003e274c0c588c307ca21543f6884f11c217e42ea81c7000a2064051809d027a010c05a86e907b20d0407f83268087020c06f837300ce19d4021884b0ec606e2002c0650baa0c94013801f0bf2071c4d589d3008e0ecc3b981692006022c00a883f000a065c0c880d1013e0dfc3b386f3052e089204fc28d0de500160328325004e007c2fc89ab13a60c340c588c307ca17540e3808b009a20fc0bd80f510a61fe400282b707b2066c08f8153237e0152045c325004e400c02385d50316268495381190ada152404594c707b20adc0d8408b87661dcc0cb80d113ca0a3414b837f088a088a032c0c700bb01940c381ad0316136402e9447219a155a032c18b021601ec8af850b00ca527440588410246189c359880922be061c0d6818b118a1ecc3b783ef07fa05841a182bb0632077c47f8593054a08b41b5406583161f248af85728057177c335891f0b7d00a63d68167033a1ecc1fe802b0116004409285c500f600a44628eb51012455404f812b00ca135c30287c7268e03d412884dc813f1ecc008802b024a1f245218572811704ec008812507f6058403d87ad118a264c75a8809209a38748aa806510261f3c34981bd1056495c398822d05aa027c7e88ff280cb04ac4cb402b81b60fec1fe80290f660674015808b00ca433413093bf1452239c3cb810a80cb0c04008812500f6413405693ef017620341b984d9106a047419c904500ca415c1e287970bb5019635d86dd00ca414c83a904e823b077c10582850dba414a056c1251126047443387ad0d2612c44a188091016203c8aa87f911d6495c7fe86f905aa1c7c0aa8bb306b1022e01580db0f66004409283fb00f60ff40ce8151011602b43d684b111fe189a056c3fd074a067405d8fb529da492c185821703fa414c19c86dd26ca415a045c125003648145d48bc3023a219c494877680571ecc0ce92af0f5a00ac0a8825109be06da015c0db033a27e4037867507fa1eb409b80ef058a006c95787b300220fec03d81670056486c0a292b9030a05fc2d78177011602b20c2c3fd033a1e346f4417f858a006c04f82410c0617cc38e8bb2828b00240ee8acb013d00ae03d83fd0f6606740f790cd04463e3c26b86052102149c494802a81b71ecc06d819d074a00a41fe8011028a05440bf921b07f6059c0c2867506e50616115822900120ca412c800482ff049478d4145824a061206dc0db0f66004409283fb00f60ff4014819d02fe05140c2c13b1e3505fe008812500f63c6c4fc921b1dfa02ec449811d10ce1eb434984b11e6e250ca588809000645541699256828b06740f7822904424edc4fc875b277d036e1fd83fd1e6600a61fe8029033a05fc09d83fb00ce052c0bd814501b505fe0338351030a075c0a2c06703aa05fc0a28236830b0d4403380db030a05140bf84c2830b)) (q (ReplayFast.packedGroup 6 0x1400f800f03e21ec41578927075e08d40c587370056010c0178029232a18c434e89d68053003c0c5802b014e00a2021c1f1055e0ebc004842912fa21d44fa862f07c60e0c1958545019100be00285cd075e16a40b3858d0c1a268447b9530805700142e681f1055e249c1d78235033e16a40b381fd12fa52b418584f923ce0e24a92824e803f001400781f10f620abc0f78927075e067c2d48167003e1734017802b040e082c0fe8769295a0c2c31684f90852276a017c0050b9a16a40b3825113ea476c4d093c90b1900ae00f8029800a0abc0078007075e067c0148675237e0394027897d14664c9c0258079117900a600285cd0b52003c3d882af124e0ebc11a826d0002086c0ff8673295a0c2c05586a6803f00a4007800700560014014801f001e07c43d883af0b52059c10581fd0ed225f4a56862d014e1a9c214867d00c900ae002819f03de04ec15783af046a00ac053897d239a07fc072402b829600bc10d91bf119e00aa017c26d1b4a4fc2014c005003e003c3d883af0b52059c10381fb041225f4a5680a7086a086c08085410095007e002819f001e07bc09d8927075e08d40b385830b0a03c41c5829d12da03ac27a953104a2012c00f82070412086a00fc14b0416473423e806e801f0014023802d075e08d4014805f031601dc00f800f04a207841578043055619cc153826d0ec21014359862705da47fc517830f164a2b6c37f8b30801f0014007819f23b600bc0028029008e017c2e6854b0eb6010a017c05f124e268200fc00500be17340148047001e0ebc11a819f02ce00bc8ed81d11fa2007c1c58293010a03ac27885ec810b00142e685a902ce01ee8fc858c803f0014007819f008e00a402f802f23b6173401682350b52059c2c285890ef2002400088950a9609e4945918d24561a8c00f811880ef001402f818b005a003c003819f00ee2fa460d880100f6094400e8bfe80f7001402f818b033e00b403b8c1b000e2fa40078bdf0b2e214441c8bd305760e4c4af83af01ea0b640e0932712f901de03b8029008e0abc2614077800a00b40cf807700f62a5c26f8bfc80f7001403b8007033e017c007818b010a200403d408584222a2203dc393228a00745fb4077800a001c0cf932700be1734023800f0b52059c03b800112e6160c15091db270a152a03bc029008e0aaa02fc0050052011c016800f000e067c035813b10fe01dc03d805f024e2c9c5e58bdd17be0d1c3d08f3c80ef049402f80850256250c1e4914f109e01dc4ce8adc810b01ec03b807d95b627cc57e407b80f601dc54c8a8909462a1203dca8700ef0aac02a406b8f56001202fcf2105560d62014c047001e017c014800504a20ebca9882af033e012c002876327d204ec010405f800a001c15783af046a067c993826b042a0014023821b055e08d41d78007033e4c9c1358009124e16a40b3805f245604648fc851300cb17742c6405f800a039415783af232a1eac50282a6809750748d594ac808f0abc0028007001e011c1d7819f00964654a56932704260142025c00500be00b41d78235033e012c4be80a725160a8c1ed943e8097017c003804b10fe003c02380650886216c0894065800a085c109800900be012c01685a902ce208442d87690bba4c0421b847c80bf0014493804b075e08d40cf82a7054a4a2c1be953104d6084c10b85dd000a033c801806f23f216a40b385190b1a145423e805da3a21da2025c005001e011c1d78235033e16a40b385cd009600fc4d0854b27020cac157826b232a002442d858d23f20a9a025c2af000a0ebca98819f2516003c023823505460ddc1954047800a0ebc11a819f0276105c09a82af0b9a039c9159531054e0a8c1be89b680870abc114402d8f620012015c54d13be21fc1ac8439065e0f72007c0050f62003c128805280330dcc0f280ca801f00140b3823507a60ebc490819f0b52006408680a1009600fc02682732946003c014c7670435003e026803f07a6003c4fc80af0ed200a44f88655053500a611a869d0051003e00983d3046a0ce42948743001e009c014c42d056900661aa8167046a0f4c1d7892100564a9c0298607055e029c014801900fa14ec924933c80570d540b3823507a60ebc490833906661d0c1c180870052014a00fc005075e16a40b3801f04e500a6053869d0add009e8fb84410059007e2ee8540801f08d434e80cf0cb20ab2003c1a3000b001c0139303004e26ac007802700f600a41f4885122aa057401580470f7206b400f805d040a0dcc97a800500864d1c4034005804e1ee40d6820507d2214c3fc800f000a2474093815925ea4aaa02ec07b0581011e0ae807b004e00a41f488530ff2003c002891d00ba1e9402384a3024e056402f875f00ca022202fc12711f5011e1f4884f11c2009c023405d804e06b2015c027035a007c03d8027000a2474007802907d2213c47088530ff20574955805f02b200ac3d2806500ba23643e488fb0ebd01969c492f48057001448e807b004e00a41f488530ff2017c0ac92ab02ba214441c800f0f7206b400f947b00ca01ac128802b056e19d449988ef25e901ae07c80b327f624ea015c2bb0f7206b400f88a128f60e3412882b70cea23bc97a802b049a08bc4d3877080cb2284035804302e60934032405fa556057403d80270052003c002891d024e) (q (ReplayFast.packedGroup 6 0x1ce016815702b101be0a8805581223d4201dc089005a0d541ad835d0ece0cfc2c1858b0b121d743b1856d00f200ec037821b00e6015409f815880e716242c58583095a542c024878480ab086c08f8589005a062c0098017103647d49c185f10862013496580770fba0de4052816b02da03dc42987f902a60154181807280df273c9988157096a006201dc0890b0615d42b687630eba16242c5802d06aa0d6c1ae818b0ece049400c8de10952005c10d815d10360864037933d126a27440b2813d00760b3406f413d83a604f20b2c19f02ca00ee06c803a824b02242c1856d00f21d8c3ae835506b61d9c092821913d601ba092c013043615d42c48017094e206c8fa93830be210c402689d101ff0dcc17281ed00e5005e023808909e202b407f80170c1d01b60368024821f049408740998fc20262030c1b30c7a184c18b86e500c2207c4118865111a1ad439641a3904211f2054c0452a3e02a20a7c53d23a1025604a86e282930a540a781491f4d06867aa86d91ea1033e05381628193189c544404384ce013c51d8de08057010c064802b01b23dba002c005019d06460278de083130fa48b687be82f70224425842913d1058e02380b90d3a54fa0afc04f01fd052e214841d000105162838cde824f017c65f806b19d205140938b68828b01dc0da412787220aca08dc6b303de1d42075c6430976458c45693cd0c26185c3b1904081bb058c1438b5a810b28544714043a2121b74885402b8aaa03d40a987f5229e431c20a8077008600ac0648363010a0a7c1b14085810a388470f8047007e54242c6875b08fa418425286df20c5032602180470aaa14ac015852f0a6a14cc0928127082a05a4042806300ee03244ef843b1d3600fca84858d0eb611f488184a50dbe4412064d1d1239a25e419c8b7119de1c8c68640438aaa010c29785350a660494296841500ee182c031852b01923e4c8e88f948193037406580c914ee2bd42508497093e057c3f740dd8d3e137c5c7839100d6045c6b7404381ea15540758077000e05ec20a8f6f0086032c69180d901ba01ac0ed818881d703d4305800b1ede010c0658b8f01ba1fdc16d8d6c80871274250905b0c8e418a015c04301d605141af84270056233a075c043029603ac1af811b009a459479f4043a69e06841bd831d0086050c0c8844520b9010e0d0837b00864cf4222901c8343416c0a1933d2031067e0cf8a768027086c00980e4812308e40a68090833f2bd45918b250bf62b4a0cecb311836362c634871119d1066e4079516832f2d0423b83e101b209a20cac195032e1f0c7cd41978a620fc20cacf751f4614cc7ce4191a212050c830418781b23eaa01dc03b023606ec7cc4185808e12da0c1c5a10b3e359a07cc02d0023017c0c181850022132c26f8b1d151e0f4400380f8830b01dc031818381f2004426584df163a29d434880930bd218d4553885101f61f2c568806584022b8a008c01101f2018c06584d91ace2fdc0328007171901969748c4900ca35a4a2382891921004606584d91ace0e4c0c18bf7077653bc4278851229e23848aa8eb5002202240358d6904e24e9427886db288635820c1c3df00d603e406584d91ace0e4c6b483bd29f6213c42888e100ee45543fe80cb09b2359c5c68e910db61e4c2e18011015e51c46b0412195e60484553417f80ee29aa0bec085033505de37586d282e729fc3948a6c82db34b43498c3a82d70dcc17241638d7a1b045b041618d5a470c0e4415d808e196c11e415b883a12d20acc15902b60d7c0be415b82b23d3c198817c82b305640ad91ff06be44ca0adc15923fe3d6a0acc30302363d4a0abc69523e905561c8882c82a3046c1af89ee828b0cc44ef413f9bc2006209ecfe906c23f8a08ec6e505ed0436043894e82170b244ff8134821304fc0a3902880773e5c1b08f9e802747fc01d8443000213c4044903918d6004a01dd235085600ec2f891f501c90406043852080eb040403a41078dba1b6c899410182360cc40dd9118819300b459140b189b22f92009c087019204b400980b081ff011c0b6919081f303e406584d91a4103e626f899e81e3136460340eb81d60dc421240eb9e720d7c87f40438662010a06fd0f1023643aa03ac075222e0cf488e407586220d84894400580ea001206dc16b00090356191800481a3225400240c987d60012063c1f7000902fe4cd800480d301a400240bb90c20012059c6a3000902be2678004815b108c00240ab92fe0012050d3e90009027ea9880048117471c00240898b9a0012043c5a3000902162e8800480ef067c00240658f5e0012031c1a10009017e3db8004809f1774002404b8b520012023c5a50009010e0dd90fc805f172c2e48d84805700142e682488053098c002402785fe34ca00fc0050b9a152a007c005001e07c40f783af0b52059c00f8029005600bc3a982cb0c06009c13f897d020207fc0fe80e4804f001400781f103de00a400f802b005e1d4c30182cb0f62001c1d780a7004e07f447a402f800a0ebc2d481670eea173c4b782dc804f001447b819f03de04ec0f883af0b5200bc0fd82090eb252b4013941d020e018a015c005033e003c0f780290276007c0f88007005623dc3d593271f0500be993814a8057001400787b1055e0ebc11a897d232a18c40ff81fd0cfa1a9c252821a8053) (ReplayFast.packedGroup 6 0xd1454f403f807e032403e80d6807f00fc064807d005e0f7c06e81a5169a029c16680c303c602dc18380c481bb01f4064802f059a0374062c0c5151d037606485cb060a26040aa882d14d20e4c48481ce8187030c2e58981105a0e3455940c3951e2a141c6892c807f032403e802f00160d1c1a2803f01ba0b3436980c30212037c542410981a603241a280c301be2a3c20a8a830b8e074c16d85e51fd60e4c0e740df867e189c08f8a09266d037606480d787be0694044c0a7011100fe064834500fa0f7c0d28b4d04a2029c01f8089016d00fe20f803f237d02de027802f00fa002c16680c301a602cc02380b7047626240b140c3950e030c18240b7823e24f406e407d80ee032401783bd00fa02dc062c6d513b102de58b850714e901f600580c9068e0d1403e8ae308062b4203ec02d005e03244ec88ed0fa623a441a88e50ffa1af41a2834700ee002c06f8133227a02d4aa184030e8a1b9c5594031962e2c745718aa70b320312017c02d019200bc0058077164a29fca5486ef0ffa100c42887cb15d900be59280c907be01240178ab101920ac40168b30805f00b4592802f14fe2a640648b31163e24c4018402f805a2cc40538a9901920d9c56d8a5f158e06a458f400b812e032405b800b005e170c03e8167021204ac08e80d715c6043c5538b17080e06fc568411d84ba025a084c0c907be012424a8a8f082a276435e92150f36155447288ed15022a1c43d87d304a2029c01180f5150a0afc1a68a5f0396402436990c10df20584286407d816e00d69a980c8805f02dc04b8a99164a00bc54c80c907be069403e810f0aaa2ac401a80a714bd002e00580eb86f22c7a01ac0d3059a1b4c32b8fea80170de406483df000202dc04b8a8f162e035c0758ef315c6002c01a8a7502ce27cc090917715a103ae54780eb012d035e04b82cd01d64e9205bc169012e032403b802d01ae042405b8a7514fe29dc53e92150d7a220c1b383f3024a29b205bc1690722045c5928b310dde03f408e81bf016e18d206bc9b5059a04b409e80d7023904f61c885c30f2617944728ac52a362afa096ca7514fe29a453e85c1179904260b4810914ea29fc53b8a7d02e648541b383f3024b06fc53541098e3e042408e872915c6211c06f411d964a0aa457641098722042407b914510a22c74a8d8b168213076437740ff80ee29da075c19b11d50326064805f06f22bca064c05f005a2bec064809700d62bf407f8ab70d7e236408488e515121ff403b8a6f07fe03aa07fc0ff00be00b457d811d02d201dc53783ff15ea1c3c07e81bf0c6a1a4c550411d80be01ac57e8a8914a60426064809700be01ac6138afc819303fc02f806b15fa04245448af30d7a27340648977156d042607f805f00ee00b42018a410e1d032608f8133019103fe02f80ff00d62bf207fc05f15ba2bcc2e386bd078600b43c98afb11ca23ac407949d151203fc03b805b14dd03fe57985c707861af43c988eb101e527454488e50ffa2bec57a8f7f00ee29ba075cf7f15e9037e5368ae51efe2baa06eca8714862b8a06bc06b14fe035c59840a980ee2a5a052c3ab275d02461b6809e8113297c0074087809e0e0c1194085809e0b0c17a406f86b601ba03cc0870c1d01360e582fa80130024026407588fa01d2017c5c5005d01ce023914080df16840bc4061810e277202ac047047901361ba83a6809301241e483bb15f9012654483bd153101061b389f3082500ee0a4803b1f5e05047f0403d809e16141848428807705247dd4035865a00d201bc34713f5009e1c883bd228a49ac67d402180d600b402f8077082a009ca8b914f101e213c475825307260bc200ccae516e2342c39d8cfc802f012c0d540118016062c334802d00221d74044805f25b615b427c80170436107c0e8843f083a02e400c8025047e4e840b185870b0a00ec03b80d3006e0a3c14e8021265a268201bc00b0cd200b400880890ada13e400b821b083e00940e8843f083a02e411f818b00be1d7496d80192742058c01d807701a609dc02393c9096e28143b1803d041a0d6c4d0803700820154024821d1eb23cc40308f5680931b74084404180163c8402480eb209500de3b1875d0a56010402480371e4e05347fd404981223c8a01bc00b006e05340758c62806f3c047948f170a0a00da020c14702863c54631811d1e2500f60058669005a0044044856d09f2005c10d841f004a074421f841d017208fc0c5805f0eba4b6c00c93a102c600ec03b80d3008e4f2425b8a05054a0db404f835b134100ee0d2927d0dd6272a00cc025047e21f4a0e81a502ee429200bc089001619a401680110ada13e43ae93c925b6017c023843f03a2062c19f8477129212cc0ae86890d3a020c10c887d015200f4103835b034a05f415383b5002e010406e82e302e2051200bd0eb202e050c82b401389b20212005c767001603949a780748017110c01d800b139e4cc40458018801700ec1ad80890ece086c0968013009a2684206804b010e002a009c0490ece04b410d803b01120d6c0c58013008e09443ae87630002005c2c690bf0a7e478411282af00e621a40ac86df00dd01ce369821b008e12dc956937701fd01263b380130ece086c1ad8089008e1d740008763002e00ec0398689096e0124218812d0b1a14fc30692210316469c0a882eb0341)))) (q (q (ReplayFast.packedGroup 6 0x4cdc20d80e5005a01ac18f86890cfe01b44b380b5003a0fa4428802f22aa00641f68c070f7e105200ec345005e006668390bb17b1003e0018075083a106c4a5802d00d60f7c43f80190eba1d5400e802901b201440078089013626fa007c07502ce00ac3a6827b272a03540078042805748ac08c40298eba1c7c1ef887f01ca00b4035820300520944055809f185e07ac08b886b059e257c4d1402981ca083c3aa875d0e3e0f7c43f8075083a106c016806b00520adc015801700da30bc07481171e320674097868e8057035480180a5059d00a63aa875d07be21fc0b3804b011200a40669205137e123c043900880531d74072806700d61aa43698017005622d41a38345005e064c659401d8e3e01d420d894b07be4c9c04e80a707be21fc1908c2f022e4a2c4b5819d0076014c0208bd2803321fc03a80e502ce012c08281130dba00640ca8181264e129c1078219010a02f43b4401990fe04140b3804b0092015c10c820f0ed2278c00e9015052247e400c922b00ca13f200ec033092a05bc1218089113a033440a80710131005633a80c68007031c0258675018620a407380ed01de0944001821b01ca107400a813b0052064c1aa801c8053059c025877901c500760b387690832023404881c2802b086c20e80e501de005400d802d00d604c42a2843f02f600d4246803d01721d8c08540038186039c12880ef01da20a4070801b0cea00b4035816702de012c01489cf003a04c42a2843f00aa48ac00180b701761de4a04818f1475000e0358055005a123401e833f0ec60d6c0c7821304ce282c001868909523d9c35880dd11ae0b5c40b80df0fe60624081403d8ed2502445d89a3185e257c178884f00f600da00ec02d00d60f7c43f813b06aa00f401f88fd03461234a048267003a0ada01ec5890ef20ba405d8bdb185e502418a871f01be045c0978bd28053059c0258075083a00a409d8355007a1de420c81930ed100f6025816700ea1074014813b06aa00b4035803f011a123400b809f03260db45d983350e3a080c8d48042805300a401e879901c7123401f40c38cea00b40b3804b026e04d443e874501c603ac03a857f01864ccc20e8bb306aa02f403480aa81d721f44e7808b091e01b2071c21b01ca212c20f853f0296057c012402781621b82005c0270015004e009800a81bf049c005404f809e038a015c02b001503760c3800a81b3065c00540d781e2002a065c2ef001500e60278038819309f400540c786e6002a062c04f03a1030e02782d081830c4c00540bd809e35d205bc04f0c1902c6a39800a8153013c4a940a1809e254204bd26b0015024e3f5800a811b013c25640838e76002a03ed2e9001501ee027907c80cb013c376405f811a002a029c0bd0015012606c800a807f013c2c6402f89b2002a00cc04f236a01ea003c00b003208c400380b08033002c1188007003200bc03584d91a5d00be0058007288e457c63d40198462001c07c800b005a01ac26c83731a5e34b40448675187605b4047839d1a4e00642cc835503de1e0c38d88d2803b0a2c91686e68033002c8af8c3b19da34b40b68d27293a0e74a16400d8722158c2ff400b80be002c006899f0195003601683df0032003400e4019809200bc07f800b01960194a0088df0fa623743e8804902de1f2c6928053003208040f4402f8016032c032940111be1f4c348807d007e024c3e5877d243e020c00580cb0e32132c553890f005d01f603e817f00a7002c06580652802237c3e980930f96487c54e8ac900a62aca03ec00b01960194a0088dd0fa2349401fc077007d01960248b2300ca2bac0358b3100fa29f44658ad901520e34063407d80ca2bac0358b31077a0124591800b019610040498ad9155e1c6415f834f201101960248b230016032c1db80650ce229f42cf84010f962b6442788510e3223843fe817501ea028404b8ef300d62cc2032c077152e048c0358b31068a012459183df0b9604ac3f3887f071a0a0456c40498016032c00e94a9100a237ca0087fd10a20e4403580f71661007600e803f807e299400580cb14fa500446f87d30ce24bf490f8a6d14d201ac03f8a7f144a0fca01fc00b01960f4453e401d80d600fc02483bd0039012600580cb09962c7201fcb31007e0076005801d019500fe1ef8077009100d634086cc805f297c55a400b80d6002a007d4bb255201d2005c02d005e003c0058b31006a01dc1ff8a7e806b03ac017c00f00ee032401683bd001600bc4898b1d14ea030455385fb15a20194018c3df0f960e1c42885c3015e21fa017c0c913b223b43e994fb14fa0e448a2400f806a03241ef8049001e2c7c54c85c9005e032400585c90332232c576402f95b6013c064800b07be008c4f9884f10fe453c923818d15da047c3a292da801f002c064802f001e0e3c90a8a8f018e2b42007c031001e0b3406183470d722a12018ca3d1502031c54e402f81924cbc017828107ad00be90a8a8f1462232c571400b80fa03241ef802f00160692017c0c9007e28f40178031154e251454e403180fa03240178a25242a213c547914f11c20efc45c8a511ffa4eb49d28ae3016a047c38f85bd1579002e01f807d005e03241ef800b056e034c16686d31fbe0b6ca6681cf077a451458b82b1154d002e01f80c9005e002c16d81c5299a00c435e9215125a) (q (ReplayFast.packedGroup 5 0xd14018891719a5003e0168047072205a46828cd9068a2f2407d891710fe0b846be84f10df202a403c8746801b00140168007072203dc42887fd2952003c00880fb0bf6003403f8c9c8023336402d8cd2801f0ea448788c70e3235f2005c00300c6001c00583bd0722025c07b8a1d109e214447087fd295235840168a410306359c43f892f29ee04a42e181170e42186434587930c8a1c12005c3bd0722025c00580f7068a2f24428891710fe1ff48aa8d6100c200b46b3400780c60014016800700d6362c66d80831ad2003c1008d06801f0edc2cb83450a0e21444298d7f0ff20ffc05780cb10fd001ea1a85a1000d00160028011001e0b6c22d88a88023017c008400f801e00460358c56801f01f4003c06b1b1500161de802d000a001c04989950b42166c0c1885119b235f43fe871901924bdc0634007877a001462a8c2b29f60f5c42880af0ffa52a4627400582e2179c02f8c54800703e41188007002a031c001800f000a004400984a5095e107423b8019005a059c0258017003610fc062814b0172053c01c867f0ed202ac040827501a60a4c11b80c08037006c01691cf239a474434a876904a247a41134017894a12bc20e841f08ee00640168167009605ec00b80bd00b9004e001800f00220014016804b07be004c99380a7095221f434a80a12829004e10d8067003200b40458583091e005c00e802101ea004ca0a88fd0bfa17c40f340138d1200b4035843f018a007c34e871f0e8a30bc178884f10a623843fc8025229e054c00980b100f60162009c013082900964af8ffd006d0086079809e803b01b410d4019883620a443e808b127e3b1a008c7630022106c414953710fa022a008c01d067e0fa442788e1229e000c008875d0ec600b40358018803b0cfc0018011000a1a241a7931f07d2213c8a783df10fe00b4a8b80210027062406b4005800600b40358013004a00143b1875d00220d6c1f4884f11c2453c9f98019976620041ef887f0032449c779801c804b00b403580c52352268c3b1875d27e60b24012831f096a50e437b841f02320dbc04f402587be21fc1f4884f229e029c5d9835b185e00645e49145003b545c5ec4019804e1a3a009c00f00060cfc00280c50bfa473a002c00f005a001405380b3019e035425a865f002e106c0f34005801e000c03583df002617c420e815b0436001499380a3013a505402a802504ce4ec4101845f056d004e1ef8019087e197c331865b10fe0ce413382b7011e00842aa8107002641c200cc04b017201cc2468477083e061404e817b239d003e00180e5001e036c00c809d00d9006603a841d0a9a1e6438f80d101b6) (ReplayFast.packedGroup 3 0x2403b8063148221fc46c81170efe2d6c38f811a800301dc0358b9f077a018c5b78345227e213c42888e110724554779887f00022d9415d8b65071a001c004cb9706ce00b45ce40078702031a000c16905b62e741ad800107e60ac43498b97001213c408887c1021a013c080815880030d6c16d8b9d02d20ea40e58001172e16640c494930d121be402694ad0992543c0228975022900061ad871909e202fc3e0810d20120004046819113090016001807700c60e440028007001600b4006800f027221443fe94a9002234146be8345179221fc3e080c680230e4407b88510ffa4554037400f800a003c2fd89b91966))) (q (ReplayFast.packedGroup 2 0x32ec37c868902da53941ad84c9201203a408a4005800a1d5493c4005a4f2092c05687630ec201a2000c02f000601dc002800100d62e7c1de802d07ed000603b806300d62e7c000800705b6100c5ce887f0726170c08b85e50e3e07645ad400780020d5403b806b173e0ef45b28023109e23841a3838d0002) (q (ReplayFast.packedGroup 1 0x1f46938c3b0f364c8404a8ced167e32ea003c06300ee001c5bd400596f60014003cd21010600b4696400596f600140168d271a5a03f4990940b0c6a) (ReplayFast.packedGroup 0 0x4001802f018e018c03b8b7b000a21fc003806b005a34bc696839f07fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34267 : (runProg 6 (evenMask 217) (s34267,get4 s34267 0) p34267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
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
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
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
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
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
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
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
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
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
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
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
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h40 h56 h64 h67 h72 h76 h80 h84 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u104 := (R u40 Z2030 40)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,Z7204,(R u1 Z3 1)⟩,⟨(R u84 Z1020 84),Z4551,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5285 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6188 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3716,Z7495,Z244⟩,⟨(R Z1169 u24 24),(R Z4769 u72 72),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z1867 u104 104),Z5540,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),(R (R Z6468 u24 24) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z478,(R Z4002 u72 72),(R Z7698 u108 108),Z478⟩,⟨Z1360,(R (R Z4860 u72 72) u103 103),Z1360,Z1360⟩,⟨Z2150,(R Z5681 u103 103),Z2150,Z2150⟩,⟨(R Z2967 u60 60),Z6748,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u80 Z711 80),Z4322,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1494 93),Z5146,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),(R Z5823 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),(R Z6952 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3501,Z7248,(R u65 Z31 65)⟩,⟨(R u84 Z1036 84),Z4593,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1752,Z5426,Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6252,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z290,Z3764,Z7517,Z290⟩,⟨Z1193,(R Z4802 u72 72),Z1193,Z1193⟩,⟨(R u40 Z1940 40),Z5567,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2778,Z6514,Z2778,Z2778⟩⟩,⟨⟨(R u12 Z513 12),(R Z4027 u72 72),(R Z7751 u108 108),(R u12 Z513 12)⟩,⟨Z1386,(R Z4884 u72 72),Z1386,Z1386⟩,⟨(R Z2184 u108 108),(R Z5717 u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3011,(R Z6772 u108 108),Z3011,Z3011⟩⟩,⟨⟨(R u80 Z813 80),Z4386,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1527 93),Z5173,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2339 45),Z5902,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3254,(R Z7017 u108 108),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3575,Z7317,(R u65 Z64 65)⟩,⟨Z1091,(R Z4644 u103 103),Z1091,Z1091⟩,⟨(R Z1812 u103 103),(R Z5465 u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2578 49),Z6364,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z315,Z3847,(R Z7548 u108 108),Z315⟩,⟨(R u93 Z1286 93),(R Z4820 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u40 Z1987 40),Z5608,(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨(R u56 Z2797 56),(R Z6574 u108 108),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u12 Z568 12),Z4150,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1414,Z5068,Z1414,Z1414⟩,⟨Z2232,Z5756,Z2232,Z2232⟩,⟨(R u124 Z3033 124),Z6834,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z883,Z4452,Z883,Z883⟩,⟨(R u29 Z1565 29),Z5225,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2393 45),Z5996,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3320,(R Z7083 u24 24),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,Z7347,(R u1 Z102 1)⟩,⟨Z1135,Z4730,Z1135,Z1135⟩,⟨(R u40 Z1829 40),Z5497,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2616 113),(R Z6424 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3880,(R Z7648 u24 24),Z406⟩,⟨Z1341,(R Z4840 u72 72),Z1341,Z1341⟩,⟨(R u56 (R u40 Z2047 40) 56),Z5638,(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),Z6654,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4202,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5114,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2263 u60 60),(R Z5789 u103 103),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R Z6889 u24 24),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z953,Z4514,Z953,Z953⟩,⟨(R (R Z1627 u16 16) u24 24),Z5258,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2490 49),Z6082,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3375,(R Z7121 u108 108),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3462,Z7209,(R u1 Z11 1)⟩,⟨(R u84 Z1024 84),(R Z4560 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5291 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6200,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z255,Z3729,(R Z7502 u24 24),Z255⟩,⟨(R Z1173 u24 24),(R Z4773 u72 72),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u45 Z1873 45),Z5545,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2734,(R Z6474 u24 24),Z2734,Z2734⟩⟩,⟨⟨Z495,(R Z4011 u72 72),(R Z7712 u108 108),Z495⟩,⟨Z1368,(R Z4866 u72 72),Z1368,Z1368⟩,⟨Z2158,Z5688,Z2158,Z2158⟩,⟨(R u124 Z2975 124),Z6754,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z745 u16 16),Z4334,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1498 93),Z5155,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),(R Z5831 u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3209,(R Z6973 u24 24),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3527,(R Z7274 u108 108),(R u1 Z36 1)⟩,⟨(R u84 Z1040 84),Z4599,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1756,Z5434,Z1756,Z1756⟩,⟨(R u113 Z2551 113),Z6272,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3771,(R Z7524 u108 108),(R Z294 u72 72)⟩,⟨Z1198,(R Z4806 u72 72),Z1198,Z1198⟩,⟨Z1960,Z5576,Z1960,Z1960⟩,⟨(R Z2782 u120 120),Z6524,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z524,(R Z4032 u72 72),(R Z7776 u108 108),Z524⟩,⟨Z1400,(R Z4892 u72 72),Z1400,Z1400⟩,⟨(R Z2188 u108 108),(R Z5726 u103 103),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z6777,Z3018,Z3018⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z4402,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5181,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2359 109),Z5942,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 Z3294 128),Z7039,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,Z7323,(R u65 Z68 65)⟩,⟨Z1114,Z4656,Z1114,Z1114⟩,⟨(R (R Z1817 u67 67) u103 103),(R Z5473 u103 103),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u49 Z2588 49),Z6378,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z323,Z3855,Z7558,Z323⟩,⟨(R u93 Z1299 93),(R Z4826 u72 72),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u40 Z2032 40),Z5612,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2828,Z6584,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z575 12),(R Z4158 u103 103),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R (R Z1435 u20 20) u60 60),Z5091,(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R Z2237 u108 108),(R Z5762 u103 103),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3038,Z6842,Z3038,Z3038⟩⟩,⟨⟨Z908,Z4470,Z908,Z908⟩,⟨(R u29 Z1569 29),Z5234,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2397 45),Z6008,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3328,(R Z7088 u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3642,Z7356,(R u12 Z159 12)⟩,⟨Z1140,(R Z4754 u72 72),Z1140,Z1140⟩,⟨Z1833,Z5508,Z1833,Z1833⟩,⟨(R (R Z2652 u20 20) u60 60),Z6436,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3884,(R (R Z7668 u24 24) u108 108),(R u65 Z440 65)⟩,⟨Z1347,(R Z4844 u72 72),Z1347,Z1347⟩,⟨(R u40 Z2052 40),Z5652,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z2916,Z6668,Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4214,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5125,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2302 45),(R Z5795 u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6911,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4519,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5267,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z6124 u24 24),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3385,(R Z7152 u108 108),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3488,(R Z7227 u24 24),(R u1 Z18 1)⟩,⟨(R u84 Z1028 84),Z4572,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1733,Z5298,Z1733,Z1733⟩,⟨(R u49 Z2523 49),Z6216,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z263,Z3739,(R Z7507 u24 24),Z263⟩,⟨Z1181,(R Z4777 u72 72),Z1181,Z1181⟩,⟨(R u109 Z1917 109),(R Z5551 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u56 Z2748 56),(R Z6482 u24 24),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z505,(R Z4016 u72 72),Z7719,Z505⟩,⟨Z1375,(R Z4871 u72 72),Z1375,Z1375⟩,⟨Z2170,Z5697,Z2170,Z2170⟩,⟨(R u124 Z2984 124),Z6760,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z755 80),Z4349,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),Z5159,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2330 45),Z5846,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z6978 u24 24),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,Z7307,(R u1 Z40 1)⟩,⟨(R u29 Z1051 29),(R Z4623 u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1762,Z5442,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z6284,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z298,Z3797,Z7528,Z298⟩,⟨Z1229,(R Z4812 u72 72),Z1229,Z1229⟩,⟨(R Z1971 u104 104),Z5588,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2786 u120 120),(R Z6542 u108 108),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z554,(R Z4045 u72 72),Z7789,Z554⟩,⟨Z1406,(R Z4903 u72 72),Z1406,Z1406⟩,⟨Z2197,Z5733,Z2197,Z2197⟩,⟨(R Z3023 u60 60),(R Z6811 u108 108),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4426,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1535 93),Z5192,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2363 109),Z5964,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7047,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3615,(R (R Z7336 u24 24) u108 108),Z87⟩,⟨(R Z1119 u24 24),Z4676,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1821,(R Z5482 u103 103),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6388,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R (R Z349 u67 67) u72 72) u103 103),Z3868,(R Z7573 u24 24),(R (R (R Z349 u67 67) u72 72) u103 103)⟩,⟨Z1321,(R (R Z4830 u72 72) u103 103),Z1321,Z1321⟩,⟨(R u56 (R u40 Z2036 40) 56),Z5620,(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6596,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z585 12),Z4166,(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u84 Z1444 84),Z5097,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2241,Z5769,Z2241,Z2241⟩,⟨Z3044,(R Z6863 u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u84 Z923 84),(R Z4482 u103 103),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1583 93),Z5245,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2412 109),Z6020,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3337,Z7092,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z194,Z3649,(R Z7379 u108 108),Z194⟩,⟨Z1145,(R Z4758 u72 72),Z1145,Z1145⟩,⟨(R u40 Z1837 40),Z5525,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u124 Z2668 124),(R Z6450 u24 24),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3978 u72 72),(R Z7674 u24 24),(R u65 Z452 65)⟩,⟨Z1352,(R Z4850 u72 72),Z1352,Z1352⟩,⟨(R u109 Z2110 109),Z5658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2933 113),Z6680,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4223 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1486 93),Z5131,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),Z5802,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6923,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u84 Z969 84),Z4527,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1644 80),Z5272,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2506 113),Z6148,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3412,Z7175,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3495,Z7238,(R u65 Z23 65)⟩,⟨(R u84 Z1032 84),Z4587,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1737,Z5306,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z6244,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z272,Z3759,Z7512,Z272⟩,⟨Z1187,(R Z4783 u72 72),Z1187,Z1187⟩,⟨Z1931,(R Z5560 u103 103),Z1931,Z1931⟩,⟨Z2768,Z6496,Z2768,Z2768⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4020 u72 72) u103 103),Z7735,(R Z509 u76 76)⟩,⟨Z1381,(R (R Z4877 u72 72) u103 103),Z1381,Z1381⟩,⟨Z2180,Z5708,Z2180,Z2180⟩,⟨(R u124 Z2988 124),Z6766,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u80 Z759 80),Z4362,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1507 29),(R Z5166 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2335 45),Z5862,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 Z3243 128),Z6995,(R u128 Z3243 128),(R u128 Z3243 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,Z7311,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4631 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1787,Z5452,Z1787,Z1787⟩,⟨Z2574,(R Z6354 u24 24),Z2574,Z2574⟩⟩,⟨⟨Z303,Z3829,Z7536,Z303⟩,⟨Z1254,(R Z4816 u72 72),Z1254,Z1254⟩,⟨Z1975,Z5597,Z1975,Z1975⟩,⟨(R u56 Z2792 56),Z6550,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),Z4138,Z7835,(R (R Z562 u67 67) u76 76)⟩,⟨Z1410,Z5061,Z1410,Z1410⟩,⟨Z2211,Z5745,Z2211,Z2211⟩,⟨(R u124 Z3029 124),Z6829,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4437 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5216,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2383 45),(R Z5982 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7059,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7341 u24 24),(R u1 Z92 1)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨(R u40 Z1825 40),Z5489,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2612 113),(R Z6404 u24 24),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u40 Z357 40),Z3876,(R Z7638 u24 24),(R u40 Z357 40)⟩,⟨Z1328,(R Z4836 u72 72),Z1328,Z1328⟩,⟨(R u56 (R u40 Z2040 40) 56),(R Z5630 u103 103),(R u56 (R u40 Z2040 40) 56),(R u56 (R u40 Z2040 40) 56)⟩,⟨(R u56 Z2841 56),(R Z6636 u108 108),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4182,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u124 Z1452 124),Z5105,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u12 Z2251 12),Z5778,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3082 124),(R Z6867 u108 108),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z927,Z4496,Z927,Z927⟩,⟨(R u93 Z1593 93),(R Z5250 u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2435,(R Z6056 u24 24),Z2435,Z2435⟩,⟨Z3357,(R Z7109 u24 24),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,Z7490,(R u65 Z227 65)⟩,⟨Z1160,(R Z4762 u72 72),Z1160,Z1160⟩,⟨Z1854,Z5531,Z1854,Z1854⟩,⟨(R u49 Z2682 49),(R Z6456 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z470 12),(R Z3983 u72 72),(R Z7682 u24 24),(R u12 Z470 12)⟩,⟨Z1356,(R Z4854 u72 72),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5671,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2946,(R Z6719 u24 24),Z2946,Z2946⟩⟩,⟨⟨Z696,Z4246,Z696,Z696⟩,⟨(R u93 Z1490 93),Z5139,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R Z5817 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6947 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u84 Z1016 84),Z4536,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u128 Z1650 128),Z5279,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u113 Z2510 113),Z6184,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,Z7182,Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z7205,(R u1 Z4 1)⟩,⟨(R u84 Z1021 84),Z4556,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5286 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6190,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3719,Z7496,Z247⟩,⟨(R Z1170 u24 24),(R Z4770 u72 72),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1868 u108 108),Z5541,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2720 113),(R Z6470 u24 24),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z484,(R Z4003 u72 72),Z7699,Z484⟩,⟨Z1362,(R Z4861 u72 72),Z1362,Z1362⟩,⟨Z2151,(R Z5682 u103 103),Z2151,Z2151⟩,⟨(R Z2968 u60 60),Z6751,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4326,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),Z5148,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z5826 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z6953,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3503,(R Z7250 u108 108),(R u65 Z32 65)⟩,⟨(R u84 Z1037 84),Z4594,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1753,Z5429,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6256,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z291,Z3765,Z7519,Z291⟩,⟨Z1195,(R Z4803 u72 72),Z1195,Z1195⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨Z2779,Z6516,Z2779,Z2779⟩⟩,⟨⟨(R u12 Z518 12),(R Z4029 u72 72),(R Z7752 u108 108),(R u12 Z518 12)⟩,⟨Z1392,(R Z4887 u72 72),Z1392,Z1392⟩,⟨(R Z2185 u108 108),Z5718,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,Z6773,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z819 80),(R Z4390 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1528 93),Z5176,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2356 109),Z5910,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3263,(R Z7020 u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,Z7318,(R u65 Z65 65)⟩,⟨Z1095,(R Z4646 u103 103),Z1095,Z1095⟩,⟨(R (R Z1813 u67 67) u103 103),Z5468,(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u49 Z2579 49),Z6366,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z3848,(R Z7550 u108 108),Z320⟩,⟨(R u93 Z1287 93),(R Z4821 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1989,(R Z5609 u103 103),Z1989,Z1989⟩,⟨Z2802,(R Z6576 u108 108),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z569 12),Z4152,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u12 Z1416 12),Z5071,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2233,Z5759,Z2233,Z2233⟩,⟨(R u124 Z3034 124),Z6837,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z905 u20 20),Z4462,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u29 Z1566 29),Z5229,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2394 45),(R Z6002 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3637,Z7348,(R u1 Z103 1)⟩,⟨Z1137,Z4731,Z1137,Z1137⟩,⟨(R u40 Z1830 40),Z5498,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2617 113),Z6428,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3881,(R (R Z7653 u24 24) u108 108),(R u1 Z408 1)⟩,⟨Z1342,(R (R Z4841 u72 72) u103 103),Z1342,Z1342⟩,⟨(R u40 Z2048 40),Z5642,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2893,Z6656,Z2893,Z2893⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4206,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1470 29),Z5118,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),(R Z5790 u103 103),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6890,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z954,Z4515,Z954,Z954⟩,⟨(R (R Z1628 u24 24) u64 64),Z5259,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2492 49),Z6116,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3380,(R Z7130 u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3463,Z7213,(R u1 Z12 1)⟩,⟨(R u84 Z1025 84),Z4564,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5293,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),(R Z6208 u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z259,Z3733,(R Z7503 u24 24),Z259⟩,⟨Z1175,(R Z4774 u72 72),Z1175,Z1175⟩,⟨Z1894,Z5546,Z1894,Z1894⟩,⟨(R u56 Z2736 56),(R Z6476 u24 24),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z502,(R Z4012 u72 72),(R Z7714 u108 108),Z502⟩,⟨Z1369,(R Z4867 u72 72),Z1369,Z1369⟩,⟨Z2159,Z5691,Z2159,Z2159⟩,⟨(R u124 Z2976 124),Z6755,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z746 u16 16),Z4336,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1499 93),Z5156,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R Z5837 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3211,(R (R Z6975 u24 24) u108 108),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7275 u108 108),(R u1 Z37 1)⟩,⟨(R u84 Z1041 84),Z4602,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1759,(R Z5435 u103 103),Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6274,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3774,Z7525,(R Z295 u72 72)⟩,⟨Z1199,(R Z4807 u72 72),Z1199,Z1199⟩,⟨Z1967,Z5579,Z1967,Z1967⟩,⟨(R Z2783 u120 120),Z6528,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z531,(R Z4042 u72 72),(R Z7777 u108 108),Z531⟩,⟨Z1402,(R Z4893 u72 72),Z1402,Z1402⟩,⟨Z2189,(R Z5727 u103 103),Z2189,Z2189⟩,⟨Z3019,(R Z6794 u24 24),Z3019,Z3019⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4404,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1532 93),Z5182,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2360 109),Z5946,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z7041 u24 24),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R Z7325 u108 108),(R u65 Z69 65)⟩,⟨(R Z1116 u24 24),Z4666,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1818,Z5474,Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6380,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3857,Z7559,Z340⟩,⟨Z1304,(R Z4827 u72 72),Z1304,Z1304⟩,⟨(R u56 (R u40 Z2033 40) 56),Z5615,(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z2831,Z6586,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z579 12),(R Z4159 u103 103),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1440,Z5092,Z1440,Z1440⟩,⟨(R Z2238 u108 108),(R Z5763 u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z6849 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u84 Z920 84),Z4471,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),Z5235,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2398 45),Z6010,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3331,Z7089,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3644,(R Z7363 u108 108),(R Z164 u20 20)⟩,⟨Z1142,(R Z4755 u72 72),Z1142,Z1142⟩,⟨Z1834,(R Z5513 u103 103),Z1834,Z1834⟩,⟨(R u124 Z2662 124),Z6440,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3885,(R (R Z7669 u24 24) u108 108),(R u65 Z441 65)⟩,⟨Z1348,(R Z4847 u72 72),Z1348,Z1348⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2921 113),Z6674,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4216,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1483 29),Z5126,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2304 45),Z5797,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3105,Z6918,Z3105,Z3105⟩⟩,⟨⟨(R Z960 u20 20),(R Z4522 u103 103),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5268,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),Z6128,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3393,(R Z7154 u108 108),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7231 u24 24) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),Z4582,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1734,Z5301,Z1734,Z1734⟩,⟨(R u49 Z2524 49),Z6224,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z267,Z3741,(R Z7508 u24 24),Z267⟩,⟨Z1182,(R Z4778 u72 72),Z1182,Z1182⟩,⟨(R Z1920 u103 103),Z5553,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u56 Z2749 56),(R Z6484 u24 24),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4017 u72 72) u103 103),Z7723,(R Z506 u76 76)⟩,⟨Z1376,(R Z4874 u72 72),Z1376,Z1376⟩,⟨Z2171,Z5700,Z2171,Z2171⟩,⟨(R u124 Z2985 124),Z6761,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4350,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),Z5163,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2332 45),Z5852,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3235 u64 64),Z6983,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,(R Z7308 u24 24),(R u1 Z41 1)⟩,⟨(R u29 Z1057 29),(R Z4625 u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1763,Z5444,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z6288,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3799,(R Z7532 u108 108),(R Z299 u72 72)⟩,⟨(R u84 Z1232 84),(R Z4813 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1972 u104 104),(R Z5590 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,(R Z6544 u108 108),Z2787,Z2787⟩⟩,⟨⟨Z557,(R Z4046 u72 72),(R Z7818 u108 108),Z557⟩,⟨Z1407,Z5058,Z1407,Z1407⟩,⟨Z2198,Z5737,Z2198,Z2198⟩,⟨(R Z3024 u60 60),(R Z6818 u24 24),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4427,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1536 93),Z5208,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2364 109),Z5968,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7054,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R Z7337 u24 24),(R u1 Z89 1)⟩,⟨(R Z1121 u24 24),Z4686,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1822,(R Z5483 u103 103),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6392,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R (R Z351 u67 67) u72 72) u103 103),Z3873,Z7583,(R (R (R Z351 u67 67) u72 72) u103 103)⟩,⟨Z1322,(R Z4831 u72 72),Z1322,Z1322⟩,⟨(R u40 Z2037 40),(R Z5625 u103 103),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6630 u108 108),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4167,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u124 Z1446 124),Z5100,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2243,Z5773,Z2243,Z2243⟩,⟨Z3051,(R Z6864 u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u84 Z924 84),Z4486,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1590 93),Z5246,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2420 109),Z6024,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3651,Z7386,(R u1 Z195 1)⟩,⟨Z1146,(R Z4759 u72 72),Z1146,Z1146⟩,⟨Z1838,Z5526,Z1838,Z1838⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6451 u24 24),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z455,(R Z3979 u72 72),(R Z7675 u24 24),Z455⟩,⟨Z1353,(R (R Z4851 u72 72) u103 103),Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R Z5664 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2934 113),Z6682,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4226,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1487 93),Z5133,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5806,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6925 u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u84 Z971 84),Z4530,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u80 Z1646 80),Z5275,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2507 113),Z6150,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3417,(R Z7176 u24 24),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R Z7241 u108 108),(R u65 Z28 65)⟩,⟨(R u84 Z1033 84),Z4588,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1749,Z5312,Z1749,Z1749⟩,⟨(R u49 Z2528 49),(R Z6246 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z281,Z3760,Z7513,Z281⟩,⟨Z1190,(R Z4799 u72 72),Z1190,Z1190⟩,⟨(R u40 Z1936 40),(R Z5561 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2769,Z6500,Z2769,Z2769⟩⟩,⟨⟨Z510,(R Z4022 u72 72),Z7738,Z510⟩,⟨Z1383,(R (R Z4878 u72 72) u103 103),Z1383,Z1383⟩,⟨Z2181,(R Z5709 u103 103),Z2181,Z2181⟩,⟨Z2991,(R Z6767 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z776,Z4366,Z776,Z776⟩,⟨(R u29 Z1508 29),(R Z5167 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2336 45),Z5868,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3244 128),(R Z7002 u108 108),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R Z7313 u108 108),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R Z4632 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1788,(R Z5456 u103 103),Z1788,Z1788⟩,⟨Z2575,(R Z6356 u24 24),Z2575,Z2575⟩⟩,⟨⟨Z308,Z3830,Z7537,Z308⟩,⟨(R u29 Z1255 29),(R Z4817 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z1976 u104 104),(R Z5600 u103 103),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u56 Z2794 56),Z6552,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),Z4142,Z7844,(R (R Z563 u67 67) u76 76)⟩,⟨Z1411,Z5063,Z1411,Z1411⟩,⟨Z2212,Z5746,Z2212,Z2212⟩,⟨(R u124 Z3030 124),Z6830,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4442,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5217,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2384 45),(R Z5984 u24 24),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3317,(R Z7061 u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z7343,(R u1 Z99 1)⟩,⟨Z1128,Z4704,Z1128,Z1128⟩,⟨Z1826,Z5492,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6408,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u40 Z360 40),Z3877,(R Z7639 u24 24),(R u40 Z360 40)⟩,⟨Z1330,(R Z4837 u72 72),Z1330,Z1330⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5631 u103 103),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨(R u56 (R u40 Z2843 40) 56),(R Z6640 u108 108),(R u56 (R u40 Z2843 40) 56),(R u56 (R u40 Z2843 40) 56)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4186,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u124 (R u84 Z1454 84) 124),(R Z5107 u103 103),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u12 Z2255 12),Z5781,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6869,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z929,Z4506,Z929,Z929⟩,⟨(R u93 Z1594 93),Z5253,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6060,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3359,(R (R Z7111 u24 24) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3708,Z7491,(R u65 Z232 65)⟩,⟨Z1161,(R Z4763 u72 72),Z1161,Z1161⟩,⟨Z1860,(R Z5534 u103 103),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z6458 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u12 Z471 12),(R Z3990 u72 72),(R Z7683 u24 24),(R u12 Z471 12)⟩,⟨Z1357,(R Z4857 u72 72),Z1357,Z1357⟩,⟨(R u109 Z2128 109),(R Z5672 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2953,(R Z6724 u108 108),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z708 80),Z4250,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1491 93),(R Z5140 u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z5818 u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,Z6948,Z3158,Z3158⟩⟩,⟨⟨(R u84 Z1017 84),Z4546,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5280,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u113 Z2511 113),(R Z6185 u24 24),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,Z7185,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z7206,(R u1 Z5 1)⟩,⟨(R u84 Z1022 84),(R Z4558 u103 103),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5287 u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6192,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z249,Z3722,Z7498,Z249⟩,⟨(R Z1171 u24 24),(R Z4771 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5542,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2726 113),(R Z6472 u24 24),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z491,(R Z4006 u72 72),Z7700,Z491⟩,⟨Z1364,(R Z4862 u72 72),Z1364,Z1364⟩,⟨Z2152,(R Z5685 u103 103),Z2152,Z2152⟩,⟨(R Z2970 u60 60),(R Z6752 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z722,Z4327,Z722,Z722⟩,⟨(R u93 Z1496 93),(R Z5149 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),(R Z5827 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,Z6960,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3505,(R Z7258 u108 108),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z1038 84),Z4595,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1754,Z5432,Z1754,Z1754⟩,⟨(R u113 Z2549 113),Z6260,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z292,Z3767,Z7520,Z292⟩,⟨Z1196,(R Z4804 u72 72),Z1196,Z1196⟩,⟨Z1956,Z5572,Z1956,Z1956⟩,⟨Z2780,Z6520,Z2780,Z2780⟩⟩,⟨⟨(R u12 Z519 12),(R Z4030 u72 72),Z7760,(R u12 Z519 12)⟩,⟨Z1394,(R Z4888 u72 72),Z1394,Z1394⟩,⟨(R Z2186 u108 108),Z5720,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3015,Z6775,Z3015,Z3015⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4394,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1529 93),Z5177,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2357 109),Z5935,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7029,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R Z7320 u24 24),(R u65 Z66 65)⟩,⟨Z1101,(R Z4647 u103 103),Z1101,Z1101⟩,⟨(R (R Z1814 u67 67) u103 103),Z5471,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u49 Z2586 49),Z6368,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z321,Z3850,Z7553,Z321⟩,⟨(R u93 Z1292 93),(R Z4824 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1990,Z5610,Z1990,Z1990⟩,⟨Z2803,Z6580,Z2803,Z2803⟩⟩,⟨⟨(R u12 Z573 12),Z4154,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u12 Z1419 12),Z5072,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨Z2235,Z5760,Z2235,Z2235⟩,⟨(R u124 Z3035 124),Z6839,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z906 u20 20),Z4466,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1567 29),Z5230,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2395 45),(R Z6004 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3326,Z7085,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,Z7351,(R u1 Z104 1)⟩,⟨Z1138,(R Z4751 u72 72),Z1138,Z1138⟩,⟨(R u40 Z1831 40),Z5501,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2626,Z6430,Z2626,Z2626⟩⟩,⟨⟨Z429,Z3882,(R Z7656 u24 24),Z429⟩,⟨Z1343,(R Z4842 u72 72),Z1343,Z1343⟩,⟨(R u56 (R u40 Z2049 40) 56),Z5645,(R u56 (R u40 Z2049 40) 56),(R u56 (R u40 Z2049 40) 56)⟩,⟨(R u49 Z2895 49),Z6660,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4210,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1472 29),(R Z5119 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2298 45),(R Z5791 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3093 124),Z6903,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4516,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5260 u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2493 49),Z6120,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3382,(R Z7138 u108 108),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3464,(R Z7220 u108 108),(R u1 Z14 1)⟩,⟨(R u84 Z1026 84),Z4568,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5296,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z6212,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z261,Z3735,(R (R Z7505 u24 24) u108 108),Z261⟩,⟨Z1177,(R Z4775 u72 72),Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z5549,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2743,(R Z6478 u24 24),Z2743,Z2743⟩⟩,⟨⟨Z503,(R Z4013 u72 72),(R Z7716 u108 108),Z503⟩,⟨Z1370,(R (R Z4868 u72 72) u103 103),Z1370,Z1370⟩,⟨Z2160,Z5692,Z2160,Z2160⟩,⟨Z2982,(R Z6757 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R Z747 u16 16),(R Z4338 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1501 29),(R Z5157 u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),Z5842,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3232 u64 64),(R Z6976 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7279,(R u1 Z38 1)⟩,⟨Z1042,Z4604,Z1042,Z1042⟩,⟨Z1760,Z5438,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6276,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3793,Z7526,(R Z296 u72 72)⟩,⟨Z1200,(R Z4808 u72 72),Z1200,Z1200⟩,⟨Z1968,Z5580,Z1968,Z1968⟩,⟨(R Z2784 u120 120),Z6534,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z550,(R Z4043 u72 72),(R Z7779 u108 108),Z550⟩,⟨Z1403,(R Z4896 u72 72),Z1403,Z1403⟩,⟨Z2193,(R Z5730 u103 103),Z2193,Z2193⟩,⟨(R Z3021 u60 60),Z6807,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4414,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),Z5185,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2361 109),Z5956,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7042,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7332 u24 24),(R u65 Z70 65)⟩,⟨(R Z1117 u24 24),Z4670,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u40 Z1819 40),Z5476,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2590 49),Z6382,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R (R Z347 u67 67) u72 72),Z3861,(R Z7567 u24 24),(R (R Z347 u67 67) u72 72)⟩,⟨Z1307,(R Z4828 u72 72),Z1307,Z1307⟩,⟨(R u40 Z2034 40),Z5616,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6588,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4160 u103 103),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u84 Z1441 84),Z5093,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R Z2239 u108 108),(R Z5766 u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3042,Z6850,Z3042,Z3042⟩⟩,⟨⟨(R u84 Z921 84),Z4476,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),Z5237,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2409 109),Z6012,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3645,Z7364,(R u84 Z183 84)⟩,⟨Z1143,(R Z4756 u72 72),Z1143,Z1143⟩,⟨(R u40 Z1835 40),Z5516,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z6444,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨(R u65 Z446 65),Z3886,(R (R Z7671 u24 24) u108 108),(R u65 Z446 65)⟩,⟨Z1349,(R Z4848 u72 72),Z1349,Z1349⟩,⟨(R u45 Z2095 45),(R Z5655 u103 103),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2927 113),Z6676,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4218,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1484 93),Z5128,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2305 45),Z5800,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6920 u24 24),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z962,(R Z4523 u103 103),Z962,Z962⟩,⟨(R u80 Z1640 80),(R Z5269 u103 103),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2502 49),Z6132,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3395,(R Z7156 u108 108),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7233 u24 24),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),Z4583,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1735,Z5302,Z1735,Z1735⟩,⟨(R u49 Z2525 49),Z6228,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z269,Z3756,(R Z7509 u24 24),Z269⟩,⟨Z1184,(R Z4779 u72 72),Z1184,Z1184⟩,⟨Z1924,Z5554,Z1924,Z1924⟩,⟨(R u56 Z2750 56),(R Z6486 u24 24),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4018 u72 72) u103 103),Z7725,(R Z507 u76 76)⟩,⟨Z1378,(R Z4875 u72 72),Z1378,Z1378⟩,⟨Z2172,Z5701,Z2172,Z2172⟩,⟨(R u124 Z2986 124),Z6762,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4351,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1505 29),Z5164,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2333 45),Z5855,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3237,Z6990,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3540,Z7309,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z4627 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1765,(R Z5446 u103 103),Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z6350,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3800,Z7533,Z300⟩,⟨(R u84 Z1238 84),(R Z4814 u72 72),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z1973 u104 104),Z5592,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u56 Z2789 56),Z6546,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R Z4047 u72 72),(R Z7821 u108 108),(R (R Z559 u67 67) u76 76)⟩,⟨Z1408,Z5059,Z1408,Z1408⟩,⟨Z2199,Z5738,Z2199,Z2199⟩,⟨(R u124 Z3026 124),(R (R Z6822 u24 24) u108 108),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4429,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5210,Z1553,Z1553⟩,⟨(R u109 Z2365 109),Z5976,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u128 Z3306 128),(R Z7056 u24 24),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,(R Z7338 u24 24),(R u1 Z90 1)⟩,⟨Z1124,Z4690,Z1124,Z1124⟩,⟨(R u40 Z1823 40),(R Z5486 u103 103),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2604 113),Z6396,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z352 u67 67) u103 103),Z3874,Z7625,(R (R Z352 u67 67) u103 103)⟩,⟨Z1323,(R Z4832 u72 72),Z1323,Z1323⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5626 u103 103),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6632 u108 108),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4170,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5101,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u12 Z2246 12),Z5774,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z6865 u108 108),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u84 Z925 84),Z4490,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u93 Z1591 93),Z5247,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2421 109),Z6040,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3351,(R Z7107 u24 24),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3665,Z7390,(R u65 Z221 65)⟩,⟨Z1147,(R (R Z4760 u72 72) u103 103),Z1147,Z1147⟩,⟨Z1847,Z5527,Z1847,Z1847⟩,⟨(R u124 (R u84 Z2674 84) 124),(R Z6452 u24 24),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z459,(R Z3980 u72 72),(R Z7678 u24 24),Z459⟩,⟨Z1354,(R Z4852 u72 72),Z1354,Z1354⟩,⟨(R u109 Z2116 109),Z5667,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2939 113),Z6692,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z694 u16 16),Z4230,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1488 93),Z5136,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z5809,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6930,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z980,Z4531,Z980,Z980⟩,⟨(R u128 (R u80 Z1648 80) 128),Z5276,(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2508 113),Z6172,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3432,Z7177,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,Z7242,(R u65 Z29 65)⟩,⟨(R u84 Z1034 84),(R Z4589 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1750,Z5419,Z1750,Z1750⟩,⟨(R u49 Z2529 49),(R Z6248 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z282,Z3762,(R Z7515 u108 108),Z282⟩,⟨Z1191,(R Z4800 u72 72),Z1191,Z1191⟩,⟨(R u40 Z1937 40),(R Z5564 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2770,(R Z6508 u108 108),Z2770,Z2770⟩⟩,⟨⟨(R Z511 u76 76),(R Z4023 u72 72),(R Z7748 u108 108),(R Z511 u76 76)⟩,⟨Z1384,(R (R Z4881 u72 72) u103 103),Z1384,Z1384⟩,⟨Z2182,Z5712,Z2182,Z2182⟩,⟨Z2997,Z6768,Z2997,Z2997⟩⟩,⟨⟨(R u80 Z806 80),Z4370,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1509 29),(R Z5170 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2337 45),Z5874,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3245 128),Z7007,(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3572,Z7314,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R Z4642 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z5459,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6358,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z309,Z3837,(R Z7546 u108 108),Z309⟩,⟨(R u29 Z1267 29),(R (R Z4818 u72 72) u103 103),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u40 Z1983 40),Z5603,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u56 Z2795 56),Z6556,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R Z564 u67 67),Z4146,Z7846,(R Z564 u67 67)⟩,⟨Z1412,Z5066,Z1412,Z1412⟩,⟨Z2229,(R Z5753 u103 103),Z2229,Z2229⟩,⟨(R u124 Z3031 124),(R Z6832 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4446,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5220,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2385 45),Z5988,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3318,Z7066,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7344,(R u1 Z100 1)⟩,⟨Z1133,Z4706,Z1133,Z1133⟩,⟨Z1827,Z5493,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6412,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3878,(R Z7641 u24 24),(R u40 Z366 40)⟩,⟨Z1335,(R Z4838 u72 72),Z1335,Z1335⟩,⟨(R u56 (R u40 Z2044 40) 56),Z5633,(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨(R u56 (R u40 Z2846 40) 56),(R Z6644 u108 108),(R u56 (R u40 Z2846 40) 56),(R u56 (R u40 Z2846 40) 56)⟩⟩,⟨⟨Z618,Z4187,Z618,Z618⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5110,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u12 Z2257 12),Z5782,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6876,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z934,Z4510,Z934,Z934⟩,⟨(R u93 Z1595 93),Z5256,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6068,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3372,(R Z7113 u24 24),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3710,Z7492,(R u65 Z233 65)⟩,⟨Z1165,(R Z4766 u72 72),Z1165,Z1165⟩,⟨(R (R Z1865 u104 104) u108 108),Z5535,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2713 113),(R Z6460 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u12 Z472 12),(R Z3994 u72 72),Z7688,(R u12 Z472 12)⟩,⟨Z1358,(R Z4858 u72 72),Z1358,Z1358⟩,⟨Z2133,Z5673,Z2133,Z2133⟩,⟨Z2964,(R Z6736 u24 24),Z2964,Z2964⟩⟩,⟨⟨(R u80 Z709 80),Z4251,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1492 93),Z5141,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z5821 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),Z6949,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4547,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5283,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2512 113),(R Z6186 u24 24),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,Z7202,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3460,(R Z7208 u108 108),(R u1 Z7 1)⟩,⟨(R u84 Z1023 84),(R Z4559 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5290 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6196,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z251,Z3726,(R Z7501 u24 24),Z251⟩,⟨(R Z1172 u24 24),(R Z4772 u72 72),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5543 u103 103),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2731,(R Z6473 u24 24),Z2731,Z2731⟩⟩,⟨⟨Z492,(R Z4007 u72 72),Z7703,Z492⟩,⟨Z1367,(R Z4863 u72 72),Z1367,Z1367⟩,⟨Z2156,(R Z5686 u103 103),Z2156,Z2156⟩,⟨(R u124 Z2973 124),Z6753,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z724,Z4330,Z724,Z724⟩,⟨(R u93 Z1497 93),Z5152,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R Z5830 u103 103),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3195 128),(R Z6971 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨Z35,Z3506,(R Z7272 u108 108),Z35⟩,⟨(R u84 Z1039 84),Z4596,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1755,Z5433,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z6268 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z293,Z3769,Z7522,Z293⟩,⟨Z1197,(R (R Z4805 u72 72) u103 103),Z1197,Z1197⟩,⟨Z1957,Z5575,Z1957,Z1957⟩,⟨(R Z2781 u120 120),Z6522,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4031 u72 72),Z7761,(R u12 Z522 12)⟩,⟨Z1396,(R Z4889 u72 72),Z1396,Z1396⟩,⟨Z2187,(R Z5725 u103 103),Z2187,Z2187⟩,⟨Z3017,Z6776,Z3017,Z3017⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4398,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),Z5178,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2358 109),Z5938,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 Z3293 128),Z7037,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,Z7321,(R u65 Z67 65)⟩,⟨Z1102,Z4654,Z1102,Z1102⟩,⟨(R Z1815 u67 67),Z5472,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u49 Z2587 49),(R Z6376 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z322,Z3854,Z7555,Z322⟩,⟨(R u93 Z1293 93),(R Z4825 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1996,Z5611,Z1996,Z1996⟩,⟨Z2807,Z6582,Z2807,Z2807⟩⟩,⟨⟨(R u12 Z574 12),Z4156,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u12 Z1425 12),Z5090,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R Z2236 u108 108),(R Z5761 u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,(R Z6841 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z907 u20 20),Z4467,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),Z5233,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2396 45),Z6006,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3327,Z7086,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7355 u108 108),Z141⟩,⟨Z1139,(R Z4753 u72 72),Z1139,Z1139⟩,⟨Z1832,Z5502,Z1832,Z1832⟩,⟨Z2628,Z6432,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R Z7658 u24 24),(R u65 Z434 65)⟩,⟨Z1345,(R Z4843 u72 72),Z1345,Z1345⟩,⟨(R u56 (R u40 Z2050 40) 56),Z5646,(R u56 (R u40 Z2050 40) 56),(R u56 (R u40 Z2050 40) 56)⟩,⟨(R u49 Z2901 49),Z6664,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4211,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),Z5122,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),(R Z5794 u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6907,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R Z958 u20 20),Z4518,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5261,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2494 49),(R Z6122 u24 24),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3384,Z7143,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3465,Z7221,(R u1 Z16 1)⟩,⟨(R u84 Z1027 84),Z4570,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨Z2522,Z6214,Z2522,Z2522⟩⟩,⟨⟨Z262,Z3737,(R Z7506 u24 24),Z262⟩,⟨Z1180,(R (R Z4776 u72 72) u103 103),Z1180,Z1180⟩,⟨(R u109 Z1906 109),Z5550,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u56 Z2745 56),(R Z6480 u24 24),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z504,(R Z4014 u72 72),Z7718,Z504⟩,⟨Z1374,(R Z4869 u72 72),Z1374,Z1374⟩,⟨Z2162,Z5693,Z2162,Z2162⟩,⟨(R u124 Z2983 124),Z6758,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4343,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1502 29),Z5158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,Z5845,Z2329,Z2329⟩,⟨(R Z3233 u64 64),(R Z6977 u24 24),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,Z7285,(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),Z4619,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1761,Z5441,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6280,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3794,Z7527,(R Z297 u72 72)⟩,⟨(R u84 Z1228 84),(R Z4811 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1969,Z5586,Z1969,Z1969⟩,⟨Z2785,Z6536,Z2785,Z2785⟩⟩,⟨⟨Z551,(R Z4044 u72 72),Z7785,Z551⟩,⟨Z1405,(R Z4897 u72 72),Z1405,Z1405⟩,⟨Z2196,(R Z5731 u103 103),Z2196,Z2196⟩,⟨(R Z3022 u60 60),Z6809,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4422,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1534 93),Z5186,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2362 109),Z5960,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u128 Z3300 128),(R Z7046 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R Z7334 u24 24),(R u65 Z71 65)⟩,⟨(R Z1118 u24 24),Z4671,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1820,(R Z5481 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6384,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R (R Z348 u67 67) u72 72) u103 103),Z3866,(R (R Z7571 u24 24) u108 108),(R (R (R Z348 u67 67) u72 72) u103 103)⟩,⟨Z1316,(R Z4829 u72 72),Z1316,Z1316⟩,⟨(R u40 Z2035 40),Z5618,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R Z2835 u120 120),Z6592,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u12 Z581 12),Z4162,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u124 Z1443 124),(R Z5094 u103 103),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R Z2240 u108 108),(R Z5767 u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3043,Z6851,Z3043,Z3043⟩⟩,⟨⟨(R u84 Z922 84),Z4478,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1582 93),Z5242,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2411 109),Z6016,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3335,Z7091,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),Z3647,(R Z7377 u108 108),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1144,(R Z4757 u72 72),Z1144,Z1144⟩,⟨(R u40 Z1836 40),Z5522,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u84 Z2664 84),(R Z6449 u24 24),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R u65 Z447 65),Z3935,(R Z7673 u24 24),(R u65 Z447 65)⟩,⟨Z1350,(R Z4849 u72 72),Z1350,Z1350⟩,⟨Z2107,Z5656,Z2107,Z2107⟩,⟨(R u113 Z2928 113),Z6678,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z671,(R Z4222 u103 103),Z671,Z671⟩,⟨(R u93 Z1485 93),(R Z5130 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2312 45),Z5801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6921,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u84 Z967 84),Z4526,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5270,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2505 49),(R Z6144 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3410,Z7165,Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3493,(R Z7234 u24 24),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),Z4584,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1736,Z5305,Z1736,Z1736⟩,⟨(R u49 Z2526 49),Z6240,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z270,Z3758,(R Z7510 u24 24),Z270⟩,⟨Z1186,(R Z4782 u72 72),Z1186,Z1186⟩,⟨(R u40 Z1928 40),(R Z5559 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2754,(R Z6488 u24 24),Z2754,Z2754⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4019 u72 72) u103 103),(R Z7734 u108 108),(R Z508 u76 76)⟩,⟨Z1380,(R (R Z4876 u72 72) u103 103),Z1380,Z1380⟩,⟨Z2179,Z5707,Z2179,Z2179⟩,⟨(R u124 Z2987 124),Z6765,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4352,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1506 29),(R Z5165 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2334 45),Z5856,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 Z3242 128),(R Z6994 u108 108),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3542,Z7310,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R Z4630 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1786,Z5449,Z1786,Z1786⟩,⟨(R u113 Z2558 113),Z6352,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z302,Z3823,Z7534,Z302⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z4815 u72 72),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z1974 u104 104),Z5593,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u56 Z2791 56),Z6548,(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),Z4134,(R Z7825 u108 108),(R (R Z560 u67 67) u76 76)⟩,⟨Z1409,Z5060,Z1409,Z1409⟩,⟨Z2209,Z5741,Z2209,Z2209⟩,⟨(R u124 Z3028 124),(R Z6824 u24 24),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4434,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),Z5212,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,Z5980,Z2382,Z2382⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7057,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,(R Z7339 u24 24),(R u1 Z91 1)⟩,⟨Z1125,Z4691,Z1125,Z1125⟩,⟨(R u40 Z1824 40),(R Z5487 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2605 113),(R Z6402 u24 24),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z354,Z3875,(R (R Z7636 u24 24) u108 108),Z354⟩,⟨Z1327,(R Z4833 u72 72),Z1327,Z1327⟩,⟨(R u40 Z2039 40),(R Z5627 u103 103),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2839 u103 103),(R Z6634 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4172,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u84 Z1450 84),Z5103,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u12 Z2249 12),Z5777,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3080 124),(R Z6866 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z926,Z4494,Z926,Z926⟩,⟨(R u93 Z1592 93),Z5248,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2424 109),(R Z6054 u24 24),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3352,(R Z7108 u24 24),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3689,(R Z7489 u24 24),(R u65 Z226 65)⟩,⟨Z1148,(R Z4761 u72 72),Z1148,Z1148⟩,⟨Z1848,Z5530,Z1848,Z1848⟩,⟨Z2681,(R Z6454 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u12 Z460 12),(R Z3982 u72 72),(R Z7680 u24 24),(R u12 Z460 12)⟩,⟨Z1355,(R Z4853 u72 72),Z1355,Z1355⟩,⟨(R u109 Z2121 109),Z5670,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2942,Z6696,Z2942,Z2942⟩⟩,⟨⟨(R Z695 u16 16),Z4236,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1489 93),Z5138,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5810,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6946,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z988 u67 67),Z4534,(R Z988 u67 67),(R Z988 u67 67)⟩,⟨(R u80 Z1649 80),(R Z5277 u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2509 113),Z6180,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3433,(R Z7181 u108 108),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,Z7245,(R u65 Z30 65)⟩,⟨(R u84 Z1035 84),(R Z4590 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1751,(R Z5423 u103 103),Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6250,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z283,Z3763,Z7516,Z283⟩,⟨Z1192,(R Z4801 u72 72),Z1192,Z1192⟩,⟨(R u40 Z1939 40),(R Z5565 u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2777,Z6512,Z2777,Z2777⟩⟩,⟨⟨Z512,(R Z4026 u72 72),(R Z7749 u108 108),Z512⟩,⟨Z1385,(R (R Z4882 u72 72) u103 103),Z1385,Z1385⟩,⟨(R Z2183 u108 108),Z5716,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,Z6770,Z2999,Z2999⟩⟩,⟨⟨(R u80 Z807 80),Z4378,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1510 29),(R Z5171 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2338 45),Z5886,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 Z3246 128),(R Z7016 u108 108),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3574,Z7315,(R u65 Z63 65)⟩,⟨(R u93 Z1088 93),(R Z4643 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1799,Z5464,Z1799,Z1799⟩,⟨(R u49 Z2577 49),Z6360,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z310,Z3843,(R Z7547 u108 108),Z310⟩,⟨(R u93 Z1281 93),(R Z4819 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u40 Z1984 40),Z5606,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u56 Z2796 56),Z6564,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u12 Z567 12),Z4147,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1413,Z5067,Z1413,Z1413⟩,⟨Z2230,Z5754,Z2230,Z2230⟩,⟨(R u124 Z3032 124),Z6833,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4450,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5221,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2386 45),Z5992,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3319,Z7082,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,(R Z7346 u108 108),(R u1 Z101 1)⟩,⟨Z1134,Z4708,Z1134,Z1134⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6416,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3879,(R (R Z7645 u24 24) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1336,(R Z4839 u72 72),Z1336,Z1336⟩,⟨(R u56 (R u40 Z2046 40) 56),Z5636,(R u56 (R u40 Z2046 40) 56),(R u56 (R u40 Z2046 40) 56)⟩,⟨(R u56 (R u40 Z2852 40) 56),(R Z6648 u108 108),(R u56 (R u40 Z2852 40) 56),(R u56 (R u40 Z2852 40) 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4198,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1468 29),Z5113,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u12 Z2260 12),Z5788,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3087 124),Z6887,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z936,Z4511,Z936,Z936⟩,⟨Z1606,Z5257,Z1606,Z1606⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6080,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3373,(R Z7114 u24 24),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3715,(R Z7494 u108 108),(R u65 Z239 65)⟩,⟨Z1167,(R Z4767 u72 72),Z1167,Z1167⟩,⟨(R (R Z1866 u104 104) u108 108),Z5537,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u113 Z2714 113),(R (R Z6466 u24 24) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u12 Z475 12),(R Z3998 u72 72),(R Z7690 u108 108),(R u12 Z475 12)⟩,⟨Z1359,(R Z4859 u72 72),Z1359,Z1359⟩,⟨Z2136,Z5675,Z2136,Z2136⟩,⟨Z2965,Z6737,Z2965,Z2965⟩⟩,⟨⟨(R u80 Z710 80),Z4318,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1493 93),Z5143,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z5822 u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z6950,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4550,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5284,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6187 u24 24),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3454,(R Z7203 u24 24),Z3454,Z3454⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34267 ok34267)
