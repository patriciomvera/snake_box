import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s22444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10939449408) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 918828888426643500) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926090784102505085681668) (lf 9127198728) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1958125)) (node (node (lf 9740205152082650513412) (lf 83568118726680) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15772016811) (lf 100061330014262) (lf 15772016811) (lf 15772016811)) (node (lf 59928551661581) (lf 108862791794726) (lf 59928551661581) (lf 59928551661581)) (lf 3375389)) (node (node (lf 1147016) (lf 85767678853148) (lf 1147016) (lf 1147016)) (node (lf 31339638464533) (lf 90170356359204) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 1044936275599491120) (lf 1810643) (lf 1810643)) (lf 3375445)) (node (node (lf 1261038683667218452) (lf 954849990743326750) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 516157) (lf 1269840) (lf 516157) (lf 516157)) (lf 16443547845) (lf 774706001822973982))) (node (node (node (lf 1335443) (lf 112158508154915) (lf 1335443) (lf 1335443)) (node (lf 127005875298439) (lf 819750793988456494) (lf 127005875298439) (lf 127005875298439)) (node (lf 1630279) (lf 9002893888271801679880) (lf 1630279) (lf 1630279)) (lf 134705544077493)) (node (node (lf 7379454317793297612932) (lf 83569326866456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130303739076749) (lf 918844280247222336) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 127555697705016) (lf 61028197523471) (lf 61028197523471)) (lf 3326245)) (node (node (lf 46732801187861) (lf 6346436652957855711262) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 85221546786828) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510338079) (lf 118760544010310) (lf 6510338079) (lf 6510338079)) (lf 3440993)) (node (node (lf 972878684850667656) (lf 810740298346299432) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1466539) (lf 1044925283906158628) (lf 1466539) (lf 1466539)) (lf 16040911047) (lf 107213658636328))) (node (node (node (lf 13221568645) (lf 1597564) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241161) (lf 11677581358) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874311) (lf 6125057700878335901710) (lf 57729796874311) (lf 57729796874311)) (lf 1711436586065690684)) (node (node (lf 10537246859) (lf 711654511353249820) (lf 10537246859) (lf 10537246859)) (node (lf 91276186993368266130636814) (lf 704576) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327135158293) (lf 15571026024) (lf 64327135158293) (lf 64327135158293)) (lf 3195187)) (node (node (lf 117110136348821) (lf 7527055295275178770462) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 1062934733740933134) (lf 135801968418983) (lf 135801968418983)) (lf 1892581) (lf 3285391)) (node (node (lf 990895282651873428) (lf 92365419888680) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12685058205) (lf 108862053597232) (lf 12685058205) (lf 12685058205)) (lf 15638241449) (lf 11543085091))) (node (node (node (lf 4764917767) (lf 774702704026288152) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402121) (lf 98964368523316) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107668906121) (lf 9002749780780306956310) (lf 128107668906121) (lf 128107668906121)) (lf 3547567)) (node (node (lf 25840603750411) (lf 7527055294175667142684) (lf 25840603750411) (lf 25840603750411)) (node (lf 1369129474381414440) (lf 112158508318796) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 9003002017000365523092) (lf 1044925280483147812) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293509)) (node (node (lf 100615985504407) (lf 918821190502973470) (lf 100615985504407) (lf 100615985504407)) (node (lf 35737953558553) (lf 891797948437413910) (lf 35737953558553) (lf 35737953558553)) (lf 7852597349) (lf 3383707)) (node (node (lf 1351843) (lf 810742499248603180) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 1044943975603830854) (lf 35738356228145) (lf 35738356228145)) (lf 15906726093) (lf 819754099167117364)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1597504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 94564443078700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747322053) (lf 9127460872) (lf 117111747322053) (lf 117111747322053)) (lf 16577896691)) (node (node (lf 10268778631) (lf 83571205734424) (lf 10268778631) (lf 10268778631)) (node (lf 59926403964941) (lf 109963377180726) (lf 59926403964941) (lf 59926403964941)) (node (lf 130306960629957) (lf 12348489776) (lf 130306960629957) (lf 130306960629957)) (lf 3490077)) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 93091568025198314593337364) (lf 738675560167014408) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1827019) (lf 882806687403638840) (lf 1827019) (lf 1827019)) (lf 3408215)) (node (node (lf 119307280507029) (lf 10603986974) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 15570526312) (lf 516139) (lf 516139)) (lf 7449944167) (lf 918821190502998046))) (node (node (node (lf 1409359877) (lf 639043) (lf 1409359877) (lf 1409359877)) (node (lf 8486322021408760414342) (lf 100067235512366) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 56630687883271) (lf 1098953083654373384) (lf 56630687883271) (lf 56630687883271)) (lf 1103514964915290292)) (node (node (lf 13624254603) (lf 10201563160) (lf 13624254603) (lf 13624254603)) (node (lf 1062944631225090188) (lf 112155958018112) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 108864805060676) (lf 53331750412365) (lf 53331750412365)) (lf 3260711)) (node (node (lf 117108257235091) (lf 7379454321087469649950) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772698647) (lf 85221547048972) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826975) (lf 127557845188688) (lf 1826975) (lf 1826975)) (lf 3162467)) (node (node (lf 253979) (lf 100066832859176) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 91269867372582) (lf 1548349) (lf 1548349)) (lf 15503777959) (lf 783720904101576748))) (node (node (node (lf 11074183301) (lf 85772107743256) (lf 11074183301) (lf 11074183301)) (node (lf 31338833158153) (lf 11677646894) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120437257) (lf 6051207677487115059220) (lf 44535120437257) (lf 44535120437257)) (lf 135255903944894)) (node (node (lf 112710479093899) (lf 92369446043676) (lf 112710479093899) (lf 112710479093899)) (node (lf 131404458746023) (lf 1015872) (lf 131404458746023) (lf 131404458746023)) (node (lf 1531287650685304852) (lf 135255768875116) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3359035)) (node (node (lf 7822230220957885309074) (lf 95668115193886) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 738675560972320788) (lf 135801968320663) (lf 135801968320663)) (lf 1925351) (lf 3195253)) (node (node (lf 10551960965571011592206) (lf 11275305000) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592311) (lf 129752774836272) (lf 4362592311) (lf 4362592311)) (lf 7449976939) (lf 94566322036780))) (node (node (node (lf 10134560903) (lf 94568200896536) (lf 10134560903) (lf 10134560903)) (node (lf 128105521160329) (lf 112162266251316) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044953874296242312) (lf 101166076067876) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 3227913)) (node (node (lf 10671480971) (lf 783712105391308828) (lf 10671480971) (lf 10671480971)) (node (lf 12282405043) (lf 8322203726) (lf 12282405043) (lf 12282405043)) (node (lf 12617996332616565440534) (lf 8560118002699601379364) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3227975)) (node (node (lf 6715326495144419672198) (lf 86867861569566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339638497305) (lf 11006861348) (lf 31339638497305) (lf 31339638497305)) (lf 7315693637) (lf 89620398735384)) (node (node (lf 1351717) (lf 819749696624312364) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 127553751547984) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 15906480301) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 109964249645128) (lf 1335429) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 116559775957036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 738665108900970504) (lf 125908377247941) (lf 125908377247941)) (lf 16577880243)) (node (node (lf 10268778629) (lf 918817892639277080) (lf 10268778629) (lf 10268778629)) (node (lf 59926403915789) (lf 100061330128950) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062962225558880396) (lf 1769520) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3440927)) (node (node (lf 29139004465171) (lf 85767678967836) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 85221278613512) (lf 101716973625493) (lf 101716973625493)) (node (lf 1663131) (lf 118759604486200) (lf 1663131) (lf 1663131)) (lf 3391835)) (node (node (lf 101715094446217) (lf 774711500119310376) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 16509747227) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7449927751) (lf 13087522846))) (node (node (node (lf 2483134469) (lf 14228676692) (lf 2483134469) (lf 2483134469)) (node (lf 31338833174565) (lf 11677466670) (lf 31338833174565) (lf 31338833174565)) (node (lf 109964519030918) (lf 9395634188) (lf 109964519030918) (lf 109964519030918)) (lf 16577880247)) (node (node (lf 1155085) (lf 6715326497336932417564) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 6443089984) (lf 26941189349415) (lf 26941189349415)) (node (lf 5839167571) (lf 13288210502) (lf 5839167571) (lf 5839167571)) (lf 3506477)) (node (node (lf 86321931657349) (lf 6420241643651337650206) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407757334) (lf 10403037198) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 193520556818512) (lf 3228009)) (node (node (lf 1269899) (lf 7527172394363048755240) (lf 1269899) (lf 1269899)) (node (lf 8389140541) (lf 118758397141030) (lf 8389140541) (lf 8389140541)) (lf 13282128667113555558440) (lf 900814494413422636))) (node (node (node (lf 1006706695) (lf 711652310450946072) (lf 1006706695) (lf 1006706695)) (node (lf 57728186064937) (lf 11677958190) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595147973) (lf 14496727060) (lf 128106595147973) (lf 128106595147973)) (lf 3219847)) (node (node (lf 11611119757) (lf 7379472334386467536924) (lf 11611119757) (lf 11611119757)) (node (lf 1071952929991475342) (lf 13422788680) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771141) (lf 6789149506826970382372) (lf 134704738771141) (lf 134704738771141)) (lf 3375425)) (node (node (lf 30238650343447) (lf 7527082316872943042590) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 891797948303196180) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1990891) (lf 3219847)) (node (node (lf 855771350710796430) (lf 783720898934194220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228309023) (lf 1044936279022436408) (lf 4228309023) (lf 4228309023)) (lf 16040943819) (lf 900827139535339566))) (node (node (node (lf 11208351879) (lf 810731501045317656) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962468488) (lf 116560312827956) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13758980235) (lf 14496858148) (lf 13758980235) (lf 13758980235)) (lf 3244301)) (node (node (lf 11745353871) (lf 810733701276532764) (lf 11745353871) (lf 11745353871)) (node (lf 16308953267) (lf 116556554747988) (lf 16308953267) (lf 16308953267)) (node (lf 119311240331416) (lf 1044953871812460580) (lf 119311240331416) (lf 119311240331416)) (lf 3457357)) (node (node (lf 819742003801809030) (lf 7822338308443889827870) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 101717107974297) (lf 1007664) (lf 101717107974297) (lf 101717107974297)) (lf 6778560549) (lf 89620399226904)) (node (node (lf 88255274414891845003001860) (lf 94563771875372) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 581699) (lf 1062977065811017832) (lf 581699) (lf 581699)) (lf 1958123) (lf 100066497396790)))) (node (node (node (node (lf 1335431) (lf 954875276826345539) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 94566322274348) (lf 127005338443943) (lf 127005338443943)) (node (lf 7822338331541218279556) (lf 1044909887320358920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727329415221)) (node (node (lf 11342651529) (lf 83571205849112) (lf 11342651529) (lf 11342651529)) (node (lf 130303739125925) (lf 12214517814) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806791) (lf 16375513136) (lf 61028331806791) (lf 61028331806791)) (lf 3195173)) (node (node (lf 46731190542357) (lf 10469687324) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857885867424759972) (lf 10403020812) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832738461) (lf 118760409792580) (lf 14832738461) (lf 14832738461)) (lf 3539291)) (node (node (lf 828746454143238280) (lf 7527055300772736909352) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 90170355744804) (lf 1548443) (lf 1548443)) (lf 16040927463) (lf 783718705078321192))) (node (node (node (lf 4630814725) (lf 1597536) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 918829987938271278) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 118756651696140) (lf 1646665) (lf 1646665)) (lf 1007731)) (node (node (lf 42333143932933) (lf 711654508266242076) (lf 42333143932933) (lf 42333143932933)) (node (lf 26941189316623) (lf 116554675683392) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 1769552) (lf 16309182611) (lf 16309182611)) (lf 3506479)) (node (node (lf 117108257235077) (lf 774706003098042398) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 882790748645785614) (lf 101717107859607) (lf 101717107859607)) (lf 876647) (lf 3195245)) (node (node (lf 1279055281468424204) (lf 918826691282436136) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 4094009373) (lf 1098969578946330662) (lf 4094009373) (lf 4094009373)) (lf 15638257865) (lf 94568939372588))) (node (node (node (lf 1543626759) (lf 92369177608216) (lf 1543626759) (lf 1543626759)) (node (lf 92919941079177) (lf 100067638165556) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 14496743446) (lf 128106595147913) (lf 128106595147913)) (lf 3350935)) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622125) (lf 116561923440716) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 9002758795676143108132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3522881)) (node (node (lf 47832447049751) (lf 819741997895434270) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558581) (lf 738675561106538518) (lf 35737953558581) (lf 35737953558581)) (lf 1990819) (lf 3441021)) (node (node (lf 303139) (lf 810742495222071340) (lf 303139) (lf 303139)) (node (lf 1564855) (lf 1044942876092203076) (lf 1564855) (lf 1564855)) (lf 68726792478797) (lf 107214061289518))) (node (node (node (lf 13356032135) (lf 819738701508034584) (lf 13356032135) (lf 13356032135)) (node (lf 11745468587) (lf 12080611380) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710733) (lf 134151425392676) (lf 59928551710733) (lf 59928551710733)) (lf 3195157)) (node (node (lf 9530605704) (lf 819740899860201500) (lf 9530605704) (lf 9530605704)) (node (lf 31339638579221) (lf 786518) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311240331416) (lf 1098969576328527910) (lf 119311240331416) (lf 119311240331416)) (lf 3457359)) (node (node (lf 31337759301653) (lf 86867190595614) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717040857256) (lf 13154345028) (lf 101717040857256) (lf 101717040857256)) (lf 15638241445) (lf 89620667170844)) (node (node (lf 125906229469349) (lf 7527172396562072010796) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 1071986464089030764) (lf 1630403) (lf 1630403)) (lf 1958063) (lf 109962102112320))))) (node (node (node (node (node (lf 90117) (lf 6442999872) (lf 90117) (lf 90117)) (node (lf 8412526040113757855906) (lf 112161729380396) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681079912863791333380) (lf 101164197019656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958121)) (node (node (lf 79791760605869319544422404) (lf 83568655597592) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633859947400709554314) (lf 100062001102902) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124497688531386380) (lf 11140726822) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 3391773)) (node (node (lf 1543675923) (lf 10469507100) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864357) (lf 129752774959212) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 1071957873766367280) (lf 1810635) (lf 1810635)) (lf 3391829)) (node (node (lf 1261038683667218440) (lf 86867861749790) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 499739) (lf 1769499) (lf 499739) (lf 499739)) (lf 16443547813) (lf 878296495940796446))) (node (node (node (lf 7158066364012550996100) (lf 112158508154947) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6715398561535624495238) (lf 7822239238048180518958) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 972886380290555912) (lf 47834058006599) (lf 47834058006599)) (lf 134706416615636)) (node (node (lf 1006739467) (lf 10201251864) (lf 1006739467) (lf 1006739467)) (node (lf 130304812884109) (lf 109956397858880) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 129754720993336) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3162407)) (node (node (lf 83418980840614172431630340) (lf 6420223629252828135454) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1499191) (lf 828747552983023628) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 1098987168514834502) (lf 6376054863) (lf 6376054863)) (lf 3490145)) (node (node (lf 972878684850651272) (lf 98967321215016) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1466523) (lf 1062939682415673380) (lf 1466523) (lf 1466523)) (lf 16040911015) (lf 11275624488))) (node (node (node (lf 10000375941) (lf 6715317487938654404632) (lf 10000375941) (lf 10000375941)) (node (lf 31339370061861) (lf 954858784286212142) (lf 31339370061861) (lf 31339370061861)) (node (lf 44535120453641) (lf 6789140487533087719438) (lf 44535120453641) (lf 44535120453641)) (lf 2023663)) (node (node (lf 11610988683) (lf 6641584557038233780252) (lf 11610988683) (lf 11610988683)) (node (lf 131403384971431) (lf 8322203712) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135043605) (lf 16376332404) (lf 64327135043605) (lf 64327135043605)) (lf 3424565)) (node (node (lf 117110136283269) (lf 783713201815928862) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 1071941932995690510) (lf 135801968418967) (lf 135801968418967)) (lf 1990885) (lf 3309935)) (node (node (lf 990895282651873420) (lf 11274993704) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12684992669) (lf 10402529328) (lf 12684992669) (lf 12684992669)) (lf 128108474212521) (lf 11544059948))) (node (node (node (lf 4765048839) (lf 7822194189957278826520) (lf 4765048839) (lf 4765048839)) (node (lf 101716168319113) (lf 900818886755680308) (lf 101716168319113) (lf 101716168319113)) (node (lf 972888033719779464) (lf 1098997066401480726) (lf 972888033719779464) (lf 972888033719779464)) (lf 3358983)) (node (node (lf 25840603750407) (lf 783712102304301084) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466419) (lf 13691224140) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1098968476816900132) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3342661)) (node (node (lf 100615582834823) (lf 86866653610014) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772715033) (lf 85222218137622) (lf 31339772715033) (lf 31339772715033)) (lf 7047258181) (lf 810737553325326360)) (node (node (lf 1368227) (lf 819749694476828716) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1062958374113345606) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906726061) (lf 98966985769012)))) (node (node (node (node (lf 1106053) (lf 10939760704) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 11543363628) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 14496628744) (lf 125907840344261) (lf 125907840344261)) (lf 16443662547)) (node (node (lf 11342520455) (lf 900803493592891416) (lf 11342520455) (lf 11342520455)) (node (lf 26941055082509) (lf 918834385984782390) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 13153894448) (lf 130305886822541) (lf 130305886822541)) (lf 3522845)) (node (node (lf 7748434236364146507923) (lf 900805695703154716) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 747682759421771784) (lf 101716973740197) (lf 101716973740197)) (node (lf 1826971) (lf 972885284000137272) (lf 1826971) (lf 1826971)) (lf 3424599)) (node (node (lf 101715094462601) (lf 86869740879902) (lf 101715094462601) (lf 101715094462601)) (node (lf 516123) (lf 15838961772) (lf 516123) (lf 516123)) (lf 7986815079) (lf 954849988058832926))) (node (node (node (lf 2483101701) (lf 1597518) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 954858784151830574) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217785703672605851654) (lf 1044953869933412360) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1103514964915290292)) (node (node (lf 11476787339) (lf 6198817663272125448220) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 112156629106752) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 13153992772) (lf 53331750412361) (lf 53331750412361)) (lf 3309863)) (node (node (lf 99516339626131) (lf 756691605259616286) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424767508519) (lf 1044920335097200652) (lf 65424767508519) (lf 65424767508519)) (node (lf 193520556818512) (lf 129756868477008) (lf 193520556818512) (lf 193520556818512)) (lf 3309923)) (node (node (lf 1286299) (lf 92365419708456) (lf 1286299) (lf 1286299)) (node (lf 4362575925) (lf 882796796832153638) (lf 4362575925) (lf 4362575925)) (lf 1908841) (lf 878297596391964716))) (node (node (node (lf 13221666949) (lf 6346391613663047041048) (lf 13221666949) (lf 13221666949)) (node (lf 57728185999397) (lf 95665833820206) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 90169885884436) (lf 57729259970569) (lf 57729259970569)) (lf 3162371)) (node (node (lf 10537246853) (lf 6420241642551826022428) (lf 10537246853) (lf 10537246853)) (node (lf 131403384938639) (lf 13422411848) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311307530437) (lf 135255903092846) (lf 119311307530437) (lf 119311307530437)) (lf 3391803)) (node (node (lf 7822230218758660702340) (lf 783713204902936606) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 747682760227078164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990887) (lf 3252619)) (node (node (lf 10551960982613777399830) (lf 6641611587432091074604) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592303) (lf 130852286480432) (lf 4362592303) (lf 4362592303)) (lf 16040960235) (lf 819750800632234030))) (node (node (node (lf 11208302727) (lf 774702707113295896) (lf 11208302727) (lf 11208302727)) (node (lf 828755251310133384) (lf 98961818501172) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5302231115) (lf 107763145932836) (lf 5302231115) (lf 5302231115)) (lf 3293449)) (node (node (lf 11745222795) (lf 810733699129049116) (lf 11745222795) (lf 11745222795)) (node (lf 12148170899) (lf 786510) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248672278) (lf 7305793448880598712356) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3293511)) (node (node (lf 711652314142883974) (lf 10603724830) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 35737953443865) (lf 11141341222) (lf 35737953443865) (lf 35737953443865)) (lf 7315693605) (lf 10200834072)) (node (node (lf 29140078370853) (lf 100067101294636) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441187619047669808) (lf 129752774836304) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1067481769849749676) (lf 13087703092)))) (node (node (node (node (lf 1597573) (lf 13423108168) (lf 1597573) (lf 1597573)) (node (lf 88859811120682653817520134) (lf 94564443144236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 9002749773083725561864) (lf 117111747289221) (lf 117111747289221)) (lf 1108019665060905138)) (node (node (lf 11342520453) (lf 112160387203096) (lf 11342520453) (lf 11342520453)) (node (lf 90673421238059478307651596) (lf 12214452278) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 15570108464) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3473695)) (node (node (lf 46731190509587) (lf 10469621788) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702591025317) (lf 1062934733338279944) (lf 134702591025317) (lf 134702591025317)) (node (lf 999920077649821850) (lf 1062968271664152632) (lf 999920077649821850) (lf 999920077649821850)) (lf 3440987)) (node (node (lf 119307280490633) (lf 774711501327269928) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 16510050422) (lf 1564861) (lf 1564861)) (lf 7449927719) (lf 86869740642334))) (node (node (node (lf 4630618117) (lf 116556554731587) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 95665833639982) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035937878814244998) (lf 129751768203276) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 16577781943)) (node (node (lf 24740957888523) (lf 711654507326717980) (lf 24740957888523) (lf 24740957888523)) (node (lf 26941189349391) (lf 639040) (lf 26941189349391) (lf 26941189349391)) (node (lf 7718232147) (lf 14497136710) (lf 7718232147) (lf 7718232147)) (lf 3408175)) (node (node (lf 99516339658901) (lf 6641602572536254922782) (lf 99516339658901) (lf 99516339658901)) (node (lf 101717107957927) (lf 738675560569667598) (lf 101717107957927) (lf 101717107957927)) (lf 23623114832) (lf 3309929)) (node (node (lf 1286173) (lf 900812289685913640) (lf 1286173) (lf 1286173)) (node (lf 4094074925) (lf 1044926383417786406) (lf 4094074925) (lf 4094074925)) (lf 13282128667113555558440) (lf 900827139401121836))) (node (node (node (lf 1543577607) (lf 86871619387416) (lf 1543577607) (lf 1543577607)) (node (lf 57727649128457) (lf 819754092523339828) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 135249863294996) (lf 110514274869385) (lf 110514274869385)) (lf 3227907)) (node (node (lf 13758603405) (lf 7527046286976412385308) (lf 13758603405) (lf 13758603405)) (node (lf 1071961176664260750) (lf 954875276826361932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311307415701) (lf 7305658340891777351716) (lf 119311307415701) (lf 119311307415701)) (lf 3408193)) (node (node (lf 47830836387863) (lf 7822230222052832739358) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651826838) (lf 85222083919892) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1925315) (lf 3375485)) (node (node (lf 999886538786652302) (lf 783720899605282860) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228243487) (lf 1071957876786708536) (lf 4228243487) (lf 4228243487)) (lf 16040943787) (lf 918829992434565166))) (node (node (node (lf 13355835527) (lf 810731502253277208) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962452104) (lf 12080300084) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1053954476615417994) (lf 127554355527716) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 3211535)) (node (node (lf 783713206178758790) (lf 98966515908636) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16308920467) (lf 14227865684) (lf 16308920467) (lf 16308920467)) (node (lf 14564360344) (lf 828753594659766310) (lf 14564360344) (lf 14564360344)) (lf 3490125)) (node (node (lf 819742003734659206) (lf 918821191174160414) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107875993) (lf 12349300792) (lf 101717107875993) (lf 101717107875993)) (lf 15906709733) (lf 783715955829489692)) (node (node (lf 99517413531813) (lf 94564442964012) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 1071984265065775208) (lf 614467) (lf 614467)) (lf 16040943791) (lf 12215148598)))) (node (node (node (node (lf 1597575) (lf 112156629106755) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 11543740460) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412634141899923931268) (lf 1098953083654111240) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 68727329169461)) (node (node (lf 13490135177) (lf 954846690329395224) (lf 13490135177) (lf 13490135177)) (node (lf 130303739125901) (lf 12214599734) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523106831) (lf 16509747248) (lf 44535523106831) (lf 44535523106831)) (lf 3227941)) (node (node (lf 46732801155093) (lf 85770229170204) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759956) (lf 9396248588) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510263619740) (lf 1098986069003206724) (lf 121510263619740) (lf 121510263619740)) (lf 3318163)) (node (node (lf 972861642219094152) (lf 783718699374067752) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 828752501791981604) (lf 1564851) (lf 1564851)) (lf 16577798375) (lf 878297596123529256))) (node (node (node (lf 9463472261) (lf 8322285635) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 112161863598126) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120453701) (lf 1062968268711362572) (lf 44535120453701) (lf 44535120453701)) (lf 1007723)) (node (node (lf 42334217805837) (lf 7822131141761518780444) (lf 42334217805837) (lf 42334217805837)) (node (lf 61026184060967) (lf 14227767360) (lf 61026184060967) (lf 61026184060967)) (node (lf 1089987672217763986) (lf 15570108496) (lf 1089987672217763986) (lf 1089987672217763986)) (lf 3178801)) (node (node (lf 117110136316053) (lf 774706003769131038) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 891797947900542990) (lf 135802102669479) (lf 135802102669479)) (lf 843811) (lf 3244397)) (node (node (lf 10478020865789331144716) (lf 92365419823144) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8389107757) (lf 1107976778201088038) (lf 8389107757) (lf 8389107757)) (lf 15638257833) (lf 107213927071788))) (node (node (node (lf 2617368583) (lf 756688308603781144) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402149) (lf 98961818386484) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906181) (lf 135249997512726) (lf 128107668906181) (lf 128107668906181)) (lf 3449251)) (node (node (lf 112711552966797) (lf 774704906136551452) (lf 112711552966797) (lf 112711552966797)) (node (lf 35737416622121) (lf 112156629188684) (lf 35737416622121) (lf 35737416622121)) (node (lf 8117540287063797563540) (lf 828752495148138532) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3547567)) (node (node (lf 87421443301523) (lf 819741999371829278) (lf 87421443301523) (lf 87421443301523)) (node (lf 31339772813353) (lf 747682760361295894) (lf 31339772813353) (lf 31339772813353)) (lf 8929278100447367282850) (lf 3473789)) (node (node (lf 319523) (lf 810742496161595436) (lf 319523) (lf 319523)) (node (lf 12819226783) (lf 1062957274601717828) (lf 12819226783) (lf 12819226783)) (lf 68726792429645) (lf 95663954616366))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 918834384642506806) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 135250937036836) (lf 59928820162629) (lf 59928820162629)) (lf 3277077)) (node (node (lf 9530605704) (lf 100066027552796) (lf 9530605704) (lf 9530605704)) (node (lf 64325255864371) (lf 8322285654) (lf 64325255864371) (lf 64325255864371)) (node (lf 778323) (lf 8560118003799113007142) (lf 778323) (lf 778323)) (lf 3178833)) (node (node (lf 31337759301641) (lf 10603839518) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717040857240) (lf 13288128539) (lf 101717040857240) (lf 101717040857240)) (lf 16443613413) (lf 10940022812)) (node (node (lf 125905424130181) (lf 900814488709169196) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 1099009161364930670) (lf 1663171) (lf 1663171)) (lf 16040943791) (lf 5235015715))))) (node (node (node (node (node (lf 90119) (lf 1335360) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 954857684640317484) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115941660810297348) (lf 107761266884616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941737)) (node (node (lf 9740205152083657170950) (lf 83569326686232) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1417261) (lf 12214337590) (lf 1417261) (lf 1417261)) (node (lf 12249124496039062568972) (lf 127554489745446) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 3440925)) (node (node (lf 10134659219) (lf 85770228989980) (lf 10134659219) (lf 10134659219)) (node (lf 64325255864341) (lf 698134917183275016) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810587) (lf 1098979471933243440) (lf 1810587) (lf 1810587)) (lf 3424597)) (node (node (lf 84122774184073) (lf 10603905054) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 1769627) (lf 1007677) (lf 1007677)) (lf 15369543845) (lf 810734798842003486))) (node (node (node (lf 1089541) (lf 13086933070) (lf 1089541) (lf 1089541)) (node (lf 8486322024707362447522) (lf 819750795464851502) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 56630687948871) (lf 9002902895471056437256) (lf 56630687948871) (lf 56630687948871)) (lf 134706416615604)) (node (node (lf 9597722763) (lf 83571205914648) (lf 9597722763) (lf 9597722763)) (node (lf 846771849111306380) (lf 13422362688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 134152767569976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3211559)) (node (node (lf 86321931657363) (lf 6715371534432717832222) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 882790748511567884) (lf 31339772796967) (lf 31339772796967)) (node (lf 6376054815) (lf 1044953874094161990) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 1269787) (lf 7379517376979811090472) (lf 1269787) (lf 1269787)) (node (lf 1400987) (lf 1071946881670430756) (lf 1400987) (lf 1400987)) (lf 16577781959) (lf 13087604776))) (node (node (node (lf 11074117765) (lf 702645109048705048) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 116559910174766) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259986953) (lf 7305649321597894688782) (lf 57729259986953) (lf 57729259986953)) (lf 1958111)) (node (node (lf 13758472331) (lf 756690503600504860) (lf 13758472331) (lf 13758472331)) (node (lf 131403384971407) (lf 786496) (lf 131403384971407) (lf 131403384971407)) (node (lf 1531287650685304900) (lf 16510550134) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3424567)) (node (node (lf 6641530511650192507012) (lf 7822203200455068467230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 698140415546802196) (lf 105015642742935) (lf 105015642742935)) (lf 1876163) (lf 3482023)) (node (node (lf 8117414155484147122316) (lf 11275075624) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 103915929829532) (lf 14496784432) (lf 103915929829532) (lf 103915929829532)) (lf 15638012073) (lf 13087637548))) (node (node (node (lf 79187223900077411688054791) (lf 774702704563159064) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 128105521160357) (lf 109963242962996) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044945627757707400) (lf 91270471270436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3178761)) (node (node (lf 43433863667727) (lf 783712102841171996) (lf 43433863667727) (lf 43433863667727)) (node (lf 3691421747) (lf 6443155534) (lf 3691421747) (lf 3691421747)) (node (lf 65426781003799) (lf 7231952429390097743908) (lf 65426781003799) (lf 65426781003799)) (lf 3162439)) (node (node (lf 100615985488019) (lf 954849988058808350) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 1044920335768289302) (lf 35737953542185) (lf 35737953542185)) (lf 7047258149) (lf 819744752580083736)) (node (node (lf 1400995) (lf 7822239236948668891180) (lf 1400995) (lf 1400995)) (node (lf 11806208975238779568176) (lf 1098987171132375110) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676941) (lf 918833285130903604)))) (node (node (node (node (lf 1138821) (lf 918844288233209928) (lf 1138821) (lf 1138821)) (node (lf 30239724216359) (lf 954857684774584364) (lf 30239724216359) (lf 30239724216359)) (node (lf 112713432342661) (lf 127552476479496) (lf 112713432342661) (lf 112713432342661)) (lf 16443662515)) (node (node (lf 13490004103) (lf 109961363914776) (lf 13490004103) (lf 13490004103)) (node (lf 59926672416805) (lf 112162400469046) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464516) (lf 13288128560) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 3359007)) (node (node (lf 1220629) (lf 918820091125661724) (lf 1220629) (lf 1220629)) (node (lf 134702322573477) (lf 85221278351368) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728715) (lf 8707746009480191049784) (lf 1728715) (lf 1728715)) (lf 3473751)) (node (node (lf 119307280507017) (lf 10604216350) (lf 119307280507017) (lf 119307280507017)) (node (lf 1007679) (lf 15838699628) (lf 1007679) (lf 1007679)) (lf 7047274567) (lf 86867861594142))) (node (node (node (lf 4630585349) (lf 8322138179) (lf 4630585349) (lf 4630585349)) (node (lf 1384489) (lf 95663283503150) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 1098997065461956616) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 134705476960436)) (node (node (lf 13624270987) (lf 6346391615862070296604) (lf 13624270987) (lf 13624270987)) (node (lf 1062952877763625100) (lf 13690830912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395977) (lf 127556503011396) (lf 53331750395977) (lf 53331750395977)) (lf 3326247)) (node (node (lf 117108525670547) (lf 92369580261406) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 1062934733606715404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 193520556818512) (lf 134154915053648) (lf 193520556818512) (lf 193520556818512)) (lf 3178857)) (node (node (lf 1302683) (lf 11274813480) (lf 1302683) (lf 1302683)) (node (lf 4362575917) (lf 891803996086911014) (lf 4362575917) (lf 4362575917)) (lf 1621353597059760200) (lf 810742501865848876))) (node (node (node (lf 13221798021) (lf 6641539518842936737816) (lf 13221798021) (lf 13221798021)) (node (lf 57727112224777) (lf 11677728814) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 91269397528596) (lf 57729796874249) (lf 57729796874249)) (lf 3187075)) (node (node (lf 11610988677) (lf 6641602571436743295004) (lf 11610988677) (lf 11610988677)) (node (lf 855780147877691534) (lf 109959484915784) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704738771155) (lf 135256305746036) (lf 134704738771155) (lf 134704738771155)) (lf 3506491)) (node (node (lf 7822230220957885309060) (lf 6715425577628246376478) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925158) (lf 85222083657748) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1892547) (lf 3449251)) (node (node (lf 10551960982613777399822) (lf 783720898397323308) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362592287) (lf 882806692436803640) (lf 4362592287) (lf 4362592287)) (lf 15906726091) (lf 95668450885678))) (node (node (node (lf 13355786375) (lf 783709903817916440) (lf 13355786375) (lf 13355786375)) (node (lf 1044936279962468516) (lf 12080234548) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7181295691) (lf 108862657576996) (lf 7181295691) (lf 7181295691)) (lf 3326217)) (node (node (lf 10671480967) (lf 7379508363183486566428) (lf 10671480967) (lf 10671480967)) (node (lf 16308936883) (lf 8322285646) (lf 16308936883) (lf 16308936883)) (node (lf 119311307448473) (lf 8560181053094384680996) (lf 119311307448473) (lf 119311307448473)) (lf 3342663)) (node (node (lf 819742003801809042) (lf 86869740617758) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 11511025036863824265240) (lf 393243) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 7852564549) (lf 10201096216)) (node (node (lf 88255274414894044227608610) (lf 94563235004460) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1441187618913452080) (lf 130852286480464) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 1957999) (lf 98966986260532)))) (node (node (node (node (lf 1138823) (lf 112155421147171) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 11543429164) (lf 100617059377319) (lf 100617059377319)) (node (lf 125907840311429) (lf 747672308155727880) (lf 125907840311429) (lf 125907840311429)) (lf 2007157)) (node (node (lf 13490004101) (lf 83568655712280) (lf 13490004101) (lf 13490004101)) (node (lf 90673421238057828838834188) (lf 954863182332723254) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 15838576688) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3490079)) (node (node (lf 15944596496389) (lf 954848889352650780) (lf 15944596496389) (lf 15944596496389)) (node (lf 134702322458773) (lf 698136016963354636) (lf 134702322458773) (lf 134702322458773)) (node (lf 14832804045) (lf 1098997068683182136) (lf 14832804045) (lf 14832804045)) (lf 3473755)) (node (node (lf 119309428007061) (lf 94569274638376) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 16509788278) (lf 1548467) (lf 1548467)) (lf 7986798663) (lf 774711505823563816))) (node (node (node (lf 2483200005) (lf 704579) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 109962840309806) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035937878814244998) (lf 135249326424076) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 135805928259766)) (node (node (lf 42333143932939) (lf 7379409283991684235292) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026184060971) (lf 8322138176) (lf 61026184060971) (lf 61026184060971)) (node (lf 16309199059) (lf 127556637229126) (lf 16309199059) (lf 16309199059)) (lf 3440943)) (node (node (lf 117108525703317) (lf 774706001621647390) (lf 117108525703317) (lf 117108525703317)) (node (lf 101717107957911) (lf 747682759824424974) (lf 101717107957911) (lf 101717107957911)) (lf 843877) (lf 3342697)) (node (node (lf 1279038238836817932) (lf 109962437656616) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4094074909) (lf 1062940781927301158) (lf 4094074909) (lf 4094074909)) (lf 1621353597059530792) (lf 918828892922937388))) (node (node (node (lf 2617319431) (lf 711652312329994264) (lf 2617319431) (lf 2617319431)) (node (lf 57728185999369) (lf 819754093462863924) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906183) (lf 1098997066267262996) (lf 128107668906183) (lf 128107668906183)) (lf 3260675)) (node (node (lf 13758734477) (lf 774704903049543708) (lf 13758734477) (lf 13758734477)) (node (lf 1071961176664227982) (lf 112156629123148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 134704738771093) (lf 8560036937906308562980) (lf 134704738771093) (lf 134704738771093)) (lf 3440961)) (node (node (lf 47832447000599) (lf 810734800117071902) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 1044920335634071572) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1925283) (lf 3391869)) (node (node (lf 999903581552459926) (lf 95669054717996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292335) (lf 891820488761327684) (lf 12819292335) (lf 12819292335)) (lf 1071986469458493610) (lf 918841538044854318))) (node (node (node (lf 11208417415) (lf 98966247473176) (lf 11208417415) (lf 11208417415)) (node (lf 1400875) (lf 12080382004) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 129753378816036) (lf 1679437) (lf 1679437)) (lf 3244303)) (node (node (lf 9597722761) (lf 810733703155580956) (lf 9597722761) (lf 9597722761)) (node (lf 8929043885775664726162) (lf 116556554829908) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311240331416) (lf 118758396264486) (lf 119311240331416) (lf 119311240331416)) (lf 3359055)) (node (node (lf 1253401) (lf 918821191845249054) (lf 1253401) (lf 1253401)) (node (lf 101716973658265) (lf 13153894427) (lf 101716973658265) (lf 101716973658265)) (lf 16443580645) (lf 878297595318222876)) (node (node (lf 95119098552453) (lf 11543248940) (lf 95119098552453) (lf 95119098552453)) (node (lf 680003) (lf 1099005862830047336) (lf 680003) (lf 680003)) (lf 1958119) (lf 13087719478)))) (node (node (node (node (lf 1204363) (lf 13691543628) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 810743594733699118) (lf 100617059360903) (lf 100617059360903)) (node (lf 8412670170696942895236) (lf 828737103596027912) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13724904574675183108148)) (node (node (lf 13490266249) (lf 116558433779736) (lf 13490266249) (lf 13490266249)) (node (lf 103915460010125) (lf 100063880413238) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 12348686392) (lf 61028331806735) (lf 61028331806735)) (lf 3260709)) (node (node (lf 29139004465157) (lf 10469769244) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002839869819446395028) (lf 738675560435449868) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338135) (lf 1062968272469459012) (lf 6510338135) (lf 6510338135)) (lf 3375457)) (node (node (lf 972878684850667668) (lf 783718700582027304) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564843) (lf 882795697320525860) (lf 1564843) (lf 1564843)) (lf 15638257863) (lf 918841537642201128))) (node (node (node (lf 10000343173) (lf 1335420) (lf 10000343173) (lf 10000343173)) (node (lf 31338833174537) (lf 918829989817319470) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 90169483231246) (lf 57729259987013) (lf 57729259987013)) (lf 14020088513050675347516)) (node (node (lf 9887797121270128132100) (lf 711654508803112988) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61026184060943) (lf 116556554731584) (lf 61026184060943) (lf 61026184060943)) (node (lf 1744981) (lf 15972810832) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 99516339626117) (lf 94568603549726) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 85221681266702) (lf 135802102669463) (lf 135802102669463)) (lf 942187) (lf 3309933)) (node (node (lf 846763051944411276) (lf 11274928168) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107741) (lf 101165472088112) (lf 8389107741) (lf 8389107741)) (lf 128108608430249) (lf 954857684640227372))) (node (node (node (lf 4764852231) (lf 6715389545532692463640) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335497) (lf 98962489475124) (lf 101716168335497) (lf 101716168335497)) (node (lf 119310502109321) (lf 6789140491931134230550) (lf 119310502109321) (lf 119310502109321)) (lf 3482023)) (node (node (lf 7527046286980775231620) (lf 783712101364776988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416605737) (lf 13690912844) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406036) (lf 891802890870849572) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195205)) (node (node (lf 100615582834835) (lf 819742000042917918) (lf 100615582834835) (lf 100615582834835)) (node (lf 31339772813337) (lf 85222217875478) (lf 31339772813337) (lf 31339772813337)) (lf 1876069) (lf 3506557)) (node (node (lf 352291) (lf 810742497369554988) (lf 352291) (lf 352291)) (node (lf 1564847) (lf 1071964473856475204) (lf 1564847) (lf 1564847)) (lf 68726792233005) (lf 11678277678))) (node (node (node (lf 9740061028098481635332) (lf 819738703387082776) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 15772000427) (lf 100060793143350) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 11140464678) (lf 44535388872717) (lf 44535388872717)) (lf 3408153)) (node (node (lf 1163404) (lf 85767141982236) (lf 1163404) (lf 1163404)) (node (lf 64324987412517) (lf 1015894) (lf 64324987412517) (lf 64324987412517)) (node (lf 12765696389844098957338) (lf 101160438923312) (lf 12765696389844098957338) (lf 12765696389844098957338)) (lf 3211601)) (node (node (lf 31337759285257) (lf 86869740732446) (lf 31337759285257) (lf 31337759285257)) (node (lf 101717040758936) (lf 13288824902) (lf 101717040758936) (lf 101717040758936)) (lf 15906676933) (lf 10469531676)) (node (node (lf 99517413499013) (lf 918828887218683948) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1108016360619688046) (lf 1728707) (lf 1728707)) (lf 16040911023) (lf 10939383872))))) (node (node (node (node (node (lf 155659) (lf 548928) (lf 155659) (lf 155659)) (node (lf 8412526037914533249156) (lf 94563771990060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 108860778528776) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15973843176)) (node (node (lf 9740205152083657170948) (lf 10201071640) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 59926672416811) (lf 100063880151094) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871749) (lf 135251071254566) (lf 130305886871749) (lf 130305886871749)) (lf 3473693)) (node (node (lf 12013723795) (lf 900805692616146972) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 10402988040) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827027) (lf 1099005860212703280) (lf 1827027) (lf 1827027)) (lf 3359063)) (node (node (lf 101715094462613) (lf 86869740797982) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 1769595) (lf 516147) (lf 516147)) (lf 1892455) (lf 89620801388574))) (node (node (node (lf 872488965) (lf 6443089987) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 819750796135940142) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 47834057990151) (lf 118756383260680) (lf 47834057990151) (lf 47834057990151)) (lf 134706416484532)) (node (node (lf 11476770955) (lf 10201333784) (lf 11476770955) (lf 11476770955)) (node (lf 1062952877763674276) (lf 112155421147200) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 135252279214136) (lf 44535523156041) (lf 44535523156041)) (lf 3227943)) (node (node (lf 99516071190675) (lf 756691603112132638) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772796951) (lf 891797947766325260) (lf 31339772796951) (lf 31339772796951)) (node (lf 6375989279) (lf 1098997069622706246) (lf 6375989279) (lf 6375989279)) (lf 3539297)) (node (node (lf 237595) (lf 819747497601056808) (lf 237595) (lf 237595)) (node (lf 855787295240175770) (lf 1098968479434702884) (lf 855787295240175770) (lf 855787295240175770)) (lf 16577781927) (lf 92369916493864))) (node (node (node (lf 13221601413) (lf 702645111196188696) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 95663954772014) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874309) (lf 8781388847497343172622) (lf 57729796874309) (lf 57729796874309)) (lf 16040845503)) (node (node (lf 95118293049483) (lf 756690505747988508) (lf 95118293049483) (lf 95118293049483)) (node (lf 105015105872015) (lf 8322285632) (lf 105015105872015) (lf 105015105872015)) (node (lf 1531270608053633044) (lf 135255500439656) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3211577)) (node (node (lf 7822122132367603810436) (lf 783713202352799774) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802505322663) (lf 9932333076) (lf 135802505322663) (lf 135802505322663)) (lf 1876131) (lf 3178869)) (node (node (lf 1302559) (lf 92367299018792) (lf 1302559) (lf 1302559)) (node (lf 1564735) (lf 127553751547952) (lf 1564735) (lf 1564735)) (lf 1049465172316979368) (lf 94566321848355))) (node (node (node (lf 9597689991) (lf 774702705234247704) (lf 9597689991) (lf 9597689991)) (node (lf 128104447385737) (lf 918833285265195060) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044953874296258696) (lf 11006246948) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 3211529)) (node (node (lf 9961593105863866925062) (lf 95667980976156) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 92487031301390908245950482) (lf 704590) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426780905495) (lf 7305739405685070168100) (lf 65426780905495) (lf 65426780905495)) (lf 3211591)) (node (node (lf 100615985488007) (lf 86867190480926) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 11007123492) (lf 35737953542169) (lf 35737953542169)) (lf 7852630117) (lf 83567178965016)) (node (node (lf 1466531) (lf 819749695953223724) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702584) (lf 1107994370387132486) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676909) (lf 98962489499700)))) (node (node (node (node (lf 1204357) (lf 109962102161480) (lf 1204357) (lf 1204357)) (node (lf 56628003266567) (lf 954857685445673004) (lf 56628003266567) (lf 56628003266567)) (node (lf 117111478853765) (lf 135249057988616) (lf 117111478853765) (lf 117111478853765)) (lf 16577880275)) (node (node (lf 92919001325703) (lf 918817892102406168) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416781) (lf 918834387863830582) (lf 59926672416781) (lf 59926672416781)) (node (lf 990904631520952460) (lf 655408) (lf 990904631520952460) (lf 990904631520952460)) (lf 3408159)) (node (node (lf 15944596496403) (lf 112160655638556) (lf 15944596496403) (lf 15944596496403)) (node (lf 103916265447589) (lf 882790748243132424) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728667) (lf 891813886658396216) (lf 1728667) (lf 1728667)) (lf 3359067)) (node (node (lf 119309428007063) (lf 6420241649148895789096) (lf 119309428007063) (lf 119309428007063)) (node (lf 417835) (lf 15973179502) (lf 417835) (lf 417835)) (lf 7047274535) (lf 10603749406))) (node (node (node (lf 1409392645) (lf 116554675683395) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 95663954591790) (lf 26940786663461) (lf 26940786663461)) (node (lf 126457260597442) (lf 90169349013516) (lf 126457260597442) (lf 126457260597442)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 6420178592157042720796) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1433647) (lf 5772001344) (lf 1433647) (lf 1433647)) (node (lf 1513254010252525640) (lf 135253084520516) (lf 1513254010252525640) (lf 1513254010252525640)) (lf 3457325)) (node (node (lf 117110136283283) (lf 756691607138664478) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104703966975552176150) (lf 1071941932861472780) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 23623114846) (lf 3211625)) (node (node (lf 1269907) (lf 92367298756648) (lf 1269907) (lf 1269907)) (node (lf 4362575901) (lf 91269867634726) (lf 4362575901) (lf 4362575901)) (lf 1621353597059760168) (lf 810742495423397932))) (node (node (node (lf 1105927) (lf 7526983234382605828120) (lf 1105927) (lf 1105927)) (node (lf 31339370061833) (lf 95665833902126) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502125765) (lf 9932505108) (lf 119310502125765) (lf 119310502125765)) (lf 3195139)) (node (node (lf 13758472325) (lf 774704902110019612) (lf 13758472325) (lf 13758472325)) (node (lf 1071961176664260774) (lf 13422559304) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 134705007239381) (lf 747687701318516772) (lf 134705007239381) (lf 134705007239381)) (lf 3350935)) (node (node (lf 1237015) (lf 810734798640676894) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 882790749048438804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892515) (lf 3187075)) (node (node (lf 122606218043535) (lf 7822203208151649861676) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309039) (lf 891813891691561016) (lf 4228309039) (lf 4228309039)) (lf 15906726059) (lf 900815593925050414))) (node (node (node (lf 10134610055) (lf 95667712540696) (lf 10134610055) (lf 10134610055)) (node (lf 1044928033423917192) (lf 954862083492184116) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15772262603) (lf 11006509092) (lf 15772262603) (lf 15772262603)) (lf 3195149)) (node (node (lf 11745222791) (lf 810733700068573212) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 1015886) (lf 12282388627) (lf 12282388627)) (node (lf 14564360392) (lf 8707755005684329529380) (lf 14564360392) (lf 14564360392)) (lf 3375437)) (node (node (lf 819738705199775878) (lf 109961766567966) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107974313) (lf 1269808) (lf 101717107974313) (lf 101717107974313)) (lf 7852564517) (lf 13087473688)) (node (node (lf 88255274378863047984037892) (lf 954857684640202796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 565315) (lf 127557845606504) (lf 565315) (lf 565315)) (lf 13503516619794991923246) (lf 100059853537315)))) (node (node (node (node (lf 1204359) (lf 112161125417036) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 11543511084) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412670172896167502018) (lf 9002758780282980319240) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 68727329415253)) (node (node (lf 92919001325701) (lf 10201186328) (lf 92919001325701) (lf 92919001325701)) (node (lf 95119232770189) (lf 100062001283126) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472097415308) (lf 15972810800) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 3178789)) (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 6936804533563976614036) (lf 698139315498287116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14832803997) (lf 9002902928456405270596) (lf 14832803997) (lf 14832803997)) (lf 3490139)) (node (node (lf 119309428007049) (lf 7379481348182792060968) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 747687708499165220) (lf 1548459) (lf 1548459)) (lf 6912794663) (lf 878296496611885096))) (node (node (node (lf 4630683653) (lf 786499) (lf 4630683653) (lf 4630683653)) (node (lf 31339370061863) (lf 7822338317239982850094) (lf 31339370061863) (lf 31339370061863)) (node (lf 126457193447558) (lf 972885281047347212) (lf 126457193447558) (lf 126457193447558)) (lf 1024123)) (node (node (lf 24740957888517) (lf 7526983236581629083676) (lf 24740957888517) (lf 24740957888517)) (node (lf 34637904994343) (lf 116554004594752) (lf 34637904994343) (lf 34637904994343)) (node (lf 14295916691) (lf 135253218738246) (lf 14295916691) (lf 14295916691)) (lf 3457327)) (node (node (lf 99516071190661) (lf 774706002561171486) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015777091751) (lf 85221681004558) (lf 105015777091751) (lf 105015777091751)) (lf 827427) (lf 3178861)) (node (node (lf 1279055281468424212) (lf 918826689403387944) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 8389107765) (lf 1071947981182058534) (lf 8389107765) (lf 8389107765)) (lf 1621353596925313064) (lf 918841537910636588))) (node (node (node (lf 4764803079) (lf 7527028270378879615000) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335525) (lf 819754094670823476) (lf 101716168335525) (lf 101716168335525)) (node (lf 119310502125705) (lf 101165136543766) (lf 119310502125705) (lf 119310502125705)) (lf 3293443)) (node (node (lf 95118293049477) (lf 774704903586414620) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941189365801) (lf 13690847308) (lf 26941189365801) (lf 26941189365801)) (node (lf 134704470204565) (lf 8781397866791225835556) (lf 134704470204565) (lf 134704470204565)) (lf 3506497)) (node (node (lf 47830836371475) (lf 98966650126366) (lf 47830836371475) (lf 47830836371475)) (node (lf 1515577) (lf 1071941933398343700) (lf 1515577) (lf 1515577)) (lf 1990851) (lf 3416479)) (node (node (lf 999903581552459918) (lf 783720901484331052) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819292319) (lf 107762542051396) (lf 12819292319) (lf 12819292319)) (lf 1941613) (lf 95668451000366))) (node (node (node (lf 13355901063) (lf 7527091320773662916632) (lf 13355901063) (lf 13355901063)) (node (lf 3154485291) (lf 98964368785460) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 130852890460196) (lf 42336231399437) (lf 42336231399437)) (lf 3178773)) (node (node (lf 9530605704) (lf 819740898383806492) (lf 9530605704) (lf 9530605704)) (node (lf 1482805) (lf 14228095060) (lf 1482805) (lf 1482805)) (node (lf 14564262040) (lf 1044926379994775590) (lf 14564262040) (lf 14564262040)) (lf 3408207)) (node (node (lf 13745439023113) (lf 112160789856286) (lf 13745439023113) (lf 13745439023113)) (node (lf 833265998702641304) (lf 13154607172) (lf 833265998702641304) (lf 833265998702641304)) (lf 15638241477) (lf 810733698323603484)) (node (node (lf 99517145063557) (lf 94566322012204) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 1108013062084804712) (lf 1614019) (lf 1614019)) (lf 16040911023) (lf 100063880175670)))) (node (node (node (node (lf 1335435) (lf 13691805772) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 98967723868206) (lf 127005875364007) (lf 127005875364007)) (node (lf 8412670172895966150788) (lf 8707691939896383438856) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 134706483601589)) (node (node (lf 110512261243017) (lf 954846692208443416) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884133) (lf 12214829110) (lf 130304812884133) (lf 130304812884133)) (node (lf 43435743043599) (lf 14497022008) (lf 43435743043599) (lf 43435743043599)) (lf 3309861)) (node (node (lf 46731190509573) (lf 10469998620) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857884217955877012) (lf 747682759690207244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338127) (lf 1098997069488488516) (lf 6510338127) (lf 6510338127)) (lf 3408225)) (node (node (lf 7969822186296669536392) (lf 95668786282536) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1564827) (lf 891802896575283236) (lf 1564827) (lf 1564827)) (lf 15638257831) (lf 92369916117032))) (node (node (node (lf 11074084997) (lf 1015875) (lf 11074084997) (lf 11074084997)) (node (lf 57728185999399) (lf 95663283617838) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 135249460641806) (lf 40136939708425) (lf 40136939708425)) (lf 1711436586065756220)) (node (node (lf 9887797121271134789636) (lf 86871887822876) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 61026049777679) (lf 6443155520) (lf 61026049777679) (lf 61026049777679)) (node (lf 64327135158341) (lf 16509747280) (lf 64327135158341) (lf 64327135158341)) (lf 3162419)) (node (node (lf 117108525670533) (lf 774706005648179230) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 1044920335231418382) (lf 100617327796375) (lf 100617327796375)) (lf 106994141370981130044981282) (lf 3244399)) (node (node (lf 990878240020267148) (lf 954855486422417448) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12685058221) (lf 107762541953072) (lf 12685058221) (lf 12685058221)) (lf 15638241481) (lf 94564442988588))) (node (node (node (lf 2617434119) (lf 774702703086764056) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160359) (lf 12080119860) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 7305649325995941199894) (lf 128106595131529) (lf 128106595131529)) (lf 3514795)) (node (node (lf 1171471) (lf 7379481341585722294300) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879528) (lf 13690994764) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 9002984002601856041108) (lf 118758262046756) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227973)) (node (node (lf 87421443301511) (lf 100066161770526) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558569) (lf 882790749182656534) (lf 35737953558569) (lf 35737953558569)) (lf 7315726437) (lf 3539325)) (node (node (lf 417827) (lf 98967589650476) (lf 417827) (lf 417827)) (node (lf 1564831) (lf 108862053679174) (lf 1564831) (lf 1564831)) (lf 13429720636300764741676) (lf 13087653934))) (node (node (node (lf 9740205143286557491204) (lf 918817891968090136) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745452171) (lf 954863182198341686) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 101166210285606) (lf 59928820162573) (lf 59928820162573)) (lf 3424537)) (node (node (lf 1163400) (lf 954848888547180572) (lf 1163400) (lf 1163400)) (node (lf 64324987412501) (lf 1015904) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 118759604289584) (lf 1827037) (lf 1827037)) (lf 3244369)) (node (node (lf 10330428896601853558792) (lf 116558836432926) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716906541208) (lf 13288562758) (lf 101716906541208) (lf 101716906541208)) (lf 15906676901) (lf 13087506460)) (node (node (lf 125906229502117) (lf 7822338316140471222316) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 91268592222216) (lf 1613893) (lf 1613893)) (lf 16040960233) (lf 5771886627))))))
set_option maxRecDepth 524288 in
private def p22444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a2735c2f7029539a6035825d1c5d1ab636786ac9ccf09442d84e6588e2124a114c22906670ccc1d34dd983b60aec6ec4e63808211747074d819bae16ca1a4c1e306923602730c5631bfd08960f1833b0b4e08926a2c5191a8938be0f18e2e9cbf1c7c381c7570e0539766ab83e29cb7169c19d8d8e9cb301dc6b84e5780f235c2202c3ef080939562b085b29c2f076c109422b80ea078c1a4822a9ad7078c6b5474d83b6385a385c4fd0e161d343894d6b867235aa711c58f1c45394e0398d729ca3158c2c485b09c5f169c7174e4f881213ca39ac66d0e6a16c2726c7350cd939160c88e449c97378403e4e3780ee38da21ac3f900ee10d21a9c59d07f20d4a2f7c4a10b9317242f747398ea21ce239fc74b0e7d38e61478569090238e2351c6a305bd392600e80f29c8f064c722c03d014138962bb84d31c491b263b086c90721388e0ed82391c45390e2c884a1085539061948e2688670fe42ce84590865138e0f18d6a89bf137c28084e2883b0fdc20e4e3f885638f607386750dd11aee28b81be8d471aec3514e3b8b3e0984718c45f1c6114de29b85350652084a1a3c3f7008e0d1a71cc5c90bbd38de2ce83f908aa10d271ac54d0a9e008a1a3c48b08350d061a08347074d38ce0f182289c6315dc2e3408787ba0e9a042c0850002021a717c33b045138b61f7802d080938ae05881009c4b0fdc7124e298d061a3a6edc281074d1b766ed86dc9c4b012c7124e2783b6165c1094da78b3e369a712c45b0839378e0ed817b0652378c0424e2385720842710c2af01e5387e1ef8e1d8a520752373cd6d0dcd386e2d98e199b921cb270bc2bb0421385603c8d829c2716042688dcc8e530fdc3944e11810619ae38d866a9c1f063403480a086a701b421a435186a20e6c1a94e0d8aea171a6dfc1d91b7d0cae0ed832b047e084c6eb85b48ceb1d2c33a4e0b801e002c0b44e09801605aa217c3f9085d381e0398432864307dc0a1831d86420e5418e4d6b80f235aa530ce0514c20eec4ec4e0587620eac1d689e082e3327c0be8c5082db05c400b816c8c5b0d943164e0383c201141004e01879a14846d8462d90ea0dac52f46278c5a150c3134d45803a03246a246af8e8a1aba6ffc58d0b6537f62c282089bf718243124df987aa0d2a6fbc10502d51cd6367873483df0764018829103dd37d6082814a9be7050418d4d53835a354c289422b8b4e08aa362c74d0d89070e0d581c29be312d430947498ea21d226f7c1e504f6008a6eac0571ba937b62cb842b87e210aa6f5c3f100c610b26f4c2e9074d379e02581469bcb078c2d1855a9bc7084c6f0c6d90cc9377e12e85a300d6089a265c4cb1b99377604086998d32376e3a886668e631cc435ec74b0d7937662d882111baf1b6439646bb8e9e1aea6eac3f10856374e04086e58dca1d3c3324dd1898a373e3ac87058e9a1c126e6c3f708ba010420e43e587960f926e5c71f0a5d100e1f784029b931d3c3724c9399263724642822f18e53726123823b18c9324e6338c93046a31f26e3c5050a22123a6e2c1d903dd18f631b863c9b870fbc2b18447080502fe05f8dc18ce21a6a6dfc3010aca00d40f84dbd820a051a6a0c3d71a8136c66d8852e9b771454204848e9b7306a41e88151039536de0d483d301ca07326cdc3cb1b3536d61dd85dd0c8136ce2988db187d236be39187250dad07560d681d49b5b13ac0a6c65b0d2105260a4800f029936ae0f0803f0b060c4c13182068ca3012c20c464f801219443274da98ba211ca21bc077086d19fe3a6867e886f0fe42d284369b4f078c19c825f045136962b281ee9b470bc41d34da18a2a124a6cfc2e906993676025814a9b370ec41f44d9987ee078402680229b2f11446c54d959b2a16ca33cc7510cf12d0e5a185129b2b36443974d938b0a013420d46e18e361b826c8c7510d31363e30486349b1b0bdc1bd4d8b8b3a3622350c049062a052a32cc6590d4102be0d880ae88630fe42184d8987f210ca6c3c5a10b520b3a6c1c3f91b0535ee00e81728d1b35ec3464d858456168c2d386489b0716a42194d818b4e08a26bfc1e3045535f61e181c09af71d8438e4d79827e04b40114139825204e40114d7784f20b4a0e0c517038135d628a84da9ae70fe421b4d7187f216a421b47418dbe19c63a586708deb1d8437a467b8e8219ea39dc74b0e7535be30486229adb1d4436e4d6b8b5208a2383c7610e0d1be6341871e8cbb197437c4d698e0e1d843a9465b8cb61c2a6b3c6e10e361a7a69ac5191a69359636e87510e5d1b0e361874d0eb1358e13c82ce9ac3197c3ae4d5f8162175c6ad4d5d83ca079c1d34d5b84f20aaa31fc6370c7d35666a483e69aaf1b4c341c7570d0535560f983bf0549354e08481d49aa30fec1fe85129a9f12c42754d4d85d2352e13c83bf074d06de0d381b69a931d543694d47878204cc1f64d45838606fc1e0814a9a8704ec0d14d41835a05840ea47298b02107236cc74f0d45198633086d88c9b1934394853e8d6f1d1435b4d3f820a008a0ebc1ad03ad1d563ab87549a7b1b4469dc7610d191a5639286949a7302c41554d37877e0a9a69ac1ab01b60f0c0e146898a3e14844bd465f8cbe1a220e0c1ab026a0702699c5510a9206b40ea81610c690fb60d581c087d70fb41c083ea9a63069c1d781b69a5f06a429083cd0395) (ReplayFast.packedGroup 6 0x1242739c267007e01ac7214e6f8af20812735c5a91bb139a639985349ccf1b8c32c81f0853b0a741004e438b3e15e4720ce33044e081c16182049c7b16141034e318b0a0812711c03f040137c63288dd78aca36526dacd9103e1367603684328d3b19ec34e4cf1878233b628c83ec99bf00e420281f1097a39aa2aec58f0ab9125e2c78241042112462488503092d1ab62cb8063057612643564c438596168c6bf42ad820a0ab46fb474585961d1261ecc4318bd064e0c98c3c85370a6c2e780a698e700cc23e8c7299a714bc35f871e98e712bc37e86fb1ada37246694c7180ba389c15e8e3c98db04146ce4c6b85d20c5a622c5a7044d16de1788df08b2b0a042ad419398da0174637849b188a064c2db8e69087231c463d846108ba16546398c6b0856158c6e4872d0b591b9e3738e268b6f31b402e8c6f0936064c21c8c6918e2118422e8c7318d616dc66a44d789ae107a053c0a7050531b66368c4500d635c2622cc3d18ca064c622846118e131160c98439188a31bc6338751047631ca36fc6df18bd1d062b480a300660a3c05e874108053116632819319da064c21c8cdf08ae3112676c45918d931166228cec99bf337c67885b5847616d2676ccdd0b6a33b26c2c6df095d35961ec83a699df1a0c6984ce9872e070a19ac33502dd336e2d08d728ea3016c3a8455d8aba31da2dacc770db216d266ac58d0856158c70d4cd187be31e629481d698c304bc0854c5f80663612625c56d08093126269841c94ab0ae410846538ca6039a0c9c19309ee31c23b0c041065715dc20d4193987a31c40cb819319de0cac6378761013231b424d8a550b3e383418e8c4b18f2298c1828c6894ab31bc24d8c6918ca36d466a4761832e31bc636849b013231a44d98c730b6f0944633432b98de312461e832b032631c2195ccef065631bc63881971c260c743b08e3b0b6e31b46258c6918ca31e424d8329060a29541a8859b013238c22dbc31d18be16dc24d8a6c98bb0bbc085474b8e9633a4668823b19b531266778c6d087631aa329c6750ca51bfe26d850d091d1b7e37f86de8b6f312462e830518c116d639685358b6e14d42da4d4d820600bc051864e8e53135c3944cef80da10c23b0cc6f1a9a01b43b04ceb88e202ba673cb9f0a250cae195803b01f9339623e840299a7100c29a842a988b33b4669823b19b9310e6b285ee8abb375c2f7432b80d20cac2ae8c4304d231a22aec06906561574621ce41014115760348c6f065610c471180fd0aba311412e8c430936339a622c22d086231bc622849b187931166768c4519a633742c78c770db21cb42d885ef0abe33ac1648cee8abb01a4218822d1c8609746218ce919ce01742c6842b0dd2372437f872d095e16c42f784750aba106c6724e43845a10c466a4e41831631a2711c0691a9b35346374de3872e0fb26d2c58d085531de02d82b90b1e08422f7c5630b610cae0348c6f08620cac6388e0f04c208b46378c3d18da319c07e8c6500ba126c15c85971b4a084421d86a718d61cfc1648c750bde180c63b4db5846e319a6d2c22d04c23352195c32b1c1e31c26c2c47d1b850cae6c28069086230f4636849b065536160348d4d88621d8266acc3d18da3194633805d0b2e0ae4356c6ad1b7d311e2be841a86570cac1168c3d18e631b402e858d0856372439685b4865701a47378d83187a31cc6328c7b00b60caa3b0cc73088231b23abc0c100451d46721859705721ab23a7c49b0932311a356c6ed0d5a08423a5c74b19c208dc66a474b847e094466747458b46089a395c67b00111c960338d888657163c1954723847a378a38dc58f1a991c662af8e668bdf16442f7471783c6361238ac0511c4514de02f85368e27018c720471183b2369236dc6371b6907360d481cc83db07640f641f183b207c20dcc1a7037106ee0d381ba836b069c0da440187de1002203c3ef080d072e0d481ca839306a40e4442d87e210b2108c1db0421190631b86408d171b6c34546c18e4a1b02379c7250e451b3e39286f28cdb1b3c33646578e36195a375c71b0dd51bc63a286f08d7f1d5c35f46638eae198a365c7610d9501963b080648dff1d2c37f42e78ea20b9a337c7510cdd19563a786548c971d3c325453f8e5614fa27ec71909f91c3e38984fc8d9b1c5427e46cb8e1e13f2360c71709f91afe38884fc87231b341c846638d960e42173c6c105cd195635f82e680cb198c03240098caa0022329c6530011192e32580088caf195c0044e438b2e018c24d842a8d7706ac35d4e2780ba390a703c0631c4d37f61fc8e069bdb07846fe41ef8ad607ba6dfc0631bd936a61fd8da89b6f149c6db4651849636fa25dc3f70ca1042e0d7810a85070794141422783c6089a239c3fb08e506f60d581bc837f06ac0df41c583560712104c1e10411081e0f0820684070784101420583c20812111c1e3044510661fb8418883f0fdc20f42f583ce0bd21fec3fd097508060f0820083a706b40e941d1835a0742738c3bd0c7d106e1fb841a882f0fdc20b434980ea0d22737c5a50869369e03a8da69b270fdc6c94c4180ba018c6204e6d87420e741a64ddf82b6008a156c0e90045084e2c781db1b02084a154c2a9072e0ab26ecc4531b11353611d8dd8868f16846c442c98afa0d1a161c3d51a9908a612e806b03c6377c2d182c30592)) (q (ReplayFast.packedGroup 6 0x6c45858023013a1e5a585c09d0f2907ee1cc83a505562c8c0d781b107ee36640118b4116121e5404e87950aaa153c2ac81af036207ea584cbeb08be2c24117824516152c265cb823916112fae5f5824704762e5a5f5cba1045e2eca5a0c1b1035e0fdc01185470a2214145f54b038a7216ba37bc399074a0aac5918511035e14140d88b2d176a1bdc01181e10a8e2e8c145822f0f2a2c0c5ed8b4117d7124c20d4b418aaa153c2ac81af036202740fd4b0387320e9415581e117462cb414585110a0a0ffc24a8f610f691eae04e826e8def0e641d282ab16462ed459685ed036206b41fb83f917b62f8c019859700c61bdc5d1828b0ae208bc6e287ab0d2d1bde5da83f917c6018c2cb83f717b600cc2a281b1035a081411686f717e2099c589843f010219943d5c6d914aa08447108b408def08b45da83f917c6018c2cb83f717b600cc58183a5034a06ac1cf843d0ac62fac37086eb080a100c62f842b085a11dc25885230d7e1bdc25280df05720b343ba80bb0f552fae2cb87331d0a2faa591c511035e14140d881e300460fdc1fc8545092a2c8c5968bdb17c600cc7b18ba3040a08b412c825b16262fc422580570b1a3d962b18ea49ec70fdc5ed828b0f6e3d8623e8bea9d9f0fdc5ed8571051600cc1fc8be30f2e0984589843f1d9d3d7e1fc8be307ee2f6c21e82470e221ecc3cb869f013a19ac5898f5d80ae0202591c5050a220fdc24a8b23162d36561238d950e212c8e282851107ee125414687b716462c9423d8b2896470fdc5914ecf80ae3b3a7adcd910e5e16ba58bc54507f20fdc58b828f0f6e2c8e240847f17ad2c5e0d781ab164a2c9c58e8569040a08b412b825904b62c8c5828b2b005a112c02b858d0b621cbc3998d6d0cd6101404184bd02ea05f40a38b168e372cbc596855f07320e941558b21035e0e7c0d88b1f059e0aec7ac828d163a07846cc8023164a0fe45938063087a1c6a7acc1af03621eac3d480229eaf0a3458e4f5582a6072275fc5a900f23afa7a0c0bb03711b5610a837304e107ee2e2826f03c2008c0fd855a8bcb17842f2855a865b0f2419683e70d8a1b5218ac3151e813d4e13f82d29ea311a4231859d1ae51c361eb816103a11976251865d0e193d3e1eb816703a13d360e68f4b8d1a14ba7a4c21505a13d1e2a085490bd6181a7a2c08b01fd132625884c89e730eb416c8f389e870264080462b8aa218aa7a0c58304113cfe10b826a95470dcc10d826a85ab12a455142d185aa0e741684f3d826a1aea797c3c11e5d3cee77686da9e7309dc1494f37816203e279ac4b10d9539b61ea82151cda0b3a799c0d3037d1d6603882228e0b1c143ac4f31813203e2797c13303793bde0868ef68cfb0ee433e861b0d161d7c7944f2d80ea088a101c57f04053cae10a82ce9e53177431e448388d6120a382c70509913c9e10e8df88bcf18c431985e38bce178c2ad4f2581220402791c3b70c3618fa790c1f305d60c5a78fc3c301a206f40928131011202646f78efe9e33033478c4f1d84f20f741694f1b83e60c5a78cc0c300453c5e0f9826a9e2b0ba418d4f138a12124a788c4710926123c787c57d08391b06360875c9e1b086c1a54f0b9a921902784c0d502010c261db83090c7d3c1e2fc83dd059e3c1603882d29e0712dc0854f01846633da77fc0d1037a0aac15281310afe081a77ec3bd0bae190277dc13306353be60f983189def185418d4ef581a206f2779c08901e53bc623584a49ddf01c40114eed8eba1bcc2954ee581fa0404152806704c63b92775c5e901aa0aaa361c117036d0c2636183089dd30e8415341bb816206ea773c14107d9133638284c485fb1334289429585fa0a5233ec3b3017604840dd417f8cfa05fa772c03f01413b8e367875c9dc3160c1014edf81a2070a33ec6830cf93b7602482009db708541664ed98af2080a76bc2030402150400582269d0715c47414ed58af23b4e01f82049da3014403e469982fa3a0434c80849a7f01bc69f4ecf9bba3a0a621c20901b60522350c0711885135626a86a09c9301bc72481729d9b00ac6ee8eb69d97163c764c5650b610d1e03983469897011408044c38986312a3a2c0710e893b1e2c785b29d8b01141024ec3889a14d2753c5851d4d3a7e0248e9e99bf15c466f4ec18c1a0bd275fc585009a390275ec075067238ca75dc0490b060c541034eb9808e1062624c44f18913ade2b28e829b531614026841e815302a46d44e699cd2021275ac0811cd319ac7344eb38da60f9a758c58d088a00ac757c5651d493ab601680829d5701440404ea984ae35aa6c1c44f1b053a9e026841c9d4b1cd4040469d8d3a07c270dc5890932386a751c04d1c851ca602587289d43101420184b10d9b120c37886cc9c87096c721474d8b261d3274fc2650af23a7618882069d3701e46cb4e9786063a5a74cc57108053a5e2b781f099cb15c46724e958b22009c24c8dd49d2711bc2ea4e9185d20d3a34ec69d02451aa633d86a89d1f15dc22d85c69d1b02046f082109d17167422a85c69d13167c2e3429d861e0a72743c06b01413a1622085b0936311f44d84e1b9c3610aa741c03105163712740c037060207c2707c461007e099c7074e7f80be0ca470b4e7d8e0a1c3a73dc583040d36d66da872e9cf30ba41ea834e8e630b7c39885349cef0efc6ad4e7581aa) (q (ReplayFast.packedGroup 6 0x2e823d8c093131d1d3e288850b0a0a143c3a78d8b0f611ed60d781b107ee0104011479d96de1e541cf83a5059a004c1cc8d99054a040428881af0a16141428781b1091e31cc011879d17d61ed422c87b18f622eb23dacbeb0a22142c282850f1b16382c3d8c22f19cd1e7604a8093132d1e561cf83a5059a004c6cc8b8102022dbc5938b1f162a2c7411782b907f206bc0d8874f160a008c6c4809d0f311d3e28885050082123c04a80931336265c2538998802736645c0810116de0e940d7839f0362004c3ea82cd0e9e2c7c58a8b1d045e126c15c899b0fae024c011474f873e0e943ea82cd0a22004c1cc8d99054a2e040808b6f03f614143a78795091e203423e879d0f620a2c04a89f88f632e5c6208b330b2e126c05182b91c7d1e760d781b100461ed43e788168f2b0e7c1d282cd0e9e06bc0d8804100461e7459a85ff17d61e5404e87b10f9e203a4d8c49b16611e563ca879f0f9f0a2c24d8b328f3b1f3c04e8b090f311d3e0d781b10876203402080230f3a17fc59a87a90fae0a2c3a7480d973a2ce45d5828b09360ae44e647d580260e641d28d99054a2e040808b6f03f614442828b190dee392c3ea848f0f66110421d8bd88f672fac3d98095012626c45bb47b397d606bc0d887b300451f565f581af03620104011879d0f671ecc5b3828b16151ece3d887ad85162d9a3cec399074610e42208f0f17422fbc26884d305162fd45aa831f060e1eb237bc3a5073e3702009c399074a36641528b8116de07ec1fb80130f3a2c9458f86f708761ab43008b2e8f3b1f541cc83a51b320a940fd85110a0a0fdc2478013170204045b7839f17920b3c2ff8beb0f661e743ecc28b17391e7623e843b101a02743ce47d5874a36640fd85110a0a0fdc2478b8116de0e7c1668eb10faa2cd42ff8beb0fb22ecc5d5858d088230f23ecc59705722ce421d8b3f047630f23eac7d50fb211f424d8b389d632c7c58a849b05721f626cccb81036206bc6cc85110a0a123c0f08101007e008c6398b6f163206c40d781e1007e008c6cc8b7708fa10ec406809d0f3a2dac11d8b8908c22e12639c3f916f91e5e0d781b10f2a1e5c01146fd9d622c9a002c43b006612bc63986fd000a19bc05e4eb786ea09aa758c499165d3a3624c84ae9c9717fc0fd4e3580aa392c3a64e0b975e2eac5cb847d051627e25e8c24f17a1166e2cd86489b830b3c5e44b118b223752587cdc101790c560248314857f2c3c22582be961f2c442238b0e9ad70ce41394c7197aa2e745fcc0571d612fc6040805716f92f8e05184a118e12f6e02e8e3e9797091c75b4bb58b9637925d1c23517312e6e0d781ad02d52d660fe82a49687015c02a805317822ea46b58b5c962708b412a824d177a3a745cc4b05835e06c471a41fb96de07ec5c5407d80a605dc03e47b9814602f20fdc399074a0aac0fd8b17160e1ee40208b770a0a14440208495051e2c4a3dcc5110a0a2c14020803f092a2d0c3dc4b2d80ae157c12984450b1a3a9258bc07b02012c4e2408a028f731ee45014b0d88061f4636e8080859706c40d682cb01e51d0624087408e7b1cf437084028f071a6c35e82de8eeb0ce47054169835e06b40ba817d02ee2e6c5ac833902d11c6e2908f4c8a9b393404042bf889a2f5a0fdc399074a0aac28881af073e14140d881fb057e07840f48d9916462c34011849507f215343ba828f162e2cbc5928b27163e1c6c16782bb1656099c2e28b05087e1f423bac3f90a0a144424a83a503560e7c5968bf917b62f8c3c182cf176a0aec3ea80bb0ee91e0e2c88033045a096412d8b1317e210fc02b8f648a9b2e2c1cc83a50556141428881b1035e0afc6cc849503c2008c58681e903f60e7c58b82cf0f050afe0fd8399074a0aac0d7839f03620afc5e58b430a9a0b3c0f187c5004515365a181af03623d64746878317f22e8c15d8031176a078c011854d1ebe089c5f8822d1d9d1e0e7ac81b1035a03cc0d781b1166a078c01183f70f053a367ac81b1035a2cbc15e80f316292d0e5a18f5716592f2e15f81fb07320e941558511035e0e7c28281b1092a0fdc01181e3059e2f2459a8f5916863a345964b4385160a3c5d14b35966a0af415c8bb6966b144428585050a1e2cd415d8b42979306c40d680f2857f07ec1cc83a5055614440d7839f0a0a06c40d68bc916422f2c5cc8f5d052212541fb802303c60b3c5d48f59057e03cc59b41fb87320e9415585110a0a07ec5e48b21161a124c7aecb9905221ed423f8bc2961b2c845e48399074a0aac28881af0a0a06c40f08d991646008c24a8bbf045a0fe4240856900662f047b1880d080602743718b0d0cda3d727b1c43d087e2f1c1338b0c9ec32eac15c8b389d1b2c7c58a8b1d05720a347ac4b23835e06c459146f7845a2c7c117823b163a39bc59541fb8dee0e641d282ab0a2206bc28281b103f60a341478b1d03c236640118495164a0fe42a28b27040a1ee4594843b101a02742e284649c4306c40d680f3055e3a325a0cde1010107ee37b8399074a0aac288850503f612543dc87b4964708140f0854500451eee1d787b7879a0f9a3dac1af03621ed43db80228f731ee423f847b16491ee6594848117ad1ece0d781b116161ee401187bb0f6e2c8c3d947b98f721ed43d88b23894e2e023c1c1ad0f761edc3c180e51672120458a4b0b835e) (ReplayFast.packedGroup 6 0x1f64112847509160a8428280810cce19946b686d90ce6370c5ce8bab03c21c54011807309cd14160d781b1009e015401181e1172d0a8658b81d9044a06941fc87d900360a845c5848b08ea006c333866b1ada1ccc6e18ecb175508960d283f90fb2076458b801b035606c406e8285044a1c4434f866b0543020402a8b6a844b2e2c0d881ab01ba0a841fc87d900362e645cb80550b1e0204332866b0db21ccc38a84970bde08920ecc1a507f22c5c03d801b171606ac0d88025005a00ac014853b0fb2076424580dd050a0a845cb85b50e62089627382af0f6507665ce8b4f0afe1b7c1508209062209c20d2cb1700f62e2c0d28025005a00ac01481d909162dda0ecc1ab036203741508b9d169215f4164841f09a6119a0d2c1a503b2006c5c58bdf00ae02043338d6d0a0a11d4112864e8a0b006c02b80810cce36445c581ab0362037414282a10e2231ba0d2c1d9003606943338bf0834b02c400d8b8b0a2206ac28585050a1e06c46b68d910c522ddc6e1847501ba0a141508711034a339a314c07b00362e2c28881ab0a16141428781b10afa122c164841f01ba119c268828505421c446738ba700ae16342b080811c9a3a120ecc0450086011c058801b035a07643338081010a015c02a805302ea2f545a88b9f175a2d842b186990eea2f3a0ecc01b18e236446b6801b1716158c20284bd034a2d445cf84c303e22f9417b811b0af60214314866b0c121ccc5f3858b0bdd06962b183ef0036069402b858d01023754332866b1b921ccc216866f0c7218ec58081d90c9919ce23a848b1786370c5df453b835606c429d466f8a4616342b18e85080611ac750466981ba0a84637464f89162f5a273c1ab03622ce42738b328a770094016802b177e2e64273c48b05420372112c5630805064e5d98bb71ca22eaa073cbaf05722cf200dcb8b045a1814073877303261b7c0098079045a181407381930dbe004c4c8877300e201d41d2839f044a094c5f08b65167e14ec00d86f705a62fcc5fb82bd09cd14ee5f0849b17d1089630280e70ee608b40c986df002601c403a8bc1166e1bb424d8bc28327064c5e3824d1731064e12982451741039e0c98b068037172c302822d0746143c3b985a313223af43768253048a2f8459f8b6517420fc402b857f0dbe004c595801b0016009c0518de5040e08141888313050a2d5430981770206089415780e70ce619d4337864f0dd219a43dc853b101a01fc23a8bd90872364a376c605132208b43cb8b5d17822f1c5a1824d0b1a2e64215857f0dbe1bb40098b210cda002c013807f162605dc5a64991932209541298bbc93232f445e346df808a1b7a37bc3a5073e08947828e2e8dbf15fc1508204832726445b5806b032608b45b780130dbe1bda4c8c19316e608dc5b741938326065c5c2498f81ea004a36fc2a10dbd064e0c98929801600ec00941939252064c0358605131d064e494822d0142004c07a8991131e11845d88193045e2f124c8cb05045a0e941cf822705a6064c5b782470bfe2e22273c4e7147d263e5f58bc717462ea2494c22d0afe08141508013011a0e941cc8ee48d3b15bc183869c902f0994745480d887e10aa3ecc1af0362078c03c80228faf37746e247d584aa05ec04247d3846602023e7c233089a163c75747b5960a36223d9c07317911ec603880f28f5b0ef432047a99b6e1e7669e83e68f2f2f1c2228bc08f0726cc4cb80e512511dce3b98ba904a62eca3b9c23904822f1a395c78317951c6672687188e4b110c74a46a385761a8c3a646e18e56048a23bc4770d9507ee01c85710dc23a0a009c0130c0207ea37ec43d1cc11b866b384028aa7375c5e544218882111c5ea40138a220404009850503c61ed4247842107320e9412c82a503f6024c2a9442197022dbc08080130dc210840f187b5035e06c437e803f00460fe439246fd96de040400986e10842144428281e30f6a123c0fd83a507320a942a986fd0b5202546c446fd8a22141424786fd13fa26443b9847d163a091c595477397b2091c5ce46fd8dfa1dcc23e809513f210ec2238be08ee72f5424c8bdc8aa706bc0d880230a8a154c2f54421850a1b7c210879c8dbf00fc591442183c61ed43cb8421088e2cac1458ba08843078c2108d710e9d10863da8797035e06c421086df163a2cac37e82470f4226cc04a80228dbf0a2c23e8ba1174a1b7c74646e18202004c5b782610dc20a1476a87728f3b2ca41458c6e8f2f1f6459246e1874a0e7c009859f0202098411382d303c61ed4370872597022c645be8b8f16ee001624c847d00091bde5b3824316e51b8622c872480271b8400986f68ee71eb458c40138dc2004c080877316fa1e5622983468ee72dbc0808b811b320e641d282a50026392c2888505091e31cc58c8b771712111c3d9474f8a22142c282850f164e0a2c67346e180260e641d28d99054a2e040808b6f03f61e543a78b350bfe2fac3b9803105161e745e5869b0d3e19c4370879718be3d823cbc57d00821e5c04e841b08ea1ee459d8041160a37623cecb3f05722eca3b9cb9705722cca3a7cb6f0f2a0e7c1d282cd00260e646cc82a5020206ac3a7854f0f521dcc14580bb173e1f4c6ec8dc68e9f2e045b78795073e0e941668013073236641528101035e06c43da879d18e610e4011874f17d61ec41458b9d088e)))) (q (q (ReplayFast.packedGroup 6 0x4ec1758b5a96d71b4c1f44b6783ce2caa10fc21f1ac52d966b0874e96c713fc7894b6184fa0e9a5afc15f1bbd2d762118cb096b7056c781448983e6175c30a848896af056429283e31a7a072a5aac1af05d6352a5a8c3bd16a206da5a9c1fd026e0c725a8cd611ce12d3e79c8b4d8d5e1a1a5a5c9c506be2a6a5a4c075044d2d162948d408a27146c2894b438c460c6a5a0c12b027a008a59fc62306392cf624e81cc8bef17142fb4b3b8a4e36e259cca9b06c2229a59bcd5707d12cd669e83e8966710242484b31863a1b8426f4b2f878237ca38bc71700e231e2450c20d19e516561d08397074a1652428c8a102b221420fcc1f9013e09ca54bc127004525760ea8d5302dd21e643c8a9702a62572595c2eb0045264628a840913221362594c615063d2c063198b00964f11947278466964b0f7431986310b2b35742ca83a696470f341e4895c944f0f2c5134b2180e238ca58fc1f304dd289e1e48a26963b0bb41d345438a86150431a4b19874e357413e855a962f01d438b4b159a7a0f8a589c047083d2c4600e816e961701ac1114b0988121232055c0ab05052c1e18583a6960b14a41ef8648828305040e24b018c62156a336c5170cd92a8e283864894ab19841f34a3f8bf2171430349b38a4a07324d8c3cd039917ee2fd8e9293370f5c1d345d584fa1752376c3c10dd926660ac85250395265e1df81f309ae0c7a4c8c50d0919263e13f850a8d9f0dac1f546b18d9e1ac22fbc09f084117ce2f985f70ab524a60218c429023193c78f480f847238d2406c2471d991f662208e1a8f9f163474247b9888e30f22aec4470ab91ed621e8cd48e47015439147b3801a35122b7c51d1a9d07662b781d88f43023c551479f81de3d12241c4a909051e6e2928f5480fb00a403e479987823bea361c3b50d851e5e1df8ef88f0709345fc47758062339219ac10706691dce02d8a548cab077c32a42e783be0b9a3b0c3b91e811d3e1de81b88e6300e474c44c3806e130a38ac3bb1e511bde1e18ede8ddb145c77346e38096312214ec0450539172603b8d828b2308ec63b45818942164415e85c88423160410843f987f21f62370c04d1c611a6622f87608ceb01346f646739cba3d02337c3e71aae3d02336c3ed038602946bc4669877a1a0c3aa81b71dee39c232ec1190cb30ef40db4651842a37e2327c0d11e5d18ee0698f3c8c73147429746299b5a072a2dac3c10381162e051802f0dc114ee29281530395143e06f81cc8a170f5476d44fd88d613f2282c16107ae0d2a26bc3a1072a07cc1534497859e0b4c0528eee89130efc7748318890f14640e1442183e609ca1cfc3df03a10c961e482d904ee0f8c1c8832505810cc624384890a250cbe1988387065d0d4e29184b10cba13a2165c055092d0afe2bf829f0409084e6b68d9119bd084602584d68413117c1a941f1807215c420241db80d204140c2816e83b30c1c0f840e79b020842012c3290425004e0098b84803715c401c82be80270b2c009806d08ae24a43da4013804a2c1c0ec80e7171624a400d80130592076c5be8b810412126c4c78b30841306bc0d8880f1022008a0edc42117be10f45eb401b92520764073801b17160e941cc839f074606b40358067059a142c0ed8bad17be2cec63b82b90d4e141435e842105be15f47098dcd05920a143a784d3040a0824131831a83b7019c598801b01ce0764285839f00d60e9403382cd00d2013c0d6850507e2006c5c5843d08822f5c5d78b630afa373416481db18ee134c59486a51a9a2d4a285c39f00d60e9403382cd035a2f045e18b3708821416045878283b307645c442bf89860c1c73340e7804a2c1c282843903b2006c22e82bf01ce2f845e08bad17aa03d42ae8b3a857f023400940e780360e940d7839f036200ec04e80f5011a0b3415f80e713621e7c3d0802281cf039c5e14505803606bc0d881e3059601ac009803b004602744c787a1170226c45be42cb804a2c1a15fc1af03621e643cd80228543096c36f4193832605f4708869e844b12645884025804a07663028b8a834b15c434c41938ae23a020b4c25f1d15009603d8b8b162e009421c82c9057e2e22012c025171101e624d8dd4804b2c5c5c581ab0362064c03c8025005a00ac327866880f3064c0d28b1702d201e411283f90fb2011c5eb40798036013c03c81d882d3064c0d2801b02d20a8402781d980e62f0c0ec8bae854305a40c98225975e01545e1801b0b1e38840eccb3d16821c520b4c01b034a0fe43ec8b17008601142b1816900f2064c03d81d9059603fa0ecce5117d9064e58b801b03b208940058047008601140c984e7059614142b181691ca217bc5d28b570b161a645fe8bd306760a84371866d0cb202140f881751b190a8672884c31cb62fea0b4c00b0e5e1ccc6b68d910cd61014040808500a605d40b48b9b168905a615081688a0b06b45ce8b4f0aca2f742c485b10e5e1ccc6c8866b0ca2021403e8bcd02ea1dd45af44e780f603fa150c11b03e1064e112800b03b2006c0c98081010a0154029817517362d6a0c9cb17044a01140218047002207640d2801b0cd61ccc150819300aa1f3a0c9c66b0e66199c6b683f900362e2c5d581931696172c2d084c30bde2ee42c5857b177618242ad42a1973a2e5c2b18ec6844b07640d283f9162e006c5c581af0362) (q (ReplayFast.packedGroup 6 0x15a42158001080538d62ce85c681cf163c073468582321a145dc4e31879a14846d94b0787aa2c1a717c6d71c431bcc2974405805a15a42024bef86262fba70dc0d3092137ae0138dea8fa700ac3e94e1180aa37ae11c80809acf165c6f5473d890200cc39e8e38966f2cdc6984bdd9c2a0d2a26cc50d0a0613625c2c51509b1101e74b8d67080d2d6e0a883d11ac927de32c8e29039514ee3618e290a751c16791861b0e09157611d855c8f6706ac3d946b9875e27da2fdc373170912e60948b5a85030a042fd41d9806a0762179c2f309710e661d280130bae0e6415543258d720c9224bcbdd092d382e1e18efe855b01bc1564673877219ca5dec3af177937e618c8729062d37ce1dd863e9bdb0ee40dc48cf8db6233a4fbc3b913ed005600a800b01b92ef65de81b89bcb1a0c32e4ddf89a20c6a6b0cd610db537761e6853a9bb31a0c3a780b1077e0aac1d086689a7319a43a783a11a710d3e304834e8d1b1a342984b1389162c4a630c3af1b651376286850309b92ece1dc81b6854f0784153430f861e2eca4fbc3bd13ed05061e0814096a712dc630499b835a266a337c3b90cdd0fb65a083ec861b0efc0fe8b53061a0c5a6ebc3af03710a9e0f282a69b8f3a9c2484dc38b7635fa6e0cd3d17a90c361df830c9b5b0f045b3831b063207845a04d21829e35924b9c1e11a4125864b089350ec222ca49cc939130e17744b940cf819e008a630c2eb18c1133e2bf8ed2839314847a581c885fb133c17e4d998afa181a58cc3bf1631363655689f50ec2240a694ca8513322b0254bc043152d34860f1826a984f34846948445184d360e2be8416962715f45894d7585d60c7a672c96b19ca24b21a6c3d90c620d3246dc3af075a0ec446d468d8d1a072a6b2c5211e96072a583cb010c910c3e1878b069abf0ba46b24d4d8a8635ba6a5c05f004935261d08397063d2ec60378071176135161e081ab1657357459583a68a83152c2a0862297930ec45e48b9a99ef07cc75b448781a6121a673c521079a2c76298868d039915461e081ab0aa202ac58e4ce586be257a670c79d0399337e1e9871a927f0f2c6cd8bd5127d248e66f892305b2248266fc2db05ba24c266ac521079a3d32304c31b0c122d0e2c18b42962300545884c6f8a2e1bda4d3c7611aae2f524c1c09901fd080e37082031c06124243cc3bd0d061d543a78641016231ba428c85110f1064e016819290a3260c428435b86b6269c4d083591355333e06b8ca1826206f263fc33d06f5041e1a1810718fd32161ba81f7012e09aa63fc61105e931e60f589aa81b3146409880d8970b05745c24c7787620d647918c739a920f9248ac36515890ece08b891481b303640df414b8762190200ec2770766198a006c00d003a052a5e6c68f0d26198c35b82e3179a0b02638cba70d1d2f4e08b8145189d0e3e1c782e317a60b02637c5d70551317e306862498232b146088a9a869b0bc41a64c49842a0f546b144b98972184a196c2e506b20cb248ac11b122931165fc8d611e45310e1b38bbd0d8531060fa809704e530f65d38a54983307840f1826c982b0bbc1a74c1186b229d2144c2890d912fee2e2840909da11a25e8cd3d1331142e28583a10ca11a165e88684974f0ef45fd4b8585de1942162c2c5170914163868161174e1412601c21d05992ffe2bc820682ff045c0bf4bfd97be14346dd4bfb8d061d540db83051ce12c862cf8b2097f30ed409081b697ef1b4c5fac3c907cd2fce1de86830eaa2fca4ccc3d113312fce3a78d5f0c812fc60268e3c86b70d6c52b836515050d6e1ad835f14b918f61de863d0e9d2fbe0228e7a97db0114021831697d738a43b04be98636012418c4b8183ee2e0224ac515092a14342704be7808212425d1c3c117452f96102803f062d2e8e0998ba31e5d2ce659c8ac4819309fc0648cea97c31b84248498382aa05444c145498aa2152431a4bdf881235d22d3c5a70c692f760f281e3059d2f6610e8f2700de0b42102c3170b0608120b3c16702ca008a5ebcbd700ea0b325ebc2d3059a168c7194b89878204f45c44bd5875a0fa25e9c20b06951a463488bd18cfe06025e7c615021a13225d1c5831d8a0c5a2c1c3170b060c6a5a6c3d71745266e174899a85272d341494bcd84160d325e4cd4907d12f1e6a48e70978b11ec3984bc3849633da31ec68b0c792e9e5d3834e97832ec4622834e8bc317c42f04ba5974a300c63f824119412efe2948d508b3716642cd4bbd9aae0f9a314c4b10a4a18a25d9cbb319c23c0460c4bb3976609041268cce97770ebc5dcc119036d2ede0b18f26861b0e8418682a697332e645624baf877e0c2c5d74bb3982208d460a450f8a4a143a5d8c2e906952ca61de8b28973b02c45ce463d8ebe18f25d7c299074d2eb60ea806f03ad2eae1df813d01ae06f25d4c3a105492e9e2d38071044d2e965d2823f047a30325d2cc8504aa2ffa0bfc3bd02fe06da5cec65f0e9d01a65ce806902dd2e8e0b38f0c8283145c0a04ba188fe19025cfc3c906c20f9a594c1b71ce2043459447178a520f7c38b4b9d85d6041418b4b9b876218fa5ccc8a706d627122f0c5e11d252e5e09d831c971f02c40f982a8971717a41544b8983ee0c5a2fec3dd0bfa0b3c2d38b04970b17c40554b81826e0c5a5bec5ed0c5e2c125bbc18f03a92dce2118c8c96df) (ReplayFast.packedGroup 6 0x2c3e0188b0f1b892f4e3bc87e3002200845e98768967f078c0f28b3e966f0ebc59b47f18fe20f3c3e64b3f87ba3af20a3c547002200842ac81e1028e2cfa619c3bf1865328e1d781e503c206e405882a498eb0dbc7584c3383ce078418c8749062d3066738883c880f101c1ab81e118ce0fac36986830eaa1dec41e874f0f5a0a443e1440792e630640f0831d080e38946484407983218140f0831d0042007c00880191af2051c25e822d18ce322464c8c951916323c2b5803908f6101a617cc75185e30ca634c1e1191231a41468c190c0a328a617c80b1d7e30ba765c2d907c52f1e5e383e6982f14841f38bbd0da202c469d81cd01be03ea3f0c1e303ca0f6c76547658c062c123b1c7630fc21fc41b387649827304c60b8cf90466306a765c0f10599305e122822f182d25ce04c897297ef21e45fb47cb87920f2c3e546918a4a054c3484ec5876a310a3b1c76306ba0d643b447638ec60d843f14ebf851a30c2409ccb310253af62fc82ce98eb202c63a828b1929202e148828f18cd1fb63b887ed06ce202a75bc5f90c913ac610a8d9e8f3b1e740e54eaf85d23c9a756c6370d7d3a861e582d9134d3a760a98d649d330f6c07881d09c9717747254e979a7a36da746c5751add39ee07483f69c970ec478583e89c8f053c69d8d2e8d230f3434881ca8c53054c314429f85320a7c1d34e0984721d322d6c58d0ac610f42d644cb88ba15f462384cb066137be016844900aa2c32021c0a500860fda6eac1d70dc30e4c0e14495863a1b8424a4db586fe32222e5c5cb0bd5084e0bb82129b5b01cc2184d958b223784768458b8cb2162c3a74d81896214742744d3f888602121fbc3f71a7d2c1e1fb8b0687db0fdc1f64d7987ee36b258cc3f716312d9e1fb8b6696570fdc5954d4587ee351254bc3f7152d2d061fb8b4082cf0fdc0b34b5f87ee2d7a2cac3f70b292c061fb8b008bcf0fdc2f34b2587ee2c92336c3f70cd9125e1fb8496976b0fdc5da45e387ee178a2f9c3f70be504e61fb81388bcb0fdc2f24d5187ee35e26a7c3f71e3120461fb8810855b0fdc1564c6d87ee37ba2adc3f70ab5008e1fb802293b711245e247358b1e01542b282490056276c70b873501060d746da8ec68e6b159439a49db8b1e15941248d808093012472146cd8d9a100a4e5c4d3031231b2499c9cb13b603944994d2b80821062109c02b00a6020a0c2c105030a00f41094d1d8cc234661ac8bf49a0301ac1308e468dbb1dd436e8e4a8fa701543e94cfb803a1b4a677c25d1c7d30ee2c68ec88faf110c3eb4c398ad200e41468d94980709141124bed86ce1dfa0dac11903692ec61fb83d504f20ba41618b5503620e645f680231762300a61bc3a1072e0c5a395c24705161caa067c3f7018a033a3abc3f701961d5a5edc8591787268c1b389ac80072f6c0018dd4977f003c7044481977e120461c847b186d120623f84811a312efe6958c3b08fa3472173c2e70d912c56078870c90831984745483999de1c7a418c0f107b635da415c3ab06ce0f9a404c3b11c011d2e0508100832709240c9468d81a20a920a8c1510d1908c63a582310486091c1178cfa846320241188bc287ef0fdc41c473d8ad21cf240fc4b102361c12385c70b1a9d202667982351a011fd60d383908fd72c546ee45338a661b0a3efc0f11cf51f1605880fc8f4b0ee414781b88f2303c4668477f9bba34f43db4685875e1a123b7c3af1c611516174820487ef1dfc1fb881f0a8a20aa322c2790aaf0f74746454590121dfc0d58545177e354432284a90a3e21043c88ce70a62037c072871f0fbe1d5436d8f1d0f8915163bf85170952147c40485310e3e1c9c3aa86610a8a155c31181ab108220c41d886db1e461f143f5864f0ede3a2c3fa82e905861f7c1e58d9b07ce0b6c1ab87970f4936be6d783e69d2b12a42984e75813603fa1fdc5e91ce90c26184875f070e29521fbc3fb07ee1464069848e9d27034c0a04e8d8bf20b4a671c0f31305336628c8f32981b10fc6064c1399c6336411c8c1289af135c3cb4e8b87622e7a742c4a91e753a0e0f9831c8a671be42994e818e3e1d547914e5f8d1613f23bfc77f1081039e2b580e6904b397c263468d8a420f44346477f904a1dfa73dc3db03ad314608c8c509ccf0ba41df8f1a9ac335843b04ba183ba077c33148259072399c4128ba11cf63a0438f86830eaa1d3c24087ac9d03399c4124e7b9cce39ea412c8250a6139ee1fb8caa97431c7c3aa87ad07ee1a0c5d0874e9ccf20e41fb88250a5e1c7c341875516ca1d3c3d68ba18162175c248881e904b147c28e882496cb0ef4341875517421d3a3a4c615021a2d4239cc0b1066f2d943d64333866e0cca29ec561051e16bc39787390e92177c29e861c9c8b01ac7224e6180a211340404cc180a633023ebc05700561f5a660c02b02f60924041403380aa37ac36e803283f711f40fd40338ad200ca659ccc1197211046594e518ad6394272dcd9301aa1b82391c59708861c8a728c28d048637121fcc04d07f23afa6acc3bd1ab21eb2708c2410b1e384271fc19701410b2e15d82ca8937017424d8da4806700cc71f4e4f80923a726efc4d31bbd39362b1844b1c5938462d88e4d1c21392e01380809c7f12042014e3d88963ab2073c28d1b89016e02d823b0572039a71cc5990b4609ba215c43b08f6))) (q (ReplayFast.packedGroup 6 0x461f804f198e314c01a80070aca091c6438003181e01e4664857d00a21cbc6c88bcb0e2230d4142848b0b9632fc2d68cca80a3303c663824703d2014465b41e9800e321c2d480711ae501e66078007190e331c123803503d2039c34f8d910cd61cbc0288cb70b5201e476482130b12316c66587451ad61a8203cc4391bf901462228c3a8007001c6438cc7048e000c6c8872f00a20ae465b405180e239aa001cbcb1a0100060278cc7000231ec2b28247000601446078453196e32fc24d8e190f9d01460018439000231ec0278cc7048e314c01a80511d56203403c86670cd630d46648d910e6615f42458711050a172c66585891d91000e0008c7b000e321c0278cc7048e314c01a80031992039c6c8872f009e331c02e82b98aca16342d74079809e331c0008c7b048e314c01a80e70d3e19ac0038c8700fa1e0c62d8cb70b923312001c00118f6001c643804f198e314c01a8003057a332c2d182af048e15942be82c9186a028c5e5828b161e1a7c23a866b0836002c02082271afe303c139807d0672316a001c007190e1cac61a800300bb385465b40038b1a091c2b282c919923d6c0734001809e331c6298003000200bc0148c35181e01e42c2804d01be2e4c12c806b07f21b7c7208cb71992168c66584a10b020b843a184390dd63692001c585009a037c0278cc71726000c60782b904b201ac1fc8e41196e168c02e8ccb09420b8421c8da517c61ba461a873f0dbe160466442e184b2396c07e42b98006303c0278cc700f3321c2c886ab0dd601e4036c06d08a610c2001c04f198e314c129822f02fa05dc6538c5b0006321c2c886ab0cd6398465f40038672095c7548075044638cc65b82af0b0e168c22280030942332a117c253045e10e4734422f84a63b443328dc91b2a321c70a8079996e126c65f404f809e116c662404f809e01e42bb80ff04c23a2203ccc9b190e001c63d80ff01fa099c22f8e5a80c7110c03c404f98a6018c037806700e601c462d8c0f196e321c1048c7b193600a40818177009e002c11c8cc508b63a9c25e822f194e09947478bff0b320bdc66581230d521d32117c723197d018e6298b93057231ec7518c871936018c1338265181e329c014822f101e3192031c2b918f60134662845b19362e4c7518c871b2e32dc0318e6f050a10d466586a3046e08e417044358b323a3a170cc0f05bf38fc65342b9997e08246438cc51936116c71d8c0f020209141648e9b199232dc2b5828d0fad08be0be8cc51c4a314a104cc9b000f001c65b82e1181e10d46578209198e08bc61f879519960aec07a872b186908be1708c0f000e32dc21a8caf0412331c229822f0572164439586a7186a1af416482df051a332221accbf086a30fc1708c0f045e11440fd8d0088a3001c65b82e1181e01b421c84471b16331a21ac2e1181e001c65b806d197e15742198cc685c30b8465781d9086a331c1708caf0ae208bc65f86dd1bde332c23d8c32886b0b8465785710056112c70842e1805601540038cb7045e0b8466385650b1e10d43a68591199630fc1a384391c2110d601586a50db2364466b8bcb01ce10e461a82c919910b866628007196e11442bb859d005608bc371843518a6316c03e81770cce203c6c88c43199507662248cbe800f154c0038c0f088632fa003c553000e02f6657843b197d001e2a984391aba165c031822f00821a642bb841d08ea12f46628e131c4a3334629803503b21a5c34d86d90ce21af43b98e17187e03d40338c35051602f4003869d02ea02841348ca706c20b822a9c6ad0aa6303a356ccbf0056357411786ad19961f4c3338d911885357666385651aba36bc607802b1c2136be6ae85538aa632fa6aeccc7088232fa66bc5650e5a16c23a8c6d901ea164461f45538b2e08bc3a88c3f19ae331c2a98d0181ea30d266bc22f0d5a31963018cca9887039c619c5ff19911b763e98de10d1516b62c4844d044a3a9465b80531cb2316a215c4990b5a1cbc3968d6d1b9210aa0c2cc53030a1cba0c9c6dd032630d40218c52961b116c2308caf181e11ec2b4802d00ae2c32370c1d303a213fc3704bf189a62c4a5f6c00f001605ba5c5c03f1d0d154e1238552835f06bc6a7839897031b0c37c863896130aa45f8849080bf0ebc6d8402580be00924aec64f1c151fb628a8b088f4f0eac5f645c380aa37aa0fcc5c303f11a2e02a8e088cbf0f7475b461388c234022cac25d1c89126e220849a8aeb15d46fd43ed873a16521c7cbad12b90c9636b8324870f0e1c1c74025847e0092186c13706190cb61e083ec84930eac19641f986ea07e20d2c24903490ea61ba8b8085e30bc430943379c3a39ec66842b59b5e14ba158c0d517150a9e2a781e30ab207844b9809906e609bc29486350c061922151cb3f0f8607940f082a3054e0aa469b83a9078620143f480b10ef61f741e582db177a0d5c15887a712e61fb2158c1a70162078c0f086370e9e1a04345875f1ce20bec18186c905623192151cb3f0f862014151839303ca078415280b10bae07940f0868d0ef60cdc41e42a38fba07940f0868d0ef60ebc1e582db1aba0ad43d383bf05461fa46218f430ee10ad61e5877b075e069c2eb81e303c218dc3d68d590ea61d741ab865f186619643f482f906021b2415882b50c02335a6aec5d700263572346c3c30d19) (q (ReplayFast.packedGroup 6 0x946538001195e3a7c1328c53098633345f78c350b86326a012c005190e01540008caf005a2e445ca823d003631ec01380250d4a1aac6b6866b0dd6020c662817502fa05ec6298c5b020a38dc26a8cb7199a359c6df856d0a46100c716846b097e1c2a013c00103b232ba012c005190e08f402a8001195e00b43e88025196e009c62d8e371989009e0028c87047a0004657802d1cfe14dc2c98403199617fc664847b197d00960028c87047a01540008caf005a374c0028c87047a1c4c6b38dbf004a33242ff8ccb0d16326a012c523000232bc0168b91172a15a42028403096211ac387865b09d5006e0268005800232bc0028261181e07640008caf000a0984607802d04be329c64d825b18f6006c3338d911ca2012200dc01b18a60004657800504c2303c016825f194e326c12d8c7b045a078c7558cc1187e316c0218cbf03f630d200dc001195e00141308c0f04be329c12d8c7b197e11240d24005800a303c0008caf004a314c5c98cbf0892006c65381a518f6009c0388c4b1c85009e00280fe803700146078da718b6014c0008caf0892006c0128c53006e167c03f86671ada130c6668e0d004e30d45f78c7b13b6332466285ff08aa326c6658c03196d009e0008caf08fa1dd42008c7b097a0c4c313401b800a303c0128c5302fa05dc6538da718b5001600d80fd003630d45c98e7318f601ac3a28c9b199632fc1458001195e0014015401b807601ac65f8027003600ae2198cb6803701ac662846119de02845c98e7318f60094629859f194e067400d84611c1a3332013c06b004e06346624027807602842308cc480370004657843b0036090c64d4025804a32fc0008caf005a11240158c5b00a6009c63d8e9f1d76329c666817b0ada01fc3338d6d080611ec23e8cc9054230d2013c027197e00ac62d804b194e014c0008caf089200b40288c3f0e8a332c1128e57196d01460008caf089200b404086670cca35b46e489db199215cc2ff8ccb1c4e32dc0b48cc48097000465784491982199c6b689db00931814664402b8b3e01d40158d73196d00ae5c98075009231ec6d38ca7009600046578cbf0892078c02b8193005630fa012c025181d013e23d8d85178900ae06f84e6804b184c662400180020094015403584ce01e2012c035004a303c22e8cc48097093c64d402580020094015ccc71c4a3312013c24519350096012804f006a16ac03d800108ce009c2698da918f500960128c87009e32dc01a84390002102c65f802718f6012c0e7807100ea329c61f8c5b09361b943ea4027809e1e0c65b4025804e009403d8001041231ec1888f090ce9009e013866b0e66090401a84390002084466685611d8d009e03c8025048200d421c80010b0a0c4464d85c3186a009c204892902ea0212013c00100a236a2012cc9b006a10e465382550b5601ec0008025186a009c64382710b1e1cd42e18c7b0cd63aec0f44027804e00d421c804f196e015c4068c7b009601c403a8c3f18b605ec1174025806a10e40008025009e00aa012c5ab00f6329c64382710e6a31ec0f08ebb199a1584012805b18b6010c61f402b996e329c015804b00ea316c0bd805d198900ae65b8ca701ce332c2c682550b5601ec63d827300561d1461f8063197d012e64d8253009e32dc02b858d03c600d421c8001172616140e78ca701ce332c0258c35004e2cb40408cc90cd62ed43998e55199a084418a860d0c160cc4323829e809732dc03d80350b56012c62d817b08ce0176129858d006a10e40008bf1197e332438c8d3e80970004025810500463314269818900ba36a20f4c7331caa3332073c25301ce33120e7c2571c9d039e02b800109a632fc3ec87250abe30d45898cc880fb094c64d404f806a113c6624035998a00043948ccd009e00d42b0804b09a612ec7538f0f193611d463d8cc9051a0c0c0f6869b1b221cec3978b030bbd01e61048c7a809f00040278c7b1d4e01462698cc4809f329c01a80010e5233342b0804b009e01441048c8704ba326c607802b198a134c25d8f0f08ea3324073828d0d36364439d872f0bbe14e42d8405d8f6636f2028c04f009a097402e8c0e809f013c6078209190e014402ec44500b9014601a89b4809f00042ca804d8412321a01ac001045a00d4653804d18f6093411a8c0f0b2a321a026c5851c9d00d6116800100960954125823f181e31ec6438b8b0b0a3a9c09d82068003000464d4029893630fa001ce15190d000601a8cb7009e331c65f8441009e331c0018c7b009a00a40008c3f00ce331422e806d1c2633342b08035196e163402885b080db08b412882de80a3000c63d8585005233146e684bd08ba000461f8067009a314c397872d0cf2014410380a11cc60bdc0ba80f518b630d4081802f0245014636c804f198e00a46628e13199a15840018c7b08ba364c23a85851b9a12f401a8cb70b1a01340008c3f18a62e4c116826304b2329c64383051a961d447038c5b186a0c8c0c6853d02da33240e784ca806b01b4014c04f198e314c6078029006a01442268cbe80a3303c6438055198e094c75a4035800631ec0008c3f009e331c629803519961d1412b8ca702fa094c65f844d1cd100d60278cc704a600d433587331d8632fa01ac04f198e000c63d8c53197e094c014844d044a01f40428cb718b605f47548ca68007) (ReplayFast.packedGroup 6 0x1aea0c4c5f918910616284808482f70fbc1f88b8316f62dd422784f082ef11bc010414d82b226640a684e882d70fbc1fa8f230c3637420b4ce7d098d059e1d783671cba1b0a067c409019e18544c884d90bae1ce46dd41478db617743ad86f1090905161d887b68273133438741178c5a2f6a073c5b908d1033e28a8b511ce204343ae8b9d0dfd02fe79187050eba13ec71040bd878603446ad40a181420d741b08a5e814321d41ac8886810b01b467480ae81070494036408194ea2bcc30d8afe80ff01540ea407d81e20b42008c011035d01e6008833680870044021407580222ec2036c0110ead01ae00880ce80c700441fb406180222c1a02ec0110659016e0088a9680af00445a040558022059a029c01116bd01460088b00809f00442f3404d802219b2025c0110bc5012600885f2807f004409c403b8022179201cc0111aa100de0088d4e8047004415640218022156a00cc02300230064008822d0042153c30281e10a8e171c21c860318ce00dc6478c95192e117c22c8c8b191a126402740378022078c0f08c6718fa08cc6004031837a06fc1c984ff03a9008600882a305ba0b5c59f87cc803300440f081e31925004600880210fc20064151402180221e8c01d8021005313dc648402183c6078400fc5c50f55006640282d90fb900460f2803703c21a342aa85470032007c00885eb167e0122008c0390f4600dc0108c95191e00c400880288063008464a81e118ce00dc0d98c31007e00c40f7847f017d00462a3801101a6171420d8c8b08f6207201fc1e1185d008601c87a3004200a60f081e304de02742a7801909ee3624409402180721e8c01b81e3003200840f3803f04d20a8c63480290ec60f640b5834a80531bb4014404981a603cc07e403f8032007c07f8b3f01e500e63d18019003e2cfc67140378ef620143d18039007e00440108049028a1fa401b83af03c2319c6278301022e0c1c5e3877080930ebc01b83e90da61a0c02483bf194501261d7803707d21b4c3aa84070c2a306201bc2a305b200da01fc80500721e8c4b9877b007e0d5c0f083af107a2ef46ac8bf710161f0a01fc3730fe500ee1ef82a680731e8c01c8b3f0f961fc201cc54f03c600640f08039167e1f341e987870a5220046b98d410ffa00ec1b7826d0b8a1fe42118c81056e323201dc7690ef2078c00880210fc62f4c0a28117056e313201cc3cb006f2cfc3ee4035895636ca019c3c1090d00b674b8d9a805702ec5a787608053151c00880190ab2007c3118d79028d009e7768f22804b0efc6af401b83fa2d9a003c345067e0e9a002c10300b2192a001c0590146194a000c005198e00046578003088e32fa001c025190e001c00d8c0f000232bc01680270e6619ac7558c3f00e2000c0028d7108c9009e00380050a6a331a012c01b181e01540008caf005a001c2a68005198e001c2c780010bde32ba00dc003000a331c00d858d004d006e0038003000232bc0028cc70ac616c43968dc9197e1ee461a8cc508ae32dc24d801a800f00940038c0e804b001403e8cc6800f00146638033000e33240128c8700d600a4665822d000a331c5c986df0afe00fc2678c9b186a081c72082bf053209442d48ca7196e2ebc1998be316160b1c61f4025800a00946634029993608b40028cc71726094c11d824704a2303c6438c7b194e00fc15f8228800f08b40028cc7000232bc64d82530476091c1288c0f190e31ec6538007186a1d0439e8c3f0e8a332a003c00317260a741148ccb000e009e65b84571989001e65f8005198e1624000842b195d000e0028cc7000e303c03e800319361ccc335872d0db2009c65b8001195e001c607802d000a331c7558c3f068e37f466585a90596321a013c001195e001c6078005198e1bf4662872f1ada393425e8026800700046578005198e158c6ff85b3196e0014663858f0005009e02b87330cd638f40ba84f4800f001c01589b4800f326c0158005198e009c65b858d000e321c0008caf04b2097463d8ca700521bf46f881848053096463d8c5b00c20014663858d000232bc61c80390ac62e445ca86fd0f6a1cbc3968d6d1b22372439881f1179610b423584b1186a148c07a80290d9900ae0028cc7005600ce63d8247193500ae0038c8700d60014663803f193601b466240278006001e0028cc7000e009611d8c9a800f0014663858f000232bc0038c350f7232fa00dc0f5187d001e0028cc7000232bc07a8cbf1936157461f4005800a321c03c801b004e001c6078001195e15e401f8d9d196e3314230802518a600ac0cb8dab0142171c66680670b32130c61f86e7199500ae0038c0f198a383c62d8461003600146438ca706a20ca45444025800e303c6628e0f18b6118400d8027000a321c74f8ca706a20ca401289a48037006c013c007181e001401a8c86803710e400d8c7b0af2009c71a8cb6804f000405e4025846e326a003c005190e00046578025194e009c21f8cb7198a326c0038c7b0af2205a013c005190e01e40138c5b004a329c0028c8700aa0004657802d1d3e09946298177193608e404186670cca35b436c84c30d1633346658bef0bfe30d40198cc8804f00946538cc5000a321c71b8cb7004e006c63d857904ca326c11c868b199616642ff85c719922c3465f4027800a321c03c86ab0cd61a946b68005190e))))) (q (q (q (ReplayFast.packedGroup 6 0x25b45ad8a8684871d3c3d680b9016a17642ed8242855b0ebc69881790f6d079649683b10e3e1c9c3aa8661029618fc15681e507cd100e1e584028867147c4bd442b84f609f423944078a4214c438e8d3b08561c7c3aa84071b7210b654386db13c510ae43f8db914f5002633d8008881b0efc43c840d04a5106e4ac8db714f9106628f852112c50ca61e98328881b07cc1be440b95c6247c7508a1a880f21fc4448f3b10bd0ff61e583f507f910163b086c313b1100e16c8e4a88030efc12943fd87ce0d844f543f986ae094a1fbc2db0d9d0fd61e582d917a90fce76283af0a6236cc38f82db0d06375c05882a914da07cc4de43f1875e2fd21f7c51f1e7627d21c5c71f0d0636321a9c9030d86297a09cc3b102710d4601b8d54827b0f0409e81bc8697236c1968a60868f1ae40dc42538eaa094a1a2c041083d094e77e82528683147c77842a598da0a9215ec5c1004107d600781f505790cfe1d0810b18d90ce661b8d54866f35bc18e433384de38e46bf417182e2302a11ecc9d181208f46414331855615fc15240c78032031c057432d876e0ed4482432981ca0b82191c52f0df2197218ac27d0bc10c4e28f846b0952128a188c71f0d062fe44bf4309974e1c7a183c71f0e4e198413943058d1e34ec368827286070c0c182843d18190c1665a844b180d0c0e6548cad088a3012180c3750bed021e13c808685eb037c170c521163902b62e880ad08e5028617080a115090b86050887b06ce296205fcae314d2224c05f8ad885bf2a7c1b088a885971d1415b42c794be2b2415fc61b15750af617a854b1c650ae62548ce6856f0ba41aa40bf823602fa047c37503e6023c79f40d787563462063c0c701ad0ab6429882b12ad0a9e30d89708547186c4ab42a191460a763618a7284a3094445140d781ae0062148c60f02120ff2146c72707563472145c3d51e5509ce1d88ba70f6d099e1a086110b4d098e0998e8284c30ed40dc40978b82025c36a4259881a1242123c3c3199d082629082088487090c12342578a3e2aba12ac4ed019d094e3418d3884a30d9c539424f83e634da018c10b003100160188004800700c4001424d8062162a004c0310011092e018864a848f00c429f424580621932121c0310cad036e2f480db166508fe2f48b32847709e41ed81ad0a52197c2fc85fd074e358c30883410c6908e628f8ae6846f0f2c524423588422c7c1b787168467147c488422f8c4e330a114c51f1129089650a8d6115b9084e204821189ee1372104c51f12f107ee2798c9083e33b8c24141ef841a0d7c16d8cf283db177401541e98e920c620f3c3cd05b237046db41e586ae12220f0c6810ea61e943d641d980da32820d2c5a5034900c60188837034e0fd41f988290a3e334c31b883e834b35cc21b819380e60e7a0c2c3af02b214943ce417b878603440e24097812e17ec047801882d70ec41848b9a80f30f7c03c413183823cf41ca839301960304098416999b2034c28c80d9024a06120b1c3c31de900c60188834829b147c74241398db60b6463940318efa05340bd80311afa070479e83950726032c060813101620fbc1fa83f3027220ec40d878d0f7e18dc0d485250bba1b2c37784848273147409c8193107d051e0ae816300d904e60a38792826312e40f1805303a100c60bd814d027200c4098812502d605a43c9416b80620494098810d07de0fd40d284c70e021c1c0a3813303b205ac3f341d9824a04c41f88d81029e1e3c0e1c1e30dc106963c5816983c63342018c3f507e205a441788330f16206428e8147037a00c41e1814f0f7a13a46b486da82d305a441d881b0f1a070c0d2880283870fbc1fa8f2f037a1f9c1e1861b0f7e13146e78714834b0fbc1f980b10196030406880530f7e3a642ee87db090a1ac479c416982d21e4c41181a5019603040e741a587e20fcc0df81bd006213fc1c9814f03ae037c41684a906a505a628e83f507e2051c79781bd078605a438484e9029e00c40b5878482d30fbc1fa87030eaa131430d87e50db61eba0a3c0b10196030406881cf07de0fcc3c081470f1104e60a6817b027214940d483ef07e206943e483c301a206f4419810d026207640b441a582f605340d281390a4a078438e8823038614b20f0c52503520fd41f986cb03c20fbc1f88b7916fe2e1c58d8da9089e2da46c18291171907861f783f1019607665bc8b7f170e113c20c41c3895220b20d2c83b027314940d483ef07ea0fcc31b81391e5e193c05886cb0dde064c3df81a5103504e629281a9032620bc09c87e6829b05ec28c863b01a6351c0e18cd901b20e541c98125030a05343c6883b03b220bc3f381a902710536086814d03c220fa0c2c1c30726078c0e88dd502be061402941e381da03a400c41e187ea1e2c3828784829b147408683ef07e206a40c9883302d22de45bf8b87029a113c4e5819517ba1fda0c9c637032505361fa83f1029907662918826827318dc1f783f507e6186c09c416987de0fd41f98168839f014c70f417b82f61db2042c1af07ae145c0e881d702ca14240368085031906be0768f4e83270fd41f981a919a505ee0c988370a3a201c41f83ef07ea0fcc31b83b119a606bc0bd8b75170605e42698b46835f0fd41f982b507160e3466941a58bba12120c9c83707e20fd428e84e90cb61c84297418d8072) (ReplayFast.packedGroup 6 0x261c23f891a82ab251c23f88e4800300040aa81830302060c28e852f0e3e1d540eb86ed095213cc65c423b884e109412142358db614d43ae422b858a0a820e2c7610db6246a0aac00102aa060c28e852f0e3e1d5438e86f503ae334406f83410bda387c3c88b05045612a415d8a30830727c4557814d15850556560800102aa1474297871f0eaa075c25484c3080e11ac28e84a9098606a474e838d19a612c4297871d1a761e6c06f83ef070a2af42fc8517099e378c2ab41818a3a11da0aac00102aa1474297871f0d061d5420288cf1209055648089f11ac22b0a0a0c8ad0db62302097ca0715d2358448840f78e3a1c7c69d8683028101a6165812e800300040e28069077e034407b81519c3e33445f68023037903de0a882b7053d01a600081c501ee0b0c28e852f0e4219fc38f83bf04761c5c194815506ba12a41a981f31c3e01a41ab818080d301a41354181877e08ec29483df0306060403d810d046a166c3028603132e363c582435386520df41a98363030601ec11e435d91fa103455a4353935e1034462432991ee103454342c392022abc28f8e950e3e103456140f781ee0ade1ee8b5504f20efc2ab8f0701d6004401b8b5916550a7e14f8b5b12d503de0a8851d056e14bc38f840d01ed0a862a48b04848b2894548895b045f12a419441c580020a84122822f038a0f0c0688d5b0bae09e428e852f0e3e1d5438e8d3b0aae10d406f86410f360edc4a7429f944214b44ac41c58852034428e852f0e4219fc38e8d3b078603dc40f83990a2e0714086829f02aa0d7214fc41b144109161508151045f03441e18e1f18de2fb424c41518a7205420a0c2451b6e151a000c22f00020b0c13c8f0700210006117800106a61474297871f02fa03dc0688141073212c43aa851d053e0aa42eb864107020e0c74e8ead08d6258a14fc3d905d206ac0688141053e36a40a084f309010d4e516817d06a6259a000c22f00022b021ccc9650a5a28aa18cc7550d062ca2000c51d0a5e1c7c381871d05d20efc000847905960c6418b812f0c2a04341cc84c911fd0b2e0f982ca88f31474297871f0e3a0dbc165812f12060e663818683036a21e455e412f877e266c13d83d905d206b45b0812f063e187c3108b1900a217d4582412f828604bc02a81e3073d0b2e1df899b04f60f6417481ad16c207fc0fe805100aa2c14165839e8003147429787210cfe1c7c38e82e9077e03dc15b866906ae000215bc8dd0a5a22ca07bca330a5a25b2000c1a70eaa1a0c17483bf07b218dc3d6874f10f2175c23c80b103fe1b2c1cc82ab16c209ec028800109ca060c03d80f701e61ec403782b6845f08bc1504429929e14b450e422f98de0b1c279822e870b25ac2968a3086a7337c0728aae85430d4c15041b5834e12c45dc81b502320e121a9c51d0a5e1c7c34183528543240452d85390a65091648886c314d5086e150891883b709fc275412b97561bdc0de84ff0256078c0ed420f85d20dbc0f98317179e1e5a0bec0d107862eac0de81af025631b44cd417981a20dbc0f98d55186e09ec02b808b04363c5a032c51d0a5e1c7c3aa8b9b0c6e1c9c33086f30e3a0f2c6cd83e702fa05e430e8747048a195412583910852083c159806480bb13fc02e455b87420e5c18d45598dae14d6379853487e3279c1f888d68aab27445258d6111c9154e46b84031235153e57e8e8b153115363aa868305d20efc4e181f306de0c6418b8615021a2e6c698891a898f07740ef87f50eed11de1c5852e870b131c1c2847682a3259c0a88a808a8f22f4361895483b7074c0ed80f68a7f03c45eb8e988a7b12a447141d7956a1b6c4f6406387ae075c0ea80e900c600f601e81008a7312a45574537922623640a6891e8a6b3a545734225844a2bf2296c3d31d39078636881e117a913ee13f83970a2e071426780ef007111fe1d78521079a14bc15a847f1ac913d638f8683121e1b0c53444f1941623644f5851f1d2a0ebc278435d86ba0602278c72707920d8452a4389908227aa149c3ad134e0e24149428d851a3a5209fc09d020104b609f812d099d133607784cc89d70f546f4445388a610cc2984331878609e40688330843f09e4346404987aa06ac1e1827901a2356c1988da30096012410f44e98db62632273c13f025b04b426ec0eb01de006226ac21705a1134e53c86db13bd02f602580bc899f0f541688f53043a00e2266c21d05a10ab62908e950a620ab455944cb917225f46b08936898b0eb445644c392da3cec49a44bf8e3e1a0c25dc761127907c636d85dd017607c2149c76101760a4a14ac3bb0bba18dc3b080bb0d021a1c31e86c90d5e0a5225cc4ad0952222a251c4ad09522b32250c71f0eaa126e52886db13a912666fa81bc8917147c37c8e948127024c08044898b462d2215dcc8f197a0aec64144858a3e3a5223fc1791071031e63680c683eb002c0fa418587a206120ecc00f03b10d06254834088fb0efc790426386ea098a196c3ab065911861ea8c74864b0eb4192445d879a1e7203ac3bf00e9116e1e583cd128111661b08a8c88af0f2c1e6894888ab12ac56b42ad89520f34290852f1aca1c7c39386830cc20ab44894453895225ea228c3b10569113e16d88a088970ebc15a444596ca1b4a1f8c36107e110e6254889685ab0b5455384ab15410b5625682d4886b)) (q (ReplayFast.packedGroup 6 0x286c4ca875502962d342eb826706a305945a94349811a04021a1c3af0796017c15a852f05b20b7c393838910d10d0616c805e83a303541df85e903a10cfe28f8322867303a40768137063a0cd403580f502b6066202dcd471e5e032c060805a866b3d0c5f043318f4a052a194cb8f1bad094e129871e864b236c6d84319875a21aa17cc51d07920ec41b082b485e703542f48b08822b06b419a8115074d0bbe1e687ea8587034c07e42ab8c6618c401d8094824f3cf409a81268553034c7a142898c6e07846ac8289177905de0a7838682e7057460a407f87ae01fa04ac4911b4210440bb400f801e002c0b9408d812a023400c41d58af618ac2f54105820a379a0e9c14300f106760ce8199013613ba0e8c2a9055607f41ce827b00a607540e8850701da04dc19f405b80a6140427f81d503a60e6c07681e300b6042a14dc29b015603f215dc19901322f92156c0eb1ea50a7e34782f9003904a617781291e050a0e16e82d91339099e035826684df026c27681a284d7104c24742678922124c2098471003109363418dec848b14942938ae48437086c53a42438f4209ec09b423781d20264115c1370331043e0878db6843f09e411b895c83870dc410f415f84f208aa063c0d103c6070c0af80c6811f0dd404742378786091c06881bd1e6208d609284dc824f051c0cc408f811e049c23e422b9d322c541ed80f102b6057c29f80371e6108960448018843f0ba45d1421b922a2712047c279011d08261ec8d9f1d22122432441ff97d636da09bc127026e0062047c08f06a107a60ff81e90b05081e0f983750671077e09380188013002409141dd83ba077c36441bb821a06ea0fac7b104dd07962918f3483af12c472f41c587960b6c1af83e282fb05f421741b58d2a0c920c2c3cb06b20b9467d80f683030d640c2417d9b5a168470a82d08283040c126412f86862c9205fc0ad025e000405f8add028204ae1ef8529017a387c6688791175a2c445f68d45022b08ac14140bf825e000456e8115017e116455640bf8a3a02fa08ac001025e2a3205fcaad0792112c48740ad825e04ac08a8e1f1622334429483df025e02fc28b838f015a054615084728257000456e897702562ab2097c12f02a205f409ece1f035e33440b2806d027a078a0bec151025e013405fc001017d04be000890f00022b8c08a815100022b7431c87270cc21c7c0aa812f14060fd405c8a3a82ab0ba416583bf063105460008add028318e438e8d3b155a37744bb41158002045456e412f80022ab2095c7a714d1045627a8638821f34f407bc3ad07963b2a042cbbf1be901360d7808501d201340c68039072a032c03680551e0502d61e180d102fa04aa031c90318a22aea000c00100c602d429480f70a3a14bc38f87270eaa198436d83f50a521f7c52840f78fbe2bf42018a48816b02d428e852f0e3a1c7c69d87551bba13a205ac20900cb08d457e406380c6019400080b5142a03dc28e852f0e3e1d5429487df093503de28e852f0e4e198407b8a1b07620ff207bc51d0a5e1c9c33083cb10560fdc38f8755143626542698b9b06de0f0417486151e2a2fa403c40b5942a1474297871d1a76377449e4063816a019403180bd878603440a840638a520f0c0688063037902d605a800100ca1474297871d1a7637741e181ab01ee02f44a440f78a3a14bc38e8d3b1bba05544c640b580ca0f0c00080d1016a387c66881bd007a008a05ac2090ab20f0c0d580b5149202f613c83dd043e0cc402482b7010e17e478382cf0aae07d41038c5f04ce0864075801905e602f205ac3cb07ee20ac2a789c302f229ca032c0f70a6e000407b810f022a019428e852f0e3e1a0c3b0812f016902e629480b8825f14a427880b981e217e432f8141073d02d628e84a10a5d019646d851d0a5e1c9c3308b9f0e3e1d5434183cb07ea20ac20587c11416236431b814b0e9e0c8c23581a71a621afc2ed85d9017202d403241158a5204bc28f8e950e3e1c9c34187550cc204542aa80f1073e07141f885f90cbe05061688f49069104561128552821f03dc000810f0a3a14bc38e871f1a761a0c3aa8ddd09760502087c12f030208242548f3b142900862fa802080cb043c03240f7800203dc08a81b503061474297871d1a7637744c641b5822a000407b81830a3a14bc38e8d3b1bba22fc28e852f0e3e1c7469d8ddd0d062fcc36183bf12ad045600080f703ae045452883cb123e147429787270cc220ac38f87030d061c741d781b507ce2bdc53c806905bd045600080f703ae0454473851d0a5e1c7c43c81e5059610320f2c51d0a5e1c7c34186c3143d045628e852f0e3e1d540a585d7173618541d887270cc20f2c1fb882b07ce0d5c08a88f309ae232208ac51d0a5e1c9c33083b107960f9c1ab882b0e3e1d540a585d90bae2e6c2b38e8b0c6e1c0c34186f30e3a069c0da8b6507e634c46eb8dd908d6045408780b5098e334c032c4b300c9075e28e852f0e3a34ec6ee898d0a3a14bc38e8d3b1bba25240aac51d0a5e1c7469d8ddd0e4e19841e583f703c903de07b818302aa12a457341838bf220c20aac2390a621c7c39386830eaa198411b8afd0762052c1f385d71232086c1ab8dd881ef03dc24282ad12f103de38f868301ee0adc2a3847f123103de0c087270cc23a2c38f8155048a0fdc2a680f68303) (q (ReplayFast.packedGroup 6 0xc8e129896b064633c408686ed06c225fc344852f0e3e1d540a585d7130a0cf41ff8e1a86470d841298323117e1a241c3852e8647094c34488bf064625fa1b0c25313190d7e43b885d0db621f21a8c84f10aa1b6c42540c5817e221a057c27f01d611c406280ae867b14bc25888248673395c233403b8a2a2e1426c848d096a00ea19bc4431a4906ee0dd889886630dbc2854219843216f4138432980ee01e2129c2f70f22083a0dec0570379083e00b82310532083c129885307961474194852f08a2202438f835705b60b643aa886902962e6c2eb861509ae2162194ccd501ca2262129c887041f0a6411880170a5a0cc41e580bf0a3a083c37686390e3e1c9c341866107ee094c2f4832902c222fa194c92f06522302107c331079602fc28e86390e3e1c9c34187030cc20fdc1298d35041e26040b088ba841f0efc5dd88c111560be410788b084a7094c198c52d12d50c6628e8db110120c6211fc0d5047d0cbe07f80fd011201aa192c09104490c3e02181a085cf02fc44842e3956a23f46b089ec858b0ef4290871b1aca14bc37c802e82c3112c1ab816085330a6411883d30e36039457342c187a614841928cd505b2039450542bb87a6148438d852f1aca039438f88fd156a1fec34186b9005d0a6600b8984852f0354109833084c736c402f84c484b302fc4414257927a22fc750897684a70fd449e42378e36039455942318116287a109c09b020105861df82530a5d050617483c102663cbc0a382ba82270f341d88521035218dc31c8e0108a2359438e871f05ba05640ab875506da2e6c0a586c70c2e0a1c1734003879a148438e871f1a761a0c69781cd1a62375c08f81130005022e528808b002e252451883b1079a14840d486371c0214bc228871f0de61a0c3aa8b9b029618540a088e7022a1e944ea414186ae0f0409987991e2a0b8c514839106be0a1c4cf826313a904561df83cd0a4214bc22583f90e3d00be02c8141036d00260178008820b0eb415a408b943e005c1b18a3110de04141e080d319da14644a48521079a2944297845119aa1c7c1b580df0eaa267c07d814b0116175c7328056820b252423f88e680670a6414b8490802f005c0198a30815714a41ef851504260e3a00bc0170066297a02ac2311c462e9200bc03300aa005a03cc1a519b62c1202ace1f19a203a4029809102b60d840b0871700a9018e668852907be02ac1628d331609015670f8cd101d2014c6428091029e037c1ef81ad13ea2a144d68ac904ee0f3c10682d705821acc35a87550d8a01541ab832f0c5e2c1430182c5061d0156668805b120627d46f986db0f5a185419c8aac802f00cc4438055077e0f7c2948bad016a02fc06a82b10bd23bac0f981fd18da005c1a84055910e015408a80bf1206095c38f82111591015666880e907be14a45d68e1f022a02fc031816500aa08dc03586330c620cf401d8259092210547538105066d018e2798e1f17da01e4031411599a203a41ef8529175a04521c3c2110e3d0d46559851f0a5e1c7c3418384812b0d44035809484af18e412b852e8423145434187550cb21d3c73882110f59084e28682128287050c63542138a2a084c270438595762b2432e89028707127c6c0433f8d42181a19cc5d70671091e2168a7a8377223c36d886082d314543f68409166614340dd84e081271d5434183bd0e9e196432080b1021a175c24a4033812600cc50f40ad81a6336401e8078812700cc056809302d229b447980c714f205344ef416994d205a44794093875e387c66880e900a60f2c1ae8a6d0a3e29a4254848518c21c7c16d8683037202c404989a2818f058c37b8247024a140c06342679306230a056c03304ce02b443a426784ce00cc1e58a79076223cc11c8d350686277a133c03310ea29e419f83cb047229cc31c805f0e3e0b64341875513be34c45cd80d50bd2043430a8266867f29b419f8a70866303542f48dc7056102561558b050bea180404a861f0b6d05563418755066100ce0aa803306c628ec70f815b07be14a45d68cd101d20064048805b11ce0d845288d6113a90d8e4378001147500ce1ae803302aa239c0aa83af10de08e4528852f0e3e0c8c3418755148a06e46988b9b02961454108c0b1021a18542eb8493166608421b0c52907be2eb416fc0370201045609e80570a520f7c5d68e1f17da2d9c66883c10dda154408a8b42846f14a41ef8bad1c3e05940358cd101d208dc02a4267966608446d04237960a18045f3810082c30f5c174870d06e2058428281af046d096607681e300d609620aac52907be0f2c133815519a2387c5d680e902b600dc792805282ab02d416f80bf112622a444b8849045212a4298871f02aa103216fc0b505620b2c11c82df1092247c48c82f911f50b7e1d782b50a5e0b7c206871e802f005c599874a84cf0f2c133805b168a334470f88db0e2e03a4029835d06c20d8c48f891311b20534487436399a203a470f805301220fa436986831c56375a1b0c2d905b632144ca435d9c3e334407480530122056c1ef8529175a0d4e035810084cf099c05f8893115221a40a6889684531474114426784ce08e401983cb11b623641a1c2d91b61099e1e5823904ce017c29782d90e3e286c4348de5142108e628e823884cf14541d783cb00be0ad4297834305b20b6c1ab871f05d2) (ReplayFast.packedGroup 6 0x29fc13b83cf052a2af2091c01713e219f456140938126387c0a78cd101be243c48980e3895211ac295871d0dea1c1c2528b7d0add038629e88e081271474119400f801e00546bd80dc80d711cc2894031815e0cbc077806b1e4a0062004c71f0e4e1a0c33083f512c1000e00482f700060a6428e8017011600c44c683bb12d60f2c1a1403185ee00240184059845e282a004c059005216d417b80030532147429787270cc21c7c341808b07a635940ab871d0e36038c07080e500b212f4014817501260f4c17b802902ea235435c8169036e06e43e3800881270fd415d405985ee000c14c851d002e022c02c80930a5d016617b800301160f4c02c82990a3a00a40ba852f1aca1c7c39381590eaa19840918917123e23640898902824704cc66c811f048e0fd44f5405985ee000c14c80170116016431c80938e4e198449e83f512d5016617b800301160f4c0d9871b01ca0b0455940318006005c49e4003800600a401887910b6a22fc01480310b6a000c3c8805901260dc4082898d130a35844bb82530e3e18e2049c05901260ebc01480310b6a000c3c8895f131a26141e4851d0c72098c38f86830eaa1e94320410384760c4a049c0030631016618d8003805200c42da80930006016408181050246232416e8808824700a42da891e8207024c00183cd005200c42da891903f223ea02cc003005200c42da88d88007000c04983af079a0bdc0148031035212f40ba810302460f3425e82f70052028c02c86d11c8e2d4a091c63703c20774162410380520264290852f19aa1c7c06f80b78d063cdc6eb400381260abc17b802902ea000c50d4059879a14840ba80a30da21b4c69d86831a5e07346988dd70ec2037c02c8103016202dc059812301f619dc048808904960064057882081472f5416e89c8812700a401885b51206028c10c852113ea2b242978d61005200c435c82e906e22edc09d871f0d061d5431f86410c2a1e940498b31154e2aa4276843116e62a82147c4230625028e01480310b6a240c17b80290a4200c40ba852f13ea0ee429084bd0e3a1c7c69d868301450a1e3418168843300a401885b5120600c40148375020a27d42908ac90a5e35841dc84bd02ea0bdc38e871f1a761a0c3aa81b9036e18fc32080b1016e02cc30a85d704322e5c1e8833514f500be3e0802e814706e40db80b70166028c10cc1cd0396016408181230cee092c3f781590ffd05a669d8637035207340ee802e820b0dd417482150bf62edc642801901d6263a051c3d1150900c605180310f2200a410c811f02d23394344852f020a1c9c33083eb05ba24f20d8c37507820ba42fd81b1176e2e2400c421981460c620a0cd210331028e0148031023e05a40a083cd01462a6431c87270cc227ac5ea82dd1351028e1e68521014607e60ac8d64814700a40998cd9014614c457384a915b9028e3938661142a028c5ea4141805200c408f813319b21484560852f0e3a1c7c69d8755028105a679780cb026633641ba8099034613bc2e281f90432107c0b4898282832664123411f86e20502051c2dd138500c6018831b050e00c446c82f700520abc0ba89f500070f341de86370a4206a42978cd51aca1c7c3418755174206dc0dc802f0c7e1904001811f0146159c26080051d5a1cdc236846b0bbd0a1e50d80318f2200c445f828700621e444b585f91ac20ee44bb86890a5e38bc38f86830eaa37b432080b10bae0a3c1408b630922181c1f4865f0aee0f24028895e850f00c43c8898c806300c448f89030a4214bc38f87550776190431b871d1a7606a41e68e0119aa114469782dd050e037c0a788c90d920cc419388fa806300c41dc85210a5e1c7c34187550c821e947008ded01621d84290852f0e3e1d5432085d70e3a34ec0ddc5f9155a0a045b186070922197c2bb80511a5100c656485210a5e1c7c3418bb3021a1c7469d83cd19aa112c69780df06ae053c1ee85f90646155c15682d107420e5c2ad8c370376085c5a1860b03ee00c2191c02906e20ba46b2871b029e037c73c8557072e182218bc137062d094e3aa80930c2a094a18dc79112790c663c8896a84a739c46f988ac820b249c490892507920412120c15908b9076e2718e330b3e119a0ddc20503760c6a0d8c1b103b506ee2a0800b1c6505a67298464829b33e460d82411a0d00a601482f7056e083a064c029077e0bdc10782791dd602fa014c029017e0bdc10782290bf2094c297871f0eaa03240b488870376335406f8f49029a0c64404814b10d2177416e885686330f34435885b05ba0c620a6c891114a0534432416984a600a406480bf045214bc38f87550e3a34ec1af89991145032605f82290a5e1c7c3aa8350805300a417b8169097a0324376888711521dac42483cd0589032601480c882d300a412982f710a6221c44e88a31152044c43440c984a6214a014c2f7041e0c8c290802908fe0f340b4845116b6335474e8d6506ae0dac06f814f123233c406480571d5e26a42fc84d482d30c8c014847f05ee083c48f8cf108fe247c5ad8cd501be032402b8521079a35940a78a9f05d23c9c1ab82b5075a286a014c3230a4206a456486370a5e1c7469d870700521bb455d8ab31582054c3cd838303c900a61918521159214bc38f8683070a240c4fa8755077619042eb8df30c2a1a0c3d281690051)))) (q (q (ReplayFast.packedGroup 6 0xf341ee851d026a0eb40e086bb072a0e5c06585f90aae125c07a84b70216053c22e8357028100d601d80350a420eb4700806305ba02644e14035801200ec0ba80350a420eb4700852f05ba1c7c3aa80630db602644e4403595b20f3429083ad006a33547008d65056a037c16e82d9029e05641ab89b9147a142c547403b807e2614001803f00121474297871f0eaa00ec4c64063879a33546b282b501be053c1ab8e7509de068202ac6db0bba1d6c378848312f500ee36d8b9b054e254201ac113005f3a0431c4009800a121c1cb8cd9024a0364069863b0a3200fc00484dd042604040448f1101e50056151863e801333ac11280f8800b00240028014801300bc0028009007600d40018005001200fc20c802f069611d402a852f0e3a1c7c69d86830eaa0d1c32080b10bae06ea02ac005159100ee002800900762b246228aba807700140fc402f800a092a004c903000b001400480df19a90026017800904c200fc01d80bb12ed0026017803f00ee24f40f1803f00121a2413386d30dae1a0c3798d311bae14c408680b100c5002600486d304cd00261d781a70d0601546988bf9128a26041e582d900122f2203bc02f000a00fc07580ef127a069c01f81e300ee1b4c3418bf912fe028c1e48157131901de0f1803f0d12035c03b8dcb014714543418dd70162257c15580590cbe0064284826a80ef372c341805517f20fac0aa898080c7098c146405982ba04a202ac683174e2fe44c0402f800a037c66a810680130bfc14440058012001400ac059071612145564009802a00240028063005e00d65598055154a094c518402f800a27d403185f905a20b0400a80090a42001401a802e80b30b8c553405584aa2b2201acab309562a92017c5310e3e1a0c1194015800a240a004c03f12d6001601a8015001200bc00280551d42016202ac23100aa01dc24289cc80ef0c1c4eb40558ec21a0c38f84851481001651d800513fa094c6db89f90d1e026c05b400594760f34290800305b20fd40f3876f166e1b443698a67102a047469d824d1a5e073405980050df61154257402f8012005401a802f0a420154117891280ab03844658f3b11d100be46988e107ea1b4469d8db71219002600a8035007e0024017803f04ae24c413b8942805f00d400a803f04ae2502004c8ad116e22bc00481f0802b00d40318003069617e41ee8f53005e026c27680fb002a03740238f50805f12f401f817500aa01dc290802f0146039c2988485095a128c6b089fa81cf1c7c18386830ec2286a051c175097a015401f8077005e1484297830715c500be290800314d200bc2988485095a298a017c3cd0a42000c38e871f1a761a0c69781cd0ec200bc4f0407792ee132c25f848480ab00fc15788be807722fc11d8dd6806b018c001834b00aa00d41e681b90136102427682c11ea211a423180e7007601dc2df85c50c2a15d43128c5f096a2f7c086821902d6033c6988a1b1aae028a0b5c1dd123e05a40b541dd8006233411888ef012623d20dcc03503720774172c5210a5e1c741838d3b14a236dc57741dd807e077215dc25314d907761188521000633540ee8932837306e44738253122506e646f88d1120e242c049c2d9005900d601f803509da22fc067898c806b00fc01a81b901261a24146853081271c7c39386830cc2375c0588f31124624fc15d83ea806b22b445788b9116a0f2c16c851f006901560018063069600fc2fc82d100aa14841608093055d0b1653684ab14c90b0604d840909da395c23142af8aae0e842fc82d11c2a246415783cd0a420ad46b2835702d20d940a7865111910abe00188ef055e23b202ac8bf00aa1a0c38f86890a5d0aee5d3894a855f12ac5ae428d92f612ac4b7427789161d82133c3f51291098e2768bfc84c300fc49e425387a6039425582e0849700fc4b54247860a36da0abc3af05ca055a120c359048108ee341871f08a625da0f8c4851171018e01f800303e21064297871f0d061d5411d806311fe3c8c482423b91d62764119c7c51bd907e60018a5e83e307c40fc8521012608cc290852e84671c7c3aa891f1e46245a10cc3d906a907e60f8803f020e0c44219852e83e3078c290809303c6000c46688db1c020b7413341e3807e06e60018956820f00fc45f40938a5e1c7c341805480c71f1413040558f8a375a01fc09302622d141ae8055012604c401f879106ba246400b8a49079e069c56e8a1503722bf202aca8d11f627ac54981f1153d01166c784df008e040201fcb4501261e44001813119a203a470f80530122018c1ef8529175a00fc58b815b035a0f141d381071d822c143018101008e011426f8333031e01544cf88c9132a14744d681dd87960d020dcc2770529055e1ac82888127024c1ef8529175a387c0ad806d19a23c940f141238006277a049c791002e048c1da81a701262d140ab8a95141a290c55b82e5079e0d641448af082af048c049879103720d740ab41b98f22005c5a2835d037207745028ea115a5077628e81dd13fe0a344f241dd9d422b620dcc9cf1446077451b4123922e024e0498791002e2fe434186d3168a1c7c31c81b902460d7455440938f22005c5a2809311ca235c47c890105b231dc48d409386ba024a0eec3c906b219ba0dcc0d7144a0fd44f3416986b223ea0abcad9168a005c0d389ef1456) (q (ReplayFast.packedGroup 6 0x21bc1ee85f9001200bc44e8853079a090443d84fb05a60b3c06f8215022e3382016c001004e00fc0018009005e22744298897005a094c16c888d01b621a201fc003109222a442983070c71009e00080ad0f22000c43788870006009c31c403581a60b0c03381008013000c454400180060314001803b112600242fc80010a4200ec00188a9006a21a401f8f3a806b000c01d800907ba00041e68d77007e0bd2004c0030076224c0008003005200ec01a8009046100d60008003007622a41b1803f0179002611788708003000c0518791000600ec00480350006015400040358152000c014803b006a21d4078803b0006060c2fc80b9073e01f4031814f0416092442e884310ee358443e4035800600ec01a800880c721fc42f88451ac22222013c027109100d6001803b19a2037c1b1803f007608a41968531006a1c7438f86f50d061d540db8111004e1d9c12c8881111239c430c810310fd009e1e580f9115100060018063007602dc000886510da220c45282e704a204e2000c00300c602dc000806309e6189c1bd80a100ea0d8c67f8d1505b20b1a000c00300c602dc66880ed007608a470f816500da224c70f814f19a203a406f8003017e009c1a48000817f2264071889e816f387c0b180d1007a37d2013c0271e76218a054c003014700ec4294075807621a202ac5171c3e0134668852907be2c44076838f031a02a40a8403f8872224a01ac03b1091002603180171099000e02a8003001200d413c855701be02fc38d40358006002413c855701be015466a80030012028c02a80750a4202dc01a82c70a5e1c7c3aa8e71159100d61ea82790136016401a803e80ab000c00482b7000600240af898d12f6028c4b58279016e042c622897f09da033c4bb848501f2155c1e4895f006a25fa01fc0fb059a087401b403581de026c276805909ba103c7a840098012015401f83d3046e02dc0018301001200fc1e980a301360ebc01a835701ae26f457782db08022daa06bc00901ae00fa02ac00900aa08c452f8a6d01af039466a405580aa028c00480b70006035c5598ac9045e3114556823f1575035e05182e50011017e2e2833904e101565208a310146002405b800314a20c1c6228485148a08fc51d4009816e028c00180d705ee015401f80090a3a25ac22b8301125a0b6c02f40d781ae000c08580b7013603f4079896a81fb0f2c05180b70136000c079897b131a03e4622848512fe08fc4bb40f9876a1c7c61e872681e7334470f810101d2033402940d78006042c4a48a31168a03e205bc0a3016e2b441de800301ae057c344896f04f20adc2ab8aa514ca037c1e68ce118e2073206bc0d7014602dc0018a35154a2b44079811514c903ce05b80a315a22a9456583af07a614846db80e50d1e2e9c67040e7850e1b4a06bc0b7000628d4552896f079600245a280fc816f028c06b800301ce057c3448279056e155c06f80b7017e0734170868f1a7612ac3688ab315de09cc16240bf87a20f3454240b7800609e42ab80df02be1a240c480bf016e1c7469d86f5039a0f345598ac1051e2ab206bc0e70006057c4b5868912f612ac29887270cc21c7437a8279056e155c4ab80df01ae257c0c48107017e108c189897681cf028c00180f305ee015401f80090a3a18e438e871f1a76039c129899915de045420083711509039e4b580e7131903ce0798a31022625ac1298ab28227000c6688e1f168a03ac1ae871701d2014c1bc89ad05aa024411e40f381e6044c15d8230822703cc17280a281e7000c079810b8012255a083cb45130903ce07980f90796028c07e895f130a0d6428e844a81fb028c1d7800301d608e415a836506b226a207cc0a314520f241ac8239089503ce0518b4508ae26344c2851d0c720c2422840e78796058205bc0b70a61028e00180a301c3204406881008147000c051809b0202035448780030146026c08080c3019a39d406f81cf122622fc15c89028147242400180e101460264784890e8147038400180a3121d038600184ad01c203ac45f890301ce244a075ccd11c3e03b40ad80371e85038625680031206244c07088bf01cf339c11780df0c8a239a070c8c9120600240c18cd1168a0bdc0b488e70eb223ec064c379089d01d61b88074814717a415880a3052e035405f8da103a203f408084711de502fe2f482b10146035473b40bd8c6e0f3429081a90756339c718853105661c7c39386630eaa19845cd82fb0f6d02de25684548167031c05e40a385e6080a000c0010971022e327811e80ef1484122406582ea0322031c2f7041d015617b8298807f0bdc045403b82ea02fa000c475000100d61d78c168013057c00b400581323d0c4c1830f0345000e00189f50006001401f84190a5e1c7c3aa86db1591001600180091559000e01d8035000a148471781230006381406b87b713d6285450d835706ca00bc4ca8a110132049a01dc261006b0024002803f006a04d401d80550d7602c4031852100c9018e4c389390db61d6c378848312f1015601d8035000a000c02a83ad079a147403b8a790482018c54f40778db638843ae4055807e00ec0028035026a1aec0588055131900ee0048add006a0eb40048005007e000c28e803b08b625dc5348241151a018e02c8135075a1aec0368089024e0d5c15a403b807e0014004803512ee) (ReplayFast.packedGroup 6 0x3c65e1836b06d204a2000c001024a050409081888003000408c80f084533a9c6fc42158a4613f20fcc63708d61b0438a41f185ba018a066c0110199029e1e08e1f07be01bc3c88bed162235140de80a70ba60a820f2c3b107760442037ce1f00de33420e7c32d02520ebc078409f813e2fea038c37519ee10840388dc28343309c0d081cf184503b607980fd01da358407541e18b3a3d1a09cc5bb0579046608c813883bf0dbc73341cf888230aa0d0c44d066d05e618f82e906f900961be802506fd050e1df81fd028504be07481ce800f001c79640c381d2334205fc3cd166a26ca033c36702361a42025c06303d600fa015c04b03e600ac73380c30f42077a030c0b900ce018404b4067856e02e40338027020a019458a805500c60b7400181e11a7617e464780c900ee2cf464b40678092019a05cc12302ea07c40fc8357005a0d9c01f80030c6e02e41df81f302f231ac1588027021a06e469881a7019211ac34080b703ca34ec6ee802f00d2015205cc17503e200b41b3803f03f20ba41ab83d9017e17e405c86511e562efc1cb83a5004502fe1ab817503f207c40168367007e018c097803b004e018c001802d02ea0fd405f86d304221a0c10e412f805a000c1d8863705d205d40d58b89078204f402a81a9079a0f646af8275004600ec16c821b01921a3c05b80e50eaa2f343178629005e3a4c59781b90c2a1c52011c2e90bf208543288461025e0b4401185828127024c06441558b8a09c205dcd61017605540d083c91779087600180270cba00ba05fc1b9005a009c05f806283df00b403a803b03de0192066c3bf074e2cac00d80cd043908962a08e0c8347033c10681a2843b0e545d4421b807636dc0644219819e36dc014404188be010420e400180020eca109c001050502060008080841f0004428420b80020d6a101c001182107e60008b3883e300045cc41e780022c8a0f1c001169507760008a2683a3000443341c98002274a0e1c001149d06fe0008ae08377000456a41b980022b7a0dbc00114ad06c60008a8a8347000454141a180022a720c4c001113506160008ab88307000457a41818002284a0bbc00115c905ae0008ada82d3000455f416180022bea0afc00112e90566000896882af0004442415580022b1a0a8c0011555052e00089dc828300044394139800229ba094c00114b9049e0008a76824b000442341238002229a08fc00113d104760008a18822f000449d411580022822089c0011401044600089f282170004507410780022702081c001134103f6000899281f7000449540f9800226aa079c001138d03c600088f081df00044df40ed8002231a075c001136d039e0008aec81c700044dd40db800228e206bc001148d033e0008a2e8193000457540c58002262a054c3af1cba2eea025c1f3077e35541218c6a80570efc1ba8c41061a0ea42dd82ed0095009e000891c803b00b4004c001015224740008aff001226243c88b4506ba2934608813915bd00260008af915fe29d42928009149a00045758a7515f200ac56f82850302311454d8af300c209544e28203159e05f416e81eb004d002600083cd15fe18dc0d382d9030a2a6c1ec8aeb1b6e0394087868f0d260d5c004801d0d6e05da015c001079a069c2ee8761052a00ac3408275149a155c69d850e817f35847508a50817b01cc66d40a9815202de0008af88153000401f891d142e0004054898902be2d140758a4d18222a6c38b80c9138902a60008aff079a02a452685f91e3a037c18289b28153000457f824715d5028e1e683af0f76117407386d0814300044f98c7914b9025e000821a80fb0004567407580022a6a033c1b10385019600089c480c7000450b40618bf20f7410a83731cda0d34167863304fe025c1f640558002262201fc00114e900ee0008a4c805f0004579402d80022b12014c0011561000e57f80018002000c0144001800229cc016803b005e02b4016803f00aa0d9c344852f0e4e19840a28001130901560008ac0807f00b4017803f131a02b401d403f805a2b243d38afc805f00b40178001123211fc762898507960f2452480b9153100be4818b81158100b600180011145009e2118cdc80430eac1b283e4802f380c76e81be802b39240cc400987a618dc0d381cb053e27da000c51d00020024013801700ca00bc297871f0eaa00b40698015129e054c5ad8e9d0a5a072452983c7070208c406f863f0bf20b4c27d82c6802b0004016851901a6002401380170a3a00bc297871f0eaa1c7469d806505f20ec46ee8b9b0296253430a85d707b2005470d8b630926254c208850d08de0aac17880210c9100b60168009004e005c28e802f0a5e1c7c3aa80650002000c4ab8e9d070218fc4758211058d00be004802700ca29e2016c009004e005c03288f308fe255a00bc0270f22005a013c001004e1464069802d076e002428e852f0e3e1d5432085d7092611bc5b18e1b0e3a34ec0568475005e25ac29681bb146100be28e852f0e4e198440f82f90f4e20ac4af897f08ae10442fc8060804f00bc0048b81004d00be01680090a3a14bc39386611702240c17c882b11f60f2c05c88e6805b2b24004802f000202b4016402f80122e0448f402d8f4e2632013c8bf0f4e240a004c003005221d40018887004e000c014851d00020eac01f80d3005a))) (q (ReplayFast.packedGroup 6 0x16e0b6820f18b1013e070801d0042012415b80e1000600740138055077a086c34786830e9e1964058810d040e0642024c02d000e038405c80490006008422b83b1007603243d48054808f0b74032402b8076043c0314025832e1a02010c0470172387c037802b004a008403680810c4e05941bd8ca4804b013c015851b000e334407a80e900de387c02381230a520f7c0d684f3032605bc021838f024a00c411984730b9a1d94012824f18fd013e01580b1008e02e43c880ad004e001c01681dd177900ae023802b015a009c70f814f0172048c0168685005d00ae0808cd101d2387c29481ad009e2c142f88193005634ac046813f02120034035402b809e2c142f8876502023344074806f1c3e011c29481ad00b601ac084808d0055013e0808cd101d201bc70f80470a5206b421b82910c86013c02d80070a9201aa02dc00d037a0274040862709f20222027c6991b320d12023c529035a2d1470f8cd100de064c0ad80e9064a00f414885490a8635341a9806b001a016c0368081027e13bc20b804e807b33440748e1f02b60c94037801903261d940238100804302d409e805b014d0036056800d00fe00f43c8802d0262016c5b68b710142029464a80a903d6044c08a810b029607240c084b10042148c33084fc815306fc09381830386058425880210cc2085407340a583aa020464c40a1820603ac07180ef01e603f408385230c36086201ec03d027a04aa03fc791002100f60918791001a03c401682131b69005e07c8111019e0b5c09480a118ce3b6400b8ee11c463b5c28b82bf0299003663781630dee034406384ff016a0034059803d00fd02566848d0f047e3072027cd1f1a4e08fc616404188c604942bb8040807303fc01c804f00e602f40f08d88812705e41bf404f809e348c614823f1a35018660f82471a19013e0278d1704863082027c2470149010e5888bed01b900e675c8d2b020100c607a8042805700e40158cad047632d2015c245048232a2008c213019e044416b80f8800f009c034802d168a018400880070192115c1d783e90da234ec0c4400780d22d140168061006200ac00380c48057009c0dc803b00aa018c0f681ff01cd004601680610022052401d401180c200b4015803b05b60192003c02b00d200b4030802700120f641748371009e001c6cf86330021001e1b883d9012618cc1108173000d024e1ec8b4900223a42027c3bf03d10046027863105d20f640288b190be208e2003c3bf06e20ba40f182270022001c2a5827b18da04dc0a18b42805701a4015801d00d101860168069168a002415b8031004e01840498061012a00b40348b4500120dc415b85f90062009c1d78d0307d61b4c03186830ec206ec0af816b093a02fa030c095005a01a45a28009020a0adc018802700c203b416e811d0226045c2228144812b01a40168b45001204141b882b70062009c04a81f101d901861f08060812b33f4049c06300c20f3406d80c50bba0a4a018c02d00d2024c057800905d20dc45db81370061024e034802d0126035418a85e907f60ac45b1858500a200241b8802b0411024e0348b45005a00ec00180550126018a018c03100b205740ce406980d21e4404a80b900aa073c013802d02461eec36986830efe0a7204ac069056e048c3c88027005a02e435c80550efe02da03dc1f100c901a605c8003024601ec0138069012a115c01f86c30d0234ec02a853b02ee36dc06b409582ae056409481710d8501ee01681af024601a470f814f02ca00fc01386c302fe1a0c01d807b0da603dc16f806280d301a401681a700c6009c09180950076009c0f681b9004e03dc36982d9042207ea04ac1af023a070c16c83cb0ce602a40df80950305069e016802700d21ae401d809102930b640314069805a00ec00181490c6e009c0d3812300aa032405b82cb00d2148c158821d005e075c0dc4149804e0ebc0e38123016e01dc048815305b60764032810d03bd023e04780088003189c000814918a9064e194819300f100e66588cab047a32ea01ac0af19b200d401c40a5984a08ec6144047808e0482007c37501323d0c4c1879f020a003c052822a81b70f341e5815f0f22036a112c25d04be0492111c16d177e37dc2a241eb8bba06e2087c10f0191078e1ec82e91781071609284d10241065e69d821a83230194016803b00ea071402a8bd1016d026e0f1802c8123015405b82ef024502266938d2d0476347a01bc03700c9021e03686ba806f00dc1b8802d007e00244088e2303d6018a01bc37904920224048809b00ca062c0c883bf0446021c01b8b531aea08946494087832e0194044824904460efc01680110616021c03a803b05b6083467a4223856e088a0f5c1eb05ba319a124c065005a065c03182dd1921012e032804b18cd01f6253807c848f112403e4245888e01f2121c44300f90906220807c847f10fc03e423d887a01f211dc43b00f906866c381a080570dcc01541d9879a27da0dec3c10379055604e815480430b6c010400b80160762109c21303920b6c07e42398a22175210cc4b103f105c671482188087010c0b84237996601f201bc037054908ce1ce842b1aa508c62ad8b2a845f12dc27041a19cae394c16641899b6e00ea020c041083e034c080414196ee0df2092c467034201f2090c465060601f208cc4f7193d) (q (ReplayFast.packedGroup 6 0x15406480050136004c07080270006000425e8175002a0bdc0044005801e08b400280130032004400b8013000a0064006400f800a004c00780198002001c02c81c1026a021c1cb8f06801f00140088013001a03b4004800b001d003600285f907ba00040088013000616d479e81c1026a145c10180cb072a0e5c78381a10aae0b3c24b80f51e0612dc00d801909b604840c78605012a0184006807d0371006e13784ed044a076a00ccc470656181a008c0050032004400940198026000431d8007045a026c001800b007e0152008c0190022019200cc013000218ec00440118002027c04c817d0022187c0e28605050204e2008c375000204ec04f80990a2a17e41ee80af06422e5c2ad8f07059e006412d822f0c0e0b2408040058076004c0018001000a002c02a863700c601d406480b701ca0092002c007000a3cf40e081350182051c1ca802306e6380c008804a8027000c1d880010172002c00f83dd0bf200a409180130a2e00ac00d812d005e018c36d875f0cc20fac3db82dd01f6378c145402f8016057c3bf816a80370ec400581e707ce1b443698d3b0eaa006a015c5171aee139c0bd4013803e02e4005802700d2004c0f3820f02da356462b85d7147e0df2014c3b1000202e40058029004e01a410881e71d6500a600f80350001007e05c83b10016048c02a800b08ae0f9c3688d3b00ee1dfc4d8817701ca035a00dc01f0db6002c091801b02be2cec0dd401f803e0452010c21f011d007e00581d1022e2cec08f401b823e1b6c0d8400d822a17740dd400b803e02e400d8c9f0326007c00d800d00160df40108269013a08da010c00b06fa387c5f6819300de00840e980c30dda0f7c2948101024a166c3b282651b1e352405580cd01b9007e00d83df0a520084006800b19a200f45b780e9034a0c940928d430b3600a200dc0c30016003429483df0056050404d801f00421e440d681d300de322400883bf019a07f400d82311bbe09f4019847305f900ae00f800d00421bb400581f303ee00ac0378e1f00f213dc2e2809d027e2c9c021402b825e334200fc3df00161e4438b852900420034015801f005e13dc5bb8b96805f002c3c887170056007c010800d0c3e00bc1ba84f6805f0f7c00587910e2e14a4136859b0c6a1d92015c3df00161e4438b8529028207ba006c02b004e002c006879100421c5c70f806f19a204c4074837b024606340aa84f7006100ae00582030f2200340d9801d06f61c5c0aa8118801b1e44006803b00ca0b6c016400d801a0074032812300160ddc105800d004e1e4401d871719e6068c10681dd02ce06da014ccd101d2387c029818b030e0112012c3d3035206d44d9402383323c0c19240178136009c03180bb0371005629380a2802705b410784f718b1002e000804d000d00160458006800300040098017005e002c1c983970782008c2fc82ad1e0e0b3c1698607026e0014590400b800200e400b8049004200940178f2f0266002c0608005040a0e841758b67064a3c1c00a80fe800b005c01c802f002600844c18005013213bc0cc8a3f1c91009600980230bf2181c1ee82ad0006009c01080010072005c02a80770092079401680250d061d5433486590c7e0e841d1810d0c2a3c1c16782d3063a08c40fb8b20804b079c2fc868f0da607340e587bb01be083c04d855705a20e8412d8217062d008e01380210006005c02a80490052009401c80030092008400b8055005a00ac05c8099002619643a7810d01623cc4724819f09de171419f8154802f004c0008049000600840f28007011602e400b836f004600b40088090804717e430384cd078206ac17483d91bb617e4156836f0116015c011805d0cbd008e0288e8d0af2024a00bc001000e022c27980b907820ba41ec8049004233fc00b80110bf20ab45ec822300ae0d3a00bc001000e022c05c84f31a220f041748013002e08a404e805e802f344c70d8d0b08f606e2009c0010092175c009803900820ba400b8007072e173c04580371712008c14d40378042000c0208001000e012404580b9006d0106024800300420154027805b09de011c020405b809e0124001802100b6010402a405b805e00e4002404f805e00e404d804709de0012023c02f013200e42e281551cae04845898f4280730d5c00080490006008401c8055005e0dd4020c065005a00fe0f381e500c60b7405b8b5700e900be010802e80730124001835700020084003808b06de00de01681e500f60242017c4f300b500a60f28190802f357c1e08006800302dc064802100aa012403180390002000c0408017055200bc0d48523096207e40dc4017802e00e400080370c4e020404b80471a09005e0018081000200e4024802102b206140b48111005206a403b84b103f2054406c82a919b20b0c11a801680730084040862709e6048c01c8159030a05a409481530236318c0428c54807300bc02a80b700ce00fa000c01d010213cc0004037806e040401c8379028e010201cc0810092189c01b810101a600e406080ff004217140358121162636a451f81f4808300dc04080490c4e040406980390082065406580c101fe00841bc83d90402013c609833b0f62137462e8745154501ae05e81e11ca5010608080cb01fe066c0418073008100de04c8036809f03ec0d480a08093013c27980210092) (ReplayFast.packedGroup 0 0xb4009800501c2001c0098005000202640708983004201c400e40018016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22444 : (runProg 6 (evenMask 217) (s22444,get4 s22444 0) p22444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  intro h16 h44 h46 h60 h72 h80 h88 h103 h104 h107 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have good : Claims4 f s22444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4530 u96 96) u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,(R Z5476 u112 112),Z930,Z930⟩,⟨Z1734,(R (R (R Z6781 u16 16) u80 80) u88 88),Z1734,Z1734⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨(R Z164 u8 8),(R (R Z5004 u96 96) u103 103),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1083 93),(R (R Z5657 u96 96) u107 107),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1943,(R (R Z7414 u16 16) u80 80),Z1943,Z1943⟩,Z3451⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R Z5142 u96 96) u107 107),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨Z1321,Z5899,Z1321,Z1321⟩,⟨(R u109 Z2314 109),(R Z7637 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3707⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z5296 u126 126),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1468 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u113 Z2556 113),Z4195⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4613 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R Z5521 u96 96),Z982,Z982⟩,⟨Z1765,Z6845,Z1765,Z1765⟩,Z2992⟩,⟨⟨Z191,(R (R Z5042 u107 107) u112 112),Z191,Z191⟩,⟨Z1140,(R Z5708 u96 96),Z1140,Z1140⟩,⟨Z1996,(R (R Z7438 u16 16) u80 80),Z1996,Z1996⟩,Z3496⟩,⟨⟨Z478,Z5193,Z478,Z478⟩,⟨Z1359,(R Z6054 u88 88),Z1359,Z1359⟩,⟨(R u45 Z2386 45),(R (R Z7769 u44 44) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3760⟩,⟨⟨(R Z616 u80 80),(R Z5347 u112 112),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1493 93),Z6378,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2613 113),(R Z4284 u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4724 u60 60) u124 124) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z999,(R (R (R Z5563 u60 60) u103 103) u124 124),Z999,Z999⟩,⟨Z1824,Z7082,Z1824,Z1824⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u72 Z275 72),(R Z5071 u126 126),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1169,(R (R (R (R Z5740 u60 60) u96 96) u107 107) u124 124),Z1169,Z1169⟩,⟨Z2146,(R (R (R Z7468 u16 16) u44 44) u80 80),Z2146,Z2146⟩,Z3555⟩,⟨⟨Z504,Z5226,Z504,Z504⟩,⟨Z1401,Z6150,Z1401,Z1401⟩,(R u113 Z2506 113),Z3823⟩,⟨⟨(R Z720 u80 80),(R (R Z5403 u107 107) u112 112),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1532 93),(R Z6458 u88 88),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u120 Z2667 120),(R (R Z4357 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4958 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1025,(R (R Z5606 u96 96) u126 126),Z1025,Z1025⟩,⟨Z1864,Z7317,Z1864,Z1864⟩,Z3339⟩,⟨⟨Z314,Z5106,Z314,Z314⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z5809 u112 112) u126 126),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2187,(R Z7506 u88 88),Z2187,Z2187⟩,Z3639⟩,⟨⟨Z544,(R Z5259 u96 96),Z544,Z544⟩,⟨Z1419,Z6258,Z1419,Z1419⟩,(R u49 Z2524 49),Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5441 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1611,Z6578,Z1611,Z1611⟩,(R u120 Z2763 120),Z4422⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4544 u60 60) u96 96) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z934,(R (R Z5483 u103 103) u112 112),Z934,Z934⟩,⟨Z1749,(R (R (R Z6785 u16 16) u80 80) u104 104),Z1749,Z1749⟩,(R u113 Z2921 113)⟩,⟨⟨(R u72 Z172 72),(R (R Z5010 u96 96) u126 126),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1105,(R (R Z5669 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1967,(R (R (R Z7423 u16 16) u80 80) u88 88),Z1967,Z1967⟩,Z3456⟩,⟨⟨(R u65 Z447 65),(R (R Z5154 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1330,Z5974,Z1330,Z1330⟩,⟨(R u109 Z2319 109),(R Z7689 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3718⟩,⟨⟨Z595,(R (R (R Z5304 u60 60) u112 112) u124 124),Z595,Z595⟩,⟨(R u29 Z1474 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2576 49),Z4219⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z986,(R (R Z5529 u60 60) u124 124),Z986,Z986⟩,⟨Z1785,(R Z6860 u104 104),Z1785,Z1785⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z227 65),(R (R (R Z5054 u60 60) u124 124) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1144 u88 88),(R (R Z5719 u96 96) u107 107),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2032,(R (R Z7444 u16 16) u80 80),Z2032,Z2032⟩,Z3503⟩,⟨⟨Z489,Z5198,Z489,Z489⟩,⟨Z1368,(R Z6070 u104 104),Z1368,Z1368⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z7797 u44 44) u104 104),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,Z3765⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5360 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,(R Z6402 u88 88),Z1500,Z1500⟩,(R u113 Z2617 113),Z4314⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4918 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1003,(R (R (R Z5574 u60 60) u107 107) u124 124),Z1003,Z1003⟩,⟨Z1831,Z7174,Z1831,Z1831⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z282,(R (R Z5085 u60 60) u124 124),Z282,Z282⟩,⟨Z1192,(R (R (R (R Z5750 u60 60) u96 96) u124 124) u126 126),Z1192,Z1192⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7481 u16 16) u80 80),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3589⟩,⟨⟨Z508,(R (R Z5232 u60 60) u124 124),Z508,Z508⟩,⟨Z1406,Z6178,Z1406,Z1406⟩,(R u113 Z2511 113),Z3843⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1554 29),(R Z6474 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2682 49),(R Z4363 u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4963 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1035,(R (R Z5622 u60 60) u124 124),Z1035,Z1035⟩,⟨(R Z1870 u104 104),(R (R Z7400 u16 16) u80 80),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z3353⟩,⟨⟨(R u72 Z328 72),(R Z5113 u126 126),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1281 93),(R (R (R Z5826 u103 103) u107 107) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2211 u44 44),Z7516,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3645⟩,⟨⟨Z559,(R (R Z5263 u96 96) u112 112),Z559,Z559⟩,⟨Z1427,(R (R Z6295 u16 16) u80 80),Z1427,Z1427⟩,(R u49 Z2528 49),(R Z4078 u96 96)⟩,⟨⟨Z883,(R Z5449 u112 112),Z883,Z883⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6606 u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u120 Z2776 120),(R (R Z4458 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4560 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z959,(R (R Z5491 u60 60) u124 124),Z959,Z959⟩,⟨Z1755,(R Z6794 u88 88),Z1755,Z1755⟩,(R u113 Z2934 113)⟩,⟨⟨(R u72 Z178 72),(R Z5023 u107 107),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1114,(R (R Z5681 u103 103) u107 107),Z1114,Z1114⟩,⟨(R Z1973 u104 104),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z3463⟩,⟨⟨Z465,(R (R Z5166 u103 103) u107 107),Z465,Z465⟩,⟨Z1347,(R Z5998 u104 104),Z1347,Z1347⟩,⟨(R u109 Z2326 109),(R (R Z7705 u44 44) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3735⟩,⟨⟨Z605,(R Z5319 u103 103),Z605,Z605⟩,⟨(R u29 Z1483 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2587 49),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4664 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z991,(R (R (R Z5539 u60 60) u96 96) u124 124),Z991,Z991⟩,⟨(R (R Z1813 u103 103) u107 107),(R (R (R Z6934 u16 16) u80 80) u88 88),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u127 Z3038 127)⟩,⟨⟨Z247,Z5061,Z247,Z247⟩,⟨Z1149,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1149,Z1149⟩,⟨(R u45 Z2084 45),(R (R (R Z7453 u16 16) u80 80) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3533⟩,⟨⟨Z496,Z5208,Z496,Z496⟩,⟨Z1385,(R (R Z6110 u16 16) u80 80),Z1385,Z1385⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3795⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5373,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1504 29),(R Z6422 u44 44),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R Z2651 u56 56),Z4330⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4932 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1007,(R (R (R Z5584 u60 60) u124 124) u126 126),Z1007,Z1007⟩,⟨Z1847,(R (R (R Z7195 u16 16) u44 44) u80 80),Z1847,Z1847⟩,Z3320⟩,⟨⟨(R u72 Z287 72),Z5092,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1197 u88 88),(R (R (R Z5786 u60 60) u124 124) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2176,Z7490,Z2176,Z2176⟩,Z3614⟩,⟨⟨Z518,Z5238,Z518,Z518⟩,⟨Z1410,Z6198,Z1410,Z1410⟩,(R u113 Z2515 113),Z3868⟩,⟨⟨(R Z771 u80 80),(R Z5425 u107 107),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),Z6510,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2719 113),Z4384⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4983 u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1040 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1906 109),(R (R (R Z7404 u16 16) u44 44) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z3375⟩,⟨⟨(R u72 Z334 72),(R Z5122 u112 112),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1293 93),(R (R Z5841 u107 107) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z7546 u44 44),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,Z3675⟩,⟨⟨(R Z563 u107 107),Z5278,(R Z563 u107 107),(R Z563 u107 107)⟩,⟨Z1442,(R (R (R Z6303 u16 16) u80 80) u88 88),Z1442,Z1442⟩,(R u49 Z2532 49),(R Z4114 u126 126)⟩,⟨⟨Z907,(R (R Z5458 u96 96) u107 107),Z907,Z907⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6654,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 (R u120 Z2815 120) 127),(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4595,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5501 u112 112) u126 126),Z969,Z969⟩,⟨Z1760,(R Z6823 u88 88),Z1760,Z1760⟩,Z2953⟩,⟨⟨(R u72 Z184 72),(R (R Z5034 u103 103) u126 126),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨Z1128,(R (R (R Z5695 u60 60) u107 107) u124 124),Z1128,Z1128⟩,⟨Z1983,(R (R (R Z7431 u16 16) u80 80) u88 88),Z1983,Z1983⟩,Z3489⟩,⟨⟨Z472,(R (R (R Z5180 u60 60) u107 107) u124 124),Z472,Z472⟩,⟨Z1355,(R (R Z6042 u16 16) u80 80),Z1355,Z1355⟩,⟨(R u109 Z2364 109),(R (R Z7741 u44 44) u104 104),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3741⟩,⟨⟨(R Z612 u80 80),Z5331,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R Z6354 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2602 113),Z4258⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4700 u60 60) u112 112) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z995,(R Z5554 u112 112),Z995,Z995⟩,⟨Z1818,(R (R Z7009 u44 44) u104 104),Z1818,Z1818⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z265,(R Z5065 u103 103),Z265,Z265⟩,⟨Z1154,(R (R Z5733 u96 96) u112 112),Z1154,Z1154⟩,⟨(R u109 Z2128 109),(R (R (R (R Z7461 u16 16) u44 44) u80 80) u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3542⟩,⟨⟨Z500,(R Z5216 u107 107),Z500,Z500⟩,⟨Z1394,Z6130,Z1394,Z1394⟩,(R u49 Z2495 49),Z3811⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z5388 u126 126),(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1508 29),Z6438,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u120 Z2660 120),(R Z4338 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4949 u60 60) u124 124),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1018,(R (R Z5595 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1854,(R (R (R Z7300 u16 16) u44 44) u80 80),Z1854,Z1854⟩,Z3328⟩,⟨⟨Z291,(R (R Z5099 u60 60) u124 124),Z291,Z291⟩,⟨Z1203,(R (R Z5799 u60 60) u124 124),Z1203,Z1203⟩,⟨Z2183,Z7498,Z2183,Z2183⟩,Z3619⟩,⟨⟨Z531,(R Z5247 u96 96),Z531,Z531⟩,⟨Z1414,Z6238,Z1414,Z1414⟩,(R u113 Z2519 113),Z3876⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5432 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6546,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,Z2742,(R Z4392 u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4997 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z5650 u60 60) u124 124) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1934,(R (R Z7408 u16 16) u80 80),Z1934,Z1934⟩,Z3413⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),(R Z5132 u107 107),(R (R (R u72 Z401 72) u80 80) u104 104),(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨Z1310,(R (R (R (R Z5854 u60 60) u107 107) u112 112) u124 124),Z1310,Z1310⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z7575 u88 88),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,Z3684⟩,⟨⟨Z568,(R (R Z5286 u103 103) u107 107),Z568,Z568⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z6311 u16 16) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,(R u113 Z2552 113),(R Z4146 u96 96)⟩,⟨⟨Z924,Z5464,Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6674,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u127 (R u120 Z2822 120) 127),(R Z4514 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4535 u96 96) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z931,(R (R Z5478 u60 60) u124 124),Z931,Z931⟩,⟨Z1735,(R (R Z6782 u16 16) u80 80),Z1735,Z1735⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z165,(R (R Z5006 u96 96) u107 107),Z165,Z165⟩,⟨Z1091,(R (R Z5658 u96 96) u112 112),Z1091,Z1091⟩,⟨(R Z1948 u46 46),(R (R (R Z7415 u16 16) u80 80) u104 104),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z3452⟩,⟨⟨(R u1 Z408 1),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1322,Z5935,Z1322,Z1322⟩,⟨(R u109 Z2315 109),(R Z7639 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3708⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5298 u107 107) u112 112),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1471 29),(R (R (R Z6321 u16 16) u44 44) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2557 113),Z4196⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4615 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,Z5525,Z983,Z983⟩,⟨Z1770,(R Z6849 u44 44),Z1770,Z1770⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5044 u60 60) u107 107) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1141,(R (R Z5709 u96 96) u103 103),Z1141,Z1141⟩,⟨Z1999,(R (R Z7439 u16 16) u80 80),Z1999,Z1999⟩,Z3498⟩,⟨⟨Z483,Z5194,Z483,Z483⟩,⟨Z1360,Z6058,Z1360,Z1360⟩,⟨(R u45 Z2393 45),(R Z7773 u104 104),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3762⟩,⟨⟨(R Z617 u80 80),(R (R Z5349 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1494 93),Z6382,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2614 113),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4909,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1000,(R Z5566 u107 107),Z1000,Z1000⟩,⟨Z1825,Z7084,Z1825,Z1825⟩,(R u128 (R u127 Z3242 127) 128)⟩,⟨⟨(R u72 Z276 72),Z5075,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1187,(R (R (R Z5741 u96 96) u107 107) u126 126),Z1187,Z1187⟩,⟨Z2156,(R (R (R Z7471 u16 16) u44 44) u80 80),Z2156,Z2156⟩,Z3566⟩,⟨⟨Z505,(R Z5227 u103 103),Z505,Z505⟩,⟨Z1402,Z6154,Z1402,Z1402⟩,(R u113 Z2508 113),Z3824⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5405 u60 60) u107 107) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z6462 u88 88) u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2670,(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4959,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1029,(R Z5609 u103 103),Z1029,Z1029⟩,⟨(R Z1866 u104 104),(R Z7380 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z3340⟩,⟨⟨Z317,(R Z5107 u103 103),Z317,Z317⟩,⟨Z1254,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1254,Z1254⟩,⟨Z2188,(R Z7509 u88 88),Z2188,Z2188⟩,Z3641⟩,⟨⟨Z546,(R (R Z5260 u96 96) u103 103),Z546,Z546⟩,⟨Z1421,(R Z6262 u104 104),Z1421,Z1421⟩,(R u49 Z2525 49),Z4070⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5443 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1627 u16 16),Z6582,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u120 Z2764 120),(R Z4426 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4546 u96 96) u126 126),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z936,(R (R (R Z5485 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨Z1750,(R (R (R Z6786 u16 16) u44 44) u80 80),Z1750,Z1750⟩,(R u113 Z2927 113)⟩,⟨⟨(R u72 Z173 72),(R Z5013 u103 103),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1107,(R Z5675 u112 112),Z1107,Z1107⟩,⟨Z1969,(R (R (R Z7424 u16 16) u80 80) u88 88),Z1969,Z1969⟩,Z3458⟩,⟨⟨Z455,(R Z5155 u126 126),Z455,Z455⟩,⟨Z1335,Z5978,Z1335,Z1335⟩,⟨(R u109 Z2321 109),(R Z7690 u44 44),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3719⟩,⟨⟨Z599,(R (R Z5305 u112 112) u126 126),Z599,Z599⟩,⟨(R u29 Z1475 29),(R (R Z6330 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u49 Z2577 49),Z4227⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z988,(R Z5535 u96 96),Z988,Z988⟩,⟨Z1788,(R Z6863 u44 44),Z1788,Z1788⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z232 65),Z5057,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1145 u88 88),(R (R Z5720 u96 96) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2035,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2035,Z2035⟩,Z3505⟩,⟨⟨Z491,(R Z5203 u112 112),Z491,Z491⟩,⟨Z1369,Z6078,Z1369,Z1369⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z7798 u44 44) u104 104),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,Z3773⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5368 u96 96) u112 112),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1501 29),Z6410,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2628,Z4316⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4922,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1004,(R (R Z5575 u107 107) u126 126),Z1004,Z1004⟩,⟨Z1834,(R (R Z7188 u16 16) u80 80),Z1834,Z1834⟩,Z3317⟩,⟨⟨(R u72 Z284 72),Z5088,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1193,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1193,Z1193⟩,⟨Z2164,(R (R Z7484 u16 16) u80 80),Z2164,Z2164⟩,Z3591⟩,⟨⟨Z509,(R Z5233 u126 126),Z509,Z509⟩,⟨Z1407,Z6182,Z1407,Z1407⟩,(R u113 Z2512 113),Z3854⟩,⟨⟨(R Z747 u16 16),Z5418,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1555 29),(R Z6478 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2708 113),Z4374⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4964 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1036 u88 88),(R (R Z5626 u103 103) u107 107),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 Z1873 45),(R (R Z7401 u16 16) u80 80),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z3357⟩,⟨⟨(R u72 Z329 72),(R Z5116 u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1286 93),(R (R (R (R Z5829 u60 60) u103 103) u112 112) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2212 u44 44),Z7522,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3649⟩,⟨⟨(R Z560 u107 107),(R (R (R Z5265 u60 60) u96 96) u124 124),(R Z560 u107 107),(R Z560 u107 107)⟩,⟨Z1430,(R (R Z6298 u16 16) u80 80),Z1430,Z1430⟩,(R u49 Z2529 49),(R (R Z4109 u60 60) u124 124)⟩,⟨⟨Z894,(R (R Z5451 u60 60) u124 124),Z894,Z894⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6610 u104 104),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R Z2785 u126 126),(R (R Z4460 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4578 u60 60) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z960,(R (R Z5494 u107 107) u112 112),Z960,Z960⟩,⟨Z1756,Z6803,Z1756,Z1756⟩,(R Z2942 u125 125)⟩,⟨⟨(R u72 Z179 72),(R (R Z5026 u60 60) u124 124),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1119,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1119,Z1119⟩,⟨(R Z1974 u104 104),(R (R (R Z7428 u16 16) u80 80) u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z3464⟩,⟨⟨Z466,(R (R (R Z5169 u60 60) u103 103) u124 124),Z466,Z466⟩,⟨Z1348,Z6010,Z1348,Z1348⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z7713 u44 44),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3737⟩,⟨⟨Z606,(R Z5322 u112 112),Z606,Z606⟩,⟨(R u93 Z1484 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2588 49),(R Z4247 u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4667 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,(R (R Z5540 u96 96) u126 126),Z992,Z992⟩,⟨(R Z1814 u103 103),(R (R Z6941 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u127 Z3043 127)⟩,⟨⟨Z255,(R Z5062 u96 96),Z255,Z255⟩,⟨Z1151,(R (R (R (R Z5729 u60 60) u96 96) u103 103) u124 124),Z1151,Z1151⟩,⟨(R u45 Z2095 45),(R (R (R Z7454 u16 16) u44 44) u80 80),(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3538⟩,⟨⟨Z497,Z5209,Z497,Z497⟩,⟨Z1388,Z6114,Z1388,Z1388⟩,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3799⟩,⟨⟨Z671,(R Z5374 u103 103),Z671,Z671⟩,⟨(R u29 Z1505 29),Z6426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R Z2652 u60 60),Z4332⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4934 u60 60) u124 124),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1008,(R Z5587 u96 96),Z1008,Z1008⟩,⟨Z1848,(R (R Z7200 u16 16) u80 80),Z1848,Z1848⟩,Z3321⟩,⟨⟨(R u72 Z288 72),Z5093,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨(R Z1198 u88 88),(R Z5789 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2177,Z7492,Z2177,Z2177⟩,Z3615⟩,⟨⟨Z519,Z5240,Z519,Z519⟩,⟨Z1411,(R Z6202 u104 104),Z1411,Z1411⟩,(R u113 Z2516 113),Z3873⟩,⟨⟨(R Z772 u80 80),(R Z5426 u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1567 29),Z6518,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2720 113),Z4386⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4986 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1041 u88 88),(R (R (R Z5640 u60 60) u107 107) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1920 u103 103),(R (R Z7405 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z3384⟩,⟨⟨(R Z352 u103 103),(R (R Z5124 u60 60) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1299 93),(R (R (R Z5844 u60 60) u112 112) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z7567 u88 88),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,Z3677⟩,⟨⟨(R Z564 u107 107),(R Z5279 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨Z1447,(R (R Z6306 u16 16) u80 80),Z1447,Z1447⟩,(R u113 Z2549 113),Z4134⟩,⟨⟨Z920,(R (R Z5459 u96 96) u112 112),Z920,Z920⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6658,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u120 Z2817 120),(R (R Z4502 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4603 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,(R (R (R Z5506 u60 60) u124 124) u126 126),Z970,Z970⟩,⟨Z1761,(R Z6826 u88 88),Z1761,Z1761⟩,Z2965⟩,⟨⟨(R u72 Z185 72),(R Z5037 u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1131,(R (R (R Z5699 u60 60) u112 112) u124 124),Z1131,Z1131⟩,⟨Z1984,(R (R (R Z7432 u16 16) u80 80) u88 88),Z1984,Z1984⟩,Z3491⟩,⟨⟨Z475,(R (R Z5181 u107 107) u126 126),Z475,Z475⟩,⟨Z1356,(R (R Z6043 u16 16) u80 80),Z1356,Z1356⟩,⟨(R (R Z2381 u112 112) u126 126),(R Z7745 u104 104),(R (R Z2381 u112 112) u126 126),(R (R Z2381 u112 112) u126 126)⟩,Z3756⟩,⟨⟨(R Z613 u80 80),(R Z5332 u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),Z6358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2603 113),Z4260⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4703 u112 112) u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z996,(R (R Z5556 u60 60) u124 124),Z996,Z996⟩,⟨Z1819,(R Z7017 u44 44),Z1819,Z1819⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z267,Z5066,Z267,Z267⟩,⟨Z1155,(R (R (R Z5735 u60 60) u96 96) u124 124),Z1155,Z1155⟩,⟨(R Z2133 u107 107),(R (R (R Z7462 u16 16) u80 80) u104 104),(R Z2133 u107 107),(R Z2133 u107 107)⟩,Z3545⟩,⟨⟨Z501,(R Z5217 u112 112),Z501,Z501⟩,⟨Z1395,Z6134,Z1395,Z1395⟩,(R u49 Z2498 49),Z3813⟩,⟨⟨(R Z696 u46 46),(R (R Z5392 u103 103) u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u29 Z1509 29),Z6442,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u120 Z2661 120),(R Z4340 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4950 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1019,(R (R Z5602 u96 96) u107 107),Z1019,Z1019⟩,⟨Z1858,(R (R Z7305 u16 16) u80 80),Z1858,Z1858⟩,Z3333⟩,⟨⟨Z293,(R Z5100 u126 126),Z293,Z293⟩,⟨Z1206,(R (R Z5802 u107 107) u112 112),Z1206,Z1206⟩,⟨Z2184,(R Z7501 u88 88),Z2184,Z2184⟩,Z3620⟩,⟨⟨Z539,(R Z5252 u107 107),Z539,Z539⟩,⟨Z1415,Z6242,Z1415,Z1415⟩,(R u113 Z2521 113),Z3877⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),Z6550,(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2751,(R Z4403 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z4999 u60 60) u124 124),Z141,Z141⟩,⟨(R u93 Z1076 93),(R Z5654 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,(R (R Z7409 u16 16) u80 80),Z1936,Z1936⟩,Z3417⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5135 u60 60) u124 124),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1311,(R (R (R Z5855 u107 107) u112 112) u126 126),Z1311,Z1311⟩,⟨(R u45 Z2302 45),Z7582,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3689⟩,⟨⟨Z573,(R (R (R Z5289 u60 60) u103 103) u124 124),Z573,Z573⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6313 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,(R u113 Z2553 113),(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z925,(R Z5465 u103 103),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6690,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u127 Z2828 127),(R (R Z4521 u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4542 u60 60) u96 96) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z932,(R Z5481 u103 103),Z932,Z932⟩,⟨Z1736,(R (R Z6783 u16 16) u80 80),Z1736,Z1736⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z166 u8 8),(R (R Z5007 u96 96) u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1095,(R (R (R Z5660 u60 60) u96 96) u124 124),Z1095,Z1095⟩,⟨(R Z1949 u46 46),(R (R Z7417 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z3454⟩,⟨⟨(R u65 Z434 65),(R (R Z5146 u96 96) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1323,Z5954,Z1323,Z1323⟩,⟨(R u109 Z2317 109),(R Z7640 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3710⟩,⟨⟨Z593,(R (R (R Z5300 u60 60) u107 107) u124 124),Z593,Z593⟩,⟨(R u29 Z1472 29),(R (R (R Z6322 u16 16) u44 44) u80 80),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2558 113),Z4203⟩⟩,⟨⟨⟨Z35,(R (R Z4628 u103 103) u107 107),Z35,Z35⟩,⟨Z984,(R Z5526 u107 107),Z984,Z984⟩,⟨Z1782,Z6853,Z1782,Z1782⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),(R (R Z5045 u107 107) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5714 u60 60) u96 96) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,(R (R Z7441 u16 16) u80 80),Z2001,Z2001⟩,Z3500⟩,⟨⟨Z486,Z5196,Z486,Z486⟩,⟨Z1362,Z6062,Z1362,Z1362⟩,⟨(R u45 Z2395 45),(R Z7776 u44 44),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3763⟩,⟨⟨Z618,Z5353,Z618,Z618⟩,⟨(R u93 Z1496 93),Z6386,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2615 113),(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4910 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1001,(R (R Z5569 u60 60) u124 124),Z1001,Z1001⟩,⟨Z1828,Z7086,Z1828,Z1828⟩,(R u128 (R u127 Z3245 127) 128)⟩,⟨⟨(R u72 Z277 72),(R Z5077 u96 96),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1190,(R (R (R (R Z5744 u60 60) u96 96) u112 112) u124 124),Z1190,Z1190⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z7472 u16 16) u44 44) u80 80),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3575⟩,⟨⟨Z506,Z5228,Z506,Z506⟩,⟨Z1403,Z6170,Z1403,Z1403⟩,(R u113 Z2509 113),Z3830⟩,⟨⟨Z722,(R (R (R Z5409 u60 60) u112 112) u124 124),Z722,Z722⟩,⟨(R (R Z1552 u96 96) u126 126),(R (R Z6466 u44 44) u88 88),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u120 Z2673 120),(R (R Z4360 u60 60) u124 124)⟩⟩,⟨⟨⟨Z113,(R Z4960 u107 107),Z113,Z113⟩,⟨Z1030,(R (R Z5614 u60 60) u124 124),Z1030,Z1030⟩,⟨(R Z1867 u104 104),(R (R Z7398 u16 16) u80 80),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3351⟩,⟨⟨Z320,(R Z5109 u107 107),Z320,Z320⟩,⟨(R u29 Z1255 29),(R (R (R Z5823 u103 103) u107 107) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2205,Z7512,Z2205,Z2205⟩,Z3642⟩,⟨⟨Z550,(R Z5261 u96 96),Z550,Z550⟩,⟨Z1424,Z6270,Z1424,Z1424⟩,(R u49 Z2526 49),Z4074⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5447,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1628 u64 64),Z6590,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u120 Z2772 120),Z4435⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4556,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,(R Z5488 u107 107),Z941,Z941⟩,⟨Z1751,(R (R Z6787 u16 16) u80 80),Z1751,Z1751⟩,(R u113 Z2928 113)⟩,⟨⟨(R u72 Z174 72),(R (R Z5018 u60 60) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1108,(R (R Z5677 u60 60) u124 124),Z1108,Z1108⟩,⟨(R Z1971 u104 104),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z3460⟩,⟨⟨Z459,(R Z5157 u103 103),Z459,Z459⟩,⟨Z1342,(R Z5982 u88 88),Z1342,Z1342⟩,⟨(R u109 Z2322 109),Z7692,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3721⟩,⟨⟨Z600,(R (R (R Z5310 u60 60) u124 124) u126 126),Z600,Z600⟩,⟨(R u29 Z1476 29),(R (R Z6331 u16 16) u80 80),(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u49 Z2578 49),(R Z4235 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4643 u103 103) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z989,(R (R Z5536 u96 96) u107 107),Z989,Z989⟩,⟨Z1789,(R Z6866 u44 44),Z1789,Z1789⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z233 65),Z5058,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1147 u88 88),(R (R (R Z5722 u60 60) u96 96) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2041,(R (R Z7447 u16 16) u80 80),Z2041,Z2041⟩,Z3506⟩,⟨⟨Z492,(R (R Z5205 u60 60) u124 124),Z492,Z492⟩,⟨Z1381,Z6082,Z1381,Z1381⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7800 u44 44) u104 104),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z5370 u60 60) u96 96) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1502 29),Z6414,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R (R Z2649 u56 56) u60 60),Z4318⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4924,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1005,(R (R (R Z5578 u60 60) u112 112) u124 124),Z1005,Z1005⟩,⟨Z1837,(R (R Z7189 u16 16) u80 80),Z1837,Z1837⟩,Z3318⟩,⟨⟨(R u72 Z285 72),Z5089,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R Z1195 u88 88),(R (R Z5766 u103 103) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2165,(R (R Z7486 u16 16) u80 80),Z2165,Z2165⟩,Z3595⟩,⟨⟨Z511,Z5235,Z511,Z511⟩,⟨Z1408,(R Z6186 u88 88),Z1408,Z1408⟩,(R u113 Z2513 113),Z3861⟩,⟨⟨(R Z748 u16 16),(R Z5423 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1556 29),Z6494,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2713 113),(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4973 u107 107),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z5629 u60 60) u103 103) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1885 45),(R (R Z7402 u16 16) u80 80),(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z3359⟩,⟨⟨(R u72 Z331 72),Z5117,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u93 Z1287 93),(R (R (R Z5830 u103 103) u112 112) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2283,Z7533,Z2283,Z2283⟩,Z3651⟩,⟨⟨(R Z561 u107 107),(R (R Z5266 u96 96) u126 126),(R Z561 u107 107),(R Z561 u107 107)⟩,⟨(R Z1437 u60 60),(R (R (R Z6301 u16 16) u80 80) u88 88),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u49 Z2530 49),(R (R Z4111 u60 60) u124 124)⟩,⟨⟨Z905,(R (R Z5456 u96 96) u103 103),Z905,Z905⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6614 u104 104),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,Z2787,(R Z4462 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4589 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,(R (R (R Z5496 u60 60) u107 107) u124 124),Z967,Z967⟩,⟨Z1757,(R Z6806 u88 88),Z1757,Z1757⟩,Z2946⟩,⟨⟨(R u72 Z180 72),(R (R Z5030 u103 103) u107 107),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1120,(R Z5687 u107 107),Z1120,Z1120⟩,⟨Z1975,(R (R (R Z7429 u16 16) u80 80) u88 88),Z1975,Z1975⟩,Z3465⟩,⟨⟨Z470,(R Z5173 u112 112),Z470,Z470⟩,⟨Z1353,Z6030,Z1353,Z1353⟩,⟨(R u109 Z2360 109),(R Z7715 u44 44),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3738⟩,⟨⟨Z607,(R (R Z5324 u60 60) u124 124),Z607,Z607⟩,⟨(R u93 Z1485 93),(R (R Z6343 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2589 49),Z4254⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4683 u60 60) u107 107) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z993,(R (R Z5548 u60 60) u124 124),Z993,Z993⟩,⟨(R Z1815 u107 107),(R (R Z6944 u16 16) u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R (R Z3049 u107 107) u124 124)⟩,⟨⟨Z256,Z5063,Z256,Z256⟩,⟨Z1152,(R (R (R Z5730 u96 96) u103 103) u126 126),Z1152,Z1152⟩,⟨(R u109 Z2115 109),(R (R Z7455 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3539⟩,⟨⟨Z498,(R Z5211 u96 96),Z498,Z498⟩,⟨Z1389,Z6118,Z1389,Z1389⟩,(R u49 Z2490 49),Z3800⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R (R Z5379 u60 60) u124 124),(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1506 29),Z6430,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R (R Z2653 u56 56) u60 60),Z4334⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4935 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1009,(R Z5590 u103 103),Z1009,Z1009⟩,⟨Z1852,(R Z7275 u44 44),Z1852,Z1852⟩,Z3323⟩,⟨⟨(R u72 Z289 72),(R Z5094 u103 103),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1199 u88 88),(R (R Z5791 u103 103) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2178,Z7495,Z2178,Z2178⟩,Z3616⟩,⟨⟨Z522,(R Z5241 u107 107),Z522,Z522⟩,⟨Z1412,Z6210,Z1412,Z1412⟩,(R u113 Z2517 113),Z3874⟩,⟨⟨(R Z773 u80 80),(R (R Z5428 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1590 93),Z6534,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R Z2731 u125 125),Z4388⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4988 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1042,(R (R (R Z5644 u60 60) u112 112) u124 124),Z1042,Z1042⟩,⟨Z1924,(R (R Z7406 u16 16) u80 80),Z1924,Z1924⟩,Z3385⟩,⟨⟨(R u72 Z380 72),(R Z5125 u126 126),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1304,(R (R Z5845 u112 112) u126 126),Z1304,Z1304⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z7571 u44 44) u88 88),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,Z3680⟩,⟨⟨Z565,(R Z5280 u112 112),Z565,Z565⟩,⟨Z1453,(R (R Z6309 u16 16) u80 80),Z1453,Z1453⟩,(R u113 Z2550 113),Z4136⟩,⟨⟨Z921,(R (R (R Z5461 u60 60) u96 96) u124 124),Z921,Z921⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6662,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 (R u120 Z2818 120) 127),(R (R Z4504 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4610 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R Z5510 u96 96),Z979,Z979⟩,⟨Z1762,(R Z6831 u104 104),Z1762,Z1762⟩,(R Z2970 u60 60)⟩,⟨⟨(R u72 Z186 72),(R (R Z5039 u60 60) u124 124),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1138,(R (R Z5700 u112 112) u126 126),Z1138,Z1138⟩,⟨Z1987,(R (R (R Z7436 u16 16) u80 80) u104 104),Z1987,Z1987⟩,Z3493⟩,⟨⟨Z476,(R (R (R Z5184 u60 60) u112 112) u124 124),Z476,Z476⟩,⟨Z1357,Z6046,Z1357,Z1357⟩,⟨(R u45 Z2383 45),(R Z7749 u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3758⟩,⟨⟨(R Z614 u80 80),(R Z5335 u112 112),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1490 93),Z6362,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2604 113),Z4280⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4722 u60 60) u124 124) u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z997,(R Z5557 u126 126),Z997,Z997⟩,⟨Z1821,(R (R Z7068 u16 16) u80 80),Z1821,Z1821⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z270 u8 8),(R Z5067 u107 107),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1158,(R (R Z5736 u96 96) u126 126),Z1158,Z1158⟩,⟨Z2136,(R (R (R Z7464 u16 16) u80 80) u104 104),Z2136,Z2136⟩,Z3547⟩,⟨⟨Z502,(R (R Z5219 u60 60) u124 124),Z502,Z502⟩,⟨Z1396,(R Z6138 u104 104),Z1396,Z1396⟩,(R u49 Z2499 49),Z3816⟩,⟨⟨(R Z718 u80 80),(R (R (R Z5394 u60 60) u103 103) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R Z6450 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2664,Z4343⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4954,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1023,(R (R Z5603 u96 96) u112 112),Z1023,Z1023⟩,⟨Z1859,Z7309,Z1859,Z1859⟩,Z3335⟩,⟨⟨Z298,(R Z5104 u96 96),Z298,Z298⟩,⟨Z1212,(R (R (R Z5804 u60 60) u107 107) u124 124),Z1212,Z1212⟩,⟨Z2185,(R Z7503 u88 88),Z2185,Z2185⟩,Z3633⟩,⟨⟨Z541,(R Z5253 u112 112),Z541,Z541⟩,⟨Z1416,(R Z6246 u88 88),Z1416,Z1416⟩,Z2522,Z3878⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5438 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6554,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,Z2754,(R (R Z4410 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5000 u126 126),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u93 Z1077 93),(R (R Z5655 u96 96) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,(R (R (R Z7411 u16 16) u80 80) u88 88),Z1937,Z1937⟩,Z3433⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R Z5140 u96 96) u103 103),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨Z1316,(R (R (R (R Z5860 u60 60) u107 107) u124 124) u126 126),Z1316,Z1316⟩,⟨(R (R u45 Z2312 45) u46 46),(R (R Z7635 u88 88) u104 104),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,Z3690⟩,⟨⟨Z579,(R (R Z5290 u103 103) u126 126),Z579,Z579⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,(R u113 Z2554 113),(R (R Z4179 u60 60) u124 124)⟩,⟨⟨Z926,(R Z5473 u103 103),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6694,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u127 Z2831 127),(R (R Z4522 u96 96) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4543 u60 60) u96 96) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z933,(R (R Z5482 u103 103) u107 107),Z933,Z933⟩,⟨Z1737,(R (R Z6784 u16 16) u80 80),Z1737,Z1737⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩,⟨⟨(R Z167 u8 8),(R (R (R Z5009 u60 60) u96 96) u124 124),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1099,(R (R Z5661 u96 96) u126 126),Z1099,Z1099⟩,⟨Z1956,(R (R Z7421 u16 16) u80 80),Z1956,Z1956⟩,Z3455⟩,⟨⟨(R u65 Z446 65),(R Z5149 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R (R Z5970 u16 16) u80 80),Z1327,Z1327⟩,⟨(R u109 Z2318 109),(R Z7675 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3716⟩,⟨⟨Z594,(R (R Z5301 u107 107) u126 126),Z594,Z594⟩,⟨(R u29 Z1473 29),(R (R (R Z6323 u16 16) u44 44) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2575,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4631 u103 103) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R Z5527 u112 112),Z985,Z985⟩,⟨Z1783,(R (R Z6856 u44 44) u104 104),Z1783,Z1783⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z5048 u60 60) u112 112) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u88 88),(R (R Z5717 u96 96) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2031,(R (R Z7442 u16 16) u80 80),Z2031,Z2031⟩,Z3501⟩,⟨⟨Z488,(R Z5197 u96 96),Z488,Z488⟩,⟨Z1363,Z6066,Z1363,Z1363⟩,⟨(R u45 Z2397 45),(R Z7779 u44 44),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3764⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5358 u112 112),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6390,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u113 Z2616 113),(R Z4306 u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4916 u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1002,(R (R Z5572 u107 107) u112 112),Z1002,Z1002⟩,⟨Z1830,Z7091,Z1830,Z1830⟩,(R u127 Z3257 127)⟩,⟨⟨Z281,(R Z5083 u112 112),Z281,Z281⟩,⟨Z1191,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1191,Z1191⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z7477 u16 16) u80 80),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,Z3582⟩,⟨⟨Z507,(R Z5229 u107 107),Z507,Z507⟩,⟨Z1404,(R (R Z6173 u16 16) u80 80),Z1404,Z1404⟩,(R u113 Z2510 113),Z3842⟩,⟨⟨Z724,(R (R Z5410 u112 112) u126 126),Z724,Z724⟩,⟨Z1553,(R Z6470 u88 88),Z1553,Z1553⟩,(R Z2678 u124 124),(R Z4361 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4961 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1031,(R Z5617 u103 103),Z1031,Z1031⟩,⟨(R Z1869 u104 104),(R (R (R Z7399 u16 16) u80 80) u88 88),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z3352⟩,⟨⟨(R Z323 u8 8),(R (R Z5112 u60 60) u124 124),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1278,(R (R (R (R Z5825 u60 60) u103 103) u107 107) u124 124),Z1278,Z1278⟩,⟨Z2209,Z7513,Z2209,Z2209⟩,Z3644⟩,⟨⟨Z555,(R (R Z5262 u96 96) u107 107),Z555,Z555⟩,⟨Z1425,(R (R Z6294 u16 16) u80 80),Z1425,Z1425⟩,(R u49 Z2527 49),(R Z4077 u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5448 u107 107),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6594,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u120 Z2773 120),(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4558 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z955,(R Z5489 u112 112),Z955,Z955⟩,⟨Z1753,(R (R Z6791 u16 16) u80 80),Z1753,Z1753⟩,(R u113 Z2933 113)⟩,⟨⟨Z175,(R Z5021 u103 103),Z175,Z175⟩,⟨Z1111,(R Z5678 u126 126),Z1111,Z1111⟩,⟨(R Z1972 u104 104),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z3462⟩,⟨⟨Z460,(R (R Z5162 u60 60) u124 124),Z460,Z460⟩,⟨Z1344,Z5990,Z1344,Z1344⟩,⟨(R u109 Z2324 109),(R Z7697 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3733⟩,⟨⟨Z601,Z5313,Z601,Z601⟩,⟨(R u29 Z1477 29),(R (R Z6334 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2579 49),(R (R Z4243 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4655 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z990,(R (R Z5537 u96 96) u112 112),Z990,Z990⟩,⟨(R (R Z1812 u103 103) u107 107),(R (R Z6932 u16 16) u80 80),(R (R Z1812 u103 103) u107 107),(R (R Z1812 u103 103) u107 107)⟩,Z2999⟩,⟨⟨Z244,Z5059,Z244,Z244⟩,⟨Z1148,(R (R (R Z5726 u96 96) u103 103) u107 107),Z1148,Z1148⟩,⟨(R (R Z2053 u8 8) u56 56),(R (R Z7451 u16 16) u80 80),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,Z3531⟩,⟨⟨Z495,(R Z5206 u126 126),Z495,Z495⟩,⟨Z1384,Z6086,Z1384,Z1384⟩,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3794⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5371 u96 96) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1503 29),(R Z6418 u104 104),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R (R Z2650 u56 56) u60 60),Z4319⟩⟩,⟨⟨⟨Z88,Z4928,Z88,Z88⟩,⟨Z1006,(R (R Z5579 u112 112) u126 126),Z1006,Z1006⟩,⟨Z1846,(R (R (R Z7190 u16 16) u80 80) u88 88),Z1846,Z1846⟩,Z3319⟩,⟨⟨(R u72 Z286 72),(R Z5091 u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R Z1196 u88 88),(R (R (R Z5780 u60 60) u112 112) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2174,(R Z7489 u88 88),Z2174,Z2174⟩,Z3613⟩,⟨⟨Z512,(R Z5236 u96 96),Z512,Z512⟩,⟨Z1409,Z6194,Z1409,Z1409⟩,(R u113 Z2514 113),Z3866⟩,⟨⟨Z768,Z5424,Z768,Z768⟩,⟨(R u29 Z1564 29),Z6498,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2714 113),Z4382⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4976 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1038 u88 88),(R Z5633 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z3373⟩,⟨⟨(R u72 Z332 72),(R Z5119 u103 103),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1292 93),(R (R (R (R Z5835 u60 60) u103 103) u124 124) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7534,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3671⟩,⟨⟨(R Z562 u107 107),(R (R Z5274 u60 60) u124 124),(R Z562 u107 107),(R Z562 u107 107)⟩,⟨Z1441,(R (R (R Z6302 u16 16) u80 80) u88 88),Z1441,Z1441⟩,(R u49 Z2531 49),(R (R Z4112 u60 60) u124 124)⟩,⟨⟨Z906,(R Z5457 u96 96),Z906,Z906⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6630 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2810 u56 56),(R Z4469 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4590 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,(R (R (R Z5500 u60 60) u112 112) u124 124),Z968,Z968⟩,⟨Z1759,Z6815,Z1759,Z1759⟩,Z2952⟩,⟨⟨Z181,(R (R (R Z5033 u60 60) u103 103) u124 124),Z181,Z181⟩,⟨Z1127,(R (R Z5693 u107 107) u112 112),Z1127,Z1127⟩,⟨(R Z1976 u104 104),(R (R (R Z7430 u16 16) u80 80) u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,Z3488⟩,⟨⟨Z471,(R (R Z5175 u60 60) u124 124),Z471,Z471⟩,⟨Z1354,Z6034,Z1354,Z1354⟩,⟨(R u109 Z2362 109),Z7738,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3739⟩,⟨⟨Z611,Z5330,Z611,Z611⟩,⟨(R u93 Z1486 93),Z6350,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2591 49),Z4256⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4699 u60 60) u112 112) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z994,Z5552,Z994,Z994⟩,⟨(R (R Z1817 u103 103) u107 107),(R Z6994 u44 44),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z264,Z5064,Z264,Z264⟩,⟨Z1153,(R (R Z5732 u96 96) u107 107),Z1153,Z1153⟩,⟨(R u109 Z2116 109),(R (R Z7459 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3540⟩,⟨⟨Z499,(R Z5214 u103 103),Z499,Z499⟩,⟨Z1391,(R Z6122 u88 88),Z1391,Z1391⟩,(R u49 Z2494 49),Z3810⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z5385 u112 112),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1507 29),Z6434,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R (R Z2654 u56 56) u60 60),Z4336⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4943,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1017,(R Z5593 u112 112),Z1017,Z1017⟩,⟨Z1853,(R (R Z7296 u16 16) u80 80),Z1853,Z1853⟩,Z3325⟩,⟨⟨Z290,(R Z5096 u107 107),Z290,Z290⟩,⟨Z1202,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1202,Z1202⟩,⟨Z2182,Z7497,Z2182,Z2182⟩,Z3618⟩,⟨⟨Z525,(R (R Z5244 u60 60) u124 124),Z525,Z525⟩,⟨Z1413,Z6218,Z1413,Z1413⟩,(R u113 Z2518 113),Z3875⟩,⟨⟨(R Z774 u80 80),(R Z5429 u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1591 93),(R Z6538 u104 104),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2734,(R Z4390 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4993,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1044 29),(R (R Z5645 u112 112) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R (R Z7407 u16 16) u80 80),Z1931,Z1931⟩,Z3412⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),(R Z5127 u96 96),(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1307,(R (R (R Z5850 u60 60) u124 124) u126 126),Z1307,Z1307⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z7572 u88 88),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,Z3682⟩,⟨⟨Z567,(R (R Z5282 u60 60) u124 124),Z567,Z567⟩,⟨(R Z1460 u96 96),(R (R Z6310 u16 16) u80 80),(R Z1460 u96 96),(R Z1460 u96 96)⟩,(R u113 Z2551 113),Z4137⟩,⟨⟨Z923,(R (R Z5462 u96 96) u126 126),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6666,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u120 Z2820 120),(R Z4507 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4612 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z980,(R (R Z5518 u60 60) u124 124),Z980,Z980⟩,⟨Z1763,Z6834,Z1763,Z1763⟩,Z2982⟩,⟨⟨Z187,(R Z5040 u126 126),Z187,Z187⟩,⟨Z1139,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1139,Z1139⟩,⟨Z1990,(R (R (R Z7437 u16 16) u44 44) u80 80),Z1990,Z1990⟩,Z3495⟩,⟨⟨Z477,(R (R (R Z5190 u60 60) u124 124) u126 126),Z477,Z477⟩,⟨Z1358,Z6050,Z1358,Z1358⟩,⟨(R u45 Z2384 45),(R Z7751 u44 44),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3759⟩,⟨⟨Z615,(R (R Z5337 u60 60) u124 124),Z615,Z615⟩,⟨(R u93 Z1491 93),Z6366,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2605 113),(R Z4282 u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z998,(R (R Z5560 u103 103) u107 107),Z998,Z998⟩,⟨Z1822,(R (R Z7080 u16 16) u80 80),Z1822,Z1822⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z273 u8 8),(R (R Z5070 u60 60) u124 124),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1167,(R (R (R Z5738 u96 96) u107 107) u112 112),Z1167,Z1167⟩,⟨Z2144,(R (R (R Z7466 u16 16) u80 80) u104 104),Z2144,Z2144⟩,Z3553⟩,⟨⟨Z503,(R Z5220 u126 126),Z503,Z503⟩,⟨Z1400,Z6146,Z1400,Z1400⟩,(R u49 Z2505 49),Z3821⟩,⟨⟨(R Z719 u80 80),(R Z5398 u112 112),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6454 u88 88),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u120 Z2666 120),(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4955 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1024,(R (R (R Z5605 u60 60) u96 96) u124 124),Z1024,Z1024⟩,⟨Z1860,Z7311,Z1860,Z1860⟩,Z3337⟩,⟨⟨Z300,Z5105,Z300,Z300⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z5808 u60 60) u112 112) u124 124),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2186,(R (R Z7505 u44 44) u88 88),Z2186,Z2186⟩,Z3635⟩,⟨⟨Z543,(R (R Z5255 u60 60) u124 124),Z543,Z543⟩,⟨Z1418,Z6254,Z1418,Z1418⟩,(R u49 Z2523 49),Z3879⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5440 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6570 u104 104),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R Z2757 u56 56),(R (R Z4412 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5003 u96 96),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u93 Z1082 93),(R Z5656 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,(R (R Z7412 u16 16) u80 80),Z1940,Z1940⟩,Z3434⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R Z5141 u96 96),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨Z1317,(R (R (R (R Z5866 u60 60) u112 112) u124 124) u126 126),Z1317,Z1317⟩,⟨(R u109 Z2313 109),(R (R Z7636 u44 44) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3691⟩,⟨⟨(R Z586 u16 16),(R (R Z5295 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z6315 u16 16) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,(R u113 Z2555 113),(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z927,Z5474,Z927,Z927⟩,⟨Z1712,(R (R Z6780 u16 16) u80 80),Z1712,Z1712⟩,(R u120 Z2867 120),(R (R Z4529 u96 96) u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22444 ok22444)
