import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27171 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 127555697705016) (lf 57349)) (node (lf 11745452171) (lf 1144030864524427348) (lf 11745452171) (lf 11745452171)) (node (lf 15638077639) (lf 9371810780636921724982) (lf 15638077639) (lf 15638077639)) (node (lf 1126030764498567338) (lf 6493920521460625080328) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1006739467) (lf 116561319460880) (lf 1006739467) (lf 1006739467)) (node (lf 16174686383) (lf 1135006070465789968) (lf 16174686383) (lf 16174686383)) (node (lf 16174948557) (lf 1130517865075179532) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867061) (lf 130851279847436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076626847213796245654) (lf 123156845821996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810635) (lf 1130537656955863062) (lf 1810635) (lf 1810635)) (node (lf 136905574121656) (lf 7305649324896429572116) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1835200) (lf 1080963977066709046) (lf 1835200) (lf 1835200)) (node (lf 12685058205) (lf 136353669906516) (lf 12685058205) (lf 12685058205)) (node (lf 1990851) (lf 12349300792) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 9002803831672416895012) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335443) (lf 3375473) (lf 130855172161606) (lf 1335443)) (node (lf 846773498580123788) (lf 1135043458626453624) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13758980235) (lf 9298113888429124780108) (lf 13758980235) (lf 13758980235)) (node (lf 132507192090799) (lf 7674674271766769500168) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 42334217805837) (lf 13087506460) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929043885775664726162) (lf 136347495546896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7852433429) (lf 1130504671069667342) (lf 7852433429) (lf 7852433429)) (node (lf 9298276040563618513108) (lf 7305586271203111387150) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 810733704834072708) (lf 819749701120606252) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 136901614297269) (lf 139649654702126) (lf 136901614297269) (lf 136901614297269)) (node (lf 6510321693) (lf 11006148635) (lf 6510321693) (lf 6510321693)) (node (lf 139104999932092) (lf 130851816718356) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 15369412773) (lf 1135012670153392192) (lf 15369412773) (lf 15369412773)) (node (lf 17114325175) (lf 139654620758136) (lf 17114325175) (lf 17114325175)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813)) (node (lf 3424565) (lf 108862657576996) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13221568645) (lf 3441021) (lf 15972810860) (lf 13221568645)) (node (lf 131404458762415) (lf 638992) (lf 131404458762415) (lf 131404458762415)) (node (lf 121509793800333) (lf 10402881644) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856913489) (lf 5534689831825006821388) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 1135014318951071772) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 116558702215196) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426781003847) (lf 16845488142) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204444672231) (lf 91268994875406) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 3825393685) (lf 107214061289518) (lf 3825393685) (lf 3825393685)) (node (lf 94905178124558540946620442) (lf 123157516910646) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353181) (lf 1130537658029604902) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 9076590800270807924758) (lf 3293443) (lf 3293443))) (node (node (lf 11879637157) (lf 1117004865827602499) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 16846028880) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 114360350015526) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4764917767) (lf 1597456) (lf 4764917767) (lf 4764917767)) (node (lf 62125695688749) (lf 1080958476085461008) (lf 62125695688749) (lf 62125695688749)) (node (lf 1712209) (lf 16845438984) (lf 1712209) (lf 1712209)) (node (lf 132507124760752) (lf 8560117989505461846028) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 44531361898505) (lf 13690830915) (lf 44531361898505) (lf 44531361898505)) (node (lf 93696104730989123407855654) (lf 1080949679992717340) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 991319) (lf 1130537656821645332) (lf 991319) (lf 991319)) (node (lf 9372058511608756486326) (lf 8781587005880947834894) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1286173) (lf 954862087988478004) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 117661435084876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123709958095056) (lf 1130534360165761072) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490065) (lf 130851950936086) (lf 3490065) (lf 3490065))) (node (node (lf 12416589961) (lf 136347495546947) (lf 12416589961) (lf 12416589961)) (node (lf 15369674949) (lf 9298239972726016966702) (lf 15369674949) (lf 15369674949)) (node (lf 16712016103) (lf 16846340214) (lf 16712016103) (lf 16712016103)) (node (lf 3440975) (lf 8781587024572645507120) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 135252279214136) (lf 1106053)) (node (lf 1417261) (lf 1117010368419266646) (lf 1417261) (lf 1417261)) (node (lf 14027366537) (lf 9371954895824997842998) (lf 14027366537) (lf 14027366537)) (node (lf 62129722466349) (lf 81372987424776) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624270987) (lf 131948912074768) (lf 13624270987) (lf 13624270987)) (node (lf 132504104607917) (lf 1135007169977434128) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728595) (lf 1071941932861472780) (lf 1728595) (lf 1728595)) (node (lf 136905641320661) (lf 6124985643284297842702) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 3557007381) (lf 16643981379) (lf 3557007381) (lf 3557007381)) (node (lf 35737953558581) (lf 139649520484396) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827019) (lf 747687708499165220) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 91269397528596) (lf 2072827) (lf 2072827))) (node (node (lf 352291) (lf 1144014371850010678) (lf 352291) (lf 352291)) (node (lf 16980091037) (lf 131955757547606) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 936856485035114564) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 7305739405685070168100) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3482023) (lf 9076843033735778336848) (lf 872488965)) (node (lf 26941189349415) (lf 10469212176) (lf 26941189349415) (lf 26941189349415)) (node (lf 42336231399437) (lf 1144031961552699470) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485231) (lf 127552476479496) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 112710479093899) (lf 878300893853155356) (lf 112710479093899) (lf 112710479093899)) (node (lf 31339638464533) (lf 1135023662652096528) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 1130512367651176462) (lf 121510330671253) (lf 121510330671253)) (node (lf 9298262528114529304756) (lf 9002686725987477143566) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 954862087519248516) (lf 94568939372588) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12953526453) (lf 116560312827956) (lf 12953526453) (lf 12953526453)) (node (lf 8389369933) (lf 1130500274633703462) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 6125057705276382412822) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 30239724199943) (lf 1144021520621748288) (lf 30239724199943) (lf 30239724199943)) (node (lf 11806208975238779568176) (lf 8855220876281263800364) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7986815079) (lf 108862053908550) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 11006738468) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 135255903092846) (lf 11074183301)) (node (lf 105015105872015) (lf 16107044880) (lf 105015105872015) (lf 105015105872015)) (node (lf 990906280989769868) (lf 698140414741495816) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129722695729) (lf 82472767504396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43433863553039) (lf 11678277678) (lf 43433863553039) (lf 43433863553039)) (node (lf 6936804533563976614036) (lf 139648446742556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 1130494775867523092) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775440055) (lf 96766553096206) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 466967) (lf 1080971124630487086) (lf 466967) (lf 466967)) (node (lf 1548443) (lf 139650191573046) (lf 1548443) (lf 1548443)) (node (lf 8523620447) (lf 16845684774) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 9076626829067826954262) (lf 3416479) (lf 3416479))) (node (node (lf 12416589991) (lf 1144026466477916236) (lf 12416589991) (lf 12416589991)) (node (lf 1614019) (lf 9150449847353957941294) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 1130538761970434152) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 7305739412282139934768) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208302727) (lf 95668450738192) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605713) (lf 819750793317302288) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192783) (lf 738675560435449868) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 7674728317161321299980) (lf 16577896691) (lf 16577896691))) (node (node (lf 44533509398541) (lf 1597518) (lf 44533509398541) (lf 44533509398541)) (node (lf 105015777091735) (lf 8855401011470265925660) (lf 105015777091735) (lf 105015777091735)) (node (lf 991329) (lf 747680004065943574) (lf 991329) (lf 991329)) (node (lf 66528440295481) (lf 9530343438) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10478164998020038606860) (lf 1080962874132160564) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8389140541) (lf 138552156323916) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 11812429872) (lf 1892581) (lf 1892581)) (node (lf 3440925) (lf 6789149506826970382372) (lf 3440925) (lf 3440925))) (node (node (lf 828759099600830600) (lf 139646433083459) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670172895966150788) (lf 7084369478396991160372) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16712016101) (lf 6493884492663606050824) (lf 16712016101) (lf 16712016101)) (node (lf 3244369) (lf 127555160834096) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 114362363281476) (lf 1597573)) (node (lf 59926672416805) (lf 1117024659922944112) (lf 59926672416805) (lf 59926672416805)) (node (lf 114362498449544) (lf 9371909865326282195008) (lf 114362498449544) (lf 114362498449544)) (node (lf 62129856897103) (lf 7674521149379438624776) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 15944059559947) (lf 136352529055760) (lf 15944059559947) (lf 15944059559947)) (node (lf 3691421747) (lf 1144019866924613648) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 698139315632504846) (lf 14295916691) (lf 14295916691)) (node (lf 139104933028053) (lf 8559955861018387841038) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 46732801187861) (lf 16913031292) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524816023607) (lf 112161863598126) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056403) (lf 1130504672546062372) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 954868685058244672) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 131956428636256) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 138001863508036) (lf 7315693637) (lf 7315693637)) (node (lf 3408175) (lf 101166076067876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 130855843250256) (lf 2483134469)) (node (lf 61026049810471) (lf 954848888546885648) (lf 61026049810471) (lf 61026049810471)) (node (lf 59928551661581) (lf 1144050653250650190) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080995317913796782) (lf 5460875833932270125068) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552835717) (lf 878307490923020316) (lf 112711552835717) (lf 112711552835717)) (node (lf 93089501971846011145191444) (lf 1144050653250650128) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364884) (lf 85221681496078) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 69827109511223) (lf 7231862345302922264590) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 118209782145171) (lf 1080958479508570156) (lf 118209782145171) (lf 118209782145171)) (node (lf 1116998273120780468) (lf 136351522422836) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15101305037) (lf 891803996086911014) (lf 15101305037) (lf 15101305037)) (node (lf 140204310388959) (lf 8560027923010472411158) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10847144907794593103878) (lf 954875284275494988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187618913452080) (lf 9297969755648862617644) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 7674638259462424887334) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3473791) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 783720896249823248) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523106831) (lf 1130500272620437512) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510795824) (lf 90169349013516) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 95667109314694) (lf 12080144436) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857884217955877012) (lf 9371729701549977747484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 882790749048438804) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310323415) (lf 828740404009959438) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 466953) (lf 1144009973803499566) (lf 466953) (lf 466953)) (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 891809493645049904) (lf 15101321431) (lf 15101321431)) (node (lf 3383707) (lf 108861718052886) (lf 3383707) (lf 3383707))) (node (node (lf 15637880999) (lf 116561319460942) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 1008901980485697582) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 138005084799084) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 101166881374256) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 105564055535632) (lf 13355835527) (lf 13355835527)) (node (lf 11215908654132681342992) (lf 1080959575597105168) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53331750395921) (lf 792718755963994124) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577880243) (lf 8560226075896518934540) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389090457605750792) (lf 14362632278) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 135802102669463) (lf 95669054717996) (lf 135802102669463) (lf 135802102669463)) (node (lf 1007709) (lf 1130504671606538262) (lf 1007709) (lf 1007709)) (node (lf 8121131065) (lf 6493929535256949604372) (lf 8121131065) (lf 8121131065))) (node (node (lf 14832345237) (lf 1135006070465912884) (lf 14832345237) (lf 14832345237)) (node (lf 4094009373) (lf 15033172046) (lf 4094009373) (lf 4094009373)) (node (lf 1876131) (lf 891813891691561016) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 8781397866791225835556) (lf 3178789) (lf 3178789))) (node (node (lf 1044936280432230536) (lf 1008922877850550356) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 12027736550504384708614) (lf 7822338320538517733428) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712081641) (lf 76974940848136) (lf 16712081641) (lf 16712081641)) (node (lf 3490139) (lf 134152230699056) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3539307) (lf 936857581392625734) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1144046257687216240) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557309071496) (lf 1008918473160114252) (lf 127557309071496) (lf 127557309071496)) (node (lf 69826438324303) (lf 9076545756577952743432) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 42332338626565) (lf 139646432993296) (lf 42332338626565) (lf 42332338626565)) (node (lf 16308936883) (lf 1080976068271767568) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 747682759824424974) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641074869) (lf 81373390077966) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 99516339626117) (lf 783720904101576748) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639541) (lf 123156980039726) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956932425629850) (lf 1044925283906158628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 9002947938064399990804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12148121765) (lf 1008911880586788928) (lf 12148121765) (lf 12148121765)) (node (lf 12953575607) (lf 136355548954736) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 1130537660042870852) (lf 6778560549) (lf 6778560549)) (node (lf 3211569) (lf 8560181053094384680996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3219847) (lf 15570141288) (lf 4630814725)) (node (lf 91277957943850287122169870) (lf 12080021520) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939107644646129676) (lf 9150666042126304673878) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1974385) (lf 7305550241306580729868) (lf 1974385) (lf 1974385))) (node (node (lf 918828891447050372) (lf 954870333855924252) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 99517816152213) (lf 100066027552796) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 1130537656418992142) (lf 1761367) (lf 1761367)) (node (lf 113038991888536552793096246) (lf 9076536752677232869390) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 117659959222418) (lf 1144021519279570988) (lf 117659959222418) (lf 117659959222418)) (node (lf 516147) (lf 112162400469046) (lf 516147) (lf 516147)) (node (lf 16980353237) (lf 91269867864102) (lf 16980353237) (lf 16980353237)) (node (lf 1148555359906676926) (lf 91269531746326) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 15503581351) (lf 1080976071694614604) (lf 15503581351) (lf 15503581351)) (node (lf 12953559217) (lf 8265060173910305767468) (lf 12953559217) (lf 12953559217)) (node (lf 6912794663) (lf 1130534362313244752) (lf 6912794663) (lf 6912794663)) (node (lf 3473729) (lf 101166210285606) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1543626759) (lf 89620666875920) (lf 1543626759) (lf 1543626759)) (node (lf 8781505959233624260750) (lf 918828887084204048) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100948774286038799349235726) (lf 1044920334828765192) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191877809) (lf 7674638245168773726220) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508519) (lf 7896026204447548293148) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120885333) (lf 1044920335634071572) (lf 8120885333) (lf 8120885333)) (node (lf 9372063017957968363702) (lf 7674737325460087685134) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 221203) (lf 918833290969448500) (lf 221203) (lf 221203)) (node (lf 2056371) (lf 138551351017536) (lf 2056371) (lf 2056371)) (node (lf 1843297) (lf 1130531061630828592) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 114359276273686) (lf 3326217) (lf 3326217))) (node (node (lf 15637815461) (lf 131952334995534) (lf 15637815461) (lf 15637815461)) (node (lf 11953940561512599404548) (lf 8855446057362144362542) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361844068098150) (lf 1130538762373087342) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3457357) (lf 9076689893756261417008) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1122313) (lf 112163272884240) (lf 1122313) (lf 1122313)) (node (lf 11879702701) (lf 819754091852234768) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 1130511268005314572) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 66528306159701) (lf 9003056020057410568204) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14161191059) (lf 15033720928) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 112161729380396) (lf 135801968320663) (lf 135801968320663)) (node (lf 614427) (lf 1130517865746268182) (lf 614427) (lf 614427)) (node (lf 136905641238713) (lf 82473304375316) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 15101075613) (lf 864791194952532022) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 17046683726) (lf 12953559213) (lf 12953559213)) (node (lf 1892515) (lf 1130534360702631992) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 6789194542823244169252) (lf 3309861) (lf 3309861))) (node (node (lf 90068884478223274941366282) (lf 1117009263874179139) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1035945575395639430) (lf 9298167918430513791028) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 109412288176133265261412394) (lf 6789041405042750504968) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3408225) (lf 8560226100085774745656) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3162467) (lf 12348915768) (lf 90119)) (node (lf 15772016811) (lf 1144030862041055299) (lf 15772016811) (lf 15772016811)) (node (lf 14027382921) (lf 8855401025763917086774) (lf 14027382921) (lf 14027382921)) (node (lf 68727060930667) (lf 7674512142180183867400) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9597722763) (lf 123156241842192) (lf 9597722763) (lf 9597722763)) (node (lf 132504104607919) (lf 918834384642424848) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353741) (lf 1044920335097200652) (lf 132506252353741) (lf 132506252353741)) (node (lf 66528305913909) (lf 134149814779916) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1220629) (lf 16107044931) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651826838) (lf 131952938975276) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056413) (lf 1130538756467507222) (lf 2056413) (lf 2056413)) (node (lf 1024123) (lf 8560027921910960783380) (lf 1024123) (lf 1024123))) (node (node (lf 15033958556) (lf 1116992774085738550) (lf 15033958556) (lf 15033958556)) (node (lf 16980091061) (lf 138552693194836) (lf 16980091061) (lf 16980091061)) (node (lf 1990819) (lf 16845832248) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 9076590807967389319204) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597587) (lf 3408241) (lf 135253218738246) (lf 1597587)) (node (lf 846771849111306380) (lf 1144052854756982908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 8855446073854818779212) (lf 15772246155) (lf 15772246155)) (node (lf 140203907735783) (lf 8781478916191355863048) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 80999653353768227677749252) (lf 774708756574732316) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 138546787237904) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 882790748645785614) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040563618513076) (lf 7674521152677973508110) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 954848892909928580) (lf 864785697394393132) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526455) (lf 105565196386356) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 11007123492) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054572732) (lf 9076897043945958047764) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229502117) (lf 1135012667535679552) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325167) (lf 139654889193596) (lf 17114325167) (lf 17114325167)) (node (lf 15369543845) (lf 1130517868967493702) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 114360215797796) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10000375941) (lf 3473789) (lf 16375513196) (lf 10000375941)) (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 990906280989769924) (lf 698134917183275016) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129856913457) (lf 7674512144379207122956) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43431850270731) (lf 1144021518205829148) (lf 43431850270731) (lf 43431850270731)) (node (lf 134702591025301) (lf 117658213859356) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 698140415546802196) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204444672215) (lf 6789194530728616263694) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 188437) (lf 954858789453594670) (lf 188437) (lf 188437)) (node (lf 1564861) (lf 131953610063926) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 1130538757541249062) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 96767089967126) (lf 3318163) (lf 3318163))) (node (node (lf 12416508069) (lf 1117004870861127756) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 8264952088618760306734) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 127553751580776) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 130853024677926) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4765048839) (lf 94568939094032) (lf 4765048839) (lf 4765048839)) (node (lf 35737416622097) (lf 1135001672419213328) (lf 35737416622097) (lf 35737416622097)) (node (lf 53331750412365) (lf 698136016963354636) (lf 53331750412365) (lf 53331750412365)) (node (lf 1085498367650955440) (lf 828739304498331660) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44533509398543) (lf 13691805772) (lf 44533509398543) (lf 44533509398543)) (node (lf 93696104730989123407855638) (lf 1116978477548552220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967253) (lf 1130538756333289492) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 114358739402766) (lf 2039929) (lf 2039929))) (node (node (lf 10478020865789331144716) (lf 954870335466537012) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 123158993305676) (lf 4362575925) (lf 4362575925)) (node (lf 843877) (lf 1130537658700693552) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 134150485868566) (lf 3424537) (lf 3424537))) (node (node (lf 15637881009) (lf 136352529055822) (lf 15637881009) (lf 15637881009)) (node (lf 14295801989) (lf 9298276001523035996206) (lf 14295801989) (lf 14295801989)) (node (lf 1908967) (lf 5239505895649074839560) (lf 1908967) (lf 1908967)) (node (lf 3457359) (lf 114361021104176) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 8560226106682844512324) (lf 1138821)) (node (lf 24741897609229) (lf 1135024762163740739) (lf 24741897609229) (lf 24741897609229)) (node (lf 15637979273) (lf 9150666024534118629430) (lf 15637979273) (lf 15637979273)) (node (lf 68726792233005) (lf 6124994647185017716744) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624500363) (lf 131954482479120) (lf 13624500363) (lf 13624500363)) (node (lf 16174817457) (lf 1144014369366392848) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 1130534357749841932) (lf 5839167571) (lf 5839167571)) (node (lf 136905641320629) (lf 6493920524759159963662) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5704491029) (lf 16644595832) (lf 5704491029) (lf 5704491029)) (node (lf 3825655861) (lf 98967723868206) (lf 3825655861) (lf 3825655861)) (node (lf 2056415) (lf 792723704772952100) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 6789194534027151147028) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 1351843) (lf 1351843)) (node (lf 1564735) (lf 136353804124246) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1130517868833275972) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 8560118002699601379364) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 127557308317776) (lf 1409359877)) (node (lf 26941189316623) (lf 774704900767711248) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1080987063388209230) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773452463) (lf 9127690248) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112711552835723) (lf 819744752848519196) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864357) (lf 1080987063388209168) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 936833944174329870) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040562678857908) (lf 9076473702282449567758) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1237015) (lf 107213927071788) (lf 1237015) (lf 1237015)) (node (lf 136902151184565) (lf 117659824472116) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241755165) (lf 1130504672680280102) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902398014) (lf 6493992586751244533782) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 56628540203047) (lf 112155421147203) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441187619047702584) (lf 9371729710346070769708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047274567) (lf 138001997725766) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 130852890460196) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 16643981328) (lf 131404458746023) (lf 131404458746023)) (node (lf 990904631520952460) (lf 738675560167014408) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129722499121) (lf 6125057699778824273932) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961448974183116652550) (lf 11677491246) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 9002857885867424759972) (lf 7527046286976412385308) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1130500273425743892) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775308983) (lf 7305739393590442262542) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 3825377289) (lf 1116988376039227438) (lf 3825377289) (lf 3825377289)) (node (lf 2056381) (lf 112163071557696) (lf 2056381) (lf 2056381)) (node (lf 6376054863) (lf 1130504673351368752) (lf 6376054863) (lf 6376054863)) (node (lf 3482023) (lf 101165136543766) (lf 3482023) (lf 3482023))) (node (node (lf 11879637129) (lf 1144026463994478659) (lf 11879637129) (lf 11879637129)) (node (lf 1630403) (lf 918829986730311726) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 16846225512) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 7674674293757002055728) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355786375) (lf 98966985670672) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446957) (lf 864786790262095888) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750412305) (lf 1130493675819008012) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662547) (lf 882782500026875916) (lf 16443662547) (lf 16443662547))) (node (node (lf 44533509398537) (lf 14228414548) (lf 44533509398537) (lf 44533509398537)) (node (lf 135802505339063) (lf 9150593952646429409308) (lf 135802505339063) (lf 135802505339063)) (node (lf 1549304248956272724) (lf 1130494776001740822) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 8121147449) (lf 130851414065166) (lf 8121147449) (lf 8121147449))) (node (node (lf 85837127663780156267462668) (lf 1116991674574110772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 139651667968076) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 16845766704) (lf 1925349) (lf 1925349)) (node (lf 3473693) (lf 7231871364596804927524) (lf 3473693) (lf 3473693))) (node (node (lf 1044936280432230564) (lf 139651063988302) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1630279) (lf 8264961099116549947444) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 6789032397843495747592) (lf 16712016101) (lf 16712016101)) (node (lf 3277145) (lf 1071953475720282160) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 127556503011396) (lf 1138823)) (node (lf 59926672416781) (lf 1117024662070427760) (lf 59926672416781) (lf 59926672416781)) (node (lf 1044949476048404616) (lf 9150666030031676768320) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 69826572574799) (lf 8559964864919107715080) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 24740152582155) (lf 138549404860432) (lf 24740152582155) (lf 24740152582155)) (node (lf 3691405331) (lf 112155421147152) (lf 3691405331) (lf 3691405331)) (node (lf 16309215443) (lf 698140415144149006) (lf 16309215443) (lf 16309215443)) (node (lf 139104933028021) (lf 666610817424326670) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 99516339626131) (lf 17046986878) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120639543) (lf 11677581358) (lf 8120639543) (lf 8120639543)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 7674737328758622568468) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351717) (lf 954868679756505152) (lf 1351717) (lf 1351717)) (node (lf 4228309039) (lf 136354475212896) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1071964473856475204) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 9002893903664964468772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630618117) (lf 3342711) (lf 134154378182736) (lf 4630618117)) (node (lf 61026049777679) (lf 1134992876326060048) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 9150548947436481200212) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1144046262788374702) (lf 5534662810227242549260) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 112711552966797) (lf 918841536836894748) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593337380) (lf 1144052852273938448) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098995421161226388) (lf 137998239629326) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 66528440148023) (lf 7305649321597894688782) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 118209782145159) (lf 1080971124496269356) (lf 118209782145159) (lf 118209782145159)) (node (lf 516157) (lf 138550545711156) (lf 516157) (lf 516157)) (node (lf 16980386013) (lf 1130512369261789222) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678942) (lf 90170020102166) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10847144912192639614982) (lf 963882483530252364) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575609) (lf 7527091331768779194412) (lf 12953575609) (lf 12953575609)) (node (lf 7449927719) (lf 16845946950) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 9076590809066900946982) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1543577607) (lf 3506559) (lf 1543577607) (lf 1543577607)) (node (lf 8781442908838841073806) (lf 810742494416699408) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028331806735) (lf 882790748243132424) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488242360368) (lf 7674593209172499939340) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 11678113930) (lf 13087703092) (lf 11678113930) (lf 11678113930)) (node (lf 9002857885867424645268) (lf 7527082315773431414812) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 891797948303196180) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 140204310192311) (lf 8781478919489890746382) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1261038683465875464) (lf 1144021519413788718) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 2056383) (lf 123158187999296) (lf 2056383) (lf 2056383)) (node (lf 17114603743) (lf 1130512369932877872) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 8560226081394077073430) (lf 3178761) (lf 3178761))) (node (node (lf 15637733513) (lf 117653516173379) (lf 15637733513) (lf 15637733513)) (node (lf 55531042086981) (lf 1116988373153202222) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 1269868) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3342663) (lf 7674728336952530599984) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 105557613084688) (lf 11208417415) (lf 11208417415)) (node (lf 11216124835161333678124) (lf 1116988373152940048) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 62127843418129) (lf 1130500272888872972) (lf 62127843418129) (lf 62127843418129)) (node (lf 16309182643) (lf 936825695555420172) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389090457605734408) (lf 14362001475) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100617327796375) (lf 98967589650476) (lf 100617327796375) (lf 100617327796375)) (node (lf 761883) (lf 1130511268676403222) (lf 761883) (lf 761883)) (node (lf 8121032761) (lf 6789077440436839301140) (lf 8121032761) (lf 8121032761))) (node (node (lf 12684861581) (lf 1135014320561684532) (lf 12684861581) (lf 12684861581)) (node (lf 8389107757) (lf 16107044942) (lf 8389107757) (lf 8389107757)) (node (lf 1925351) (lf 1130512370469748792) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 9002758795676143108132) (lf 3195173) (lf 3195173))) (node (node (lf 1044936280432214152) (lf 1080980466318344259) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 15503909063) (lf 7896161325630509187124) (lf 15503909063) (lf 15503909063)) (node (lf 1974505) (lf 5460875831733246869512) (lf 1974505) (lf 1974505)) (node (lf 3539291) (lf 107764488110136) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204363) (lf 3244397) (lf 9076734941847163109446) (lf 1204363)) (node (lf 6936768500368374268044) (lf 1144046259834699888) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5302231115) (lf 1080976068271784012) (lf 5302231115) (lf 5302231115)) (node (lf 69826438291535) (lf 6789194527430081380360) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 24740957921293) (lf 139651063988240) (lf 24740957921293) (lf 24740957921293)) (node (lf 12282388627) (lf 1135019264605519888) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 1130494775464869902) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 6051207674188580175886) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 117108525670533) (lf 878297596391964716) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705081) (lf 131953073193006) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 90170356236324) (lf 6510321749) (lf 6510321749)) (node (lf 139105000128732) (lf 114359142055956) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 11611185285) (lf 1080969474624847936) (lf 11611185285) (lf 11611185285)) (node (lf 12953575599) (lf 138554572243056) (lf 12953575599) (lf 12953575599)) (node (lf 16443580645) (lf 1130538759554515012) (lf 16443580645) (lf 16443580645)) (node (lf 3244337) (lf 8781541981979301953572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3375485) (lf 130857453863016) (lf 9463472261)) (node (lf 97318524510375) (lf 12214255632) (lf 97318524510375) (lf 97318524510375)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946281) (lf 7674485122781442850828) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 918828892453707914) (lf 1080971123422527516) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702322573461) (lf 105563585773596) (lf 134702322573461) (lf 134702322573461)) (node (lf 7986667591) (lf 1130538755930636302) (lf 7986667591) (lf 7986667591)) (node (lf 140204444672243) (lf 90169483231246) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 963870385950048390) (lf 819750800632234030) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516139) (lf 12214452278) (lf 516139) (lf 516139)) (node (lf 14832803997) (lf 137999850242086) (lf 14832803997) (lf 14832803997)) (node (lf 9408965512754617893054) (lf 6789194535126662774806) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059360903) (lf 1080976068271767619) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953526449) (lf 9150503889449974857772) (lf 12953526449) (lf 12953526449)) (node (lf 16040927463) (lf 1130537660848177232) (lf 16040927463) (lf 16040927463)) (node (lf 3506497) (lf 107763280150566) (lf 3506497) (lf 3506497)))) (node (node (node (lf 2617368583) (lf 107212852920336) (lf 2617368583) (lf 2617368583)) (node (lf 1450033) (lf 94563234840592) (lf 1450033) (lf 1450033)) (node (lf 100949364581849158054887438) (lf 85221278842888) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 132507124957392) (lf 9002803818478277361676) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 26939175854093) (lf 12885450816) (lf 26939175854093) (lf 26939175854093)) (node (lf 65424767508503) (lf 8264961085922410414108) (lf 65424767508503) (lf 65424767508503)) (node (lf 712789) (lf 1071941933398343700) (lf 712789) (lf 712789)) (node (lf 9372063017957968232630) (lf 8560181040999756775438) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1286299) (lf 918833285130903604) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 139650862661696) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 96767426002992) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3244301) (lf 1044917584170647574) (lf 3244301) (lf 3244301))) (node (node (lf 12416491657) (lf 131948912164931) (lf 12416491657) (lf 12416491657)) (node (lf 11953940565910645915652) (lf 9298167915131978907694) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098148) (lf 16846274670) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3490125) (lf 108863462883376) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1188959098322862084) (lf 5235040272) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 106114751783085) (lf 98961281417232) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716473473078771728) (lf 891797947766325260) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 68727329415253) (lf 127552744914956) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013723795) (lf 15033172035) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 11543363628) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 1130531059885998102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 136905708437736) (lf 6125057704176870785044) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1573020) (lf 918834384642531382) (lf 1573020) (lf 1573020)) (node (lf 12953559197) (lf 117661971955796) (lf 12953559197) (lf 12953559197)) (node (lf 1990891) (lf 1130537659237564472) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 7231916400593078714404) (lf 3326245) (lf 3326245))) (node (node (lf 11745468587) (lf 1117009268907638868) (lf 11745468587) (lf 11745468587)) (node (lf 14027382981) (lf 9372080995515052818484) (lf 14027382981) (lf 14027382981)) (node (lf 16040943819) (lf 7674485120582419595272) (lf 16040943819) (lf 16040943819)) (node (lf 3473761) (lf 936849884811231288) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 548871) (lf 3228003) (lf 130854232637496) (lf 548871)) (node (lf 15771984011) (lf 1144030866671910996) (lf 15771984011) (lf 15771984011)) (node (lf 15637995657) (lf 9150593966940080570422) (lf 15637995657) (lf 15637995657)) (node (lf 68727060930637) (lf 8781316786604770230280) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476770955) (lf 123158389325840) (lf 11476770955) (lf 11476770955)) (node (lf 12953460909) (lf 100060793061392) (lf 12953460909) (lf 12953460909)) (node (lf 16175079633) (lf 85221547278348) (lf 16175079633) (lf 16175079633)) (node (lf 68727329169461) (lf 5534689832924518449166) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329107) (lf 16107724912) (lf 1946329107) (lf 1946329107)) (node (lf 9076653868811560468630) (lf 136350985551916) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 10403102742) (lf 1810587) (lf 1810587)) (node (lf 1040507) (lf 9076536755975767752724) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1135007172595253302) (lf 303139) (lf 303139)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 891820488761327684) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 96768029491236) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 1044949470007853136) (lf 7158066364012550996100)) (node (lf 846773498580074636) (lf 1144052852273938499) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1053954476615417994) (lf 9298167931624653324364) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 132507192058031) (lf 101164197019656) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81000834017446539126980612) (lf 878296495806578716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339638579237) (lf 139646433083408) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1130511268139532302) (lf 117112149942421) (lf 117112149942421)) (node (lf 9298276040563618382004) (lf 8559964868217642598414) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 954862087519248530) (lf 918828892922937388) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184567) (lf 112162266251316) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369941) (lf 16845668388) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 134150351650836) (lf 2089087) (lf 2089087))) (node (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 7084333445201925619756) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 1044943975603830854) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 9076843009546522525732) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3506557) (lf 16509747308) (lf 11074117765)) (node (lf 131403384971431) (lf 14362001424) (lf 131403384971431) (lf 131403384971431)) (node (lf 8117504253868195217548) (lf 698136016694919176) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856716849) (lf 666609717912698892) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 25839664226311) (lf 11544059948) (lf 25839664226311) (lf 25839664226311)) (node (lf 134702859460757) (lf 131951865233436) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 1130493676355878932) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204444672183) (lf 7674638246268285353998) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 3825393673) (lf 963865988708352046) (lf 3825393673) (lf 3825393673)) (node (lf 1548467) (lf 136351656640566) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 11140382747) (lf 6510338135) (lf 6510338135)) (node (lf 3326211) (lf 7305739397988488773654) (lf 3326211) (lf 3326211))) (node (node (lf 11208532105) (lf 1135019267223158860) (lf 11208532105) (lf 11208532105)) (node (lf 614467) (lf 8264961095818015064110) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 138004279427176) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 134151559610406) (lf 3227973) (lf 3227973)))) (node (node (node (lf 9597689991) (lf 94562496643088) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446959) (lf 1144008871808172048) (lf 62126769446959) (lf 62126769446959)) (node (lf 62127843434573) (lf 698139315498287116) (lf 62127843434573) (lf 62127843434573)) (node (lf 132506722107568) (lf 9002839847275296391180) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 26939175837705) (lf 1335374) (lf 26939175837705) (lf 26939175837705)) (node (lf 101717107957927) (lf 1144000075715428380) (lf 101717107957927) (lf 101717107957927)) (node (lf 794709) (lf 16845537300) (lf 794709) (lf 794709)) (node (lf 66528440393833) (lf 9076842997451894620174) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10478164980977407000588) (lf 1008913530995081268) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 131955086458956) (lf 4362575917) (lf 4362575917)) (node (lf 942181) (lf 1130538758212337712) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 135249997512726) (lf 3375389) (lf 3375389))) (node (node (lf 15637815433) (lf 138551552344142) (lf 15637815433) (lf 15637815433)) (node (lf 125908377247941) (lf 9372062977818008420398) (lf 125908377247941) (lf 125908377247941)) (node (lf 136905372803301) (lf 5460866824533992112136) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539279) (lf 1044931877821808688) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 936856481880997956) (lf 1204357)) (node (lf 59926403964965) (lf 1144031961552699459) (lf 59926403964965) (lf 59926403964965)) (node (lf 15638077577) (lf 9372026953419035902006) (lf 15638077577) (lf 15638077577)) (node (lf 110016382146554406048989228) (lf 6493929528659879837704) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7453250302387237781643) (lf 136350381572112) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1080969475564880044) (lf 1080969471201902608) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430150867) (lf 10403020812) (lf 14430150867) (lf 14430150867)) (node (lf 139104664576213) (lf 7305577264003856629774) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704687637) (lf 16912769148) (lf 5704687637) (lf 5704687637)) (node (lf 66524279136309) (lf 100067235512366) (lf 66524279136309) (lf 66524279136309)) (node (lf 1826971) (lf 1130500274499485732) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 96766955749396) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 918839882200670272) (lf 1368227) (lf 1368227)) (node (lf 4362592311) (lf 138552827412566) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 1044942876092203076) (lf 7047258149) (lf 7047258149)) (node (lf 3506477) (lf 9002839860469435924516) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 1071971067906326608) (lf 2483101701)) (node (lf 61026184060967) (lf 810733698323546128) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 1117024657037197390) (lf 44535388872717) (lf 44535388872717)) (node (lf 1144046262788374758) (lf 130851011411976) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 95118293049477) (lf 878301993364799516) (lf 95118293049477) (lf 95118293049477)) (node (lf 64325255864341) (lf 1135039055815114768) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098999269653364932) (lf 1044920335231418382) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 82472901722126) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 954870334929666092) (lf 3691175943) (lf 3691175943)) (node (lf 16711622837) (lf 123157382692916) (lf 16711622837) (lf 16711622837)) (node (lf 8389369885) (lf 882796796832153638) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544365527102) (lf 7231862349700968775702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10846928735012479320070) (lf 112163272900684) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1441187619047702576) (lf 7527082324569524437036) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047274535) (lf 1130534361642156102) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 134151425392676) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 16912449552) (lf 131403384938639) (lf 131403384938639)) (node (lf 990906280989720716) (lf 747682759421771784) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 62129454063665) (lf 738667311950757900) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 95667109314694) (lf 13087653934) (lf 95667109314694) (lf 95667109314694)) (node (lf 9002857885867424759956) (lf 783712102304301084) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 828747553519894548) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310421719) (lf 7674674275065304383502) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 172041) (lf 1135002774548742190) (lf 172041) (lf 172041)) (node (lf 1564851) (lf 12885540928) (lf 1564851) (lf 1564851)) (node (lf 8523604055) (lf 882802294390292528) (lf 8523604055) (lf 8523604055)) (node (lf 3514795) (lf 107762206408726) (lf 3514795) (lf 3514795))) (node (node (lf 15637815463) (lf 1144026468625399884) (lf 15637815463) (lf 15637815463)) (node (lf 1663171) (lf 9371864819434403758126) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 130852286480492) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 9002839867066505691184) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134610055) (lf 98960543219728) (lf 10134610055) (lf 10134610055)) (node (lf 62125695672337) (lf 95662746484752) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434513) (lf 747682759690207244) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 107761535320076) (lf 16443662515) (lf 16443662515))) (node (node (lf 10035389073414974177288) (lf 14227767363) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 101717107859607) (lf 9371954881531346681884) (lf 101717107859607) (lf 101717107859607)) (node (lf 778333) (lf 792718756635082774) (lf 778333) (lf 778333)) (node (lf 8121131113) (lf 134149948997646) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537312397) (lf 1116999922052169780) (lf 10537312397) (lf 10537312397)) (node (lf 4094074909) (lf 14227767374) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 882806692436803640) (lf 1990885) (lf 1990885)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 1044931881714614408) (lf 963886874261880899) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 56630151012359) (lf 9150404814656219037748) (lf 56630151012359) (lf 56630151012359)) (node (lf 1908965) (lf 7674476113383164837896) (lf 1908965) (lf 1908965)) (node (lf 3359067) (lf 11812044848) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 130855037943876) (lf 1204359)) (node (lf 59926403915789) (lf 1135039058432458864) (lf 59926403915789) (lf 59926403915789)) (node (lf 127556637982856) (lf 9372062987713613070400) (lf 127556637982856) (lf 127556637982856)) (node (lf 69826572574767) (lf 9076473698983914684424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42333143932939) (lf 138551552344080) (lf 42333143932939) (lf 42333143932939)) (node (lf 12282405043) (lf 954875276826345488) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 1130485979371716622) (lf 14430134419) (lf 14430134419)) (node (lf 136905641205973) (lf 8781316789903305113614) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 117108525670547) (lf 17046683715) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543157) (lf 116559910174766) (lf 4362543157) (lf 4362543157)) (node (lf 2056395) (lf 891802896575283236) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 108861583835156) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10773348923200854310916) (lf 963875884313002048) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8523341879) (lf 138553498501216) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 1130534361507938372) (lf 7852564549) (lf 7852564549)) (node (lf 3522863) (lf 9076680879959936892964) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2483200005) (lf 3449251) (lf 135253889826896) (lf 2483200005)) (node (lf 91277957943850287122169894) (lf 11543085072) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 9298167936022699835476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1144046262788341934) (lf 6493893502061884063756) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 774704907278172292) (lf 107212853329948) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93091568025198314593337364) (lf 94568469331996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9003002017000365523092) (lf 1071941932995690510) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975260727) (lf 8560027918612425900046) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 100065692762246) (lf 1116987276527599660) (lf 100065692762246) (lf 100065692762246)) (node (lf 499755) (lf 139650057355316) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 1130517866820010022) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443678910) (lf 6494001593950499291158) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12282355879) (lf 1008918477656555596) (lf 12282355879) (lf 12282355879)) (node (lf 12953575601) (lf 8855301941074556616748) (lf 12953575601) (lf 12953575601)) (node (lf 7986798663) (lf 1044949473161969744) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 96768163708966) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617319431) (lf 3539327) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959783715651726) (lf 819749693805658128) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 61028197523471) (lf 891797947497889800) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312604388730732592) (lf 91268860657676) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11678113926) (lf 12215148598) (lf 11678113926) (lf 11678113926)) (node (lf 1499191) (lf 7896017197248293535772) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 1130512368053829652) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 135805189939383) (lf 101164599672846) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1269787) (lf 864790095440904244) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 131954281152576) (lf 1466539) (lf 1466539)) (node (lf 17114587351) (lf 936845489918836784) (lf 17114587351) (lf 17114587351)) (node (lf 3211529) (lf 8781587010278994346006) (lf 3211529) (lf 3211529))) (node (node (lf 12416589989) (lf 117660831105102) (lf 12416589989) (lf 12416589989)) (node (lf 46734412128261) (lf 8855401021365870575662) (lf 46734412128261) (lf 46734412128261)) (node (lf 1621357445551800420) (lf 2056300) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375437) (lf 107763951239216) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13355901063) (lf 107215269134352) (lf 13355901063) (lf 13355901063)) (node (lf 11216124826914795126800) (lf 1135002771930857488) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 62128917192721) (lf 828747552983023628) (lf 62128917192721) (lf 62128917192721)) (node (lf 9224480056519836713138) (lf 8781587004781436207116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 100067101294636) (lf 135801968418967) (lf 135801968418967)) (node (lf 778315) (lf 891797948437413910) (lf 778315) (lf 778315)) (node (lf 136905775554793) (lf 7674521155976508391444) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14832345229) (lf 1144013272338382900) (lf 14832345229) (lf 14832345229)) (node (lf 8389107741) (lf 16643981390) (lf 8389107741) (lf 8389107741)) (node (lf 1990887) (lf 1130531062167699512) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 9076545771971115532324) (lf 3227941) (lf 3227941))) (node (node (lf 1400875) (lf 1080980471888609364) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 8265096207105371308084) (lf 14430036103) (lf 14430036103)) (node (lf 2040041) (lf 5534662808028219293704) (lf 2040041) (lf 2040041)) (node (lf 3318163) (lf 9076689898154307928120) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335435) (lf 3309933) (lf 114362497499206) (lf 1335435)) (node (lf 846773498580123812) (lf 1135043456478969976) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7181279307) (lf 1117004865827618892) (lf 7181279307) (lf 7181279307)) (node (lf 69826438094895) (lf 7674638242969750470664) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 42333143965709) (lf 10940022812) (lf 42333143965709) (lf 42333143965709)) (node (lf 16308953267) (lf 117653516173328) (lf 16308953267) (lf 16308953267)) (node (lf 7852433477) (lf 792718756098211854) (lf 7852433477) (lf 7852433477)) (node (lf 139104664330421) (lf 6124994650483552600078) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 117110136348821) (lf 810742501865848876) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115288719541) (lf 136351119769646) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510321741) (lf 137999716024356) (lf 6510321741) (lf 6510321741)) (node (lf 139105000128700) (lf 127553281785876) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 15369347237) (lf 1116998271643877440) (lf 15369347237) (lf 15369347237)) (node (lf 17114341567) (lf 139654083887216) (lf 17114341567) (lf 17114341567)) (node (lf 15638241445) (lf 13154607172) (lf 15638241445) (lf 15638241445)) (node (lf 3375413) (lf 9002902910864219226148) (lf 3375413) (lf 3375413)))) (node (node (node (lf 10000343173) (lf 3391869) (lf 134155988795496) (lf 10000343173)) (node (lf 97318524477583) (lf 12885426192) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 9298240000213807661152) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946257) (lf 8559928838321111941132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7527046286980775231620) (lf 1116982328255512604) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 103916265447589) (lf 112160655638556) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839052823) (lf 9529679886) (lf 5839052823) (lf 5839052823)) (node (lf 136905775538391) (lf 6789149494732342476814) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 117659959222406) (lf 864786796906020910) (lf 117659959222406) (lf 117659959222406)) (node (lf 516123) (lf 116560447045686) (lf 516123) (lf 516123)) (node (lf 16980353229) (lf 1071947981182058534) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 7305703369191469744150) (lf 3162371) (lf 3162371))) (node (node (lf 127005875364007) (lf 1080976073842098252) (lf 127005875364007) (lf 127005875364007)) (node (lf 869299194305118384) (lf 9298077842039919706156) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577798375) (lf 1130538760359821392) (lf 16577798375) (lf 16577798375)) (node (lf 3522881) (lf 108862791794726) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 1335312) (lf 4764852231) (lf 4764852231)) (node (lf 35737416622125) (lf 954857684640038928) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 1071941932593037320) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507124957360) (lf 96766418878476) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 44531361898509) (lf 13087801408) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258023) (lf 7822338307344378200092) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967255) (lf 1130534358286712852) (lf 8120967255) (lf 8120967255)) (node (lf 9150697582724241866934) (lf 9076689875064563744782) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1269907) (lf 918841538447507508) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 13690847308) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 138000521330736) (lf 15101321425) (lf 15101321425)) (node (lf 3244303) (lf 127553416003606) (lf 3244303) (lf 3244303))) (node (node (lf 15637880997) (lf 131954482479182) (lf 15637880997) (lf 15637880997)) (node (lf 14295867589) (lf 9371954891426951331886) (lf 14295867589) (lf 14295867589)) (node (lf 16175145191) (lf 16375832692) (lf 16175145191) (lf 16175145191)) (node (lf 3359055) (lf 8560226095687728234544) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1122439) (lf 13086867472) (lf 1122439) (lf 1122439)) (node (lf 132503030849709) (lf 954862082686615568) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396716473473078755344) (lf 1130512367516958732) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 68727329415221) (lf 1098955282677858316) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 14161207443) (lf 15033983072) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 116559775957036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827037) (lf 137998776500246) (lf 1827037) (lf 1827037)) (node (lf 136905708437688) (lf 6493992585651732906004) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1835164) (lf 954863187500105782) (lf 1835164) (lf 1835164)) (node (lf 16980123837) (lf 123159530176596) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 1130538758749208632) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 7305703376888051138596) (lf 3162407) (lf 3162407))) (node (node (lf 11611234443) (lf 1135023665269669972) (lf 11611234443) (lf 11611234443)) (node (lf 15637995717) (lf 7896071254737473241142) (lf 15637995717) (lf 15637995717)) (node (lf 16040943787) (lf 78074452492296) (lf 16040943787) (lf 16040943787)) (node (lf 3490145) (lf 9076734934150581715000) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 134152767569976) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 1080981565829988419) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15638077637) (lf 9298167919530025418806) (lf 15638077637) (lf 15638077637)) (node (lf 68727060930605) (lf 9076464691784659927048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624254603) (lf 131952334995472) (lf 13624254603) (lf 13624254603)) (node (lf 16174686381) (lf 1116992771199516688) (lf 16174686381) (lf 16174686381)) (node (lf 131956429430988) (lf 137998105411596) (lf 131956429430988) (lf 131956429430988)) (node (lf 112434528969722038816768052) (lf 6051198666989325418510) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004465171) (lf 16644333688) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 138550008840236) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 16845553686) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 9002758786880050085908) (lf 1007723) (lf 1007723))) (node (node (lf 319523) (lf 1135007169977540662) (lf 319523) (lf 319523)) (node (lf 16980091053) (lf 123159664394326) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 7231952429390097743908) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3457393) (lf 8781695128555888640080) (lf 1089541)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1080981565829988430) (lf 1679437) (lf 1679437)) (node (lf 140203907735727) (lf 114358336749576) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95118293049483) (lf 878297595318222876) (lf 95118293049483) (lf 95118293049483)) (node (lf 64324987412517) (lf 1117009263874179088) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319253) (lf 891797947900542990) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150688575524852891828) (lf 8781325797102559870990) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 954862087049461892) (lf 918841537910636588) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622839) (lf 12080234548) (lf 16711622839) (lf 16711622839)) (node (lf 6241820701) (lf 792724804284579878) (lf 6241820701) (lf 6241820701)) (node (lf 14093884496544902529118) (lf 135249863294996) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1368103) (lf 1144019869408149568) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 7527055302971760164908) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449944167) (lf 1130531063107223622) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 127554355527716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3539325) (lf 134156391448686) (lf 13221601413)) (node (lf 131403384971407) (lf 15033171984) (lf 131403384971407) (lf 131403384971407)) (node (lf 936861435992506508) (lf 698139315229851656) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129722695761) (lf 675616917167456268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43431850270727) (lf 13087637548) (lf 43431850270727) (lf 43431850270727)) (node (lf 134702322458773) (lf 136349911810076) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 747682760227078164) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775440087) (lf 8781442890692871716878) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 188425) (lf 1080959579020197934) (lf 188425) (lf 188425)) (node (lf 1548459) (lf 138550679928886) (lf 1548459) (lf 1548459)) (node (lf 6510338127) (lf 11141341222) (lf 6510338127) (lf 6510338127)) (node (lf 3350935) (lf 7674674279463350894614) (lf 3350935) (lf 3350935))) (node (node (lf 15637733541) (lf 1135019269370642508) (lf 15637733541) (lf 15637733541)) (node (lf 680003) (lf 8855301942174068244526) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 7231952435987167510576) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134560903) (lf 107213926793232) (lf 10134560903) (lf 10134560903)) (node (lf 62125695688721) (lf 810743593928343568) (lf 62125695688721) (lf 62125695688721)) (node (lf 44535523155985) (lf 698140415009931276) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986913395) (lf 101164465455116) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 639043) (lf 44531361882121) (lf 44531361882121)) (node (lf 135802102669491) (lf 7896161312436369653788) (lf 135802102669491) (lf 135802102669491)) (node (lf 991317) (lf 738675561106538518) (lf 991317) (lf 991317)) (node (lf 8121147497) (lf 127552879132686) (lf 8121147497) (lf 8121147497))) (node (node (lf 10478164998020038606868) (lf 1080962877555081268) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 136353133035596) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 11811553307) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 6494001601647080685604) (lf 3391773) (lf 3391773))) (node (node (lf 15637880969) (lf 139648916504654) (lf 15637880969) (lf 15637880969)) (node (lf 117111747289221) (lf 9372080992216517935150) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175145189) (lf 5534653800828964536328) (lf 16175145189) (lf 16175145189)) (node (lf 3178833) (lf 8781695110963702595632) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 8781587035567761784900) (lf 1335429)) (node (lf 26941055082509) (lf 1117015865977405536) (lf 26941055082509) (lf 26941055082509)) (node (lf 127557309087940) (lf 9150548936441364922432) (lf 127557309087940) (lf 127557309087940)) (node (lf 1957999) (lf 6789077433839769534472) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 136347495456784) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1116998268757737488) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 16845471756) (lf 16309199059) (lf 16309199059)) (node (lf 134706483601589) (lf 7674512145478718750734) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004465157) (lf 16912449603) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362543159) (lf 105564793733166) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 828752501791981604) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 8781478922788425629716) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 918841539252813888) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 139652339056726) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 107762542280772) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 9076626836764408348708) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 13959528528) (lf 4630585349)) (node (lf 61026184060943) (lf 85767141687312) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1135043453861691470) (lf 59928820162573) (lf 59928820162573)) (node (lf 9372026984762366017710) (lf 134149546344456) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 112710479093893) (lf 112710479093893)) (node (lf 64324987297813) (lf 1135043453861691408) (lf 64324987297813) (lf 64324987297813)) (node (lf 990909030104334484) (lf 1130531059349127182) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 69827109511255) (lf 6125057700878335901710) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 5838921751) (lf 5838921751)) (node (lf 16711688377) (lf 131953475846196) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 1130511269750145062) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 7305649325995941199894) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10847144912193109418018) (lf 954875276826345539) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1441187619047669808) (lf 8855247897879028072492) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7986864231) (lf 1130537660177088582) (lf 7986864231) (lf 7986864231)) (node (lf 3522875) (lf 6789194543922755797030) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 17046683664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61028331806791) (lf 792718755695558664) (lf 61028331806791) (lf 61028331806791)) (node (lf 13577312605488510992432) (lf 9002749775282748817420) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9597698182) (lf 12080930868) (lf 9597698182) (lf 9597698182)) (node (lf 9002839869819446395028) (lf 8855220867485170778140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 1130504671472320532) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 135805995245751) (lf 8560117990604973473806) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 466965) (lf 1135014320159031342) (lf 466965) (lf 466965)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 8523604047) (lf 1130511270421233712) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567))) (node (node (lf 12416508041) (lf 116553870327875) (lf 12416508041) (lf 12416508041)) (node (lf 1728707) (lf 963865983540903982) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266164902) (lf 138004682096748) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227975) (lf 9076626843361478115376) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208351879) (lf 100066497314832) (lf 11208351879) (lf 11208351879)) (node (lf 62126769446929) (lf 1008901980485435408) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 1130494775330652172) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577880275) (lf 7674737324360576057356) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035389090457605750796) (lf 14228676692) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669479) (lf 9372026939125384740892) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 1130500273559961622) (lf 761931) (lf 761931)) (node (lf 66528306077753) (lf 135249460641806) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12684861589) (lf 1135006073083625524) (lf 12684861589) (lf 12684861589)) (node (lf 8389107765) (lf 14362001486) (lf 8389107765) (lf 8389107765)) (node (lf 1876163) (lf 1130511270958104632) (lf 1876163) (lf 1876163)) (node (lf 3522845) (lf 8560036937906308562980) (lf 3522845) (lf 3522845))) (node (node (lf 1044936279761125512) (lf 963886881576763476) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12027736546106338197510) (lf 9150449850652492824628) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16712081641) (lf 630578721870413832) (lf 16712081641) (lf 16712081641)) (node (lf 3391835) (lf 130853695766576) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3391851) (lf 134153572876356) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 1135039060579942512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 127557309087880) (lf 9372081002112122585152) (lf 127557309087880) (lf 127557309087880)) (node (lf 62129856700463) (lf 82472499068936) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 24740152582149) (lf 139648916504592) (lf 24740152582149) (lf 24740152582149)) (node (lf 12148170899) (lf 1008918473160097808) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 738675560569667598) (lf 16309182611) (lf 16309182611)) (node (lf 136905641205941) (lf 9002677718788222386190) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 117110136283283) (lf 17047249022) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524816023605) (lf 117659421818926) (lf 66524816023605) (lf 66524816023605)) (node (lf 1663131) (lf 1130512369127571492) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 8781587009179482718228) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10773348927598900822020) (lf 963875879145463872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8523341871) (lf 139653010145376) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 1098986071620747332) (lf 7852564517) (lf 7852564517)) (node (lf 3178801) (lf 107763145932836) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1071984262045859944) (lf 4630683653)) (node (lf 91277957880799342247591950) (lf 11677319184) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 9150666041026793046100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1144045712696983726) (lf 7231763265011608305676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 918820095354028164) (lf 954852741669879836) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101716973740197) (lf 95667980976156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 1130534357884059662) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826975031351) (lf 9002749776382260445198) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 117657878806662) (lf 1135001675037114412) (lf 117657878806662) (lf 117657878806662)) (node (lf 499739) (lf 105565330604086) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 1130531060959739942) (lf 14832804045) (lf 14832804045)) (node (lf 1148555360443547838) (lf 8781397859094644441110) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 11745419399) (lf 1008918479804039244) (lf 11745419399) (lf 11745419399)) (node (lf 12953559225) (lf 7822338316140471222316) (lf 12953559225) (lf 12953559225)) (node (lf 7986798631) (lf 138002668814416) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 7674674288259443916838) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4764803079) (lf 116561319460899) (lf 4764803079) (lf 4764803079)) (node (lf 8781505959783715618958) (lf 864785690750451728) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465414) (lf 936833943771676680) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074449) (lf 6789194529629104635916) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 95667109314694) (lf 13087719478) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339772698647) (lf 8264952078723155656732) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272597) (lf 936833944576983060) (lf 6510272597) (lf 6510272597)) (node (lf 9372063017957968363734) (lf 107761669537806) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 237595) (lf 864790088998453300) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 136352327729216) (lf 1466523) (lf 1466523)) (node (lf 139653010940118) (lf 1130517867491098672) (lf 139653010940118) (lf 139653010940118)) (node (lf 3293449) (lf 9076734915458884042774) (lf 3293449) (lf 3293449))) (node (node (lf 11879620745) (lf 123158389325902) (lf 11879620745) (lf 11879620745)) (node (lf 11953940565911115702338) (lf 9371909855430677545006) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1621361843598311524) (lf 1130537662861443182) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391821) (lf 7674737344151785357360) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13356032135) (lf 112155286855696) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678096) (lf 1144009971319816208) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12396716473473078771788) (lf 882790748511567884) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 2007157) (lf 114358605185036) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 15033172003) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 105564659515436) (lf 135802505322647) (lf 135802505322647)) (node (lf 778267) (lf 1130512368188047382) (lf 778267) (lf 778267)) (node (lf 136905775554745) (lf 9002686729286012026900) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8117414155484147122316) (lf 1144021519816441908) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 16912449614) (lf 12953559221) (lf 12953559221)) (node (lf 1892547) (lf 138001058201656) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 91270471270436) (lf 3260709) (lf 3260709))) (node (node (lf 3154485291) (lf 1117009266760155220) (lf 3154485291) (lf 3154485291)) (node (lf 127008023044231) (lf 8265105214304626065460) (lf 127008023044231) (lf 127008023044231)) (node (lf 7449976939) (lf 6493893499862860808200) (lf 7449976939) (lf 7449976939)) (node (lf 3375457) (lf 108863999754296) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597579) (lf 3285391) (lf 127556637229126) (lf 1597579)) (node (lf 792728653582860428) (lf 1135043453861691459) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15772262603) (lf 1144026463994495052) (lf 15772262603) (lf 15772262603)) (node (lf 140203907735787) (lf 96766150443016) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 42334217707533) (lf 10469531676) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308920467) (lf 131948912164880) (lf 16308920467) (lf 16308920467)) (node (lf 5704818709) (lf 1130500273023090702) (lf 5704818709) (lf 5704818709)) (node (lf 134705544077493) (lf 6493929531958414721038) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 117110136283269) (lf 810742495423397932) (lf 117110136283269) (lf 117110136283269)) (node (lf 12416639157) (lf 138550143057966) (lf 12416639157) (lf 12416639157)) (node (lf 8389402717) (lf 1130537657895387172) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054572732) (lf 1098959680724369428) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12148056197) (lf 1116998268757762112) (lf 12148056197) (lf 12148056197)) (node (lf 12819292335) (lf 138555109113976) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 16845930564) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 9076689887159191650340) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 135255500439656) (lf 11074084997)) (node (lf 131403519221927) (lf 13690830864) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912724033677) (lf 9372063014101892137072) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856946225) (lf 78074720927756) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918828892453707908) (lf 1116999920441557020) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973625493) (lf 10469621788) (lf 101716973625493) (lf 101716973625493)) (node (lf 7986667543) (lf 10403037198) (lf 7986667543) (lf 7986667543)) (node (lf 136905775538359) (lf 7305658328797149446158) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1543675913) (lf 918841538044854318) (lf 1543675913) (lf 1543675913)) (node (lf 417835) (lf 117659958689846) (lf 417835) (lf 417835)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 8781442895090918227990) (lf 3187075) (lf 3187075))) (node (node (lf 8486322024707295297670) (lf 1117004868713644108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 8855446056262632734764) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 13959299099) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 936839989206581286) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 548880) (lf 2617434119) (lf 2617434119)) (node (lf 26941189365777) (lf 1008900880973791248) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 10402988040) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1085498367650955440) (lf 7674674273965792755724) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 26939175854089) (lf 13691543628) (lf 26939175854089) (lf 26939175854089)) (node (lf 65424633159703) (lf 1008892084881047580) (lf 65424633159703) (lf 65424633159703)) (node (lf 794711) (lf 1098963531162615828) (lf 794711) (lf 794711)) (node (lf 9372063017957162926262) (lf 108861181181966) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 1269899) (lf 98961281540148) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 116561923440716) (lf 2056347) (lf 2056347)) (node (lf 15101305041) (lf 1071953478740197424) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 10067214358) (lf 3457297) (lf 3457297))) (node (node (lf 15637717129) (lf 136350381572174) (lf 15637717129) (lf 15637717129)) (node (lf 15369609413) (lf 9150666020136072118318) (lf 15369609413) (lf 15369609413)) (node (lf 16712016103) (lf 16846323828) (lf 16712016103) (lf 16712016103)) (node (lf 3408207) (lf 936845486764720176) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1122437) (lf 116553870237712) (lf 1122437) (lf 1122437)) (node (lf 12953460911) (lf 1116991671687872528) (lf 12953460911) (lf 12953460911)) (node (lf 15101206733) (lf 936833944040112140) (lf 15101206733) (lf 15101206733)) (node (lf 68727597867093) (lf 9396125708) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 117659287601196) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810643) (lf 1130534358420930582) (lf 1810643) (lf 1810643)) (node (lf 136905708339384) (lf 6789140490831622602772) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 15033958556) (lf 1008906383028650038) (lf 15033958556) (lf 15033958556)) (node (lf 12685058221) (lf 131955623329876) (lf 12685058221) (lf 12685058221)) (node (lf 1925283) (lf 12348489755) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))) (node (node (lf 15772000427) (lf 1135023667417153620) (lf 15772000427) (lf 15772000427)) (node (lf 13356277897) (lf 9150449851752004452406) (lf 13356277897) (lf 13356277897)) (node (lf 15772246187) (lf 5534689829625983565832) (lf 15772246187) (lf 15772246187)) (node (lf 3514795) (lf 114361557975096) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p27171 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61c2db82df036546a60c385b90365469e11581b0a34b089c06b51a38fa2465c0d851a182da010c05f519f878616d425d83f08eaf1d5c3c1519d830e03240d8519b82da060a3e6c7c30f99466636d86dd0b8644528cbc7f50f0146562848442a327161c2eb51918b861b848c7c57b0c6d46362eb83ef23171f2c4055189845a06c28c3c3c10b2a12741ed44d58db218a42c244d389a6141c26a5185891a13428c1c6690b3e16128c0c49f07b545fe021816d229545f616f91768eaf1ec440a85d286071fd43ab430186020d341815177830e45da3aec8310eb945ee0068009026945e60048136a2ef16b402f81b285a719a437b86dc859f1b0c3628138827b0b4c1a282ce827304f400a8138a1fb1b1487e46ab81ea0482352c6ab0ada1a928bac47f0a6211328b9c7030a52027c88c860b0432210c3c5c8290f1545c62d585d6a2df168c0d2516d85f20bc40f544a5894a14623a4c46d04da1d228b5c083016945a633486a2a2cf19a42cf86a2a2cb0bac17383609cf30e7c17d4e6581ea04da730ce791cc21bb4732516188da45828b1c7d7107e1f7a8b0c0c90c2e3b8260cc46d08ea11cc60c506b84721c14835515f8f6220528aec2bb024139e637986f11cf106560c28031042a06528adc0f5024d456608e82cc8dbf020c06646db8db615d436f51579fbe3f8431d8fdca2ab06340dfc5cb037d444e1cd9112a2a70f24297853107d14546302902ea29f21543d7c3410f7e1eba8a6c2e3109e1e9641a87a4a297020c05b5149891e19d28a3c083019d45160c781fd0049450e16c81b2a283005c2c2482d8b720fbe1e183ee903f0f0c03183f08eef1ddc40f882ca27f06342e38584a27b15cc3a9513ba2762a0433f8a7ca2771a043418aa8907301ec3b9c77310721d523cdc8310f3544e62ea81b1226f15cc4054797906e1e5a89ac7cb0fcd44ce0fd824e9af735ec1548ce0a0cb1c0c832466f8b0a1c343378518a2630da438943d987820f623e5c8370f9544be0c281948e271c0c389512d8e060dbc38951258e1a4492895c3c10b160f62894c631224f07ec1b051258cd61462891c58b0bad1c7e34e871e817f03d409140bb8176002c05f51218e1615543698736a23f17bc88ec4810cc93ff61c78ffca2371c143578726a2330dcc3058716a22f156c1d687fd0ffe1eea390c70b06fa14cc39051158aa64432889c1fb04f60952888c7090a721a44391510f8a521814832510d8e160e7439c510b8a7a1c82094c4690c2640c2092c125001a04a2884c01b002a033a883c5fb08490fe603a83f8a20b156c3969103a0be1fda3b1c8350ec50fe61e584cb0b920fe2880c6430b4e176287fc58d032943f61d08734a1f7196406a46b986f605f22b2c6b90aca175a87cc1370036033a872c1810a6a05ea002c0050002439287bc29d06c143d629b8448a1e70a5417e5029a1e603327fec36907593fe68148ff90dce3ff2814c6f30dd640a2879c01b026d43860ad90e0a1e303d409d473b8e161cea417c3c90316013401247438e8620ba65accb7196a1462877d0e9101943b63fa87c6a1d704d400d80cca1d320e43b950e781ee0d823bdc0f500920b1c09347478e8e1dea046c15f011943962c585d7215a0f6a3f5c81f0fd5438e04480cea1c314641a58176a1bf066c0124851819e006c09a47e390a21f8a86ec18d037d436e07d8134a1b303d409a50d78236045401250d582c205f2869c1fb04a9434629b84aea19f1724866c3cb07f1432e85d855aa1930f2c2e683f8a18f06342e681bea18b14c423f8444a1871f143adc8310eb51f7642587dc903720c440d50c18cd21a8285fc7090e411f0e41c87c2a17b1d9c3fc4789907e1e2285dd0630ff142e613f83bca16f1f1c3fa8778a16b0de484750b38bea1062858c7a1106a1da2857c32f0bea1bfa39ac70b0e6942b63e18839101942ae0af80cea1531a041b78714904f209c32848418f4220d442048499092212c3ce50a783f60942852c1fb033a0872851c5750af618b2850c5690ad618b284fd05110894276047908ea137170c36c50998ca6209e424884b10411d2e3a58826a0e70dc48395097a0be20ea84ac7050a9e184c393508986da4222849c35504b142460c7819106c1423e0fd8220a0af1c143099056a11b108428c46358e0618d2845c06d019d4226381852d0d021c52836c38d20d9421e3a883aaa10b1ed43b3c83f0ecd420e3a883a88ec31eec077874d8e9a1d82840c1fb04f241fe0cc821ca0fb066483dc37f04351e7e41f879ea0f30f341e78518a0ef040c33b84b0a0eb181c10c50738a5a181c38b5071852a41be0fd837f06c1416e0ab852d02cd20f638183170d020ea43898751a0c61ed23a4c70306e6181c328882110461d443a487dd107a1c5c276905aa0db0a4417146358a5a1c52319c7710ae720dc3be40d58c6615cc31a40d381a6004c06a47bd90aa0ea43a7c74f0f791e563a7879490071c142a7872c8e7f1cfc4018566a0d741ac396485190522142835c8510f2720a43c95069847220843c7c84b0f1d419e24684b0a0cb194438b882320c720fc41e506180ca033a82fc84b109141760478220a0b713bc22e505986fe087282bc3910a9e1cb482ac3ad20a7212442587b2a0a31d343b6504f88d20ec62a3855a875f0ec419983aea09b055c290836702cd412e187838d075d) (q (ReplayFast.packedGroup 6 0x1b9c3768eb923ea3ada75acf290dce1bb47ba91f51ee53ac68ed864d1edd3a1e2d6805b0dce1bb4743858b1d5e1754406880b0f8615cc8c091db237e3bf475a8f2a9d5f19347c24e879e5a3e548fa8f92836707ac0d98ebb1c963d9c7b6864d08a201742d592089c973e1c7c241b380fa01fc1ff8e4b1d363abc75885ad0b1647ac74380f521e20b5418f81b3024e126c0024e4b9e0a3ca47b38f711ed6038c3268563101a203c3e187e92306460423d8e4b1df61564878832323353c167c38f051ef53e1e8ed864d0bb315cc2ec4f058b5a016c2c5912323d606cc40582d50ae6476c79590f11df93bfe77f81e102923e4277fcebb1e663bfc7bb920b00b63e8c78290a9237d3da68f88f969e0b1e043e892031f413bfe0f0807d07fe3c147b4805b1cca3e2c2d68f871dfe3e3c8c091eb0b921f0437186ed0ae63e348df866905aa1b72782cf05029e39947814f059e0a053c9084f0580b6053c7cb858b1e0a483a7b8c453219a17147b84f05a0520b5409d80f507f23c12908ce651df5483e2c586f303651bbe2c486ef0bad460e0199182a41b16541ed50ff825e0fc2797cf2f08a243fa905c5ad0b723e62904c3ef2317462c2b150ff9e52016c79790ff1e553e3e7c38eff1f163e3c8f552018f9a0fc289cc4af0a1e11123e2c7e90f89176e13590568bb3202c2b1c5db0ac617627cdc45308a23e6a7c7d1391f1e1b9c7c551f38842023268bcd151a2e14628e6d0ad23e13dbe89b91f09d6b0b548784eb39ede3ad47598eaf0c9a47344164f6fa3e611ec3f385730f9648047cc882d1edd48068ed8f6d2402481e2d583eea3b7016c8ed52058b5a06c28f9d0eb0c9a3dbc85491b6a3e3162c2ea51e98b5619341f791cda26a11ea8dbc82d088311048d45183885a44aa8b9c7010cd21bfa87fc5b9045643fc416515d8b121bbc2ed51398dd61bcc7d2511b8b5647aa88cd2030b7208ac87f510fa1461b5a87fc7d30f0606c2875cf7d0c9a3e62854c2d5027112a683c84a889ab170c26a50a58e06443a83ac04323e541ce2d69138a0db161c8db50298b5a47a2419c5b1106521461b99172909701b4875483f80da40a241bc06d10a120d61b99074906301cc8f848298c7e473240cc055234d205e1e49182901303dc8ae4807830a43fa402c70322311c7e384871e8fff153488d416782ae059a38cc7030e31065e0c2819682d3055c0b4416b82ae05aa0b1c15702c505960ab816487af0f041eb47fd861241b20d6c18703590fc61e183f08363061c0d841af830e06ba394c7050e511cbe382872e8e571c1439547278e0a1c9a3fac27921491fce38190728f7f1c0c85447158e061c5238bc7030e2d1cb6382872c8edf1efc3b747a98ffe1ea23edc7ff0ff91ec63ff87da83f31ec40fc47458f621d123a0c7f50e811f463fa87d08fb320a43ec475f90521d7a3d0c8350f411fc641f87f08f0b20fc3c2473d907e1cf23ebc83f0fad1eae42587aa8f47212c3d147e990621fa2003c837000d17e640c85f88fe3205c2fc45679012159a3f7c8070acd1fb6402856689f71fcc27d47ab8fda13ea3d4c7f109f51e163f784fa86831eac1a0473d8f520d020fcc78503f1001e39e80068e831d0400347458e8a001a901c5b900c611441f751c780ba471a8d4c063235145be0c5916ea2931c348a441958b260652416c0631059441e1e69106a2171c24885410182ba040233ac70d0ce9081e0c782068e671c2c39947378e161cda39cc70b0e7110961e6842482ef056c0bb41a5831606921f4c3c907d1180638786008e3b1c2438e471b8e121c6a150c191054112661e784988e471c24391463586ea18d2890c3a12241431e03b90c6a40301740318eaea3ff0d541a782fca3fb06d406951fb891a13328fcc6390c5947de33486e0a3eb172417882d2836716b40c391e70365089615d8360843f087c1a38224a30300dc8c051f382da41c6090801b01691eb61cf90708edb1db41a087ff0f5947c607a91f08f071ec43c151f185f204ea8f7c421089144e60c3822d0c8644e28f6d1370ba947ae01b9123215a46028f4c6e92286479e89b85d6a1f3019c87c51dda31617528d8c6f7236146061e0858b230144961e191dc85df172c17782d28953449428c80fd0931129625484a4a3cb061c11981b087b70f041ed51bf830e06ca8d1c1870b5a46fa419c187238e08cc8d1481581b201ea0dfc073031a0be40df45658b5a061c0d987830f6220544198564a3c705b409051e18b121bb48b851df8a5e15828eec4bd07e146260c39188a3b716b48d351d98b16169c32185d4a3af039403d477d906e1df48bb51b18cd2167c8d8515f80ee43223acc75922be17528ead15f0eb146de32485d4898f131c8db51058a9244128e9c16123a30e940bd51cf8b2a128c34351cd84261644218860c8f4f212c3d38340a3970dfc16851a7830e469a8e4c6690dad471e2d8845507dd47162bd8630896f1b2c18044b3896613fc25b51bb80c646ea3aec75d0f9d470e2b586308f2f1e5c3be51c1868e093a8dfc2d7036546f6194817aa377467c2209143830e450a306c5f70c1946e61618124a32f05b40bd4441a32e1f4221ec441087a14628dbc4c30a3146d60b68043016d46ce35d85848f8f015c8cf47438e861f1a8d8c4ab05861a9a8a1c5b7228546be1e0802f07b546b60179186a357) (ReplayFast.packedGroup 6 0x112c1088927191a0f242188d9c914b0f2c1e4815b257a084c4938867914a027443352bd82ba056c63b8c7b18d216440e181c5038e31d46218c83005e19242d585d5101a1f0c1ed849b0296048c63252bb991232142c3834906b60884638815d06a2057c6368251045a4adc1088c69031600941e58c7b2573018c83952b782ba057c48d891900494ad61088c68a56700fc0248c4318ca052c0e18c748e3f14e41c1871ea56302840b452af8a3e421c38b52ad8e1e4aae2fd8518a553063c0c6824ea54f148490b52a58a921c140ab85210f094a8e24684aea5430f241e68442a0d707dc064825f072e1874835529f8a424a628e2c395238917762ee83f3081d4a760578176a537143c28484d0a52b0a0494a529986e2026c0b452978a761a449495295836a094a949c3890e454a4613086151fd54a3e7cf8518a4bb14a48c4925ca4b7150492d528d8b420692945c3a325131b0c12bc5550e6d094e12b834f04a54a1e0da8300a50b189c940525588ca4952941c55325030e8c39c527fa0a61caa93ec2550392096293dc60f034e0e6c12852798a3e1efa93bc1f704be2142080c495020149d60508e7ea4e70df485f527189fe1342937c26103ee18240508218a4db155488647e584721f9422e522582064892935c5290e2d453e38286b10522453c39551258ce24492934c6c50e6d210634087bf10820aca933c6150e5149960da8250a4c71e3c11c52618b421c8a8e2c5492389497e0fb82610431497630585290e31496e1c490be900b14a44025259883610da92bc6930e4549561c88613104f153c41352538c1e1cb2928c7410fdd493e1c8922d8a9a48b2926c3910e55492e3028716a45f153c91751f5908e47d2924c0c91dd5491e1b786850e2949161c390bea4870e1c919524183320b2291fc6150e5948f62848448a107420c38a523b8ea21c5a91cc50f089148de8cd8432a46b106c219521586de485438a52338a6642fa918c491020148be309872ca45b1abc395522b8b860b4a914c1990595489e24684cea44b19dc166522388361172910c4732149487e16186a4a43b01d486c4827904e1cb275ac5c31d69486e30e872ca4331ac435b8c38a42f04240b3521590820ad2909c84d20c61efa908c72d0fc61172907c2d1241b0d5410e520b869e0872904c5250cfe1c52901c54f239947d633f863490a71ea442951e9873609528eec6b70e5547361ca91c58d621caa8d8d1a3086905ae1b58523014204440b547e58f2a1f928d1c7d90ed5466e3d88844a31b109428c518990861f6421b4e7d9cc61bc473e516d836a093a8b5c599006144de2dc81b0907300c40728838a24b03dc15050c9a1920692757c06f1d5d44660368136849b093406b510f84721e4c1a047cd88da11cc3e650ef8aa61cda875c4a32419432605981249e6315d48e2482d80563cc23e6c3d90f9a20b2861c361216f19b415050a9899243327d2c58d00613e862d1804d07d13e7e0439106893303e424c4f9d8b1a169c3218f6f00612056014805110293e6e3ac807a8dbf08f436f4f838b4e19042278f829f3316cc8c44f9582da45aa7c7c2ab1f1d3e4e2cc83d89f0f16cc01480d91f0d3e3e2cb81969f1b107c30042ff852a0bfa7c5c06d01993e2603691469f0f08cc03d913d03613e0e8ee83ee9eff0f6485685d4806300c4107912e9efb017c16b91be9ef700e40cb90ef22e13dd627e84d09ee70dfc8474f71a34e44dc8914f6fa1d220342ea4f6b88a247a27b4c0390b323cc415487c90e8e065a798c49f07b53cae01c858d1dfe0f6c3e087c30ae620340d882610ba93c0e0b6817c9dff166489790b707b53bf61a782209d63006c093444d8b5a3ac2223c4470a02113275dc5b900c615cc8d281b09d5f09342e390dc9d3747348c14a9d8dc2125c3388100840f018489240599d7601640e98059039e081a418c3990779081e7b4820700ba3e8c22880591062038c7bf8f2b0b560fbc3e5880b1d3520c67578f8b040e3e8c228805902923cc454e84bb029e3e944188f029d5f3e8c103845100ba16ac1f787cb10163da477e8e9b9d5e158a23dc295059109de1878276840f01640e7805900d23e8c1038f6b00d2171c8668fa0840f3da47d182071f323df48758eff01c6158c40787e908f63e8c0718e9a9edb080c2c24f6ba1923e6a7b4c1cb00b13d9e17681389e5f12ac1f44f2d8b56162c8c6420780b201a486440858bfa02141034f2b8de6073c7bc4f298b86443a782c591010200cc10980a521860f62780c4ad024d3bfe7cc86f31f113bf63798f909df710ac8954eb98a62158275bc55902f93ad685186e09d6715640c04e9b89be2a72743c0671cc9392e2e290cc8f9f017c8d141b38f561d9202cc059080a07947bb8ebb1f463e140d98fa080b301647d3477d8a5e12ba0d9c05b2231016675d8fa31dfe07ac0d98e4b00b21df47438f671eda038c32684510b560fbc3e787e909d211ea743cfa30dce1bb42078eb51f0a476c3c087d124063e748d881431e011df61ff8f770b5a1b9c3768eaf0efa476c2b9880b1ed11df62d68f7b1f063e048f885c905a6202c16a877c9c973aec7258f7683673aec7d18eff03d606cc7438f2f1d363d9c7b680e308a213a47594e9b9f461b9c74d81389d6b016c7cf91191f053a6e16a916d1f3e11448db4e8780fa0ffc75a8e871d36))) (q (q (ReplayFast.packedGroup 6 0x6543b88775000e1d6c08280a2829703943cb40d78c92161c2d587591029029601380a501ca084c6d28649049a1dfc3cc8275044e035c0258cd31236329c8ed8d31027e052c2e390dd19ea0bb46b840d78a2e141422580d71b0909362c3851702ba1434282851302be1f0c87481951a2e20bc6c2819f88620f62052c0e50a2e14141fd844b014a42ac10980d71945029607280510f2e3634052822b240a44f440a40a580a2363469686490b0e205441c83031a26204c0e185630de635b2018c00301ca084c0aa834906b6088428b850508920d5c2178c411b6a01343248fa3030a3e943b887750f3609d4113891b19560144018400382aa009c0cf8593049a000c02b88388007009c0014031804e056c52c8a2b10ca10bc62080950096001c0828cd68007164c01887750eb603941098839000602942178c4107fa3682126c19f0b2600c43bc830300a60554013815f080220e440a805700aa329c1268d3086af0394109834906b6088428b8505089229620cfc053042605541a4835b0442145c0ae850502be2074691882f009216740cf81dd089620a41ab84311ada052c66843578692141485f815b15962eb40848bad06a20d5c66685f517761a8c186866905fa2eca414c5050a2e112c1a4815b0a261c8c25a8829175a2b2c5de8bb70d0a044466f4829886231046b68d9719a2195c1568baf0c0a2ec240ec1c71a451e5e2188f04885343a43cc427384e601340208c4a84e7314c01f8d1281af10c452c405386b60d4402990ab04a9014e0aa834906b608842148d0b103a18fc139882901ae312c07280530f2e3422029c42904e6035c4148c4b01ca0d241ad822102aa207431f802710ce437402981d102a2343a029c027189603940f98d1905da339c029807b0b4e161c31f875890cf16942e685c11a2a346402b85871f35035e414834906b608840aa8429103a342c31f81950eea1e6c433815f01ae32fa414c27306920d6c110815508522074685802718d2310c2c9912f0ee215cc4148c6d105b01547cc48298c7e31a42c98027225e43a44068829190607440a88c749053169c2ea427386920d6c110815508522074685882918d2164c31f802702b644bc3ba879b1236318c11791d104e520a6282851702aa0104225834906b60884214881d0c7e342c0af882d032a1dd440d879b1052219c0668ca290cf08bc06d8274905b01040af8d1308622e9c11780cd192d2076685881d0082012c62e814d19b5207664485170a0a112c6c9843115f110a60aa834906b6088428b815d02b614140af882f0092112c2148d931912336c21882131596067c0848bac8853055431f8049007e057c0ae882f004e10a4109881d18a63344072882d1a5a1e5e11685b300aa09d43cb81b0905b057c0ae882f0386052c6b6481d88621644245c829103a43b41ec4429809200fc0af815d105e31dc6218c650b2210a49598c6c885308b42d9805503621dfc3e1882c82ab0d241ad82210a2e05741a8850502be0554245818b032620bc6588025089610a44338213114a322463692bb04a218fc1168c830be62522433c3cb0a0a145c225835b02b60d446428dcd1b1e36a443382511a7208b449f80a1114d219e2d88033038a071c62d8dc301ca015c03d864323aa47c2245c15506920d6c110815d06a2057c245894f1a16249464c8251031a0094646815b10cd326668592b702be035c0ae815f1932063446380249a17342c95a8c84929f122c0aa834906b6088428b815d06a214140af844b079200940c682511236326495b8d0b129e3212685c20f0426346a64ccc99045e08ac69e4c998a2e14342828513193208b465a491b82be035a245c15506920d6c110851702ba0d44282815f1ab631c46af8d0b1236085422583c9004a06341288d27256e08cc06b8c9c82ab0d241ad82210a2e0574282815f02aa356c6388cb11a16085448d848b0895246e685821502ba057c492842f086235546a683c9004a063448d4cb198e2356c1a4835b0442145c0ae815b0a0a057c0c5882f004a112c6a68431124e22cc04d8878929f31b46318c690456084495b415582aa0d241ad8221257a05740af84290422084c634818b129e009263fc5f30825253e109815f02ba0844634882f0a0a145c2258c6d06b60d44855824f18c6253c115860b127d253e636835b06920d44282824f18c608ac85f894e88530d241ad8221085124960ae815f124a249c0124c41988210bc2158c76988331fc2188d88885305740af88c70851122e1e48429918a00920aac34906b6088495e815d02be32140aa80250316346c107848b1b1e062c642834906b6088428b850508522494224891b880e10240f6442982b610a4451448b86920d6c110818b1a363214107815b1146145c28283d108962494214c09d10c505561a4835b04424af469c8c850c1e057c1e483cb1b1e36a401985b900c6055468d820f0b3244bc214877082ab34e41e58da900c616e41e48d8f0066057c0aa8dc303be316c072807b0ea610a62b991a71961055669c83cb1b52018c2dc83c91b1e00cc620835b02aa056c1a8858b234a43b43e883db07b2460c1f783f10a4610a4245854b0f0a1f7c22e80c10456093c45380a11235469603185b902be1e048ed8cb18362469465852bd82ba057c0c680251ba6141428b83c90896229428285170792) (ReplayFast.packedGroup 6 0x30ae2338c2aa337034c761516f81a63b227c3cf87175d45b624692aca2b30d9c5d751418a9e486a89ec5f50e0144de6938854867f1d9c134833ea20b13f491e5103869a0b2287fc70f03fe0d82875c37f03461a5c165474d992e2dc216ec2dd046903c63a680f0a1a72e4441a8b00a197181c0fb82169b6b02cc6da433f8f6a0eb2118c33f04620b82837c15d052e41ba864c52d06ea42a40b350b7900a466c69e411982324a72854d09f0c6941ae3c5876a9f4b120432d4f9b82ea02cc9474f938d420b326e1c1f71b8633d27c6c09d0fb234e27c3d08507593e0e1ee84469ef70e048ac4d3d8a52182c69e42b986fe0d5415c821a9ee314dc83c4f6f8c2e2dc27b6c56923853dae0d390f29e5f0f7c6b44d5b882a356c20b4f0586aa0d1c1654299853219d23a1c743006d2ee63038bb89dff0a5c0124dcd8a6e0f7468784ac9b87498c3b24db58a7e05da6d4cd690012010486684168e9b1d343dd424d8a0a145c12684489b4b42447b683609b43034c6b68ec89b2f01c420a485184d221426c9c19903d9363e33b87129b1b17bc3314d898746434a6c2c29906c135c61e483cb081d337e66f82d09adb2c640648b709ad31064207806b2199357e1ee84429ab70f7c24342b7856e0d826aac12b02a5354608e81768c5718ac2c24d4d84c63ff269ec09f1a73119c92c4cd98c163362698c1ff1f1934b61c690869a4f1d3c1d54d238c6a040c33b84b29a3717cc140865e9a331d9c5d74d1788da194268ac38501660882428c369100a2144423833b0e9e0eb2689c37f03320a1c9074d0f8a1e110a685c60524d533d6296929899db0a04312865c8fe71fcc296909f253106f62c28cdb037a0bf266fc3550445336e35f86c90b09336604f82188f1b1ec43c64cd7833207ca669c37f04fa068c668c1fb0439189631086250b09333602190c8996316b47b84cad8e0a4412655c0e31ed506562d68194994f0da49574ca38b323dea64ec05b1f0d014e34c805299330e5c91f4c498a7631224a7c589129d029613180a4992f153c8354c938a7a112a648c36d242d32261bf92288fe300e477f470780b6469a2fcc7070bf107e638387f0831306240fc4c6784f2319a642c37118c5314e1ca8c5297670dd45d946df80de1b7a641c0391f2531ee031913698ef14949234037806e43aa63ac5c5215120f61b4883c975b0aec5d64acb8b3e2b2a1abc3cb06ad31c61be923298db15049494c69809a45ba633c3a30c5606e48534c658a3a11bc2ad4c638a564ac262ec06503d9316e08d817680a70a5408e805298b30dd4296876720c6059c912863498af1494085837502cd31560da8e7898a715348ee4c4f8a9a0e44357927f188931362a983a10e6d312e29884830ac12ebe2958bae98930474623c6990961311618d83ae85bb417c396872909ee0b743d34c43a2061caa620c39f22d9148e20d852309f52ef61aa834520fd2eee1bf920d24512ede1b49208976714b40b44bb18c2e3baa5d7c09d02d11b0636091b2975b03dc85b4ba780aa4812565c04b1e5d2a3601c859907b529ae03390f094af04bc5a2481582ba057c40a4a2b8b8a18b24a7c5a90dca175a492c0631f05246e1ee8418914b47b40d848678b1641ca419c0631065219601c8599225d20e62168a3e905301bc8a3481d8032450240cc10d021628b240ac18b008a00923ccc00921551e5e2b987cb21fe46a23bac5b910311d6e86587168e871d0c8e747598b8618c2319c03d02451676319912e8a270d6c1a4815b02be02dc05d804504390d5e0ae815f031a01dc0124275807602da139c24301a5093628b815b0a0a057c05d80b5008e110a0cac5870ba905fe29683750e2d05560ad817a82971b0c2664105820a052c0aa80db01be310a0aac14b000605546218c6300da051c633415582960414001804f01ca3114038806f00da31546268c490b7212f40bf87d30f0605520bfcc4d0b720fc20aac1b1044e034a0a5c1050006019c035806502aa052c63d80db194d055663380db1925052e0ad817b06a20d2425e83bd0006056c0bd8069001205540a58143198d052e001800902b605ec2868155020a0194033851300d6133c1a8835b00d2093c0a58143192105560ae815b065204820a5c22b162d0416001835b0a1a0d442898c71020a327406c8c4f00ce01a40358ced049e354426784bd162e03245b7410580ca01b4627814719d9035e0ad817e810302040528a5704c22a32052c25d04ca2982051c15b02f902065388a5104d629aa029c321059900c602586aa804f0f241e58414800f16a437385d6800735a46e9815506920d6c11085170a0a144c0018c8d0426001c020803d089612bc0298273004e10342018d8d00623612029c21308622edc52c805301b642ac648405382b6042c56540318b26014a003c1550006323400385170a0a02041e88431089600c2040c27318a6164c20383fb18b23154029c6490b563dbc0ca403182aa000c1a4835b0442323410990ab188a036c3cb8030800f084c1a4835b0442145c28280068063056c5658c530096311c1f1810b176d001e2248c57085e001a013cc411b12001e0748a58800732340298155004e0d241ad822101ca000c01880a5000e02048558cac8103015c32485870b563e6a003c0570786039410980270102035c0a58d8d009a012c68c8cd9030a)) (q (ReplayFast.packedGroup 6 0x4cce1379220a66309bc82b532f9c4e3c6c09f8f58a65b1c3414f8360a65715e42bf862ca653006c00680b6a64f006c05b41a78f461ca4170860f034e429a90ac6850a4a043490a532583264aba991c37926093b1e13386151ada034c06a8ec6a6430a441184f8786ce3e1a98fc5f30cb94c761b78d0aa637149c84f8c76a6331f7496e4d2786ea349a98bc31525623242693c84d10aa4b8469341eb831606340f55315833a1aa2989c6cb0dfd4c4619283bca5bb106c233845c8223044496e530f86f20a14835410f825e043a118c7050d6208c218bc391062e0eaa986c7b320be48b294cc46d08ad1d863b083ae99270f241e692991925123e24786e0a6171204984c5f30cc94bfe0f592ff03e14c1e33486d8a60b0e6c13f92bb865e0ef292fc37d0e451cee1d0873aa0d70e64631c32307792f6613692bb17b11a46348871a9813497c8358c62978b30245e2839517b94c0e2fa81f0a603183c32e5071808641c2970c37525c14bfe01f928ca5fb097c7e852f5a5ea4bc28a6c60704da209a087c3950d6e45346294107820e043c3a24c0586160c6460252fb908e1c4a97cc1bb049d3e367c68842a2930a743449148847708ec8ff4f8389023e0a97bcd8f0a1e43d297ac76f108e4222979c6950d1218aa978c52d1921416e82d8f91055e18d2977c6950e01149e1b685270222059a976c38d075542763b3909c909f0a44426884f0f3e1e9415a814305c54bae01e8120a5d349ac84f8d0aa5cf15a435152e5a4062dc2971c83b0f7d427684e8bb28f430e5491747698ed21e8415852e18ece418c82d82ad0c69486e141921aa5bf166c35152dda1620ad296dc84520a2324296cc6950b0938d629683751c6a2eca96bc403099d4b561e783c909594b4e022804305914b3e1c8922e8c5718a431552c3a28e01c40328412985700240914c19983230ac61152a98026002405c5299803e004405a43e787ce047c86852698a6e112c28784b4a1a7182c611404f809e0602825c3f3082d1e4e10080a923e508361068712809f1e4c13f804e9ef711447ed47938f2606027b7c38d20961ac42a7927e9ed70e442a783ab20a647326fbc12f170d1e4e19487929bd312346c7c3dd21a1361689b872c8f271e4c0c0482984aa20a41284ce9819e4aa24dbc065228d209e309846d104d26d624688f78a6e0f74256479587360ddc1de479386ee486c02747878e1a36123b8c38324ad0a4e6f48df701b2038472c415982b20a4c3d341198a7e0e0408c404f809e0ca40c0474d892a146233dc365075917e64da89b700490d0634c82dd8a76363a11bc83b0e2906ae1d09268825b0b242d082cc812719dc380404f830205f4027871f18da1a4c5be84e71725013e5ca8b19259e4a643a6817d07020b741ce83bd04b61c2c11b815b06e635b45c88f6f0c0e013c14a8f7b0f0e2df43c5852510861c5a027cb910c0e23dc47d83730e0607dc1c0815b05462d041c982390f221e4c3ca878925a6434c8658787011e024c04b81930b2e0a3c6a8813d032e0d045be87710ef213e40ac867b0bf21d040d5873f009e04b42d290d921ba33a23c3c2cb06c2064c0fa821685bb2e5494c817d07021d34580823706e62c6412f81f717222e5c303861525aa0b743c3883b21a64b0c38b42dda5661c0c82f878f05ba1ca411a8b410d5a3daa96ac61503ee0dcc381834d07320b2c5a0819305ba1e1c8654d8f823a419a11bcb9502fa0e043a68d8f073a0ef412d92cf0cee4a641b98b1903ee2e447b786071ada4b4c3c88239046e0e4c0d38b412242491c41f8ee8a5a70e043c4906321a61c64961c08f0a4a35445be4d8f8e9a4a645808b19172a2e445cb825f03ee4acc1b986070c2a363c41d88430f1e1e2c3a582392586434a3a6c17d07024b3458c92cf0e9a2e5a968c5ef0dfd4b3e94c8b00a59b0a2c95b52cba0d60862960d2c10e2d0b761cb878f05b949461c883ac835706ac0d4925084630e4c82f87a304621e9a2e0c5c121b94b262f78700a58f1d441d652c58a6e110a8fac10b23e94b0e06e8650a58313b439652bf8b921b62604c393072e302295ec5cb0db14aee133825f177d42a68548cf4a56f0e741de52b58be2199271ac76f1c694ace1cb8b968edb055c3b640ef88ce032407752b1a10a0eaa957c1fb04f2087294ec527253948462a79210a53b042c0b3529983023c0e1bf828506520ef40cc8329050a0dfc781520ba4160ef28e1c39323854a4e92d817ca51f0e6c13d83bca4d70dd45d7526786ea416a14cc4930d7a1a2c14c526386520ef2923c29505f548960479224a47f387c786813f1e8547760a18e089c6b211c38c4e1da3ba387a6fbcdf71c6a039c7624de99bee37a406e8e1ca47b019c09a519b9ada466a62fccbf18be036464651f586ea416c3b791f4a45303547755225a0a22eca90dc39b0779068e0d18bba9e070d341a782c91e0641f2034c1f303d601a48aa5217874a06023e6c59900721f32907c54d19314836056821a9aa314ec6a852058a5210bc38b41bd852a43ac3d6870d037941fe0fd837f20fd473e1c6830f07551dde08191ce8d0f1ddc34351ed86d21c5239dc6d30e75477672e80d91d91473e0478162a3871ac4933423184621ca28d9c54f0e5506f614a87ad073e1c3c0de51a78b861b828d2c199050e087a612c60918493dbe58c8f6f1721) (ReplayFast.packedGroup 6 0x3c41d746f18c160dcc92e46eb8d124b6236ecc85210a19ea348c3910f7a48b22b2c5390d210b96050860918110b4e33b8564848f0d84172824e818b06040be925b05a6096c062839d02fa0dec1de8329241a1bac0ad870b0dba1cdc39a85550272308c3788b9104da2e4c5ca8f650e621a047b1824716023ab40fd80df049e073c70b4247a212091c861473197d61acc5fb46f18dd603141ce86dd0e6e155461e46dd85a6096c062839d02fa0dec1de8329241a1bac0ad870b0de22e441368bb91602319c0fd8d8906c21cc433886dd06f60ef40ad8361049e4b940e184950f262c025dcc39d0e164424763836103f62c02378c0c502fa0b4c12d920d0dd60dec1ce83bd06522e4c0698d6d0de22e441338bc317b61a0477646eb818a0e840be82d304b6060426ac37b18c50b4e0c086eb177e05f4062837b073a41ac16987370aaa04e45c98b411bee3d043598b8685a71bac0be837b018a0e741de832920d62efc16984d506520e741bd815b0e1603046b6911318ce07ec3988361049e19c476381c30dba12543c9cf9b04351356062839d02fa0dec0ad870b22de07ec1b08ec70036005407b80cf1b6a30642438ec485a705f492d86eb018a0e740be837b077a0ca45df8b9305a61a945fa8ff085a72efc375817d06f603141ce83bd06522e4c59682d31fe21a045ca42d38dd62efc0be837b20d603141ce83bd06522ee46d084d501821e4c385815b212219a4169916722d24b7c2b7848d21a2435c03e83f51ab513565df86eb02fa0dec83580c5073a0ef41948b931b422ee461a84d502723fc47a18df717d61a0460344d5893605f429f80c50e160dec0ad839d21221554366848d221a3dc426a83e5095930d65df86eb02fa0dec83580c5073a0ef4194853f02b61c2c33482d325be2fe42aa848d221a14642108ec91d5e317406746f185a645a42aa86d10ad618c488646eb82fa496c61a81810de22efc1dd8d6d01a62e4c77786eb1da91bc63788c3584fe06025fcc5a10d450b4e33486a30ad20b4a5facbf5186a2fe25fac68117e91bc60c083bb01a6013c5df8b9325f617b48b48d6d0de14bee5c98d6d25f51bc676a86f11dd94bee77386f31da94b961918329054103369a280cd0b094b8e19381b523fe31025dfc0c5177e05f40c0920d86f64cf25dfc181018a0e7413f9289177e30f606981391ada3ab4611cdf716812efe06286c5215d2ee65dc8c231832121c61e8bbf0c163f7a0cdc19b24194ace29d84aea337191c7f14bb99772121c60c8fdea31f0bc419851119bda05347214ee99cfe0364774403b8076452a869c00b0012033a40ec5550e71033640e801f0199432e0c88021002e04dc1824ec78ce20a825a9c54f01922d4a3cec79d25c53ac63de8c529aff0e146da4c5b8a760e140568c5a98ab01cc86d4bf58cfe2fd2612c6cb026d30161be8bdd87324c42088c29102212f661be9110846f181c11b4bd184663ed241ec60710792f06024821a97732ee46128bc0818b485c0624bc586d21c5a3cec36f0cdf417c99084f72399193e33b86fa8463172433740c5818a06040be925b02fa08c41bd828b20d6013c327921b060e2cb45cb8b9516822e4c1b78681072a1ac442792e4846308c40be473d83ee0dac39e423186f60a2c835864f04620c1c5e285f3009e2f44596423186f60a2c835864f009e0ef41a78b19165a30143ce8b011a2a08c211bc6810e2508c65cb8b9516822e4c5b1836f0d020a442948d7f046208da5e8c65d0c1e2e5c5ca8b4117260dbc34086b1109e1ca23cec04f16322cb460292fc8c9f496c5cb832f0be21c04327828b0be20dec95d834f20d64c143ce4b538c3a4b723cec677009e345410e865d0326183c5968b9516822d8c1b7830b052235b45b882b30a9e4c643ce464f85160cbc1bd906b260a193a3d7c575231d193e0278b2d16022c645a0825f0c9d031694980c48f230c9c62a464f8616466a2b2c10305690a9e18582b4854b002c75840c5818a2d4a0d3d0631a1503160be80c5172a0dec142906b009e0a941cd9305077a2cb45cb830706de2e4c5a086810d620e541489325109e069a152cb9116323b1c5cb40c5972a031413f8b01172209b43038fec818b2c045ec8b910c0e03145e28b41054e0a945ee42a7854e0a44580870317b20dcc5c8860703ee15941dd832f1ace2e4c3d7868125f51596153830b219503161538b910646031415390cb06322e4a153c04f165903161918b91018a2c62152c82717a108d63c4873d054e085a062c6e305aa2c043038bd903ee4acc86582a5109a1e444118b970c2a483c39482350472193c0628564854b181c1b99063054a13cc38b50cb9602181c80142a583ee0dcc38187890e7a0a948654bb9a1a618145dc50d3a1a62efa9a7c38722154d360e1821a8163066c0584ce9803a005c674534b8c1e4cda9a4c38706c14d1e0ce821e8a4f14dc1ee844a82230db40888526a68b007400b80cca687022421240d180360054068532586de1e7499282b285c70c2c17147e584721f943c884f70e794d062b586a2986b1a0c61a466d8cda1a8a858d0b119211da61b681090ed232427b8cf7113e14ba61ba92e8a67f010c09040b18162086a99ec39d25754cee339849505414ce614882b2a66f09e40da839f214d36161c88d84a3ef1bfc8fb8700a66b3b8c7f180df1c4d)))) (q (q (q (ReplayFast.packedGroup 6 0x29aa01bc1c5079600fc387870d0a0614440c587810b0a34bc2d081a11a8200dc66480f51e0106a61e5870f0a2a0d7c2858503031617241188781080616846978d351a760f5c6a04001838a075c0ed8d6f000a001c40687c30ae61c3c28a870d06be142c281870b031600040d482770796172426582310f021b842d082d50ef634bc8c38d408ef7476c0d78227107e32948c38cb884ef06a400081c503ae076c6b78005000e20343e185730e1e1c2c13b80630f361dec637822d145636b2637c1af05aa212a3bdc35d06a609442e187811b0e162c1ed849b2302461c66a877b1b5d09de0e281db035200040eb8d6f000a001c40687c306ba0d4c13b82510b861e04697912b0b861e046978d3300ba326c033914718de10c469d42779a6601740698c9a835307140eb81db1ade00142b981a904ee1e6c699805d19351e6e8ed8063195109de1ac835304ed06a60d486e986b20d4c0e281db04ef0bf441b41a98dd207140eb81db1ade0014003880f0f3615cc1ae8353049e06a413b91db19760b6465042779a56326c13b84031a6909de32680e304ed06a60d48d3e8dd30d641a981c503b60bf400081d71ade00142b9870f06ba1c2c374824f19de34fc8ed822d199632da69fc70f0e16326c1178ccb1a7d33be0d78c9b080634d40718a688dd307140ed81d71ade0014003880d0f8615cc37481af07fe100c6978d351df634ea665c5c50c6d1ba6113835906a607140ed82fd109500162b98d291a9616b43e78cef20da20343e191011aca0b648a191a91aa6352c6b286e9000a0ffc6a74005800200fc8f58005230e332c24d8d63058e456a880c5731a9641b440687c30f961c3c28a835f0a16140c0c591011aa60f2c2e482310f02100c2d08d4f1aae35741eb8d62a203352c3e78cef0e1631ec8d4881f044e0b5425c91911ac220cc87c8c9e9adf076c0eb81c503be202c6b78d591a52352c836c5ad0de6464c6ae50298c82354c2e28d609bc343e41274d6f83be07140ed880b000e372a515c5c30c6d1e06387870d03160f242d1858487af163c24e842b07ad1bbe1138636800f1c3c28a870d06be142c281818b0f020f2c37785a3046216142d285c5000e41b437991011b9d1bbe387870b0dde34ac6b785ad23b247c46bc863914551bbe1e5870f0a2a1c341af850b0a06062c37782310b0a16942e28de11b2a366c37491009bc3162c8ec85d70dd237626b9cdcf23b23642377c5a10dde16b469d8d410c924572377d06d0dde37423c0c70f0e1635cc9c3938f2716089c6c187811a5e4e248f885c323f11e066d98c7b0f021f4440f84b91b3e018c385858b23e24df481486390dc63ca46f0538ba71e1c2c9c68d6f271647c29c7c5ab0b5a34ca9c6c70f0e164e342e1862f0c7247c46cf538d9bc21c2c3748563271718e406a53899a6634bc6a186e926f94e1e387870d03160f242d185850b4a170c9c3906d1a754e1e003906d208a46ec6d540079afa001c2c38d769ae74e1c6b98dad0de644029c3cddb0b56440432185d50b0e1bcc6bb51c78f9615cc8ed8d3f238e34ca9c2c58b0b1236629c1c47f1f414e0603188a4a25f0844897537f8656486a3adc46f0c0a1d6a54dca9b155a182c54c4a9b8c12181c54d537d8b1645c29bdc5ad0bad4de637a9168914b16b445253778c2a32b29bac3730c0e1d6a92bc3830a66495a9b9c31125d94dc61ce87369c1305440a78e08a6df0aa41558f24a6db052470b536b8d9604d28ebc02923ad4da6016807aa6cf015403d53659c4a0534788481f8b72207a245c4310066122a93fc3910a9a49fc6315363a26e49329b0c52f09594d7e287850109594d762a89226a6b7141c2b04df786ee37dc1de4c438a92310a9acc537095930ae00a8c2aa4170de490551958a6246542b0535786fa1c729aac53502ed4d4e297906699bf0dfc0cc8cde821f0a44087535184d619ea996c36904d6181c91d867aa64b0df488553218512197298cc27d20fd32ae02e8caaa2830e5c8a040538702014a953c36d254d31d603a8c74a6230d6c1a482209e5716b4795514f872a453a3adc51f0eb5445e1b39116a5fb057499641a38b36068a97dc39711994b7e2748b04a5b30dcc38a52c78036048a92ec51f0a422302928c37102d1445e9588168a1a322e4460867f117d421e3b38c56a10b167c1f4505d8a92293a7c9c0730b9d3dc60398e6498b331645d9835520b937b614980df01b6038c6f64de381d603a46f146018026002405a4205840a180277fc50f0a0212c2621cc430ab53abe2a4924c9bef0d341a182ca9b6b15241c891169b43006c00680b881f303e40914d6d831635b26c4c391195935461c08d509adb063c10e4d5b900a2c7a633c51f0a3627fa631c36924a12a5628e851b152931762c592b8981f1ac435b8c0e987b0e641cd90c6986b37ac70d80e91c4130ce29f84429833306451a4abd83162af260cca29190a28fa55ac09d15693026604886904ba218a604c26904c62462603c51f0a3a2a6a55ec18d03d10af604f809b15790ade15e82b697ef01b4037924697eb0d941b4893697d70e040ad90911dfe0d825edc751075d2efe2748bbe97870da496391ec977f13945c04bb7976e0da48434bb9a0c620125c8c8e3118e201448847bd8a3e147428d8c20825b04b47c9479389be13a42728c328e63386c0a68f0a81e3) (ReplayFast.packedGroup 6 0x28ae51589ad08de2772515c46308d226f24a7c9c308c6278a41fc76720c6348c933482f88c20f241e5840f09d227ec2f789f5209e27423e3c86108d623a23cdc78109591e5e84f817e89471d9c8319267094618d23aac3c9079e14bc3aa8781895e1dee33b810321911d561e483cf26c11d4e385855320f112d61e483cf0ece418c9338635020619dc25a46ef893a127c86446e9879236746cf855d20f11b5e1e683c9258919e62408d708ba71be435145cf86e6181c28f8716833f16440cf44418b2644ba20ec03907b50f5e299925e8583172440b42bf899e1b6a0cac70f0e1617140ca4277844e2e9a015d187215a00aa118c05d08a2481a0cfc033033d08a62f78d708363112c24341a9912a181443c41958cb218b2002c3cb1b650006000800518c1061e8fe90d8800b00140e181a0800b00146a4403f8e1a1c2c95f400580020014630402b8dda448a002c3d7035200143bf87c3007e06541eb80050ae6202c0d481d5007e35ac36b93850056253c6e8402b87ae00142b9880b005616b42ea863922e21b8c02a81a903aa00fc6b590730dae061c82285c31ae5061e387870b0c5a06c46ec403f835207546b581a907ae00142b9880b005600fc36b91e11ba100fe2d1870d0e1200fa015c0050ae6202c3bf87c307ae16b40d481d50e1a1c240c382290b4600ac01fc2c10d5212ac0a68ce480571e042d183c9031600ac01f4187830e08a60ca938526f608a401784e707b508a63768d98832b1c3438482c10b421aa424d8d9f0b1646ba0c3c18707f6354a0c3c3fb0dae36aa01fc03f0baa1934814403f8e1e14541af850b0a06355c6d18dbb046217146de8db90dca190c2e9402b8b0e16246e8400587ae06a401580051b3e00bc0ca400580aa06a40ea83d7005635ac7cc91db0b5a46fc16a8ba7044e061c13b82291bae32e40028daf109600fc680427780aa06a40ea83d7005635ac409830323ae202c7cc91db174e089c6ca8ca518f2020c13b917d19e601b40028ebb1b0d09de6ca870f0e1628ac6cd4229835207541eb802b1ad6061c40687c32359061e9c280551f3216b48df82d5174e089c36b85d50bae18e437182bf129e107401783c1174e099c132822900aa3e642d691bf030e4d9c3aa83030f8644ac13b91ae883b1c343858d9b2136365215fc70b01aa375a13bc7090e161a0c33f86790fde10740fc884d2386305c1948bfa832b162c3868709058216843548bf909361b8c1ed90ad26f500ae0d481d51ad601541eb85ad035207747cc8277088236e432680eb032a0b0415f8dd719ba162401585d523aa4d9a0cac0551f32476c65b85a3079216b48df82d50e1e14541af850b0a061c2c0c585cf1bb208c46d686ef23ae322c6e7819510161f2c40f812f19fe01b437446ef8ea60c0c3e58813103e158c25c86e30db5173e02a8f9923b632dc3c0870d0e121ab48be85cf19fe01c43748c8b23ae0c0c409894f0ac6375c3718bf88dd301540418dcf105e065407a881319ba0c0c015807a88830f5c13b8ba7044e1c2c06a81a903ba0754332427780aa3e641eb91db0f022e9c11385ad0882202c409830323ae1ba42e285c304ee32a46d88c7d22fa020c7c58cf684ef1e041eb85ad23b601547cc84411016204c18191d70dd2170c3e591bf05aa207c25c85ad040e05343e38d0319c609dc65d46e98f9632dc64583fb010636b475d820700da33fa220c0551f321e041eb81a903ba1b5c22085c31b9d110636b80551f321e046e785c508811b5e324819488831e045d382270e16173c06a8639032a37521ebc1a903ba372a13bc06d21e106c6386870b0dae1b6425c82d5035906be8849118835b110440f41a99b0605440008c60834305446c1403f8b5a01543cb880a806f016c65840078de6360a002c70f0e16332a000c1df000200140038da6800b00040ef8d6f0ae6076c6ba81c51a6e075c6ac800519f61f2c38580630b7231ec8d4881f1f321c1c11382d5034212e48c88dc6800f00040ef8d6f0ae6076c6ba81c51a6e075c6ac800519f61c343858007195e08ac02d8707035a450c2d282d504ee3722003c1df038a075c0ed80011ab235bc2b98d751a6e001467d83f90dd10016387870b00be3df416b8f990b4a06b43778dc6800335bc2b981db03ae071438783530e160d640028007101a1f0c00082fb006e16b48ed803f0e1a142c385851119e2325403281a91a0606bc67b84cf00c61b847cc85c319fd06be387851506be142c281818b0796172411887810b4233cc67e8d0107ae100c67c41a98a16144435682d9237613440d78cf7045a392c67f403f80be3df48be81b11f3235e46be8227145500de00081c519d6076c0a48d2a800307140eb81db1ade0014003880d0f8600042d285ad006e4e3a000c1c503ae076c6b780050ae61c343858001007e476c0d891bf044e0b540d081a90b9209de26586e083531f2c2b98f99237e0b540d8822723b61454386850b0a061c2c28881a90dc2170c4258cb4835312e41f8884b1951068616a81db0342212c65041a19ade15cc8a1884b197500fe00081c503ae076c6b780050f9600fc69983f1097206a40d0870f06ba0d4c38585c31bc218da0d4d1c721f2326a0d0c1c51a6635bc3e5919f1a8500fe0e281db1a56075c6b78005000e20343e1835306b206a417e8037007e053c664403f87e6)) (q (ReplayFast.packedGroup 6 0x22161b491ce91030a5418e885b87320bea42bc091021627fa40fc81f20f20d2439183c91b3a056c1e784ad093a27fc04888b8903f0f246cf80011a4a00e41e58db3079e04f42569187093a1f044f887cb09d2137c4fd881f1a9244f42fa81cf08291d4e1e683cf1bba377c28c46038a7e02cc225449f88e2156a0cfd2ed07560e444c5413d833e04f492d813d03cb31c40bd414b8aa6158209ec14b093e079444a813d10b5127e008814b03ca007c42b87530c06154c2b08531016e14bc01183c91102279446089c713fe11b404e8e69093e048c72148819102221409e88b2910b11b48a848818022007c05b88b5135a181404e84731ce5180e0f2870b0032180c8558011003e103423f80b718bd1d4e0a581e5142e04f445d41e582b614d43a941d384f642d20d4c9cd100a24e20a5c905125a215c44283cb07921044442857d0aee18b40e981e50032007c067825311d2007c00c80cf110221e444d81a908ca052a440d16108da24fc440902e9363119c771492d974e221649686031ba611fc442492d88fe26c44d689dd125a27924d8c57d0aee18b41e58019003e36cc6ed8455019e3302496c6051ba9215e4d883c90796103c2af892d08fe15f42bb8011003e26cc30187530e120d2c1ae80010c5a215c10e80b9138622a644888a89387000468e8dc51b9e321c7ce8d5c90af0f241e5841503c224b41e483cb081e11fc4d889b30c061c242af875310ad26ce0ad88a093630f241e5840f0abe26c43848603069242fa4d8c3c90796103c23f8415003e058413a8091138e225404e8c8d191e180a4b9c551099924b61e583c9090a103a47ac6a90e0122a650b8881138d224644889bd0c1624ca448c6050c0e249a42bc57d0aee006400f862d019e215c442c90511c62206302891090af0f2c1e48cb31b5636446e28dcf1aee017422a86f31e5920fe2a884ce84e3083c138916a905f0e6c89947c98a661e6e2a885608f2f08543cb44298032007c0674271885209c23cbc431124d1e06108863f12651cfe011801107920f3c39f81268eab04bc47a47438aaa146239fc4ad0a760482377c9ff0d0625ca301c3cd079e180a33ec399077a30141bb88c118ee22a2308c5f105021972301c55f0aba14622fcc79724cd165614a837f248112d613783ae89470de4142933c894331f4935445f84fa3dca1f6c37726fd0efe1328ffc820f14b491b817e8123024409e810713e24c6c417413d89421bbc0088161003e305c05b8107027a26c444083bf013a121473b43bf91024ba44fa419f87960f2424285f3081d041e3aa8107012220bc151888502c2008c00c80110792007c29b85f924d61dbc42386350cee0484259414b8c2640b2083c3c9079e1e6a048c13d0a5a1e0441f814b094204f41df83c90fee1fe43ee876720c6128c9338bb30c6a05fc081808f033e19dc3e087c924d2111c42b848113ea22044e887f30c0602442a3892d1122041c33e84b4820f16543a1873f020e184406383ed08bd22464fa87f30cee224241fc4a1107e1fe43b39063176610c40bf483f827a14b43c0c55b0a8b151c2a284e913c515162a189d4829704f429685451386156c2a1814a8a8b12841e487f9094620fc4d8414b87960f3c2ad85450a9226cc0a589cc8dd313d42ad44a1894204f437483750a5a008c00c80110792007c3c08a1318de20fc3fc8c7913ae17e4442841b175e31f604e91b098df284c6378781094204f437483750a5a27c44d889d50ab61fe43b38baf1101284e6378781094204f4374852d079e284c31a884520a21f6c93381031b1e27c463cc9d50ab5284e509848118de128409e86e90a5a19dc63c89f113a227d482787f90ece499c29681610792053c64881831fe60cac4b14c798a6e4b52637c781094204f4374852d263620bc4ea855b210e1fe23c0c13d0a5a13f42a187810ab61fe43b38c57079a0f242a1813d0a5a13f43c0855b0ff21d9c5d9808f089620fc4d8809d11011e0609e86e907920f3c417931b13e21e0496a4a13827a31ba4eac3cb079e15142a3854913aa052c4f544a1827a128463749c389d2270a448c52d1122156c2718a0f8a8e2742448c3750a5a1fe43b3906324ce48243df8103125a12d666f8962894304f43748a0f06ea14b41e683c91b3a367c25090790a86156c3fc876720c612d45d9808f089622449048881175e26c2250c13d0dd2283c29687110ade16041e48c79112214dc24086a113f6284c4f190170942413c85e9266912322440b080110792007c05b89c3013a39b263cc13d0dd213a450746e998de157c3744c6f87924042507ca0f0a5a1c442b7858107922214417804f26361efc35189f1108a12cc828810324cd305e23f8ba697f721e44b2c46b135925762a389e28daf0e441d5413d88c20f241e5840f0be61b5c23083c90796103c20881610e2215bc01180110b022fec0f381df027a2214027882f0d46048498d84b313e104f623081610e2215bc01180110b021d5409186a1027a2e9c4b289b1263625725fdc46107920f2c2fa840e974f14c4950496592ca222c232887c92cb4ba423389dc905f221402789648daf11841e486d70ff21d9c41f882f1766023c2238c57136129ae27484df141127be4f784dd13f520be1ba876720c648145d946d78a5a11841e483cb081e139441786d7145617bc4a7c4e9129d) (ReplayFast.packedGroup 6 0x1fdc82f89170cae24142be89168a8b04f4243802689af135c92d815b000a14ec83c813d11fa009c4e3854308c22ebc2ad44d78a760f341e4844b02da24e2245c48b1116286c4ee8c971291122e9ba891080470f2c0118019026a134c2ab444393de138c26b8a08839b0df495d40bd8dde28844b6868513f5009e01381cd017908a61458662839b009c008801f016a0f341e48c32817b0f242234027879600441e4801f039a009c2218413017a3e8c0e281d70172122c2a28587201639c41148fdc8a8b024473a8fe1042615122c3c5870022007c05c83cb0c7626f4499888b013e39bc72c92b91ca5122e04883cb07924064816900d204a3efc62e8fde817b073405e848a8a8b02441e4900f0022007c4938431017239d2245c027039a2242221c027039a22440e683c9079610440ef8fa3017b00441e4801f24b640bc05e8895103e39da1e7c39b217108a62c8848a804f0a2c2f98026839b04f44e888fc804f02443314005827a23f40028027039a08a43cb8db6839b001428192a0804f140c9508442800b04f40028487079a0f2400285030896023c213870b027a073423088fd079e009c64580790cf205b42a284af11de146c2ad87f70ff6417c3af886101e6096c48289170f8e18fc32b467988520d741a9809104aa072c12c4005885200122bbc3970c3a03249084005812207343848679000a33046ed8dd508aa1d4a0e6c429106207342bb483181220f2c6608db31bb620cc6a445778e120d2c28583530a0615bc2c08577077a0ca42e947c7800202441e583c91aba36ac6e78d1d1b22371432185b111351e5e008801f0172000438483c90ea61f1c7d18d8b0f2e320240fc215124d1f1e23189d48ea727944d6860b1255110e3848503088622a46db467d86ba31ba327c8cd019221822bec6150c2625022bbc81f0ea502460488445827a23f2048c60f088a15dc327867d1166362430784450aee193c048857d0cfa22cc4c788b10a9232b42ad833312b919f6222867d24b6271a33ec0910c1e15dc327867c8afb21e42be887481231f1c50b839b0122193c6e08559014615dc2a484450c1e228492d837b138e486c2ad8c89224e2eba32bd2fb0e5908a6114894e8c9f1114327887d10f1193e222847112c915de50b873f122d024650b873f0122245a0cfc307116902460488445033e1184307867c812302442228a17033e1964230873f0c1e11744534565872a235a22ec3771061024650b873f122e02444858461088a067c2a4855b0ff2418c22e925b12221efc469445d8c1e111423088a083530844728419f938e496c45940c1944e25dc63b8a048123285c23084450e7e183c2bb809124b615944598d8909ca2812048c3a5142e196423084450e7e183c4e389a506d2362404889cd12ee0c5432783ab033e0e3c4a989eb0a8e106c2ad87f70ff21f74831845d035203040fd8c408c9f1ed483191ed18ee19dc5158a048afb14746c4457790ae244422289c7142e195c230873f0c1e15f42bb864f135218dc982837b0121193e2a48cad0ab60ccc3fb87f920be418c39387150d5a193a453c8d7122e0e546564857a4b6159442b84e51171215e2b2885709ca258a42bc445142e496c45984610e7e4a9c3b78801180a156a3e3ca170e7e15f42bb8636888b1f1c2138a170e7e18e42be857707960f2422289ff191a404480e902b0b56162c44d8fa31efe00bc71381c50c6e3f0411393808cfb32b41c888dc888b27c43e38a170e7e183c1e683c901221524646867d0a4232b42ad83330ff21d9c0b48167011e111429b88568cfb323450b873f012215243e3860f079a0f24460851f195a156c1998391072e0e543fc88b1114e22b483182830e2a4b1445c90d1064a19f2646c481142d226e2c580391efd1bbe44d86ee991700441e683c9003e02d42254891922222448174c89804616049724c79850a335a637c0010439305e1998d0a980b04f45fd88fc92bb34643fc42e586e20b92461c55b09c62572048ca270122230a50bc57d0aee285c31649a5934a36245134bfb8a92245a5d7c7f920c62e425d3c00106ba0d2c13d821c94d70df41de48e384f620ba450c8b30a9232b42ad83330ff221844508d1911c528ae29d92d4942f04f447e823f07960f3c5358555099a04f447e823f0796008c00c83cf14d6133c369813494270da468549d7864e4a1a3aac37713ad110e1e683c908c2110c515423f8ab206042ac817d14260e74944873f0046006409b837b047e235c3aa83cb003e033c4748f611ea211547564a1386f61cfc2be8577260a18c211fc57d0aee1b1487e832517ba0c0411f863093ff0f341e4865718651cfe39f89f5874a3aca4f8d34f192522fe231855a8f2722fc0488a208e7f1cfc14588dc8e7f3acc2ac86b9267a4adc83583290ade16042ac92930d46008c00c817d026a1e4c39f8938938f147c28e89c68f270f2c1e787930aaa133a4f1c15b0a7e41e24ebc32b077927464e88bfa93ab11ac43c49d188e221f6231887c9167148428e88b29387440c1de49b388ca106c8c4471d870e1c724c5c3150755180e1e683c90c0524fe2329258862f0e4418b493987920f3c959492d871205da418c31d10610b361bb82cc8ee314f43b8431786c64c3418b48bb86d2420a45acbbd1911226e33f868112c5225680884311ced0b3614a831d0599))) (q (q (ReplayFast.packedGroup 6 0x224410a82131f01224e007801d0169224672782111cb5220e0c7819110d724141b0485990b228744b7868313f9216643589610cfe25aa0f3cdd32122079c42c486b8d021a144fb485986f60ddc42c47198a5a4b6c38c485990b2224c435852d25b605fa0f3cdd32122242c0f383b703d5079e0f389111fda0dec1bb818b122e03a47d1820f0ae2003c0108583116a048444886a31106225478c491783ce003c00e80b50042062c090840b1cd639347318f691c8924461db840d03d5242e1db8abc920b003c00b801d02b602d400148fd86f235b2478c96714221a0450a48ef911a224c340886a91d30e1c6b648dd865e44f246bc379051235b2460c8c1119d234e134826f126123364988a1913b2325c4a3485b8a5e123483386f709a11e461cf8ce88557418c3b3836f25c2416a154c1e50ae2003c0c780210b0606443c881790242216c35488cd07760ee41da82a906c20aac46748cd8f22231e19788b58bea07aa42dc021001e1e440bc8121031a005c0c888b5026e233c44e88f1118e2354192885a918f0424185812f065e3bca45ac52f0aa21234463856107f612ba3c8c8b511d61e442a890e511b205ec4638561091a056c2a8857f031a063c00b818b003a0fec24284af02da05bc067847f0806109411185190e160d4c995825918120a346288c73193e34a464e8d60918f154400b8021244e4dac1f448c39b1e05b487a48c191e222e41b1831507561ecc82f818d12262404087854d241e235492688c90d5a0e7c8654791919e1e4446c47fd8d6e0b8a3c8c17b0042005c09b8579062a1e44362885d118209bc1d787b30f4623c446a812f0ffa433425d8f509183154c29a88b112011e4645c891301221ecc82f8791117b450447247918042005c09b879091730e44489479191e20c540c8810f11921e4446a48aba19222aa45ac8b5001e008424d81270ae2160c0f286a9119e236448686851172244c1c8888a91730634783801700421b1409a88d51dee04bc16f88f10d863c8a445c88b18ed22d608688ce83cb496c0f248b388fe1582458c4850ac122b62f881ea9117211c3a780908553003c010815b1152048445688cf0042005c44581351b0206340c588b10552339c16b8d089163331c16b8cc2915b2354445c351031a005c0108191111522a600780210322062c16582c90d32048a453c27d19a122860ad87090712424244dc935112b247434089369123247408488a291170bec61282fc910722f404d893485c70a44171487d88ca488a149c2931bda378c6fd80e51c7521e654d8a5914c21814531487588ea11ac5b940138026002405b48618a5e0f74862850f095d215e295809d222d20ce2cd90c090631b443668584903f0da491d83ac867f0d9c04d833f24a120562a99370806312c401884ac8e67155439947fb86c614b498b47c78ece418c93390770e291eb6958929c8b3b00b402a859d237d0b6e16d82d71f650b667a082d91e691e5e23290a48f27031444147818dce462c8cf475388ee44d490346c58d8a31323a8c5ef0df51cfe3a8888487d315448fd4047808e0fa42cf8722800b00145f546eb800a1baa315c0050c551bbe00292f28daf00146d241bd800a06f2360c0050d81189600286248cf300146764657800a336a327c00521ad180e00291448b23001489f4585800a1612012c0050049161e1bb89c28b03155436187328afb252c4a3893d128a25441378c4e8adf010c7ca4565a0be450215fc0f523c50ab6285870b0a2200fc15f42ab80020aac6888d1f055a3312155cd7b05560abc66744d78002135c6868c73042a35722abc021026915165dc87b489af00042a284d71a391516108820f190d135e1098c6a893f127c26b8bd50c262f5a26bc61d0c2e30ea24fcc29179e1854613448b828e31820d0c1a118c10ec623583b0888b12342564443800a088410e808321bd10a6002839f03f60a543d6906f02be4c44969802517ee4be21e6c355068e0b221e5c005102a000a1e4c00d22f102f6134867a800b11142ac8005030102461b1898a803f154c399401986ce1b5a002c0bd000a024400c801f019e444c1e48905119a2ec447443c98c9e23a2011c39900450bfe18e90f2847f152464c41b188ea05c61cb9376827b3b245e88fee81830e6c13d90a6817b001405e80910be24c8205ec13d11fa02f406080bd02e204f447e873f000a180c5fd81b10fee417c00280910032007c0679113122e23a48a088cc836327442ad4171800a04f447e89c70c064972096c549093d03062748792817b04f49494027851641aa002c13d000a05f2011c31d05fd001600280118a8249ca002c00501220044145865c802300142f8813d11fa001426b8c67004e118405e87f920c612045c840058a8a00144f184d7004604f447e80110aaa110a008c13d11fa00142a289e30a86009c230801104fe122c46340bd8ab6230c5074011827a008c26b837b004e0f342c083c900220ca41de834d025a05b40b881b0802315bc2c086a1012200440d280bd208e3fc47d687812085008e09e88fd09ae319c1bd802708c2001404883cb079a0f2411f85450a7e278c22585430aae0e6c0b684290ab61fdc3fc905f20c609fc414825306aa0cbc2fa81b5082a008c0e286ad059203042b2872a8aaf1514013813d09ae23f411f800513c6150c63384610ab6) (ReplayFast.packedGroup 6 0x174e29b886a8b37166c2e9410f8616043a3cdc52f0f35231e1bc928e85ff0e6417f44458a5e111215fc043057d22de2cd93788cfb0d2c33e48a98002349211ac36b0469213e186884e848f0e7c12348a782b63e6a11bc36b046d20f6135883c91170dcc66c41bd864206f215bc001056d13561cc84d4905f0a2c95d46758aaa20c439b429d853a19d23e6c39d251112be24884ae89c707ec68a40b79152096c47e80b68557096c2718eeb04563f0a06bc18f03221c2c1ce8360816f035c454800f031e062c00e825b1ada087c82c8387070a023c3e691d1134222bc5d9931b0ede264442386350cee21c405b888b0a6e0aac4cd416b8e124d2206bc8a71152003c0c780210316007412d882f02c205ac06b89a1116e1dbc42386350cee087c82c80b712aa048498d92f51322267429b82a920ce266426f8994916f14b40c7818b17663244047907b12a905ae06b816a905f22a40c6818f002e062c12d88b706f220bc8a3821a916f229c454825b115a22ba453c8b7115105ae0c58387114e05aa45bc25b116b4744456c3851ad922ae1d183609153096c0d648a1865a0aa2448c8e50192232206bc27b11f9000e448870900060e1c450909101ae0a1447e48a1800622a41da88e8911709bc133893c8007003c00e888b016a228445483b50005222e454889111160ed4450817c915322440c046a192020e7c1d186a104de0ebc3d9905f1226221e44388e49123496c448489d831a3ee48028ed5046623222bec3a50a8615442be8263075e1ecc82f89011932244a44dc26f104d225616183309123474463888d8911b0e441c7895082d7096c474816a9117063c0c5837d0436000a443d2cf120121a623a937690c7147c40f47cda3a225523d6c18d06f20ed46a48d4721211e460c8818b06fe0b223bfc37f064222a2350c31b0d411db693885608e7b06440c591ca8e470b2c3bd82c88d430c3c4c14693a26e48b22dcc553189516662a992848aaf0da469687148673222c19c92148a7b147c8f642db8ae2160c18f83270d450b661b387ac84270e3446a41ad90ba06b40018213065a0aa40c042ab90d60f749af4213835a084c16c82ab05b6000c0bd811d060e241c16188d518da23ac1c68bb712190b7e241866485b70b6400182db0302000c16f817b083b0e049aa42df8ae2003c2c181910316007405a80b902e60b4488586a085b7000c0c082d90a5e000c007801d05be141c16d88b301710b7e16c8003001e00746c780b905b735440bd42d9842606b400183308427084c155c00311b1084e0d6831f120e084c3c88c088427000c0bd8905060e15c42c1821311421a8c450818f0322062c46288cf121a1a041d78d630f6a0d848318173112244b2109c3a1073e2314464891303d7325c47241ad8006236445a8abd03d6000c0c6818b04260c3c18d85f308161014206888d142205ac16c81ad05563ec216ccfd7055711b44ef41ada36e46a40d6846d0efe3e8c7e987c309b62a32109c8b5157a07ac001818d03160aac2f9840b080a10344468a1102d6084a155cabd03d6000c0c6818b0be6102c202816b1f8e3f247bc8faf0b3216e403184e709c2480420e42139f8e3f247bc8faf0f9a3f2a108c541125905ae0b588d310c609ac443416b90e2266c13689228007231c0b583290b06000c1ce83990af21b64108818d04260aac29e82db05b23cea16dc2df05b63eba29ecfcf05b63d02155c0170aad084e0b582ab0be6000c1cd839d042614f448c826d10d114f6130826710c5084e4668886842305ac0018399068606440c5832905960b2410882130d3a25f427389828427040c33b85710b062614350811d11550846001834302d606440c5839912420ca4165839b12760e744c4857f0af20844349862f1302084c9484211865e22b20b5c00307362324462816b119e0e640108017026a084412f885c84230e6446a830b073a06341d98faf0af207ac79d8fcd05be3f3c37a930682d705ac108890c89c7183c09e822f045a3b02108c4e30a3e1c0c001839b07320e741c5818d03162314467891311aa23241b98549052207dc29e883b0e2e1c8c396884d0e7a34841088d668e471874472453da0be1e9c3968d67045a3512271c4e3055223e20b5c67709c631b400183430e4614f45ec839b07320e741c588c51226233c382836b11be23ac46a88c9113a05ac14881f70ed9138e462889b0006241c33b83d707360e641ce834311f21c8c63685391216152444a84e312c122561b58683116e250c4be81571129242e4ba86831401226e451890c9127224c4ac489583ee453a435c4811abd000e44d889510d6000c451c8cf0d02241a001c86b0ae2160c0018709112a1a8c6ef489b80061c244864895865e000c441c34b077921ae001834b24c50aae19481ea8007063c0c8800306fa21aa0d4c4090965000e0d4818f002e06441db80028353220c0d4889b126224dc1bd88a30a5a0ddc48e818b112a24d4154892f05561fe48278928912b24dc1bb85710b061b8c44a86a31215226e0f58377126e15c42c185f10d46226c485c377123a0dec451818b2192401c7d6810326dd06a60d4888291271a044df41e783ce285430489c483cf182c30389b880070d840ad8893000506a61bd81e7112606a2109c9850c0e26020d4c18b042606a472e8213831608541098f849123)) (q (ReplayFast.packedGroup 6 0xe443cd843312120c6c5db88ec8d830c6c48444338866217a21cc7d9087110ce21986eb0d82236a377c6771b991b06360855307820f14377852d0ac214c4470809d24d61dac3ec843508ce239a377c721121d1bae21986eb11b6243c36089150dde23b439ec52f0ac20dd429681570e060f1c1e285430f561d943bb926b11c11bbe29681570e060f1c1e28c570eca1eac2a788e68d4f1a9c48143c38a9e0f0c1e2861325311a9e1e083c508e6041a219c46108fe121435384330dd731c446d443391ce23841e083c3078a243c48189150a521814309854f0866458c22b46a78d4e236c23f88e1090a11841e083c50d8214ac04e84350fb2210c487890306ea492a360c179113d1a9e39088da8d470e2491946a187820f148ac852b18f91a2e0b0817a8d0f184c23692108cf319dc29b467584de035a32bc5311165193e429922e8c5f18140bf41078c0a041a11dc1b5064e0e7c971823b04b118ae58d80c916e518960b68bc1024d0d160fd8345053608744358045004915de2be84ef0aed1786143819900d104b6294812c8ba70de4417459d878a0f1c3c245378a6e432431a8103108a489489c45938bde120420c458586160c3c5f7412380864c9c091458384f231020d1c5e1033241640d18bbb03fe1a2c05b457f8a3e484c8e2457d872e11ac30e8cac8af31474096457184be07dc69e878d111514f625f84bb1e89110e0a78e0088530d3484943a19042208c82f90632581035e30280d687073d1425d8f48855f0abc34381968007000c33a42e9800620c216dc00308510b5e00184428583000c16042a980061baa11fc0030c5508e600186ee837b000c0de421380061b020f5c0030c4906b60018678831f000c32b418b8006193a0a0c003102d02de0018584804b000c012402180be46aa00bc5d30a1e363a007c143029e3cea001c00302fa003c0c5818f035a0e1410d816d000602dc00b8021030241ac6b58f0d026a22f47a183b302823f420f3c5512199000e00781ad0006235c46c800f116a06b2001c00f035a000c00788ac8007003c0d691d111fa000c45781e70006003c0c7818b20b2084a0f3c9a1055223544aa419187061a9a0c6c60708d2147c83240d78a52207a066c5511895003e0668281001e033413f88d8801f27d4007401d8c0e4192007c0cd0f26035c13f80cd07461c2c00188d9001e063c00b801d23a222f400282a9118a240448685710b061a8c30388a32085035e3c980cd04f2000c06b80cd044e15fc2bc818d032207840f188a103ce22a46a48dd518c2372c2c98055114a18ec3168dda83cf079c46c86a110b9079e109800f031e005c00e8005118a243446c8901120e233c45c883c8323000c06b821302b615c40668579001e063c00b85830322062c00e81eb03ce1b5c002816f02e60aa435182391e22401c7c88e6720060abc10a891c8473236418d890683cf375428582130a6a231445981e6842747444578923133621c43f989a081af09fc066c239050a035c06688c90472000c12d82d710de25e44c48985127626046a682130f6625fc82f823e85af000c46480d70afe15e4317825b05ae1e4c17482db074225345118a150c2a0c3c80243a1911a147c1b4886317860eb433b87b320be0e842a48eaf238a36d439686ad0c7a1bf450843a1911a0da41d687bb0fb61e3c44b42db81ae232416b80030f260ba4446823904b60c1c0f183af0f661ed482f906305b60da4653853d0cee0e8450c8d0b139222c40c143a186d2147c2a48eaf238a36d439686ad0c7a1bec50842e99192035c4d382e9133621c449e83970a3e21a216dc94d144608fc50a42d780062324066823904b6084c46c40d785b6033446482390006096c10980d7019a08e4142897881af096c00182391192033416d821311b2005c01083bb0772035c3d681351b020b5c68242e98472000c14289a0842724348e8821305d214a445888de85d30da41d687b520c647445e1867711a605b4059873d055223c4685889285b706041428238819b08e4142818105aa232411c8209000606340c7818b0efe033418383bb03c20b6c18f81e302f6056c1c288d907421e44848916505d215f47e28e2f207a3eb42c6859c8afb23bc42c857d230a23023c8cc611a9222a46e58ddf0b1216762d6859c87431c2c1d09090819b1dfc3c8817911b2160c2b8857f0af2033442e8891120e0c6c76a47918afe15e42c18571019a474446c83b50772221c448885c8eff08e415483210f221dfc0b688d291ab4bd44ce48c9850e08e245ec15b070a4242458c0b311a5227629788b0847321742c185710afe15e40668239076a0ee44488887997e3304848423991b2000c12d8bf5110e1c9411c488791720eb43d9905f122622f446446598cb23b8a11cc00310ba236448688c904b63ff43dd87db074a0a34462891310a2237c47283b10b7223e20f5c1eb0006096c443823911b11e3e1d889e684730e2c9a28913074221744488bf5075a1ecc3c788c5119223540fb82390c1e0c3c44e43b18a3e0ec2443c3a3122507ae46c888710ba23140f588c8910f0e2c140800317ea096c1d687b320be221a474c47526e9234e0c7818b070a088a466c29b02011dde284850721ea1ddc6c745eb8bd64bba21dc0870876441a435c27d211d04ee23f92c4801b0034004813a8e2f0dcc1358bdb0e2d) (ReplayFast.packedGroup 6 0xc7435046eb9a1634545b0457d971a147c2be46a78a3e15241d8855b08ea309a2becb1703622e22096c69302fa0dec52282890afa138c5c6839b0a922d8409687f720be1a9c59f91cd0ba62e2a353c28917ba1a6a2becb8d0a3e291458b857d16dd1a4e5c38a450a921a4c5c6869595fe23a45c44693851605f434a8693060e0dec90d469386f61a6c5228bdd02721a4c0a48f428d2b05f41bd8695260a1a6a350cb8b0d622cfa34ac6950d3713a45c54695948a1a4c1978fd08d272bfc12f8b168bc3008c7b882fe8bbb17c42f086fe8b3b0dfc0cc82950e4509761c883652282097482a453986561e52290c46926e913ee0fd83a30c4e09f4414886a878f096c26a43c586520f3a1e0c369239a414c9b941b383f609e468a4183822a363a0bfc37d260905a61448bdc8127024c0c181690d42024c29c869302fe06cc26f8a0d091a0f044e589b50ef6363a1e0c1b302d214e434983c1113106ce29c86930e06024c350852102ae17742a3859d0ff222fc29c869301261a842908157078a0f1c38185dd0a8e1ea4422817f09f61dbc5d9808f0366040c31a86771dfe16743fc855b08c243d41d888768bbb1a8427485dc8783024c350852108e20f0229cc17f0a7249ca349c3a502d21a8451284e909be1ddc50f43c38aaa123429c87090e3642fc34d83430692000c9558738830705840c1417f82d21a84349869482d31bac3508549012614841e383c5254a1fe42ad846109d205a434a89e1117e270429b9325143d05a635080930a42139439e876f192205fc47680930d42148439e876f066605a4047816702061bac2a483c7078a4a943fc855b08c21c140ab87a9108a2f6497b83c3059a25c4902895a8787024c35085210e7a1dbc1998169072a15241e383c5254a1fe42ad81570e0a1ea44228987240a25ea0bfc78d0f0a0f1c1e286a101264a9442685490e5a1484382815709ca1cf43b78c910ff2137c375855b0f5221143c8863d02fe0f0c3538bd914150f0e04986a10a42055c26f873d0ede324427287850f1a1e441e1877f139e1a644af4791940e25a44dd89f30d3226d23c6c3c7078a1a8404992a5109a1524396860f0e561ab4290873d0ede324437587f90ab6118496885ef0f1a0cac331929f0512247a3c2c3c7078a1a8404992a50a421cf43b78c910ff215e43c2878d8dd60f1c1e286a101264a9442685490e561ab4968832b10d91e163508549012614841e383c5254a1fe42ad846318ca276a375c6a10a92024c29083c7078a4a943fc855b0e7a1dbc3c286eb09be13a46488997133e255c34c89b50f1a26323c2c6a101260f1c1e292a50e7a1dbc3da836707220eac0a7904c859b1a64166473d81261a842908157078e0f14382854909f510e621c876a8e671b1c35e80b686730c743ca41b38126055c1e383c503650cde18a83388127024c19b88fa8e2f15346c241fd83fe07f48c64337913e0cdc27288ec8dd713944c946a789ca137c4f640af85d2000c39983a30b8a18c2054c0a9015e009219bc6a7066e4a5c48746a789d2242234ac4e509d227e2349c4e509be280c3e689ec867b181c38b4337866e147c38183c7078a1a4c27284e909be245448488ed11e60d043e688d111b6239c2a3855b0fee20043d5874f067a0242349c6eb10bd17764f084df0f9a274a19bc4df11e6139427485490a3e1c0c1e383c50bba156c3fb87f90f56418c19b87150cee23b44da89090a92147c2ad87f7078a0f1c38187ab01261a4c2438dbe8d27152428f855b0fee417c1e283c70e061eac19e872b0d5a0cdc3fc90630e2a1a2633b87508bbb1e1439e8461091a1a242358463111e222443b85dd13691a26246846110f61a9c4f0847113561dfc2eec3dd11861a2434a85dd0d251cf623a873c8f1f14ec83347858f0a21fa3c6c47110e51e1623589ce8d3b1504246869d023a12c23bfc9ab136a273a3bbca0b0f9a268a311c6230b01060e04981828e7b11a443d46eb88d6239a353c4751205011e1c48541008e08445658c6c8d43024c47d44a184f611721e0c3c1078a1282349c41f016d06ce933852d0365193e2a8918489b315ac21244338f6220aa1e1c705078e0f142a7864e8127024c242847f08c210cc42f88e112060f0c48783690a521e321e1c4330d421362049c0930786243c26cd25b113d0f0e8e9843285b3078c0f084188127217c381843309b20f0c0ab852d0d4e1a4c1c886eb0bde1cf43bb89af02160b64864830701251dde7c3825b0cc91cf62f7843307220f1c1e28c4b0a861e1442692531f491bae21983690dd51a4e42f83c30e7a10cc34989cb0d42119c4f446938eee18e434947778866238448191590b321d9c46587b51a991cf6298814b12291a9e42f873d07851a4e35388e08787136442f84330e060f1c1e286930eee14bc44f891507220f0c47085290d8223cc2a688e70ac2119c2838dbf18921e1446887b501210f0e1e189031896141c28488c2878710cc1c888e7245e1f8c1e1477791da1ddc3bf478d87820f142398605246e342a360c5510d811dfe26d88f28dd7240c137905711cd1a4e2a986ea89b3136434987778aa21baa349c6930f361362349c90923ea23b226cc693121223cc48a84d90aa6477a375c89f0d8314d42b0453787ba1bbc29b44d989b223b2349c6eb08660e441b486c10d262422375c8f30866))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227e2e485bd082d226608b8d8e87cb1a7c1f24897891a133403a918491271b0c3a8489187220e345a4488f96ca2c440d88b6a911b414c6a6488b8c1e4b72444c9b50ef637a22bbcb75174215dc58e48879fc63b240708e1e90ff01148a547efa2761fba43dc3e308291fbe3f78aa686cf0da41b38a328e9b05743a6463789ca2dfa055c6370156009240cc8191462042453e446f88de11a42318a9888df2a7c2378a9290ef07fc11046cd8e1607ec455456d8d9a1c2c2b682a121fe0ba22b6c5690ada15ac150912890c701b486c485f8bf64d0a2c2c8630b0a217c5ff47b18f622e02439c1ef1f421052438c26f04c62c6a437c7590e7121b6137826317bd218e2c2886290d304cc098802490c70c6c18a8bec90bf0c645f4485d89d2292a42cc5412489214e4428a8a907b1254453483189fe3dd23f7caaf0d0a29fa3c7d2a322ce1e3a350c5490d41161618985848c6f1fbc01244218c6e19720c5c421031520ae0fd82790435207e2c6892488eb11d423584711835206e37d82c30dfd17a60648ee28bbf177c2f480b6902f3d2c0a38e2490033d640a38e2687cb0f949ac47ef8c0647ca0cdc1fb04f2066a3f6c1ff04451f8e00d84952319066e1c2819a8fab1a545b640ad814e02b23ddc1fb04fa086a3d8c6850cfe2cc22bfca39147615fc52547ad87ea10423d4c07100491d1e3a385668f27156433d817c87670ecc19490c28eef005400481268e833c6c0a78ffe8e7b04fc78846bb88fe0f74208469382f619ee92d8016815b02b401246618d7608fa0c1c4910305086604f8609043118366088c0f17f9172e1cf92648b77172c37045659876486460144f9a62a01a2109c5eb0425116e009914687db0dd429686051f1a342a1d0c3a10ca10f0622d860c867316ec33043358a3e156c85d8804825b1d9c62c40ed89f2443a00bcb8d0e7a0cd41f680ed148a04b419c874115fe0f045c5856517120da4134867b0f6a418c904876719ea2b0c5bd8f8302da005a2b2c56514890f0652282690e8219ec3d983c10c1e15945c484830dd1159613487410cf61ecc82f856486732bfc1b482690d261ee43a585990aa64a043078b890c0e0ce2349c3ad0eee1b14349477f8a4a2f1239ec3350e7a03b23bbc3af06362e2a1e0d05f171e1cb42a78b6e866b03b41f683c106691d162a78d848e4f1c3487b4565971e4b3c5b743c1874a06cc0bd43398ca211b45b7433581da04b41f68335148a0e9419c817b066a15941b48b8f17162dbc2a7831b078236149a58b3e8acb0cd40ad827d0e822e3c5b7854f0be215944428091167e06f459543398e821c9c19c474187222e3a19ac599066a291219cc369075a1ed4831833917110cd62a983348e4f09bc5c44335866a2e222b2c7b320be4c0439643ed81da04b41f68b17148a1d6c5b78d4d0f6615945c7445b90361c9a1f6c12d01da116c1f6473d948a2d844288afe8127024c3a2472781261fb2330c0930fdd159e04985668b77024c3a0445b88b62d8224fc287090a3b120a5c4850295116e52280d3162e14a422d82631a9a207c3dc875f0f522dbc21780c9090a3b8a1f6c0ed148a2e2422d836904de0fb41d6445b871e2c5a1f6c7b520c60ce66858b60866b2d8413783690a521814910881f0c1e0e2c39c42838192185c19a40ed825a1c9c3bb8ac301da0ce422d83ed0506447a22dc0ed025a0ce4561845b148a16e439e848306f20a2433086650b7618dc2fe821d0332127a3b4c289223d116e2418a450b72116c39ecb1716de2e3c64b8afe88b70a2495a4339825a03b4561833908b60fb224fcb8b25ea2caa22dca4517121fcc9918afe867303b419c812c87db1cf45c591f516f50ce6522875b01a6127c06a8b1724922dba076cb610f2604b456183ed01da16641418a4524d61d943b7905f108e2e2c5c78b6f2112480c5958339167d03b65b08a4524d61d943ee87b124d61dac3ec875f0eca1f7404e852d222a183c58b8b6f0192119c20d80ed08b610d403c83eb07a21dfa1f6cb610f262b0c3d68a4524d61dac3ec83ed15fe34f45b743ed87da2cac141852d06f2231c0fd8169060e2cfc1488769032608723d6cb61148a1eb43dd416986f205a23ddd26b0eca1f743d8cb17171e2d4c5b747ad948a2c5c3d6857116dd1eb62518afe8f532c5c0778b6e8f2729145618b8925d22d823c8c10902162fca3c6c289256d1a1e414934c834f21f434387df0666069a19ac60508e6099c8528651066a0ccc8344785890a4ad23bfc48518fd1dde393817a8eb714c423f814a8e7b11fc29b4727825a05e45a847238c0a14a469c87d50fb2417c4218c17245d1ba62f7865a8cbf103c2e48d688c3717cc32f459387ba164a271c27d09c510de305809f108621143ec87db0dd210da171c39305c516d630d87270b6a115a377c0b3043d1bae5a987e3228106361b9818c8a7309ec29c46a7865231e2350c36f0eb51a6e142920a8d2b11ac2bb412d825a0602349c38d167d15f63778714825b2e1c09686930d362e340be8a45171e15f412d827b0d291a6e349812d02fa29145c68b1717122e3c133857d050a1a565c484750a3e1a5457f854306e6181c886860f20c91a4e096817d171e0a2c2bed20d0d3504b65c3869302fa2914096857d171a07ec13d854917121a9c3fb87f920be418c375833306de1cac59587950656) (ReplayFast.packedGroup 6 0x1e1e5f3880517551da62748ba08deb13a45ba46ef89ca2db2155c2ab1c491b4603981348bff17fc21246978c0a18245834687919a13322ffc5ff06c117765708acf0c3a2bba2edcb130c262c822e3ceb30b0749cc2a08eb68aff232c527408d8c06023210cc26d0431068e19681a28adb147445f416b8aa2216a052c0a502d511d6143930a86db192c2ee42a786da0a9a237c47508dd14862a385208a270d942ed413b87ba04ea19cc39506710bce1798c54870f0e1c43544f581461e4a210c1fb0b050fde37a883287ab09ec3ca43d3865e0ca4352437f8b163dfa19cc12f0ff90b6e1bf82da85af13a45b342b7871e2c72154c38f07222c8212bc38f163508862c086230c3e0aa2102c3d507a60ce20d2c335100a182c27a9188825b0dfc09640ef813e097c0774171953e29b430a8aa482d705ac5e3826d174905ae133825f1769044e14c8697016d02ae2118204814b09bc0528269175101160d28049008a0842051c5591d6602ac13d80a303f61bba051ceb3015609ec1bc906b015605ac7598559014609ec1bc839b077a07ec0898cd3056e1e1c16b4113844202ac0b588a91d66044c2ac817d002205c2110c0ab26463aca0b5ceb3015609ec1bc906b1d6615647818eb3015608842ac80a326460de41cd81fb0226442412b86cd02d605c2110ceb3015615640518f0311c6444c2e3827b06f20e6c1de81fb1172070c41588870c5a1c2c2aa87370d9a229c11041bb83f606ea0b8ca4d0afe293a08ac513262102ae089885d1d66044c05587690d0e1f341bc882f065e0e2c5278289256a4b4423086ad188502ae069855902fa15647598f0302e20de4142906b02260fdc06a8421269e35fc5df8115136a316c1ee80ab07ea01f420a88b7146e134c039813c884311bc43b43f782b60de43858555073a1cdc39c86d10ada125421041719d660de4142906b02261f341fb88a10d0e11bc0b8487782e2147451f4687952a2f646034101815a05b40804171949228dc0b88a4e8843229c43b42d783d620a43dd41139d660de408988c7065209ec83581fb07361564051868711521cf447180c1221220dc2f9842103d61c341b08ec705ae01c4269473d83864aba343c6871d66044c13d81fb0ab21bbe68a817c81630de413d81fb01621fd41cd911311c623642e381c325fa221c05b46878ab2121c759811304f62354377839b03f60de48848257174e0d8212bc8c706520de413d906b07363b1c12b868684430ca413d81fb06f23b1c99482208ddf0de413d88d520d607ec1cd88c7065222e488988e30b8e073c0e18293110e18b438585550ada229c99446cf8c9240ba350c617187d0aae39e8f4a827b0aac09e456d8e6e15b439c41138226034c759855902fa0a141bc8d1501661bbc1a783bd03b612da094cc2d17be187461f41138226224c06985591d66044c93686a108ea121c0944345a2ce4a8a094cfe320623b8c117862b119604a458942e98d9e1b54458419d915e2c72089c0d30d423acc1bc906b022505d61ce8002822715640be86a111aa044c759819d068a0ba41bc870b0aaa4adc30f81db043e05d403e87e301590d161bc80d5073a0ef41a281db110d0676089819d05d3233c2bb419d9d66156435088df02261c2c2aa839d0e6e187c174819d043e229c2468bbe91bf23541bc80d5090e1c2c2aa839d05260ef41a288a706524cec87f488783fe08721e5d335110e03ac0718dfc868b03543ac8256837706ec1a283cb06c11a1e1cd827b03f60de415090a30d0e030246dc1fb036e1fd405692fd0b2121fe13d81fb06f221fa46cc8e3036e02aa46bc06d21b5235628981048d071a0c5c148b185ce22c23a1c70b0e851cee2aa873a91a73b347e580df1c4121de43b863091a31a545d1457789d215da14ec493053923360df84ce826302b40b6813111990a76367829c919f11c42358b5c919345ec00988c890ff074c43f821c91972de40648b2091934c9c09a48c5881e010420b411382263ada020c041210922d6037806503e11cc645a8b1a88871cc40a884429183052470645dfa2ae177481286432059177631f8649204d0ae60ae90e682d30664782907c822721647598379260a3acc089816905720cac2ee42b99d66044c2f7828906f2177c1de92b522e60d3c110817502da0ae495188bd8812223e70493648f7b03245b645df865e3aca29cc4e5162913e68b988f4896f387425b8dfd01ca38fa25bce1d01be036c6f843f7865e42bc89e85f500d2168439942b986f22f74857913d0bea13e2089ceb30f9a12dc29c829906561a8406a87bd016635fc08c8d3101a6044c15c80ab21d61ccc05b83f70bbe3e4c26947bd9d6612dc29c87cd01aa1a841a085590f7a11d424380d31fc63b8c45e862b01b6223a25bc6a1096e02cc7598379065e3bf41de46a1850a3aca25bceb306f24c1475987cd0ab211d424380d501a640c43508ee2826706ec09984b69173144499d83608d4318ac35080c91171023601280ad01191a865908b1f16162c6c3508b10917b11d445a826722c23f8445cc61516f122d65b986951739223e5908b1f111e1c8c58948b1a1fe02da457c0c916e9224e143931e854f0a4408482a6884315ac2b482870fea1082154c2a9112522b65a680c9161d22ae2078041082d22a62aa9284914b13fc68748a3850e4ad2450c0d51a61)) (q (ReplayFast.packedGroup 6 0x28e75985831142028c75b837b260a03b427482c48147160c3de80a302fe11aa051c4dd0146148226ec4dd0f7b1f34290c4df002d1376076843709ba13a4582852116e913765248b9924f221143ed83b116e503b61ce8eb706f620bc2c188a101d90d7e2ac8a3881db3adc07688a906bd03b62ac80ed08d713a459840ed9d6e1374890926d0c1e217421b870306de13a458e8b75168a2c1423580ec8e871ef458f44dd81a619ec28e8743115e23842408ee308d613745e948e189ba0672457c51d090213744578ee308d62dd23dec0c916ed1d0e26e8a4a831717bc240859307ba060c207806b015243d40c592f68c531d0c55840ed85220e4c07642398f7a2c52109c6290472084c37e47e580ce04da076c0c903ee097c07687e491bf09f485341118616044216dc2db182a1acc60045e596b20c5c5cf45db8bca176c58d467396362c7c5098b108c1b1c9430642db89720b6a008d325002105fe151817e81ff03fc33948db8496236a312c62502491e3e29d878e85d30bac17447e3870a1cf2280c501217d16d60ae87e2855f153c2da4035806a0aba46cc34723d1176e2f285da85430a8436b418d831a2c82289c51316d923467ab84bd2035233e0b8861d0c2629c2466c6130ca1179e2b485e6917f47143d08b74803b0dcc00e48b9817a4d4452447958f2a2d9215ec7f7057a2be2162cb75173e2c142908b98844b0b14112437186e24b2c9284899892222622acc55903020a8c1e2817e8fab3d6425e901c8f2713fc91c42039fc63dec764411984060952002c1190009178e2f185ed016d0f9e6f483e7022e00921e2c37707891dc610091f287cf12341f3417f89be05fa17fc2ff08ba070416446879e860eec7a541f38bea07ca0bfc17f0f2506365ce8b09031a2de22f2c5e50c3a185c5ce45e58bca2de20bfceb30ee205fc2ac817d0f9a0d0427287d48c4713945c2417f9d6e05fc5df811d1bd1179630a8b728b03431c343429985321b0c31185810c3e044c05b85e50df522c65bb88d114991f5652187d5170911a643a8a4908d229023b8cb0b10fe14743b88b1f11622adc2728b151113137c4448b16916322c41a085389163137c58b48a189be13d2449c37706524b3243fc4e91639213e2ba92e68ce719cc15045c18b8207a22bec4810af91f1e70482aa8bcf179c797460d85b618323cec3f90dfd1d0e3598a8a8d7f1abc35b8a868d431a8461845f78d7e45221e0c5f707810836148836b0f6a08343cf9338841b1c0c3d987b50f4e418c106433d8a520cf2395cda9210913c603a8136874f3cc47b686a885630ac40a781511c090ac6787814d1c4508d62e180b6801b003435541218012048210ac84f0e55082e1b8926e82cf12343a14031891a00c20b1c38d06ca0e9c3da815702120a443cf876702ce058c15882b509e2085410582348a830c3c3ce40458712150493080448f3b0e44758477b88ca48d238ec6051cfd0a26186879c848f0a2408a81fb06f2423c22d8ba7048d13ee29784b0879b0dd43e34169833241f40b4877b07990ece2429308870f0de427d401183f60a241bc8709002249cc1c3871d2436141443f9329048e0eca050c52b0c12028464291a3127d161e091858691173fcc733842d1ffd221e0ad83850d99007e361801e855f165c15748779b424aa409b486b90d62b4c0868adc90d704240858bf090b704bc59c483397b2005a402c31506c60e9a3c6c3790f191ff60978b368f230d1c1de47878d321c02052c26504c62ab2040c0a501011b7618f924685c704bc35982e28d730c7423d46598f222b540868ae6804315cc010451d8a3a3ada013c37b004d151e0978a3a8a3b05fc1afc4df0cf50cd62508a3885b7303c3578bfe85af04bc52b86af169106960de835f05b505fe2ac818102fe0b5c3e681a516d505fe16b80a30a3a0cd40d2854916ca2be451f88e902fe2da228ec559066a0e6c28e82d7834a0b5a231c60904d60d9436e833b08c5147635c882e834b15640d2818088e32c0c3058b9a834b151c238851d0ab21f3432c8787013e069421b4787814614743e692de8a8f14742ac854703011966008817c8bd31f340c04577836a3104129820323fe1b54316451d8a3a3adc19a8559030215b61bd93048a3b14742b6855903023adc3fc90630022028c2bb45799452028451a456d8ada417423885788adb14742b6855b09d211c455045798ab615243b4432187222e820ddc00103750b6e19082da8aef10dc40292de84c331a40f6418d8c2e09840c64463990a02849654335866a118c588446f87763b52231c33508c611bc2ac848701a62d742f48a3e88c70cd475984630146034c5ae8a3f15f22dac064825f08d6155488686591d91118e19a8b5d0d2a28fa19ac33508e2118c52041a58a3a06922a3c7cd10b910de2748b9e866b028c2e3851d1d6615dc19a85470f9a15e45f38787086e2eaa2bcc5c7014615dc19a85790ff2418c6ad8af08a8f171c0518577066a2bc42748be3216e2f4a19aca7514a20cd42a38a6c8aef216c2e385771d661f3441980a30ffa2e8c85b8b0890b7171c2bb8eb30f9a20cc34a80a30ff920ce52780a30a3a15241cb8cad0c3a296c19a8aa28fef027c55a45779d661bd42a3856d0fee417c3ee91410aee21742aa910d0192222a2bbc577149d1ff657d927716ed1e565cd88051605) (ReplayFast.packedGroup 6 0x22d48a344358836119c21a46ef987e486460546dd825e2cea36bc4e50dad18f67f2863d1fcd1afe1bd83ce8d2f10b48c186958f8a11f2346c68d029a050c6f3468d9c82051c6f245b38b664792007c00f1de2052478546839c5618ec716467f86520b22337cf4302863c322a2c6a5024a20643f78f2481e309bc07843ab86ca15141d54595863e1652330cf47028e38821adc35b16c902be95680ae84631f2c11846458cce1d1a29ec53d1fe918de42d8b608c4718144d9862e8c1b2f4c3098be486b70d6c5e68617183d0d6e30a8613179507f61ad81fc83ff154c1a781fb03fe21bc87745cf86361abc2c1c39126c515f62468495024d149e34c93528a2f3fb48cd8fe88a0b0cb437f42db8c1a0b6c608443784fe0a2c21b80c50b9d11c62ed8e80886f31c421b827f163d10de13f8285086e2bc2225ce45029e398a21bc27f086e05e42258a3681ef03dc17d444b8fe62ada21bc27f05162c6a185c30b02a2053c6ff430b9c1e05347794261886e0c2a126c69715f2181c5b4410588e22d92037c87918e215f429386090b0501960af815d04fe1e64012806f00ca188c98881051ba6056c28283c524e605f412683b310f1093698885170a0a0934225840704c1188e0af815d0f3200940ad80130c4605f2314c12f1685188e28685051165180e30285f886db0db42ef86450c9a40da022c0450ea517960228c228bc7011465545cf808a29ba2e3c045163111e602284788b070114555457d808a2a5a23ec04508f913ae02284ea8aef011456d456d808a2df22adc04516c515660228b408a9301145c94539808a291a293c04514bd147e0228b008a3b0114576451b808a2b5a27ac04515d511de022847688b7011456f4363808a2dc218bc04517290ba60228b96847f0dd41b78a2c831b01946cb413184f204c4847838506f205ea098c4210106116c0ad838502621fd40c6413188b608fc09883270842451c036806502da1f1a11fc39f070a07ec0ad8727266e1fd411f413188423e240da839f0dba09e422d84d50262005c99b860f05d20c5c27a8363062a1c5c5b58ba326662e7227acb5b266e183c2f28b5516ae2d2c98e90970ffd0c5e5918b3507222cbc599867516490ba651e8a3914960c5c527413188b60e140fd815b033610840418279266e21a48bf813100ca428410e82e903ba1f1a174c071116a0ba4269445b88b61082279c6d3115d13a61ee8de901ea436491e87ac89cb1c3438780b688d711ac26fc3a321dd11ae330928288d301145964309966e2d345ad8b55072a45320f5c1eb16b1043e0878b8483630e3418481b0886f10dc594867f166510de3408682876318245a543a99c363f2c0738e56872f0384761435f91a6038c0758df884370e1430180ad04350c2e3d88b9e814b029453a42d3808a2c645b18b970dd62dc2062c04501890976292932c841b09e498141eb96962d3485b8af6837701145808b63216e2dc20d8c36f075222ec279820c809f0114027417f861a19ba099c6bf0c51028e30a8eea808b3adc02285590146097428e84e903162cc2051c17f008a156409980a30a922cbc47488a115e505fe12e80450ab22ccc02285591d662f642354133808a0d7a087cb7f259e2db2022c17f1d660e6c1bd8045105e1474087867b03d606c4099836f09d22d145258b7506160a441d887f90f3e06ea087c1b1014613a4759817f008a0dec1cd810f105e2d120f5c4e909ca3acc0bf804506f60e6c4178b8083633acc013804482673acc0bf80450b060dec1cd882f086d011605185490a3a07ac022851f09ca0dbc26f867b09ea04cc43a855b0ff2418c38a8677136904ce31b88e915f90116759825d09d201140d88b98808b097428e8eb309be19ec27a80a3008a0b4c5ec8b07168e2ddc1b5830b052204cc3d042d389d214745a28b0506160a4445f836b026721240dd404584ba147475984df0cf605fc022832502650116759851d09be19ec24684f509d215640bf8b9f136a0114346827f064606d497f85e303d2107c20688c283632f645cd4133826606c212eceb302fe15b45df41eb8146152426f84f503d628d4524846926e907ae759825d03d6217212eceb30a3a13949928aa883d72f6452641bb9bd20b4c4da40a39d660dec0bf930501461da20d8c0a304fe15dc87191470a4d06360fd839f0e4e07ac13e81fb073e237c0dd821c82ff05fc2e38b1f0a3a139458a818d11122ada0c6c17f09d22c742728b150a3a062c0c6417f9d6e06340d8817f0d2a147437784e903162dd20bfc1b1031a028c0bf8b350a3a171c5d1851f09ca0dbc5c28b7907621fe4831857c836306340518a4f02fe28e428e84e51486137c27a8a351482450412e884d147a418c2c18a4d0a3e1efc0c58a4a831b028c1cb8731072e137c27a818d0a92146c0d88af111d22c7a0d8c0a30362147c458451b8a3614e47598bd910fd14e628d818d072e1a547598bd90de9063626f84f5014614e40c68ba28a73028c28d8eb317b21da228dc3970b9e146c29c45cf8146188a28dc1b10d2a146c5b64397814641745248a37149e326442a874f109a418c1cb84df09ea28d42e788b909ca293451e8a4317b22172457c86909a122a61c287db815a423a3deca13168d1d0e5448a13150508e611c8a428a431d0c52644dd84d209bc58142c5915a28f2076c7fd0d25))) (q (q (ReplayFast.packedGroup 6 0x3f8c0bd82790d462bf43038b8281df290c0538b7f16da11b42b6823908fe3b8a053c56d014e2e1410087b90ebe03bc2dc8b5e8403290c2b680a7170a166458a8263188903be2b680a7170a16645218b1504c615b45b6823901a6119c077849f15f9029e1d2817b04d20a040538b5f24b62e0c1b48019188a1ecc82f8c4f16f60c6c5b687451ede153c3078b3d249a0e7c0da92950b961ab48698355040221a41824269a4b62e0c19f8a428033290c134826300322bf458a84e31581029e521856d084e029c134826315fa2c54921813117062cf41b4831116d9029e52183910636215c5608427188a1ed4831845f17060eac29487bf15fa22ec5948677234a344c05391b488bf290c1c8831b10ae496c5604019948615b4137826904c62dfc57e8b15003216645c2433f962a04645b6427d8eb615b20cfc84d240505a60bc8ac0825b006457e851316fd00662b6924317060e44282812d16be09f412d8b830722006442386350cee067c42b8a4280331d3c3b7801917660c1c0478168825b09f412d856f17060e4419f884d10aa1d3c693801916520c1c096433f8ada120c5b6854f0e5a183c30d427d8ade2e0c2968369072215b4521833f1f0e2f0c1d68afd16be1ecc3da848320be1d9c5d98b6d011e45042a78b150e5a09f422f860f1b1a09822b7cb7f170613de27b826f148514163fd8b2889ef0da482b8b6c89e7119446642358cd208d21aec3650d210b862d682e086230c447b541fd86ba07f2276c55509e5110e24085e6879b0ca42e743a786ee19fa1cbc05b0b650db614393468533495c39342218a5a0f320b1c38511b504861878162802b005409041a387921aaa057c8330d25007e11080af24b6007a057c5e9044214d40a5401f8bd24a2c00f81a30d8617d437d80af074d08863e6817a815f17a494483512516007c2aa86c3044214bc1f4848d1eda02ba0ecc73f0cc1068e36181a30bea206a0d1d28906860d3414c928b0f9a1b0c0ec832d0a0a0b240d181df0102110a0ecc32d0a0a07641644191a17e064438d435f8d2649cc00b40c5818a14e20bfc21509da13dc38a817f10750afe25e84bb1e810aae79e84bf1fb1079e0fd837907360d820b8c171149104162ff8518806300c43ce81050e0100c603380f5026a39941939312801b03d42fa800d065e05e497587870c6500360068031020b105420b847f159500c607a83f900ea1bfc1928134801b1c04192832b02f20494006852f0061020e1268104809b168c026808307f614e48a980770ac107061b685df0c7a177c32086471fd501de2e6807703cd061e1af88d3072e386a041c3fb03860ffc0e081c7030e020c1558f8906be0afc22142ab8106061c04783fb03860ffc0e086610ade0aac70d456f81d6051c79d4083830e0fec0e183ff0382071c041873f029e054415f8e028107061c1fd81c307fe07040e38083029e05240a887a7057e1db4185c0e31be90afe0b691a1057e0f7466b80ba8107020c0c3c3fb03860ffc0e08293075215bc39f876d01d203ac1ff83fb038607041d4830b0206061c149456fa3fa20da1d4c56f07510c2e221830b0adf1ca461a430b861603ac07291108617053c70180e91bc9061e0a481868107070c1ff808302920c2a155c3fb0386168c1ff81c106be37ac3d683dd1f120aac3d4856e8f5b45fc7c482aa830f0ffc03b87ad1bca061c6f347ad81063e246ff40838106168c8da856f07ba1ea60cc8ccc8f4f380470180e31be505c646781710c2e29da0cec19d14951a8630a8ae48c1b183430a86a08edb0544460473f82a21cfa21cc52b054d0596295843902c91cfe0a48e108e5704cc522472981d6039472f469184d21a42382c73f14251b967cf873a872b02243d44215872a0852165c70103b20b2a2e7c285033237da2ced329267d15e690b86a323a114fe27086928a2b0c7c2ce45038906228a27fcf251e4e1b9478e44d7a52e05ea264c4ff26b50d5e2a8876c857b0af42bc8a3e8697386425f8e0a861b1c44638873085db14cc94942d1a4b605ea122ce39097a38ca0f2c1e5252507463958d6882ef035c5244119911a4502039c54d0b9d01be0e78f6703a20bb4039830d0392070c20b84190992131403783590e12140c1a5851509ca0f7c1f0859f0cfa436409a910905a2368414990e109ae206452e8a6314a61a14670406f82ee07440e784171ece132475c81d1039e105c7b382ed00e604d488490d921b645ec0bb83570992106418681c30392437429f8293023205ec61e8329065e0edc1b085610f3620ac1228533210a206433187ef00de3c7a08cc01b0a6a4d543a68343023114fe4648da102e64aba21ec64d20710eae1c883aa82ef0bb40e881cf082e0d5c7b384c509921064382843d05da01cc86c817d0a7e05dc1db818086af45ec1ab470583a2073c20b82ed00e60c340e4870521b9046621285fb02311c16176807321b604d48848181076e30f41b0853903f63684149430d839e3d9c0e8904a85c31d5c3e741f59fa23ffc326900082ff1ac41ca8705061a0a4482f87a302fe1e9c39482e10b8e10dc0fa927a8d730ddc35c479980e2392a311c52d0c451da62bb84f50d6214723a9c5c701920d8a3a3c51f04be171a185cf890615022e04583608e634a4c18b4727809e14e2153d0b1054d1c5e04f855a8d7f0cbc35f817c8deb) (ReplayFast.packedGroup 6 0x2f64153810302120b3451c400f801e28ea105c4db0031042e29c8a3f019a29240858161103231c4153410b819a292451f82990032042c15340cd843e14e2007ca3f0a560334105800f149e0b8c195869925910b8e29c8a3919221d943d18339148a154444e420b8a72003c5ec8a49019a0b5451f820b06561a6438086fd0b7a0b8c08182a685c714bc293848f188d082e51c8109054d003e105800e854f180c526420b8a72082c10fc28b0f09082e10583c5146e0cac24d8161147e292415382850332161c10f42a785ca28d2105c20b14720a9c3428a4c854f10e451f420b8a7228fc29583d70cee0a9c51c40cd947e14ac0668a39054e19dc46e40cd8a721c8451f82e3149a0e743aa828b1492033462b876b0f16128c21b820b14690b8e195869922790b7e7a884bf20450b4e2f8828105bd0b062248793088e4a6c20f82c1107d091e12388c6857f136c2708aa6856b129c24c410581160412159d2cf0c264262155c2bf05550a462c5877921d243b4406912b08e61752147c013265204da144ce470292398a117c5d923b5043608683ce843b08bc5478a7304ca292210ac6ff09961f1a028c05100f5079e5d1924f173d074e232893f086619520ddcaf707622d52045c08b0a3106462ba8569032105a60b48564832700446c6417f8a921564393846905d21cc40b1c6b10d020dbc0bf40a988fe0f740c1840f083201ac03f80a9004a43d40448770827f09b468b41158c9610f2086c343238103067a184bd1fb500462428481037617cc086848509020a1c08a830506f2064c1cd8011070e4c642e981310e620854060862103a619f43fa92af035a486c0b1820103ce076c2a488e311ae19b43388e1f1e8604fc27f4215a1aa1da422d857709ea147428d86810a9e0dbc10a4193890a043429c828702eb1d4c8b7412d8b1600cc1ed410d890a05f408683c7060904362428559090a1c9c2348193090a1cc4240853908c20874086855b0a3e106c38b86f0821b1214240810d02ea0c140c9837b0a72096c06080d30ea60a3c1ce926d0512171c2f2813902590a3e242853902ea0434060848105a50a26398825b105e171c2a4855b0a520a2417492b724da1cd42f2813905de3aa2060c37b01821f8c1e7421d890a0d8a0c9c193090a1c9c23441938cee0c1424287310d0223742a44175890a05f2086c485060a0a3c18984810a72224c307862708d20e7430f825b01a61d4c18885c706c6156c3a385490e6215641bc817d0f1a1a04388836f03264b742a1854b0e6e005c0ba836d04021e3c1e98019021a3a5a0c9c29106321f7c3f0879f0f4a0ad415982e3021a064c00b8019043a155429d848d03f90c4e12d920d02f90c4612d830b89aa05f2147c485090214e41698305090a120435f817d0e4e0e6c12d837b077a0c1c92d853911aa15240dd867d03f6079c10e828f032611a42ad83170a520dbc42041bb8a7206ec3984305890a060213ec0fd247909a6297834526a5097e12f80e304c3234425f84bb1e9d097e12f84bf09763a8212fcedd097a3aaa121c30b1c2108e676c84bd1d4508be4368bc904ce304a116c52f091a489c1ca851882d31bbc0b486af181908ae264883e840305b42ce41f78b4e0dfa0d5d13508f105a635986ee825b04b40b4822f04563cda0b4ce9d045a3a9a096cf351e7e08cc74f4121870612f429e410f890a1f22077c7c715961062053c12f0dba032458640a387761f1a00cc56d00322d3c0538b8302f22b040518afd050a003c5c092f516520ca40cc920a819b029c5c1856d00322d3c0bc8ac101462bf4142800f1702290c97a8b29065214541ea8b3d162a0c4c1338fd08147029c5c180a303ee290c12f8019169e15b40bc8ac10a5a026c1b8860716fe0a2c1d940a780322d3c638856c814700645a7856d014e00645a78b15001e290c2b6871102f20f1456082612151003e00c8b4f148615b419780a3170a05e440a84a315fa0b3c0668b15086e16641e28b7f024a09b400740cd80322d3c2b680a3170a05e456087211706290c2518afd0aa606ac59e91150c1e089c12f83930472370a051c019169e15b405180a798e22e0a051c019169e15b40b480a716fe1c9400c8b4f065e290c3f98afd118e2c5406a80d30472028a053c56d090a00645a7828b256900662b680a7170203bc5bf81e50be22e0c0878b5f090600640668b7b02422e141c88c630a9a1ecc82f872d0c1e196a090c56d021e1d6c5af410f83ca2e0c521810f10a22bf2087c0ef16fe0a1c0538b8103ca2e0c1b485f1256a1974230860f16da106c0878b8507221d14908831504724c64594410f81de2dfc0538b81148615b42cc86c5003e2c540698239167a04e45bd8263025e3a7a077c56d01de04845af810f0c1214cc9228afc8243290c1378639014e2e042b6820105324d3c92d8b2915fa2b040968121170a1b1459e4201970613dc13e8b8481df0e9407782d1021f2d7c5218b830cea21441c6838f15fa2cf40988b1481df15b4521826f0eb62e141c8882716d9029e521831b014e2dfc13783af0f66417c0878a43014e2dfc137831b075e1ed4831876701de2d7c8ac8a131582496c5c140ef8ada154c52180a716fe09bc0778b6d01a611b4940824308fe3f8a077c56d0aa6290c0538b7f04de0c6c1d787b90e960e945b6846d01de4a04307865108fe)) (q (ReplayFast.packedGroup 6 0x9a110d353004d086e8ca8026842b4e0c01341fba6aa009a0f9d199004d07c68ba802683bf1c8401341c7a22a009a0dcc551004d06b629780268337154c013418788fe009a0bec561004d05ae2af802682d3157401341338a6a009a093c531004d045628b81150d9e40aa090c79b004d040622785b102ad03fe4b98026811b2c243f98ba280df093c12a90a10b2101360138c4b09064412000c027000206dc0da806f011a03fc2cc838502024af409090d9092606e49838279033620fc099821b024e01342224133804e00040da806f011a03fc2cc838502024af4386857b0aa2138c29a85b48243009c386857b0aa2138c1c2853526aa16d405641018be21af408040ff804e02342a8806f000206dc0da819b070a03fc9aa80ad092a009c13c867d114e121468d40ff804e154486c8220811b009c0378599000206e413c81b5018a0e1407f808d0f76071c0e181c502721a4c8fb8585026600440c3408d811a0002080c7f5035903fe0138599037206d41c281fb02b61b6c370870d0ce20d841258610811b03141c2816b036a04e41c2873d016501be0138001036a01bc09c80ff037202340db80c5070a098c05687f508d6465c54e40b3a32e1f1a037c279070a423c0cd8001036e04840be816904f206d41c281fb016601bc21d92af038620a41a6810121b2223a0bec2790cf905a60138551070a14d40ad85190e9a15f4056935482430e140b540ff800206dc13c81b503360e1407f8169024205ae0e292ae82d3009c2a8853502b635fc33e90d90afa4a6c28c4121811a03fc03780010bea04840b483851056070c37f4169804e17d420a8551000206dc0da8385015a125426890d90e7a0852090c027070a0fec1f481f080df009c0468279000203141c285f52166105c026882b03e6465c0f8806f02d503fe01380ff000206d404684df037217d48fb40ff8fc60002046c001037206dc13c81b5033603141c281fb02b61614198817d01fe0484287851106c20924046849501fa125c37081688243009c000817d036a031413c81b702424af438686db0aa215ec29a81df099e436409a8d7f0b69077e013817d000206d436d8551018a0cc429a84cb0ac206ae201820c8243009c1988585024204e486c8551099a06ac201888e83571b0401341218356009a07fc02702fa00040da80c5066216140dc81b704f20e140fd834d06b203fc17981df05724494312864f22be04820efc02704f20e149aa80ad053e1b640d5c1690aa213420b4c69302d204ca0bec027000206d41c2815b0d9a03fc0be93552506009c2a9870b114d05f61c283a30e1600040db827903f60ae43ed400182fa0314000833103be223c013817d018a000419881df035617b40cd88590486100410684070272456c2a8857d099a45a42224243804e05f406280010662077c29a820d0ac2154409c420d902e05449b641ed969618145aa407181ae2d72000c00103be0832000c1df02fa031413c824700e217d40f680010272067e0bf91dd1c2d05fe0a681471df100060138001070a14d42ae935502fe4e0c1fd90670dee0fa20bfc415031a0fd4129883d015901c685980271afe0e149aa827903f614d40f885f5082e4ad4264879b09621a4c09c817f0dee4cbc91f834d04fa48c40cf80ad00e20604121427d8a8e2924325864d1eb5098e13c8385211d06360c69146848f031413c8385232e423a110c57d09a107c67d092ae83bf09e406281f102fa0e140fd8247211e4abc4db81db03be093c1d1822104a301ac725422184421bfc8b991a6848f0e1412989b7211d08862c2812083e3009c0be81f10a6a1544110803d0afa133c2018560844309e4013838526aa26dc0be81f103f6093c1a6807d020107c6013838503f604e413e923d04f2154407a910926aa094c1278353114d05a636d813902d23d247e787fd04de18a20b4c13905b605a416b826f1e75048634981390db60482099c1330a8e3d220d5c27903e105f6013817d070a14d485f4185a486009a0c0c4bf0286381a0bfc2510f32093a0bec385026209e4059908e82f31aec0134175804e154411641639e9612f47fb40c582f2009e0138538809f06142cb86451f1d009e0be8027018a058c008804e82c7058c0bf8180809f0604062828b009e189c30d416383021afc027c181018a013c1458174809f013c3a34027818a009c0c0404f818a0604145830b009d058600892b4809f0314027818102fa0a2c1bc882f069e34542f881610cc9013e062847503020314027838702c2034c3a983631362156a027c559009e11a42a482e90e62058c0c04187830e1bd41d4419f80f24cbc075923e82c30044243415783560fba02dc05b233904a6145817a8217125441f40a5814a098c1378be0819b057c0ae8024819718340944095812a14e400780cb019a28ec27380190a5e1234110819f1481033651d8a450e4a1b6c395812f02723d92065c00f1495025604a8a49051611740078a4b147242244229051019a032c51b40cd8516117451c8a4b211220ec82f91411481032e0b08a3f0196182c1238a34819705842fc8c1902120cd204aca3f14820dd4685883b0fba417c381852b02ae106c23286130a9e188c84a82af228221f43d58457012a130402e80cb0eba0fc2007c10b019a292451f82a7001d0b2e19283770d320a54165845c854f) (ReplayFast.packedGroup 6 0x3d941fd8f4d030e00a46828d0722be070c26381c91e66042c7a1808901ca45ac756877300a1012602a809f1e72457c0c383fb00123d94261804902d605b4256812280ab05b42e884191eb205fc79c805505560f746158125219e3d7c725881b1eca191c32d86e7057230e202ac5ad1c2e45fc565820d1d5a3d8c07086ed0b1201542eb802d10163ccc2b981d50e0e3d0a0bfc16d00ee05f416b81ad0245027e70b85ad030e0fec7a6802f00563d8c024c20d05860802004c4011eba0fec7a6858b0806385c01781870b521b9c0cf80091c92175c40687c307b6126c170400988023d740b4840307f63d340cf85a90d5a385c017802b1ec6012479c915f106213441068009058615f2024ce17005e162c2d486e70bae20343e183d921d20154072809f041a3d0c43281d51e6500262008f5d07f63d342018e17030e08340bf8d051a0e002c004804300923924799810b06c20d3c7b24361898e433a085c011220e3d847af863b02150d3e2c5802f0b521b9c2eb880d0f8643a41ec916b100e3d0c04f81c900aa3ce21a5d045207e18ec82442e182da048a169c49105c50b3633481f2813704bc2a38af501362ae2164c69326ae005a155c18705550ae627084db186d0aae0938386855348fc99780e90d19097e06281250c660f1406842398176093415e8e468007066c0018dd3255908a62be82e480ab16b402a85d723aa01ea10fc57b268107461fd80fe834b17741c786a11599064e36e8b6e8317138400b4185830a139c270818b035a00620c5c011070e2dba0c2c04d16e9060614c812482c30d3c3c8414b861a0252094c185173d03be5b5809d159101ce52b8b8a809b01341e3814a80b70dd438c404d843e016c0268073064e4b22039c011053e05ec0c5805b00a60484057817b0a86016c2f781e500220c9c37f86650d5a1b2432f825b05020a1c6d48acb01a64a3409480ef07fe072c03941298d5a150c1fc81bf082e01ce02c807302c204a429081a524fe28f20b0c57f02530214094814f1d9a3af4767881f1d9504a67478e911d12207c74640859d2a053c7694073810a01cc5ac8b4d16962bdc2b88b0e810b183c154808517461cbc42a874f100a2cca042d27f0afe0214584860b16d50216768814f1d25013602d81e50bde0c9c98986ff0d924b24008817b21ca04a40ad817d08860b34169804d0a1613e4332865b232e05cc042829505920d840eb82f70f8d04a62f7801121ca0e1c0e84073818a28f202dc05b149e01cc062805b002204cc0be8a3d03ca0e1c00b8a4d06d2150c51d86b7061e160a039c12902c1016e02d828102c1016e00881610516016c1b1813880b7004411c80d3054e058400882390326079400b85ef0452097c12d828b065a016c03984bf034a3b92039ce131d4a03847a9405b83ca005c2f78011045208e40c9825f082e431c3a8859f0dc618e42b1880b0ae6016c2c986a90f5e196a02dcacb265e0604155834b1c2a37d42db805b00e615fa155c14d01c23a120c0c1470301097e00882b903ca0ffc07f80170272034c12f81e10555064e11485ef0022103c17085c505b2064a170c5ef0022103c20c806b0cca43341458362847317bc008823907660e1a11cd19100221ba2114c5ef03ca1b8c00886390dfe45cc35683c7070e005c8fb91910b76227c2e48665045204e4069825b03ae01640d28239079e0f4c25e8edb1d7e163417043d3897a3b2a1e7cea11d4e3a9440f8e9c834b069429043c78bde00441d9c133025219920d2c1a50afd0d765ae80c91621069693f88ac821f1394189407387620694039835d16ea47d45bb810f09b62dba1aec07308c22dd400c812109c22dba039c3b1043e01cc0bd41a5957e01ce039813308c20e1a039c0c5169a069433d8a4100e62ddc0c28afb16ea0c6c1ae407386d201cc5ba41a58cf615341d881e514822d745bb852910a22bec0d287b30f6a417c831924d23da1ab434441a586d20e4463180911a9a473c12d8b271626069459d431787560c5c51f43b187620eac5b983b1075611cc52043b196ca28fc2368b5c875711942338a48875314842bf927f05890e563148b888727003c514438f8c26185c56840cb833a032c7754387837205f21c1c02d08821dcc9b44095949e293404a8a2881bb10b406e436f86de2b6207cc48d01f10dc61c3837107050e1e1b89038870741043218fec86e30dc431d86491fdd0dc681d863f1fd10dbe0978ac286db19cc587436383720d5e872817c86ab09bc1328a36868b18ac52440dd81ba28fa19fcf1102863d2a19cce670de639ea19ac47d0f8a320a195cb4d08da2d5218cd2ad01550c5e2368b64862b30746178c2d25d22b8a189c12702be4232188cac716ce0fb45ba430b87222e6c44d8b76860b123417142f39faa10b472e42ef8722035c92a8aa2821710c45b240278216009a10fc21f004d0b4e169802685830b0401342e9a6ba009a115c22b004d02a60548026821f043c01342e5907e009a171c77d004d08b6116802684d309a4013407780ee009a006c00d004d00c6018802685b713ec01342d78cae009a166c503004d0ae62648026854f0d5c013429fa3be009a0ffc1ff004d09f61d980268297052c0134263a466009a12ac64f004d04ee09d802684a71074013424f90c2009a125c6c5004d092640a8026848f0fa40134243888a)))) (q (q (q (ReplayFast.packedGroup 6 0x3ffc2029001005e01240eb81cb1f223ee401c85ad0042082c33d8032804340047f9858b0052126c1ed865f0f82008480440338072162c1058125148a0a8c14881968057012420183ff080a00a416c81db0056404c01b8fe91f4e00ec8de8032807700a433d865f007900ce092849b0fe2082410790711cf500ae0ed81cf07fe100c16c80290286012401590111e363f047f18fa300be3cac24d849d09b640cc33d91b88057076c0e783ff08060b640248405007600ac0198fb502163952019c02900be01441798e5d006616b408a837e80a3042c22688671c7e1e64740403b80523f547dd8f970c9a017c2d6858d0baa202c2b98f9923b640543cc8ed68057076c0e783ff08060b640148143009200ac7848fb51eee05b4326803900763b04071833514922914213804d025e1384100831f150d00ee3cc803b1f86109c0fb402b83b60ffc20182d900fe0124014805f00563e1402c88670f323eaa015c5ad0052017c0a18039005601443378ff102da0b0c0929071093608243f84051807216b4326844d1e560dfc24d84db084e19ec8a581231d3101260148403080a0ffc09082ab070e04cc02880490dc60bb40a4814309ce1bb402e80550246222c90f8057076240ca02ecadd2192308202bc1e104f901468159013006e048c0a48e7b200210b40f08a3f01d23fa2024c40305561014014804920560ec40a4805120010126201838702660bb415382ab024212e41ff8405005205240a1804900ab0cfc78d81e104fa0ec2024c123009240447f983b100a3078433240498b1601242eb85630b5a18e41d88fff039e3f02024c80d10221f0c3f584eb093a01248198fff0dee487a024c3b123060134733921f1d0501168f39176807b12fc81f403782863c72017c02902920cfa016c4bd1dbd00a60148f59030e00260148f590012385c2048f4d008a3d742018f510b5600b477c91810f86203489180091c2e01147ae80291eb210247a6814f1e9646043e087cb08063d442d584e107e2018c0e78f38805b002470b803d005a3ccc0148f5908063d442048f4d008a3d7401786f309ce3d2c0e781e11e723d0c0318f2a805f00e42d5858b2246328c40682a30f8608a41ed849b09b619ec092402d808a3d740148f590012385c2018f510b5610247a6802d1ec6076c7a586f3029e3be416381c522463ce4100880d1016018c72487c30f9604b426d83f0805b002470b80451eba00a47ac84031ea216ac2048f4d0dda00b48f58ef8805b01147ae86ed00523d640048e1708063d442d584091e9a07140eb802b1e723d0c019803700a1002603c819f008a3d740148f5900f200247a88057082a00445658f6300923ccc016815123c20834406880b102643a42b98303100e01ec104802f1e861a1c0e4828d04ee3ce2024c0451eba00a47ac8079001210545658f631ea247840228f5d00523d6403c8009082a08547a88d051a0e202c2b981511e9607540e18f431e7205a44168775094a3d8442f8eac808b00a47ac840d008a078c10640459e86385c0148f5908023d4402b819f041a0774799802f07063d7a017c0df01ca0142014c029076217cc0178f51008a061422784511ec23ab4139827c805f3d74022802f1e9a0ffc70b80290c72067c56580491ec6392437680e70ac6203c3f4847d085e3d7a022c3b10053049c213802f1e9a118415580891eba00a40228e1707fe3d442d580551d5a41844db91ee80ab017403b404585ae02247ae8509024e118403c8417089201e4024814d1df100a67ae8461013e3d840148e1700aa105a014c02f1e9a0ffc7a880b51d5a114402e8029008902d613989b71e8603a4724409f9eba02d4756809f1e8603ac0748e17136e392205ac641005e3d3407084531c2e11dc1ff87e704623d4204fcf5d0c8200bc7a680d3047a3ce404f8e1707fe3d4422780630089027e7ae846100f2039c0a684171c92012477c4089805e3d34213840b07fa385c7a8805701123d84080844f0b6203ac07080e707de3d0c7568e490fa61b7c06987831e72089c63d4089805e3d342058e17011203ac0708f4304e63ab2044c02f1e9a0b5c0cd82ab07fa3d44093835f09763d941ee80890bea3ca2044c04d057d00be01783d108c2086a017c3b10be63d7404f80891d5a03740178e4881133d7404f808908c205fc7a181cb1e7216b41e883b1258618e474d8e48805f00a4017404380864b1c05a409f82ae027c017415788c20f44223409f80523d7203bc45102ad00be03b809f00ee00bc21383351e6629240eb911c805f3d7470b8089005e109c34a912a80ef11847ae83d1050e109c15580771c2e104c01780e11d5a1e640fb8f6080ef118414382ab1eba162c1e882d7081e197c6b4807704a23d942d2818d1e723d843738ead0eae0e5a143c0891eba05fc7a181e11e961bcc0a78ef902da45fc1008123017609e4756871f0f0e0a1c5ef80c9062905fe7ae83d108c2096c326810b1c9205ac071818d1d5905ae3328a488217193407486968113385c0448e49013e0384756917f033d027e51f842b1ebd0226073883880ab03843cc8eac80a339248bf8eac8053191c7af40099c2e053477c8e1700123d941fd8f4d030e012472480291a0a341c106816902d6014479c85ad00563d8c3348055098e0ad428c4055821602247af8ead0862036451f40518012) (ReplayFast.packedGroup 6 0x18cc0688005001a025416b804d018a012400b90cf0102091404d8028810303141c98345014e08e2024c049006d003e00786cb215d003e00282d7010201340074081818a4c3c05d400fa61e003c0628081012a0af40418288812b03145ec8180810300bc007c09f000a02cc16b804d035e025412587e50812103498790af015e44f40ae80fd05360be4171808103ae0e9c007870905da0df428084a8801f0354062828f035e005c00780bf10d60d6c790400f81aa03145248171001d02fe06a87f708e102ce00282d7053e027c03390af0bea44f486788c4815f09fc0da810c813f223c04ac3c9018a068c16580be81034c3c22e92fe801f082c00284b9053e0cbc040802f000a0a7c19784b90102003c106808d0052025404f839905962f7497581cb01ed027e0538eea812b0ee42068370811b4c1413f88d8801f2f640074081835a04e416581a305621f9420484ae80573c840a79004801f00140e382d70129001604f8081005600140dc800f002e0df4522808d033641ac21b827f019218740699228813f003c0dc8b6e810306e40078b6f010206e4007867b002e02cc14c80af024a196409c802b148a0dbc574846d02d23bd2040c1b9001e005c0598299015e0b2433b8b7b1656044459f400f801e00ae002828b04f9003e0028507005605a406280811452003c26d801917b223dc1ee86791499020601584e1149500ae0b48081013e00ac0dc8005027200341928740816b11740e58880813f0ec410585090275020604084e116e9020604084e11731020600280c5011a11b430981b90336020481a81b90d5e1adc5a28ac7013e2cc408484bf016a0f243558f17097631d478940b583723d541308ef5002a392a059c005037200ca046c1b903362e3c0cd84e1011a01345d0408d811a066c5ce408d8336293c0cd8b7908da18e40dc8005016a089c06e8033011a10dc0028639016a0e6c05940b58336034c06a85db119602d206ec169000a0cbc06e81b903362e3c06285f50cbe082c1e8819b159200143c383dd17b22cd45b580ef1746042420d860502c903768578004816b05a4770408d800a066c1bc837b06fa023456440b386460ef4002409f800a06e42f0829506ee0c7417f4057897a4082002c00503721a4c0cd805709c22e82040cf292061015e02b81b90a7d015e0028a4b16ea2d5c0bd805717324cc41b48059a4b62e7a02bc00516ae292c5ba82d1173e046458e828104f900ae02c8800800b06e4059808b000a00ac04f80b3010205a448d80568167027c00281b901660ffc201865f0dfd02ce04f802b000a1e7438087c7095605a420c409f805600140dc850909fa141c2df840507fa43340268401095a01d437c80b303b243d41d84081804206e4045402b8372082c349400582d200140dc86930bea00aa022c029097a0b7a002c17b02d2027c0dc85f50792103c0228005210901160dc85f502720c9c3804005837202d404f85f5081e0f7c3f280fb003604e402681af064e06e474380670dfe45cc17b86c9031e001492d86a8800b35fc286850b070211ec00286d703ae17f404081c1068a011476140b5813e06e409c83c9016a03742fa841681bb061c20390850df60bc438040b582d2104204fd297037204e41e4850d0a0e013404f8e870fca17d41938d8f05c6006c07d83b108120f8437f82f7031e02d41c28083205d02d60fd90ff0171027e0dc81390bee4a5c2838c4909fa027c2588169082e166c447409f837204e419385f50061022e19381388057105c01587d48113057c045407b82f6067c08e8331041901ce5b3838507022be411b8b24806700cc03d84e100e501ee09c802880bf04e402f8a4480ef0e7c17e825906b201ae871851880c72e7c4288b6680bf151c014405d802e03b42a386370c5204bc4488675168d015e02683b1100201341d88057065e1a4c02cc0210fa9015e026805705560ec202bc22b0042200202ac353110501461a88349077901160a78e8a807b01fc03e8024807702ec30081b9008641d4246817907ce0f941f9810e80732d0c1258b9c806f03e4172402b8052052401480210456103c01580370072008401d8163005e1a4c16484ab04bd00ee0108029039e00ec06084bd025e13843268fbd0bb245da01dc029028619ec34982c9065e0ca419182cd00e61b9c88492eb1e4d00de80f84bd0cf60b240a48037200212ac8dc4039804200a40f081490456058c01d402b80520084115803900a200f401588ab00ae01541dd8693097a3ef42d6812f09c2075402c858d0089015e0a4802880ab08ac0148ff702c6114433d8693059200bc1da880905f6064a028c02d0d2605242374039804208ac01e802b005200e476f8ec91d8201842d5864d040e1e043e987d11dde1e0c40987cf18f645dc8f08ed5027a0b549158eec80730084115803d005600e4060864d0bc63ef42d691db045e15cc379880b1fee17540ed858d00b100e6010822b00723f6c0718a44807300841158451007100f60108029203e12f401dc69300670c3400b402b804208ac014802b1dce407c25e8451030a309c0e581148057072c0148021045600cc0158203018200e60c28115184d00ce0a481cf1da900ae32680e302d500860158049080601ac1ff84050052052401081f50cbe392c8af83010cc60e52010c3ff005600a40a48ff30806)) (q (ReplayFast.packedGroup 6 0xd60088209044e00d4000806f173a007c03bc139072a00a2037c01116860a645cd88850f6a418c3eb87b30fba417c3a783690e060e3403488ff074a46cc401854f18a61ab42d786b50c321a4c1a080190a4a1dfc8f6858f0782159c20d83ab00de11641f580ff09a6122441b8cbd0a4501be02480c30312056402480c3018e08140498099086900760088b98801b004400e806f001a2e62037c17b002200740628b54809b123403b403582b6013200ec06f018a2d5c041801d012e00d40484097a4b6013e0f58048806b031404180010532017a00ec06f018a2d5c04f81b30022012403780c516ae020c5ad8b4d0c260cac04f925b15ee2d64136860706e61d2400e8309074204fc277852506762084411882503f2417c3ee878920c61d8c84a82af106a085c38986ad0cce025c06c804f006a35544eb409f818a020c048c01100922d6c587861501a622b4914408d847606bc4eb40838496007c09c80ed005101be0bd8049001a2b1c0378b050fe60c345cf406f861a01240068b7508da2e7c188808300de034c0ce81871dc5020e008800d010601240068ba1173e0c441bc8b75158e09ec84e884d0f422d142508b312636023400c408381a60354065406f918e02c400888c703fe0de4124870b00ca1b348b28671055601ba01bc01116862cec5a48b39006e2d1a02fc011169a2d645ad8b55006e2d2a02dc011010500de02486130a9e106c01b81a6809b06f40004049809228f405380c5009a1c940a540538e3e0202026ca4f0022013402980c503be029c02d8a3510f202ec0538a3f24ea28ba02dc00500220134029910d0c1e03140ef839d014e28fc524837907622a8c51783750c5e4294422825b20a20ef4978832914f50136008805300be0014008809100a6443430780c50492077c053804d147e292404f8677043e19a45fc8759044e02845268a290c0a016a050c011014e28fc20d8317009229245408a2d0c0a08fc71a81070f2e09c47d4409f818a077c04f8103149a00440538a3f1492180c514409f8022029c51f8a49149a1814294823f1a16210c3ec877b07a212ca048c053018a077c02685450022014c02fc0c5014e28fc524805f146a0284514405f80a60ddc1ce805f050a0ef202fc32900a7012451e404d80920034548824b00bd01261d2804900a6135c026801880a7027c525404d9482014c1d2804d149e0044024809f14924b3c42a874f0122292c14c8a3880a7027c525801f09b62912024c3a50d1628a40248a4d0032027c52580111492029c51f8a13108e1d3c2948369074a473c1df8053014a092c0268091265a02cc52940a5802229240538a3f1426211c3a78369239e28ea029c0531475017e00f805e809302940248a4d0722004452480a7147e284c423874f06d2097406b91cf146a02bc1aa40a5813e2934052838d1476092c52540a58022027c1d280a7147e29241b48a13108e1d3c064824b04ba0eb451a80a5043903260088a49014e28fc50988470e9e0da412e83ad066e22141df8a5504b629e483f8a68809300440538a3f14922acc50988470e9e0124064826b04ca299453b813110a5032600880a702ee28fa04fc09f010102960538130813f029404f40bf800a0a7a052c005017e123405283f3099a1b5451d40a5874a05542bc80a5002202fc52480a706362a243a188430fb228fc29486050dc60e94542877b07a20c1412188952005029600280110af212340d69121014a14643878dd50c5a03446ed40a58022029c18d8a3f14920324052817101a24cdc51a826b05de0cf455940d18022029c1d88a3f1492181431f863b15460acc55940a58022029c18d8a49147e4104302887915462acc967874510aa0d9c3a780a5075d032600885fb0c5902fe2bc8011014e292451f8705149902960088385014a420400040b3945a000453340af814e04c451d403b82da00ea053c00505ad027e2708a44813b061c04e408189ce0062020c0411495004600280110be6020414583568007000c40e409d89d204e204dc127058102561768190811b061c29b4033801a00ca042c1ad02cd0206008866480df00340f94069830a2dca031c66b056901560d684ac80a31394150404d947a01261c88a4e8083018c5ab40378c2611cc302872301b6209c19990a4805b12dc1dd820c80570ba412380f50d5622dc975887a804305040e8400f8442090c1f183fb0d5600da006c32f000a00ac14f800f0042003409c4021800a00ac14f802103560ba2010c00505ae01040158bd9001e005c004c0d3001208340108547014e00b2020c0410056084c0e34041801e0104884883721a6001403288c70056003c85785f5227a09fc1e2866900aa4bfc11685ba8083001401581ad001e42bc89e827f011a19a42f58051046a45b48d3400d801a22f4182402b801e01342fa86ff22e601a4015839b04fe0f140b081cd09f20b3c41b856b00dd00ae0028069001e0b5c02680c5008223241c9835d00560c341a2871d0a4100ae002806900820b5c062839306ba17d437f804d059e0354024809d034a00aa020c0050bea1bfc03481bf00921c0416b804d001e03141fc887300820fe437182cf1192212c06a808502e206941ad809d1c7238c471e911b1c6d01a60178049800a17d437f870105ae003c06281251856048c16383c522aa01a40f7828500fe) (ReplayFast.packedGroup 6 0x340008059030e09348014059803e0004198802f00b209347fd4059813a26d405488b704a90036004801f06620124246831b009a015c08887b520c603e402c800d013a363c4da816d0135003609180d3022a3b340068fb680b3002400f83310636013408887b520c6061c09180d31f723b54006c5210466003202bc009009213841e1867a809b0134345925b0105013602b804d004e012202bc009013e1a2c041831b019614a404680570126000434080e101e622ea02bc0090d16020c04f85290636012402b80990aae19dc16e853e80af01243458083023a027c065859501190146230813e808f0404023404b81be2d32024c0810011011e0378af68083041c11140378f12038a013c3dd004e0f740c388a51b1d0036162800d027900c600f870b091a26d46f48131023613b444a402f822a0f746f48027a32e07c2012c199074d007e3718008803312340d683f307ea02dc09680248023108c048400d80da0da406e40098012061c013400980220024006801916ce2d1400f838d158e039402c40118012003400c806d074a004414a8b67003e2b1c0178b9f0082035c58282b7110e0c82017c00916ce007c56380110702098a00fc0090032003423180db02522c12008c01100122d9c0948009001a006403680d701b60adc0008ac68023002400c800d16ce2c1423180cb00b22b1a004c019001a02240538009004e1024017801108c2101c00f8031111d00be94b8046803f01b418383af0f6e1d8c09583a501160c9c8bd883702860cb40ea802f003e040c0b7915b21b2054c07683e102121ccc3f6805a805f01b41d787b520c6023c02880e9026a4aa4000802e803f07ec1c2805b021238aa008c06d074a00a41fd8409041a067c1838acb075e31b43da90630022007c125869310b604bc3de4011959631b40258011065a08a2008c029064e0042013c141001900260068141001a006404480a70bea056c099806d074a1184004804900ce015c37f803100c20c3c01b8137003603f416980270e120e242808090804f1bfc09c82f705ea06bc34986ad004e056c099806302e621dc082842107523302031c13304a6031c26c84f8806f009c365925b006d018620190011fee3fcc88d8f1080af01e4095806d060e0ebc3dc87b70ebe1d8c0578153011e040c0fd8211070a078406040498bea10541fc86ff064e01b4183807508c2056c09983a50272487441b8135098a050c00d804924b601440fd8343068e0e1493e807680a301b41d787b520c6023c6d080e904f200be09e8a130a41009e00f824b0271002600680190112029c03683a500520024201819f041a05bc18383af0f6a418c013801f04961a4c31b812f1426098c5a340278112029c00680190012100c0cf816f041a00a40ad813300da0e94193832d005e1ddc15280cf028e050c6308027220e43ec12080c30b8a392c05e80eb00a100be94b801104861bdc12a4027811200640048403041a0cb40cf816d005217d43bb82a5019e00d40a38682801300a400680190112029c2fa815b026601b41d2841500fe01f40048057004e0b9426982e9007a1444363806300c20784380802f045202ac0894061801a00642fa841500f211840368fd51fd23f6c7f7814900c23cb422a80f080c7056c03480a50bfa02f492d80631152030602d8fec80c707841208701005e089427c405780521a4c060804503c2072c380802f00c603ec36480570192029202bc02900ae03fc73c8359003a10a207dc12f0dba03ec5a4861300ad00260ad81330e16007c125869301820784380802f001205bc0318bad0746041208cc1191745050e70f80e7029a465c7864141874a04fa044d1d1001901760af908b01a101268838195012100b60168048800b001404440118022017209fc00506ad04f61ae804882770aa40244131800a0c4a096c0050631048e008836c82330124008830a822b00441d84111896a0122087c01103d9043600881ba8217001496b41099dd20122082c005020903c60788048820f00140fe41018022137402440ff8022176a07dc0111d6903e6002858081ef0a0c02440f38022095a077c3cb009103b6002889681d700143a640e98ec20122073c4b70091039633a804881c7086402440e1802221c402440df8dd6012206ed2210091036e974804881b3209c02440d585260122068cc5f0091032e42880488193001495640c7800a4382061c011214502f600890a0816711cc02440b1800a1ce2057c0f300910296008862c81430044318409f80222e6a04cc0111685025e0088b54812700445974091800a1462046c0111605020e0088ac480ef0044146406f84da0122036c26f009101ae133804880d3004406a404d80222d9201cc00502f900d60248e291dce036473d401d800a42ac0354019801a00740248011006a13745818039017a1ed4831801916ca1e547c3925b158900660088049006a2c0c01c80bd0f6a418c3d9905f09ba01a48e98ac524b601bc5cd8b9d0a9e493439686ad0c1e013400c83370a4a2cbc96c8677065a1bf2026c049002201a40378b9d192e2c6c0ad8365074a01345a185410d260d04123848d04aa2cbc90e82db0cee06c2026c005024e08ec4eb81b5011a0c9c03691ff009900e60088391071a00e201ac3a502f6004401a834501a601bc2ed922880df004400f824b00ed))) (q (q (ReplayFast.packedGroup 5 0x2d4975400d804600bc006866900020ca401380310d3e0314008801b022e0a5c44c8275004a005a008c48d035a01f403f80cd007a00dc05b84e5002100de1f986d5026a0ba2018c01f001a009c86085a10002008c017832907ee002415580c50d360af405d8338804f00240298023805e000401381ad091a008c03f82e300020e1c06286ab021500be00481e50315008e2048038802f0af402d844a801b007c000802f00660e6400b800d0fca3a1c14d832305fa072c0e286b914d61a92006c01f002e000401780330046003200bc001005e00c405f8403061a011400b40318012000401987e51d0e124416983231b1e102c20481151ff100be024824708060482013c01f001b0c343524001814e00345a580270d162aec02480590d3a2c8c1e18b5b005e00040258b0e805f2d2c04b8af7008e04341b58b4d01b213cc19d80371045009e0068027014e017a013c0a70d16003455d815b012e013c013838504b601ac5878001177a1b32013c049001a1a2c55d804f169a2d645a58529021e1c2c04b80f7161e00041d1906f1aa2023c05681d30ba201f413c81b71b2500360bd805124b60032010c2eb05ce0412006c01f0012003418d804d02221ed483187b320be01b405380210d26079c6278a1316d5008600f800900920134006813f063612340108027023a05b4017824307f6101c12382e5231e40043769006805f002400f8049091a013409f80a7063604443da9063035a19dc427821f014a00bc3348bf9008209348988118805f002424681ad048e03b4201840106961b9c6e5801d0069009e00f800900da0084053831b02221ee43af81fb04420c14047840907f602bc074819f111e091c17893071122170c017814d1e42115478a4021803e12341c0816f04420c14427821f00410036004831b009a04443dc874b0f6a418c024806d00ae00340138059006205bc6f44031803e0e041c28343049a1944307873502de09a2013c01f016605bc0b9824f00e62da2006c049004e0024024800d1aa2023c08e831b009a04443dc875f00da02bc03c819f0062060c6f484f102f100c6024800d1aa200c40ad80590dca021202cc53f001100c6004801f009200346a8808f06360134036805702b604443dc875f035a014405780e900f2138403d867b22f60274042848d010e3e7c05c8031069a02c2018c70b02b601b444381050a4204f41c580d6804f009c08a400d8012003429f402f80da01c45bb400d80120c6c026806d0092015c0ad81110f721d2c0d6848d001a1b4c39d82470c1e171406480a1000200bc3288653049a17440c380311ff10036004801f00920c6c02680570662) (ReplayFast.packedGroup 4 0x1e0008323000b000c006888e8007000400380330006001400381a300020c8c0084007803e0024000801700060014092848d024206b400a800d0556003c10080190d56002c869801b061a087c01580e7084a10041dd8091000e00d200dc00d00b9006600680192156034200cc2550556000424681ad001a083401483b70916008200bc01f00060014092848d035a0054006800121b20ba412a803f003a0aac100802c800b031400040038002031400280090006005c38f818a802f007c00b82c70002000c6158e650036010c053801903be025401991c90bc1006e00083c5001a1a9c98782850b81005e0009357079a005a00cc00d057a016c7238def028a398a00bc009014e02ec15e805b1cf900161948000800701240908117023e000c17483f507f60334121868f0d3e0062001c00105560034001831d0776218c46480e68007012409082ab0006101c25580050012003401d82bd1cc1001600686a70001000e00f848d023e045c000871f035a0ddc006824305760b1c347869f000a4364368921d01da10542de86d903d20e74001828500b500160068001073221a40d0800480230834006c049001a06b400881a90071004603e800d002e3a1c07a90d904860a741f083ff0022091a00bc1ad00720034000840900aa090c2488033018a)) (q (ReplayFast.packedGroup 2 0xc140058005087e0fec46482e88017007c01780490002001c41b80d32212434c12a8065055a05d2002c001001a00141dd80e68013000c006888f001600240008007001a0eec41b80d480170024001800d0002028c09d40098002000c062800b0026451c00388c9001a028c004400b824e00e2004c00d01dd) (ReplayFast.packedGroup 0 0x8003018a001c0048049005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27171 : (runProg 6 (evenMask 217) (s27171,get4 s27171 0) p27171).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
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
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [12] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h44 h64 h72 h76 h79 h80 h84 h100 h103 h108 h118 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s27171 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R (R Z7722 u64 64) u128 128),(R u1 Z3 1)⟩,⟨(R u93 Z1082 93),Z4670,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1850 100),Z5662,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2731 u118 118),Z6752,(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4024 u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u84 Z1234 84),(R Z4836 u72 72),(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R u100 Z2068 100),Z6072,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2959,(R (R Z7033 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z455,(R (R Z4238 u15 15) u79 79),Z455,Z455⟩,⟨Z1410,(R (R Z5217 u15 15) u79 79),Z1410,Z1410⟩,⟨(R u109 Z2315 109),Z6284,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7206,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4498,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1532 93),(R (R Z5295 u15 15) u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2518 113),(R (R Z6530 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z7509,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7793 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R Z1145 u118 118),Z4724,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R u109 Z1906 109),Z5800,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2817,Z6831,Z2817,Z2817⟩⟩,⟨⟨Z267,(R (R Z4124 u15 15) u79 79),Z267,Z267⟩,⟨Z1304,(R (R Z4880 u72 72) u103 103),Z1304,Z1304⟩,⟨(R u44 Z2152 44),Z6128,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2993,Z7059,Z2993,Z2993⟩⟩,⟨⟨(R Z506 u76 76),Z4322,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1443,(R (R Z5234 u15 15) u79 79),Z1443,Z1443⟩,⟨(R u45 Z2333 45),(R (R Z6397 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z7289 u64 64) u128 128),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨(R u84 Z924 84),Z4546,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1592 93),(R (R Z5311 u15 15) u79 79),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3566,(R (R Z7538 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R (R (R Z7845 u64 64) u118 118) u128 128),(R u65 Z65 65)⟩,⟨Z1183,(R (R (R (R Z4776 u15 15) u72 72) u79 79) u103 103),Z1183,Z1183⟩,⟨Z1968,(R Z5935 u118 118),Z1968,Z1968⟩,⟨Z2846,Z6901,Z2846,Z2846⟩⟩,⟨⟨Z300,Z4184,Z300,Z300⟩,⟨Z1348,(R (R Z5066 u15 15) u79 79),Z1348,Z1348⟩,⟨Z2203,(R (R Z6168 u64 64) u128 128),Z2203,Z2203⟩,⟨Z3030,(R (R Z7106 u64 64) u128 128),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z568 12),(R Z4392 u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1483 29),(R (R Z5253 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2365 109),Z6440,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,Z7341,Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1016 84),Z4611,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6628 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,(R (R Z7611 u64 64) u128 128),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1205,(R Z4809 u72 72),Z1205,Z1205⟩,⟨Z2030,(R (R Z6028 u64 64) u128 128),Z2030,Z2030⟩,⟨(R (R Z2890 u118 118) u128 128),Z6986,(R (R Z2890 u118 118) u128 128),(R (R Z2890 u118 118) u128 128)⟩⟩,⟨⟨Z360,(R (R Z4219 u15 15) u79 79),Z360,Z360⟩,⟨Z1382,(R Z5168 u103 103),Z1382,Z1382⟩,⟨(R u44 (R u12 Z2252 12) 44),Z6224,(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨Z3051,Z7148,Z3051,Z3051⟩⟩,⟨⟨Z671,Z4442,Z671,Z671⟩,⟨(R u93 Z1499 93),(R (R Z5279 u15 15) u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6480,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3397,(R (R Z7394 u64 64) u128 128),Z3397,Z3397⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4639 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨(R u100 Z1752 100),Z5582,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u84 Z2663 84),(R (R Z6712 u64 64) u128 128),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3683,Z7663,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,(R (R Z7732 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1095,Z4684,Z1095,Z1095⟩,⟨(R u100 Z1857 100),Z5701,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2750,(R (R Z6763 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z233 65),(R Z4035 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1242,(R Z4847 u72 72),Z1242,Z1242⟩,⟨Z2083,Z6086,Z2083,Z2083⟩,⟨Z2975,Z7040,Z2975,Z2975⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4243 u15 15) u79 79),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1414,(R (R Z5221 u15 15) u79 79),Z1414,Z1414⟩,⟨(R u109 Z2319 109),Z6350,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7226 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4510,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1536 93),(R (R Z5299 u15 15) u79 79),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z6538,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7513,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7806,(R u1 Z36 1)⟩,⟨Z1149,(R (R (R Z4751 u15 15) u72 72) u79 79),Z1149,Z1149⟩,⟨Z1931,(R Z5827 u103 103),Z1931,Z1931⟩,⟨Z2828,(R (R Z6873 u64 64) u128 128),Z2828,Z2828⟩⟩,⟨⟨Z282,Z4140,Z282,Z282⟩,⟨Z1321,(R Z4887 u72 72),Z1321,Z1321⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨Z2997,Z7065,Z2997,Z2997⟩⟩,⟨⟨(R Z511 u76 76),(R Z4338 u103 103),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u84 Z1450 84),(R (R Z5240 u15 15) u79 79),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2337 45),Z6404,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3233 u64 64),Z7307,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z953,Z4552,Z953,Z953⟩,⟨(R Z1628 u64 64),Z5427,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2577 49),(R Z6582 u118 118),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3591,(R (R (R Z7560 u64 64) u118 118) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R (R Z7851 u64 64) u128 128),(R u65 Z69 65)⟩,⟨Z1191,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1191,Z1191⟩,⟨(R Z1974 u118 118),Z5966,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2853,(R (R Z6931 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z310,(R (R Z4198 u15 15) u79 79),Z310,Z310⟩,⟨Z1354,(R (R Z5072 u15 15) u79 79),Z1354,Z1354⟩,⟨Z2233,Z6184,Z2233,Z2233⟩,⟨Z3034,(R (R Z7117 u64 64) u128 128),Z3034,Z3034⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4408,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u93 Z1487 93),(R (R Z5257 u15 15) u79 79),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2385 45),(R (R Z6448 u64 64) u128 128),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z7351,Z3331,Z3331⟩⟩,⟨⟨(R u84 Z1020 84),Z4618,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5539,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2615 113),Z6668,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3994 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1215,(R Z4814 u72 72),Z1215,Z1215⟩,⟨Z2038,Z6046,Z2038,Z2038⟩,⟨(R u113 Z2921 113),Z6993,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z369,(R (R (R Z4224 u15 15) u79 79) u103 103),Z369,Z369⟩,⟨Z1392,Z5179,Z1392,Z1392⟩,⟨(R u44 (R u12 Z2261 12) 44),Z6241,(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨Z3061,(R (R (R Z7166 u64 64) u118 118) u128 128),Z3061,Z3061⟩⟩,⟨⟨(R Z695 u16 16),Z4455,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1504 29),(R (R Z5283 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u84 Z1036 84),(R Z4647 u103 103),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1763,Z5587,Z1763,Z1763⟩,⟨(R u100 Z2668 100),Z6719,(R u100 Z2668 100),(R u100 Z2668 100)⟩,⟨Z3691,(R (R Z7677 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R (R Z7747 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z1108,Z4710,Z1108,Z1108⟩,⟨(R (R u100 Z1866 100) u108 108),Z5742,(R (R u100 Z1866 100) u108 108),(R (R u100 Z1866 100) u108 108)⟩,⟨Z2793,Z6771,Z2793,Z2793⟩⟩,⟨⟨Z249,(R Z4040 u72 72),Z249,Z249⟩,⟨(R u29 Z1255 29),(R Z4858 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),Z6102,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2984,Z7047,Z2984,Z2984⟩⟩,⟨⟨Z478,(R (R Z4248 u15 15) u79 79),Z478,Z478⟩,⟨Z1420,(R (R Z5226 u15 15) u79 79),Z1420,Z1420⟩,⟨(R u109 Z2323 109),Z6360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,(R (R Z7247 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1557 29),(R (R Z5303 u15 15) u79 79),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R Z6552 u118 118),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3538,(R (R Z7521 u64 64) u128 128),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7814 u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z1161,(R Z4761 u72 72),Z1161,Z1161⟩,⟨Z1943,(R Z5836 u103 103),Z1943,Z1943⟩,⟨(R Z2836 u103 103),Z6884,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z292,Z4148,Z292,Z292⟩,⟨Z1328,(R Z4902 u72 72),Z1328,Z1328⟩,⟨(R Z2185 u108 108),(R Z6150 u118 118),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3006,Z7085,Z3006,Z3006⟩⟩,⟨⟨Z554,Z4354,Z554,Z554⟩,⟨(R Z1462 u76 76),(R (R Z5244 u15 15) u79 79),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2357 109),Z6414,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3254,Z7314,Z3254,Z3254⟩⟩,⟨⟨(R Z959 u20 20),Z4596,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5441,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7570,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3884,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R Z4799 u72 72),Z1196,Z1196⟩,⟨Z1984,Z5984,Z1984,Z1984⟩,⟨(R Z2864 u64 64),(R (R Z6958 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4203 u15 15) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1358,Z5114,Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6194,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3042,(R Z7123 u118 118),Z3042,Z3042⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4418,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u93 Z1491 93),(R (R Z5262 u15 15) u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z6458,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3341,(R (R Z7369 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u84 Z1024 84),(R Z4624 u103 103),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1712,(R Z5561 u103 103),Z1712,Z1712⟩,⟨Z2628,(R Z6680 u118 118),Z2628,Z2628⟩,⟨Z3649,(R (R Z7642 u64 64) u128 128),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4006 u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1222 u20 20),(R Z4822 u72 72),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2045,Z6054,Z2045,Z2045⟩,⟨(R u113 Z2934 113),Z7010,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4230 u15 15) u79 79),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1396,(R (R Z5208 u15 15) u79 79),Z1396,Z1396⟩,⟨(R u45 Z2300 45),Z6252,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u44 Z3068 44),Z7176,(R u44 Z3068 44),(R u44 Z3068 44)⟩⟩,⟨⟨(R u80 Z710 80),Z4463,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u29 Z1508 29),(R (R (R Z5287 u15 15) u79 79) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2510 113),Z6498,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3488,Z7497,Z3488,Z3488⟩⟩,⟨⟨(R u84 Z1040 84),Z4656,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1789 u36 36),Z5618,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2672 84),(R (R Z6730 u64 64) u128 128),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3739,(R (R Z7686 u64 64) u128 128),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3809,(R Z7771 u118 118),(R u65 Z27 65)⟩,⟨Z1119,Z4718,Z1119,Z1119⟩,⟨(R (R u100 Z1870 100) u108 108),(R Z5791 u103 103),(R (R u100 Z1870 100) u108 108),(R (R u100 Z1870 100) u108 108)⟩,⟨Z2801,Z6816,Z2801,Z2801⟩⟩,⟨⟨Z260,(R Z4047 u72 72),Z260,Z260⟩,⟨(R u93 Z1287 93),(R Z4872 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z6118,Z2133,Z2133⟩,⟨Z2988,(R (R Z7052 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨Z502,Z4314,Z502,Z502⟩,⟨(R u12 Z1429 12),(R (R Z5230 u15 15) u79 79),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2328 109),Z6378,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z7269,Z3183,Z3183⟩⟩,⟨⟨(R u84 Z920 84),Z4534,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1580 93),(R (R Z5307 u15 15) u79 79),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z6560,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3546,Z7533,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R (R (R Z7836 u64 64) u118 118) u128 128),(R u1 Z45 1)⟩,⟨Z1172,(R (R (R Z4771 u15 15) u72 72) u79 79),Z1172,Z1172⟩,⟨Z1949,Z5857,Z1949,Z1949⟩,⟨Z2840,Z6892,Z2840,Z2840⟩⟩,⟨⟨(R Z296 u72 72),Z4164,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1341,(R (R Z5061 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2189,Z6160,Z2189,Z2189⟩,⟨Z3023,Z7093,Z3023,Z3023⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4368,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1473 29),(R (R Z5249 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2361 109),(R Z6430 u118 118),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3261 u128 128),(R (R Z7331 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u84 Z969 84),Z4606,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u80 Z1646 80),Z5476,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2591 49),Z6616,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3617,(R (R Z7587 u64 64) u128 128),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3978 u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1200,(R Z4804 u72 72),Z1200,Z1200⟩,⟨Z1999,Z6006,Z1999,Z1999⟩,⟨Z2876,Z6974,Z2876,Z2876⟩⟩,⟨⟨Z354,(R (R Z4210 u15 15) u79 79),Z354,Z354⟩,⟨Z1369,Z5132,Z1369,Z1369⟩,⟨(R u44 Z2245 44),Z6210,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3047,Z7137,Z3047,Z3047⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4434,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z5266 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2435,Z6472,Z2435,Z2435⟩,⟨Z3359,(R (R Z7376 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1028 84),(R Z4634 u103 103),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1735 u36 36),Z5577,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2653 u20 20) u36 36),Z6696,(R (R Z2653 u20 20) u36 36),(R (R Z2653 u20 20) u36 36)⟩,⟨Z3675,Z7658,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z141,(R Z4016 u72 72),Z141,Z141⟩,⟨(R u84 Z1228 84),(R Z4826 u72 72),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R Z2052 u36 36),Z6064,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2949,Z7024,Z2949,Z2949⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4234 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,(R (R Z5213 u15 15) u79 79),Z1406,Z1406⟩,⟨(R u45 Z2310 45),Z6264,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3093,(R (R Z7187 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u80 Z819 80),Z4470,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1528 93),(R (R (R Z5291 u15 15) u79 79) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2514 113),Z6520,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3495,Z7501,Z3495,Z3495⟩⟩,⟨⟨Z1065,Z4663,Z1065,Z1065⟩,⟨(R Z1817 u103 103),Z5645,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2705,Z6737,Z2705,Z2705⟩,⟨Z3759,Z7706,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3765,(R (R (R Z7726 u64 64) u118 118) u128 128),(R u1 Z8 1)⟩,⟨(R u93 Z1083 93),Z4671,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u100 Z1851 100),Z5694,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2736,Z6756,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z221 65),(R Z4030 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1236,(R Z4840 u72 72),Z1236,Z1236⟩,⟨Z2070,Z6078,Z2070,Z2070⟩,⟨Z2962,(R (R Z7035 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z459,(R (R Z4239 u15 15) u79 79),Z459,Z459⟩,⟨Z1411,(R (R Z5218 u15 15) u79 79),Z1411,Z1411⟩,⟨(R u109 Z2316 109),Z6288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7209,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4502,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5296 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2519 113),(R (R Z6532 u64 64) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z7510,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7796 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z1146 u118 118),Z4730,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨(R u109 Z1917 109),Z5807,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2818,Z6835,Z2818,Z2818⟩⟩,⟨⟨Z268,Z4130,Z268,Z268⟩,⟨Z1307,(R (R Z4881 u72 72) u103 103),Z1307,Z1307⟩,⟨Z2156,Z6130,Z2156,Z2156⟩,⟨Z2994,Z7060,Z2994,Z2994⟩⟩,⟨⟨(R Z507 u76 76),Z4326,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u84 Z1444 84),(R (R Z5236 u15 15) u79 79),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u45 Z2334 45),(R (R Z6398 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u118 118),Z7290,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z927,Z4547,Z927,Z927⟩,⟨(R u93 Z1594 93),(R (R Z5312 u15 15) u79 79),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2558 113),Z6572,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3572,(R (R Z7545 u64 64) u128 128),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R (R (R Z7847 u64 64) u118 118) u128 128),(R u65 Z66 65)⟩,⟨Z1184,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1184,Z1184⟩,⟨(R Z1971 u118 118),Z5954,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2847,Z6909,Z2847,Z2847⟩⟩,⟨⟨Z304,Z4188,Z304,Z304⟩,⟨Z1349,(R (R Z5067 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2229,Z6170,Z2229,Z2229⟩,⟨Z3031,Z7107,Z3031,Z3031⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),Z4394,(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u93 Z1484 93),(R (R Z5254 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,Z6444,Z2382,Z2382⟩,⟨Z3326,(R (R Z7342 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z1017 84),Z4612,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5516,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6654 u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R (R Z7629 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3990 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1209,(R Z4811 u72 72),Z1209,Z1209⟩,⟨Z2032,Z6030,Z2032,Z2032⟩,⟨(R Z2891 u128 128),(R Z6987 u118 118),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z363,(R (R Z4220 u15 15) u79 79),Z363,Z363⟩,⟨Z1383,(R Z5169 u103 103),Z1383,Z1383⟩,⟨(R u44 Z2254 44),Z6228,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3052,(R (R Z7151 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R Z692 u16 16),Z4444,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5280 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2490 49),Z6484,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3434,(R (R Z7396 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4640 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨(R u100 Z1753 100),Z5584,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 (R u84 Z2664 84) 100),Z6713,(R u100 (R u84 Z2664 84) 100),(R u100 (R u84 Z2664 84) 100)⟩,⟨Z3684,(R (R Z7666 u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7742,(R u65 Z20 65)⟩,⟨Z1101,Z4687,Z1101,Z1101⟩,⟨(R u100 Z1860 100),Z5702,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2754,Z6766,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z239 65),(R Z4036 u72 72),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1245 84),(R Z4848 u72 72),(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u45 Z2084 45),Z6088,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2976,Z7041,Z2976,Z2976⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4244 u15 15) u79 79),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u12 Z1416 12),(R (R Z5222 u15 15) u79 79),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2320 109),Z6354,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7227,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1553,(R (R Z5300 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z6540,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,Z7516,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R (R Z7807 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z1154,(R Z4753 u72 72),Z1154,Z1154⟩,⟨Z1936,(R Z5828 u103 103),Z1936,Z1936⟩,⟨Z2831,(R (R (R Z6877 u64 64) u118 118) u128 128),Z2831,Z2831⟩⟩,⟨⟨Z283,Z4142,Z283,Z283⟩,⟨Z1322,(R Z4894 u72 72),Z1322,Z1322⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z2998,Z7066,Z2998,Z2998⟩⟩,⟨⟨Z512,(R Z4340 u103 103),Z512,Z512⟩,⟨Z1452,(R (R Z5241 u15 15) u79 79),Z1452,Z1452⟩,⟨(R u45 Z2338 45),Z6408,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3234 u64 64),Z7308,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z954,(R Z4591 u103 103),Z954,Z954⟩,⟨(R (R Z1629 u16 16) u64 64),Z5430,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),(R Z6584 u118 118),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3594,(R (R Z7563 u64 64) u128 128),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,(R (R (R Z4781 u15 15) u72 72) u79 79),Z1192,Z1192⟩,⟨(R Z1975 u118 118),Z5974,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2856,Z6946,Z2856,Z2856⟩⟩,⟨⟨(R Z321 u15 15),(R (R Z4199 u15 15) u79 79),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1355,Z5093,Z1355,Z1355⟩,⟨Z2235,Z6188,Z2235,Z2235⟩,⟨Z3035,Z7119,Z3035,Z3035⟩⟩,⟨⟨(R u12 Z579 12),Z4410,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1488 93),(R (R Z5259 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2393 45),Z6452,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3335,(R (R Z7352 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u84 Z1021 84),Z4619,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5551 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2616 113),(R (R Z6672 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3998 u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1216,(R Z4815 u72 72),Z1216,Z1216⟩,⟨Z2039,Z6048,Z2039,Z2039⟩,⟨(R u113 Z2927 113),(R Z6996 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z372,(R (R Z4226 u15 15) u79 79),Z372,Z372⟩,⟨Z1393,Z5184,Z1393,Z1393⟩,⟨(R u44 (R Z2263 u36 36) 44),Z6244,(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u44 Z3062 44),(R (R Z7169 u64 64) u128 128),(R u44 Z3062 44),(R u44 Z3062 44)⟩⟩,⟨⟨Z696,Z4458,Z696,Z696⟩,⟨(R u29 Z1505 29),(R (R Z5284 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3455,Z7491,Z3455,Z3455⟩⟩,⟨⟨(R u84 Z1037 84),(R Z4648 u103 103),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R u84 Z2669 84),Z6720,(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3729,(R Z7678 u118 118),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R (R Z7758 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1111,Z4712,Z1111,Z1111⟩,⟨(R u100 Z1867 100),Z5747,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2795,Z6773,Z2795,Z2795⟩⟩,⟨⟨Z250,(R Z4042 u72 72),Z250,Z250⟩,⟨(R u29 Z1266 29),(R (R Z4868 u72 72) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u109 Z2121 109),Z6106,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2985,(R Z7048 u118 118),Z2985,Z2985⟩⟩,⟨⟨Z491,(R (R Z4250 u15 15) u79 79),Z491,Z491⟩,⟨(R u12 Z1423 12),(R (R (R Z5227 u15 15) u79 79) u103 103),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),Z7257,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z883,Z4527,Z883,Z883⟩,⟨(R u29 Z1564 29),(R (R Z5304 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6554,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3540,Z7528,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3857,(R (R Z7816 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z1167,(R Z4766 u72 72),Z1167,Z1167⟩,⟨Z1945,Z5840,Z1945,Z1945⟩,⟨(R Z2837 u103 103),Z6885,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z293,Z4156,Z293,Z293⟩,⟨Z1329,(R Z4903 u72 72),Z1329,Z1329⟩,⟨(R Z2186 u108 108),(R Z6152 u118 118),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3009,Z7086,Z3009,Z3009⟩⟩,⟨⟨Z558,Z4356,Z558,Z558⟩,⟨(R u29 Z1468 29),(R (R Z5245 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2358 109),Z6416,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3258 u128 128),(R (R Z7319 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z960 u20 20),Z4600,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1638 80),Z5445,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2588 49),(R (R Z6600 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,Z7576,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3885,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1197,(R Z4800 u72 72),Z1197,Z1197⟩,⟨Z1987,Z5990,Z1987,Z1987⟩,⟨(R Z2865 u64 64),Z6963,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4204 u15 15) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1359,Z5118,Z1359,Z1359⟩,⟨(R Z2239 u108 108),Z6198,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3044,Z7124,Z3044,Z3044⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4420,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5263 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2411 109),Z6460,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,Z7371,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1025 84),(R Z4627 u103 103),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1729,(R Z5563 u103 103),Z1729,Z1729⟩,⟨(R Z2650 u20 20),(R (R (R Z6686 u64 64) u118 118) u128 128),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨Z3651,Z7644,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4007 u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1223 u20 20),(R Z4823 u72 72),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2046,Z6056,Z2046,Z2046⟩,⟨(R u113 Z2939 113),(R Z7011 u118 118),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4231 u15 15) u79 79),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1400,(R (R Z5209 u15 15) u79 79),Z1400,Z1400⟩,⟨(R u45 Z2301 45),Z6256,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u44 Z3072 44),Z7177,(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u80 Z711 80),Z4464,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1509 29),(R (R (R Z5288 u15 15) u79 79) u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2511 113),Z6500,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7498,Z3489,Z3489⟩⟩,⟨⟨(R u84 Z1041 84),Z4659,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u100 Z1799 100),Z5632,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u100 (R u84 Z2673 84) 100),Z6731,(R u100 (R u84 Z2673 84) 100),(R u100 (R u84 Z2673 84) 100)⟩,⟨Z3741,(R (R Z7696 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3813,Z7774,(R u65 Z28 65)⟩,⟨Z1142,Z4720,Z1142,Z1142⟩,⟨(R u45 Z1873 45),(R Z5792 u103 103),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2804,Z6818,Z2804,Z2804⟩⟩,⟨⟨Z261,(R Z4048 u72 72),Z261,Z261⟩,⟨(R u93 Z1292 93),(R Z4874 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,Z6120,Z2136,Z2136⟩,⟨Z2989,Z7054,Z2989,Z2989⟩⟩,⟨⟨Z503,Z4316,Z503,Z503⟩,⟨(R u12 Z1432 12),(R (R Z5231 u15 15) u79 79),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2330 45),(R Z6382 u118 118),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R Z3205 u118 118) u128 128),(R (R Z7271 u64 64) u128 128),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨(R u84 Z921 84),Z4538,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1581 93),(R (R Z5308 u15 15) u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2550 113),Z6564,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3547,Z7535,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R (R Z7839 u64 64) u128 128),(R u65 Z62 65)⟩,⟨Z1175,(R (R (R Z4772 u15 15) u72 72) u79 79),Z1175,Z1175⟩,⟨Z1954,Z5859,Z1954,Z1954⟩,⟨Z2841,Z6893,Z2841,Z2841⟩⟩,⟨⟨(R Z297 u72 72),Z4176,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1343,(R (R Z5062 u15 15) u79 79),Z1343,Z1343⟩,⟨(R u44 Z2197 44),Z6164,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3026,(R (R Z7094 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨(R Z562 u76 76),Z4374,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1474 29),(R (R (R Z5250 u15 15) u79 79) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2362 109),(R Z6432 u118 118),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3263,Z7332,Z3263,Z3263⟩⟩,⟨⟨Z979,Z4607,Z979,Z979⟩,⟨(R u80 Z1649 80),Z5478,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2602 113),Z6620,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3618,(R (R Z7596 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3980 u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1201,(R (R Z4805 u72 72) u103 103),Z1201,Z1201⟩,⟨Z2000,(R Z6010 u118 118),Z2000,Z2000⟩,⟨(R (R Z2887 u118 118) u128 128),Z6979,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨Z356,(R (R Z4211 u15 15) u79 79),Z356,Z356⟩,⟨Z1370,Z5133,Z1370,Z1370⟩,⟨(R u44 (R u12 Z2246 12) 44),Z6218,(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3048,Z7139,Z3048,Z3048⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4435,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5267 u15 15) u79 79),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6474 u118 118),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3375,(R Z7383 u118 118),Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1029 84),(R Z4635 u103 103),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R Z1736 u36 36),Z5579,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2654 u20 20) u36 36),(R (R Z6700 u64 64) u128 128),(R (R Z2654 u20 20) u36 36),(R (R Z2654 u20 20) u36 36)⟩,⟨Z3677,(R (R Z7659 u64 64) u128 128),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4019 u72 72) u103 103),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1229,(R (R Z4830 u72 72) u103 103),Z1229,Z1229⟩,⟨(R Z2055 u36 36),Z6066,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2952,(R (R Z7026 u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4235 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1407,(R (R (R Z5214 u15 15) u79 79) u103 103),Z1407,Z1407⟩,⟨(R u45 Z2312 45),Z6272,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7202,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4479,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5292 u15 15) u79 79),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2515 113),Z6524,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z7502,Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1070 93),Z4664,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u100 Z1845 100),Z5652,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2719 113),Z6740,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3761,(R Z7707 u118 118),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3769,(R (R Z7729 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u93 Z1088 93),Z4672,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u100 Z1854 100),Z5699,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2748,Z6760,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z226 65),(R Z4032 u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z1238 84),(R (R Z4841 u72 72) u103 103),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u100 Z2073 100),(R Z6082 u118 118),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2965,Z7037,Z2965,Z2965⟩⟩,⟨⟨(R u12 Z460 12),(R (R Z4240 u15 15) u79 79),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1412,(R (R Z5219 u15 15) u79 79),Z1412,Z1412⟩,⟨(R u109 Z2317 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7213,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1534 93),(R (R Z5297 u15 15) u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),Z6534,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3525,(R (R Z7511 u64 64) u128 128),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R Z7803 u118 118),(R u65 Z34 65)⟩,⟨(R Z1147 u118 118),Z4731,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1920 u103 103),Z5809,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2820,(R (R Z6838 u64 64) u128 128),Z2820,Z2820⟩⟩,⟨⟨Z270,Z4132,Z270,Z270⟩,⟨Z1309,(R (R Z4882 u72 72) u103 103),Z1309,Z1309⟩,⟨Z2171,Z6132,Z2171,Z2171⟩,⟨Z2995,Z7062,Z2995,Z2995⟩⟩,⟨⟨(R Z508 u76 76),Z4334,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1446,(R (R Z5238 u15 15) u79 79),Z1446,Z1446⟩,⟨(R u45 Z2335 45),(R (R Z6400 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,(R (R Z7291 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z934,Z4548,Z934,Z934⟩,⟨Z1606,Z5420,Z1606,Z1606⟩,⟨Z2575,Z6578,Z2575,Z2575⟩,⟨Z3575,Z7555,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R (R (R Z7848 u64 64) u118 118) u128 128),(R u65 Z67 65)⟩,⟨Z1187,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1187,Z1187⟩,⟨Z1972,Z5958,Z1972,Z1972⟩,⟨Z2850,(R Z6912 u118 118),Z2850,Z2850⟩⟩,⟨⟨Z306,(R (R Z4194 u15 15) u79 79),Z306,Z306⟩,⟨Z1352,(R (R Z5069 u15 15) u79 79),Z1352,Z1352⟩,⟨Z2230,Z6180,Z2230,Z2230⟩,⟨Z3032,Z7110,Z3032,Z3032⟩⟩,⟨⟨(R u12 Z573 12),Z4398,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1485 93),(R (R Z5255 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z6445 u64 64) u128 128),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3327,Z7344,Z3327,Z3327⟩⟩,⟨⟨(R u84 Z1018 84),Z4614,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5527,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6656 u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R (R Z7631 u64 64) u128 128),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3991 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1210,(R Z4812 u72 72),Z1210,Z1210⟩,⟨Z2033,Z6034,Z2033,Z2033⟩,⟨(R (R Z2892 u118 118) u128 128),Z6989,(R (R Z2892 u118 118) u128 128),(R (R Z2892 u118 118) u128 128)⟩⟩,⟨⟨Z365,(R (R (R Z4222 u15 15) u79 79) u103 103),Z365,Z365⟩,⟨Z1388,(R Z5171 u103 103),Z1388,Z1388⟩,⟨(R u44 (R u12 Z2255 12) 44),(R (R Z6232 u64 64) u128 128),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨Z3054,Z7161,Z3054,Z3054⟩⟩,⟨⟨(R Z693 u16 16),Z4452,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5281 u15 15) u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2492 49),Z6488,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3451,(R (R Z7397 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨(R u84 Z1034 84),(R Z4644 u103 103),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1755,Z5585,Z1755,Z1755⟩,⟨Z2665,Z6714,Z2665,Z2665⟩,⟨Z3688,(R Z7673 u118 118),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R Z7743 u118 118),(R u65 Z21 65)⟩,⟨Z1102,Z4691,Z1102,Z1102⟩,⟨(R u100 Z1863 100),Z5704,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2757,Z6767,Z2757,Z2757⟩⟩,⟨⟨Z244,(R Z4038 u72 72),Z244,Z244⟩,⟨(R Z1251 u72 72),(R Z4855 u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u109 Z2110 109),(R (R Z6098 u64 64) u128 128),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2978,Z7044,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4246 u15 15) u79 79),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1417,(R (R Z5223 u15 15) u79 79),Z1417,Z1417⟩,⟨(R u109 Z2321 109),Z6356,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7237 u64 64) u128 128),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4519,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1554 29),(R (R Z5301 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),Z6546,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3533,Z7519,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R Z7808 u118 118),(R u1 Z38 1)⟩,⟨Z1155,(R Z4755 u72 72),Z1155,Z1155⟩,⟨Z1937,(R Z5832 u103 103),Z1937,Z1937⟩,⟨(R Z2834 u103 103),(R (R Z6880 u64 64) u128 128),(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z290,Z4144,Z290,Z290⟩,⟨Z1323,(R Z4899 u72 72),Z1323,Z1323⟩,⟨(R Z2183 u108 108),Z6146,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2999,(R (R Z7067 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u12 Z520 12),Z4344,(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u84 Z1454 84),(R (R Z5242 u15 15) u79 79),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2339 45),Z6410,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3235 u64 64),Z7310,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z957 u20 20),(R Z4592 u103 103),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5434,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z6588,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,(R (R Z7565 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1193,Z1193⟩,⟨(R Z1976 u118 118),Z5978,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2859,(R Z6954 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R Z4200 u15 15) u79 79),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1356,(R Z5107 u103 103),Z1356,Z1356⟩,⟨(R Z2236 u108 108),Z6190,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3037,Z7120,Z3037,Z3037⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4414,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u93 Z1489 93),(R (R (R Z5260 u15 15) u79 79) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2394 45),Z6454,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3337,(R (R Z7361 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1022 84),Z4620,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5558,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6674 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,Z7640,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3999 u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1217,(R (R Z4818 u72 72) u103 103),Z1217,Z1217⟩,⟨Z2040,Z6050,Z2040,Z2040⟩,⟨(R u113 Z2928 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4227 u15 15) u79 79),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨(R u45 Z2297 45),Z6246,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u44 Z3066 44),(R (R Z7171 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R u80 Z708 80),Z4460,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5285 u15 15) u79 79) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z6494,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3456,Z7492,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z1038 84),Z4651,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1784,Z5595,Z1784,Z1784⟩,⟨(R u100 (R u84 Z2670 84) 100),Z6723,(R u100 (R u84 Z2670 84) 100),(R u100 (R u84 Z2670 84) 100)⟩,⟨Z3733,(R (R (R Z7681 u64 64) u118 118) u128 128),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R (R Z7765 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1114,Z4714,Z1114,Z1114⟩,⟨(R (R u100 Z1868 100) u108 108),Z5751,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨Z2796,Z6777,Z2796,Z2796⟩⟩,⟨⟨Z256,(R Z4044 u72 72),Z256,Z256⟩,⟨(R u93 Z1281 93),(R Z4869 u72 72),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z6108,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2986,Z7049,Z2986,Z2986⟩⟩,⟨⟨Z492,(R (R Z4251 u15 15) u79 79),Z492,Z492⟩,⟨(R u12 Z1425 12),(R (R Z5228 u15 15) u79 79),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2325 109),Z6366,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),(R (R Z7264 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z906 u20 20),Z4530,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1566 29),(R (R Z5305 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z6556,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3543,Z7529,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R (R Z7817 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z1170,(R (R (R Z4769 u15 15) u72 72) u79 79),Z1170,Z1170⟩,⟨Z1946,Z5845,Z1946,Z1946⟩,⟨(R Z2838 u103 103),Z6889,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4160 u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1330,(R (R Z5058 u15 15) u79 79),Z1330,Z1330⟩,⟨Z2187,Z6154,Z2187,Z2187⟩,⟨Z3012,Z7089,Z3012,Z3012⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4358,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u29 Z1470 29),(R (R Z5246 u15 15) u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z6420,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3259 u128 128),Z7320,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u84 Z967 84),Z4602,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u80 Z1640 80),Z5460,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u49 Z2589 49),Z6606,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R (R Z7577 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3886,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1198,(R Z4801 u72 72),Z1198,Z1198⟩,⟨Z1996,Z5994,Z1996,Z1996⟩,⟨(R Z2866 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4206 u15 15) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1360,Z5121,Z1360,Z1360⟩,⟨(R Z2240 u108 108),Z6200,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3045,(R (R Z7127 u64 64) u128 128),Z3045,Z3045⟩⟩,⟨⟨Z618,Z4426,Z618,Z618⟩,⟨(R u93 Z1493 93),(R (R Z5264 u15 15) u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2420 109),Z6462,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3352,Z7373,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1026 84),(R Z4628 u103 103),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1730,Z5573,Z1730,Z1730⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R (R Z6688 u64 64) u118 118) u128 128),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3671,(R (R Z7651 u64 64) u128 128),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4008 u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1224 u20 20),(R Z4824 u72 72),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2050,Z6058,Z2050,Z2050⟩,⟨Z2942,Z7012,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4232 u15 15) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R (R Z5210 u15 15) u79 79),Z1402,Z1402⟩,⟨(R u45 Z2303 45),Z6258,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3080,Z7180,Z3080,Z3080⟩⟩,⟨⟨(R u80 Z712 80),Z4466,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u29 Z1510 29),(R (R (R Z5289 u15 15) u79 79) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2512 113),Z6512,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3491,Z7499,Z3491,Z3491⟩⟩,⟨⟨Z1042,Z4660,Z1042,Z1042⟩,⟨(R u100 Z1800 100),Z5633,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u100 (R u84 Z2674 84) 100),Z6732,(R u100 (R u84 Z2674 84) 100),(R u100 (R u84 Z2674 84) 100)⟩,⟨Z3756,Z7703,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3816,(R (R Z7775 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1143 u118 118),Z4722,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R u45 Z1879 45),(R Z5793 u103 103),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2807,Z6821,Z2807,Z2807⟩⟩,⟨⟨Z262,(R (R Z4122 u15 15) u79 79),Z262,Z262⟩,⟨(R u93 Z1293 93),(R (R Z4877 u72 72) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u44 Z2150 44),Z6122,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2991,Z7055,Z2991,Z2991⟩⟩,⟨⟨Z504,Z4318,Z504,Z504⟩,⟨Z1440,(R (R Z5232 u15 15) u79 79),Z1440,Z1440⟩,⟨(R u45 Z2331 45),(R Z6384 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3206 u118 118) u128 128),(R (R Z7282 u64 64) u128 128),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨(R u84 Z922 84),Z4542,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1583 93),(R (R Z5309 u15 15) u79 79),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2552 113),(R (R Z6566 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3563,Z7536,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R (R Z7841 u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1180,(R (R (R Z4773 u15 15) u72 72) u79 79),Z1180,Z1180⟩,⟨Z1957,Z5864,Z1957,Z1957⟩,⟨Z2843,Z6895,Z2843,Z2843⟩⟩,⟨⟨Z298,Z4178,Z298,Z298⟩,⟨Z1344,(R (R Z5064 u15 15) u79 79),Z1344,Z1344⟩,⟨(R u44 Z2198 44),(R (R Z6165 u64 64) u128 128),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3028,Z7096,Z3028,Z3028⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4378,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1475 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2363 109),Z6434,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7334,Z3317,Z3317⟩⟩,⟨⟨Z980,Z4608,Z980,Z980⟩,⟨(R Z1654 u128 128),Z5479,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2603 113),Z6624,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3619,(R (R Z7604 u64 64) u128 128),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3982 u15 15) u72 72) u79 79),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1203,(R Z4806 u72 72),Z1203,Z1203⟩,⟨Z2001,Z6014,Z2001,Z2001⟩,⟨(R (R Z2888 u118 118) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z2888 u118 118) u128 128),(R (R Z2888 u118 118) u128 128)⟩⟩,⟨⟨Z357,(R (R Z4212 u15 15) u79 79),Z357,Z357⟩,⟨Z1375,Z5158,Z1375,Z1375⟩,⟨(R u44 Z2248 44),Z6220,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3049,Z7143,Z3049,Z3049⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4436,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R (R Z5277 u15 15) u79 79) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2470 80),(R Z6476 u118 118),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3385,(R (R Z7387 u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4636 u103 103),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u100 Z1749 100),Z5580,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u100 Z2660 100),(R (R Z6706 u64 64) u128 128),(R u100 Z2660 100),(R u100 Z2660 100)⟩,⟨Z3680,Z7661,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z4020 u72 72) u103 103),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1231,(R Z4831 u72 72),Z1231,Z1231⟩,⟨(R Z2056 u36 36),Z6068,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2953,(R Z7028 u118 118),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4236 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1408,(R (R Z5215 u15 15) u79 79),Z1408,Z1408⟩,⟨(R u109 Z2313 109),(R Z6276 u118 118),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7203,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4486,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5293 u15 15) u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),Z6528,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3498,Z7503,Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1076 93),Z4666,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u100 Z1847 100),Z5657,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2720 113),(R (R Z6747 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3762,Z7710,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R (R Z7731 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1091,Z4679,Z1091,Z1091⟩,⟨(R u100 Z1856 100),Z5700,(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2749,Z6762,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z227 65),(R Z4034 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1240 84),(R Z4846 u72 72),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6084 u118 118),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2970,Z7039,Z2970,Z2970⟩⟩,⟨⟨Z465,(R (R Z4242 u15 15) u79 79),Z465,Z465⟩,⟨Z1413,(R (R Z5220 u15 15) u79 79),Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R (R Z6292 u64 64) u128 128),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7224,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4507,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1535 93),(R (R Z5298 u15 15) u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,Z7512,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3829,Z7804,Z35⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨Z1924,(R Z5824 u103 103),Z1924,Z1924⟩,⟨Z2822,(R (R Z6862 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨Z281,Z4136,Z281,Z281⟩,⟨Z1316,(R Z4886 u72 72),Z1316,Z1316⟩,⟨Z2172,Z6134,Z2172,Z2172⟩,⟨Z2996,Z7064,Z2996,Z2996⟩⟩,⟨⟨(R Z509 u76 76),Z4336,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u84 Z1448 84),(R (R (R Z5239 u15 15) u79 79) u103 103),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u45 Z2336 45),Z6402,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3232 u64 64),(R (R Z7292 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z936,Z4550,Z936,Z936⟩,⟨(R Z1627 u16 16),Z5422,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2576 49),Z6580,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3589,(R (R Z7556 u64 64) u128 128),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R (R Z7850 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1190,(R (R (R Z4779 u15 15) u72 72) u79 79),Z1190,Z1190⟩,⟨(R Z1973 u118 118),Z5962,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2852,(R Z6927 u118 118),Z2852,Z2852⟩⟩,⟨⟨Z307,(R (R Z4196 u15 15) u79 79),Z307,Z307⟩,⟨Z1353,(R (R Z5070 u15 15) u79 79),Z1353,Z1353⟩,⟨Z2232,Z6182,Z2232,Z2232⟩,⟨Z3033,Z7114,Z3033,Z3033⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4406,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u93 Z1486 93),(R (R Z5256 u15 15) u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2384 45),(R (R Z6446 u64 64) u128 128),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3328,Z7345,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1019 84),Z4616,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5538,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,Z7633,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3992 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1211,(R Z4813 u72 72),Z1211,Z1211⟩,⟨Z2034,Z6038,Z2034,Z2034⟩,⟨(R u49 Z2895 49),(R (R Z6991 u64 64) u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z366,(R (R (R Z4223 u15 15) u79 79) u103 103),Z366,Z366⟩,⟨Z1390,Z5172,Z1390,Z1390⟩,⟨(R u44 (R u12 Z2258 12) 44),Z6238,(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u44 Z3060 44),(R (R Z7162 u64 64) u128 128),(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R Z694 u16 16),Z4454,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),(R (R Z5282 u15 15) u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2505 49),(R (R Z6489 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z1035 84),(R Z4646 u103 103),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1756,Z5586,Z1756,Z1756⟩,⟨(R u100 Z2666 100),Z6715,(R u100 Z2666 100),(R u100 Z2666 100)⟩,⟨Z3689,Z7674,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,Z7744,(R u65 Z22 65)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨(R (R u100 Z1865 100) u108 108),Z5740,(R (R u100 Z1865 100) u108 108),(R (R u100 Z1865 100) u108 108)⟩,⟨Z2787,Z6768,Z2787,Z2787⟩⟩,⟨⟨Z247,(R Z4039 u72 72),Z247,Z247⟩,⟨Z1254,(R Z4856 u72 72),Z1254,Z1254⟩,⟨(R u109 Z2115 109),(R (R Z6100 u64 64) u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2982,Z7045,Z2982,Z2982⟩⟩,⟨⟨Z476,(R (R Z4247 u15 15) u79 79),Z476,Z476⟩,⟨(R u12 Z1419 12),(R (R Z5224 u15 15) u79 79),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2322 109),Z6358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7244,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1555 29),(R (R Z5302 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R Z6550 u118 118),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,Z7520,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R (R (R Z7811 u64 64) u118 118) u128 128),(R u1 Z39 1)⟩,⟨Z1158,(R (R Z4760 u72 72) u103 103),Z1158,Z1158⟩,⟨Z1940,(R Z5835 u103 103),Z1940,Z1940⟩,⟨Z2835,(R (R Z6882 u64 64) u128 128),Z2835,Z2835⟩⟩,⟨⟨Z291,Z4146,Z291,Z291⟩,⟨Z1327,(R Z4901 u72 72),Z1327,Z1327⟩,⟨(R Z2184 u108 108),Z6148,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3005,Z7082,Z3005,Z3005⟩⟩,⟨⟨(R u12 Z522 12),Z4350,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u84 Z1457 84),(R (R Z5243 u15 15) u79 79),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u109 Z2356 109),Z6412,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,Z7311,Z3237,Z3237⟩⟩,⟨⟨(R Z958 u20 20),Z4595,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5439,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2586 49),Z6592,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3596,Z7567,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨Z1195,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1195,Z1195⟩,⟨Z1983,Z5982,Z1983,Z1983⟩,⟨(R Z2862 u64 64),Z6956,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4202 u15 15) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1357,Z5111,Z1357,Z1357⟩,⟨(R Z2237 u108 108),Z6192,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3041,Z7122,Z3041,Z3041⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4416,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u93 Z1490 93),(R (R Z5261 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2396 45),Z6456,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3339,Z7362,Z3339,Z3339⟩⟩,⟨⟨(R u84 Z1023 84),(R Z4623 u103 103),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2626,(R Z6676 u118 118),Z2626,Z2626⟩,⟨Z3645,Z7641,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4002 u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1221,(R Z4821 u72 72),Z1221,Z1221⟩,⟨Z2044,Z6052,Z2044,Z2044⟩,⟨(R u113 Z2933 113),Z7001,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4228 u15 15) u79 79),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1395,Z5189,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z6248,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3067,(R (R Z7172 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨(R u80 Z709 80),Z4462,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5286 u15 15) u79 79) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2509 113),Z6496,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3458,Z7495,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z1039 84),Z4652,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1788 u36 36),Z5605,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u100 Z2671 100),(R Z6726 u118 118),(R u100 Z2671 100),(R u100 Z2671 100)⟩,⟨Z3735,(R (R Z7684 u64 64) u128 128),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3803,(R (R Z7767 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1117,Z4716,Z1117,Z1117⟩,⟨(R (R u100 Z1869 100) u108 108),Z5752,(R (R u100 Z1869 100) u108 108),(R (R u100 Z1869 100) u108 108)⟩,⟨Z2797,(R (R Z6778 u64 64) u128 128),Z2797,Z2797⟩⟩,⟨⟨Z259,(R Z4046 u72 72),Z259,Z259⟩,⟨(R u93 Z1286 93),(R Z4871 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),Z6114,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2987,Z7050,Z2987,Z2987⟩⟩,⟨⟨Z495,(R (R Z4252 u15 15) u79 79),Z495,Z495⟩,⟨Z1426,(R (R Z5229 u15 15) u79 79),Z1426,Z1426⟩,⟨(R u109 Z2326 109),Z6368,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),Z7268,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4531,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1568 29),(R (R Z5306 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z6558,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3545,(R (R Z7530 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R Z7833 u118 118),(R u1 Z44 1)⟩,⟨Z1171,(R (R (R Z4770 u15 15) u72 72) u79 79),Z1171,Z1171⟩,⟨Z1948,Z5847,Z1948,Z1948⟩,⟨(R Z2839 u103 103),Z6891,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z295 u72 72),Z4162,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1335,(R (R Z5059 u15 15) u79 79),Z1335,Z1335⟩,⟨(R Z2188 u108 108),Z6156,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z7092,Z3018,Z3018⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4362,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1471 29),(R (R Z5247 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),Z6428,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3260 u128 128),Z7328,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u84 Z968 84),Z4604,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u80 Z1644 80),Z5474,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2590 49),(R Z6612 u118 118),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,Z7580,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3946,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1199,(R Z4802 u72 72),Z1199,Z1199⟩,⟨Z1998,Z5998,Z1998,Z1998⟩,⟨Z2872,Z6971,Z2872,Z2872⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z4208 u15 15) u79 79),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1368,Z5122,Z1368,Z1368⟩,⟨(R u44 Z2243 44),Z6202,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3046,(R (R Z7136 u64 64) u128 128),Z3046,Z3046⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4427,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5265 u15 15) u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2433 u79 79) u103 103),Z6464,(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3357,Z7375,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1027 84),(R Z4632 u103 103),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1733 u36 36),Z5576,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R (R Z2652 u20 20) u36 36),Z6692,(R (R Z2652 u20 20) u36 36),(R (R Z2652 u20 20) u36 36)⟩,⟨Z3672,Z7652,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4015 u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1226 u20 20),(R Z4825 u72 72),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R Z2051 u36 36),Z6062,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4233 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R (R Z5211 u15 15) u79 79),Z1405,Z1405⟩,⟨(R u45 Z2305 45),Z6260,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3082,Z7185,Z3082,Z3082⟩⟩,⟨⟨Z722,Z4468,Z722,Z722⟩,⟨(R u93 Z1527 93),(R (R (R Z5290 u15 15) u79 79) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2513 113),(R Z6516 u118 118),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3493,(R (R Z7500 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u29 Z1044 29),Z4662,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1811,Z5638,Z1811,Z1811⟩,⟨(R u49 Z2682 49),Z6736,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3758,(R (R Z7704 u64 64) u128 128),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3823,(R (R Z7786 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z1144 u118 118),Z4723,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R u109 Z1905 109),(R Z5795 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2815,(R (R Z6828 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z263,(R (R Z4123 u15 15) u79 79),Z263,Z263⟩,⟨(R u93 Z1299 93),(R (R Z4879 u72 72) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u44 Z2151 44),Z6124,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2992,Z7056,Z2992,Z2992⟩⟩,⟨⟨Z505,Z4319,Z505,Z505⟩,⟨(R u84 Z1441 84),(R (R Z5233 u15 15) u79 79),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2332 45),Z6392,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u128 128),(R Z7284 u118 118),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u84 Z923 84),Z4543,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1590 93),(R (R Z5310 u15 15) u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),(R (R Z6568 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,Z7537,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R (R Z7842 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1181,(R (R (R Z4775 u15 15) u72 72) u79 79),Z1181,Z1181⟩,⟨Z1963,Z5870,Z1963,Z1963⟩,⟨Z2844,(R (R Z6900 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R Z299 u72 72),Z4180,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1347,(R (R (R Z5065 u15 15) u79 79) u103 103),Z1347,Z1347⟩,⟨(R u44 Z2199 44),(R (R Z6166 u64 64) u128 128),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3029,Z7098,Z3029,Z3029⟩⟩,⟨⟨(R u12 Z567 12),Z4388,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1477 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2364 109),Z6436,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,Z7339,Z3318,Z3318⟩⟩,⟨⟨Z988,Z4610,Z988,Z988⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨(R u113 Z2604 113),(R (R Z6625 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3620,(R Z7607 u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1204,(R Z4808 u72 72),Z1204,Z1204⟩,⟨Z2002,(R (R Z6026 u64 64) u128 128),Z2002,Z2002⟩,⟨(R Z2889 u118 118),Z6984,(R Z2889 u118 118),(R Z2889 u118 118)⟩⟩,⟨⟨Z359,(R (R Z4218 u15 15) u79 79),Z359,Z359⟩,⟨Z1380,(R Z5167 u103 103),Z1380,Z1380⟩,⟨(R u44 (R u12 Z2249 12) 44),Z6222,(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3050,(R (R Z7144 u64 64) u128 128),Z3050,Z3050⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4439 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z5278 u15 15) u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2476 80),Z6478,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3395,(R (R (R Z7391 u64 64) u118 118) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1031 84),(R Z4638 u103 103),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u100 Z1750 100),Z5581,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u100 Z2662 100),(R (R Z6708 u64 64) u128 128),(R u100 Z2662 100),(R u100 Z2662 100)⟩,⟨Z3682,(R Z7662 u118 118),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4023 u72 72),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1232 84),(R Z4835 u72 72),(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u100 Z2067 100),Z6070,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2958,(R (R (R Z7030 u64 64) u118 118) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4237 u15 15) u79 79),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1409,(R (R Z5216 u15 15) u79 79),Z1409,Z1409⟩,⟨(R u109 Z2314 109),Z6280,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7204,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4494,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1531 93),(R (R Z5294 u15 15) u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2517 113),(R (R Z6529 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,Z7506,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1077 93),Z4668,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1848 100),Z5660,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2726 113),Z6748,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3763,(R (R Z7711 u64 64) u128 128),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27171 ok27171)
