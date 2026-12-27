import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s30990 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14093884496544902529086) (lf 7969930296323065118788) (lf 57349)) (node (lf 15772000427) (lf 1335360) (lf 15772000427) (lf 15772000427)) (node (lf 57730333745161) (lf 138546787123216) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040927463) (lf 138546787287104) (lf 16040927463) (lf 16040927463))) (node (node (lf 22541129293829) (lf 3326245) (lf 22541129293829) (lf 22541129293829)) (node (lf 31339638464533) (lf 1116982328389730334) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192721) (lf 136350985551916) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091565) (lf 1130511268139532302) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1204243) (lf 3424599) (lf 1204243) (lf 1204243)) (node (lf 35737953558569) (lf 1144013272338382900) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354476007638) (lf 16912449620) (lf 136354476007638) (lf 136354476007638)) (node (lf 16443662515) (lf 972885279906660420) (lf 16443662515) (lf 16443662515))) (node (node (lf 8191210140077751713934) (lf 3441023) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341871) (lf 1008923977362178134) (lf 8523341871) (lf 8523341871)) (node (lf 1843423) (lf 1135019264605519912) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968363702) (lf 8707601870102859120652) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1597575) (lf 16712081633) (lf 1597575) (lf 1597575)) (node (lf 11611185293) (lf 15033172003) (lf 11611185293) (lf 11611185293)) (node (lf 1663051) (lf 109961632350236) (lf 1663051) (lf 1663051)) (node (lf 108807751456828358694338600) (lf 1117004865827668044) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7453250302387237781643) (lf 3277107) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 117658683621416) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134419) (lf 12080119860) (lf 14430134419) (lf 14430134419)) (node (lf 69826572574767) (lf 1130538756333289492) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182981046450943836164) (lf 3473761) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 499739) (lf 117653516083264) (lf 499739) (lf 499739)) (node (lf 2056415) (lf 139654889193596) (lf 2056415) (lf 2056415)) (node (lf 112434528969722038816768052) (lf 972891879123910736) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1351717) (lf 94562496643088) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1144037459110920259) (lf 581699) (lf 581699)) (node (lf 1925349) (lf 94563637657644) (lf 1925349) (lf 1925349)) (node (lf 13872496543863466164312) (lf 882783596988366862) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 4630683653) (lf 4630683653)) (node (lf 11745452199) (lf 17046683683) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114897932) (lf 112160789856286) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315742795) (lf 1130493675550572552) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049483) (lf 3473729) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258007) (lf 1008900885470511148) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 131953610063926) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040911023) (lf 1130522264732368932) (lf 16040911023) (lf 16040911023))) (node (node (lf 118208171532435) (lf 3195245) (lf 118208171532435) (lf 118208171532435)) (node (lf 1466523) (lf 1080973874818842696) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 9150548916650155622428) (lf 8389369885) (lf 8389369885)) (node (lf 66528440377399) (lf 1130537662727225452) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 88859811120682653817520134) (lf 123156241842192) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907571875973) (lf 11543085072) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 7379508373079091216430) (lf 7315726437) (lf 7315726437)) (node (lf 16712114361) (lf 7674728330355460833316) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 1966252) (lf 783715955963707422) (lf 1966252) (lf 1966252)) (node (lf 130856783577290) (lf 14362001448) (lf 130856783577290) (lf 130856783577290)) (node (lf 68727060930637) (lf 1130538755527983112) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9961448981879698046982) (lf 3408201) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 100617327796375) (lf 1135002774548742190) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 123158724870216) (lf 53332287348821) (lf 53332287348821)) (node (lf 16175194345) (lf 138001057890360) (lf 16175194345) (lf 16175194345))) (node (node (lf 10478164998020038606868) (lf 3309943) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 1117004868713644108) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 900819985864507432) (lf 1843423) (lf 1843423)) (node (lf 136905775538391) (lf 882780298453483528) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 57727112241161) (lf 1335336) (lf 57727112241161) (lf 57727112241161)) (node (lf 40136939708425) (lf 112155286634512) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 9150485879449511854132) (lf 15906676901) (lf 15906676901)) (node (lf 2056427) (lf 8560172056890246201400) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 155655) (lf 17114783983) (lf 972891874627551302) (lf 155655)) (node (lf 1417261) (lf 13423370312) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1080973869248479248) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1135043453861691456) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205152082650513412) (lf 3309863) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 93091568025198314593337380) (lf 1144003926154002462) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 100067235512366) (lf 16174948557) (lf 16174948557)) (node (lf 130307497500845) (lf 1130485979774369812) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5570224147) (lf 3277145) (lf 5570224147) (lf 5570224147)) (node (lf 66524816023605) (lf 1008906383028650038) (lf 66524816023605) (lf 66524816023605)) (node (lf 761883) (lf 136353804124246) (lf 761883) (lf 761883)) (node (lf 9224480056519836713138) (lf 1130534361507938372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15033680028) (lf 1335363) (lf 15033680028) (lf 15033680028)) (node (lf 17114325175) (lf 1117010363385823299) (lf 17114325175) (lf 17114325175)) (node (lf 15101272273) (lf 138546787287080) (lf 15101272273) (lf 15101272273)) (node (lf 9372058511608756486326) (lf 8707691942095406694412) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1335443) (lf 139654890127584) (lf 1335443) (lf 1335443)) (node (lf 15906218125) (lf 16107044899) (lf 15906218125) (lf 15906218125)) (node (lf 1925323) (lf 123155772080156) (lf 1925323) (lf 1925323)) (node (lf 136905372803301) (lf 9150593979034708475980) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 24740957888523) (lf 3359031) (lf 24740957888523) (lf 24740957888523)) (node (lf 134702322458773) (lf 136352529055784) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327403610181) (lf 117659824472116) (lf 64327403610181) (lf 64327403610181)) (node (lf 13503521126143666995246) (lf 1130511268676403222) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 85771907383428) (lf 3162467) (lf 85771907383428) (lf 85771907383428)) (node (lf 516123) (lf 131952334995520) (lf 516123) (lf 516123)) (node (lf 2056395) (lf 7895990175650529263644) (lf 2056395) (lf 2056395)) (node (lf 139104933028021) (lf 1130534362313244752) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 88255274414891845003001860) (lf 10939269136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1135039058432458864) (lf 1663171) (lf 1663171)) (node (lf 1925351) (lf 8855337969871575646252) (lf 1925351) (lf 1925351)) (node (lf 16712130805) (lf 1071934784022298638) (lf 16712130805) (lf 16712130805)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 16040452263) (lf 774708756574732316) (lf 16040452263) (lf 16040452263)) (node (lf 130306155323533) (lf 131951999451166) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726091) (lf 1130511267736879112) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3178821) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104730989123407855638) (lf 1116987273641484332) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441748119) (lf 13422362688) (lf 119311441748119) (lf 119311441748119)) (node (lf 62129856946281) (lf 1130537657895387172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 819742003734659206) (lf 3285391) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9224227824150015983770) (lf 1144024264971190339) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 7379481342685233922078) (lf 16980353229) (lf 16980353229)) (node (lf 69826975260759) (lf 6125057697579801018376) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 127005338427527) (lf 136347495456784) (lf 127005338427527) (lf 127005338427527)) (node (lf 8412634141899923931268) (lf 524304) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 1135002771931004974) (lf 7852630117) (lf 7852630117)) (node (lf 16712016089) (lf 8707800041680603316260) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 4764917767) (lf 3326231) (lf 4764917767) (lf 4764917767)) (node (lf 7717969971) (lf 89620801388574) (lf 7717969971) (lf 7717969971)) (node (lf 130856783577230) (lf 16912449576) (lf 130856783577230) (lf 130856783577230)) (node (lf 68726792429613) (lf 1130504670935449612) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 96217938911367) (lf 3375437) (lf 96217938911367) (lf 96217938911367)) (node (lf 135802505322663) (lf 900827139937992756) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769431) (lf 139651399532616) (lf 66526963769431) (lf 66526963769431)) (node (lf 16175177961) (lf 1130531062167699512) (lf 16175177961) (lf 16175177961))) (node (node (lf 12684861581) (lf 3187075) (lf 12684861581) (lf 12684861581)) (node (lf 16980091053) (lf 117660831105108) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 131948912050216) (lf 14967038111) (lf 14967038111)) (node (lf 140204444672183) (lf 936823494653034504) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 57728185999369) (lf 11543273516) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745223) (lf 95661806960656) (lf 57730333745223) (lf 57730333745223)) (node (lf 9003074085041038983332) (lf 1008905279020630068) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 14020088513050675216444) (lf 8560226100085774745656) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1106053) (lf 17114833137) (lf 8560262142076933308496) (lf 1106053)) (node (lf 11068532865973856059428) (lf 13691805772) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668971721) (lf 131948912214032) (lf 128107668971721) (lf 128107668971721)) (node (lf 66528037642341) (lf 1080973869248577608) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 109960357789828) (lf 3244331) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740197) (lf 100066497314856) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085556937) (lf 11677630510) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 1130511268542185492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 3391835) (lf 12013723795) (lf 12013723795)) (node (lf 136901614297269) (lf 1135007172595253302) (lf 136901614297269) (lf 136901614297269)) (node (lf 778267) (lf 136354475212896) (lf 778267) (lf 778267)) (node (lf 68727329415253) (lf 138002668585030) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 303139) (lf 1335312) (lf 303139) (lf 303139)) (node (lf 1441187619047702584) (lf 1144031961552699459) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 942181) (lf 7379481350381815316524) (lf 942181) (lf 942181)) (node (lf 66528440393785) (lf 8707836057283482812428) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 872488965) (lf 3195139) (lf 872488965) (lf 872488965)) (node (lf 1433647) (lf 16643981347) (lf 1433647) (lf 1433647)) (node (lf 59928820162629) (lf 139648446742556) (lf 59928820162629) (lf 59928820162629)) (node (lf 9150666052579048063176) (lf 1135030259721961556) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42332338626565) (lf 3359035) (lf 42332338626565) (lf 42332338626565)) (node (lf 9002839869819446395028) (lf 783720897659125804) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102762974726248130400632900) (lf 138550545711156) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114734831) (lf 1130494776941264932) (lf 17114734831) (lf 17114734831))) (node (node (lf 30238650327059) (lf 3309923) (lf 30238650327059) (lf 30238650327059)) (node (lf 1564861) (lf 138546787147840) (lf 1564861) (lf 1564861)) (node (lf 6510321741) (lf 9150395794262824747036) (lf 6510321741) (lf 6510321741)) (node (lf 9298276040563618513076) (lf 1130533263338471512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 125906229436549) (lf 112161125400592) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 1135043458626453624) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990891) (lf 1080958476085788716) (lf 1990891) (lf 1990891)) (node (lf 16712130793) (lf 7674584207470803320854) (lf 16712130793) (lf 16712130793)))) (node (node (node (lf 13221601413) (lf 3326217) (lf 13221601413) (lf 13221601413)) (node (lf 131403384938639) (lf 107212853379100) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 11543085096) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1941613) (lf 972852292208517128) (lf 1941613) (lf 1941613))) (node (node (lf 918828891447050372) (lf 3293509) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957911) (lf 819750794189783086) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 15033172032) (lf 135804653068439) (lf 135804653068439)) (node (lf 13577312605488510992464) (lf 91269867552806) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 963870386419851398) (lf 3408241) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362575901) (lf 112155823800387) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 963857187447930910) (lf 1826911) (lf 1826911)) (node (lf 69826975162423) (lf 6789149491433807593480) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1035923583015338118) (lf 139646432993296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027664485213765386246) (lf 14362001424) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564517) (lf 963865983540953134) (lf 7852564517) (lf 7852564517)) (node (lf 9187586568371679461560) (lf 7674674288259443916838) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 11208302727) (lf 11208302727)) (node (lf 16308936883) (lf 89620801552414) (lf 16308936883) (lf 16308936883)) (node (lf 62127843418185) (lf 100067101294636) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057873101) (lf 1130517865075179532) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 783713206178758790) (lf 3539277) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925142) (lf 963869287243235380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769417) (lf 131955086458956) (lf 66526963769417) (lf 66526963769417)) (node (lf 16175145169) (lf 1130538758749208632) (lf 16175145169) (lf 16175145169))) (node (node (lf 1302559) (lf 3416479) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 131948912214083) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1080973869248479272) (lf 1843297) (lf 1843297)) (node (lf 140204310421719) (lf 7969930263337716285448) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10920940896786378440712) (lf 11677491246) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 57729796874309) (lf 1116991671687872528) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047274567) (lf 9298167918430513791028) (lf 7047274567) (lf 7047274567)) (node (lf 16980484285) (lf 9076734934150581715000) (lf 16980484285) (lf 16980484285))))) (node (node (node (node (lf 1597573) (lf 17114734817) (lf 9076843033735778336848) (lf 1597573)) (node (lf 11611234469) (lf 14362001443) (lf 11611234469) (lf 11611234469)) (node (lf 972891882211803272) (lf 95667980976156) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 66527500509225) (lf 9298239987019668127816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739467) (lf 3457325) (lf 1006739467) (lf 1006739467)) (node (lf 134702322573477) (lf 112155286634531) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 136351119769646) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 1130531059751780372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 46732801122323) (lf 3318163) (lf 46732801122323) (lf 46732801122323)) (node (lf 16644513974) (lf 112155286855744) (lf 16644513974) (lf 16644513974)) (node (lf 1810635) (lf 138554572243056) (lf 1810635) (lf 1810635)) (node (lf 66528305913909) (lf 138004547862598) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1351843) (lf 86865915133968) (lf 1351843) (lf 1351843)) (node (lf 175926223028280) (lf 1080987068958376032) (lf 175926223028280) (lf 175926223028280)) (node (lf 843843) (lf 810742496564248620) (lf 843843) (lf 843843)) (node (lf 66528306077785) (lf 675618014128947214) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1409392645) (lf 3293443) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 16912449571) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114947140) (lf 98966650126366) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1117024664621465800) (lf 9298240000213807661152) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 42334217805837) (lf 3350935) (lf 42334217805837) (lf 42334217805837)) (node (lf 31339772698647) (lf 94562496806956) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426915254343) (lf 112162400469046) (lf 65426915254343) (lf 65426915254343)) (node (lf 140203773485231) (lf 137999715713060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256632915856606773254) (lf 3260777) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564851) (lf 918844280247222307) (lf 1564851) (lf 1564851)) (node (lf 8389369941) (lf 9298059818845317169180) (lf 8389369941) (lf 8389369941)) (node (lf 1135043461982748852) (lf 1130533264412213352) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1026919682161262724) (lf 13086916624) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 97926681079912863791333380) (lf 1144052854756982908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990819) (lf 9150593961442522431532) (lf 1990819) (lf 1990819)) (node (lf 136905775456441) (lf 7674593222366639472676) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 7231862348606289805445) (lf 3457297) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 16107552940) (lf 1116978477548462108) (lf 16107552940) (lf 16107552940)) (node (lf 8707854109071898083468) (lf 524328) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792478765) (lf 1130531058946473992) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 17043571204103) (lf 3227975) (lf 17043571204103) (lf 17043571204103)) (node (lf 135802505339063) (lf 918829986596020270) (lf 135802505339063) (lf 135802505339063)) (node (lf 1108004270019068054) (lf 17046683712) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 132507192107241) (lf 1130533259983028262) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1302683) (lf 3228021) (lf 1302683) (lf 1302683)) (node (lf 8389107765) (lf 1008918477656555596) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 900815587817930792) (lf 8523604055) (lf 8523604055)) (node (lf 113039213253971786519461942) (lf 7231952413996934955016) (lf 113039213253971786519461942) (lf 113039213253971786519461942))) (node (node (lf 22542605918217) (lf 13087506460) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 16912449552) (lf 1646665) (lf 1646665)) (node (lf 15638241477) (lf 1116991671687970868) (lf 15638241477) (lf 15638241477)) (node (lf 1007731) (lf 8781478932684030279718) (lf 1007731) (lf 1007731)))) (node (node (node (lf 747680011046158471) (lf 3473695) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1482805) (lf 1008895937332641822) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 11543412780) (lf 62127843418129) (lf 62127843418129)) (node (lf 130307900154029) (lf 1130533258238197772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44531361882121) (lf 3391829) (lf 44531361882121) (lf 44531361882121)) (node (lf 1515577) (lf 1080962877555081268) (lf 1515577) (lf 1515577)) (node (lf 136904298930391) (lf 14362001492) (lf 136904298930391) (lf 136904298930391)) (node (lf 7986896947) (lf 936856485035114564) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671546511) (lf 3539325) (lf 10671546511) (lf 10671546511)) (node (lf 4228309039) (lf 139648916504660) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 112155823800360) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 140204310323383) (lf 9076770936559321677832) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7181033515) (lf 13087703092) (lf 7181033515) (lf 7181033515)) (node (lf 57729259970569) (lf 109955995140112) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 1144024264971190336) (lf 7449927719) (lf 7449927719)) (node (lf 2089087) (lf 9003083065844430651448) (lf 2089087) (lf 2089087)))))) (node (node (node (node (node (lf 90117) (lf 14093884496544902398014) (lf 8560226106682844512324) (lf 90117)) (node (lf 11745452171) (lf 548928) (lf 11745452171) (lf 11745452171)) (node (lf 99135754527527676485877828) (lf 139646432968720) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577798375) (lf 139646433132608) (lf 16577798375) (lf 16577798375))) (node (node (lf 40134926016521) (lf 3162407) (lf 40134926016521) (lf 40134926016521)) (node (lf 64325255864357) (lf 1116999920575774750) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716465226405969936) (lf 138550008840236) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507057627309) (lf 85221681184782) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1543675923) (lf 3490135) (lf 1543675923) (lf 1543675923)) (node (lf 66524816023607) (lf 100066497396790) (lf 66524816023607) (lf 66524816023607)) (node (lf 136354476007624) (lf 17046683732) (lf 136354476007624) (lf 136354476007624)) (node (lf 16577880275) (lf 1130522266879852612) (lf 16577880275) (lf 16577880275))) (node (node (lf 15100797085) (lf 3473791) (lf 15100797085) (lf 15100797085)) (node (lf 8523341855) (lf 1080981565829988419) (lf 8523341855) (lf 8523341855)) (node (lf 15101305049) (lf 1144026463994478632) (lf 15101305049) (lf 15101305049)) (node (lf 9372063017957968232630) (lf 6789149493632830849036) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1204363) (lf 1144052860462170336) (lf 1204363) (lf 1204363)) (node (lf 15906218149) (lf 15033720928) (lf 15906218149) (lf 15906218149)) (node (lf 12175328511995280900106) (lf 112160655638556) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 136905372803303) (lf 1135019264605585484) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1155085) (lf 3326259) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 117660831105064) (lf 134702591025317) (lf 134702591025317)) (node (lf 16309182611) (lf 109963242962996) (lf 16309182611) (lf 16309182611)) (node (lf 69826438324271) (lf 1130493676490096662) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10182981059645083369476) (lf 3490145) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1007677) (lf 123156241842240) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 7895918118056491204636) (lf 1728715) (lf 1728715)) (node (lf 136905641320629) (lf 1130522267685158992) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 29140078370853) (lf 95662008287248) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 1144037463741677664) (lf 614467) (lf 614467)) (node (lf 1990885) (lf 1135001672419377196) (lf 1990885) (lf 1990885)) (node (lf 13872496543863466164280) (lf 936826793187917838) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 11745452175) (lf 17046986878) (lf 11745452175) (lf 11745452175)) (node (lf 130305886871749) (lf 10603888670) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960523) (lf 1130494775062216712) (lf 7449960523) (lf 7449960523))) (node (node (lf 112710479093899) (lf 3506497) (lf 112710479093899) (lf 112710479093899)) (node (lf 65424633159703) (lf 1008913530458210348) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151174) (lf 136351656640566) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718383) (lf 1130531060825522212) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488007) (lf 3244397) (lf 100615985488007) (lf 100615985488007)) (node (lf 2056371) (lf 1117002671837872200) (lf 2056371) (lf 2056371)) (node (lf 15101305037) (lf 9371909845535072895004) (lf 15101305037) (lf 15101305037)) (node (lf 69827109511255) (lf 1130537662861443182) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 88859811120685952352403462) (lf 131948912074768) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125907840311429) (lf 11677319184) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852597349) (lf 8264961095818015064110) (lf 7852597349) (lf 7852597349)) (node (lf 136905641238745) (lf 936838887815823396) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 4764803079) (lf 3162391) (lf 4764803079) (lf 4764803079)) (node (lf 1466419) (lf 810737553727979550) (lf 1466419) (lf 1466419)) (node (lf 122059750981774) (lf 15033172008) (lf 122059750981774) (lf 122059750981774)) (node (lf 68727060930605) (lf 1130484879725854732) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 3457353) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968418983) (lf 1144009973803499566) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106603593) (lf 131954818023496) (lf 48934106603593) (lf 48934106603593)) (node (lf 1974511) (lf 1130517868027969592) (lf 1974511) (lf 1974511))) (node (node (lf 10478164998020038606860) (lf 3424633) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 1135019269370642508) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 918834384642424872) (lf 17114603743) (lf 17114603743)) (node (lf 136905775538359) (lf 7674728314962298044424) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 31338833158153) (lf 548904) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852103) (lf 5637472272) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547845) (lf 9298059832039456702516) (lf 16443547845) (lf 16443547845)) (node (lf 2072701) (lf 936849882932101176) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 548871) (lf 17114718399) (lf 1044949469739221062) (lf 548871)) (node (lf 59926403964965) (lf 13690830883) (lf 59926403964965) (lf 59926403964965)) (node (lf 128107668906181) (lf 112155823800336) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 8855355999663247949896) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205152083120300038) (lf 3326247) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 93091568025198314593337364) (lf 1144021518340046878) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 11677466670) (lf 15101206729) (lf 15101206729)) (node (lf 139104127393965) (lf 1130493676355878932) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 3293529) (lf 10134659219) (lf 10134659219)) (node (lf 66524279119913) (lf 1008913531129298998) (lf 66524279119913) (lf 66524279119913)) (node (lf 778323) (lf 138552827412566) (lf 778323) (lf 778323)) (node (lf 2007157) (lf 1130537660042870852) (lf 2007157) (lf 2007157))) (node (node (lf 1835166) (lf 112161125400643) (lf 1835166) (lf 1835166)) (node (lf 12819226783) (lf 1135024764781297750) (lf 12819226783) (lf 12819226783)) (node (lf 1843417) (lf 1117010363385823272) (lf 1843417) (lf 1843417)) (node (lf 2039929) (lf 7969876222341210996748) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597587) (lf 139654621692128) (lf 1597587) (lf 1597587)) (node (lf 130304812884133) (lf 16107462768) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 131951865233436) (lf 1663115) (lf 1663115)) (node (lf 132506789388489) (lf 1080981565829988436) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143932939) (lf 3424567) (lf 42333143932939) (lf 42333143932939)) (node (lf 6936804533563976614036) (lf 138549404860456) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972254741) (lf 123157382692916) (lf 48933972254741) (lf 48933972254741)) (node (lf 13503584176538450182190) (lf 1130531059885998102) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 98966046916740) (lf 3195235) (lf 98966046916740) (lf 98966046916740)) (node (lf 1007679) (lf 131948912074816) (lf 1007679) (lf 1007679)) (node (lf 9224371956932425629850) (lf 9297942725255005323292) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641205941) (lf 1130537660848177232) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 88255274414894044026257412) (lf 4496818192) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1728707) (lf 1135039055815114819) (lf 1728707) (lf 1728707)) (node (lf 1990887) (lf 918828887621337132) (lf 1990887) (lf 1990887)) (node (lf 136905775554793) (lf 1107963581578133518) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 13221568645) (lf 3178761) (lf 13221568645) (lf 13221568645)) (node (lf 12819226767) (lf 89620667170844) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629957) (lf 136350046027806) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 85221278531592) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3195205) (lf 112711552966797) (lf 112711552966797)) (node (lf 93696104703966975552176150) (lf 1135001675037114412) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610110881943) (lf 13690830912) (lf 122610110881943) (lf 122610110881943)) (node (lf 62129856946257) (lf 1130538757407031332) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 963857191810515078) (lf 3309935) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1548349) (lf 1144024269602144328) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 7379508364282998194206) (lf 14832738461) (lf 14832738461)) (node (lf 69826975260727) (lf 6789140484234552836104) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 127005875298439) (lf 138549404860432) (lf 127005875298439) (lf 127005875298439)) (node (lf 1026930679425286276) (lf 13422362640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 900815588623450158) (lf 7315693637) (lf 7315693637)) (node (lf 16712016057) (lf 8781587017975575740452) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4765048839) (lf 3375389) (lf 4765048839) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 86865915412510) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130856783528078) (lf 17046683688) (lf 130856783528078) (lf 130856783528078)) (node (lf 68726792233005) (lf 1130511268005314572) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10671480967) (lf 3391821) (lf 10671480967) (lf 10671480967)) (node (lf 135801968320663) (lf 918833290969448500) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332425) (lf 13690896460) (lf 53332287332425) (lf 53332287332425)) (node (lf 1974509) (lf 1130533261190987832) (lf 1974509) (lf 1974509))) (node (node (lf 14832345229) (lf 3219847) (lf 14832345229) (lf 14832345229)) (node (lf 16980091037) (lf 123151745450051) (lf 16980091037) (lf 16980091037)) (node (lf 2089183) (lf 918844280247222312) (lf 2089183) (lf 2089183)) (node (lf 136905775440087) (lf 972852292208869384) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10920724715757726105608) (lf 13087637548) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 48933166964745) (lf 819754091852234768) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892455) (lf 1080962874132299828) (lf 1892455) (lf 1892455)) (node (lf 14020088513050138345532) (lf 8707800052675719594040) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1138821) (lf 17114833121) (lf 8707836094666878156880) (lf 1138821)) (node (lf 11068532857727317475340) (lf 1335380) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013001) (lf 138546787287056) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642313) (lf 9150548940839411433544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 109960357789828) (lf 3309867) (lf 109960357789828) (lf 109960357789828)) (node (lf 101716973740181) (lf 10939269160) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353741) (lf 117659421818926) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007368015970476) (lf 137998641971220) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161207443) (lf 3440987) (lf 14161207443) (lf 14161207443)) (node (lf 12416630964) (lf 1144014371850010678) (lf 12416630964) (lf 12416630964)) (node (lf 104576584825608356753915930) (lf 138553498501216) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329415221) (lf 118757658394694) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 319523) (lf 548880) (lf 319523) (lf 319523)) (node (lf 1441187619047702584) (lf 1144031966183538774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827459) (lf 9297942734051098345516) (lf 827459) (lf 827459)) (node (lf 66528440295513) (lf 9002983962463372509196) (lf 66528440295513) (lf 66528440295513)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 16644333688) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535388872717) (lf 10603528222) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117024664621465828) (lf 1144037459110920276) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 24740957921293) (lf 3391803) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857884217955877012) (lf 810742501865848876) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 139650057355316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735727) (lf 1130504672546062372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 47830836371475) (lf 3342691) (lf 47830836371475) (lf 47830836371475)) (node (lf 1548467) (lf 138551552344128) (lf 1548467) (lf 1548467)) (node (lf 8389402717) (lf 9297969746852769595420) (lf 8389402717) (lf 8389402717)) (node (lf 1135043461982863540) (lf 1130534362850115672) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 810742502000967812) (lf 112155286855696) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 46734412128261) (lf 1144050655733727352) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925315) (lf 8855401020266358947884) (lf 1925315) (lf 1925315)) (node (lf 16712130777) (lf 747680006213517334) (lf 16712130777) (lf 16712130777)))) (node (node (node (lf 11074183301) (lf 3195149) (lf 11074183301) (lf 11074183301)) (node (lf 8781505959233624260750) (lf 963877533110681628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 11677319208) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930667) (lf 972862740790706184) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828892453707908) (lf 3342661) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 135802102669491) (lf 95668450885678) (lf 135802102669491) (lf 135802102669491)) (node (lf 1108007568621101266) (lf 16107044928) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1657386792662171728) (lf 137999849930790) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 237595) (lf 3457393) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 112163272949836) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 9150548917749667250206) (lf 6510338135) (lf 6510338135)) (node (lf 69826975031351) (lf 7674593206973476683784) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1035927981061849222) (lf 139651063988240) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736542807803314182) (lf 15033171984) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6778560549) (lf 1135002771931168814) (lf 6778560549) (lf 6778560549)) (node (lf 2056315) (lf 7969822193439333613606) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10134610055) (lf 3522845) (lf 10134610055) (lf 10134610055)) (node (lf 12282388627) (lf 86867056287774) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 11543248940) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057873069) (lf 972862741059141644) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9346855575561) (lf 3244369) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076626847213796245654) (lf 963869282075697204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691900403601495457864) (lf 136353133035596) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1974481) (lf 107756837699611) (lf 1974481) (lf 1974481))) (node (node (lf 10551816850382935736334) (lf 3441021) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 131954482479188) (lf 4362592303) (lf 4362592303)) (node (lf 12986944728738600517712) (lf 1117002666804314152) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204310421687) (lf 8560226073697495678984) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1400875) (lf 13087653934) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 1135006070465789968) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 9298276004821570879540) (lf 7047274535) (lf 7047274535)) (node (lf 139104664527069) (lf 8781623057767711047736) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 1138823) (lf 16980582641) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 14362632278) (lf 11611234445) (lf 11611234445)) (node (lf 1044949476249731208) (lf 98966515908636) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807751488355205487820872) (lf 9298276015816687157320) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3522861) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573461) (lf 112161125400616) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 138550143057966) (lf 5839167571) (lf 5839167571)) (node (lf 62129856929839) (lf 1130533258775068692) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 46732801187861) (lf 3375457) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513972) (lf 112163272884288) (lf 16644513972) (lf 16644513972)) (node (lf 2056413) (lf 139654083887216) (lf 2056413) (lf 2056413)) (node (lf 68727329300565) (lf 138004682096710) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1368227) (lf 107212987154448) (lf 1368227) (lf 1368227)) (node (lf 175926223011896) (lf 1117015863829921888) (lf 175926223011896) (lf 175926223011896)) (node (lf 942147) (lf 8264952087519248678956) (lf 942147) (lf 942147)) (node (lf 66528306077753) (lf 7674584203072756809742) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 2483134469) (lf 2483134469)) (node (lf 11142328842320922066958) (lf 16912769148) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 100344237589254090412032012) (lf 100066161770526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1117024664621449416) (lf 138004682096667) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 80999653353768227677749252) (lf 3375425) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424767508519) (lf 94563637682220) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106488855) (lf 12214501430) (lf 48934106488855) (lf 48934106488855)) (node (lf 16040943791) (lf 936838892849070116) (lf 16040943791) (lf 16040943791))) (node (node (lf 10256777044238822162438) (lf 3309929) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1564843) (lf 918844288233209928) (lf 1564843) (lf 1564843)) (node (lf 6241820701) (lf 918820091528314908) (lf 6241820701) (lf 6241820701)) (node (lf 2023543) (lf 1130534363923857512) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 117658683621392) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 10469212176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1597603) (lf 9298167914032467279916) (lf 1597603) (lf 1597603)) (node (lf 136905775325369) (lf 8560036937906308562980) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1105927) (lf 3490065) (lf 1105927) (lf 1105927)) (node (lf 16107552940) (lf 1116999920441557020) (lf 16107552940) (lf 16107552940)) (node (lf 14027415695) (lf 13422362664) (lf 14027415695) (lf 14027415695)) (node (lf 68727060930661) (lf 1130533257969762312) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 25840603766799) (lf 3260743) (lf 25840603766799) (lf 25840603766799)) (node (lf 101717107859607) (lf 963865983540813870) (lf 101717107859607) (lf 101717107859607)) (node (lf 1108007568621101206) (lf 112163608428616) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 16175194349) (lf 1130534359494672422) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269907) (lf 3342709) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 1008918473160097859) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 819754091852234792) (lf 6376054815) (lf 6376054815)) (node (lf 113038991888536552793096246) (lf 828737102924939272) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 57727112241189) (lf 10940039198) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 17046683664) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241445) (lf 1135006070465888308) (lf 15638241445) (lf 15638241445)) (node (lf 2072827) (lf 9002839861568947552294) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 31339638579237) (lf 1080953531370700830) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192777) (lf 117659287601196) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057823949) (lf 1130537656284774412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1225023080250851340) (lf 3424597) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35737953558581) (lf 1080971125033140276) (lf 35737953558581) (lf 35737953558581)) (node (lf 136903762043081) (lf 15033172052) (lf 136903762043081) (lf 136903762043081)) (node (lf 111830139851395719213236274) (lf 1130517868833275972) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12819095703) (lf 3359103) (lf 12819095703) (lf 12819095703)) (node (lf 4228309023) (lf 139646433132611) (lf 4228309023) (lf 4228309023)) (node (lf 1585320401457315920) (lf 963882476215304232) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 140204310192311) (lf 6789041407241773760524) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 90068884478223274941366282) (lf 12215148598) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57730333810761) (lf 112155286831120) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986798663) (lf 1144026463994478656) (lf 7986798663) (lf 7986798663)) (node (lf 69826975227999) (lf 936856480001867844) (lf 69826975227999) (lf 69826975227999)))))) (node (node (node (node (node (lf 155653) (lf 14093884496544365527102) (lf 8560262135479863541828) (lf 155653)) (node (lf 15772016811) (lf 1597504) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485861384) (lf 918844280247222288) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257831) (lf 1117010363385823296) (lf 15638257831) (lf 15638257831))) (node (node (lf 9740205138888510980100) (lf 3211559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64325255864341) (lf 1134996726899245086) (lf 64325255864341) (lf 64325255864341)) (node (lf 14027432137) (lf 139649520484396) (lf 14027432137) (lf 14027432137)) (node (lf 139104127590605) (lf 137998239318030) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3422724115) (lf 3178841) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 918834390481076278) (lf 66524279136297) (lf 66524279136297)) (node (lf 778333) (lf 123159664394326) (lf 778333) (lf 778333)) (node (lf 16577880243) (lf 1130531062973005892) (lf 16577880243) (lf 16577880243))) (node (node (lf 1294492) (lf 3506559) (lf 1294492) (lf 1294492)) (node (lf 12819292335) (lf 1080981571400237142) (lf 12819292335) (lf 12819292335)) (node (lf 15101305041) (lf 117653516222504) (lf 15101305041) (lf 15101305041)) (node (lf 9150697582724241866934) (lf 7231871351402665394188) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1335435) (lf 139654890193136) (lf 1335435) (lf 1335435)) (node (lf 12684992653) (lf 15033172035) (lf 12684992653) (lf 12684992653)) (node (lf 1679563) (lf 10469670940) (lf 1679563) (lf 1679563)) (node (lf 132506789404873) (lf 1144026463994544204) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 15944059559947) (lf 3391797) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702591025301) (lf 131954482479144) (lf 134702591025301) (lf 134702591025301)) (node (lf 1089988771729391762) (lf 112162266251316) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 69826438291503) (lf 1130494776001740822) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 99516339626131) (lf 3514795) (lf 99516339626131) (lf 99516339626131)) (node (lf 516147) (lf 123151745310784) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 900805692213231644) (lf 2056403) (lf 2056403)) (node (lf 139104664576181) (lf 1130531063778312272) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 55528894341157) (lf 98966985670672) (lf 55528894341157) (lf 55528894341157)) (node (lf 680003) (lf 1117024659922944112) (lf 680003) (lf 680003)) (node (lf 1876163) (lf 7527172396562072010796) (lf 1876163) (lf 1876163)) (node (lf 13872496543863466033208) (lf 1044913185855422478) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 12819226791) (lf 17046683715) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323589) (lf 117658348077086) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449960491) (lf 1130504670667014152) (lf 7449960491) (lf 7449960491))) (node (node (lf 95118293049477) (lf 3522881) (lf 95118293049477) (lf 95118293049477)) (node (lf 93694038668630720082395158) (lf 1080958476085649452) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103366625961301253300994070) (lf 138550679928886) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372026984762366017710) (lf 1130533259848810532) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 3211631) (lf 118208171532423) (lf 118208171532423)) (node (lf 1400987) (lf 1135017065582231619) (lf 1400987) (lf 1400987)) (node (lf 16980386013) (lf 900806791724859422) (lf 16980386013) (lf 16980386013)) (node (lf 69827109511223) (lf 1130538762373087342) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 100617059360903) (lf 131954482479120) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026932878649893058) (lf 12080021520) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047258181) (lf 918829986595995694) (lf 7047258181) (lf 7047258181)) (node (lf 136905641238713) (lf 7969930278730879074340) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4764852231) (lf 3277079) (lf 4764852231) (lf 4764852231)) (node (lf 3691421747) (lf 878300893987373086) (lf 3691421747) (lf 3691421747)) (node (lf 130855844003982) (lf 16107044904) (lf 130855844003982) (lf 130855844003982)) (node (lf 62129722466349) (lf 1130493675819008012) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671480971) (lf 3260747) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418967) (lf 98966985769012) (lf 135801968418967) (lf 135801968418967)) (node (lf 66526426882133) (lf 136352864600136) (lf 66526426882133) (lf 66526426882133)) (node (lf 16175194321) (lf 972878680487821339) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537312397) (lf 3449251) (lf 10537312397) (lf 10537312397)) (node (lf 16980091061) (lf 1144026466477916236) (lf 16980091061) (lf 16980091061)) (node (lf 1827031) (lf 109955995140136) (lf 1827031) (lf 1827031)) (node (lf 140204444672231) (lf 7969876220142187741192) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 57728185999397) (lf 11543085091) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874311) (lf 94563637493776) (lf 57729796874311) (lf 57729796874311)) (node (lf 16443547813) (lf 918833285667848244) (lf 16443547813) (lf 16443547813)) (node (lf 14020088513050675347548) (lf 1098979471933358136) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548883) (lf 9408965512754617893054) (lf 1071971067906097222) (lf 548883)) (node (lf 59926403915789) (lf 13691543628) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 1080976068271767568) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 9298077857433082495048) (lf 1908841) (lf 1908841))) (node (node (lf 9740205152083120300036) (lf 3457321) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 93091568007182266614972436) (lf 94568939094056) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16174948553) (lf 109962840309806) (lf 16174948553) (lf 16174948553)) (node (lf 9298240007368016167116) (lf 1130494775867523092) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013707411) (lf 3342681) (lf 12013707411) (lf 12013707411)) (node (lf 66524816023593) (lf 1080963977066709046) (lf 66524816023593) (lf 66524816023593)) (node (lf 778315) (lf 139652339056726) (lf 778315) (lf 778315)) (node (lf 68727597867123) (lf 1130538759554515012) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1835164) (lf 117660831105059) (lf 1835164) (lf 1835164)) (node (lf 17114325167) (lf 1135024766928781398) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 1117024657037197352) (lf 1843409) (lf 1843409)) (node (lf 66528440393833) (lf 7969930265536739541004) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 7158066364012550996100) (lf 138555110064352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 16107044931) (lf 130303739076749) (lf 130303739076749)) (node (lf 1679437) (lf 136349911810076) (lf 1679437) (lf 1679437)) (node (lf 136904835899593) (lf 1117010363385823316) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 15944059559941) (lf 3178809) (lf 15944059559941) (lf 15944059559941)) (node (lf 9002857885867424759972) (lf 138551552344104) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 64327403610133) (lf 131953475846196) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194347) (lf 1130533258909286422) (lf 16175194347) (lf 16175194347))) (node (node (lf 810733704834072708) (lf 3228003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 417835) (lf 136352529055808) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 9371729701549977747484) (lf 1810525) (lf 1810525)) (node (lf 139104664461493) (lf 1130538760359821392) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 99517413499013) (lf 109955995164688) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 1144046255204073539) (lf 1613893) (lf 1613893)) (node (lf 1892547) (lf 8265060173910305767468) (lf 1892547) (lf 1892547)) (node (lf 136905775554777) (lf 7674584206371291693076) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 10000375941) (lf 3211529) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 900827138327379996) (lf 16040583343) (lf 16040583343)) (node (lf 130305886822541) (lf 138549069316126) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 137997836664840) (lf 16040943787) (lf 16040943787))) (node (node (lf 774704907278172292) (lf 3227973) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 93696104730989123407757334) (lf 1144008874291871788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 688192) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913489) (lf 1130504672680280102) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 963870386419851410) (lf 3342703) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575925) (lf 112155823800355) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 900806792530427934) (lf 16980353181) (lf 16980353181)) (node (lf 65428660084791) (lf 7674584199774221926408) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 819750800901554310) (lf 138546787147792) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026932878448541828) (lf 13690830864) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315693605) (lf 9150485876150976970798) (lf 7315693605) (lf 7315693605)) (node (lf 16711884985) (lf 9002947946860493013028) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 9597689991) (lf 3391773) (lf 9597689991) (lf 9597689991)) (node (lf 12282405043) (lf 900827138461597726) (lf 12282405043) (lf 12282405043)) (node (lf 1712209) (lf 95669054717996) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 137998105100300) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222791) (lf 3457357) (lf 11745222791) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 98966985932852) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769429) (lf 117661435084876) (lf 66526963769429) (lf 66526963769429)) (node (lf 16175145169) (lf 1130534360702631992) (lf 16175145169) (lf 16175145169))) (node (node (lf 14832607389) (lf 3375485) (lf 14832607389) (lf 14832607389)) (node (lf 1135011022027194524) (lf 123158389325908) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 1826975) (lf 109956800512040) (lf 1826975) (lf 1826975)) (node (lf 136905775440055) (lf 1044909887320539144) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10920940896786378440740) (lf 11677319203) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259986953) (lf 98960341893136) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449944167) (lf 1116991671688134708) (lf 7449944167) (lf 7449944167)) (node (lf 114852565098911132447113276) (lf 8781587028970692018232) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1204357) (lf 17114800369) (lf 9002983999846767853648) (lf 1204357)) (node (lf 11068532865973856059404) (lf 688195) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107668906121) (lf 86871887822876) (lf 128107668906121) (lf 128107668906121)) (node (lf 66528037642281) (lf 9298122893429356281928) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13422895238) (lf 3326251) (lf 13422895238) (lf 13422895238)) (node (lf 134702591025331) (lf 109955995164712) (lf 134702591025331) (lf 134702591025331)) (node (lf 132506252353737) (lf 123156980039726) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7748434236364146507923) (lf 3490139) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136351858475188) (lf 109964249595968) (lf 136351858475188) (lf 136351858475188)) (node (lf 1827037) (lf 139653010145376) (lf 1827037) (lf 1827037)) (node (lf 68727597867093) (lf 138003205521478) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 352291) (lf 1597456) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 1080987066810892384) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 827427) (lf 9371729710346070769708) (lf 827427) (lf 827427)) (node (lf 66528440295481) (lf 8707908114877520871436) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 2483101701) (lf 3260675) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 16643981379) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 94568603549726) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992019110461640) (lf 1144052852273938516) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42333143965709) (lf 3473723) (lf 42333143965709) (lf 42333143965709)) (node (lf 9002857885867424645268) (lf 819749701120606252) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 102762974726248130400632852) (lf 12214337590) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16175194287) (lf 1130511269615927332) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830836371463) (lf 3178857) (lf 47830836371463) (lf 47830836371463)) (node (lf 1548459) (lf 139648916504640) (lf 1548459) (lf 1548459)) (node (lf 6510321693) (lf 7896026204447548293148) (lf 6510321693) (lf 6510321693)) (node (lf 1117027414004498612) (lf 1130537661385048152) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1026919682631049378) (lf 112163272884240) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 55531042021381) (lf 1144050653250650179) (lf 55531042021381) (lf 55531042021381)) (node (lf 1925283) (lf 9150548925446248644652) (lf 1925283) (lf 1925283)) (node (lf 16712130745) (lf 936831191234428950) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 13221666949) (lf 3244301) (lf 13221666949) (lf 13221666949)) (node (lf 16174669997) (lf 1080953531236483100) (lf 16174669997) (lf 16174669997)) (node (lf 8707854109071898132620) (lf 12080021544) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722712141) (lf 972852294557827080) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1171471) (lf 3162439) (lf 1171471) (lf 1171471)) (node (lf 105015777091751) (lf 900827139535339566) (lf 105015777091751) (lf 105015777091751)) (node (lf 999917878962176150) (lf 16643981376) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1657386792662138960) (lf 1130517866820010022) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 253979) (lf 3482023) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 963882481382768716) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 9371909846634584522782) (lf 8523620447) (lf 8523620447)) (node (lf 113039213253971786519593046) (lf 7969741112153366380552) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 8486322024707295297670) (lf 10940022812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 16107044880) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906709733) (lf 9371909855430677545006) (lf 15906709733) (lf 15906709733)) (node (lf 1024123) (lf 8560118003799113007142) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11208351879) (lf 3359007) (lf 11208351879) (lf 11208351879)) (node (lf 16308953267) (lf 963859941058854942) (lf 16308953267) (lf 16308953267)) (node (lf 62128917192781) (lf 109962706092076) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127639757) (lf 1130522263121756172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 44531361898509) (lf 3342675) (lf 44531361898509) (lf 44531361898509)) (node (lf 9076653869361651826838) (lf 1008905283517022260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691900407449987498056) (lf 138552156323916) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1990771) (lf 107762541969476) (lf 1990771) (lf 1990771))) (node (node (lf 10551960982613777399830) (lf 3473789) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362592287) (lf 136350381572180) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1135017065582231592) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 135805995245751) (lf 8560262102494514708488) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 3154485291) (lf 12080930868) (lf 3154485291) (lf 3154485291)) (node (lf 57730333745221) (lf 100059853537296) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986864231) (lf 9150485880549023481910) (lf 7986864231) (lf 7986864231)) (node (lf 139104664527037) (lf 9002983986652628320312) (lf 139104664527037) (lf 139104664527037))))) (node (node (node (node (lf 1204359) (lf 16980582625) (lf 1204359) (lf 1204359)) (node (lf 15906218155) (lf 14362001475) (lf 15906218155) (lf 15906218155)) (node (lf 1044953874296242312) (lf 100066027552796) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 108807751488355205487820840) (lf 9372062992111659581512) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 11476770955) (lf 3359023) (lf 11476770955) (lf 11476770955)) (node (lf 103916265447573) (lf 112163272884264) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438002440724053245970) (lf 139649654702126) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 69826572574823) (lf 1130534358286712852) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 46732801122309) (lf 3408225) (lf 46732801122309) (lf 46732801122309)) (node (lf 516157) (lf 10939433024) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 138555109113976) (lf 1827027) (lf 1827027)) (node (lf 68727329300533) (lf 138005084799046) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1400995) (lf 10939072528) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 1135030262339436640) (lf 1597507) (lf 1597507)) (node (lf 106994141370981130044981282) (lf 9297969755648862617644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 66528305946681) (lf 747675608167006222) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 16912449603) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827885064449117683724) (lf 10603724830) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1925227) (lf 1130480481410842632) (lf 1925227) (lf 1925227))) (node (node (lf 81000833945388945089052676) (lf 3408193) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 65424767508503) (lf 963864889196724268) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426915254295) (lf 117659958689846) (lf 65426915254295) (lf 65426915254295)) (node (lf 17114718439) (lf 936838890701586468) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044239291965446) (lf 3342697) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2056383) (lf 109964249694280) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 8265060165114212745244) (lf 8389369933) (lf 8389369933)) (node (lf 69827109511283) (lf 1130537662458789992) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 30239724216359) (lf 117653516083216) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 10603446288) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 9372080991117006307372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 16712114409) (lf 7674674287159932289060) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1006706695) (lf 3522833) (lf 1006706695) (lf 1006706695)) (node (lf 16107552940) (lf 89620801191966) (lf 16107552940) (lf 16107552940)) (node (lf 14966988943) (lf 13690830888) (lf 14966988943) (lf 14966988943)) (node (lf 62129722662989) (lf 1130534357481406472) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9961448974183116652550) (lf 3293511) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135802102669479) (lf 1008901984982138926) (lf 135802102669479) (lf 135802102669479)) (node (lf 1108007568553951382) (lf 13422461000) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16175194349) (lf 1130538757541249062) (lf 16175194349) (lf 16175194349))) (node (node (lf 1269899) (lf 3252619) (lf 1269899) (lf 1269899)) (node (lf 8389107757) (lf 1080976068271767619) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 900818886352863272) (lf 8523603999) (lf 8523603999)) (node (lf 113039213253971785714155574) (lf 7969822176946659196936) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 31338833174537) (lf 10603749406) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933166964805) (lf 900806791724777488) (lf 48933166964805) (lf 48933166964805)) (node (lf 16443613413) (lf 7896107282434980642868) (lf 16443613413) (lf 16443613413)) (node (lf 2089211) (lf 936839987327451174) (lf 2089211) (lf 2089211)))) (node (node (node (lf 22541129293831) (lf 3195173) (lf 22541129293831) (lf 22541129293831)) (node (lf 64324987412517) (lf 1080950779504255006) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 123156845821996) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507057823917) (lf 1130493675953225742) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225023080250851336) (lf 3359063) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 31339772813353) (lf 1116991674574110772) (lf 31339772813353) (lf 31339772813353)) (node (lf 136904298930377) (lf 16107044948) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577896691) (lf 972885277557686299) (lf 16577896691) (lf 16577896691))) (node (node (lf 14966579351) (lf 3383707) (lf 14966579351) (lf 14966579351)) (node (lf 8523341879) (lf 1008923975214694486) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401323098192) (lf 1080976068271767592) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 135805189939383) (lf 8707529812508821061644) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 11745468587) (lf 12214362166) (lf 11745468587) (lf 11745468587)) (node (lf 48933703852041) (lf 5637668880) (lf 48933703852041) (lf 48933703852041)) (node (lf 7986798631) (lf 131948912214080) (lf 7986798631) (lf 7986798631)) (node (lf 69826975227967) (lf 972885277557702724) (lf 69826975227967) (lf 69826975227967)))))) (node (node (node (node (node (lf 90119) (lf 115457101795695841518534718) (lf 8707836088069808390212) (lf 90119)) (node (lf 8633859947400709554314) (lf 13422362691) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311039013061) (lf 109956800512016) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 1135039055815114816) (lf 16577847527) (lf 16577847527))) (node (node (lf 79791760605864921497911300) (lf 3260711) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987297813) (lf 1135014319085289502) (lf 64324987297813) (lf 64324987297813)) (node (lf 15101206733) (lf 98967723868206) (lf 15101206733) (lf 15101206733)) (node (lf 139104127590573) (lf 1130517865209397262) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422740499) (lf 3211609) (lf 3422740499) (lf 3422740499)) (node (lf 35737953542185) (lf 963870386754863158) (lf 35737953542185) (lf 35737953542185)) (node (lf 761931) (lf 131955757547606) (lf 761931) (lf 761931)) (node (lf 16309182643) (lf 1130533261996294212) (lf 16309182643) (lf 16309182643))) (node (node (lf 15033680028) (lf 3539327) (lf 15033680028) (lf 15033680028)) (node (lf 12819292319) (lf 1117010366271782998) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 131948912214056) (lf 1843421) (lf 1843421)) (node (lf 9372063017957162926262) (lf 8707610877302113878028) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1597579) (lf 139654890193120) (lf 1597579) (lf 1597579)) (node (lf 15906349229) (lf 15033983072) (lf 15906349229) (lf 15906349229)) (node (lf 13758980235) (lf 117658213859356) (lf 13758980235) (lf 13758980235)) (node (lf 136904835915977) (lf 8855401037858544992332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42332338626571) (lf 3473717) (lf 42332338626571) (lf 42332338626571)) (node (lf 103915996881045) (lf 136350381572136) (lf 103915996881045) (lf 103915996881045)) (node (lf 64327135158341) (lf 12080283700) (lf 64327135158341) (lf 64327135158341)) (node (lf 13503584177088541573222) (lf 1130504671606538262) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 99516339626117) (lf 3539297) (lf 99516339626117) (lf 99516339626117)) (node (lf 516139) (lf 123158389325888) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 8264916049926136627228) (lf 1728667) (lf 1728667)) (node (lf 139104933028069) (lf 1130533262801600592) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 88255274378863047984037892) (lf 100066497314832) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 1117024657037197379) (lf 1614019) (lf 1614019)) (node (lf 1876131) (lf 900814489111822380) (lf 1876131) (lf 1876131)) (node (lf 13872496542763149099064) (lf 1062927584633339918) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 11745419407) (lf 17047249022) (lf 11745419407) (lf 11745419407)) (node (lf 114912724033677) (lf 123155906297886) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 882790748243132424) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3547567) (lf 112710479093893) (lf 112710479093893)) (node (lf 93696104730989123407855654) (lf 1116987276527599660) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 139650191573046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1974385) (lf 1130534359360454692) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 3244399) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056363) (lf 1135017070347386952) (lf 2056363) (lf 2056363)) (node (lf 15101304989) (lf 7379472335485979164702) (lf 15101304989) (lf 15101304989)) (node (lf 66528440148023) (lf 1130538762775740532) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 127005875364007) (lf 136350381572112) (lf 127005875364007) (lf 127005875364007)) (node (lf 918844288368394372) (lf 12214255632) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7047258149) (lf 95663149285422) (lf 7047258149) (lf 7047258149)) (node (lf 136905641107641) (lf 8560226089090658467876) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 2617434119) (lf 3293463) (lf 2617434119) (lf 2617434119)) (node (lf 3557187603) (lf 819744752982736926) (lf 3557187603) (lf 3557187603)) (node (lf 1071978771065159822) (lf 16643981352) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 68726792429645) (lf 1130494775330652172) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 11745222795) (lf 3293515) (lf 11745222795) (lf 11745222795)) (node (lf 105015642742935) (lf 107214463828020) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348809) (lf 138551887888456) (lf 53332287348809) (lf 53332287348809)) (node (lf 16175177961) (lf 1130522266074546232) (lf 16175177961) (lf 16175177961))) (node (node (lf 14832345237) (lf 3506553) (lf 14832345237) (lf 14832345237)) (node (lf 12684992669) (lf 1144026463994478659) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 112155286831144) (lf 17114587351) (lf 17114587351)) (node (lf 140204444672215) (lf 8560172030501967134728) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 57727112224777) (lf 11544059948) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453641) (lf 1135001672419213328) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369543845) (lf 9150503893848021368884) (lf 15369543845) (lf 15369543845)) (node (lf 14020088513050675347516) (lf 7969930289725995352120) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114833145) (lf 1044953867785797702) (lf 77978150488493595035746308)) (node (lf 11068316684945203691532) (lf 13690830915) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1135019264605519888) (lf 128106595131529) (lf 128106595131529)) (node (lf 66528037642343) (lf 9371864833728054919240) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9195012228) (lf 3195179) (lf 9195012228) (lf 9195012228)) (node (lf 93091568025198314593222676) (lf 98966985670696) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16175079633) (lf 112161863598126) (lf 16175079633) (lf 16175079633)) (node (lf 9298240007368016167084) (lf 1130504671472320532) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161191059) (lf 3359067) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289750364200) (lf 1116992774085738550) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007711) (lf 131956428636256) (lf 1007711) (lf 1007711)) (node (lf 66528306159701) (lf 114359611818054) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1335331) (lf 123156241842243) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 1144031964036055126) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1144052852273938472) (lf 843877) (lf 843877)) (node (lf 66528440393817) (lf 8707800028486463782924) (lf 66528440393817) (lf 66528440393817)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 16107724912) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 42336231399437) (lf 138548935098396) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803273) (lf 1117015860944044116) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 24740152582149) (lf 3277113) (lf 24740152582149) (lf 24740152582149)) (node (lf 9002857885867424759956) (lf 139648916504616) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 136351522422836) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194343) (lf 1130537656955863062) (lf 16175194343) (lf 16175194343))) (node (node (lf 1237015) (lf 3260771) (lf 1237015) (lf 1237015)) (node (lf 94905178124558540946620442) (lf 138549404860480) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321749) (lf 7896017197248293535772) (lf 6510321749) (lf 6510321749)) (node (lf 1135043461982863588) (lf 1130531064315183192) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 125906229502117) (lf 109964249595920) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 1144046259834699888) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892515) (lf 1008900880974118956) (lf 1892515) (lf 1892515)) (node (lf 136905775554745) (lf 8560226080294565445652) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 11074117765) (lf 3293449) (lf 11074117765) (lf 11074117765)) (node (lf 16040452239) (lf 85767544659996) (lf 16040452239) (lf 16040452239)) (node (lf 8707854109071898132676) (lf 139648580960286) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9224444023324234301610) (lf 1130517864806744072) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918820095354028164) (lf 3260741) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 101717107957927) (lf 1144008871808360492) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 14362001472) (lf 135804116164759) (lf 135804116164759)) (node (lf 62129722695761) (lf 1130511269750145062) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 963870385950048390) (lf 3375473) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362575917) (lf 112161125466188) (lf 4362575917) (lf 4362575917)) (node (lf 1135030266232406172) (lf 9150485867354883948574) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 69826975162455) (lf 8560027915313891016712) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1035927981531652258) (lf 139648916504592) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504451858498) (lf 688144) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852564549) (lf 9298077843139431333934) (lf 7852564549) (lf 7852564549)) (node (lf 136904835801273) (lf 9076734923155465437220) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 10134560903) (lf 10134560903)) (node (lf 12148170899) (lf 918823944785068062) (lf 12148170899) (lf 12148170899)) (node (lf 53331750395977) (lf 98967589650476) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016382146554406048989228) (lf 936833944040112140) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745353871) (lf 3490125) (lf 11745353871) (lf 11745353871)) (node (lf 9076653869361651925158) (lf 98961684193332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426865737) (lf 123158993305676) (lf 66526426865737) (lf 66526426865737)) (node (lf 1974505) (lf 1130537659237564472) (lf 1974505) (lf 1974505))) (node (node (lf 8117414155484147122316) (lf 3391869) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 131952334995540) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 963880277192015912) (lf 17114587295) (lf 17114587295)) (node (lf 136905775308983) (lf 1098953083654291464) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 89464347826474012186542088) (lf 11678277678) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 48933703852101) (lf 98961684070416) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986815079) (lf 1135006070466052148) (lf 7986815079) (lf 7986815079)) (node (lf 16980549869) (lf 9002947957855609290808) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 1335429) (lf 17114800353) (lf 9076770976141740277840) (lf 1335429)) (node (lf 11068532865973856010252) (lf 1597524) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1044953874766045380) (lf 94568469331996) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 62129453998121) (lf 9150666034429723279432) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13422895236) (lf 3391789) (lf 13422895236) (lf 13422895236)) (node (lf 99517816152213) (lf 109964249595944) (lf 99517816152213) (lf 99517816152213)) (node (lf 1080987069898653896) (lf 131953073193006) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1957999) (lf 1130522263658627092) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3539291) (lf 1220629) (lf 1220629)) (node (lf 136351858475188) (lf 112161125400640) (lf 136351858475188) (lf 136351858475188)) (node (lf 1810643) (lf 136355548954736) (lf 1810643) (lf 1810643)) (node (lf 68727597867061) (lf 138004279394374) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 417827) (lf 89620801110032) (lf 417827) (lf 417827)) (node (lf 175926223028284) (lf 1080987063388209219) (lf 175926223028284) (lf 175926223028284)) (node (lf 942183) (lf 810742495222071340) (lf 942183) (lf 942183)) (node (lf 66528440164409) (lf 9076870017950147264524) (lf 66528440164409) (lf 66528440164409)))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 11142112669538808283150) (lf 16644595832) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551661581) (lf 95668115193886) (lf 59928551661581) (lf 59928551661581)) (node (lf 1117020816129425608) (lf 9150666042126304673878) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42334217707533) (lf 3522875) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 94568939257900) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 109963377180726) (lf 1761367) (lf 1761367)) (node (lf 17114718443) (lf 90170355925028) (lf 17114718443) (lf 17114718443))) (node (node (lf 47832447049751) (lf 3211625) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056381) (lf 139646432993344) (lf 2056381) (lf 2056381)) (node (lf 6241820749) (lf 9150485866255372320796) (lf 6241820749) (lf 6241820749)) (node (lf 1135041812513980596) (lf 1130538760896692312) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1026915284114751620) (lf 5637693456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 97926090784102505085681668) (lf 1144050657881211000) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990851) (lf 9371909854331165917228) (lf 1990851) (lf 1990851)) (node (lf 136905775456473) (lf 6789149506826970382372) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 13221798021) (lf 3244303) (lf 13221798021) (lf 13221798021)) (node (lf 1425580) (lf 1080971123422527516) (lf 1425580) (lf 1425580)) (node (lf 8707854107422429315212) (lf 12214255656) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478797) (lf 1130522262853320712) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 17043571204107) (lf 3211591) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015777091735) (lf 918829992434565166) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 16912449600) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1657386792527921232) (lf 1130531060959739942) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1286299) (lf 3391859) (lf 1286299) (lf 1286299)) (node (lf 4094074909) (lf 963882483530252364) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 900814488306286632) (lf 6510338079) (lf 6510338079)) (node (lf 113039213253971786519593014) (lf 8560036922513145774088) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 31338833174565) (lf 10469531676) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 16643981328) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443580645) (lf 98961684168756) (lf 16443580645) (lf 16443580645)) (node (lf 1040507) (lf 8707691956389057855526) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3408159) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 963857187447791646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395921) (lf 112161729380396) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127639725) (lf 1130531059214909452) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 44531361898505) (lf 3375445) (lf 44531361898505) (lf 44531361898505)) (node (lf 9076653868811560468630) (lf 1008905279020490804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 139651667968076) (lf 123709622509769) (lf 123709622509769)) (node (lf 7986913395) (lf 138001863196740) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399822) (lf 3506557) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8523358271) (lf 138551552344148) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 1144024264971190312) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204310323415) (lf 9002983960264349253640) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 3154468875) (lf 12080144436) (lf 3154468875) (lf 3154468875)) (node (lf 48933166948361) (lf 1116992771199516688) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927751) (lf 9298077847537477845046) (lf 7449927751) (lf 7449927751)) (node (lf 9335178535360133824700) (lf 9003074058645175894072) (lf 9335178535360133824700) (lf 9335178535360133824700))))) (node (node (node (node (lf 1335431) (lf 16980517089) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 14362894422) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044953874766045320) (lf 10469507100) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 108807456308923179341512744) (lf 1008918473160163404) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624270987) (lf 3457327) (lf 13624270987) (lf 13624270987)) (node (lf 134702859493557) (lf 13086916648) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309215443) (lf 100067638165556) (lf 16309215443) (lf 16309215443)) (node (lf 62129856897071) (lf 1130537656821645332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10182836931262867980292) (lf 3440993) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499755) (lf 117658683621440) (lf 499755) (lf 499755)) (node (lf 1827019) (lf 139654620758136) (lf 1827019) (lf 1827019)) (node (lf 68727329169461) (lf 138005219033158) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1466531) (lf 94568939094032) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1144037461594194016) (lf 565315) (lf 565315)) (node (lf 1892581) (lf 8264961094718503436332) (lf 1892581) (lf 1892581)) (node (lf 66527500640313) (lf 828740401459822606) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 2483200005) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 16913031292) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100344827939109294114947084) (lf 109961766567966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449976939) (lf 1130484879457419272) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 3440961) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633258023) (lf 963864884029186092) (lf 65424633258023) (lf 65424633258023)) (node (lf 65426781003799) (lf 123157516910646) (lf 65426781003799) (lf 65426781003799)) (node (lf 140203773452463) (lf 1130517866685792292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 100615985488019) (lf 3178861) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466539) (lf 963880284506996808) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 963856087936303132) (lf 6241755165) (lf 6241755165)) (node (lf 66528440377431) (lf 1130538761970434152) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 88859811084653856798556166) (lf 117660831105040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 327696) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 810743594733699118) (lf 1876069) (lf 1876069)) (node (lf 16712114393) (lf 8560118002699601379364) (lf 16712114393) (lf 16712114393)))) (node (node (node (lf 1543577607) (lf 3195157) (lf 1543577607) (lf 1543577607)) (node (lf 1966254) (lf 774708756708950046) (lf 1966254) (lf 1966254)) (node (lf 16040730767) (lf 688168) (lf 16040730767) (lf 16040730767)) (node (lf 62129722662957) (lf 1130537656016338952) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9961448981879765196806) (lf 3342663) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 135802102669463) (lf 1080959575597277230) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 117661166649416) (lf 1777753) (lf 1777753)) (node (lf 16175194345) (lf 1130511270958104632) (lf 16175194345) (lf 16175194345))) (node (node (lf 1286173) (lf 3277175) (lf 1286173) (lf 1286173)) (node (lf 8389107741) (lf 1080976073842098252) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 918833285130780712) (lf 15101321431) (lf 15101321431)) (node (lf 140204444672243) (lf 8560117987306438590472) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 57728185999399) (lf 13087522846) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259987013) (lf 109955994943504) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676933) (lf 8855337974269622157364) (lf 15906676933) (lf 15906676933)) (node (lf 2056435) (lf 7969876246530466807864) (lf 2056435) (lf 2056435)))) (node (node (node (lf 40133315338247) (lf 3309861) (lf 40133315338247) (lf 40133315338247)) (node (lf 64324987412501) (lf 1080971123556745246) (lf 64324987412501) (lf 64324987412501)) (node (lf 62127843385361) (lf 131952938975276) (lf 62127843385361) (lf 62127843385361)) (node (lf 139104396091597) (lf 1130494775464869902) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1225023080250834952) (lf 3408215) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 66524279136309) (lf 1135014320561684532) (lf 66524279136309) (lf 66524279136309)) (node (lf 1117015867454570696) (lf 16643981396) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16443662547) (lf 972885282054144068) (lf 16443662547) (lf 16443662547))) (node (node (lf 12819095695) (lf 3408255) (lf 12819095695) (lf 12819095695)) (node (lf 4228243487) (lf 1008923970718318659) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 1117004865827602472) (lf 15101321425) (lf 15101321425)) (node (lf 9372063017957968363734) (lf 7674584201973245181964) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 11611234443) (lf 13087719478) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874249) (lf 131948912050192) (lf 57729796874249) (lf 57729796874249)) (node (lf 6912794663) (lf 136347495596096) (lf 6912794663) (lf 6912794663)) (node (lf 14093884496544902529118) (lf 1044942872669372484) (lf 14093884496544902529118) (lf 14093884496544902529118)))))))
set_option maxRecDepth 524288 in
private def p30990 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x64401d820d034d437e085812aa1bb026c06850db8fba1f6c41347878dfa1cd23c1c7830b561e1a0eac60b03a922de19788c7116d22ae4b288aaa1b31d1c3a18cc6a1af181c4048780a1ab1e043bf82eb09a9434e04d80cea1a306740ff802ca19f2024362497b901625ec04550bd80c642f2866c2bb0381432e2ff880b87420f4a126c24d10161b12864c3a100d60f52863c26d069143160cd86090b79430e81c884a97e7044c26484a497df430c5f9871517dd430e38b8719182543064b5884ca17f40e449a50bd87420f4c043897b91aa25a442548f792f625f447b50bb87fe0f9472650b99dde0a0474f50b7896225cc47dc96511f540be3ea902ea16b1b0c0788462a1670e9c206804b079542c602a83caa15f1804319496f86e60e4a41fc96f107e24742bb496392e61e94420c84112c542b61a987e6a1570e7c1dc50a992d22352853c2bb1ac142960c881a68fcf1f543f350a380de02423f2c7d50fc942763ef909ca1430e7c2e283f10771427e10e8348a13b1bfc295403f8502171c01f81a8a13717141fa8620915b0c3c4418969115942660858128a12f141c2bb4ff186e63fc2848c35d0cd61faa847c3530a66154c846c5790a0f0e5c220c923124a230a21ec43d0a0e1102806c52f09d615ca7dac53d0cc240ba7d9c1530aee12b40b04fa9833201242f282a30371025e04b8011012920ce007883310613e8e2bc88051f3b408c48d4f99871a2032741c5c7034d21f60cd82db03a501fe03f805f00c601847d9805d1f32091c07c8fb502931bcc12f407f81f20184031805d00b601fc7d18fdd02f2091c0cd80f1004610ac43e8149201921f602d869708c215940a5407f80c2018c03f805d10fa3e720a4c60903a101fe43e814900fa01fc7418c5b1d0b123412f4e8380ba018c1708e851d0601f403f824118b6122c2468fa88293052403e8c56a0f7066c30281d090fb05e443e506386ce097280cc52b0226129213ac2750691405e13682ee9fe30d4c1cb4fab80aa04aa484c9091fce3fa43c98ff0921324248088797203124263cf8795202d20de41b890909e53ea60c6836704c13e9e0cd81d2915f042c0a7487d8b1a062a406c7dd101910464a488ae82930adc02f806100c6017402d81491f323ecc1238ed082930adc07c806100c6017402d84111f463f74123814888bb0e9c43e441180c2018c208805d056e028c02d845c9f430e9c0cc80570059104615b805b033610440e6487d879a12141e54411882201f403f806300ba091c7d08245049221f42038c5a90fb017403182b700fa016c43e819b00b6159423585232102134a43ec15102fa3a140cd82b703a631843058fab101a1d4c635444b8bbe112c1e640098012000443e4fa58d2624da7cfc5e700ae0f22208c2b700be0184031805b08223e947cf48d1923223427d2c411056e0184031805d00b605247688f9c829305e40a4802301e13e7e7d98ed18336073243ec12320c613ca349c96b10f9104602f806100c6017484680f900c2018c02e908f056e01f403f80a300c2018c02e805b08ba066c124824720f63ea47418589031a062c2b6846b0752146421284290856316c2088fa50d2605bc085814f005a13ec8488127062a3e7a349c36b06ce123420886931f4a3e9c21b86c919e11176768845d1f3941ee123907aa12b09e418a509385f63152848c06300ba01f426684fb1f561e54633507b80c2018c02e8f9d075a01f403f807b00b641ec62d50878ae213d222ec17908b611740c58185029241fc2a38113210d22060868348907b014c154812a82bb20f444040a182ba0282120c24504820d22847cfa3048e3f72846cf99048e3eca845c949121142261428deca10f14ac19b816ea0f7066c83d50858a861094243845085330a642f287010e6d41ee0e98605083921d683d8874909321d4424891b0af1420e3ee81d50c12182c40650818c16074a83fc10b029141f661e8183183d41ee4be891aa0f341ac2bc485592ba2152430c861024541de4679075929221824a1c95d1285418e831885ea0e725ac465507192862574466506f923623f64be88fca0db21b448e489792e2225a835d02d1239240e4928902a0d32104480506791a2246443f50658a92115a831c96b120d4186465896b126d254e38b83590fd118ee4a986d28c7318e42cf863aa0bf0e6c4bb505d8c0e1e024a9c97b12fa253a421c84312a541261ad9048a0b7408c4b6505586ae415282cc19d033e0d2282bc7db06d21a2c3fb503d8faa40f282ac7d50a821c5c3f4503f86e240fa829c8bd10db25c44365051a0820e4a42dc8c301f62116422885a914b25c4452504f87520eac295504d89ca126c25a504b8936131a4a8c9510dad41262a086630fd5411e13690449a730d4c1a88d38a08b07f41b08348a087054c2a08160a08340b445e503f84ca0b2281ec5410fd140ee2f183caa07325a44415037930e24a61c98847908e2312417c82f1252167281ac8051306227e4aa889ea06708f44a7889d92fa2272818c10b005940be36987eb12a32544816c97112dd40ae0aa8375072e05dc814c8bb204f25f443a5025930a21ee492887aa04725f44bd5021872e407e4bd897d117540761b9887186a2054c1cb80b31186058c1cdc84510e10e661cd831d073115f60a9853506a205822bdc57d0a0a15ea80dc42908c1) (ReplayFast.packedGroup 6 0x167404286f700663f347d69187854a1cd28bfc06322aa45fa8c0d17b1f7217fc8c08fc5230e0c628c4c7f90d8e1b847e5863f0d4d461e15b806322f23ec416f8fcf07a223544b4884b010a00dc7e085d922bd45e603183a1097645e41ea518591ae432a8c1c04d02ca027410d80cca30345548bd8fb900c645fe8a68084a133168c37a86330b3a1b8484c517d9efe0134892517b80c60e840cd860510fa074c7d882b705ba3f3c87f84c122f3235446d89691292212c4328085000a04ea8a0cfc300c60e8403d81dd1f72066c30281d1041a091c1188fcb1f3618fc2fb83d311ba236448c895d1296215c35480df0d8e05c431986390bb2450420c50cd83260184046c5fd2199022e0458001011945de16e81d2a2eb11341e65173896e0adc0a75171898231828b7c5d522db1b9c319516b856e074a890d1210d1945a637e91678fde1cba860c4a9095a3f048588fac8ebb08141a44759a182232a2cbc75d0b2e1d6275ecebd0f7a3f3437b875b0eb217d47d1516582ca04b28acc5d722c10b567e38fc305aa45647e35163896e1dfa8b0c60522bf1bbc319515d832617fc0e0515b8c0a21f28acd15522b23f3c2fd90bca2b31edc8ac85f71f96162c40486df105545668aa90bca2af18147d35155805e00dc7e083a70bb2102c1e5515382f23e6a8a8c8dd227a06fa16acfc305aa3ee4031808b229b214445c88df2195426631f8fca85ab3f0c0318fc50116214445c88df07a23f3c302819b05aa3ec417581d289ff0594026909887a30e842fd84b907a90b567e180631f8a022c42888b911be0e8425d83d0841b092483d416b82d6016c16a8f4d00de01c40368fc31f623ee41068f9b09fe44161ec809689ff064c1d084ff03be3ef404b840d1f8a12ec1ea88dd11b624644a48889127621948a6861b0f160c6418d82b7220a070c7d680db229f040c09c514d83261b1c12f823103860adc161831922971ed47e744ff89fe3f148a1c40d012d13fe0c983a109760f5446e8919111224ec0df86210c3e08d43c586c709fd0b567e4805b1d7e3aec8a181e903c2020c7de8fb900ea3f0c7cd80f31efe452c8a6878b05aa0c628a6c5f1225a186a8a5c6c70d92097c1248fcaa287450c462c3ed1f8522b67e28cd50732162c4628d11118e249c2bd406785721e6c14288ad00cd450e8a18fc30be2016c88ed11d0111451646a8969109602228a1c033220643847d650d78b16140227fd0d71f9505ae8a1878b02d613fc7de8f4d1d7e3aec8a281e11f7201d47cd80f306323dfc16ac1c505aa0b3c12b8225844a086c1a451498b16140a8a3c2df06314516306816b08363f047a683f918b5450e0b584ff1f7a3f047a683f90c1a3f0c20d914303c23ee403b8ce50f9a3ec47e18fc522021ed426c44ff9f823d3402d91450f161e7c7e2858b1e9a07a47e083f9006e18347e1841b0be202241cf88511172237c1ea84b709fd45167e181e922870fe401b90fc82d73f040b58041007a3eb48708f7ea1d7004400e82a502554386008801d224905ae7e08fc307be01c47dc806f1f6208347e4805b21d6077c7de90e102d63dfa89ec919111143861cf843707724384464416b8c1a025c20b8ebf1d7644f43c5831b063209b40b583872283162c0c5416b812e105c036806f0022006c0b5513d80e23ee40c98fc11f860f7c0378fb1041a0e7c02d913d1f9e0b0c87f913f91ba2464444893b0386186c11886c704bd44f63068097082e01b4037801100363afc75d87bb06360c6413682d902d7162c0c6818b02d605a40c083490a3e086c22780d0a1d70f7c875910783260f7c1cf86210c3e1e2c36386c91f96435c442888b12d622e449588cb11be0ee41ea90ff0caa12dc7e7859d0c0e202437a877ea1af064c0e09107037e0adc7e782310c0e202486b913b8b621b1289cc22901a210b42268fc1006e0ee289bc011003617047e485c504523f0422680d0a26b17043105133899613242955131a2561882897c621225b202c895d0a9126944a616f8fcea24f00cc7d6810b220600bc892c1650251448e0c985f30b3944862d8872ea23f0e7c2e784a907754476428911b9172237c405511987420f4226dc3a111b60f4226cc4d90a3a136a88bc6fd0bc616f288ac4ab0775444e1cf806907be1304888d0ff221f0ccc09d510d8bc642ca81dc3a72075442e02f813b000a0222884c0370111434e026816521a5441e1618066a20b1e7c3cc8fbd054a3f32881c03500623dfa199c33311b5440625d8cdea1ff17ec26083d4a1fb43b403190fb9276213e04482f59232213a179c2f306720bd287cc5d70f8618da01fc191007d43de39782710e65019e0c98066a1eb064c0ee81bf21860222033c5f300ce0702443c19302060ae40e0813b110e0cce4a48864856b105404b42b1856a0ccc1584d9d8aca134a6cbcd9d1bb60d746cb4d9d86a60d341a78d9c82a30114047801b01a105360a8801d029943c618390f0a1e70dd42ab9096a1e332bc1868ca08e73109423147338e72168c39950ef8faa14f405b90910cd608544ba889992aa2262700c7170e32380204fc46908c2027c078489b918e226a876c5f10c4143ae49a896911aa432a874c1f50479439e04d80cc9f1f199423c80b71f1d43961c282eca06b08f43eb9034a1c722e449e50e192d23f7646a880a841b17c42f98fdc834f)) (q (ReplayFast.packedGroup 6 0x41e7e18fc51f6212ec0348fc700fa0be41d08fb9033618140e982b705ba3f3c26c90ff18c2342446d81ef0f1e25244468fcd10ca255409d88a7020e040c1468fad054a32a28b6c3a70795458689e83d4a2bf457404682b723363f3a8a6c79722da3f3a8a0cbd7223b1e743cb8fcd1f9e430637785d70c0618ca431c5230a3e134a3fed1691f9117f6023808e8b1f232c4b5806b2309136e022808e84b301042558103077604ec464820d92d2218a03ecfc700fa0962069c2b9038101f626d87cb1f863ef403e8f7f22061ff203ecfbd09b63f0c031807d010207741068fb880fb3ef48608fc509b61e2c7e1806300fa16442c7911d1f9e0f4425c80d311ba3e6c48c888912c217f43ad8fb9056e455a88ec7b109b5430626d8fc300fa16fc8aa87c30f9e3f347de85c90b9e3f247e0840b21823dfc3fed17b1f7207743fe50c1874e01448af45938b2616442c784c121fe0af475ec8dd231e1d6a26dc4db1d7a3ee40ee8fbd20f70c6418d8ebf1d7646341c2904723293af67e1806322dd136e7e18ebf1d76136c7de87fd0066440c7d6918302ca061418d8319070e0a7414983488ffb018c03e858f2239136e03e85bf0ffa00148aa8fc522c2136c7dc47fd80c602248cb885122823ee2070c3d1227a0232069c06307a212e43cb88dd11aa24644b4896110961d6c04482b7057a00cc7d88fad02f241fa03ec0d30f960384040807d01a63ef40ee8fb922f63dfc1068fc28c6f1094233420d8c0a066c0e982b7041a3f2c83d82450f1618dc46b88dd11aa25ac48c89691196258448287c91f8a43047e784b909e613d42cb852f0ff61ff475e50c18f163afc75d87ab05c60bac7e682251f62447c13084bb1f8218bc31484f3074e4302070c0d3230203847e1408d83260232070c0d30f623f3c07091a51f71421e7cd80f31efd038606987b11f9e018c3c5917b20f645347bf82310c6e3e6c46a88d912d22574425890510ae018c0448003006645540708fad1f8a05c40b284b9210e06228d2c061057646948ae50998c7e19ba069d0991efe034c8bd8fb903ba3ef40c9807d1f8617fc18c82b7231a08c40e191a5911622e446f9198a0ef41dc1dd51a185a60b64112518d8dde097a84cc0d3234201f484c8fc2a31318cc31c85d9083142667dc81dd1f7a3afc75d831b063209b484c918905ae08948ca51899f9e0adc1d08fb105ee130487f838711b606144a4816510ca3eb48b1c103027542660ee8fbd06320adc18d826d0bfe0e840c98ebf1d76180c8c682d91f92089412b82610462070c442888b12d622e449588df129a42641ea918922c5468e13c829d053e3eb47e684af0206048a8d0c0d300fa45ba8cac6ef04c145be1068fcb0c0a066c0e8823100f63f0c8b786370bee46547e445fd8bfa064c0df8231046a3f2c370825e81a7034c7e1517b81e63e6c8a6c24720f5034e8a6917b005e00dc01991031f823eb422681650452034a8ccc06321954536031914d1f9e3f248cc8fb9233e3ec4893917aa33f0e8416190ff22ba44f689e88dca2f745347e780630112214445c88df22f546668a68fcf0bf6018c03d860520f6083411886371f96465646e863f1232252c35586a90ff21b1c31986390bb220ac2c58418a2f717ec405515f889a0f228a6cfc322be3ee4030917b1f8a453403091991f7a465418c519980c246628cec5650a55466e266814ea333022400284db89b6449c7d844db80c20ae425d813b10ca252426d517ba2be45ec7dc519780c245128cac5ff07420adc16f915d1f62222c25d88b911be0f528bdc06122aa45168a290caa2cf0e9c2ec840b00a20f2a8afcfc30336180c03181d3056e0bac7d8915f011200148aa8fc5097604ec432894911b618da8afc06310a2450645c88df0c6f08342cacfcb05ab17dc40542599f8e096416a917b22823f3c16a86371f7207747de80610b1e3f0c2ca916f0dd216ac8cb81dd1f7a165437486390b7e102c7e085cf22ce3f3288dd11b111516567e780610b2a163c7e485cb1f82457c7e283d111ba246444491790dde46528bcc2b70631457e205918aa28316fc301915e8c6f0b542df819b0c0a074c3198637056e46647e791411f7a21f47d891791f82172c3738fc8a2f3102c7e291791f85450637491411f914666302819b05aa074c8c682dd1f9245047de4443888614aa3afc75f0b7945fe03183d092f70b8c174834885ab3f0c031858f12f509667e382d504b245ee8bd9180a2f317ec8bc517b83ba3ee4302917f1f8509668bd918d1f9e3f0c03185fb22de16a43028fb903ba3ef43748259232f3f141e888dd1232222418c8193056e46560e1823104bd09660ee8fbd06321ba431c840b1f8245540c98fcf0bf6018c1d085d51d7e3aec15b825904620e140e18885111625ac45c88cb11be0ee487f842d1f621a441688227213d464e4b5892b0b39464634686910fea427a8c7c91912c1096675f8ebb04b20c6c113821d04da0d241c4858b105546362ea916d8c0645b28c5c6ef0c7145ee7e1917b231618147dc81dd2301462e8bf91818f963ef28bfc063074207747dc819b03a2083411882471f963e6c2fb83d311aa23644b4895d1096215c042800301b945ee7e18fc922823ef48bd8fb9230216ac2cf86010c063f2c31f8fcf0bfe064c03183a122fe3f141e888d711aa25ac4b4892b1096) (ReplayFast.packedGroup 6 0xe84083808b911622e488e402f9f7a3d34031807d0be20e8417184b707aa237446a891912d224ec425802f1f9e1e548768593225100be03e85f107423d3403182e3096e0f5446d894910ca23544b4884b11ae25ac465819b099a182c7d8910b0116022415b802f220605ac0e942e39e9a018c17191271f610b8e17191711f9d0b8e0cd8fbd1e9a018c1d0860b218222e4428808b011200bc01b91031f820b8c8888937126a25ac4b488cb11aa05ac2ca81d085c7182c03e8ebf1d761e2c3cd91191f9a0ba417186fd0bc61cbc112877f10220982894cfa31f61449e86088b910a23e8a892cf7f220603cc0434fa380c63e8a88ec8df07a5075603b819b05d607522cac2490b2905ae7a6807d003644dc89c816aa23301f43c5879b0f0a1bf47e65111874e01f42f890ed226a16fc8ba8fc8a21f17748b450f99e9a018c871c8511172430646f90b380fa42262f8880aa0f7170c3cc90ec806700cc0444fc781ce00b27d1d12701113af625d83d492cb1ea47e649018986144c48089651225257e03e878d1f9a0a9418d49478b861e3487649418be244b2458c93510d325a446a83d290a71bf42f191868ffb182c8bb47cf8ffa3f323dcd06121d91ede42890e30c3d1d6e3618f9888d315547d143cb89d633fa03ecfc71f860e84234805b10a61e2c1e58f4d00de01c47d88fb90bfe01f47de87cf0f721f147e28fcf1f9a12ec161875a85731b8431a407d9f8611a41e58f4d00e23ee42ff819300da3e6c0378fb100b60e847e382b900fa18043018fcb1f9e08d4260886880fb11a41e58f4d00e23ee40378fb105723f0c2ff819300da3e6c02d83a100fa0f647e387b71f8a0f7425d8fc10bb218d43708fcb046a21a23dbc46907963d340388fb900de3ec415c8fc30bfe214c3c5805b07423f1c3db87c31f9e3f34260875b8dee1d6c458895e879711a400880211f8601f41ec8fc707c23f042ec83ca921b25ac4a044699f8601f41ec84691f8a0fac1ee8f4d0b5316a47e0486990d2070a483c4250a5511a6483885288cb119428f8468920f1f247e348b19292236c1eb48a792ba251a434c88b1172237c1eb485380fa0f648c58fc6876f3eb41db8fbc813f159404f469180d6457a2d4c04b012116462b5904e881725f4458832e876f0ac47e682850f2232ba15ac8090efd04861618ebc817742cc7e0407d9f8e01f405d87cb1f8e048403e425986c20aca090d07b017502f6019825881773f0c1d0805b1f7a02ec037807100da3ec47dc8f9b0572064c2ff80bd056a3f1425d83d511ba236c48c8949111221940e1813d01b6229c5e340bd80e23ee42ff81931f7a01bc7d882b900da3e6c1d0805b056a3f1425d83d511ba236c48c8949111221940e1813d01b6450205dcfc3076e016c7de8f4d01763f147dc81211f62449c05e4121897604821dbcf4d1f8602ec7e2805b0022007403b80751f623e6c20585a901e63dfc8928fc309763ef47d68103076e3f3c8bf82bd221d0ede7d68fbd0f5616447e682b1050a0edc65445a99f863f147a685a90066440c8928fac8b5312ec12c440b9f863d3405d8fc500ee3ec425d80750c0a3ef48c4911d0dc234241dbc56508d109662d4808481773ef402d80bb00ee3ee48aa80bd83ba451205dd1551f7a0e8402d8fb104b23ee405d878b0f6e1f0c7e78fcd0bf6130415e90ff0dee3af205dc0751f363ec402d8011003a0edc05d80f3224a3dfa05dd155010a2134428896b1172214c46f82d51f9604a40af81651efe026405d80bd041210b45e5840b1f8210dc7e485d50c8e1b6434843b780ea3e6c7de915500b63eb41db808501e63dfc081805b22ce3f042c88fcb05aa235c4b5885f22b23f3414284af02451646370824904bd0ede30283a100b62134428896b1172232c46f90ff1f9e16442058fc10b5212dc1db45a990a222e446f91188b23181487c828c82430e84090440f89820af488843b79f5a0edc7e685cf095e0eea1dbc5d70dfa1cd4397878504da0d94155412183ba048212cc1dd0112430c08341218bfe4584083c2b922b90256023809080fb01f47a68fc71f860e8412c82b5012a023c7e2840f002a00bc02380451f823eb47bf84ab020e456c0908fb900d617fc1ea88d712d6232c89483b707763f3421684370b7e1f147e486e90c6616a43f7868c820f01f47a68fc704b202542078fc1056a1f2c08342599f863ef412c8fb1012a023c20a840f005e011c7e28fc11f5a12ac2c88fb900d617fc483914d097244747e790c1211109661d08069012a023c4868415081e011c7e28fc11f5a12ec12c878b10d145361d083d511ae23544b58969119624141dd914d09e542267e28fc11f5a12ac7de8fcd056242222c8c3a1033618140e982b705d63f3c2fd84b90f2e1642486c2b70572243212cc86904b245362df85cb229a3f22894c02f0096447c7e0490da2ae3ee2483cfc11f8a3ef43c58fad0956241c7e787ab1f9a0ac41428ca6920f17fc1d084b905761646255804109e6241c485896b1232232c4b083bb0b221d6a070c06b01c1229e0f78bd090d3040c255813b09e621a445c890c851b3eb47de8fcd05620a1465141ef8ede1362090c4b7097244a40a741079f8a01f47a68fc307423ec403484bb020e064c2ff83d511ae25ac465883110be023c0178047008a3eb47bf81030956003c09080ab076d))) (q (q (ReplayFast.packedGroup 6 0x159c7cc40679f86019c7e28fbd1f5a01f42f880811f72077c0458fb10976221a045cfc5000601f42f88fad07d23ef43cf80811f72077c0498fc100960e9c0708fcf1d7e3aec04f8969126a188483d91350b7e3f347e4808b09a2133c221408b8dfa0e9c03e85f10742022c001806f00fa17c40a6814f02f200a47cd82e91f96181c32385bc813f01f42f88fdc810301f47de83e91f5a17c41d08003033601c40408fcf0c16027c7d884bb07aa236c4a4886522d6458a04fcfad1f7a02047e7800300e2037a049c04121364184858408180fa1e7c1f484b907a223544b4890509e612ac7e080030096000c038808e80cf02047d68fbd000601f47e183df1f8244347e6804b07b2024c7dc81df00ce428c7d84093800601f47e183df1f820f64025808d80e2024a040cfbd00fa3f0c0408fb1013e3f042e280dd1f7201f42f8808d1f9e077c09e90ed0c3e1e2c363858b031620ac0bc88091f360ba47e5413d928201f2046c1df0f2a0234083d0bf0c41037600180811f6201bc7e180df01ba3f3a079c22502a1037e0cd82eb21010376001806f1f5a3ef404f8fc109b63dfc020807d0b8a17c41d08ebb0f2a025c06e84b709f60f541db8bd7146233fc46b896b119620c41dc8437014e02d405b8fc9001e30b464085dd0232089c657816f05561fcc87b40dd800601bc04780150032136c7bf804100fa17142f883a11d7e3aec0a5814f070e05f417080dd11ae23744b58919119624ec1dc83bb0c3610b421b84af0d8e3f247e685dd232216c4325864917e60d2429587f50b0605b42a740dd8336165416a81d10c123f2a04fc003221a103414640819f7a3eb47e180030206027c7e780811f7201c405e408180fa077c04040bd8336182c4a381d0813f0e842074085a256187a040c07d0be2000c8cf80d300ce3f3c4458fcd117244343d6893d1f8217140209107221e3f22017c20d1269001629184dc80073d3400180631f85000e03e8f4d005e07847dc819b03d23ef412080bd1f5a01f47e185f107423d341f680df096e0f5446a89691096235c4b588cb000605ac04290e12205000e03e8fc30be20e847a683ed01be12dc1ea88db1292219446c895d10ae00bc0f08fb90336027c0018005010204ec15b81cd0462091c06e8f9a813f3d3403e802f017a3eb47e185f107420fb406f84b707aa236c4a4886511aa25a442581e11f72041c0428101013e3e6c079917c813f12dc0cd824703a2073430482b7027a05c404f416b80fa3d3401781e102d63ee205ecf4d00fa00bc0f08fb9033607a47de80bd048321f47d8416b802201d40b59086820f01f47e185f107423d341f680df096e0f5446d894910ca04ec15b802f03c23ee40cd88c481bf01f47a68fc307da00bc0f08fb9033607a47de810705b601dc0e6859511b2257442b807d1e9a00bc0f08fb900ee066c0f48fbd05b607341238f9b048a08c475f8ebb029a053c0b88023002a044406f824101e63dfc11281690199041e03e8f4d1f860fb43068fb121ae01f47d880bd1f5a3d3401781e91f7a257c8758fcd003a3f0c0f08fb91d7e3aec0838fab05260a7412091111f9e13043c687cd1a1144460cd82dd0c16073a083cf4d00fa3ec47e183ed0c1a106c66f810709823f3a4afc95f1f61435e86b8fc4a18315b47d1c42508c1257e7a6807d005e07a47de80bd1f5a3f0c1d083ed03c23ee43fe8fcf21fe236c4a488650982066c3068cdf083601547d181cd056e04ec080812b0622257c6844fa380fa3d3401781e1128e3ee205ec07d1e9a3f0c01781e11f72066c0f48fbd218201d405e8fcf05ba182c7d181ce817b01f47a6802f03c23ee403a8f9b00220fb41d090ff0982235c05e896b01e6232c0b58f7e820f01f47a6802f03c23ee40f48fbd0f76041a860cf4d020601f47e183ed074200bc0f08fb9033607a47de87fd1f9e43fc26088db1292219409d82b7118b43040e947fd83361ff2017cf4d00fa2314017510b923a23e64b888f890a71ebc42951018d92187a858c39f0b8a4452225c3a72161110e1e6844b0885438e8298390a1af107c8804ebd87423af280cd09d203104b60668023025900be017807d0c1a107c62d4947848e3e8a171c39f07750a7e0c981c081a7064c2f980d2805f3d3403e8fc3074217c403182e3096e0f5446e88d5123225a449d884b005e43b42e28fc12222440c044402f9e9a3f0c031802f00fa17c41d082e3096e0f5446a89691096237448c893b11123afc75d878b21ae13347e789471f9a164c7dc8193038206fc15b8231062a0a7c14a858b031605e40bd8f9b069208d4892821b1f961b8c12e50d78f163d347e18063005e01f42f883a105c612dc1ea88d512d2212c46d894910ca3ec418c82b722153e8e124846485c73f0c7a6806305c63ec47d190d71f72438c88e8f4d00c6053489488dd123224ec893912522a544a68cc8f4ca24f01f487685c51f8244460289110a23b01f42f883a101170adc045915ca1f30d941a450e3a1f23f0a86bcfc3005e0b8c7d8819b10fb0b6c03b887d21830734304824708c93e8e3c590d68b270b6c18c42e385c63f3c7e1802f1e9a018c1d0807d21fe237448c893b128e3f343e390d685d3064c16a823522a10b8e7e1802f0f76435a083c2dd063100be7a6806321c63ef40178fb9020e3ec47d18f4c820f3d34031807d0be2) (ReplayFast.packedGroup 6 0x111c1e44003825a3f0c033806b1f72000c08f806f00ca3e6c0478013048e066c0e6814701e104b67e1806700ca3e6c001811f00de05e4096808e829b17c41d09131079d04b600a814a81270fd404941078be6064c08381c0823f3ec403380691f850406364861a81c3010485840dd82ca04b2055c1710315022e1c2904680fb09e40954067800601f430680670156022c7e2879f0f261e647de8fcf1f9a214c20b8096811702ac3c5808b07b2452205ec0710ff9022e033800301561e2c023807d1f8617c405e8fb90326022c7de8319056e023c0368f9b2166237448c8889038608c411a825f0dc63f2a069c8b91115022e045878b00fa17c41d0879b0f2a077c7e68fcf0dfa443c7e480dd1f62034c44588b911be24f41ea861f096e1b240a68fca81bb022c001807d0be201bc08584cd02d605344b48fcb126a440205ec00300ce02ac3c580471f8601f403880dd1f6202f47de87fd012a3f3c206878d1f823f34152831702560adc0809112817b000c03880ab00fa1e5405e8fce81bb02ac03e80dd1f7a1e547e7860b099a0bac88c40ab80fa3f0c0558fc507d2000c03380470be20e843068ebf1d76047c0e98ce5082e03841138fb109760f5468488dd09b22464429893b1f9a170c30d808f0d8e007409582930632098412f82d92089089e113800281c301f41f485f107423ef40ef80e11f9e22c403e83e90be243b483d91350b7e1f3a0e9c07d1f8602ac7e283e90006019c02385f107423afc75d81d304823ec425d83d511ba235448c89691276241427a8571011e007409582a505263f342e1861b0d8e098412f9045048b0e2c0c542418006019c113c047041b01bc04741d3823e01f47e180ab1f8a0fa42f883a11f7a077c0e98fb10976458406941d39f7a3f0c0558fc500fa0fa408f81df01c23f3c00180670be201bc085816b12d224d483d896482d7064c1d0888311aa07048b983d4823f3ee400180710bfa019a055c00300ce3f0c88280aa8177011c85140ab811601f42f8811f146202ac7dc80bb1f7a0c6415b913f216504861678348823f000c02380ab1f7202ec7de81211f6201bc08590a309f622bc188812a8177022c001807d0be2077c310893512d2220c0698fb100de042c34840ab800601c42fe408b800601f42df85c50175019e03e8fc31f5a019c04580ab0f161e4c7e7811f063104f6375822e823f01f41f485f107420adc16f8fb10976458c19983d4815702ac03e8fc301160fa426f80671f5a17c41d0860d19ca105c08f8fb109760f5446d894910ca45e48b1411f800601bc00180f38096023a055cfc30116019c7d6914b00fa0fa425c83d111aa25a448284f3095a1f047e6409f884a1152045c003220a019c7e2809f1f723eb403e8fc3074204f43c5808b1f6202ac7e6878d1f9e3f340018fad06320c6c16982b301e6450c7e040f380fa170c02084af20ee468a055c78b22f2000c8868fc1020601f48898fcf06320b4c16c819300fa000c8868fc10206444c7e780410b8a17c41d080ab1016235c4b588cb07721e1c0b585dd1f9102ae03e8103008217142f883a100063afc75d82791016235c4b588cb1062217c1dc800f023e10b405580f282d7000c75f8ebb085a10dc079c0f31efd053630382b481171e2c0018fc51f5a0e8403e806f029a3f042e2804101163f343c684af1f9e0eec16f84cd119e0c5c0a7894904f20404430408b9f5a000c7e2814d1f82010403e85f10742022c1ea88d712d6000c0a68fc100fa17141d088cb077210b43c58ebf1d76083416b82d101e63dfc21b81d302d63f22106c78b0631022e25b80031f8a05347e0804100fa17c41d0808b05be0b5c1688fcf0e7e074c4b588d707a5074e03e85c500063afc75d892b1196448c1dc863d085a03cc7bf84371f92177437591908117022c001416b8bba1fbc37a872e827b019c7e2809f1f723f0c09e8fb11f8a048417c88ac824301f42f883a10f761f1c7e78fcd0dee130409090fe827b3f0c7d6800300fa17c41d0813d1f9a170c0a68fc1008212bc0b5414d80961034851413d9f86019c001807d0be20e843e3910d19ca3f042e2813d0c361b1c0a683d51a12237426684f712323f3c4b08319056e165c3fc882a829b01f4001910d1f8217147e185f100ce04f430d8fad0f8e010425b808b05ae0b440a6850082d70eec43488c8829b1b1c03e85c51f8617c41d080031d7e3aec40588d70ac225ac46583b9085a03cc7bf84371f9217748c886472035022e037808a813f019c7d6807d1f86000c03887fd1f9e027c7e283e909721e4c1e888d511b625a44a4890510ca13cc2568fcd029a0adc16d91631f6105363e08318813f000c0388fc300fa027c1ec83df0b51027e001806700e21ff47e78fad00fa3f0c04f878b0f1a3f348868fc101ba3ec40819179222503763c58592813f000c03887fd1f9e066c03e85f10742027c7d88103098243fc46b88dd11b625ac48c8949125624ec4b0886502760adc0e681d30c123f2c0a68fcb1f9e1f1c06e80811a11027e00180710ffa3f3c0cd807d0be20e8416d81cd03a618247e5809f096e132c1ea8f9911ae23744b58919125624ec4b080dd029b3f342e186f70c361d5434c859d0f9a28c206ec00300fa17c41d087c7221a28c46618d1f1f821d2c2e2859d0d32186a04fc0030117053c00a808e8103)) (q (ReplayFast.packedGroup 6 0x109422b5095a0063dcc1f0900a878b1f541e25019869e4062848c56508d5422e3b3816a878b0f142ce4eb786123ada843c7431f99420e80f8690839f182c0e750818a6618f283dc1f50f9d41de2508114a0eb01d47685067870615742cb428f86aa068c185828ea0b710ac05050578bc206da741c1171d0541262d5913aa08f14f42ce49538e0a04323d2c7a512a61a4281fc32d051140f635086faa03714bc276857292671554499501983ea08523aac53d0ea93f7608b84b29f9f139438a87a49f9b126c27284c69f9707148724fc98cfa19cc2de4ebf8ab23afa7e2c3770d213f0e1ac871f0b51259e2c1896691ef126c2728743096a23dc3484fc1860e0e4a7dec6a10b2d3ee613682ae9f6b177c8b643c5878a25da7d9d0510b513ec639d812f05e53eb62ae893c9f3f41042ce4f9b8a9e10e27bfc609039d3d3681185969d7f1d0c3484ebd8c2a1b5a75dc9510fc93ade38c87a49d071c2c1574bf3837a0b1a518c117056125f6350863a92e325dc2c1857292d71d14164463b8c76165a4b4c4e90af525961c18691204a05da4afd09d0e69257629c87150b51255e38a81d292ab416c2d44953908226024a4c8fb0961251e3a98690927b0df4499c7450d211336132840a887710ec266886e9207240c4c2454f8a9e25da498c975099a10fa0d9c053036524be2ed81b490f3129443c4121870a0484129492d8086242c833911e913f1cd4397826d21f104360868276865f17cc03088c7053e09941bc823d113e0cba400c075100124ae2f9879f2135112e2ec844a924b013c0db4923a12a06a248ac053122901f62e9807c8e031c0413b48eb8bce015c14e45b1806a02222d0c5b10b421cd212dc24704b50aa602982a911d51ede01885ed01f21b343db80869233179c02b916c810b17b4042491780aa40ea033c05100cd24562ed8913854206e2485c283121524462eb87bd0c61243e2e990aa921717440d448598ba621622fbc5f7006203e485e490584da0bc20dfc5f900c203dc11a8087218606fa47ad11b038523ce10c834891df10cc62e48ed80820a040d448eb8bca06e2473c04307be06a47d290ec91cb09b41c282f091c7176c0db48d38086174c471828111a605740d448e389560b8a46fc6f10c6923762f381b691b708840db4837906e236a46ac5650c6d232e03688ca81e701b407948cf80da136a03ec04300fa06a2465c049011d231e2f981e1037d116603081e10065114e229851908b11ee62e287b910692006128880090a7214c41a48c5870e0bc245cc4a30e0a045245ac0691d7922ce0c18c4a916315dc1dd891c915f182c0e848ad840a16f2454c51d0a46119a326c5f10b8a44ba103c56d03010276326809d040d228e830861a9143345c2748d06912b18042ea86d90c65224e21890a091231094227488f87120d22445c3d10972222a446c5c10d9e186a445c8db211613d2444c15f0319221e2748bd0810b202c36680848e071c0c1204835807a20d2441c56d070e060243ec6b508c921ce3e4918a90d309bc08a4867884a1142432c071100521862ef809e90bf15bc0c04427884e028242eceb71d7214aa42cc4332155215e36c863490a7418441d485190761714020893720e60b8a41dc5c50c3d0b461688839a27a0b4a41ac4332141034e06982d09063177c0e648078a3a148c2314805856e1e22069c8df01a606fa401c249100318240e847fd8a2a1ff23ffc5610e71003e83a800e8ffb146423147f78a6a3eca3fad04f20311fce30590d48fdb018487a47eb87da43f23f4c7d51f69037602680dc8f9f0d7487747bb8336420a033c3a700cd1eb6036808e8573180415c4787874e445a126c6e304991d6e0c88e828eab1f54848416182a605820b9c15502e505de0aa81768e7f1f543f641ab832206aa0d4c1910351058e0a981628e130bec81f417582aa05d20e1c19303850f561d083d4837f064c0df46fb8fae200237ac7d7100d1a463eb88028c9f1f5c3ff464b8faa412231ec7d512a516a63ea87e887af0e841eb459d8faa1faa2cbc7d7100903861fa80e08b2b231c4394593918e21721e2c9250789160e49289228a9f2494477426b917209aa16cc8b905b10b5645c82d48a2722e4428433392320cca16bc91905ad13ce48c890a89a3246446e44cf9232219a266c95511d9132e4aa88e28983255444644a592aa2162211c97108450eee4b883ba862f25c418b449d92e223aa1e3c97d078d111e4be88a885d3252417442df92ba0b7a221c95d11e50b6e4b582da8847255c37d440f92661672206c9310b390f4e497859c879f24b42ce43cd922e144a1e4c9130a250f1e4878512878b245428943bb9222144a1dcc8f509390ede47284228667239c211432f916a0cba18bc8b3065d09ae451826a85d3228413541fb912607ea16fc89103f50b6e44781fa85b322540fd400f906a003a16bc839001d0b5641d800e85a701ac8ae41a78b9a069a168c06b219500fe0f2803e822b056c08a42cf8fbe1c22103c19d040d07460cd81d0839f066c0e7416f82ae05ba0dcc199037106d60cc81b4836f06640db42b5874e0f1a14ec3a707990a363f0864e84ef067c13b4241875612920d9c199036506060ac8180844f1f6c3fb41d386be40f20e6c3a7079107061d383c481bf01dc06f416b8ad61d6a096c3a71f3d047e2a4905680cf) (ReplayFast.packedGroup 6 0x465c8dcc1fd01de452c8dbc0df04a502063b38080851b10a414651b584de00b28d9c1fd06c2055c2a580cb208a08bc14b816ea31f0d84822905904e216f270fc53d0a72387a171c2e319a1460e2a5816ea28f1c2c1594d278ef2463a422c84511850b8e68a8cab23060b8c69382569f33148c2304d278d6212342b58fa3102a1ac469383189c530d8c0ab826d071a1f743bc87731159349e136838d05f21f74693815706c60d24121818b0ade06048a38f98915b416445683489b87098c19f82c70376094a6dcc04f11c536b61b98dc29b3f367c8be83991c52387c45e902d2275367e1a98db91b3e36bc1b89051227534f682983989a4f0d4c1cc88bd10da349c69e91711b59349e816886d0eaa1d7c69342e385c633428d8c1f3045d0b8e37582e29b870dc46e151af84e20d228d6c3a7082d0b8e40a86b105c6062a8d5c53d16b146a606d8176a343168c2cf878485c712342b591a506a60be40ac838f101a1bbc1cc88bd205a451c10380eb0fba0a441b090590632063413691a10ee61de41a482010b7a0b8c2f4870b054a16a4296816e85c708041b0878707820b8c15951a7a2ce0aca8d2c3a908c13e8682790d091e706b47d0808f08350a461b0829111e5468e028829ca33f03540978206a307460c668429386c2055c0b782932089460e8c1835305f20e648cdc8bd205a34444ae8cfaa2e712148b951998d2e465e2b7838f1019465629c86630b39460e8c1825ea323343c8238ceea31f1dcc2de518d890a114a8c4c76902d5461e1b89050a30b156c0bb51838f6a05aa8c0c6970da545fe242809ea2fb0d4c3aa87cf12f20c9c8bdc847072d45e61c3834891b7013c46d5177826e156c0ba49518cc211e44a89046a2eb148c22750478cc2411a8b9c0a3013d45c62a090b0a2df1a5c11c516b8c96150482f90b0a2d316f43b181c705dd459e19f822e8edb08bc0fe825e8ec71d8c3b685bca25f1ab435785bc918b09b446251258aca119a865c54b219525f61c0897c92830f6c4a044698fae11a2044c3df011102161f28084a21f1bac89750ff8be64492861c35321fd239e1f5910e8ba7174c47347b987ca1ee2429c3f110a519361ef864ca097178c8614fbd87023ef2430c42510c13c3e2a9904a820317b4080492b8b863c3a42cc1df125511662008458807700ec42c43b9874a0ee2211c7d9084509ae0cb826a85d3065c17441fb832a07ea16cc19505b10b7e0ca82de85b7065416d433387460cca1dbc3a3076d440e1ad9102a2af15748ab494786fa251a8aac56122a944e61af9138a26f150c89b490f8086243a898c607226106d62f281b49f8714e47e1514b8ada452a852c5e32149237602b88dca2c71f6c0ab836b044e1a1433a852b093e16f28b0c383204e408c2ae915702ea1cec09784d6a2bf14c423a8578a07f40fc10751038a7e440a8aec58d092d456e4bc9159908e3fc28abc3830d213a0e1af854110da40b40b08e8303a5251e2ac8946a2ab10942438466a2a70d3c1c850c38382152c86151518a7642c28a6c55d204e408c0ba82bd0d211d7e29f875ea2970e2c0778180a29315542bb486190c211428a2d08b1059450e28d816e9ceb154c29a85769ce739d4739852a9107051c4415141a046165c37d8511057e102a43cc301073100e60bb887901f9003e04c8039001d44fe2bb913d9f3a1a42825c4e1209544ee1a9895ca27315040b15137884a121c22a513588f203ea890c1630b2a25e42ce511580aa3ed242fc5710315212642481768ecb122404f475f816a058a192c7650ebd0b8e09290d0859b0e3c42f4089806e17142f880890fd62134425907321520b8c272911485970b3419282ca918f0184463407d8d2601f2852c055053904062e081009e2717748904f0f8bde1e34310408580d6021277fc4850e713bd677f8f131e1e0fbc77a4effa14a3bfc1f18ef8a14b0f741ed8f2091db01b423140d380d6034a43fc0430ba64292427c8ed109e21fa069c5ff01a523b62e988eca263191c40486db0d8941e683c859c845b013c116512f8fde2092896c05320ad447602b90568dd31ba4302911c845b178411681b6a257012482bc22320ad44a63cb83d0a24f15740bb51258b82078430f51238a820d7c2ce511fa0520e523dbc3ff0b8e079c3db485782ae05640c245f787ce17da091c5d50c02215a007c00f0245061e0ab8159030d44762ea863488131d9c26941cd8bbe012c20481cca2371a5c23049658aba259288cc2811945445e88b83eb07c23bfa88bcef507ee3c4a88ac06307a9444e32390c4a22317bc3c98620839b11140e6510f80c6356e0f1808885770aec6ad510d89a2252a883c557042d20de1ba839487a312e441b83d0836b0a8c0da51038172058a338c6710cf616f2880c3ab09a943fe29990510b3921f624680ef10f90b161b882c511570e5445588bea1fb05040a2802ca1f3140c26c50f7874e0ea422750f58e4a1cb42de50ef8aaa24cc7ce8576a1d716ac2cf8734a1cb14d4858493386fa24ca870c535216241b42bb50d78a6a42c483685788b27164c49350d5810603fa865c16f122e114a861c5e3122e45b443ac0c702dd147e291851f09ad085e0bb88750aed084e10b831f042542fe81190270706419c0bb869701aa11aa85ec565000a11aa859c4890c6d42c61ad80b302c542861c7882aa137)))) (q (q (q (ReplayFast.packedGroup 6 0x8a40e583991176408c1658ba303910b2e4a381c9209e15a45c041cb964e07262de80e320b61b0401681c904a506f60d887db06c2061c9119059031a15340c5825f0d02206c11387250e5a06f4136889f244247548d981ff024a072c01085ad209e07440be920e839743d401681cb0286483a0dec1b104be204440d9223031633448fc8dad197e318c1cc88bb1a22325468a81bd088e1d14171919f059513d627a825ea447062c1c5825f02fe13d637184f4a07b0de481e51c9841a472404742c9859204bc8a5522186c20d2410c82aa8c13182436246338c0a18ca90fc0c1014148761af875ea4371a5c833504386be410a167c49f0ec21c8c167428d9f920a342de5219884a450a90bc6c304a548568cb87b5105947861c1855d23c2419a909c0ef04a548461ef8f68a41f09b4176520d8a2e05ba905c3af200144861af854122411cfe4bc873ea413471410352078a2a14642355205884a11aa8a1c56508c13e662b28f9885230d8414882210542450a901c129055501d6305807503a14806120852a826f156c1c18947026e47827aac37f1ea947fe1c08ebe898f1e442634297852e0d228fed1c504de0d228e6c1ad056146ce1b081ad024e0aaa812c0c5204906c60d88cd0a3231cec37a507580e23e9a812c36102ca03048da82aa9eab1a848a0902520cd06c60d88d128d730e3435c44f3a2f625e20d8c1b109e61fe441441b19eaa0be413c81b120ea0d4c279818d073222f4460902d23213d5683a818d02ae3d544bc8847073247f48e64f55a0ea06340ab8f55236647f68fc8a270116459c3ee8b9ea36706342798279036241d41a98399118246464218d0f18c634548c88ce10fba0e348d9861708fe194436b519b8ab23ef283ac25f09e709542798d128edf1dbc7a9c14705e113ce1a9818d09e641d41bb8397117622f4813902d23360c4464a914104da0d845118cfb0a7216a438582ad055e06b40928a27188e47141c3856d1ea5466e1a9907506ee466a8e4c06d040d41d68e491cd20ea0e628f9c56507121dec8f95075917a40b47aacd11227633ea7a9c181028613fc01690d120b513ce1a98dad23f20e4445d88c1204e408c2608f5509e60c647a98c629faf14f421a859c9ea7325465f9141037a251c6238d0500de025c670808303e21f340e786f31ea53f4e065854b013d13ce7aa8dad06a647e41c888bb204613ca037c5690c5e13ec246841f082e012c047806f01d63dfe40384d489e7325465f8c63128e06f468291fb09e6025c67080831ea23dfc83a84f582921192279c78b07b218bc27d81cf09e63f520e7c1cf1da201dc26c44f39fa61bac37184f51fae3f64279893b020147ee3fc88269eab47ec8e483189ea73d4c1fd8f54a3f747e413c81b10316025c64a8cbf18c6345467081bd0f76020c7a8516784da46a404587df22cd451e08b9146a3f332fc1808c62a3ef0d4c2d451f58ef620328f9c6b1101947368e68d10a3e31444348503d8e8a40f2119c2330df5459e136808b070a1f848b446bf86c2459c15546b98d7e1ae48c751ef884a115c8bf8918a03340641a7889723b547b63608e1f08c90816102828ca1ab11cc86a4f999f3213528f5d1d30ebd47a61c6856f209e16f407186bf04a51eee1c7856f1efe1eec8cb51e783f21a6c11e51e586a21d7a8f1c0a30a76058a8f0d02502e9477e2b686b523b1477628b852308ad476e45e8396a3b303bc85951d7833e46d2494c377125146ee36191baa3ab1f841008348a3530d840d7872b055945062ae91a88473450411c4845908a03f2494c96d12f2453449451d18cc607d410851838196460a8e2c0eb23890b8e223889d037a0c041714233865a08cc1635189a31220b28e0c37f02ed3f1e816859c9c3f03b47e34bf382b609bc82240e98a820d7c437816081c703a407148b986c609bc09282af11721cba43ac12710e923ce06d837f230921be82f81d28c57226443742e397e60cb411b41b1831606c468a8cab05c64704315818d04ae0d8c40a91d5071e1ac48cb81590fba23cc1a48e1f0b56167c10c91d09c3f1f741b18349040241646d68353072a22f4816848d044a086410e82ad0e161e1c2d484531c3d23ce1c781590fba0d8c82c86b10ade12348d2833f04de1bac377846501d6039401688f3018a08ba8e8c72f05591de61b0867d035e08ba315c6b1031620541c4826d0fba05642b791970ef21dcc24691a50c56063424691a502b20d8c82c8c7d23a21094859854b0ce2113c07580e50a560ef41df802d0e5e043c157462b891a1dec3bc8815071209b43ee836120b20d241008d270c5606bc8df85010f0e105a8e5c72f055d41c6838866e9b3f0494093802c8363470468a838d0d66472c0d8856b1b3e05aa8dcc56b1f45367e0c591d5237203bc8598d9ea3ab34441818cbe8363470468a82e3036232aa8e9d053072d06c624686b30362062a714d029072d06c62b591a502d609b41c680ef2296119c1758143027e0634215825306c638a40ce802d024e06c415551d1a2fa33ba8e7d02902ed47361868c62a39747048e4c8151a29471e2578850a337466c1cb51c581ca00b23ddc1d50f7601d416651c389f613628e0c25f1a2a46f413051bf867e0cd415640e381c600b25ccc3a908d50b3e13882ce95872b0456185bc972b2e545cc85bca37b1b0c0c591bb871a) (ReplayFast.packedGroup 6 0x11bc5f0421982b20d8482c8219035a47f28d3c36100a201548d352979a12138467f5295867e0cd415947738ee646d62b8818ca34314cc8fb518386c6055c83bd059236a0d22820c5830af13f3e82083989f431a0c2448fd29747146423044f386a613cc8fb4b99a2760d4c82848498aae0dd442442c786e20b1a593c4771ad5259e29985310a5e388a036c6b10ad601b401691a5091a024208ac16f005a145c08a47738ee6217a45ccccd09da335210bc55706ea085a3c2c52308d51dce358877324791bf615786fd23951dce94d877312ce15ac40a838f0d62465c1b187dd02ae4164408857102f21e1483b91a5174644023c2d1a111721e148e24967902a0c623b9d29b17320d8c3ee8157071e41643589197102220542b5826d0ee62c9c1a480eb12ce3e848e54967902a15ac8f987dd06c6055c1c79059173209b4358919706924a6c59380eb23761cec40882f91f42460c94a8bc919ae33546658ccf199a11dc27489671f9d4a5694b8bd7179a2f645e18bd1110e14c41a9837325294a5e1cc88bf118621042c192970a6211dc2bd85790aa633e42768d089f43055c09281671f414a762c1857aa5372e6435883630ad6049c062816f0a321bcc2305299a2762f3a94bcced19ea33cc7e78cea97334a3c12b4b278d6215ac5cc8b26a52b154c84b5077a38a09bc83b4be7869e0d4c5f34845908a0e62949c47d08ee336a593c2cd164e488a8e5cf5323954a462a984c2a51f03bc358923c92cf259c2bd47858b6e16b43c2528da206414c82242e582b20b940c0528b83a20bca427c5e50e611c1601b884e85cb0d2417287048e130dc4384528988be105a943c19f0052007c0a582f68e0b04443828276a50b145c6ce528386a60bec7e1904112dd4a061b391828073036c01c51418702450213fc27f062d49fe077818aa4fb0d3414551f1828e452a119d0230fae47c4119527b828a01e292ec3530b3924f6811925d0a2224f293cc761093e134a8e8c1f506aa0c5a13ec53d0c79084644b831704fa084213dc66306ba40b413d85090b3909ee0fa835d0faa225c18b827b23a149de1b48348a4eb117c04f470985f61c22939c5e10d1946c60d091b08d3f1a7c30786d48ed31da4406525fa4be0bca266c379099949c62b585bd1a4e1af4406524586be4912937c707094209da936c265051140de1bb9036858b0994162526b9f4a1872162c2fb058949a61a6925aa4cf0d441cb525d84ca49728f5c35123d549961ac9046a0bf492482f8fc2a4bf035492f526388be081a930c59f0d89497e0dd823aa4bb1f5c3a28232847f08fc45d525b86ee49661848394a4af22ec8118ebea4ab409c811912720ce035492a485b90b60e623f6c3eb0bfe1fb292ac69704a5494e328870b044d47d61c491f4a4a3152433f8764a49f1bf487587809f8f3fc481588bd0a0a3f1a926c37122a5193e34b873b0c9d08fe8139126847708fc193823aa4973f0c67d48ab8b2a25e482a470991561c22924c3570a76046c0b0524786e20e52922d21d20be411a8bbc37b22ed490e38a82928d731ae41c85241802a007404742298a820d7c1149138a2f30d3c10841b1836209840c59179247f1ad4077923d8de6119291dc34f04291926324846aa4730abc02982ac857f059415f52378aba0e0c0ba514d87064532046c0450119449e1c19126a46b344467d84ef19c148ce82991528a9f10f42a78754a3731b0c8dc52318d6a42ca917c829245b15bc07786c32409080e10180c3084d48ae10587e6a453028c91451f9a3f23342518c70b14613dfe2b28f7ea0ef049483b5229822e05ba7e5c1431f9540de81b8596a44f080c82d468f8bc21a3a8b4c26d0e561c8c8b4475d8fc21d72912c6bb0d8216f2911c143027e00b2160c37d0aba455c1608174a35f1f7c8d75221809a013c15851e98e1a20ba43ac54b06c621d28dbc56f1f45136e2fe84db02dd240e48184c2a33f128429551798362095a8b7d01f208b0d3c1cb4f57837645ba492d09d0e5d1dbe1c3876e857f3d4c49282aa846f0afc11b4f53855617941574f518e7613727a4c38705dd2e8e2468502964f10ac23541cb884a122423386ad03952c2e1369178839310940e4489f816e19ac109486f8a9219fc113462b8c56085211cc381113a08e239fc377072d08ce1bc9023088e08cc20546b9a082074a165c26d1ea50a96218890e847b0e04350823c852721bc8b842298b2a1cfa112cf511e9207947ab41cb8912119c35785bd0ce207262f1844e837b15bc82741b1837a06c43ed8361030e06340c5854d039207f41c5834905260a541148226839306c40c6854d0316061c0de87db06c2097c340881b044e0c641528295070e08940b7417d82fa050c09f8fa0837b06c43ed8361030e06340c5854d244641640de81fd04aa2fcc8228271039220ac2b7904f0396089c343867704461ae42de82b1232e182c09391e883971f6c2a6856f209e41145f981fd06c24164396829b0d7205bc8cb80c501c646dc16641c98362488c0c681bd030e1f6c822827117e6022c0fe836120b215340c58729044e1a1c33b822304520ac409381cb161607220e5c1b1244606340de87db030e022c0c5836120b207f45f9904504e2203c394854d044e1a1c33b822904460ac409381cb23f206c43ed836120b207f45f9904504e21ca411386870cee)) (q (ReplayFast.packedGroup 6 0x1e029a7cd751ada1c7c6ae534d80920a84920812aa6971bcc3ed87dd266b163441441dd85de077485346098fc21f7412486089227014c48946dd8f821b72866c1dd21994cbe3ef87db0e5d35666bb8d710d423562882c6270b7916261ec9105265e4cd4096932b269616249a683e707c23bea9a6ce4f07b639229a5d10507b24cd4096932f2656393477b83f30b123c4299ad32f220a0f6448c932b089e16262c487db0fba4cd2227c5290a361144116844ea66b1f243768822a6634cc47268f1107fa3c52998d3311c9e0f8c72b533187ce0fac791532fa65e44141ec9330a6674cd472683df1c914cbe88283d926664cbc726533387b20fe41f69332a17742ec72783ed1e214c8678a8f2f07ca4c8288ed11d26963c541ed8f22a6970fbc1ee8f10a23b3bdc77d83e31e052376294851b223a237422a47958f161e543c68edf0dba3c2a9a4c63f0d9219ba8e3cee91dbe3bbc74786cf238d4d1e6738cdb0cd631d29a2c03711254d0e3ef87dd0c160bac3c453418fbe1f74305877e8dbb1f7c3ed86dca67f3c2c3cc8f02909f1f7c3ed82a30f8e213a36ec2a3109d1a3e36e868e89ff13fc73b48398fbe1f743bf8781096e0adc41c533d8b1a3c8a41cc83921914cee027822121b94ce62c590da806300c407c808681a71f843ee86c50462034a99bc43721551a3e3f087db04461a3a99ac3ed07f23bda999c9191ded4cc648c931ea65f0f7c48c8e488c3b1704364861ca65b3cbc1f68e56a6574cac72b8f1507c23c0a995d32b1c920fac77b532b87ba0fdc72653299dce0fa477047938f261e7c7785327a64e0f7c1f48f02a64f3c541fa8ef6a64b1e543c98ee6a6473c640e68f10a6433cc40e68f22a63f3c5c78283e11cb14c762e285c31e1541e623a866120f14c6e2e283df21d94c6625485cf0e414c5e2f98620a62b110492352f586ee14cc97a531389da14bc8a453118d4211a2987c3750aae4232986c35d0cc641e2985c7b10c714c2645e88c3260f21b481685830fef1fdc0e953058606491a46ec22111b936e61108db8a19317fc86441ab808606aa981c30118b515f68e9857ca603138473a52ff86ee1564841d083256d4bf64369042a08315548208fc4981b000c7b881e31fcd302697e8c0908de303297ec47d08ee382a89ec55522794bee82f8cdc980b11ec2408c04a5f3151c0b7423f847e0e6297bc2f90fa14bd61a99149227e2474493902d108e47dc3c8839492c7258c8fb52f386a6198c7cf9044a5931ca496452f18da6210c49052ef86124ba2976d29d11854bae3138416a5d340944b452e787063afa92cc34d24b14b962a984e90aed4b8e1c0913ea3b315b48ec408980c60222887c7c1221d239e01a88e6a44f039c91342058d760812197c1e1065d458e2a69162a07f0d5481f43c586a60f12970c56508c542fe2ae90be91ef156447b50798a6641e28ebc3631b3e475c15952df8836140a96eccc909d63332871c35121c53d362aa8f4d0aed317e62f84eb18b50f2e27883caa5b7245c15552d9a5ae2cfc2708b3ca5af139c2758b68a1c7438c0b152d58a42118a8e0c0db23814b4e290852908cd1e162b284d48a3b14743c252d19a3e13c46744fbf889a3efa95ad2b517954b3e298852f1af136166c28d6d09c235ba6c2c4eb09ce3612966c72b2599469e8d382b4a59b06bc2f4428d8b7a080414652cba00a4aee7b292bb1ee94b261b28226a08341044c2513da27a15e27a6cf4d123541be2bb906f09894b1e2aa8fc4a58b15541bb834f21194b0e2aa83772119086610c923d8dc648f2960c531256714bc675527f8af64096220839884331b8c10c4b0b8a9a089a35fc37708d10a56290852908c10a460ac8b0a843315c40c5927f0ae2086424486831fa6063210cc17902fe03ac072856d02b2086493f85710de64694148818d0dd60d8435f91d7204a0a5415550258332088408a42918dd60d843e0818d0d7e0a448eb82b3052b434c09290d10279086e1d585b70b5a1e0426942198ae2062c93f86f30ae21dcc413868121b60d840ac856d01d605fc8d2821920b20634959821b052a409295fc0a325730d440b15005a57240141f0900ea57b4ae47b292bb87be3daa95cc3ed07f23ff25bbc5330a5e2dda95bc3530e7d4ad62758bce822b0d8c6cf91d70229302e298852f18150a561b287db02ae15341a48295044d2f861fb892c964f2f845938bdea5670d943ed818d03161534072816f02ce413c6cf4e058e8a1d4c70252b1999a138466752af86ee13ca956cd0109c2342a955c533255314bc6804d3b8a6a14c42978d3aa34f015c8d3527f8ae249fc12b52a78a6214bc5a952a58ada062a951c36521ea089a5d1c515174544fe2aa913e8d7f049c06281ad00b21afc3e091a6a54315c441342718a92113a137c26f04e1249649282b2a4031f041594271868609c4900529f86c6475c15782ad0332367a94dc54b089d1fae3cd87ea93c308944f0529786ea0e5a607c5330a62303a443c88717ad47f627090f2a3470c64158510da01240441f68f709fab177c0e04fbf8bbe468a7ddd10d0d4d3ede1ba91ce9e9f4a5c27484ed19f1223e3ee826d111d3d2e2a98576844b3d3c7db8f4b03b6079c1124fb79e9e07a40ef82249e973d2c0f08fb69e9f3d3c7dd81d703c608927ddcfd503b23d7a7a7cfbf1f7607747a74be188fa) (ReplayFast.packedGroup 6 0x355c1108e6a817b00240208f050b8217c42c4934b1df61b3c30f893520721f7c3ee84170836034c2cf85e501be3c3405e8ecf10720b4c27d8804817b3c2c78285c10d9e187c49c8411022e02f483a91c7056e1e6c142830e81bf00240208f050b8217c42c4934b1df61b3c30f8935089e14a429087db0fba037c14a8ecf0253200423140d380824d2c20d80091e0a17042f885891df61b3c30f8935089e1f6c3ee80d31e1a0a5406f88651d9d037e85490390742064c16990c90e9a1d4c4178d8f0cae360a069c00900823c142e0934b1df61f843ef819901a616f430586071d9e021478440d3a696002477d844f02a22a72020c0092696113c2c487e10fbe1f6c0cc85db01a604a40208f0d0c0616f45568a9d0cc22a92069c7e10fbe2a5c2de8601052901062ed934b00123bec2c487e10fbe0664094804101be1b2c78486010c12034c767404183324d2c00485db1df6113c0208151886a236c73541298dbe0a5206fc0df154a44146c640df8c5e189455485bc80831e2c39d87e10fbe14843ed87dd0a4a2a743f585bd09a613dc0944009a696113c1d085890fc21f7c3ed87dd0332037c02081510b9606e42ed8009086235ac6c08a9d1532360c85585bd119217ac31386010c0618946bf8d7d0d96194c7a2873d105d00260dc85db02a2037c9a5844f0b12066416887df0fb61cbc39b878b0f861eac3e282791e463cb477184ab00110b463f087df0fb63cac20a84af0bee362454f86610b7a18946c341b982a2037c020934b089e16243ed82d10bca0ecc2f881b91e5612bc6c48d790cc221420dcc89320c206e21d9cf251e7a10c42578d7885a305442e580df00824d2c22783a10b121f843ef87db0fba06641d982d11e4a10c46c08a9d1532360c8558d7d0ca616f446486cb0bd640e479d882f218a181c76b8f3f0e960b4a168c3b302a24d2c22782d108621b3c6be42d18be205442e580df00824d2c22783a10b121f843ef87db0fba066446d82d11ce21b2421b83b11e52360454e8a991b06232483986530b7a24dc417860726361cf479643b382a2037c020934b0b121b1c1d988db05a10ece36381510b96037c020934b089e16243ef81991e4a10c46b58a9d2156106c4668049128606dc1049099225e3cea168c5cb0be2187c49b907311260ec4738415181be4d2c22785890fc21f7c3ed81511e4e178434686c70dce3c942f88851095612bc79193511e55054606f934b089e16243f087df03321a3c0a885e522521e2c1d98623095635b454f82d08c471f843ef87db1e623cbc34686230c5e2a5c2de43b38a52148428d85250be2024c3dc8f31045a39ca0a8c0df0d1e4d2c2c481510c1a105c6b684ab095e3cd20a8c0df0d1e4d2c227858911de05442578d6d153e105c41183b28d1f037c9a5844f0b124d4c34788ef02a212bc6b68a9f10460ecc79c48238fc21f7c3ed8199045a178473b85bd0c4a1a32347d34b089e4d4c06f85f1104610cc4298d790d9a12bc7a1868f1e81208e06f934b089e4d4c2f8858902a212bc6bc885108f22f8a3f5cd830e8635ea111c2230d2906e62f886cf107505467a0822d1cf504a6312882281bf037c029934b089e16240948151037239c43f5841b1ad610dc82b8f268fd70aa479585890fc21f7c3ed81990bb61b6479384370bee105236cc5db0fc21f6c373868c8bef360454e8d790b7a1c543138d7e83734d2c11681b91e4d10563ed8d6d1aea12a438a8f230f9235ca0dcd34b089e16243ed88db0442176c20d8d751ad619ac6ab415182524d2c22781b91ce208840a841b982524d2c22780df225a3c9c1548f2b0b9e16243ed8437076235ac6c08d7920e61c540dc8937082a4c6c79243b1807a4cda094c0df0bee10c421983b10251193634686d905290ece2ed88db1cf10ec602985db11b6415c73c4129886610c41548589109e04a46b683b10766025c3268e691cf639dc71e879b00c6250498d464d855208b47758f391e821fac72d41298862213c029934b0836193492081288c9b10cc1548053011e016c0b28e691cf639dc3cd864c909f0aa49a585890fb6244c15085e11e824d3c9a6841a8bef4d2c2278c5c83734d2c22787db1b0214e43ee8d83153a16246b587e10fbe148419e83430a4a066420b85db122a16f430286270c060bbc6bf84d31ac61c546bd837d11ed037e9a5844f0b123a540dc8d6b01be35e42fb8e97083212a47d48e9e8bef1f6c6c0884f1d3e1c543e68d7e837310c42198e9b045a398a06fd34b089e3a5442c80df1d2e1f7c3ed935126963a542c487e10fbe0cdc3ed834303323a7c157934f03720064024804f0b7a38fc20d8e630bee180474e4859866e1f6c1a185e10bca3d4c74d8e9f086235e46c0871f1abd037e747934b0b120cdc3ed83430332137c06f85e50bb63d4c74f8417269d037e26f87e10fbe148429280df09a63a8425c8797154635bc6c582d1a5d616f206fc85909760b4474485ff01be3a3242cc4df0fc21f7c2908525265e135406f8e8d26ae432474c84d1127621629abc7e10fbe180c2de8839153e1eac2548e9ea65f2a8c6b785bd0c06105a168c7df0fba12dc25d8e8901be3a34035880b05a2134415b893b0f1221643018e98a35b18bc8d651298bca4cba004c4b9001244a29aac6e50c114d4e2f287df0fb64d463df872e85bb1f7c3ee860b05ba))) (q (q (ReplayFast.packedGroup 6 0x15ec0da8a168437086c5088a09074e2474436902d2272448c05186512319086e168821b123a21b48169139086e448a10dc06d141215042bd857909be15442ab85530aaa0c3c10d841508770ea424681dc8437086c5c94415945e49144ca430f8aaa154c2a883ab082a123418784d30ece2ebc92289d2882b008400c83a70823023c20c430f970a49144df42d3816a10ea168c06d111216341d38efb1df20eca0dbc491036d01b6504830f05a201b42088415123a01b42c582d2882b13dc513441180da137c2a0830f08ea11dc168891d0aee15544dc905f13f228bc3b98a46861f104423683a710da40b41874411923a104403684df08da15045088a270aee155c2aa89df148e43043588a2f09022652169c06d09be150451382d30aed104623681b7142101b623683a7082e1bbc036422386ee0e52036c06d08da289c11181b78a8606da111c7e30b6616943468a2f06be088c2ca89790543411c5084223a272028c50882230ac20e9c42b8411086a3c1c1504411874e39ac15043b38b020a862c3904e80db11b41d3806d05422474436902d05a20c3e89c9123014619442298a1080db11b41d38417083215442ab855505a60c3c317821b08da16ec01580190752009c03684628437440410d814715150c3e2a882d30aae11b418791010752266c0bc8462861f120451742d38aaa154c2a8846d07522e4c23086b1170a12044df42a18a8215dc15082a3943e138450b42a18a8215dc23683ab05420a8c0db851509a60b4c16eca1709da28da169c767148d0b461af886d205a3f5c89c42a3942211dc4ca42a1942e0a841af886d205a1fda150c46d12fe0ea41d58d9d0c9e450a111c433086244820eec6b108c106e6385811701d106de1d483a721ee114432880a3224106d625484ab01d106ce1d383fd07d63fea0a8c83507e2228a043c05d01ee0ffc043410180be0402094c5c70c3d040601a8d5a81bf0d7433185330b39015e22285dd038100de32392610d19002601b800900ae179c22e40d3916a3a9a05fc79b00823cd204cd3250f263cda024c35f20a2448a01ecf1b1e8a12e47994037801223744754009807a11b42278009006e037c78c403780123bdc01b8f170b8a00f4236804900f6106c1cf844f0b1214a429087db08624d147068b391ad6232483981e903c224dc7708ed30dba04a478e8f1b0c7e17b48f48100806f01240048ef7006e01ec01e846d089e16243f087df0332176c0698f190b9610c485588cd1286026410481511e36180405f85bd0d8e2cec85787c90831054636590988133002477b803d01a63c642188049006e16242e590ab119240e42ed839f0fc21f7c0cc892f11c600642de86030c0a026478f8ed31e3a43341518ee0817f1f843ef80be81a700f4236844f0db102fe30086e116be16f2024c0091c9a0124047803d08da14a429088ec813317ac30086030c0a3c6c78f8ed30c7e1bdc0c9882e809f3b8419e83430c06181478f81dd1da500f69a5803c80831e643cf8eee807b3c44004d34b089e034c0048e710a5214840274009a696113c004804101a6054479281b51e56037c01e8f270b8a17c41d085890a5214841d89073126e02640d982a11dc6077c3cd8ed5020204a479440998b8a0ec4839893711a210dc79587db1d2a12bc6d58b4d1c46196420686630e1a186a01ec20900824d2c06981511e4a17142c48f27007a3ca431f86c9044239c421b9071076100f6069934b007a0884738403d81a64d2c79382090082054479285c5001216242948521067a00f421b83b1119a04a442a8ed503c2393c02488cb1d0e026405f815f041a06040c241b58b8a162429485210bca037c46d8f271ce210dc1d888cd128606d410493491e5204a476a81e103be06e20dac5e5036e06d40248ee303d2393a0dcce4f1f523b8a0a8d34b052a4d2c36f87e10c0214a429087dd0459034e9a587e10a5214843ee822301a61804370822c81a7088c0208151086210cc371934b089e14a429080d3009e39e20a8c22300824d2c22782d102a2034c79c85cb0b12182476b80bd267606e473b415185a24d2c227858905a6382c20d80490f5a0542169c22305a218249a5844f01a6002429485210d9e3b640f08e5b1196118a027c04f0442437423142d18dc6088a0dcc58f0761034e3f087db24e501069a5844f0fc21f6c0208f050bb6034c0208f0526963bec3f085290a421f740dc86c70d963c24300822d8d8a093c23141b98372088e9a582948373010478285db26963bec22787e10fbe066430085bd037239ac21a86e116bd06e60208db91e0905469a580bd8a524b52020d34b1df6002422785890be20104740815111b21344221893b01be3c1c367888d0f161e5478681b91cd6236c2f28f0b0f363b7c05e82dd1c92078476741b9886a03d424140df8fc21f6c2f08222817b16248958fa91e0e22343c59339267d0106004934b119639240f08ecf10020a52004d34b089e16240048efb017a3a4415480411e0a17c498e80df1cd608b478386cf0c3e24d4854815121a63a020a8c0652111037e00480411e0a02f4748805326963bec22790571e0e10d43678d7d0dc60a52020c0092696113c3f087db0bb60104069c64d1e0d02f69a58009089e1f843ed80bd1e0e178434686db052902f69a580091df6113c2c487db017a35d46b5866b086a) (ReplayFast.packedGroup 6 0x285a010c4810aaa246c49089272046210c4238fc50dae0e6439d860d25ed0066502802705ba01b452383770aaa0fbc26f802100320e9c51f8b7706a6023c20c846d211906f695284e281e3009c07882dd0e16281401384df00da1ca451f8a4716ee15548fb896d12ee408c2c18fc507ea0a8a078c5a50b6e0ea42718736804f28142ed802713b100ae240927e804f161c52381bd00561e2c2b880f1004e28fc2d989de837b161c2b8854d148e06f40c5458780564bd451f84e3075315b442f402b940a176c01585910752296c2c38bb68b2300ac2ed85710752296c5db8bb102ae03c41a980270b222a0a1d4c06d148d00ae0158994861f14bc84b402b946e0ddc2aa802b13d60d3c8229097118614bc2c1857b09022ddc40d8b72805728dc1bb85550bb600ac31887db13e60c3c48d89272046211c7e28397069a27640ab84e313f215940458a1f0ea627fa187d1490af614bc528846d10360ea4187458f86ee15542c4c5330b9500ae1bb85550c4618c40158f4d212e1a841a6881b15f500ae01580190b1e162495346238bb6188c318cb7706ee155484b8353147d188e2aa881b0e52047c187857b1236409c81191411f7a295c3118a7e8c4b12042bd4007800e0b72111c351044503c651380f1105a20ac2b784e28c4715b427146038aaa3ef22fdc4810bef0e0498844098aaa10222f3c21b12650fbe26f83ee8bcb20fc2ce45e187ca0ffc7b041b3944e162c0d9400789be001c8d68a0888d30df423445db8ae222222e7c375208916b61b98396894f4bc42bd443b8cc21b4a1d5d333263d0ea61d483a70a96032c228430f861e271423b8b5e85430dd4933406d940a01b42e7885f037a14b42b787dd101e46d42d683ab123a40b451f835305410eae1518553143d0c3e23a84a683bb0d4c823406d901e01b4078885f061e13ec2b7843b07561d9c26e880f0f92137c2b8857b124e211c3ee856f0b5a00648a290a3092e07745a38ff115a9173e0788a2e8b970d4c84b45bb8a6a0d4498745918fba4c3c29685908b6714cc1a9930e804f11b4013458f8a6a14bc52840278ad600841d48027216a1182278c7b3232d10ee21d89c508fa2d0221dc48108f626ba208cc0908ea30120eec3a703ba42541ef83e187da3d8a078c81501e107761d38ffb036e402a078d1b50b0e46d43ee80f10ad616b2078c5bb0ae203c42b5843b0b1e2d0a078c57107520eac078856f0d6211ac21d877302f2140c00384d5168e104457440f181e20f841d4856b0d6211ac0ee80d508da2122078c3e100420ea40138a870ad61ac4235843b0ee603c45368a6502d613c418487170e76258a220c441072906f60ac81bc87c315ac21d8b15000e137c0ee8489163614c42d9881510221dcc5968b3315ce0f8431e45bb8a6614c45b145b388da07722d6c1570a96413a0eec3a90ad6077201cc37f007106f63ee81bc8b3f1c64826458f8a06001a2c4c12b2501161e2b584e28aa30ddc2a8458586d605ba2bfc7150a2915461a6925724b514561a98fb289c71f6c0ab854d209d13468298160895741b42bd44a7890226d2241c3811e9901b64ec806d147d113e1bb913e882314cc2088b3d088b24748168fc285470a8c2bb444388ee4232208cb3f25b23d2a204c4770af10fd639d840884373e742b941b383660fd437881b307ea1b7c10d41b3804200641d381b3091610420d9c56107ea001c2d685a5075218c440b881d0f6216340d98b4b162a2d1c204846303060d4c59f80d514da156481543f5874e0fbc245841687df001c50441b3968e01b4526400780320f64010809107b216b42d283a70366001c46f81b487c34a744bb43b3a21612ca0dad00507d610041fb8ffe800f06cc00386ed076606d21ebc5670a550ece1d38443073b0f741f48f66836706cc1f041b5874e4aea003c3d90b5a0e9c00381b5257a24447ba41b5800e16b41ec83ef07ba0fd44888f6c800f06d400384b7088a0f642d285ad074e4af431a8f74800f0fbc1d3932b089e0ecc7bb848316d20ebc5ab80070ad6413c2a4854b171a01b4529400787de129c1d781b5170214bc5c2898d0b4a16b41ec83a7257a3dd431885cf07c211b47b58e511caa0e745c985550f6240347bc891b124217ec37b83c71086001c32186410da1001e8c9840d11ae0ccc00383d68907113c1d392bd1eea16942d683d90c620eac2b28482889f0fbc1ee844f1edd120e3d884d2889f0fbc2548a16888b4b5c5c084e316d910261d58d9c87df0f642d285ad074e3d947b083e90c6a3d9a187c56b061d06d61d3932b07de06cc20483dd07d6391c0da44439ec210561fa8f6c88130fbc0d983a72656102472581b488130fbc0d983a72656445c0da43ef874e4cac1d983e1036b0ea41d581b487c30e9c1f08f651ed60f6c7b843e1874e0f841f383f31ff90f861d3900107c240221d9c3a7222e394a168d3150af5086e2b091a480db01b4444858b074e086c1d9858d1de9086e1d3858d223906d62c2857f0a5506ce0d983a7036906de1fc9210836b06d47b083e31ec506d61f783dd1ed106ce1fb81b2832f24742bd4195832a065c18b406d8436289c2c5858705a201b40db81b5267a10542c68f20836f00640af8027141206dc067806d16a626e420480b5092a39bc73884158b02413a204c9b9248a2dca187c3ab0811086e168806d0436)) (q (ReplayFast.packedGroup 6 0x3c649aa8f1b0bda187449b8693034e02347364063a652018c04380bf07d20fec07c80dd26464c9a07cc3e9000e1f843ef93271e3a3c6c2f190c481bb02fc3cf83e9001217b49938f1d1d72245c0f28e930c3a3e9401f40bf80c6021c79a9327000e002476081e50b8e066c30687e10fbe178c48b90c50b7a3a5c9908f330bd6182c01f86c9013249aa027c031012e013c03180879cae0fa4726406388020fb478a4041817e01047734061a1f61882027c0330062316c0048061009e3aca030c00903ca077c758404f83ca076c766403d9dce0a0c79a40359e3a0a0c7704031812e00c4377803300120cdc3ed8343006a391472088731cae18e498587bd1cc20ab472f8283007a181437486351cb6176472484a902ba37ba01ece6100123904722833d0686390c17781d7057500d601880330dde21cc31c930b0f7a00d4236803d266218e43c5804f00120d0c19b82ad1dce3cd40f18436809f149429084d300120d0c19b82ad009e078c6ae8d6f05063d1c25c8f1c809f149429084d3009e3bc4770806307a1013e0048343066e0ab40278eef095a12a4747844b1dbd013e3ed81e3269e36147a380611e3900f60048343066e0ab431c878b0a52148428d87db0a4a3b047648ecb07fa134c42e806309720f446ee871f1c2900d600487db0fba00d40428002806b1bbc9858873006a021c2ec82b90c6a1814027803d03c60764766404f8fb61f740429330807b0d0c19e860505de149429084d30fba35dc0278d6f1ac21d4c01e8f371de23b740d587ec810f021c3ed87dd03c602f60428ee2810f1bbc31c87bd10e600241a18337055a1f6c3ee8087010a3c8c7958be11df5021e3ed8eef269e3b9c76f83f71c89017e004805f1d663b241428e8a80bf42e414182871d1d00ee0048ecb05023a82018c097010e00cc774809700623b5c0048ec31cb2078c21a8f3f0fba1f6c04287e10a5214843ee82950dc6181c1164031800e00247618e59006a3ba40f187e10fbe1f6c3ee819b00623aac02f80870202213442590730d2642a4042890b1e4a3cf401d85bd1e2e17ac405403b80123b0c2f185dd1e0a0a9479c40319dd2021c01d8030810f1f6c3ee80850b0d00ee0048ec31dd20cdc1a1803b122e0ab479e8283194500ee0048ec31dd20cdc1a182ab22323a62018ce591e2e018c0048ec303c63c141d587051d3213fc0048ec303c61f6c3ee8031010a3c92018c03b0eb200c2042c6f32669018603183eb111500ce9a580090fba064401985c70b8216cc8878ec4806702142d280bd0b6e064407c80dd0066018415b8009010e041c49b893512761a4c85482f5025216c4765412980121f743da8783096e432475c80351245041e2f987db0fba041a043c1910b4a02f42db808501f200cc2f987db0fba021c49b81078c3e06fc98b40878252041c0c885a5017a16dc04280330be6064c3498087232504a62db8a06820f16942db8191010a03e406e87dd0e9635da043c5a5017a16dc0c8808501f2037401987dd1aee17cc00487d30e8a188449a893b20720bd446386a303f23ca47638e3b006a06a43ad808706aa0cba019c0f91daa3b6c01980631da503e600481e103ce3ac206ec085032216dc2d280bd00121f6c3ee80dd1d8e3b6c2e385f300c2041c14f878b2072209449a86c70251037604281910b6e00243ed87dd0bda037403085c3053e138c81c80031d9624d436687b521fe20943758ec481bb06442f680850b6e16940048eb11daa00d4366812912760bd4043803300be3a942d28e7f1daa02142db82f902f203e40c5403380123ac401a85ed0d9a04a449b86930eb608242e381a904f224ec17a87b71cce03740198e8c8b8717b400487dd00c20a7c81c89351256138c0018ec90d9a443c87f8ec489c717b414f9039126a1f6c3ee85c70252041c0dfc6c70f162092042c0970322169405e80091c9e390c72e8e410b8e076c0428e4c8323138c0c880971cb106460c884e30fba16dc79285a5017a3cec0048ec31dae076401a81bf0fb60be407c88288323138c79285a5017a3cec0048ec31dae07642db8035037e0be40c890db01f31f6c3ee8d651aea35dc5ef92b7047e03e445e8d4510da060c89c8d248323138c2d280bd1e761bac79c863f00123b0c2e686c71e4a3b5c0ec85b7006a06fc2fc819105f21f743e087b510423cf479f86f719c2359454a8d7717be2c9c11f882f08ee351449f909923b2082412b45b789c6025c2c3424fa3a222f205ec6e3017a093c12f45b38012171c2e18ec88b4b0a5437186088b23002476381e71cb9161e85d8f251cb20f9c78b44e38f96462a0d5c2310a5214843ee8d590de211820aec6f70ba21e3c98c8ded12b618a40ae8deb0cc606aa21bc2831ab910d619e83430e760bbc853443386ea0d4429a8431a3a6058a1fac6b1236d0fbe7f8902922810ea6240908c874f0cfc19a82aa85bb068c10942a398b2319c1848c54837b4ac466841b3836606f47c684311f1506f621a8437200106ce8098f910866401a078c30d073101b61a68fc0804f1efc08f402186a24c1200cc7431f89001e0d985db13b2009c4ca801908da12040038a2e8033281400c8571004e0b740de802116ee01b49618a4680430d4c1a68afe8033009c26f80f1132a0b740368a470aaa28141b180190a9a206c1138651145e120401085790a5e) (ReplayFast.packedGroup 6 0x4c3a12dcf7f08ca04bc34b91e081fb164c07e422d8aa6069a011c4a10282135a00ec023003a001a115c7770ee200c210fcebf203e088a0fdc557238107a6059862b21c907961a98f9f072d0786212836b0a9a1a2c08f80cb22fe412c83241df8aaa14bc41f8fc283b3138424d8575221612d2073c1fd0182039c82d41d786a2134411141d5822e4bf20e6c6bd0d6e00c20e5c21f04560d220dfc8071b3906ae69e90b083530ccc0fd41a78a5e15da007c1772086003c89c41298aba04a20c8c86b12da05420aec3bf018e11420a8d139224605360518651226d04a61c190272046449c2cb80d50d2e455208ac49b0aa61312083c0511f7e0a742f18226800f001c94f4101800e475a07cc0070519038e00392a281c3001c08a40dd800e41da069c007230502fe0038d9e817b001c91140bb800e49c204cc00722d1025600392248127001c0e54091800e44ba046c007241102260038e1e810f001c8e2407d800e47b203ac00701c501c6003918e80cf001c4564065800e459a031c0071a4d017e003832480af001c889404f800e3f22020c00722c500fe0038762807b001c87e403b800e19c201ac00721e900ce00390d08063001c2de402d800e00b200dc5330aaa1792000c0010fb614a429087dd010a006c37184608037162c4144001806200cc027808700c6013c018860d0066000400d87d10a52148401a880126aa118a01ac5290a4211ac12380748037001c00487e1068e14a43ef83370a42178c862846b08c2015c033822f0de6096a000c063006600243ef83370fb60d0c00085e3122e0aac3984001800e018c019804100120d0c19b82ad1bc2017c02a804f0336006c000807720610006020800906860cdc01982ad1bc21f7470e80010a420cf4292803509ae0bc47098df50ea60bf477840358a421f7402787df0a4a1fca00dc00700c600cc020800906860cdc1568de100be015408b87db1c361f7470e8001009e066c0188521067a149400d8023006a48246a7803b244e00f49a0916110d6410c0b28d36807b0cf402085210fba387401983430a4a135c1788e13026e37d201dc8af05e23b4201ac01b0fba387429485210176200c2c880351b9a118435086f31c2d00d603e92268003001c01e80630082013c0cd80310c1a00cc00487e10a521f7c290851b0a4a021c000885d0be200d401d8279007e182c2de87870b7e017c8768055126a42a445a83d51d46016c03281d505d6042c73e80e320fd00fe29285290012148428d885d006a1f7c3ed84d31c261f442f187368077013c01e80010a4a14a400485210a36217401a80330062021c03180410c1a0cdc1a1803b0e76134c7098ddd25b61f4201dc007009e00f400085250a520024290851b10ba00d40188033010e01040cd87e10fbe3b2c30585bd0b7e053201ac009096e12e425d8ecb26863a8a000c03300c6010400483370686000448b82ab1aba001c01885c70066013c04380410fbe1f840cd80630002178c2de89170c1600f401a803b0972053201dcee105023a4a01ac03b1de1000600380310066013c04380630082066c30687e10fbe00042ef85bd0c161f446b9400180120d0c19b8033055a00c42e3804f010e00f4020860d006a3bac78c8f410be243b41418937126a378434990a90fa206a445a80011d5a0f5425b9342806b00241a1833700660ab401885c7009e021c01e8063008200fc01a805f0be243b402a8937126a24ec34990a905ea069c45a80711cd23a9c03ec10b22c901c614188e71d5e397c03b8090807f00241a1833700660ab40208d5c807b018c020804f006200cc004833706863b0477385c703ca3c5404390ed126e1a4c01f8e97122e0ab401e8d5c80c7010402780310066018c78180091d82010c77381e50b8e1f7c3ed8f15010e174c8768279007a24dc8398693121e21fc39b85dd1e62224c332866b012a3c8a031c041009e00c401980630b8e021c0388edf1dee07942f890ed126e24d449d869321520bd401f88b511ce3a4475480bb1c9101c604385c70fb61f740388ee10be201f40f38e4510ca3bb4044861b0d9a02f2044c5f1126e24d483990a901c222d474780bb1d4d01f62f885c7011243b40498e45126e24d4747807d2152034a043c7df0a421f74292878b0fe60262038c5c70fbe14843ee85250f3e07944968071010e022478e808d0086171c3ef87db20e61a4c487887f035209e439b85dd1e32224c332866b1e2202563798e18810f171c3ef85210fb614947268e5f0ba643b413c893720e61a4c487887f0e6e1ccc2ee87a91cb6134c730866b09723852038c1e5125a171c3ef85210fba14940388f1d010e023649b91111e3e1ea43f94087925a3c7402187df0fb641cc349890f10fe06a4216820904f21cdc2ee93471e3101c603881e511a624b43cf85c70ba643b413c893720e6025404687df0fb63a7c73187370762177474d407d8216011c03e4063801214a4290851b0a4a3acc75a885d0f3e17c49a58003010e018c720408783d20222031c5c5001202344328e651d8e1b340a8404180624c9c0198031009e4ca4031870b008200240438ec103ca183478a85f1265a0f949908f23017e1a4c49b861d26aa3cca05fcf150c1a4cb40048ec10a52148428d8525034e02347394087a652018c3858041001210041f483fb1d72393478881e5039a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x207c40e87db019a0a14067905906d21fc40fc8a551f1e29220fcca0123d60ddc52140cf830a16d42d785b906de0e2c1c3817f02f61b143c084670a3e275405a91eb166a07e45818e051f2d03360ac87db0b6a16bc00b819d033e009406680cf06d20d24126817f22a90a160c28a0d02b2204c40f87db0b6a16bc0ce819f226e1fc41a4838b02fe1b148aa41f996522b4c3508b3483af066c0ce82f4837316d42d782310d8a169c0cd818f033a16e40cc881d1646263c5ca8b09173e06c435087d715ea0d3413282fb072e22ec45e88c1204608cc11c88a5094a210c8cd874b0ea207e40fa8b7d158206e436986d50ca21704113822f23261c2c3df87c1014621341458ff31fb2116407f41b988da11e490c8b58826b0ec41b781b903ae04d451541d796522cd40eac481262106e62978b1d16de04d62a68373090204d4282852f16f2180c4be89870ca2211c9648397069a2bb209ac48106e64c445214133871627ba074c31913c100a64ea8a3b13ea417c509400f801e27540eb8133147600a4074819b033e066409a82850372075419882ef0ef6290a0eac199050a075455a8b1307da206458641d586a20dc492381d50d7104d609a82b194660c0c4fd41358336067c0cc81b90662483c177877b056204d2074ca3b026603a44ea4029947604cc4ea80e91476075c01489d48757028c842413382a2075c1e8836113aa28ec4f388210265075e4ea83ab03ae28ea1d5c9d5075603a451d43ab85f20eac51d89db14660dd45cc8a128757275417c8a3b0a8226440d589e706c217442c88a4283af205c0a883111042075a158c37106ee0f540a38b1283af0be42a089fb14860dc415885d0829714ec0eb41358a820d441cb81d509e5012629d887080530d840dc400f8ba6275451d8049001e16445198029061227d41b089e7103204ce515916b132100a651d85d313aa012400785910a8200a419b836113ce06ac4c840299f9e074a007c029003e052c1a8818f1466262450d89db06ea156c1d584bb106e2e641528279117622f40998135204e21b400743ab94660be418183ab13f512ee2a08351097625e419b85a889770d44423883713b50ac61b082b087db3f3c32540e989760fb40744259833e066412c45d3902e0122158c9e725e628aa11ac2b30f8e0aaa10fc37103c9012651d8a430092054410f82f913aa06642a092af256e075638588bd03aa0ac20dcc19f03320ab40dc82aa843f01240a889d50b5e066c2dc819f043e1cec3c4831107a20cc41b082ed046a2ee456685410356273a11ac029003e052c0a883d106c227540cc828517161564565819913aa0544142837707a20d84198819b002e067401285d3019a3e0c8a9817911763dec81186f50d2e08d41298ae08ba702cc4e5428586ee0d442a08284843f01240a889d5043e0d8451d8151148617461bb85d0843f01240a8821f13aa286c2e98a3b06ee0d442a083951176408c4a38ab510e2269a2e9cbb916262b344e78371246645c22e8c351033e06642a086b9228e075a142c6b91462075a10fc19b06220a12024c9d5009228cc2dc85af0efe066c10f82f9050b0a14179421f94860ddc2e8821f17151746521837706a2067c0cc85410ba21ae40eb870b0e2e045c57882b306c22af40d589ba8ba30ddc10f404993aa0d440cf819900922ee45898bb30ba60dc401086b9117a1c2c38b886d1602410c08b82b306c22b348b889ce80930d440cf819906ee176c11188bb117a408c436902d0ba23afc5c580490d72410c89c90550ca21c2c08b80a315e20acc89b836116aa02e455e45db94660c0c5888b070e864bfa2e9cb1306062eca2e8cb87128e2c3a2e6ca330e8a27ea2e5c9450d51171e17d85c586a6461c2d445c38a721c5427289628b7b41ac972459182b216422dbc129117516ce27681a68b6314cc2bb45a58a6613ca2c8c7dd071e41621f6c3ed1425161e4ed8a43228227ba2c2c54d0b091486540871714c5138e2718aea89ff165c365857889c71c5c5b044bb89762bb438a8afc89771c5c38f8b7489732be45d28717175112d65cd8af50e2e2e72254c9c713961c5c4d243ed93ea046c4ea42858336007c014819f02963d240a7422996222ad48be8b0482a3264411482f9140212a41a9815107da20dc45d88bd205a0fb41a98821050a28aa0a8c4a9140208a417c8399117a21b4816921d02a22832254c81d1475124e17d8398845308a400b802902550a168238a0d0252205c5214229903a28ec4fa881d10422804142817103060fb44c88a2b0452283440b844b14850a165008285132e0fb453d815f0452283422588171511112e95b8437917a10d6436902d02a10a16500835906ea0a1440b83971176409c8938a42850b035440b837506b20e5c45d8a430336409c91b812f2046455c39d82f320ce1a5c2b0858b0b1a22a48b089fb026e286a114c5b50b4e005c012842d0cc202d4067868d1f123df4142822887db276c0c189d487ab0dd41bb8a8887a3005c014819f0332480a1d8c1570fb60dac82c43ab8b5e066c2dc819f05da0bcc1c4877e86872b1c559871715950cde51989f50e2e28ea197c49308a50c967db839885fb1dec0b542f5870a094a175c6b310190aee1ce8f608573159477f42a5a23e05d214fc53f016a438a14ac3751c524702146c37506a24082143c53108ee) (ReplayFast.packedGroup 6 0xed47c240f7833606741c5921281a729bc3aa8a5e80e30a1c95b88bb2046003c01486b523be122403880d30496486453a92ff128e1cec1198a6681a710948aa81d7224a29e45338a750ea64b1a038c00f0912109414392b71176408c813837700ce00a435a8255033606742ae925502ea455c094838504964494069813700e22af2069cb09160e12f42c74071a56e22ec811915706ee15748138175224e05544618583118213041a987d5229a04dc16082c316fa2a8420585330af216ec10580f703d5019e00780290d6a007c1438255033606744e7899f256e22ec45e902d0eaa26c48ef84250912265c92a83850496269c89281371375007e00780290dd620640c3819f0b5e1f742d385b9071a019c14382550b6a01c40c4816d02d21d9400f8b23158627048be8b58803f003c0148819030e067c2d787dd0b4e16e41c6806700e206240b686eb02d21d9437982550332007c4d48ab70bb62c5c23b8002803f003c0148819030e067c2d787dd0b4e16e41c6806700e206240b686eb02d21d940ce8025003e005c0698815050e0954047836d117a40b48d0833706850db6014800f103206240c3819f0b5e1f742d385b9071a019c1a5881504aa0e5c1cc83750bd60c345404337a3421d542714287811e28ea038c0ef033606741c69216801f023c00780710ae220a2038c071005209668dd826083f7155c2f2407180520e343ee800f0ae201c40c4415186a614cc24080cf8cc640ba007c029011e16bc2d385b9033e003c4148187138206c43ee838d00ce033c0c491bb06d9033e007808f10521f74014838d00e3033c130400f811e28ec047800f140218141ea826102a214e45bc808f02a214e429e850506a60e5c45d90230c0a00a42cb869700e2092c8aa8a0c80e3066c0ce925514e1003e01485b50b5e169c3ee838d03f6003c42b8070801f023c067800f165e292c4fa905f163907ee0478a3b011e07ec3ee819f0b5e00a41c685a70b72055c033834b102e0674012801f002e034c0c189e71456023c50089db0cc6173c45e902d066e1f9a0fdc00f14962adc59489a922d62cba0eac3810a6607520a8c353072e22f4816800f03ca13cc328870b0b820594065825902a212e482384e28053097c0148a00819f055c1b390588053033c3ee8257011e00a40ab83670c16164482c836f0712161c0fd89b10a7a13cc0f2870b0ca220542e084a902ca09620fdc08f04ae033c01483670b221f740ab90590712161c40c87dd02ae0d9c82c836f06a60e5c45d90270b22182c30684f303ca1c2c32885c102ca096425a81fb15ae0a1c53041fb83f6205429044b5902a12d22c3c9cb15c22aac5428b1101b60c04192855710322e72014c0cf04ae023c00781890b220d8401440cf84ae023c2c38b3515c62ee40678ff1117a21b4816861b0c162d9429e84f303ca1c2c32885c102ca09645808fc316f1161e500808f1476023c4c892b71176409c30486050b0d182695b88bd205a21b404782570c12186e4ea904303a6045c38582590051182612b860b0c11183629991aa8c17032c34185c08c13264450692b71186160c29e8409144518160c1800e8be711dc96145ed8e2e13ca2ced023204e15742ce81748bd717ac546808f1556267400b819d003e0094549825704c245f454d85ed155e1f740698a8f0612205455345ed9556066c0ce92b7117649548ef8a5c8bd7023c5558a8d06ba0dbc5498257072e0e341c5838511762abc52e914d15211796240930c8bbb14cc4b88fc28aff0c342bf45db802e067400f8025071a2a4c06981a315c9174e27090968ba30d8444745cd825e3d42254c9c71396269425483090a2917060ce819906ce08ba2ddc53303c916767d89156880b152411342e78c2e020c20242e185ce0b841a44581928625622a7c66b0a9d15f61b58b0a89770054008814e88b30d747e7859c87e302f48a5439d86a2425a1bcc30905090266188809885c70de4171411589c204520e5c009039505762a5815c8033155400c434587d60e720dbc3f1036d008e2b4802285d70e34175401d802a0072108c355042108e63eb823882fb0d140be44418672370a15fc363057d02661c2809887eb12241fa43ed86e640621a0cfd5234d03e604880f884df0d0413743d1869a1c22162c34d058902ee1c480ba80fb16bc03e4357816e4352032c31100c90bbe075927a85530dac08f868b01964a04154876c850b11042bb423383364a1a0dcc7db24ed023e0478990826b0e341a440f585f6099493e40cd86a20dd42ab85bb072e03d48e7408f819a1f6c1428369011e061c82c41338aaa25f2074c3510af9023e066818d05de0e2c1c3817f06de023c1ab80e9037204d409940e9819a20aa047c19b002e007c0cc881b0dde023c07441b9819a2c8c0d88af5069a2b7458482fb072222ec1328357173e08cc3a28b9b103603345848357173e06c457a826516460d3456e82fb072222ec11987451736408c4a38b7d050a0da42da85af0d8a06e428c909087630d341d44357850a0da42c882ee866308640d842f5869e14bc96142ef819a062a158c53520390a16066818d04ae033412283b083f30d5c3af40cd903e280406683b1103a097c1c58385071a0ac41cc88bb204607e2126c4f709b107e652189db0b9a455a067c37706e62b8a066c18502b2162c2c0858d1026)) (q (ReplayFast.packedGroup 6 0x1f540c88a250aa60e7c1d283a104961d4c51a89fd142a0f244fb83630622138c097811511fe23e425984b1022e1c2c7dc44e384da064451282f1070e27741d283a309c513fe4ee84e382aa22c225ac53306a612d225cc5330b7a18f225ac3a507460a14194832b116112a68228aba88070e841d2855320dd0f36834891f0aed041e1b5854d020e161402a90a5053a177c2be43438a5e0dac2a68191073e0e941d1880f034e140448d891d11f212cc25881170e1605bc2be8fbf1e023bf41e3424b84960ca41a1424b8fae0e941d083a30ab21d0c480422b97561d545624191940608ac503858b132616340c8878b079a100c40f824a88070f341d08a2d08fe4022125c24b14290f362778a14832306444108a3485a712f48ab419183220b4c5078a3513ba205c40e8a45046628f20c8c2d3141e0e941d183cd0306275c51a8a1d02a6205c40e8a45147a1f5c2ac81910a820f1a1e6c1d702f210940ac85430ac208ac000852b0942075c043816d079a13e451a43cd82020f3426c9131226d0f36064825c82db1584077816c87930e7c1d28fc30e3e42da169c3c9142a0b4c11583cd104228b21e6ca0709de28d21e4c2d3145a28544108a3505b6207c51e43c5939226dc16d89cc8497092c51e4337974e2dc416d8baa85a70f2416987d707460e941e6855d02aa0f1c45d8337147a20741e28a34866f0e941d1833685a712a41508a3d096a12a4169881d073e0e941d083a310262ed45bd86130a6e13bc20188e1093a23e421c84b10ca21c2c2be44b589520a841158b4910262d12150c39f07460a82254c22b09510b4e16989d6879b0b4c1e644a988e211e44d642d385a6264a1f8c37503c90a861a9853d05410a8e82a83091f9d08ae245822a85270d4c29e82a284570a4c4c9822b1026207c2a28a0307e20d445228a1506ee14ec1cb8871117a27a4436868b22e6058a1f8ca2d05a6283a115c22b14790b4e23c82d286870e941d085590e86240c75f422b845613f426f8a03142a092e16d8a348457264c149822b1406112c501837723d6283a115c24b04550b0e136876e85470e7c1d18479054319847cd9046845708ac149c343058508ae5018993054608ac4ee8a35148a05643ee8a1522761c5482f8979052627dc4f488471fe2008415043d5886e0e62151c22b05460f364ee83438306275a151c3cd14060ddc3fc822b054628d41a183d514390d0e1bb815f14e60d0c16d43d58fc6280c41283c1028e28544fe830317310f063c28f991efe127c25086df2512023c1e080868547054c3ea83a50746156415143cd8456150429c8a4f030629ca161c9dd04570b0c409822a85a70e7c1d191e50a7e0b4a115c22b14890a864f8808b13f908ae11582c3103a280c09488bb0b9e0a841e28a5903c22b221e2c39904b70c344f1422b941e0b0c115848b103a096c0aa87d70aba0f144bf81db079314dc50a43c5870628d475f8a1c84b715741c1825b01aa05dc4b2887b0e76261490d848b076b218c8a1436d8ece36721a1c35309e60e5c38a84ad117a4bf452c42c3947a280c50a87d502aa0e941d1853906860f1c4b6913b146a205c1618a4486870dd42ae855b148a287440b8a3522762e644bc8303108e27f417e8ff113e10cde29e866107890bfe06a902a85b70e7c1d287150a7242dc89d42c38faa0e941d182a3879a0a1e42392b68497205c52242338b6e4ada115c15509be13f427b8a1d146a28542ad822b147a14e4119422b8ab60e941d0822b098641a44c0881325ce2912115c743045508ce1cf83a507461f5438a8949079108ae4098a44845301d40c0420ba1e20a8a0f5c53d0811076e1d183a50775075e24387fe839b19d4018419f86060bfc650419d995e0bec66a419b86ee0d4c97a8533072a1e5c3ce8955258d066691691df1055063e298840882db121c39c41699186160c45d902306ee155429984ff0b75005e3308016820315842438fa280d701ac47a40f99946308408d8cdc81ef191c324400f801e0fc2071c00f03990386007822a81a7003c08040d1801e03e205fc00f01c502f600780e08177003c05f40af801e02f204cc00f0175025600780988127003c04a4091801e024a047c00f01210236007808c8113003c0444087801e021a03ac00f00e90196007806480c7003c031405f801e017a027c00f009d01060078040807f003c01f403d801e00f201dc00f007500d6007803480e3003c3c34031801e00c2016c00f0059019e1a692c280531d9c8cb4025870240d200fc1f50479005e29e81e4801f00a4007801f0d6a03dc0338a69166a005c2128489004a0354125912712ca21ec39d898501a62c7c4a382331605009607b8a6903ae44945818137163d005e014800f04aa019c55b8a9313520a1c04785b50b4e066c00b8199004a1a540688b170cd602dc7c08f870dde076c7ca4067803e00a400786b501ee0f54033828706a6095404783971176409c05780711512034c5c7855b22ee05dc58980d503ad034e007848900521ad490c40af86a61ad407b83d5072e22f481688bb0336005c0ce802501a2034c0b49255070a02bc1144169959a45f45b240af82aa408c81386b501ee0f541a987d50d8e08c42d3819b002e063c893923722ae419c16080d901ae0b0c09885f50e96102c32286a9128a0b6c8be898b1066464c5a7829d015e) (ReplayFast.packedGroup 6 0x46ec91684b598f645f467643478a660dcc7f885bb25e6230c328866118f6160c67680cb0c4a152c8bf8cdf09d633e20bec387040e05f40578529068e487a172c2e5232d12ce1b98dd482fb02bc0be84a98856487a0a7cbf30116053a22cc48108ee389a226c35920f110ce84c85810e410a1e1438926819b0334219440384da3a0a1e6c4811a0d0a26288850f081646c414440158a92047c212868b0a561bfc8ee809f0bc6117400a824087930ddc8108fbc82d305a47f843c592ba41ac2d943bd86e642321dac6810ada056408f8549084a122413883b3a13a178c04790c0874b22ec48d896d072a16c43ce91a085830e0c3eb8155204e408c160840a851f15c405541ed834607b43c6828f245240fa0c8c169256d002e005815f032206321d1c3890ef6065a1d0c3510e7d0e7e3b5876100610cde1bb916f1f790bae3bd82ea85b70dcc8f5425b8f1e16a2115c425090a450a0cbc56b032d076e811829282bb15a40ab8485084a0ae4295815d0942021a006c569007a0602005c191144a275c005800d04b6264c51e822b0aaa1f5c50a852f14060ddc40d8a2d09020ea42bc832103b50a8628f91248527165c34886970e760ed212dca450016003412d8a3c83b7076c48e411586d60b6c82581150b09096e407822a8497030c063802c8137175c2ea857c80e7152c2128485057205748a18073005a038c04d8860845728542768a3482a3198c22c400d801a002c0a8824b0a661f541d283a3148a2774501899306a6096c2748553146a15e448d83c706520ea4115425b89be287450a84eb09da281c51a8767102a1364516817905420ae4507424b849613b450a424b948a28d44c9848104572054516415182e20f32006c00d001628742708a14827349e420b83bd011d003609c899308da15540068477090211f45078a2d140e3e8421291df22860ae44f489f10d2e03540fa8024827315542998579124e211c95b8a02801b155429987d5074a0e8c4ee8155078e0eec48d897f10ee07ac2bc9067224e283c236869701aa2352005c00d0456002c29983a507461f5c2aa88b1064204e4501400b8016287451e800d045615544eb824b022e280c149815103c2096a16dc055122e3ed42be42bd8f7e15f2149c5550fae0e7c1d283a107460a4c50785310ae6246c48e83c7093a10e4328857d214a3bca149ca0f08ee264a125ca0313ae08ac006824b25020ddc2c285550fae0e7c1d283a3052615dc458891d124e23e442382bd0afa1c2c25884a8857b0e7c1d0844d1de5092e0068377045615543eb83a50746092c4588321212d0a4e29782bd2502096e55d834f06ee15541cb88bb1186408c2c185970af61a5c236921882a30e7c1d2852f0766069a08acfbf0af900360c88a25001a28d4005800d022a28f45018a4504b6264c01588111459045608a8b89164226f45c8819116fe100c0a88b830ee62bca08aca45045604543f18293078a26aa149ca03052628d2165c38f0ef60b2a149c22b02a20a4c17c830313fa1dec1c482db120a27da16dc14713b90a4e16d87e300562bbc3b98336832f2034358882c82a314cc1848fcf0c7900364eb800b0322065c522800d16622c945908151102a2caa0a8c5330faa0e941d18151079229aa0a8c767232e1a5c1c785670fba26ac24084a70ca219843318b1905262ae2006ca3d001a0544115c191144905460a8822b102a270a115c4750541054608a89bd133226cc3b39197102a0e3c2b385330fba270c0a889a12502045c115925d0ca20a4e065928106ce152c0ab84251fa647bc295845724c608bc2508055028a00ca115c39f074a25cc47d84b3136d054629992f306e605ac4d1400d845600340a882930807045453b8625123a249c816884701be3fc455f91bb15b505462998767079a465c40a816b02a222f4461902d0b0649742bd86250ca211b45ae8fd304b9054634b853306a63fc456c8adf0a9612040a8902f072e2ac4328837101962b4493a8882879b06440c5400d832206c457b800d16d50a4e40a8b8284570a4c0c8822b102a2e5a115c293022a11dc2bd891d124e40b44238ff1102a29f456f91bb04550f260aa855711610d0e2508141024a21a20cbc191073e0e940cb880f10360d0c5d08b67175a2dec29783cd0e1612c447c891d07910f360c88ba10a5e0e7c1d2857d023e194456783cd123a249c44b88f9108e12cc08b858501464114193923a879b06445d083c98c4a27421a1c80f166d065e40d8191101e2e845d6847516f614c41cf83a50746065c21c86510afa1c2c258910b0af5065e24e8196822b155c08a42bd8322092c5b5853716b5092e297853116a104e629987d5074a0e8c4588329212d04560aa83a3074a1f5429983bb123a16c2006c5390791002e0c88a2513ae002c2978a148017064451283a1074a002c39d800c8017064451283a1074a002c006d29120d2247c7a5400b832228942a984b7001628f40068a45032228941a18a14801b06445128553074a0e8c3eb824b146a206c5018a2d06ee264c1d483211161002e00589fd032228942a983a507420f3426282bd096a280a005c1150faa06445128553074a0e8c15b840309fe1f540c88a250b36003400583a50b320e8c0b88139099e15dc4588a0312c2247419084b50eae40b43c885a8879b06441e68a24880706442018a24822b))) (q (q (ReplayFast.packedGroup 6 0x1dac35790bc809f013c0688629259910264b38dc91b7e371c2048dc4805f00bc41d42d199ee340c6638cb31a3e11dc27682fb069a0b422c3c57d0d0220aa282cc9d1a06331c9418d20895332942548cb089df0d4c961443192ce10c42778cea886313bc67a8431197113be1a685f2896714c471244a986a617ca204cfc320d61022218c2fb0e3e17121e0c497078102063598080878313ac90543b38e2e1c7c67f42a580a608ba133cccd08ee166466985551f8617744b684df25ba408c11ec48d052507b601e81c3806612a20c4cbe918062ffc5fe85550c0611ec7ce900c822712341e040cd8aaa343200ac4c5017e207c6838189002a0612024c587216100566678bd1098a02fc0668189102634341bb80150092166c34b86091176408c2cb8505184e21c463d404997a2333c0c481c3098a02fc0668813002a34341bb8049084a15842a287db02b214ac63d9045117622f4811889d10da044c85891510a0a3ef46e840499a8236d40248e2c8227158469481f5207a08f469a80d5070e45540c090490225005621285610a8a1f6c0ac811f002a028c3fa914b0966309c67c83510a7610c20e1c4c5103a02fa0ccc36b023e032c345858d2195062666780cd098a02fc0f08183102616440c486090b6e31120c4c189017d03366838bd1098a02fc6678199038603341bb85c083872074676836b1026060c2c882310a8a11e468687d70766122c6848c45143205542ae84ef19520d34184926920560a9481b88bb117a230406c80d70d3a1a648118897114a130442191570b7a1cf43a2840d0a7e0f3c26788850276070c630826703da0b7c20544ef82ae1f6c27788bb204e408c893906701aa1a5c23244ef9a1218241cc808b060632f21d9cd0919be11e467c83af09de041c2c6858b200106666838ced17a2333c26280bf0332204c25991eb184d066605f8bd1031206647aa8c928333060c6224189898a03364098d0c817f02fc6824091884a427404840bf876606241d980cd03321814667860d0aaa0ddc262867f0a9212243b2856d1122014487390b30d2e1abc3568597017e261c2ef917a8c1b0ecc0668605199e06642628bd123be20446ea8d43056236da1d9c4c5033218140c582178cfe15f40ab8549091210942b683b3112103360cc84c50c0a333c5e88255019a204425981e1103619fc2a48765076a028c10b85350a5e34fa10bc60d042e0d4421842178aaa34a410b8d22819b20440f08d43019a0ed46aa460d9a8203346a9421781b6259410b87970649182e43691e48c13411463d4605898a06643028ccf17a218240c78cec8c13206c49388471a120e641868c608c0b066426288111a1917ae062802c8bbf0d441a68d2e834b197c0d28212879b185475e92530f4506660cc8d0485cb07cc06a869705c90b861bb853510e106665e883cd05c2333c0cc8d0d18f64b142978cf88333062c66782e10bbe341c262880f17a231ec2f4819919d917a61a784810a6202dc33285eb22be143421f88f1108e226c2f445eb869e24744938897108e17a622c83272089177e262880f199e2f441708d07192631ec1b990451186160c7a7862488b302dc33282148227044c12042e1831a3414262825f05522f442ef818b199e0e2c22c81fd02ae1f6c6768d0d0a624b0c35f834d0d2e03bc8a585eb1951003e1b4838b02ae07f413a87db01ce03bc8a5800f05c2031412981070b0a024c029809b0e4e1a1c2f445eb84a601dc0a745df8316176e8dd825e8bab1a1c33b80308b83309c8f58cec8b7b184432e86d68b731a6c32a86d288b3078422c428d851a455a0f5d21d20da07aa2dac37723d516be2db839689670ddc259459988ee19840994103a46e419c37b85f501b2040c16b840c8ae714cc2bc906b0ea9158e30a830b0f4d13166858bd1068e333c2b18ced098a34342b98233188915ce2b18183184e112c67644c597a2158c67683530ae616bc6228375072e22ec45e9027205a1b0c21a8c270b32131463d45af8ac648b4676457397a2158c676835319260dcc7f888bd0b5e311414a8505086a309c2b9881918f64bcc68345af8ac633b40c182d5184d158e2b18c4506ea45f463d85b51926005c2d745a78aba0dd400b853d06a6079427983970cce195c45d90231f8a419c2fa86f70b4d16d62b18c4506ea14f41f781e51a1a198440c8d068ac745f463d85631926060c61392450b5f0954683456385b6060c61344c59032158c1a98487084a1b0c40b846701aa131471b895d1c5513161a98663098a49744ae8505205635422d3c6a9114e0f3a2cdc0ef22a909d63ef82748b33060c2438fd322aa194406a925d0a0a14e40bb8d508b230ddc1ba8d548b0f14141e445818cde250c1e745739fe222f4816848706a63f4c328925d0a0a14e414a8d5085ab10dc7f8400b80160b521e7c00b079d1036005840c8a7f002c8c9440f8016103a1e9c00b07a50b5e00582d68a4307fc05744ff86a6036c7e344e3a26e3ed4842431f8cc211e43f486d3063e0c7481944c59b6a38b425ac35d23290d1e1a38d04842340b43ea925d215a1424108434783162f440c68d0b199e0d1c68384c51926477c12a84b4898b0d1c68383530a660dcc7f888bb1186408c2c184c51a1a155496181eb0b2e11b467686972181131629988150ee634242f68ca8868f064468683471926) (ReplayFast.packedGroup 6 0x60419d84270176220c02b822901fa140c04b81cf00f103f601b80850571015e01b9281004e032c0428571031615a41a18875044a060419d8427017608a40df833d059e152c0ab842505724814295916d23ba015c04b82ee810b009c01b88750ae2062c1a1808680e31ca408f405988a2445422a40378ae2062c01383430ad20d9c042803702ca0314043808d11060ce402c80710b0e1c9439680fd10561234047846481fb140c87c84d520ba1472038c8830ad20c648e586fd093e137202cc05909b2088415987af055501662b481810672088411a4037810a15c40c58027068615a41b38297055e16140b789670a2e04f414e80d502fe021c0d682d109be140c1d384dd1746181c01b86ad07820cfc159807100b201ec07e847719ee137439d85f325c6371207ec0fd0af50f061b38157235e1de406842d186ce05bc28b8784853b15a41a1813d06ce05bc14e85031d0a1ff209ec36702de146c2c2815704aa08a404581ad027a1db2157c297010a15c40c58027068615a40938229011a0cec413834306ce161c41e822f0d02097a14bc0850ae2062c013834306ce0a5c16884fb055e0bb404381ad012e0162176c36720960d02157c56903020ce43df87cd055d0b4614b8571031602142b4829d86ce05bc28b84d4852f15c40c580270686049c043829c8013002414b429d8ae2062c2b48085004e0d0c0938229030206fc14e804f04bd06fe19d877904bd02162b8818b004e0d0c1b38179036602141768503037e05bc28c82d1035a1ff41d3c413080e0162133c15704ce1612176c0850ae2062c0d981790ad20d9c27d82ed02de146421884630dca125a0bdd095036e0f847fd413d9e26468a042c0270ae2062c1a18179036605140bd8085027a209a176c571004e062c0dfc179053504f62b8802703160d0c0a2817b02f206cc0428367053605bc28c82d1035a04f201bc6c5006e06fa09ec829027a0cfc90083a685a3051401e803301410a6e09381ec810b055c2c2808504cf049c2c38033053606e20d9c0c1081102162a692c90cee1a1c1cf8585024e02ec01988630141009e2b8808503c2209c0429281019615c40c581b3004e114a0d9c085250215c40c58141036607467d58266821b331c17d8cb2810b04342b8818b010a0b448a581d105da336468f8d211966340c64e830906e62e62176c18b0ad2055c3ed854d020e161c176852b09ba493c3ba8883070e1cd422d809b25be17f48e442ed8b0e140c291849f09421cd404d882b091a4b8496f85fd010d07460428571104e0214086857103160b448a583670a9a161c87583c111060e1c0758505018a0c6c0e8816f05da014c19f813d10550f062b88587249e1362168c14705a233620f6c145028207b2042c10d0782021426f84fb09ae15ec48e902d1a4232cc7e18d02810b04342b8818b0782336404284a88a0b021c25087848953452c0f784a889af11f423b8e0e89531414659408587820212208c6270c5a00c2042c571031605e4042857110521b8c23243c18ae2062c086881b078213ec15e84970822194426b881b0951135e26f817908ca1a5c2538d1a878315c40c583c10ad2135a152c2a50b090f062b8818b028205142f585fd028e041c40d810d0ad2164c20883c1020e164c40d8cc71966340c68d8ce905f613ac0154593883a49e43de86270a3d08a61c5822889eb15ec2c980fe89af136493c87a90ed6147a1e0c3c11c0504362b8810d03c2114e7d0882884cf032c4148683010a114a112c14502f200f40198426804f047c3458569004e1ea401184d71f5647720d9d28103161a2c065854b02823eac84d410da58215c40c5810d0366051c1338224886315a41b3846b240e10ac0b78409818a00f2133c57104aa20a2112c431044906ce2b8818b2296043411281b3021a10c427a84df03dd08962048381199632841338cd6821b06cc2b8818b06ce206c3028147028205140bd81790bd603142fe858500a61db432886870cee0e7c12f8313103615343ed8571031615a40ab81fd037204342d5849f1f4e14ac129869710c6137c27d87c91e9a10441128377094e35a2302c81b0ae2062c254d14b04bd00163b58005095117f606280470b0917ae095802d0182161228fc5d50af912a62b8876b09b2137c27d8f4d092e446a0dfc201045d06ce95081bf117215c40c585690b0e166c2f58883249e06cc28f84a8836700440d945eb8636161c875818b0b3615a40bf817901d607440d9808709421374927827305d906ce2c390eb03a20c6c08380c50b0a17f4029882b0fde1bbc0a4822525be06cc6b3451f8942050426e44a9825617ac2c2869701823d341b7800c837f15542b8818b06ee06fc218814704160e6445d88c32046160c9638597229215e439d869709be11b428f9142886310c425444f586ee155484b834d095106fe2b8818b037e15a4083860504160c6c2b8858721d613d42b8818b02f2021c07580c503a216142fe805304be15c437781490732089496f88c30226160c62f91488c0b12840a085f38f0a137426f873b089d17ae0958585018200f485e41bf8aaa082c1cc88bb1186408c2c192c7229215e439d84df08da03bc0df45df8a3a1e122eec25505510f066fd8571078237e22e0c0c10bd5166e12a882a8b33347c2768d02896714bc259459184e606e2027c2cf009e)) (q (ReplayFast.packedGroup 6 0x4b146908cc706e2206c82292d125d9135e66c8cc9031e2484252835718b113562988bdb258a2f22254d1f1000a2f046388c85031e249c4238c7310f2314221fc43f178d12361b8801681730d3c94683270171120e1bb904488eb0e1486344619fba161222dc34f1b79114e18888e4887f0dc482240b9a20602e4315443183b621aa214c697087e108484843418a620d02209cc8109da31e2204c6d7080f19843328c82879733a42758d02874f408c8138565217e48dc8ab85230b990a5e1e583a719c900ce02a8296805b00cc01642e788fe0b9a0ecc55303b10a9e0a3819c80130a9c004422d89c208b2035c5ff00d50db627d836c87c3001400a41d98a5e07621ebc35f261107a61ad81e8804b035401243c199e212045e643a789da33721cfcb9919f90e5680f8932850b11d423b8bd482ef14cc1a9828482eb0e0c2b29027204605dc0ba80d5025e11944038697232213721b7c66124b90d062b987550cd61434498433f86e603a219ec37320890cee1a7896e867315542f34313996a1d1466a42f3a2fa3482177c53309dd0bb66658c8b20f6335a175c0bb0b090b8e2b2895e8587001412b422984520b0a110c53104410b4635084828537071c14d42519106051c12882f285871f741eb42af8a6214bc71042ab8ace47d214ecc6518a6180c635429b8efa0bca14bc831122e089a13bc56508ca118c43184290c0e433a025c417083e012c8e44267841a0a4a0f5c1eb1a3108d6293822882b7056c44042298a4a49bc1a4402d805a1704050422589ba1ecc26a420d86be0832110c4750bed08364bf9307130907be09a808883db145c8ba408f811e064a0e0c1c10bc60d020e8c371191104ce2408132839f1c5427941bf917a16b20cfc56705d506763bd84d8832710942448460827313ec24485650c5e04e4115413582b6467a03cc49f00f1044e212846110c2038a002c0052369042e1a683bc81c31f740fe8134804f0dd492c40058ae2062c085800523e6009c0898057102215c43b9803701c22fbc5eb415d8a9605720a0c6e3232d009e0138113800a2054845825e804f15c40c58027000a20442ed40d1890211dc678404f8cee16842be4037809e0502013c5710316067c01b88b90216001401391f3009d009e002810b004e0e3c0cf8733006e067436384df0ff215c410491bb0d6247cc0cb87bb062a1dc43bb80d10b7e1bcc232819302264a4a0c9cfef1fd63fb47e8863f0bf2064c3538945121a14fc33687130e2206fc6f6419f82161dcc002419d9f42042e2b8818b0bb60012027c10b033d00de2b8818b000a15c41c7804f006e067408581970ef6067e6618309193d067601b804f000a0e3c2b8819701c206747d0819f0732230c2c1857b08ee33ca0dfc7170e2a329a0cfc9670d621dec39d91bb0de60e6423288bb117a230c06a902d0b0615ec23b819f1b02373c1718df6833f18f438a8de4833b15c44164189871e159c8fa877b1106051c0b2c80101f9013e002838f0ae200dc02781970ef603840a0c10b196903868dd838f032e1dec3dd83150e661fe425b8ff51fb620b440485030d8e009c7fc83d91fca3fdc31f85f91f764322027c04f1bb2382438f8dfe809f38046ed87151bad00de00285710ee620b2013c6730cfa038436d9196800b00140138bda800b009c01b804f02ca0624002885f020e0674605881b17aa2f3423a81410d7d067626f854d25920b3c3438677256a17541cf8627083a13642fe820c800b009c01b804f02ca06241bb8c0b1e9a001442f81418d2e206c0ab8bd50d422f0c0fe914b01de0e2c0a0814504a606e400782770b563e9a002c165004e00dc605804f0312206c2a6857125920b3c2ea818b06ee0d9c2b48005036605e414d816e8313009c02b8571031605940138037181645244938847089e1cec2b8804f0b0e0624875859b033a067c441814701d60c6c945419f97ee49a45f5419d86ee042c3a28395069a2fc20c4c165004e00dc605844f0ae2013c1a18189178e220c1c3808701d6031413341898e8a2f5a0b2c0271791013e0138bdb004e2f640278165004e05fe95a858e809f009c0278555006e303c5fd816517f211bc2bc891d205a067a027c02717b6217c0b28027009e4ad42c78bd8809f4a84027813d86220b0a027c027006e059495082ed17f62fe45fe846f09d6303c5fa813d08d21cec34b804f02f207b40938430809f0d0c2b483672296062402780e5010e03ac26e80bb018a48320b2c0270ae22f6c0c592a109f605fc0b2802717922f6495084fb0ae20674414862f256e22f481691a10e160c4c3e8419d804e2f241bb8555037e2f62089c179022505960138bd917924a840b281cf033905960138bd917924a840b281cf86ee15540dfc73b2105067e5fe8c011f862fb20cec4fb09b206cc1b3829b250a05ba0bfc14703dd059627d817909b104f689f844f06fa2fd202bc057179d042e0cf819c81fb09b417b403783c215c401b818a80f31a2433c803080af13b45eb4037a50201e401b85710572009c02b92b517b603f408581d081fb15a40c0836f1e9a021634b920480f300dc2b492810196009c43a812500ae08940c0836f0572481495a86971e9a2f6a02bc5330a5e304a01bc571031615c401b914b1f42097a01bc1790315009e01b9281004e032c0428571031615a41a18875044a) (ReplayFast.packedGroup 6 0x2f2406c8c73014a060c40b8c3d19aa01b464580db063e1a5c15584c511e621dc81681a90fc901b61b3847902ae19843ee81fd08ea32849328975108601b206ccccb179211e4330853d0ff202dc1ae875520f6205c2a787cf12a240bc4ba8cd50c8a183c30a86130d5612944a680fb01fe144c02e9108814b057c83e8cd31792097c65a837b06ce055c3ee838d01c2029422386c302d6205c39d8cd501ce07f41b38cb508f2055c330853d18b20c6418286150882254475d80ed06b21c2c65080af01b9029623c8661129e205c66a806d9d7a316200bc0a500da345466c8cf71a36348400b8375015b060c627406d814a02b406c8cf519ae344c09d81af17b211e41bb806d1906101c05b9045117a230444b84a51086084c07f840903ce31a2036cbd91eaa326c1c2837702ae0d9c0fe827518d201b445d88c1204e408c92a84c1108648dc8ab90670376071c1238249025e1cec09086510d92081401881ff1a3a1d0c186801503e209340418ce683ff06ec0328cb1060e07c403d808319ce13f4316848b083d048639d812f03fa1b5c75e86171a3a339c03284fd0916093465892d3098a0c1c09084bd1fcd01b6078806d1a3a0194658413b99ae04ec0d7c183189904ee6628137002a33140939027204648dc893915720ce04bc06a873b0e8a1a5c68e84f90b1a0a82093c8bb020721e463440d9815a02940af80d919a2040c83e8cb5199607fc0938c730eaa0e9c4b64127999632d40ff8bc91eaa322c2ae837d08f2198429e8367074e23a44b692650fca3284093898510f648dc893812f01aa198431d8697027633540d4c715199904ee27c85de824f157c2ae8cb506fa151c8ab906706261a5c27c8ccd0212000466483af087a10e4051842125f204d409380892121042624582928207332c0af907d04c22f247aa8c8b02ae316408490230206455a084c4790cc2253c4b68ebd24ca0422081c55d0cc20e0c5e484791eaa322c31d869703fa0d9c1c2853d02ae409c92a9237048e0714666810312a23aec1ac8715021332840328cd482073334097873b18b20e142a381570c2a185c66a8cc908a613f4245824d19424b4c26d84c50e3e04841a484bd202a0a6460640d9815a02941618cef179a4adc45d902301b232e44a3801501fa4adc45d902306a615841bb87d702aa157481583ef0582419c7d680d70c8a33cc27c8ceb22c214e424c92f303520f1a06cc0d901fb060c62040d9856e2f3495b88bb2046409c1a98a0b02aa1574815923722ae419c06c80d70bea1a646758539255e1c6c95b88bb0fae4abc37b840d099e0ccc1e384bf021204ea056c0a519e2343c5ea80ad03063122056cd1919a628a41f785a6814b029467b8c311a3634849228bda814b06bc15680a505ee33d2052c0a50402332a052c7d706ee0d4c1618a0b18462f340a9854122d631dc95b92af03ca22ec45e865b0ca6408c44e886d02c2058c05280ad1882056407e8c8f23e233b42ac8ebf25fe165c67985f50dee01941e78ca505be09fa07ec3870d42466c37d8ced0e76051c44180d519d608ec82f81bb01fa3292056c3530a824adc45e886d02c6029405681611176408c813837703ca194c32d92af0aba0a34081902a855b0ab467842e7807e476a0d7c2eb19de33c467a8ccb19ee308c65c854106ee0d4c9798c77179a4adc95781e5117622f44608651204621b4265894702c2058c67680a3035e32946758361039e12b42578c5d0eda33cc173830111d613e466d8fdf0b1a1f2c20b42eb85d633646638d1b091a3482175c2ad05d60bde66b8bd90b6a30ba175c2010587198429e837703c90ab66698bd50b6a30aa100cbc9248a307a0ffc137199e341c29e835312520dba0eecd0f1a26077466841afa0be33aa0b2c389101a3d5c17b4099862209b40ac81650ba208048d48723013106b63eb838125c622dc3a4874f068100fe188840280130d840ac8387062209b47dc9239055a47548d48009007e0b0a0b2c1590ba20c4403191be817b0d841484013814602f2008c0130022031417540af824e4732031c7dd06c20a440ff838904da05648ea81af035a018c057919702ca0b3212dc26d070e05640dc81ff06c2475412d434185d20f4a161c5211189070e051842f08c1053e0fe825308d601dc294814e82870c441368387120a46cc0a1813f015e021c0e1425b86221ca48d49239007e02bc482419f8e864b8a040c3412566001413083411996096c1618081033e20446798cb919ea0dc42f687731949096e1a08ccb19ee15541bb8005179a31dc1a7825b19e24acc1d4425b86824acc1a08ccb000a31dc1a78bcd19ee0ddc1cb88bb2046155484b92c509be11f411e8cda83370d4c1bb855525ea066c1d288bd204640b412d92c6885711ec2bd44298a664bca1cac39526090d0642f82c3068211bc23b828510fa2f2a1a0c00510be0b0c1a0928f04c10d06161885f23e20d04215843f0852346c2f48cd88853217c161842b23e20d0421f80b701de14c4962818f19a632d448e849d0cca10a4234443f8a622f6c2aa8579124e211c21f8bc888570d0442f82c3229605148f880ef000a0e2c2988bc118fe31c4642837d08d2063c89e8697124e1d148488847190210ac00691b518e6005c2498399190631bc17c872924420baa1a0c2c310be47c4298887d0952135405b834109ae)))) (q (q (q (ReplayFast.packedGroup 6 0xaf467d870b0f82008c02e8cbf05f6099411c874b01ea0a240fb840f023a04642e0805b00150176441814724bd010e23c8665016e1b4c36b82dd087a084c0d280fb01fe1a7402183f900ba0182027c00319a22f4c00b818d1a1e33bc0c5882b1a2242843ed81b106d632ac1a6830900d631f41cc88c1094a22f447c88a5117622748dd8c9506e601b465f804f0b0a028c06280c1226a0354166800d025e34143a383d0809f06c4655826506120e6445e88a5069a045c027828a80db46ec64a81b11956153467d853700da045c2c280a3018a44d406a817c80db1c642b7859f051634141968263028e1dec0b2406b8732230442188bd112e15bc23c8665016e116436982e510b5013e38c8cfa80070984001825e8097157481181751d7e0052001c01700062f5440e8c6519a60da44098d1b06ee33c40fe87db1a2e03c418680dd23d622ec0938c2b204e408c0c18ebf1892341c91b9157025e1cec1268cfd020e18e467183af0c323f82001c017103a005c4098003199633dc62e8cf306ee03c418688bb2046111c75f8ced00960e9c620404b83fa05641c591f1229606e465c812f04c625aa001c01706d2204c0fe82310a8a1f6c00181570306049c0258cd51792336462c8c3d08f2185402782b701163284185806d013618e431983d909163f440358fe280db16347f4404f99aa0c4c65a9157060a26044c1884110860f32025c7db06d207f40ab81270306204c2a2804b06ee029c23c804f189630cc07080f10c2a22ec46088bf2046210c4208ebf0daa3af41e680150ff619442be870b0f4e137c0848639187e025c0418f5e809f0da440981830fb607f40ab81270a8a012c1bb804f00da0e1404580ed04ea082c1cc88bb0b3a071c0e285d50b820a942f5406d98ce330c09b8879002a0e9c45d404f8a8a0da440981570306012c3ed81fd024e029c23c837701c20e6445d9027204648dc75f9157025e005439d8745020e01b41c2808b053609d402780310b1a162c04d890880db315c65d8615049a18e40368cb681c30c34105830301c1029e1bb8bd7177a2efc18680f10c2a22ec8139023246e3afc8ab812f002a1cec12686391796041c5e7806d875e3f82025c23106d208243ed8a411a3e313c5ed8c6b017603c430a815506ea11e445e88c1117e210c4208ebd0daa16f41e686550bea1aac4a2894d0a7e1f643a086f9198e022c659834d062e0b6406b80a710b5000e00b806d000620742a2858d0b16012c07e81fd030a0e2c31990af2425012e0c2838b009503f61b486870bae089a070c47518ad000e001825e8067336461882db17b5000e40e863901fa04c4070809703fa20741b485450fb616342c5818502b2049c09d8f731fd204b401980031f5e0a040f181c118a9038630b80e082d7335461682db17ad04ee801901107ee3dca098ccc9184233a42da8bca824f0c6c23a831881fb11c423c8bca81db07f41c2859081c3184c63340d9a59606d415d40bb9a3e0c3463540b99916326403fc30d18a501b64098017802e1f740368cf51a32335c689807f102e34745ec80bb189a036464184070172038206cc0d91936039e16d80e1830630ba06cc1590306022c6178cb123ca0c2469e40bb9a322f6467a8479102e347405d8c83080e173c46088431d7a31a205dcbd919ea34641ba91eb185e055c23c88171a3a0d9c05d8c9b01b60364262855b064a0c3463440d981b60dd440b8d1d05561dec34b80d901e231a206cc8bb1182409c42181730daa04bc309824d19cd02ee1c487dd03fa022c361816b05fa32c44bd84c5069a094c058c55b05fd01fe66b807f1a3102969248d0080ff33141b88cf517b247ac61781af17b233d423c8cc506e201fc6418407069e02dc82283ed117622f44608c9b088e225c25286c302d6205c1c6845901f61cec68e81f3065a0354181825303760b1a03fccc506e233d45ec91eb185e11e451c80a51936036c40b8d1d06060e6442d8845064a22ec45e88c10162029c03f850b204e2274421817323ce16f434f813105ae10343a0826908461c3c68040a586ce151c662837101b2049c22386c302d6205c073873b1a3a0c0c1cc84411182035407684a501f6028c0b780bb12a501b600b806d014a343c67781dd12f2211c7f88c95231214f4330821f197d0296036801706a6029440b8cf301fa323c0708ff081fb029409d8cf1179a079463b916b184603f41ba92f30a7233aa0f2c81719e61f740f28c4102b2060c0458c23054632920f2c35306ea0e5c070c8bd205a038209dc0a506a632e41b88397117a40b440b8cf301c3257467540d982ae0d9c07040a58fba02945ea917d18fe036466088171a2e0794624813b02b2060c0458c2b195a22ac8f241e58a7a0dd40e78cfc81bb055c06e413b992e0b6c0c18c2a81bb47ac61540d981b2205c68b40d986e20c0c1cf40a586a6411c4bb89790736211c7f880a501b204ec06e8c37178647940d4c183183104ee1a9904712ee0e6c09d8bbd1782440c0c18bba82770d4c8238977073647948be8c170243060c61a40dd902e029406e91bb177903760fe8353208e25e4423897707361f748f28399041617441b0829102ae305206cc0d906a6411c4bb839b0cc214f40c181e506e22f1c8f28c1c81b3123461d40a58cc214f41f8406d802e33446658cd30402334c66586610a7a) (ReplayFast.packedGroup 6 0x423c01c83bc80ef0dcc240857100ee0d1c2a9908f19060d3c95483a880ef0dcc03b80ed059e1d9c014869701be320c2998ff109e6230c63c85830c4a137c25684eb004613640748c7500e6305a06fc373067a22ec45e88c3113a40b42c190e901be189406a82b919ce13ac68040ed9a4210a464240778aaa05a41e48039869e320a016c5550bf60f24297834f1b310026004802d195a325c68c8373007233c404082850a6200542a9880f211a346c1a7904118fe1d4c12d8cc080730dcc394836517aa15240388405101e31fc3288d1b067a07d41f681e90aaa22ec0518c2b204615b40b788750b2e049434b8087240900b640d85711962326c1b988151a421f5c2aa8039070e0c44136813d068e3404956852f0936037489f9097185e1cec190834f202e0bc44588c83027e01dc21091b3010e00b201ccbd9198a03b467a808112ce11dc01c904081db03b44a38987108e040a076cbd9002a0f8409c8c8319ce11f417a8d0081bb14d41ce401789120372004c0170fc615c40048cad192e04f47f883471186160c07340098fc615c440a8009190e327409e8347050e08b4648400980122f140769159124d03b62b887e3027a0d1c069c22d179d00261b9881506a614cc3f185711fe2230c2c180091966063c9618ca508fa328c09c8347045a329a004c5a50e16002412b4017802e325c7f888c30b06034c073c22d19f9034e1f0825c802f205400b83530a661f8c2b88bc7198e4b0c2c7847d08ee32dc65c8139068e138465d4017902a14cc3f18571002e2f0c64e855501a6063c8a48579191e11f46468c91027213841a340d386e20d4c283401786e2005c069830118d603b42d2858f0e16137c0738c5081db0f843a992fe81cf0be419e88bb20464b1c39d86ef0fa1034e1b883530a66491c2e288bb117a230c385902310da225c2c180d3128e03861f0825681a7430c3288bdb01a630c48728c8507c24c0468140d397b6034c64283e11f42423c23b8cf681a715b45ed835320f607d467b8489084a21d42a587650146030c10781a101a603ac23140dd8ad210940438462802f327c06e8cad002e0d4c92388bb2046230c2c180e707c20382073c9471965038629987e30ae232cc5e28c6f128e063c9628347194a11f409c8ca281bb205465640c184ca0d5445e80c1114a49b2060c7d5117622f4205902d245502e613d88bc815b084445e40a7a32e1ec4416409b9ee644341f48f68812f14ac24f809281174b24415406d8ca245e2035c3890ed10176184896e80971d4c6614039998a1d4c685400b99321d0c64940038006012c12a800a802f005c1809092802f315c1838c9e8017002c0018039103e33d46478017104233ca00bcccb1fe2005c45e40398016000c02e88210072335440f8cd7179241f490e859512f2255c666403999aa2f24645837f01b6206466c855d2282259443d8743130a0054247806b199211cc01c8c5880d713dc149405d801601740014039810600e2030c18318610176410881f00ba0ddc0458061017230dc5e1829f0351018640f808b00c222cc0b5406180c2207c045853d00d60ddc16d81cf00da3092035c37700d5018640f80610117022c4f685a71935022e04583ef22b64a645eb408b97b2347463480db061a08fa030cbd901ce313202ec81f00ba018464c8c3718a62f0c0c180f11832182c45e4061903e0174030406d8306310a02ec05d0a7a0dd440c84f31a3e1c54681406b97ae073c5e74061903202b4019405d9032348202dcc6906023312025c00b0006095c410804b199633cc62e881919ee0c341bb881f19ea2e64675404b9042016c6398bc9016e206466c881f19ae0d743358755091e25b44ba84a51132085466a8bc9064e31641ab8cc9009621f461e405b9042206440f805b190a2f04641837700ba08c44f285a70241016e40f881900c201b4035837700b64a348be8c2e80db34748be8bd680d70ddc8b78ebf002a0ddc82288bb117a230481684a50eaa2f64634835719ce12540c18c4d0aba05d2030c2f317b501768f58c1680b70ddc9468bba802f40b489d8cea8017005c0058cd119de000c12a8c7d00ba318c1a788151a2a0ddc18381a3072222f444b8bd3113e206c6894017802e344c6688c9500b6017665581b117a5016e8ad924a809f0dcc17d8265049e0cea00bc00b1036000a005ccd119de000c5e9800b002e344c8be825518f9005e0058cd11a22000c5e981b119560c240c588111a2a0ddc2a892691a0a22ec22391f1197e09943a282c8801733446888cef17a606c46558309069a32541b98391117a40b4005827d1a25002e0018bd3036232ac668834d192a0dcc6888309072222ec4088d15001624f465f400b99a23444677800317a606c4655834d192a0dcc1848391117a21b40fc8c291176409c0058c471022345481191ff1a0a15341b58883028e03ac083801680871cec75b40178dc6052437784db25be3e62005c0032282204468a4003800633bc687801719a22f4c0c6818b030e06c423c8cab069a013c3c5880f1a2a0ddc1cb88bd1182225c24e84a51086010c63e800b192a0e2c07781fd2296003c0dc812f022232fc38082c50afa06ec328918104a5002e1a6880f1a2a0ddc1cb88c1108622f445288bb113a408c1b58a210d420f248cd85b90df61b4c36a8d050e76194432e85ef0afa)) (q (ReplayFast.packedGroup 6 0x6e00285350aaa006c01280a9041a180c63f40a99b6217ec5f240258702155429a802500af43847a686a117a900961c0855509be011495a8025090a099a022c55521ae11b4022402583ea155495a8c1105721a84012404589be0e042aa80de80372f6429a85fb1a31002e0af80450012002c02b801b19b101162b68159076a011200dc3810fae1b1c216853502a6131466b835f256239d47a692e30036247435186a50e92037202bc56d02be05641048045098a154c02b80ed01231384681405782b2057c2b68209008a131402b92b107021f5c0fa835b0a6a054c73a8f4d25c6006c48d891d124e1a8c3a98669081621b40ca81ad020a058202bc4c50aa64ab4048400b8ada057c0048159000a0114062800b190a15546d1835f078a3682005c009018a05642b6815f000a0114244842d001634845ed92431a05002e0fa835b0f1612dc29a81530fae15541c080571e9a4b8c877857721c21a8c39e891b123a102c436816302c202a400582e904d60edc45883b9078a2f62062c0c51a3e0014642813907962f6c67490e508fa12aa076d0e117b50316002848907020314640855500ae43845eb40578aaa137c02b80df88624392062c15902be15b40028045085a04f409c80c5190631c41af83810aaa1f5c363853502a64b747a692e30aee006c35186a50e96247406ed02d032a16a42e48580818b04e409e8555018a4b748708bc6818b15b42aa813903ea0d6c1c087d70a6a054c96e8f4d25c615dc34b891b2166227420580d5046d02468708bd880ff13a40cf402d89d610aa005c153020a102c3eb87d51a4100260168c87005a2f0c0168009012203141f08c9909d200140058773192e01fc015400b8ae2037464e800b191e14c422740dd8a921a2c1da808a818b03a46368c99193a0ddc82288c30b064c4c6484091805a024406280dd07c2154c06f8353078a324206fc7f901e9037607480c5818a0f8464e84e906ee1d0c97a913f0a5e374a062c0c501ba03b406f8c9c818b364c29980c481bf0ddc1a780df0a66326a076cd2b021234b206ec535018a0b8464e40c59b26066c6ca409180123264016c091005a2f12048c009005a046465787db06e605642b8856d0122153406e800507c207842a984e9194a14c423b92e5212e4ba448d891d12420c8c1908037204623f447c84a5070e00642808ca71966126c40883c7195a10840e1913501aa05f40c080c5025e1fd42638f9281bb0024016811901220dcc06e80150aa603b46378103194903b6004802d023203b404840dd81da0202048ccaf06e602441f0855309d2037460d4119805a2f140168373001204641f0811d024e048449388471fe232c2093cdf30b76423c328846d08ee3f4c6f3411d8aa60dcc08e84e901ba1624699411d8aa637cc6988ff107ae37b208cc009005a32bc6cb85ad1186160c08c8121002a047412e41218aa613a42d88cb0823b0fd40404119996232cc084c5330335024660d82b118dd00b6048802d06e600248da8109023200140f08015179a154c5eb8bcf050a406c493884701e22efa08cc37304ba04264088217010200544438bd717b62f343a18531227d03f63a1913e812303f41f08005005a00248da825f03c20dcc40882191e9e01ec048810912d208b4088c47719d504261b9891b124e408c4238ebf020f03c463540918aa6347c6798cff055e1f5c0c784770936425c48e84f5064223e40e188b0808b15241b2925110de0864048804521cd03f6004802d06e603f404080150aa6041c9608081002a13a42a992e5212e246c1a790231d7e3214408825c820f32046798103869e14c422140fda36a03b610b825c805b0024016837301da0f840028553110e2f5c5ec8177061a2efa076c02d17ce46d4004837317ae2f6429980df8ae20e5c06988c3068e160c972402d801246d401680df06e60f842a9800501da03d6690877304bd00b606f837301a615c41a38553005a03b629983530752425c45084e90ee6347a016c571068e154c7a7802d01d31dcc12e402d805a0c3c71a40df8ae247ea069c081068621d4040801704b902660fa81e880730ddc299858f05de138423b83530aa60e5c27985bb1176408c2e492ff0b2e1d24219402d86a6116a004c009007200b4643809907c201c412d8553191e32248af891b2046251c4078c9c81332f0c2408c6d101e0d3c64e92c3006714bc648402d80720024363802d00662f140388bcd050a14c42fb880f17b500ce01c880f007200b40048033196617ec03bc52f194d00ce1f085530d8e01c412d803319ee331c8af891b124e408c4238879053900ce36385710bf604cc2968651011500b601c8009101e00b45ed8bc10aaa0cda016c033005a32ca019c72900ee00cc2a9801480670d9404c8651080a15f469d85fb006633da04cc373026632141a783a90a5e340a03bc72906ca1f6c040880f080a19440998c85067a07d40f488c31862160c0ae83cb0c4900e6004803917862f641b985331fe24bcc4618bc10b06034c1f040398012120401c8c9b190e064464e807718da0f8404c81d1211d01de0c88c9d0a664bcc2f2815106e2154c17c8c890596005201cc48106e600e4658853325e6423c1f08c6e807300e41f083730902423c2a992a90bf615e469089270132211c02d839880730dcc240857100ee02044b383470aa6) (ReplayFast.packedGroup 6 0xa9c6614099890233541d48579077a0dc44938c991986211c3bd82ab07320be4128406d8a5e12041a6855309c208b424d83a9005624741938329065603fc44b88f900da0eec8bc820f0962108404c40c59a2e2f5c2408cd507c217742a9810b1931022e67f852f19aa02040938014806f15c40c6885f004e204401b922d00eb078412e40438146031c061808b01f500de01388110102037400a92ef004e20440408015022201d448f88411e9e333466987190ac63162013c027006e04dc1f04037804e00dc64d8d1d19ae0c245ec83e109d200ac12a8d18806f009c66b8d1d069a0f849558120804f009c42f803719aa2f5c640917d19e6010c9168c98808733542998373076613ca01bc027210225e4423803706120e6201bc027210246d425c8015010225b442f83590faa09e43ee857118e648b40ae83a3027622e42818315006e3b92013c02719ae34741848399117a230c81685830086326c916808102124b94062404399ae34741848399117a40b4013834d236a0dcc0218081021203f4062404399ae34741848399117e21041c787dd0ae2053c00a815d032e340414b8042829f335c68e83090732230c2c192ab25c9009e6268d1d19ae009c2ab88c30b0616cc680413b991604ec65a4149800e32c46378bc5195a07ec61c413f827e30e20a1c0eb179d04fe0758c42827b001c5e240cd8aa6033209dc1f5099904de07584b919fd04c60988d18826732b40c88cb0826303ac67e40918122425a097c34d079104b666680eb19ad049e003807504164092092cccb1916088466940dfa1e6037c95b412186e603f200dc52f0035037606e8002823b020467641198ab2421a02ec34d00b9044e14b923482234b04001410992ce000a082c56b0225040e29c81ce801f078400740ff85060a040ec40f581ea37f207ec55309d20de206fc0df117503d60758e0681db190c3548333129503ae222822c80e7055c2a580b5093e15ac3ee8425026a1d9c03991c281d31c7c957406d8e160a0c036857c81bf409c81182d3246d03664a3901f0925026632880a30131033e1ae80ce812f159404b9090800f001c42f40c599da342c3aa8c7a8123024468640958d6a08aa03ac55301020312038c565084a07ba02dd2cb01b206d41a28414800f01d43c5827900160e2c0ac857100e20204077805b0d8e205412a86b5002a06341b1881b12ce03a406f826d06223f2c3ae82bf012a489c91c800681bf037c236846481bf020400a80eb01d9016e2b682790016452c0778071010201d41c581590ae209840fe836100ca46ec0a791af002a063406e86c10126154c395851f12ce15e448d89272046211c022839900b60d4c17780df072d03b69678c5118d64b1462c40eb8aa615e449388471236408c0228879258a331a074cbc1190631cc01c8c8480e309e400591df00e103961f3900e80e301d413c800b0ae20984038922e81bf0dc46634045808a3362069c4e109ce3372025d0d90096347a03ac57101a609e400590db02b206341b1807508ea090c91e407584f2002c0698075096e0e2c8a582190976472206ec2850781034e13c800b04b203462b8882a80eb09e40058571002a02040c6838b068621d403a8203001903162bb92e51142457c67940b58fba15ac48340af8a6201ea054cc3f09d6310a04cc3ad20c9007629782d0803713ac00d401386a614cc8fe400b90be002600580091915002e00580091941004648e822c8017002c004801d01d2001400a85530ee615c40c680991792335406889691236248447e84a5105a15340088ccd002604bc0bc8fcd02fa1d1c65a4013859a035407280eb002603ea04cc56f071e1f740ac84250552152c94081970a560494381401d801600242b8818d101e1dcc2b7838f0fba15c4074800507c2154c04c89671792335c66980d1199615e4330891b123a248447e902d10861f9421d870b0d2e465c90a873b003a02bc046812f1e1e333204cc36302b221d4212854b01964a04295812504de021c12083490b461ce422e821d08ad022e06a800c80f713a407e400b8016002403d407f8a5e0ce203dc07b0ae2307c5e48cd90a9a01fc66a8099042e334c0458651026502662aa8bc90102332c00a853108ee13a410d91fe80ff1534964881b0ca204cc669407b983e2f2466b8cd90a660754669807b19aa026403f84c481330014069407b8702335c2998bc90132131403d8ccb05da11dc639913d0e761d4c0a18cb480f70264958838100f50266040834310ea005a03dcf4d0d2e015e2b68192808b251c65a401b88fa15d2005c009001633645e485550102006c1f08ced18f611dc86b402589c2044200dc01b0ae201142708ceb08ee02d40c78921094a0092022c01b0aaa14d42b88577124212946658477016a009607f807b0661006e1c08555010214d40128cf117aa341c00d847721ae44f463f87530e86330412d8d16804b17ec2fb82851799006e67881eb17a9002e004800b0036336429a8381008a00949588f4d25c61a8402b874318fe01c468b405787c236ca012c3810a6a13140128f4d0d42334a022c3810aaa14d49588056804b13845e785fb19f9006e002801b004a32142a480451a362f6c24084ab21c901165ed8599013219449644025800a31cc1c085550a6a015c0228bc88037001400d8c850036348468d916b17b5))) (q (q (ReplayFast.packedGroup 6 0x1c89e875319820ec464f400f81ba00ac0198007001e013c0888066801f217c0078010809f013c6564033806601b410b885e80db00cc40d800b0056332c0c7891d112e020400a8007194200cc00480af064e0c7412a8c73016e31640d1820e808b3204638841300fe31e2019c009006617741304033800e3284669800b01020054015806d000a01140198cca80db0044005802b10be003c6658c73031e02dc332891d112e0b7462c400f801e0022015c009000a0a3c62780cd0056477c68d402b815200140158d210a660a3c6278007001201b41f084c5190a05448f8810c80db02a40058481000a00ac6908533000e32cc2a98579124e211c048402b819a00141478c4f042e001400580cd0152001c3ed828f189e346c0368015019e0434062802a819f01b400a800500120a3c8f88c4e80db002c0028d1b001203342ee8c850152001c659806d1a0503360028cd9000a33dc298800b0102033423b8579124e211c00380a5996602461cc830718d500ce7ce818e805b001c0968ca0804b0d34637400b800a2f6c5e4837700162f64299802507c22f04979803317a9002e002800b17b62f241bb8555004a0f845e88bc10102206c5ea90451176230c8118583179e165c016869704562f2a012cbc9179e00145ed813d06ee0d34012400b801604f201bcccd0aa233fa005c011001600ce00486b517a2020400dc5650325002e005803680230014068400b81ae2f22004c0e10022006c648852f0036217c0028c9d001600246458033002a020410b80e9193500ce42f80090036322c1a68005193a0ddc012c52f0aaa174a008c01b10be002460c80111921002e005801b192e006c42f8bc309020024645803300cd002e00d800a803b0294617401ba36a033c04883810aaa217c0048025003614cc1ac85fb003a005407585ad021622ec2c7846d01bd03ae2aa8ccd19a63f0c0ef848912da037e26f81da803b217c004801b01d6033c04885330bf6009467e8fa104ad006e012885f019e02441c085550012007400a80df069a0f242d688bb1186408c2c185970d2e08ac07682171a02006c67340ed99fa006c67140df99ae333410b852f0bf6334a00ec4b7004a217c0488555001200741a683c90b5a230c2c1822d19fa085c680401d8ae2335c0de82170039009642f80cf01220e042aa80090102005406f80eb010200540128ccc815f332c0578cd4804b04441a680250215037e067885f01be02440048111010200541c0855500f603d440d8cd701da33d207accf319aa03b623b810a81bf02442aa885f0012049406e834d0792042c2988cf0819f217c00480cf06b214cc048855517920f245ea80df033600545eb806f02fd037e42f80090286033a06bc55117ad033e42f80d7019e0054040821717b1035e04883810aaa217c00480cf17b2085c5e4834d179e04442e940cf8122155442f8009179204bc5ea4091800a0244618885f0012340c08d833f19b1004600892488123217c004809106b200146818fc312f2211c2d68cd88123024442f8009000a02a45ed8d211a060dcc1a687db042e14bc2d68d1b118612041d885830af60334062c15d079502460028081002a154c259885f001202a41a68373000a0242054c00519b10076669801d1999026661c8c43027202a40ef408b84563372039c4df047a0a5a02fc3830fae155c0aa852f09c2126c89f91071e9a22c43a780d701d9010e1ac853301bd00de0028bda80173274002c007000a217c004922d008600dc002885f0012002c6528bc522fa09546374043801600144088cb08017001c0028cad008600dc005800500be013c916814880bf002c2b891bc8087002c0218005051e48b461c404f98de2f142f48ca48087203c0408015006e00146528531024d00de0028ca0804f14c4652400b801600168da8027102a0012006d22d192d001642f8005001a010c01b8533004e013c00a80290d2e017c0398cfd0e3e171c2798cc106e6051c8a58c9680e714cc24080ce80bf14cc63c871f0b8e13cc6388373028e452c636404f8aa603ac63c85e519f9010e01b8005004e203c00685330ae22f045ea815125e60bec1b98bc723122f0a01bc037004e203c68c885f004e203c0068005190617a467a834d1a02010c00a804f245a326a027c5ad1186160c039802d19cd010e013880f1a0200342708042800b009c40a885f07c2154c00280eb0116009c006805f0a660d3413c8cfd090215e41de8921009e3242045cceb089a33f202fc14307c100160138815004e203c002800d00be00da027c843009d017e9568d19008700ac1838c68806f009c4078bd8804b009484b400d806e02042a5802710be00a440a838f0ade055c13c87dd00e6109405a92dd026a127c0718bc919a6152c34b84810af6129c4908651094a010c8ee92751f560f0c0b7800d066a109a029c5e518e5013e1c787dd06ce4a0406581fd02b604ac029822f0ca21a2433c86d300be466201bc85f002a009c40780370aa609e440a80f5009e022c04c80eb0bca368204cc027101e335a045c54b02ae02d41c787dd06ce4a04065810f04823eac383909f23b9013e665844d19ad00de60080eb17f9009e01391b4802321b4008402790be00dc01387dd0ae2204466a8bd719fe345c1a6852f01160314640806d002a02642878511245a057464c8503009e) (ReplayFast.packedGroup 6 0xc40688016800b034c0c6856902b2009441487dd071e00a40028003084a152c09a9133016a0234931849f018e0412002c0d3031a0094414876709b2051404c908b054e01ec029808b0052218c0118697000a15a493c84d301c6145c023834b066a0d9c026824b10c205e42368397014222f4460803d205a210c1e1801323ba01140fa865104221b4c03b404d81a60094414908b0ece1364026849702f209da026c18d004a20a4069802921161d9c002809909f6470c1b688630a2e418c023c147071e0564114816f03660272012c005031a1614069854d0fb615a40ac8003084a030c00480c7026a00f4043880708920af42be87a909b10016002838b031a097c12b8fa100050016069818d0ad202a40238055009a0014037841d24f218b420887bd0f62470c012882901c6029a012c56900490016013804d01520154023805b0152011c02a804d0036034c3d887cb09b2051c002402582f203dc2be4005804a00147ad8f5d07ba3d62012c0830049013606984fb000206340ac804d040e13240b38009000501360c6816701a613ec0548055008e01343e487bf01de097401380af22ba117c08f84f11051013606984fb0152035c291804d0912000a026c04d00b2000a06bc17901a615a411240a98132034c2b490df01520892069c003011f063404790db02b9023e0c6809901ae0c542a580910ad2056428181131dce002424f808f07ea48b403a882c811f109441588270912023c06940d7884a06340a38503033a20ac24488270cfe034e08a8270811f19ec04740d1878607b2067c685039903361a884d10b5902b61b981f5015a0cea062c0c107ca3dd2060c09b017a0fec1f18f6c817b0ffc1fe80e48137026c886840107d6402a057c0af02f606dc2f040b78a7215fa057c17b015e0fcc1ed8f6c815f3d9c1f38ffe80d33ed415a903b080900be1bb8ebf130241a408c84e50ab2126c3a184c300d221044bf88f911ee1e9425887a106060c348a785f107be00ba031c7dd00c64a5405e40a9894204aa025c3751c524612022ccad008a12d402540998016006a04ac48700050246029802b00360c24005804e800b00148fc408b800a36b2040c005188d01fe0028c7c80f7001464a4077800a38e2039c00519f501b60028e2e80cf0014718405f800a38ca029c00519a1013e0028caa809700146f44045800a37c2021c005197d00e60028d14806f00146874033800a30a2016c0051a2500ae0028d10804f00146704025800a318a00dc00517a500663ef87e10061000e0028002802700146cd8dbb1f8636ba007c371001d00462b0852a801f0d641c985150a120302005c1b1000b00148da4009884a4672003c6b50035001600480070056001400c800f196214cc650800b04aa31bc962846d23be109435a9143194e30e40098014801700ac0028007001e32c42998ca103360064363800b0102329400a917d0071003e00c80050056002c0048027002200b4299819b00ce11dc23e800f098a0474012828f23be001c04c400f801600ac0138011005a14cc033847700321b1c0048033006e477c002800e806f00ac0138011008600b2019c53306ee15540048231141631dc82292af0b764bfc45d871d0e2619643a790230a7e172c2cb402d80560ddc00c86c7000a155400580090462320c82288bb1186408c2c18597031e1a5c67a802d08da477c2129143189a005402f8d00805b00140158555255615e2012c09519c9004600580050022131404080190012009423e8095199100960128533005615542bc891d205a3f0c66640278012095400c4025800a335a00cc0050056001c00c8377006600b401288bd205a009c68c8fc319f900ce0038132805b002c1f08005005a1204098402d80320014015802705de3462013c02b06ee00142aa800b25560ec200cc00500561554005801919ae014c669401987c20046002802c801f001c09f8c4c800b00ac2aa8007001600240028033001e177400880191036013c45d90231f8a012c00a8007009e230c2c188bb20460ddc013847d00d9009e2aa8579008a14bc1a78cbb072a33fa00cc02b0aaa00cc1bb80070012002c00785dd004a22ec81185970d2e230c2c180190af2120407680e70456005200cc007006600ac1bb8009001e177401288bb00220dac2a687db0fae055c2b885090a5e329c65d834d01b2099400a840b084a15940f9852b048a08d2008c00b000e00ac0198009001e1774013881b009e004423e88c30b0622ec811837700da005400c8037195d01b62aa85970d2e01cc0d3808a806f08b401b404f86ee4114640926918dd0046004800f0bba00cc01580070022003c013881b000e00242ee802b00660ddc2aa802500ce22ec461852f2046160c01b857b00e60052012d045004a0e5a013c0330012002c00785dd00560ddc2aa8007004e11b42408cad18fe33f41a690450a5e22ec84b902309be13841498014804f00cc004800f0bba00ac003802700230044637402780660024005800f00560ddc2aa834d00ce0e5c29788bb118633f481185830b2e189434b885f23e215b407780150c6e1214069401180ee4b12007c02b0066002c04080150022003c40d800919e614c423b92c504aa3202008c377000e1544013807a801f002c0408015006600ac00380dd001e00442988ca501b232e2008c3770aaa)) (q (ReplayFast.packedGroup 6 0xd442d688bd10da003c66b8c2f06a216b445e886d000600b42a18d01003a14ec8a88cb1019a320c1b0826f022e1a240e58924801f000c212802d0922150c22a91e31a0100360168183185e0d440018043000248b464d85ad1182210c36a86970201001e003801b1a32334c0018037001e001c00d8d1919a600dc00181830019006e669800706ee00dc00184870a86207468b801b1856008463f868b023e224489b870b014601440148171009233f429d90e3005e0c0c6838cc1028e220c27b85048053006c0c2402197aa006c6158cd3000e0ddc438853b19f9006e01b8cd3000e0ddc00181e1030631fc0268c48801f08cc624400d889630aa003c037000e204c68c8cd3001e0034624400f9a32334c1ba87f90016345c0818cfc801b1fe40058d17006e060c61582a3195a2f541a98003001e330400d88bd0b5a003200dc54110da40b48b8904323ee00a463f400f8ff2002c68b803703060084615400b800e205c0c58007001e203c8dd8817005a01ec00d80531fe2002c45e804f205a3f0c039400f801e205c03f400f902e2054407802d0132013c01b866300a6003c361807b1fe202b41b980b8801f014c407802d013215bc035800e800f00d401c8007103a3482003c007189e00e4030803b009622f201dccd9014a336401c8041000e313c0c18c3106a200d401d8d2102b20114642806506c2327401f81be808b00d401d8d210072001c6278183186215040238bdb19b2407402b40359a3e00d4690804519b1015e0778c9c8097016401c4035807200d466c881d0175010666c80410069011e01c81d700050106663830118d500d666c8039000e313c0018035190a060c6188399117a21b40238d210d16010489b404799b200e40038c4f0006060c1ea8c30808b011445e8106808b3364816913b1a0500d666c8bdb000e313c01c8183186206ac29d8d02800f05c40c280351a42001c64281e1000500d666c8007190a00e40018353252e22f48168487086a30c47e9865124ba14e46814007800e346c66c8c6b006a34841ba80391a0602dc4108d1e800f001c64e8cd9006a348433184ff17b5001e10482610072000c66c834f0ac2001c91880b11a1901060228d02806b00e401a881f1a3500d65ed8cd9000600e4243856100ae32741a7837502e2411446084a5108600d400a804b01aa1ce201ac039008e347c00184870ac2150c02a86c10d7606142128157008200d484e82e3019e072202ac425090e1584233822b01aa000402a814d01f5015e66c83750072000c5ed80db0ac2121c21290451176227488d90e8808f207440d800304c20aa40c6401181120044023810080ab000402186d6800311fc00040438c26000201dc81d0131003e01d804f00fe01cc021871f001d011e25180928077010c17d804e804b107c01280008063106c0578000800b000c018807b23be014c001803100f6177403f803b00720ddc24188bb000a15b40779023002a156404285968077000c018922d00f500c6013823100ea000a013c0530132013c0018811103600e40158551011e005200fc4e50a820d7c38a895d093625cc4bb88fb073612c40b183ad07550006664800119d2009c01d8373008e00c400f80028063000c0138183008e00ec0188bcb19ce30fc27f86510cc6121c7e98c748063009c018881919c5011e40980268077323401d8095004d00ee00191b9006333a4000c057187e01545e5804700620ddc013854110e200046c88ff105b600ea000c0570062011c5e583770a8221c46a38001247e36a202bc03118ea009c1bb9045117604a4001405580ae3082018c031008f01546734031804e00c461080030196011c43a84e2808f009c0188c2103060d4c0238bcb0002377c6a582550aba0a546e04031806232dc02d93030445016e00188bd086a009a010c021117a016621a80028063009c02d803106c209b402c8ce500c622f4436902d2272410c89181d30146045c328870b0566000c48c832e80c703c462d405980b200c61a9804700aa0ddc1cb88bd10da00c202dc00100b633946b8800106ee02dc708405b808e0004656805986c20d4c1bb82e6808f011c1a68bcb0002338c61f82550aba0a54646404780aa339c01392fb008d01560008027103e338a024c68b06d2027c44880c900d1007e6108d39072e016445e400180060004610801f074222f4436805500922f746a391511a990126013816d009214ec95c8c7501662f2a024c351180e369c0248dca80ab30841d088bd004e015402cc43519cd0156013868b00aa032489b4055804e163434583690a8601a4448401f86a20ddc2d780268003000c01380550332000402c8c748003015c01381991a8e0ddc82288bd112e22ec44e9023069e009c0ab85430002121c008805b1a92007c06a880680b710941b581570002045494d84510ca21a1405180c7042a07cc02d8cb7128e0054038809680b70e141a4827504e601f4067405986ee0134013405599ce4adc45d802700aa015e0c1802680ab04a461f404d8b6e4112023c1831841011629d92be807b00cc027811b00e500ee21b8da48063057c07c90431bc500a6385811700c5009604d80c1017a03147b540118a86109400840238026005200bc0130202000a009c003000a12240c6854b084a034c037856902b2000402b81350a561ab4357849f0076) (q (ReplayFast.packedGroup 4 0x162c58001815602040048001000a0632004c00b00120632005c099009e014c04c818b0016003c006802d0072206c0028091006600f40a5400d801e062c005806710360034011400f80e6002c01c871f0a724aba006c05f0aa201b2005c18b004e0002004c0051051001e27e8418800300043fc800b0012001c40c81410122014c01580130e7602fc2e1807280131fe400586c7105a00043fc800b0006060c9168009001e3352004c003245a1b1c0068183002a005c0048c1e802f000c91686c7001a060c00a801f00123332007c00319320b546164009800600241b98c19003e3242006d22d0026121c006827702f213644048016801b162c009400986a6000c0818397086e3092000c7f90016000c0168d1d000232c40c1922d1936335c02e88bd10da0072000c00d0002320c0168183185e1fe40058d1d031233145ec8cd70606493445e886d22a23402000cbd9005a1fe40058d1d001a06246628cd70606060c617835102b2000492388bd10da006c8cb8003005a150c3ee8009001e1af403c401b801a000c0008809045500060068189198a000c3fc800b005a335c68e8303030630bc1a892471182210c2528819000e000402186d50d2e0152006ccd70ff2002c68e8bd9005a15bc1c781590006109440c8183245a001c6178c9b001a) (ReplayFast.packedGroup 2 0x1800b001200340078005000e219c0098123119e000444a4005800a0034079800b10ae003c00680250dbe1764300863500320efc008825e80270034005800910ce233c01840078012002c4484001800e0002008c0110001003e0808000801b075c000400b890e0002004c5430001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30990 : (runProg 6 (evenMask 217) (s30990,get4 s30990 0) p30990).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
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
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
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
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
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
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h64 h72 h76 h80 h84 h88 h99 h103 h106 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u96 := (R u128 (R u88 (R u80 Z1652 80) 88) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30990 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3233 u64 64),Z7741,(R u1 Z3 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4078 u12 12) u76 76) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1838,(R (R Z4857 u72 72) u96 96),Z1838,Z1838⟩,⟨(R u113 Z2602 113),(R (R Z5736 u96 96) u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z153,Z3496,Z153,Z153⟩,⟨Z1321,Z4242,Z1321,Z1321⟩,⟨Z2050,(R (R Z4963 u12 12) u76 76),Z2050,Z2050⟩,⟨Z2775,Z6132,Z2775,Z2775⟩⟩,⟨⟨Z406,Z3719,Z406,Z406⟩,⟨Z1418,Z4466,Z1418,Z1418⟩,⟨(R (R Z2291 u76 76) u106 106),(R (R (R Z5040 u12 12) u76 76) u106 106),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u113 Z2928 113),Z6543,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z776,Z3883,Z776,Z776⟩,⟨(R u29 Z1568 29),Z4676,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u128 (R u80 Z2471 80) 128),(R Z5388 u84 84),(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3047,Z6954,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u128 Z3307 128),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1133 88),(R (R Z4101 u12 12) u76 76),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1871,(R (R Z4911 u12 12) u76 76),Z1871,Z1871⟩,⟨Z2652,(R Z5799 u106 106),Z2652,Z2652⟩⟩,⟨⟨Z244,Z3559,Z244,Z244⟩,⟨Z1347,(R Z4290 u84 84),Z1347,Z1347⟩,⟨(R u109 Z2122 109),(R (R (R Z4980 u12 12) u76 76) u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2796,Z6228,Z2796,Z2796⟩⟩,⟨⟨(R Z481 u12 12),Z3761,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1471 29),(R Z4531 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2320 109),(R (R Z5056 u12 12) u76 76),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2970,Z6602,Z2970,Z2970⟩⟩,⟨⟨Z883,(R Z3991 u72 72),Z883,Z883⟩,⟨(R u49 (R u1 Z1675 1) 49),Z4707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2507 113),(R (R Z5457 u96 96) u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3073 u64 64),(R Z7128 u99 99),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3333,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1175 88),(R (R Z4117 u12 12) u76 76),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1950,(R (R Z4928 u12 12) u76 76),Z1950,Z1950⟩,⟨(R u49 Z2687 49),Z5976,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z281,Z3617,Z281,Z281⟩,⟨Z1376,Z4350,Z1376,Z1376⟩,⟨Z2209,(R (R Z4998 u12 12) u76 76),Z2209,Z2209⟩,⟨(R u103 Z2832 103),Z6376,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z551,Z3811,Z551,Z551⟩,⟨(R u93 Z1494 93),Z4576,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z5180,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3003,Z6680,Z3003,Z3003⟩⟩,⟨⟨Z960,(R Z4030 u72 72),Z960,Z960⟩,⟨Z1754,(R (R (R Z4736 u12 12) u72 72) u76 76),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z5511,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u128 Z3091 128),Z7523,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),Z4198,(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1253 u72 72) u84 84) 88) u96 96)⟩,⟨(R u103 (R Z2024 u99 99) 103),(R (R (R Z4946 u12 12) u76 76) u84 84),(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2748,Z6024,Z2748,Z2748⟩⟩,⟨⟨(R Z326 u39 39),Z3653,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1400,Z4414,Z1400,Z1400⟩,⟨Z2243,(R (R Z5016 u12 12) u76 76),Z2243,Z2243⟩,⟨(R u88 Z2873 88),(R Z6500 u99 99),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R Z694 u16 16),Z3856,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),Z4610,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5353 u84 84),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3028,(R Z6839 u99 99),Z3028,Z3028⟩⟩,⟨⟨Z999,(R (R (R Z4058 u12 12) u76 76) u84 84),Z999,Z999⟩,⟨Z1822,(R (R Z4790 u72 72) u84 84),Z1822,Z1822⟩,⟨(R u113 Z2555 113),Z5614,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7691,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u128 Z3242 128),(R Z7769 u99 99),(R u1 Z9 1)⟩,⟨Z1095,(R (R Z4084 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1857,(R Z4864 u72 72),Z1857,Z1857⟩,⟨(R u113 Z2614 113),(R Z5750 u96 96),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z165 u12 12),Z3505,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1329,Z4250,Z1329,Z1329⟩,⟨(R u103 Z2059 103),(R (R Z4967 u12 12) u76 76),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2779,Z6172,Z2779,Z2779⟩⟩,⟨⟨(R u1 Z421 1),Z3729,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1426,Z4494,Z1426,Z1426⟩,⟨(R u45 Z2301 45),(R (R Z5044 u12 12) u76 76),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2942,Z6556,Z2942,Z2942⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R Z3899 u12 12) u76 76),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨(R u93 Z1592 93),Z4683,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2479 80),(R (R Z5401 u84 84) u106 106),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3051,Z6987,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u128 (R Z3314 u96 96) 128),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1137 88),(R (R Z4105 u12 12) u76 76),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z4916 u12 12) u76 76),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2665,Z5808,Z2665,Z2665⟩⟩,⟨⟨Z255,Z3572,Z255,Z255⟩,⟨Z1353,(R Z4304 u84 84),Z1353,Z1353⟩,⟨Z2150,(R (R Z4985 u12 12) u76 76),Z2150,Z2150⟩,⟨(R Z2810 u39 39),Z6256,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z3765,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1475 29),(R Z4538 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2325 109),Z5109,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2985,Z6616,Z2985,Z2985⟩⟩,⟨⟨Z907,(R (R Z4006 u72 72) u96 96),Z907,Z907⟩,⟨(R u113 (R u65 Z1704 65) 113),Z4714,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2511 113),Z5469,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 Z3079 128),(R Z7141 u99 99),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1181 88),Z4130,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1966,(R (R Z4933 u12 12) u76 76),Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z5992,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3632,Z292,Z292⟩,⟨Z1383,Z4359,Z1383,Z1383⟩,⟨Z2219,(R (R (R Z5002 u12 12) u76 76) u96 96),Z2219,Z2219⟩,⟨Z2841,Z6392,Z2841,Z2841⟩⟩,⟨⟨(R Z559 u76 76),Z3823,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1499 93),Z4587,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5225,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3011,Z6793,Z3011,Z3011⟩⟩,⟨⟨Z981,(R Z4039 u72 72),Z981,Z981⟩,⟨Z1761,(R (R (R (R Z4740 u12 12) u72 72) u76 76) u96 96),Z1761,Z1761⟩,⟨(R u49 Z2527 49),(R Z5540 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u128 Z3095 128),Z7541,(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3430,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1267 29),(R Z4210 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 (R Z2028 u99 99) 103),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2752,Z6060,Z2752,Z2752⟩⟩,⟨⟨Z343,Z3671,Z343,Z343⟩,⟨Z1404,Z4432,Z1404,Z1404⟩,⟨Z2248,(R (R Z5020 u12 12) u76 76),Z2248,Z2248⟩,⟨(R u88 Z2879 88),Z6512,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u80 Z711 80),Z3866,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1535 93),(R Z4652 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),(R (R Z5369 u84 84) u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3032,(R Z6848 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z1009,(R (R Z4063 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1826,(R (R Z4815 u72 72) u96 96),Z1826,Z1826⟩,⟨Z2574,(R Z5633 u106 106),Z2574,Z2574⟩,⟨(R Z3181 u64 64),Z7706,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u128 Z3292 128),Z7797,(R u65 Z19 65)⟩,⟨(R Z1117 u24 24),(R (R Z4088 u12 12) u76 76),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1861,(R (R Z4885 u72 72) u106 106),Z1861,Z1861⟩,⟨Z2639,(R Z5770 u106 106),Z2639,Z2639⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3521,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,(R Z4266 u84 84),Z1335,Z1335⟩,⟨Z2067,(R (R (R Z4972 u12 12) u76 76) u106 106),Z2067,Z2067⟩,⟨Z2783,Z6196,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z3735,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1443,Z4506,Z1443,Z1443⟩,⟨(R u45 Z2305 45),(R (R Z5048 u12 12) u76 76),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2952,(R Z6572 u99 99),Z2952,Z2952⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z3974 u12 12) u72 72) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z4691,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2492 49),Z5421,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3056,Z7017,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3319,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1148,(R (R Z4109 u12 12) u76 76),Z1148,Z1148⟩,⟨Z1936,(R (R Z4920 u12 12) u76 76),Z1936,Z1936⟩,⟨Z2675,(R Z5845 u106 106),Z2675,Z2675⟩⟩,⟨⟨Z260,Z3589,Z260,Z260⟩,⟨Z1357,Z4315,Z1357,Z1357⟩,⟨Z2157,(R (R Z4989 u12 12) u76 76),Z2157,Z2157⟩,⟨(R u103 Z2821 103),Z6352,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z524,Z3773,Z524,Z524⟩,⟨(R u93 Z1484 93),(R Z4547 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2331 45),Z5124,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2994,Z6636,Z2994,Z2994⟩⟩,⟨⟨Z929,(R Z4014 u72 72),Z929,Z929⟩,⟨Z1729,Z4724,Z1729,Z1729⟩,⟨(R u113 Z2515 113),(R Z5490 u106 106),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u128 Z3083 128),Z7312,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3359,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,(R Z4164 u106 106),Z1193,Z1193⟩,⟨Z1972,(R (R (R Z4937 u12 12) u76 76) u84 84),Z1972,Z1972⟩,⟨Z2734,Z6001,Z2734,Z2734⟩⟩,⟨⟨(R Z296 u72 72),Z3639,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1389,Z4375,Z1389,Z1389⟩,⟨Z2234,(R (R (R Z5007 u12 12) u76 76) u96 96),Z2234,Z2234⟩,⟨(R Z2861 u64 64),(R Z6414 u99 99),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z563 u76 76),Z3827,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1503 29),(R Z4595 u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R Z5292 u106 106),Z2382,Z2382⟩,⟨Z3017,Z6807,Z3017,Z3017⟩⟩,⟨⟨(R Z985 u84 84),(R Z4047 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1787 u39 39),(R (R (R Z4745 u12 12) u72 72) u76 76),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2531 49),(R Z5566 u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3102,Z7580,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1287 93),(R Z4226 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2042,(R (R Z4954 u12 12) u76 76),Z2042,Z2042⟩,⟨Z2763,Z6072,Z2763,Z2763⟩⟩,⟨⟨(R Z347 u72 72),Z3679,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1409,Z4446,Z1409,Z1409⟩,⟨Z2259,(R (R Z5025 u12 12) u76 76),Z2259,Z2259⟩,⟨(R u88 Z2885 88),Z6528,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z724,Z3875,Z724,Z724⟩,⟨(R u29 Z1554 29),(R Z4659 u106 106),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,(R Z5378 u84 84),Z2435,Z2435⟩,⟨Z3037,Z6856,Z3037,Z3037⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4067 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1830,(R Z4835 u72 72),Z1830,Z1830⟩,⟨(R u49 Z2578 49),Z5645,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u128 Z3199 128),Z7710,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u128 Z3298 128),Z7806,(R u65 Z23 65)⟩,⟨(R u88 Z1122 88),(R (R Z4097 u12 12) u76 76),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1866 u99 99),(R (R Z4907 u12 12) u76 76),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨Z2648,Z5784,Z2648,Z2648⟩⟩,⟨⟨(R u1 Z195 1),Z3531,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1342,(R Z4277 u84 84),Z1342,Z1342⟩,⟨Z2083,(R (R Z4976 u12 12) u76 76),Z2083,Z2083⟩,⟨Z2789,Z6212,Z2789,Z2789⟩⟩,⟨⟨Z469,Z3756,Z469,Z469⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),(R Z4519 u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2315 109),(R (R Z5052 u12 12) u76 76),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2962,(R Z6584 u99 99),Z2962,Z2962⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3983 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z4696,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2497 49),(R Z5436 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3066,(R Z7059 u99 99),Z3066,Z3066⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3325,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1170 u24 24),(R (R Z4113 u12 12) u76 76),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1945,(R (R Z4924 u12 12) u76 76),Z1945,Z1945⟩,⟨(R Z2679 u84 84),Z5864,(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z267,Z3613,Z267,Z267⟩,⟨Z1368,(R Z4327 u96 96),Z1368,Z1368⟩,⟨Z2197,(R (R Z4993 u12 12) u76 76),Z2197,Z2197⟩,⟨Z2828,(R Z6368 u99 99),Z2828,Z2828⟩⟩,⟨⟨(R Z533 u12 12),Z3797,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1489 93),Z4553,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2335 45),Z5155,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z2998 u106 106),Z6656,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4024 u72 72) u106 106),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1735,Z4730,Z1735,Z1735⟩,⟨(R u113 Z2519 113),Z5500,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3087,Z7493,Z3087,Z3087⟩⟩⟩,⟨⟨⟨Z87,Z3395,Z87,Z87⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u96 96),Z4179,(R (R u88 (R Z1249 u84 84) 88) u96 96),(R (R u88 (R Z1249 u84 84) 88) u96 96)⟩,⟨Z1976,(R (R (R (R Z4941 u12 12) u76 76) u84 84) u96 96),Z1976,Z1976⟩,⟨Z2743,Z6008,Z2743,Z2743⟩⟩,⟨⟨Z305,Z3645,Z305,Z305⟩,⟨Z1393,Z4387,Z1393,Z1393⟩,⟨(R Z2239 u99 99),(R (R (R Z5011 u12 12) u76 76) u96 96),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z2867,Z6432,Z2867,Z2867⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3845,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1507 29),Z4602,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),(R Z5330 u84 84),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3022,Z6829,Z3022,Z3022⟩⟩,⟨⟨Z992,(R (R Z4052 u12 12) u76 76),Z992,Z992⟩,⟨Z1818,(R (R (R Z4749 u12 12) u72 72) u76 76),Z1818,Z1818⟩,⟨(R u113 Z2551 113),(R Z5605 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7584,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3464,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1307,Z4234,Z1307,Z1307⟩,⟨Z2046,(R (R (R Z4959 u12 12) u76 76) u106 106),Z2046,Z2046⟩,⟨Z2770,Z6084,Z2770,Z2770⟩⟩,⟨⟨Z366,Z3708,Z366,Z366⟩,⟨Z1413,Z4454,Z1413,Z1413⟩,⟨Z2274,(R (R (R Z5036 u12 12) u76 76) u106 106),Z2274,Z2274⟩,⟨(R u49 Z2908 49),Z6538,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u80 Z755 80),Z3879,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1564 29),(R Z4670 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z5383 u84 84) u106 106),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3043,Z6867,Z3043,Z3043⟩⟩,⟨⟨(R u29 Z1057 29),(R (R Z4072 u12 12) u76 76),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1834,(R (R Z4849 u72 72) u96 96),Z1834,Z1834⟩,⟨(R u49 Z2588 49),(R Z5716 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3211,Z7727,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3234 u64 64),Z7742,(R u1 Z4 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4079 u12 12) u76 76) u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1839,(R (R Z4858 u72 72) u96 96),Z1839,Z1839⟩,⟨(R u113 Z2603 113),(R (R Z5737 u96 96) u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z160,Z3498,Z160,Z160⟩,⟨Z1322,Z4244,Z1322,Z1322⟩,⟨(R Z2053 u39 39),(R (R Z4964 u12 12) u76 76),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2776,(R Z6134 u99 99),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z408 1),Z3722,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1420,(R Z4470 u96 96),Z1420,Z1420⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R (R Z5041 u12 12) u76 76) u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u113 Z2933 113),Z6544,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z807 80),Z3884,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1569 29),Z4679,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2474 80),(R Z5389 u84 84),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3048,Z6960,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u128 Z3311 128),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1134 88),(R (R Z4102 u12 12) u76 76),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1894 u39 39),(R (R Z4912 u12 12) u76 76),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2659,(R Z5800 u106 106),Z2659,Z2659⟩⟩,⟨⟨Z247,Z3561,Z247,Z247⟩,⟨Z1348,(R Z4292 u84 84),Z1348,Z1348⟩,⟨(R u109 Z2128 109),(R (R Z4981 u12 12) u76 76),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2802,Z6240,Z2802,Z2802⟩⟩,⟨⟨(R Z483 u12 12),Z3762,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1472 29),(R Z4534 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),Z5067,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2976,Z6604,Z2976,Z2976⟩⟩,⟨⟨Z894,(R Z3995 u72 72),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),Z4708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2508 113),(R Z5462 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3074 u64 64),(R Z7137 u99 99),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3335,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1177 88),(R (R Z4118 u12 12) u76 76),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1956,(R (R (R Z4930 u12 12) u76 76) u106 106),Z1956,Z1956⟩,⟨(R u49 Z2693 49),Z5980,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z282,Z3618,Z282,Z282⟩,⟨Z1380,Z4352,Z1380,Z1380⟩,⟨Z2210,(R (R Z4999 u12 12) u76 76),Z2210,Z2210⟩,⟨(R u103 Z2833 103),Z6380,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z555,Z3813,Z555,Z555⟩,⟨(R u93 Z1495 93),Z4580,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2357 109),Z5182,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3005,Z6692,Z3005,Z3005⟩⟩,⟨⟨Z962,(R Z4035 u72 72),Z962,Z962⟩,⟨Z1757,(R (R (R Z4737 u12 12) u72 72) u76 76),Z1757,Z1757⟩,⟨(R u49 Z2524 49),Z5527,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3092,(R Z7531 u99 99),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3422,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1254,Z4202,Z1254,Z1254⟩,⟨(R u103 (R Z2025 u99 99) 103),(R (R (R Z4947 u12 12) u76 76) u84 84),(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2749,Z6036,Z2749,Z2749⟩⟩,⟨⟨Z340,Z3656,Z340,Z340⟩,⟨Z1401,Z4418,Z1401,Z1401⟩,⟨Z2244,(R (R Z5017 u12 12) u76 76),Z2244,Z2244⟩,⟨(R u128 (R u88 Z2875 88) 128),Z6504,(R u128 (R u88 Z2875 88) 128),(R u128 (R u88 Z2875 88) 128)⟩⟩,⟨⟨(R Z695 u16 16),Z3860,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),Z4616,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),(R Z5354 u84 84),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3029,Z6840,Z3029,Z3029⟩⟩,⟨⟨Z1003,(R (R (R Z4059 u12 12) u76 76) u84 84),Z1003,Z1003⟩,⟨Z1823,(R (R (R Z4792 u72 72) u84 84) u106 106),Z1823,Z1823⟩,⟨(R u113 Z2556 113),Z5615,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3158,(R Z7697 u99 99),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u128 Z3246 128),(R Z7770 u99 99),(R u1 Z11 1)⟩,⟨Z1102,(R (R Z4085 u12 12) u76 76),Z1102,Z1102⟩,⟨Z1858,(R (R Z4869 u72 72) u106 106),Z1858,Z1858⟩,⟨(R u113 Z2616 113),Z5757,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z166 u12 12),Z3506,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1330,Z4252,Z1330,Z1330⟩,⟨(R u103 Z2061 103),(R (R (R Z4968 u12 12) u76 76) u96 96),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2780,Z6180,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z3730,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1428,Z4496,Z1428,Z1428⟩,⟨(R u45 Z2302 45),(R (R Z5045 u12 12) u76 76),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2946,Z6560,Z2946,Z2946⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),Z3939,(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1593 93),Z4686,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u128 (R u80 Z2480 80) 128),(R Z5405 u84 84),(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3052,Z6994,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R Z3315 u96 96) 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1139,(R (R Z4106 u12 12) u76 76),Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z4917 u12 12) u76 76),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2666,(R Z5839 u106 106),Z2666,Z2666⟩⟩,⟨⟨Z256,Z3575,Z256,Z256⟩,⟨Z1354,(R Z4306 u84 84),Z1354,Z1354⟩,⟨Z2151,(R (R Z4986 u12 12) u76 76),Z2151,Z2151⟩,⟨(R Z2813 u39 39),Z6272,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3767,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1476 29),(R Z4539 u96 96),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2328 109),Z5113,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2987,Z6620,Z2987,Z2987⟩⟩,⟨⟨Z908,(R (R Z4007 u72 72) u96 96),Z908,Z908⟩,⟨(R u113 (R u65 Z1705 65) 113),Z4715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2512 113),(R Z5474 u106 106),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3080,(R Z7143 u99 99),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3351,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1182 88),(R Z4146 u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1967,(R (R Z4934 u12 12) u76 76),Z1967,Z1967⟩,⟨(R u113 Z2714 113),(R Z5994 u99 99),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3633,Z293,Z293⟩,⟨Z1384,Z4362,Z1384,Z1384⟩,⟨Z2222,(R (R (R Z5003 u12 12) u76 76) u96 96),Z2222,Z2222⟩,⟨Z2843,Z6396,Z2843,Z2843⟩⟩,⟨⟨(R Z560 u76 76),Z3824,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1500,Z4588,Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z5237,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3012,Z6795,Z3012,Z3012⟩⟩,⟨⟨Z982,(R Z4042 u72 72),Z982,Z982⟩,⟨(R Z1762 u106 106),(R (R (R Z4741 u12 12) u72 72) u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2528 49),(R Z5544 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u128 Z3096 128),Z7542,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3451,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1278,(R Z4211 u96 96),Z1278,Z1278⟩,⟨(R u103 (R Z2029 u99 99) 103),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2754,Z6064,Z2754,Z2754⟩⟩,⟨⟨(R u103 Z344 103),Z3672,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1406,Z4434,Z1406,Z1406⟩,⟨Z2253,(R (R (R Z5022 u12 12) u76 76) u106 106),Z2253,Z2253⟩,⟨(R u128 (R u88 Z2881 88) 128),Z6516,(R u128 (R u88 Z2881 88) 128),(R u128 (R u88 Z2881 88) 128)⟩⟩,⟨⟨(R u80 Z712 80),Z3868,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1536 93),(R Z4655 u106 106),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5373 u84 84),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3033,(R Z6849 u99 99),Z3033,Z3033⟩⟩,⟨⟨(R Z1010 u24 24),(R (R Z4064 u12 12) u76 76),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1827,(R Z4826 u72 72),Z1827,Z1827⟩,⟨Z2575,(R Z5634 u106 106),Z2575,Z2575⟩,⟨(R Z3182 u64 64),Z7707,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u128 Z3293 128),Z7798,(R u65 Z20 65)⟩,⟨(R Z1118 u24 24),(R (R (R Z4094 u12 12) u76 76) u106 106),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1862,(R (R Z4887 u72 72) u106 106),Z1862,Z1862⟩,⟨Z2645,Z5776,Z2645,Z2645⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3524,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1336,(R (R Z4270 u84 84) u96 96),Z1336,Z1336⟩,⟨Z2070,(R (R Z4973 u12 12) u76 76),Z2070,Z2070⟩,⟨Z2784,(R Z6200 u99 99),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z447 65),Z3737,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z4510,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u45 Z2312 45),(R (R Z5049 u12 12) u76 76),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2953,(R Z6574 u99 99),Z2953,Z2953⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z3975 u12 12) u72 72) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1628 u24 24) u64 64),Z4692,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2493 49),Z5429,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3060,Z7019,Z3060,Z3060⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1161,(R (R Z4110 u12 12) u76 76),Z1161,Z1161⟩,⟨Z1937,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1937,Z1937⟩,⟨(R Z2676 u84 84),(R Z5846 u106 106),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z261,Z3591,Z261,Z261⟩,⟨Z1358,Z4318,Z1358,Z1358⟩,⟨Z2158,(R (R Z4990 u12 12) u76 76),Z2158,Z2158⟩,⟨Z2822,Z6360,Z2822,Z2822⟩⟩,⟨⟨Z525,Z3774,Z525,Z525⟩,⟨(R u93 Z1485 93),(R Z4548 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2332 45),Z5125,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z2995 u106 106),Z6640,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z930 u84 84),(R Z4015 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1730,Z4726,Z1730,Z1730⟩,⟨(R u113 Z2516 113),Z5495,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u128 Z3084 128),(R Z7323 u99 99),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3373,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1200,Z4168,Z1200,Z1200⟩,⟨Z1973,(R (R (R Z4938 u12 12) u76 76) u84 84),Z1973,Z1973⟩,⟨Z2736,Z6002,Z2736,Z2736⟩⟩,⟨⟨(R Z299 u72 72),Z3641,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1390,(R Z4378 u96 96),Z1390,Z1390⟩,⟨(R Z2236 u99 99),(R (R (R Z5008 u12 12) u76 76) u96 96),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6416 u99 99),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3829,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z4596 u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),Z5300,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3018,Z6810,Z3018,Z3018⟩⟩,⟨⟨(R Z986 u84 84),(R Z4048 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1788 u39 39),(R (R (R Z4746 u12 12) u72 72) u76 76),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2532 49),(R Z5570 u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3105,Z7581,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3458,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1292 93),(R Z4227 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,(R (R (R Z4955 u12 12) u76 76) u96 96),Z2043,Z2043⟩,⟨Z2764,Z6074,Z2764,Z2764⟩⟩,⟨⟨Z354,Z3691,Z354,Z354⟩,⟨Z1410,Z4447,Z1410,Z1410⟩,⟨(R Z2266 u12 12),(R (R Z5026 u12 12) u76 76),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u128 (R u88 Z2886 88) 128),(R Z6533 u99 99),(R u128 (R u88 Z2886 88) 128),(R u128 (R u88 Z2886 88) 128)⟩⟩,⟨⟨(R Z745 u16 16),Z3876,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),(R Z4660 u106 106),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2456 u64 64),(R Z5379 u84 84),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3038,Z6857,Z3038,Z3038⟩⟩,⟨⟨Z1042,(R (R Z4068 u12 12) u76 76),Z1042,Z1042⟩,⟨Z1831,(R Z4836 u72 72),Z1831,Z1831⟩,⟨(R u49 Z2579 49),Z5650,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3201,Z7714,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u128 Z3301 128),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1124 88),(R (R Z4098 u12 12) u76 76),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1867 u99 99),(R (R Z4908 u12 12) u76 76),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2649,Z5786,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z221 65),Z3534,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1343,(R Z4278 u84 84),Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R (R Z4977 u12 12) u76 76),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2791,Z6216,Z2791,Z2791⟩⟩,⟨⟨Z478,Z3758,Z478,Z478⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),(R Z4520 u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u109 Z2316 109),(R (R Z5053 u12 12) u76 76),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2963,(R Z6588 u99 99),Z2963,Z2963⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3984 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z4698,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2502 49),Z5438,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3067,Z7087,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1171 u24 24),(R (R Z4114 u12 12) u76 76),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1946,(R (R Z4925 u12 12) u76 76),Z1946,Z1946⟩,⟨(R Z2680 u84 84),Z5938,(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨Z268,Z3614,Z268,Z268⟩,⟨Z1369,(R Z4343 u106 106),Z1369,Z1369⟩,⟨Z2198,(R (R (R Z4995 u12 12) u76 76) u106 106),Z2198,Z2198⟩,⟨(R u103 Z2829 103),Z6370,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z536 u12 12),Z3799,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1490 93),Z4556,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2336 45),(R Z5158 u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2999,Z6660,Z2999,Z2999⟩⟩,⟨⟨Z936,(R Z4026 u72 72),Z936,Z936⟩,⟨Z1736,(R (R (R Z4733 u12 12) u72 72) u76 76),Z1736,Z1736⟩,⟨(R u113 Z2520 113),Z5501,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3088,Z7495,Z3088,Z3088⟩⟩⟩,⟨⟨⟨Z88,Z3397,Z88,Z88⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),Z4180,(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R u103 Z2007 103),(R (R (R Z4942 u12 12) u76 76) u84 84),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2745,Z6012,Z2745,Z2745⟩⟩,⟨⟨Z308,Z3647,Z308,Z308⟩,⟨Z1394,Z4399,Z1394,Z1394⟩,⟨(R Z2240 u99 99),(R (R Z5012 u12 12) u76 76),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨(R u128 Z2868 128),Z6436,(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3849,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),Z4603,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R Z5340 u84 84),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3023,(R Z6830 u99 99),Z3023,Z3023⟩⟩,⟨⟨Z993,(R (R Z4054 u12 12) u76 76),Z993,Z993⟩,⟨Z1819,(R (R (R Z4750 u12 12) u72 72) u76 76),Z1819,Z1819⟩,⟨(R u113 Z2552 113),(R Z5606 u96 96),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7585,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨Z1309,Z4238,Z1309,Z1309⟩,⟨Z2047,(R (R Z4960 u12 12) u76 76),Z2047,Z2047⟩,⟨Z2772,Z6092,Z2772,Z2772⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3710,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1414,Z4456,Z1414,Z1414⟩,⟨Z2276,(R (R (R Z5037 u12 12) u76 76) u106 106),Z2276,Z2276⟩,⟨Z2916,Z6540,Z2916,Z2916⟩⟩,⟨⟨(R u80 Z756 80),Z3880,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1565 29),(R Z4671 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z5384 u84 84),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3044,Z6890,Z3044,Z3044⟩⟩,⟨⟨Z1065,(R (R Z4074 u12 12) u76 76),Z1065,Z1065⟩,⟨Z1835,(R (R Z4850 u72 72) u96 96),Z1835,Z1835⟩,⟨(R u49 Z2589 49),(R Z5724 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3228,(R Z7733 u99 99),Z3228,Z3228⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3235 u64 64),Z7748,(R u1 Z5 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4080 u12 12) u76 76) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1844,(R Z4859 u72 72),Z1844,Z1844⟩,⟨(R u113 Z2605 113),(R Z5740 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z163 u12 12),Z3500,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1323,Z4246,Z1323,Z1323⟩,⟨(R u103 Z2057 103),(R (R Z4965 u12 12) u76 76),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2777,(R Z6136 u99 99),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z414 1),Z3725,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1422,Z4478,Z1422,Z1422⟩,⟨(R u45 Z2297 45),(R (R Z5042 u12 12) u76 76),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2934 113),Z6548,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),Z3885,(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z824 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1590 93),Z4680,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2476 80),(R (R Z5397 u84 84) u106 106),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3049,Z6961,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u128 (R Z3312 u96 96) 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1135 88),(R (R Z4103 u12 12) u76 76),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R (R Z4914 u12 12) u76 76) u106 106),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2660,(R Z5801 u106 106),Z2660,Z2660⟩⟩,⟨⟨Z249,Z3564,Z249,Z249⟩,⟨Z1349,(R Z4300 u84 84),Z1349,Z1349⟩,⟨(R Z2133 u106 106),(R (R Z4982 u12 12) u76 76),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2805,Z6244,Z2805,Z2805⟩⟩,⟨⟨Z491,Z3763,Z491,Z491⟩,⟨(R u29 Z1473 29),(R Z4535 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),(R Z5078 u84 84),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2979,Z6608,Z2979,Z2979⟩⟩,⟨⟨Z901,(R Z3998 u72 72),Z901,Z901⟩,⟨(R u49 (R u1 Z1679 1) 49),Z4710,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2509 113),Z5464,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3075 u64 64),(R Z7139 u99 99),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1179 88),(R (R Z4119 u12 12) u76 76),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1962,(R (R Z4931 u12 12) u76 76),Z1962,Z1962⟩,⟨(R u49 Z2694 49),Z5988,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z290,Z3619,Z290,Z290⟩,⟨Z1381,Z4355,Z1381,Z1381⟩,⟨Z2211,(R (R Z5000 u12 12) u76 76),Z2211,Z2211⟩,⟨Z2835,Z6384,Z2835,Z2835⟩⟩,⟨⟨Z556,Z3820,Z556,Z556⟩,⟨(R u93 Z1496 93),Z4583,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2358 109),(R Z5198 u84 84),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3006,Z6696,Z3006,Z3006⟩⟩,⟨⟨Z979,(R Z4036 u72 72),Z979,Z979⟩,⟨(R Z1759 u106 106),(R (R (R Z4738 u12 12) u72 72) u76 76),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2525 49),(R Z5533 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3093,Z7539,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3427,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1255 29),Z4204,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R (R Z4948 u12 12) u76 76) u84 84),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2750,Z6048,Z2750,Z2750⟩⟩,⟨⟨(R u103 Z341 103),Z3666,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1402,(R Z4426 u96 96),Z1402,Z1402⟩,⟨Z2245,(R (R Z5018 u12 12) u76 76),Z2245,Z2245⟩,⟨(R u88 Z2876 88),Z6505,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u80 Z708 80),Z3861,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1533 93),Z4618,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5363 u84 84) u96 96),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3030,Z6841,Z3030,Z3030⟩⟩,⟨⟨Z1004,(R (R Z4061 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1824,(R (R Z4806 u72 72) u106 106),Z1824,Z1824⟩,⟨(R u113 Z2557 113),(R Z5618 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3179 u64 64),(R Z7702 u99 99),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3263,(R Z7772 u99 99),(R u1 Z16 1)⟩,⟨Z1114,(R (R Z4086 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1859,(R Z4872 u72 72),Z1859,Z1859⟩,⟨Z2628,Z5759,Z2628,Z2628⟩⟩,⟨⟨(R Z167 u12 12),Z3512,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1331,(R Z4254 u84 84),Z1331,Z1331⟩,⟨(R u103 Z2062 103),(R (R Z4969 u12 12) u76 76),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2781,Z6184,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z440 65),Z3732,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1431,Z4498,Z1431,Z1431⟩,⟨(R u45 Z2303 45),(R (R Z5046 u12 12) u76 76),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2947,Z6564,Z2947,Z2947⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),Z3950,(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96)⟩,⟨(R u93 Z1594 93),Z4688,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),(R Z5412 u84 84),(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3054,Z7009,Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u128 (R Z3316 u96 96) 128),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1140,(R (R Z4107 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1924,(R (R Z4918 u12 12) u76 76),Z1924,Z1924⟩,⟨Z2668,(R Z5840 u106 106),Z2668,Z2668⟩⟩,⟨⟨Z258,Z3581,Z258,Z258⟩,⟨Z1355,(R Z4308 u84 84),Z1355,Z1355⟩,⟨Z2152,(R (R Z4987 u12 12) u76 76),Z2152,Z2152⟩,⟨(R u103 Z2816 103),Z6276,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z510 u106 106),Z3769,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u29 Z1477 29),(R Z4544 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,Z5114,Z2329,Z2329⟩,⟨Z2990,Z6624,Z2990,Z2990⟩⟩,⟨⟨Z926,(R Z4011 u72 72),Z926,Z926⟩,⟨Z1712,Z4719,Z1712,Z1712⟩,⟨(R u113 Z2513 113),Z5476,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3081,Z7207,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3352,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1183 88),Z4152,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1969,(R (R Z4935 u12 12) u76 76),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R Z5996 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3635,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1385,Z4366,Z1385,Z1385⟩,⟨Z2225,(R (R (R (R Z5005 u12 12) u76 76) u96 96) u106 106),Z2225,Z2225⟩,⟨Z2846,Z6408,Z2846,Z2846⟩⟩,⟨⟨(R Z561 u76 76),Z3825,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1501 29),(R Z4593 u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),(R Z5270 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3015,Z6798,Z3015,Z3015⟩⟩,⟨⟨(R Z983 u84 84),(R Z4043 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1763 u106 106),(R (R (R Z4742 u12 12) u72 72) u76 76),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2529 49),Z5548,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R u128 Z3097 128),Z7543,(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3452,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1281 93),Z4216,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2030,(R (R Z4952 u12 12) u76 76),Z2030,Z2030⟩,⟨Z2756,(R Z6068 u99 99),Z2756,Z2756⟩⟩,⟨⟨(R u103 Z345 103),Z3675,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1407,(R Z4442 u106 106),Z1407,Z1407⟩,⟨Z2254,(R (R Z5023 u12 12) u76 76),Z2254,Z2254⟩,⟨(R u128 Z2883 128),Z6520,(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u80 Z713 80),Z3873,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R Z1552 u96 96),(R Z4656 u106 106),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5375 u84 84) u106 106),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3034,(R Z6850 u99 99),Z3034,Z3034⟩⟩,⟨⟨(R Z1011 u24 24),(R (R Z4065 u12 12) u76 76),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1828,(R (R Z4827 u72 72) u96 96),Z1828,Z1828⟩,⟨(R u49 Z2576 49),(R Z5635 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3183,Z7708,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 Z3295 128),Z7800,(R u65 Z21 65)⟩,⟨(R Z1119 u24 24),(R (R (R Z4095 u12 12) u76 76) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1864,(R (R Z4904 u12 12) u76 76),Z1864,Z1864⟩,⟨Z2646,Z5777,Z2646,Z2646⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3525,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1337,(R Z4275 u84 84),Z1337,Z1337⟩,⟨Z2073,(R (R Z4974 u12 12) u76 76),Z2073,Z2073⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨Z455,Z3739,Z455,Z455⟩,⟨(R (R Z1462 u76 76) u96 96),(R Z4516 u96 96),(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u109 Z2313 109),(R (R Z5050 u12 12) u76 76),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2958,(R Z6576 u99 99),Z2958,Z2958⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z3976 u12 12) u72 72) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),Z4694,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2494 49),Z5430,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3061,Z7022,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3323,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z4111 u12 12) u76 76),Z1167,Z1167⟩,⟨Z1940,(R (R Z4922 u12 12) u76 76),Z1940,Z1940⟩,⟨(R Z2677 u84 84),(R Z5852 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z262,Z3594,Z262,Z262⟩,⟨Z1359,Z4322,Z1359,Z1359⟩,⟨Z2159,(R (R (R Z4991 u12 12) u76 76) u96 96),Z2159,Z2159⟩,⟨(R u103 Z2823 103),Z6364,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z530,Z3793,Z530,Z530⟩,⟨(R u93 Z1486 93),(R Z4550 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2333 45),Z5132,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z2996 u106 106),Z6644,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R Z931 u84 84),(R Z4016 u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1732,Z4727,Z1732,Z1732⟩,⟨(R u113 Z2517 113),Z5496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u128 Z3085 128),(R Z7362 u99 99),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3375,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1231 88),Z4174,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1974,(R (R (R Z4939 u12 12) u76 76) u84 84),Z1974,Z1974⟩,⟨Z2737,Z6003,Z2737,Z2737⟩⟩,⟨⟨Z300,Z3642,Z300,Z300⟩,⟨Z1391,Z4384,Z1391,Z1391⟩,⟨(R Z2237 u99 99),(R (R (R Z5009 u12 12) u76 76) u96 96),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨(R (R Z2865 u24 24) u64 64),Z6420,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3830,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z4598,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z5302,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3020,Z6811,Z3020,Z3020⟩⟩,⟨⟨Z988,(R (R Z4050 u12 12) u76 76),Z988,Z988⟩,⟨Z1789,(R (R (R Z4747 u12 12) u72 72) u76 76),Z1789,Z1789⟩,⟨(R u113 Z2549 113),Z5576,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7582,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3460,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1293 93),Z4230,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2044,(R (R Z4956 u12 12) u76 76),Z2044,Z2044⟩,⟨Z2768,Z6076,Z2768,Z2768⟩⟩,⟨⟨Z357,Z3706,Z357,Z357⟩,⟨Z1411,Z4450,Z1411,Z1411⟩,⟨(R Z2267 u12 12),(R (R Z5027 u12 12) u76 76),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z2893,(R Z6534 u99 99),Z2893,Z2893⟩⟩,⟨⟨(R Z747 u16 16),Z3877,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1556 29),(R Z4662 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),(R Z5380 u84 84),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3041,Z6863,Z3041,Z3041⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4070 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1832,(R (R Z4838 u72 72) u96 96),Z1832,Z1832⟩,⟨(R u49 Z2586 49),Z5669,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3202,Z7715,Z3202,Z3202⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u128 Z3302 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1125 88),(R (R Z4099 u12 12) u76 76),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R Z1868 u99 99),(R (R Z4909 u12 12) u76 76),(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨Z2650,Z5787,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z226 65),Z3536,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1345,(R Z4280 u84 84),Z1345,Z1345⟩,⟨Z2107,(R (R Z4978 u12 12) u76 76),Z2107,Z2107⟩,⟨Z2792,Z6220,Z2792,Z2792⟩⟩,⟨⟨Z479,Z3759,Z479,Z479⟩,⟨(R u29 Z1468 29),(R (R Z4526 u96 96) u106 106),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z5054 u12 12) u76 76),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2964,(R Z6592 u99 99),Z2964,Z2964⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z3986 u72 72) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1659,Z4702,Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z5441,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3068,(R Z7098 u99 99),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),(R (R Z4115 u12 12) u76 76),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1947,(R (R (R Z4926 u12 12) u76 76) u96 96),Z1947,Z1947⟩,⟨Z2681,Z5956,Z2681,Z2681⟩⟩,⟨⟨Z269,Z3615,Z269,Z269⟩,⟨Z1370,Z4346,Z1370,Z1370⟩,⟨Z2199,(R (R Z4996 u12 12) u76 76),Z2199,Z2199⟩,⟨(R u103 Z2830 103),Z6371,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R Z537 u12 12),Z3800,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u93 Z1492 93),(R Z4564 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z5160,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3000,Z6664,Z3000,Z3000⟩⟩,⟨⟨Z941,(R Z4027 u72 72),Z941,Z941⟩,⟨Z1750,(R (R (R Z4734 u12 12) u72 72) u76 76),Z1750,Z1750⟩,⟨(R u113 Z2521 113),Z5508,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u128 Z3089 128),Z7514,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3399,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u96 96),(R Z4190 u84 84),(R (R u88 (R Z1251 u72 72) 88) u96 96),(R (R u88 (R Z1251 u72 72) 88) u96 96)⟩,⟨(R u103 Z2012 103),(R (R (R Z4943 u12 12) u76 76) u84 84),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2746,Z6016,Z2746,Z2746⟩⟩,⟨⟨(R Z323 u39 39),Z3649,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1395,Z4402,Z1395,Z1395⟩,⟨(R Z2241 u99 99),(R (R (R Z5014 u12 12) u76 76) u106 106),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u88 Z2870 88),Z6444,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3854,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1509 29),Z4607,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),(R Z5342 u84 84),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3024,Z6832,Z3024,Z3024⟩⟩,⟨⟨Z997,(R (R Z4055 u12 12) u76 76),Z997,Z997⟩,⟨Z1820,(R Z4774 u72 72),Z1820,Z1820⟩,⟨(R u113 Z2553 113),Z5611,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7597 u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨Z147,Z3489,Z147,Z147⟩,⟨Z1316,Z4239,Z1316,Z1316⟩,⟨Z2048,(R (R Z4961 u12 12) u76 76),Z2048,Z2048⟩,⟨Z2773,Z6116,Z2773,Z2773⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3716,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1415,Z4458,Z1415,Z1415⟩,⟨Z2285,(R (R (R Z5038 u12 12) u76 76) u106 106),Z2285,Z2285⟩,⟨(R u113 Z2921 113),Z6541,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 Z757 80),Z3881,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1566 29),Z4674,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5386 u84 84),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3045,Z6912,Z3045,Z3045⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z4075 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1836,(R (R (R Z4852 u72 72) u96 96) u106 106),Z1836,Z1836⟩,⟨(R u49 Z2590 49),(R (R Z5734 u96 96) u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3229,(R Z7734 u99 99),Z3229,Z3229⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3237,Z7749,(R u1 Z8 1)⟩,⟨Z1091,(R (R Z4083 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1855,(R (R Z4861 u72 72) u106 106),Z1855,Z1855⟩,⟨(R u113 Z2612 113),(R Z5748 u96 96),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z164,Z3503,Z164,Z164⟩,⟨Z1327,Z4248,Z1327,Z1327⟩,⟨(R u103 Z2058 103),(R (R Z4966 u12 12) u76 76),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2778,Z6140,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z420 1),Z3726,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1424,Z4490,Z1424,Z1424⟩,⟨(R u45 Z2299 45),(R (R Z5043 u12 12) u76 76),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2939 113),Z6552,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3886,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1591 93),Z4682,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),(R (R Z5399 u84 84) u106 106),(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3050,Z6966,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u128 (R Z3313 u96 96) 128),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1136 88),(R (R Z4104 u12 12) u76 76),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u109 Z1906 109),(R (R Z4915 u12 12) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2662,Z5803,Z2662,Z2662⟩⟩,⟨⟨Z251,Z3568,Z251,Z251⟩,⟨Z1350,(R Z4302 u84 84),Z1350,Z1350⟩,⟨Z2144,(R (R (R Z4984 u12 12) u76 76) u106 106),Z2144,Z2144⟩,⟨(R Z2808 u39 39),Z6252,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z502,Z3764,Z502,Z502⟩,⟨(R u29 Z1474 29),(R Z4536 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z5097,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2983,Z6612,Z2983,Z2983⟩⟩,⟨⟨Z906,(R Z4002 u72 72),Z906,Z906⟩,⟨(R u113 (R u65 Z1695 65) 113),Z4711,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2510 113),(R Z5466 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3078 u64 64),(R Z7140 u99 99),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1180 88),(R (R Z4120 u12 12) u76 76),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1963,(R (R Z4932 u12 12) u76 76),Z1963,Z1963⟩,⟨(R u113 Z2708 113),Z5990,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3620,Z291,Z291⟩,⟨Z1382,Z4358,Z1382,Z1382⟩,⟨Z2212,(R (R Z5001 u12 12) u76 76),Z2212,Z2212⟩,⟨Z2840,Z6388,Z2840,Z2840⟩⟩,⟨⟨Z557,Z3821,Z557,Z557⟩,⟨(R u93 Z1497 93),Z4584,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2359 109),Z5212,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3009,Z6704,Z3009,Z3009⟩⟩,⟨⟨Z980,(R Z4038 u72 72),Z980,Z980⟩,⟨(R Z1760 u106 106),(R (R (R Z4739 u12 12) u72 72) u76 76),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2526 49),(R (R Z5535 u96 96) u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3094,Z7540,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3428,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1260 29),Z4206,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2027 103),(R (R (R Z4949 u12 12) u76 76) u84 84),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2751,Z6052,Z2751,Z2751⟩⟩,⟨⟨(R u103 Z342 103),Z3668,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1403,(R Z4428 u96 96),Z1403,Z1403⟩,⟨Z2247,(R (R Z5019 u12 12) u76 76),Z2247,Z2247⟩,⟨(R u128 Z2877 128),Z6508,(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u80 Z710 80),Z3863,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1534 93),Z4619,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2420 109),(R (R Z5364 u84 84) u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3031,Z6842,Z3031,Z3031⟩⟩,⟨⟨Z1005,(R (R Z4062 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1825,(R Z4811 u72 72),Z1825,Z1825⟩,⟨(R u113 Z2558 113),Z5622,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3180 u64 64),Z7705,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u128 Z3291 128),(R Z7776 u99 99),(R u1 Z18 1)⟩,⟨(R Z1116 u24 24),(R (R Z4087 u12 12) u76 76),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,(R Z4874 u72 72),Z1860,Z1860⟩,⟨Z2633,Z5760,Z2633,Z2633⟩⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3519,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1333,(R Z4262 u84 84),Z1333,Z1333⟩,⟨(R u103 Z2064 103),(R (R Z4970 u12 12) u76 76),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2782,Z6192,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z441 65),Z3733,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1437 u12 12),Z4502,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2304 45),(R (R Z5047 u12 12) u76 76),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2949,(R Z6570 u99 99),Z2949,Z2949⟩⟩,⟨⟨Z830,Z3955,Z830,Z830⟩,⟨(R u93 Z1595 93),Z4690,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2490 49),(R Z5417 u84 84),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3055,Z7011,Z3055,Z3055⟩⟩⟩,⟨⟨⟨Z35,Z3318,Z35,Z35⟩,⟨Z1146,(R (R Z4108 u12 12) u76 76),Z1146,Z1146⟩,⟨Z1931,(R (R Z4919 u12 12) u76 76),Z1931,Z1931⟩,⟨Z2671,(R Z5844 u106 106),Z2671,Z2671⟩⟩,⟨⟨Z259,Z3585,Z259,Z259⟩,⟨Z1356,(R Z4310 u84 84),Z1356,Z1356⟩,⟨Z2156,(R (R Z4988 u12 12) u76 76),Z2156,Z2156⟩,⟨(R u103 Z2819 103),Z6284,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z512,Z3771,Z512,Z512⟩,⟨(R u29 Z1483 29),(R Z4546 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2330 45),Z5121,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z2993 u106 106),Z6632,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨Z927,(R Z4012 u72 72),Z927,Z927⟩,⟨Z1723,Z4720,Z1723,Z1723⟩,⟨(R u113 Z2514 113),(R Z5489 u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3082,Z7266,Z3082,Z3082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3357,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1184 88),(R Z4163 u106 106),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1971,(R (R Z4936 u12 12) u76 76),Z1971,Z1971⟩,⟨Z2731,Z6000,Z2731,Z2731⟩⟩,⟨⟨(R Z295 u72 72),Z3637,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1388,Z4367,Z1388,Z1388⟩,⟨Z2231,(R (R (R Z5006 u12 12) u76 76) u96 96),Z2231,Z2231⟩,⟨Z2852,Z6412,Z2852,Z2852⟩⟩,⟨⟨(R Z562 u76 76),Z3826,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1502 29),(R Z4594 u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2381 u106 106),Z5274,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3016,Z6800,Z3016,Z3016⟩⟩,⟨⟨(R Z984 u84 84),(R Z4046 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1786 u39 39),(R (R (R (R Z4744 u12 12) u72 72) u76 76) u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2530 49),Z5557,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3098,Z7544,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1286 93),Z4218,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2041,(R (R Z4953 u12 12) u76 76),Z2041,Z2041⟩,⟨Z2757,Z6070,Z2757,Z2757⟩⟩,⟨⟨(R u103 Z346 103),Z3677,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1408,(R Z4443 u106 106),Z1408,Z1408⟩,⟨Z2256,(R (R Z5024 u12 12) u76 76),Z2256,Z2256⟩,⟨(R u128 (R u88 Z2884 88) 128),Z6524,(R u128 (R u88 Z2884 88) 128),(R u128 (R u88 Z2884 88) 128)⟩⟩,⟨⟨Z722,Z3874,Z722,Z722⟩,⟨Z1553,(R Z4658 u106 106),Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z5376 u84 84),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3035,(R Z6853 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z1013,(R (R Z4066 u12 12) u76 76),Z1013,Z1013⟩,⟨Z1829,(R (R Z4831 u72 72) u106 106),Z1829,Z1829⟩,⟨(R u49 Z2577 49),(R Z5636 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u128 Z3195 128),Z7709,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u128 Z3296 128),Z7801,(R u65 Z22 65)⟩,⟨(R Z1121 u24 24),(R (R (R Z4096 u12 12) u76 76) u106 106),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1865 u99 99),(R (R Z4906 u12 12) u76 76),(R Z1865 u99 99),(R Z1865 u99 99)⟩,⟨Z2647,Z5783,Z2647,Z2647⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3528,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1341,(R Z4276 u84 84),Z1341,Z1341⟩,⟨(R Z2082 u72 72),(R (R Z4975 u12 12) u76 76),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2787,Z6208,Z2787,Z2787⟩⟩,⟨⟨Z459,Z3741,Z459,Z459⟩,⟨(R (R Z1463 u76 76) u84 84),(R Z4518 u96 96),(R (R Z1463 u76 76) u84 84),(R (R Z1463 u76 76) u84 84)⟩,⟨(R u109 Z2314 109),(R (R Z5051 u12 12) u76 76),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2959,(R Z6580 u99 99),Z2959,Z2959⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3982 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z4695,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2496 49),(R Z5432 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3062,Z7032,Z3062,Z3062⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3324,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1169 u24 24),(R (R Z4112 u12 12) u76 76),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1943,(R (R Z4923 u12 12) u76 76),Z1943,Z1943⟩,⟨(R Z2678 u84 84),Z5857,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z263,Z3596,Z263,Z263⟩,⟨Z1360,(R Z4326 u96 96),Z1360,Z1360⟩,⟨Z2189,(R (R Z4992 u12 12) u76 76),Z2189,Z2189⟩,⟨(R u103 Z2827 103),(R Z6366 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z531,Z3794,Z531,Z531⟩,⟨(R u93 Z1488 93),(R Z4551 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2334 45),Z5154,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z2997 u106 106),Z6648,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4023 u72 72) u106 106),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1734,Z4728,Z1734,Z1734⟩,⟨(R u113 Z2518 113),Z5498,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3086,Z7490,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3385,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),Z4176,(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u84 84) 88) u96 96)⟩,⟨Z1975,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1975,Z1975⟩,⟨Z2742,Z6004,Z2742,Z2742⟩⟩,⟨⟨Z302,Z3644,Z302,Z302⟩,⟨Z1392,Z4386,Z1392,Z1392⟩,⟨Z2238,(R (R (R Z5010 u12 12) u76 76) u96 96),Z2238,Z2238⟩,⟨(R (R Z2866 u24 24) u64 64),Z6428,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3835,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1506 29),Z4600,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R Z5317 u84 84),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3021,Z6812,Z3021,Z3021⟩⟩,⟨⟨Z991,(R (R Z4051 u12 12) u76 76),Z991,Z991⟩,⟨(R Z1791 u39 39),(R (R (R Z4748 u12 12) u72 72) u76 76),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2550 113),(R (R Z5601 u96 96) u106 106),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7583,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z4231,Z1304,Z1304⟩,⟨Z2045,(R (R Z4957 u12 12) u76 76),Z2045,Z2045⟩,⟨Z2769,Z6080,Z2769,Z2769⟩⟩,⟨⟨Z360,Z3707,Z360,Z360⟩,⟨Z1412,Z4451,Z1412,Z1412⟩,⟨Z2273,(R (R Z5028 u12 12) u76 76),Z2273,Z2273⟩,⟨(R u49 Z2895 49),(R Z6536 u99 99),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z748 u16 16),Z3878,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1557 29),(R Z4668 u106 106),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5381 u84 84),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3042,Z6866,Z3042,Z3042⟩⟩,⟨⟨(R u29 Z1056 29),(R (R Z4071 u12 12) u76 76),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1833,(R Z4846 u72 72),Z1833,Z1833⟩,⟨(R u49 Z2587 49),Z5678,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3209,Z7724,Z3209,Z3209⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u128 Z3304 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R (R Z4100 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z1869 u99 99),(R (R (R Z4910 u12 12) u76 76) u96 96),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨Z2651,(R Z5797 u106 106),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z233 65),Z3540,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1346,(R (R Z4288 u84 84) u106 106),Z1346,Z1346⟩,⟨(R u109 Z2121 109),(R (R Z4979 u12 12) u76 76),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2794,Z6224,Z2794,Z2794⟩⟩,⟨⟨(R Z480 u12 12),Z3760,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1470 29),(R Z4530 u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2319 109),(R (R Z5055 u12 12) u76 76),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2965,(R Z6596 u99 99),Z2965,Z2965⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z3990 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z4706,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2506 113),Z5449,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3072,(R Z7119 u99 99),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3331,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1173 u24 24),(R (R Z4116 u12 12) u76 76),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1948,(R (R Z4927 u12 12) u76 76),Z1948,Z1948⟩,⟨(R u49 Z2682 49),Z5964,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z272,Z3616,Z272,Z272⟩,⟨Z1375,Z4347,Z1375,Z1375⟩,⟨Z2205,(R (R Z4997 u12 12) u76 76),Z2205,Z2205⟩,⟨Z2831,Z6372,Z2831,Z2831⟩⟩,⟨⟨Z550,Z3810,Z550,Z550⟩,⟨(R u93 Z1493 93),Z4568,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R Z5172 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3002,Z6668,Z3002,Z3002⟩⟩,⟨⟨Z959,(R Z4028 u72 72),Z959,Z959⟩,⟨Z1751,(R (R (R (R Z4735 u12 12) u72 72) u76 76) u84 84),Z1751,Z1751⟩,⟨Z2522,(R Z5510 u96 96),Z2522,Z2522⟩,⟨(R u128 Z3090 128),Z7516,(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3413,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),Z4194,(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u84 84) 88) u96 96)⟩,⟨(R u103 Z2013 103),(R (R (R (R Z4945 u12 12) u76 76) u84 84) u106 106),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2747,Z6020,Z2747,Z2747⟩⟩,⟨⟨(R Z325 u39 39),Z3651,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1396,Z4407,Z1396,Z1396⟩,⟨Z2242,(R (R Z5015 u12 12) u76 76),Z2242,Z2242⟩,⟨(R u128 Z2871 128),Z6496,(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z671,Z3855,Z671,Z671⟩,⟨(R u29 Z1510 29),Z4608,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R Z5343 u84 84),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3026,Z6833,Z3026,Z3026⟩⟩,⟨⟨Z998,(R (R Z4056 u12 12) u76 76),Z998,Z998⟩,⟨Z1821,(R (R Z4789 u72 72) u84 84),Z1821,Z1821⟩,⟨(R u113 Z2554 113),Z5613,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7690,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨Z148,Z3495,Z148,Z148⟩,⟨Z1317,Z4240,Z1317,Z1317⟩,⟨Z2049,(R (R Z4962 u12 12) u76 76),Z2049,Z2049⟩,⟨Z2774,Z6120,Z2774,Z2774⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3718,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1417,Z4464,Z1417,Z1417⟩,⟨(R Z2289 u106 106),(R (R (R Z5039 u12 12) u76 76) u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u113 Z2927 113),Z6542,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 Z758 80),Z3882,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1567 29),Z4675,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R Z5387 u84 84),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3046,Z6951,Z3046,Z3046⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z4076 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1837,(R (R Z4855 u72 72) u96 96),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R (R Z5735 u96 96) u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R Z3232 u64 64),(R Z7735 u99 99),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30990 ok30990)
