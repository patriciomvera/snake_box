import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s27594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 794689) (lf 1144052852273938499) (lf 794689) (lf 794689)) (node (lf 4228309039) (lf 9371864833728054919240) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 936845484885409800) (lf 8523604055) (lf 8523604055))) (node (node (lf 7453250302387237781643) (lf 3522881) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 7527082315773431414812) (lf 26941055131685) (lf 26941055131685)) (node (lf 1035945575462789314) (lf 1130511268005314572) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 7231799294908138962958) (lf 15369543845) (lf 15369543845))) (node (node (lf 83418980840616371656237074) (lf 3473789) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 8707854107422429315212) (lf 1130533259848810532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960495) (lf 8560181059691454447664) (lf 7449960495) (lf 7449960495))) (node (node (lf 31337759301641) (lf 819754099167117364) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 138550143057966) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976533143) (lf 1130531063778312272) (lf 122609976533143) (lf 122609976533143)) (lf 16443580601))) (node (node (node (lf 1204363) (lf 3473693) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 7822194189957278826520) (lf 15369347237) (lf 15369347237)) (node (lf 9371810785588483047582) (lf 138552156323916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345474257) (lf 936857579513495560) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 918828891447050372) (lf 3457359) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318390243469) (lf 7896161312436369653788) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 882790748645785614) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 9076689875064563744782) (lf 16577847527) (lf 16577847527))) (node (node (lf 117110136348821) (lf 819738699561877528) (lf 117110136348821) (lf 117110136348821)) (node (lf 64324987297813) (lf 7527172396562072010796) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510223433) (lf 1130538757541249062) (lf 6510223433) (lf 6510223433)) (node (lf 16577880275) (lf 9445624786226239815748) (lf 16577880275) (lf 16577880275))) (node (node (lf 101165338640532) (lf 13087719478) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581241) (lf 8265060178308352278580) (lf 1581241) (lf 1581241)) (node (lf 6510256153) (lf 1130534364192292972) (lf 6510256153) (lf 6510256153)) (lf 70926889558125))) (node (node (node (lf 4630814725) (lf 3211559) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 7822284261949826400280) (lf 15503515783) (lf 15503515783)) (node (lf 1153027620231119024) (lf 16844546056) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1990885) (lf 1108016358136594440) (lf 1990885) (lf 1990885))) (node (node (lf 783713206178758790) (lf 3490139) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 61026184060967) (lf 8264925058224903012382) (lf 61026184060967) (lf 61026184060967)) (node (lf 127557309112516) (lf 1130517865612050452) (lf 127557309112516) (lf 127557309112516)) (node (lf 15638257865) (lf 9445669796933746163734) (lf 15638257865) (lf 15638257865))) (node (node (lf 47832447049751) (lf 963856087936163868) (lf 47832447049751) (lf 47832447049751)) (node (lf 1499191) (lf 7379508373079091216430) (lf 1499191) (lf 1499191)) (node (lf 14430134419) (lf 1153059505128341552) (lf 14430134419) (lf 14430134419)) (node (lf 16980549813) (lf 9076870070726705397868) (lf 16980549813) (lf 16980549813))) (node (node (lf 990878240020267148) (lf 918844286085726280) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 112162400469046) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 792710503452475400) (lf 1827019) (lf 1827019)) (lf 115457101795695841518534718))) (node (node (node (lf 4765048839) (lf 3473717) (lf 4765048839) (lf 4765048839)) (node (lf 127555161342116) (lf 138548666662936) (lf 127555161342116) (lf 127555161342116)) (node (lf 125908377215173) (lf 138004279394312) (lf 125908377215173) (lf 125908377215173)) (node (lf 7047258149) (lf 8707691942095406694412) (lf 7047258149) (lf 7047258149))) (node (node (lf 401417) (lf 3482023) (lf 401417) (lf 401417)) (node (lf 8781505959783715651750) (lf 109961766567966) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344827939109294114947084) (lf 1130533258909286422) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590572) (lf 9445669804630327558180) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 100615985488007) (lf 783720904101576748) (lf 100615985488007) (lf 100615985488007)) (node (lf 135802102669479) (lf 9298023799943902789678) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 1062957274601717828) (lf 990909030104334484) (lf 990909030104334484)) (lf 17114783975)) (node (node (lf 4362330141) (lf 1144026463994478659) (lf 4362330141) (lf 4362330141)) (node (lf 12953559221) (lf 9371864829330008408128) (lf 12953559221) (lf 12953559221)) (node (lf 6241755165) (lf 1062930883167813640) (lf 6241755165) (lf 6241755165)) (lf 17249067233)))) (node (node (node (node (lf 155655) (lf 3293449) (lf 155655) (lf 155655)) (node (lf 1351843) (lf 7526974227183351070744) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 9371909869724328706120) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 891813885987192840) (lf 8523603999) (lf 8523603999))) (node (node (lf 5167620109) (lf 3342661) (lf 5167620109) (lf 5167620109)) (node (lf 26941055082509) (lf 7084369465202851627036) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035945575395639430) (lf 1130533258238197772) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986815079) (lf 9076473702282449567758) (lf 7986815079) (lf 7986815079))) (node (node (lf 99516071190675) (lf 3383707) (lf 99516071190675) (lf 99516071190675)) (node (lf 16308936883) (lf 98967589650476) (lf 16308936883) (lf 16308936883)) (node (lf 7449747471) (lf 1153011674963247140) (lf 7449747471) (lf 7449747471)) (node (lf 140203773452463) (lf 9076861030542101807152) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3825410069) (lf 12080930868) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719513) (lf 7379517383576880857140) (lf 106115288719513) (lf 106115288719513)) (node (lf 999917328870719638) (lf 1130537660848177232) (lf 999917328870719638) (lf 999917328870719638)) (lf 135256306679992))) (node (node (node (lf 1597587) (lf 3408159) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7379481339386699038744) (lf 99517413499013) (lf 99517413499013)) (node (lf 70922862534705) (lf 9298167936022699835476) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564942032) (lf 1098987168514752520) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 2080497675) (lf 3424597) (lf 2080497675) (lf 2080497675)) (node (lf 130304007577741) (lf 117658213859356) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 1062934733740933134) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 7674584206371291693076) (lf 16577781927) (lf 16577781927))) (node (node (lf 7822230218758660702340) (lf 954846689523949592) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101716973740181) (lf 7896125292435443646508) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223437) (lf 828759096714264624) (lf 6510223437) (lf 6510223437)) (node (lf 2007157) (lf 9076861041537218084932) (lf 2007157) (lf 2007157))) (node (node (lf 237595) (lf 918839888039215168) (lf 237595) (lf 237595)) (node (lf 499739) (lf 117659824472116) (lf 499739) (lf 499739)) (node (lf 1549285556453179416) (lf 1108015261108060268) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 114852675792889672121417788))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 11879637157) (lf 9298023787849274884120) (lf 11879637157) (lf 11879637157)) (node (lf 614467) (lf 137998775795720) (lf 614467) (lf 614467)) (node (lf 1990887) (lf 8707502790911056789516) (lf 1990887) (lf 1990887))) (node (node (lf 5435940877) (lf 3162467) (lf 5435940877) (lf 5435940877)) (node (lf 91277957943850287122169870) (lf 98966650126366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15772262603) (lf 1130537656821645332) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 7674638258362913259556) (lf 1925227) (lf 1925227))) (node (node (lf 84023517546408279848181766) (lf 1134992876326379548) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 65424767508519) (lf 7822239238048180518958) (lf 65424767508519) (lf 65424767508519)) (node (lf 7852433477) (lf 1130531062167699512) (lf 7852433477) (lf 7852433477)) (lf 9298262528114529304756)) (node (node (lf 1302559) (lf 963880284506996808) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 123157516910646) (lf 2056347) (lf 2056347)) (node (lf 1728667) (lf 1071933684510195720) (lf 1728667) (lf 1728667)) (lf 9445881521099733975230))) (node (node (node (lf 11208417415) (lf 3178809) (lf 11208417415) (lf 11208417415)) (node (lf 3154485291) (lf 86871887822876) (lf 3154485291) (lf 3154485291)) (node (lf 125907840311429) (lf 138005084798984) (lf 125907840311429) (lf 125907840311429)) (node (lf 7852564549) (lf 9076680866765797359628) (lf 7852564549) (lf 7852564549))) (node (node (lf 1204243) (lf 3162487) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 116558836432926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724082829) (lf 1153006726825377814) (lf 114912724082829) (lf 114912724082829)) (node (lf 130307900154029) (lf 9445615762534310641702) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7895918115861830975622) (lf 963864884029186092) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7010591510958326464662) (lf 9298059828740921819182) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1761367) (lf 1130538759554515012) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 6509813785) (lf 1144030862041055299) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 9298113881832055013440) (lf 12685058221) (lf 12685058221)) (node (lf 16980386013) (lf 891795194289242120) (lf 16980386013) (lf 16980386013)) (lf 17249050817)))) (node (node (node (node (lf 1106053) (lf 3522835) (lf 1106053) (lf 1106053)) (node (lf 1351717) (lf 7084261376612771282968) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 9372081006510169096264) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 1153022668266995720) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293049483) (lf 3293511) (lf 95118293049483) (lf 95118293049483)) (node (lf 90673421184014633310388236) (lf 7527136358968959959068) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 1153006726154289164) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927719) (lf 8781442890692871716878) (lf 7449927719) (lf 7449927719))) (node (node (lf 86321931657349) (lf 3506559) (lf 86321931657349) (lf 86321931657349)) (node (lf 8929043885775664726162) (lf 100067101294636) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12322920488879407054918) (lf 1130511269750145062) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139654017663150) (lf 8781587028970692018232) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 3825410069) (lf 900819991971561526) (lf 3825410069) (lf 3825410069)) (node (lf 12416639129) (lf 8265006135112823734324) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 1153059507275825232) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1024123))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1409359877) (lf 1409359877)) (node (lf 10846928735012479320070) (lf 7084360455804573614104) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691389105) (lf 9372081013107238862932) (lf 106115691389105) (lf 106115691389105)) (node (lf 942181) (lf 1062963868517138440) (lf 942181) (lf 942181))) (node (node (lf 3154370575) (lf 3178841) (lf 3154370575) (lf 3154370575)) (node (lf 8707655931444491223180) (lf 6420241643651337650206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7047028745) (lf 1153059502846640142) (lf 7047028745) (lf 7047028745)) (node (lf 1621353597059760200) (lf 9076861015148939018260) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47830433718291) (lf 1143997876692082712) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025317) (lf 116559775957036) (lf 134702591025317) (lf 134702591025317)) (node (lf 15034097864) (lf 1130517867491098672) (lf 15034097864) (lf 15034097864)) (node (lf 13724936101522781667380) (lf 8781695123058330501190) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1302683) (lf 963875884313002048) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 139650057355316) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 680011) (lf 1130537662861443182) (lf 680011) (lf 680011)) (lf 9445872513900345131196))) (node (node (node (lf 1006706695) (lf 3506477) (lf 1006706695) (lf 1006706695)) (node (lf 15637815463) (lf 7822338305145354944536) (lf 15637815463) (lf 15637815463)) (node (lf 1663171) (lf 138001057775624) (lf 1663171) (lf 1663171)) (node (lf 1925315) (lf 9002677717688710758412) (lf 1925315) (lf 1925315))) (node (node (lf 663567) (lf 3178857) (lf 663567) (lf 663567)) (node (lf 131403519221927) (lf 8264961087021922041886) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 1130494776001740822) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 9445615761434799013924) (lf 15906726059) (lf 15906726059))) (node (node (lf 87421443301511) (lf 864777994370547742) (lf 87421443301511) (lf 87421443301511)) (node (lf 34638307581975) (lf 9297978763947629002798) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974726246480931749908) (lf 1130537659237564472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 69826975162455)) (node (node (lf 122606218043535) (lf 13423370312) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362575917) (lf 139650191573046) (lf 4362575917) (lf 4362575917)) (node (lf 1810525) (lf 882783596853706760) (lf 1810525) (lf 1810525)) (lf 70927023841377))) (node (node (node (lf 1138699) (lf 3359035) (lf 1138699) (lf 1138699)) (node (lf 11745468587) (lf 7084324429206577840156) (lf 11745468587) (lf 11745468587)) (node (lf 8412670170696942895236) (lf 140746079297544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443580645) (lf 9445669791436188024844) (lf 16443580645) (lf 16443580645))) (node (node (lf 12013707411) (lf 3342711) (lf 12013707411) (lf 12013707411)) (node (lf 4362477615) (lf 9298167906335885885470) (lf 4362477615) (lf 4362477615)) (node (lf 130306155323589) (lf 1130504672546062372) (lf 130306155323589) (lf 130306155323589)) (node (lf 1135037413930598604) (lf 8707691961886615994416) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 7896026205551422750854) (lf 1144008871808360492) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 112161863598126) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5839052823) (lf 1130531063107223622) (lf 5839052823) (lf 5839052823)) (lf 17249001717)) (node (node (lf 237593) (lf 1144031961552699459) (lf 237593) (lf 237593)) (node (lf 16980091053) (lf 9371909865326282195008) (lf 16980091053) (lf 16980091053)) (node (lf 14832803997) (lf 891802890870751240) (lf 14832803997) (lf 14832803997)) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 3326231) (lf 1138823) (lf 1138823)) (node (lf 10773348923200854310916) (lf 86871619387416) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17114325175) (lf 117661435084876) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 1071964470836232200) (lf 794719) (lf 794719))) (node (node (lf 112710479093893) (lf 3457357) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318390292621) (lf 9371810766343270563868) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028807) (lf 1130493675953225742) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 8560172033800502018062) (lf 16040927463) (lf 16040927463))) (node (node (lf 117108257235077) (lf 702645109250031640) (lf 117108257235077) (lf 117108257235077)) (node (lf 29140480991253) (lf 8265006130714777223212) (lf 29140480991253) (lf 29140480991253)) (node (lf 12322920488879407022094) (lf 1062940781927301158) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 111830139851395719213236274) (lf 7674737355146901635140) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 3825410057) (lf 954863182198366262) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 7896107282434980642868) (lf 12416622745) (lf 12416622745)) (node (lf 6510272585) (lf 1130537662458789992) (lf 6510272585) (lf 6510272585)) (lf 2089211))) (node (node (node (lf 2483134469) (lf 3260709) (lf 2483134469) (lf 2483134469)) (node (lf 12282355879) (lf 8264961083723387158552) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118384) (lf 138553498501216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 942187) (lf 1071984262045827080) (lf 942187) (lf 942187))) (node (node (lf 86871016292486) (lf 3359067) (lf 86871016292486) (lf 86871016292486)) (node (lf 1433647) (lf 9371720695450234617886) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 1130504671472320532) (lf 128107132035269) (lf 128107132035269)) (node (lf 197919140266056) (lf 7674638250666331865110) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 47830836371475) (lf 864776894858919964) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424759972) (lf 9298167914032467279916) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 1130534360165761072) (lf 14430150867) (lf 14430150867)) (node (lf 16443662549) (lf 9076861048134287851600) (lf 16443662549) (lf 16443662549))) (node (node (lf 1946329101) (lf 12885450816) (lf 1946329101) (lf 1946329101)) (node (lf 2056381) (lf 9371810780636921724982) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 1153055655428358260) (lf 1810635) (lf 1810635)) (lf 2089087))) (node (node (node (lf 2617368583) (lf 3522863) (lf 2617368583) (lf 2617368583)) (node (lf 15637880997) (lf 8265105198911463276568) (lf 15637880997) (lf 15637880997)) (node (lf 97926090784102505085681668) (lf 138001997414408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 7674584201973245181964) (lf 1876069) (lf 1876069))) (node (node (lf 5435924489) (lf 3342697) (lf 5435924489) (lf 5435924489)) (node (lf 96218744414351) (lf 7822284265248361283614) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551661581) (lf 1130512368188047382) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 8707800041680603316260) (lf 1941613) (lf 1941613))) (node (node (lf 118207768879239) (lf 963857187447791646) (lf 118207768879239) (lf 118207768879239)) (node (lf 93696104730988573316399126) (lf 7822284274044454305838) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134705007206597) (lf 891820488761327684) (lf 134705007206597) (lf 134705007206597)) (lf 13798700558169410289718)) (node (node (lf 999903581552459918) (lf 954875276826345539) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8389107765) (lf 7822338327135587500096) (lf 8389107765) (lf 8389107765)) (node (lf 6241820749) (lf 1071934784021839880) (lf 6241820749) (lf 6241820749)) (lf 1729453183732547648))) (node (node (node (lf 11476770955) (lf 3522875) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 7084333436405832597532) (lf 15772016811) (lf 15772016811)) (node (lf 98531217821732469624815622) (lf 1130485979237498892) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676933) (lf 9445831921022773657612) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460911) (lf 9372080983420424912926) (lf 12953460911) (lf 12953460911)) (node (lf 130305886822541) (lf 936838892849070116) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298226494919463764140) (lf 7305793455477668479024) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1677910037) (lf 954858784151855150) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 9371900848231422787630) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038389123694614) (lf 1130537660177088582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 17249001657)) (node (node (lf 794653) (lf 16912769148) (lf 794653) (lf 794653)) (node (lf 4362592311) (lf 138551351017536) (lf 4362592311) (lf 4362592311)) (node (lf 1826911) (lf 891803990382395400) (lf 1826911) (lf 1826911)) (lf 3350935))))) (node (node (node (node (node (lf 155653) (lf 3178761) (lf 155653) (lf 155653)) (node (lf 303139) (lf 5829873772398985314328) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 7896161336625625464904) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1044931877552914440) (lf 6376054815) (lf 6376054815))) (node (node (lf 1155085) (lf 3547567) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 7822230220953321111580) (lf 24741897609229) (lf 24741897609229)) (node (lf 963880284776317062) (lf 1130512367516958732) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 9003074085041038983332) (lf 7305586271203111387150) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 83418980840614172431630340) (lf 3506557) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691405331) (lf 7379508371979579588652) (lf 3691405331) (lf 3691405331)) (node (lf 8707854109071898083468) (lf 1130534359360454692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826438291503) (lf 9445624775231123537968) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1677910025) (lf 864790088998453300) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 139649654702126) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804653068439) (lf 1062963871671484496) (lf 135804653068439) (lf 135804653068439)) (lf 17248886969))) (node (node (node (lf 1335435) (lf 3490077) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 8264916047727113371672) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 139651667968076) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942032) (lf 1044943972181000200) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 918828892453707914) (lf 3539279) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 130304007577765) (lf 116558702215196) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535120437257) (lf 1130511268139532302) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911047) (lf 8707800029585975410702) (lf 16040911047) (lf 16040911047))) (node (node (lf 6641530511650192507012) (lf 864774695835664408) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93091568025198314593337380) (lf 109962706092076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 663625) (lf 1153012774474874918) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 8560226106682844512324) (lf 16577880243) (lf 16577880243))) (node (node (lf 101165338640532) (lf 1135007172595253302) (lf 101165338640532) (lf 101165338640532)) (node (lf 12953526425) (lf 112162266251316) (lf 12953526425) (lf 12953526425)) (node (lf 5704851481) (lf 1099008061853302892) (lf 5704851481) (lf 5704851481)) (lf 68727329366109))) (node (node (node (lf 10000375941) (lf 3260711) (lf 10000375941) (lf 10000375941)) (node (lf 100617059360903) (lf 7896071238244798824472) (lf 100617059360903) (lf 100617059360903)) (node (lf 1153027620096901296) (lf 137998104625160) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876163) (lf 1153055653616320520) (lf 1876163) (lf 1876163))) (node (node (lf 1006739465) (lf 3539291) (lf 1006739465) (lf 1006739465)) (node (lf 61026049810471) (lf 95668115193886) (lf 61026049810471) (lf 61026049810471)) (node (lf 630859) (lf 1130531059751780372) (lf 630859) (lf 630859)) (node (lf 15638241481) (lf 9076861016248450646038) (lf 15638241481) (lf 15638241481))) (node (node (lf 84023517438318590189256710) (lf 10940022812) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796967) (lf 8264952088618760306734) (lf 31339772796967) (lf 31339772796967)) (node (lf 8929188018558074372242) (lf 1130511270958104632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 9076897092324469669996) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282651873428) (lf 918844280247222339) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 9298077847537477845046) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 891789696731021320) (lf 2056415) (lf 2056415)) (lf 140204310388927))) (node (node (node (lf 10134610055) (lf 3359031) (lf 10134610055) (lf 10134610055)) (node (lf 127555698213028) (lf 139648178307096) (lf 127555698213028) (lf 127555698213028)) (node (lf 117111478853765) (lf 129752774836232) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852630117) (lf 8781478918390379118604) (lf 7852630117) (lf 7852630117))) (node (node (lf 663561) (lf 3424627) (lf 663561) (lf 663561)) (node (lf 8781442908838841073806) (lf 8265060166213724373022) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114897932) (lf 1130534358420930582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 9076861023945032040484) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118208171532423) (lf 864785690951942188) (lf 118208171532423) (lf 118208171532423)) (node (lf 135802102669463) (lf 9371810776238875213870) (lf 135802102669463) (lf 135802102669463)) (node (lf 1098999269653364884) (lf 1130533261996294212) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17114783959)) (node (node (lf 6509813789) (lf 963886874261880899) (lf 6509813789) (lf 6509813789)) (node (lf 12953559213) (lf 7896161332227578953792) (lf 12953559213) (lf 12953559213)) (node (lf 8389369885) (lf 1153002877057400840) (lf 8389369885) (lf 8389369885)) (lf 17249067201)))) (node (node (node (node (lf 548871) (lf 3326217) (lf 548871) (lf 548871)) (node (lf 1368227) (lf 8264843990133075312664) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 123158724870216) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 936849882931986440) (lf 15101321431) (lf 15101321431))) (node (node (lf 5167751181) (lf 3162439) (lf 5167751181) (lf 5167751181)) (node (lf 59926672416805) (lf 7822239228152575868956) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646665) (lf 1130534357749841932) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7674584203072756809742) (lf 7047274567) (lf 7047274567))) (node (node (lf 117108257235091) (lf 3408255) (lf 117108257235091) (lf 117108257235091)) (node (lf 12282388627) (lf 9297969755648862617644) (lf 12282388627) (lf 12282388627)) (node (lf 7449698375) (lf 1153059504323035172) (lf 7449698375) (lf 7449698375)) (node (lf 139654017663206) (lf 7305793459875714990136) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 204821) (lf 12080144436) (lf 204821) (lf 204821)) (node (lf 12953526455) (lf 100067638165556) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951382) (lf 1130538760359821392) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 140753999036600))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7527055291976643887128) (lf 125906229502117) (lf 125906229502117)) (node (lf 8657575993) (lf 9371954912317672259668) (lf 8657575993) (lf 8657575993)) (node (lf 140752589668560) (lf 1107994367903711240) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 3154370575) (lf 3359063) (lf 3154370575) (lf 3154370575)) (node (lf 130303739076749) (lf 123155772080156) (lf 130303739076749) (lf 130303739076749)) (node (lf 7047094345) (lf 1130534357884059662) (lf 7047094345) (lf 7047094345)) (node (lf 15503777959) (lf 8707691946493453205524) (lf 15503777959) (lf 15503777959))) (node (node (lf 7822230220957683957892) (lf 963853888912908312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322573461) (lf 8265060173910305767468) (lf 134702322573461) (lf 134702322573461)) (node (lf 123709085556937) (lf 1130504673351368752) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329415221) (lf 9445831951809099235396) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253979) (lf 918839882200670272) (lf 253979) (lf 253979)) (node (lf 1007677) (lf 123157382692916) (lf 1007677) (lf 1007677)) (node (lf 1549291054145536024) (lf 1108015258960576620) (lf 1549291054145536024) (lf 1549291054145536024)) (lf 114852565098911132447113276))) (node (node (node (lf 13221666949) (lf 3375405) (lf 13221666949) (lf 13221666949)) (node (lf 12416508069) (lf 9371810764144247308312) (lf 12416508069) (lf 12416508069)) (node (lf 680003) (lf 137999715434504) (lf 680003) (lf 680003)) (node (lf 1892547) (lf 8781289767206029213708) (lf 1892547) (lf 1892547))) (node (node (lf 122889) (lf 3195235) (lf 122889) (lf 122889)) (node (lf 91277957943850287122137102) (lf 9297969747952281223198) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13758980235) (lf 1130538756333289492) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 7674674287159932289060) (lf 7449976939) (lf 7449976939))) (node (node (lf 87421443301523) (lf 1144000075715338268) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424767508503) (lf 7896026214343152943150) (lf 65424767508503) (lf 65424767508503)) (node (lf 5704818709) (lf 1062950677531951160) (lf 5704818709) (lf 5704818709)) (lf 2023543)) (node (node (lf 2080563215) (lf 13422362659) (lf 2080563215) (lf 2080563215)) (node (lf 9224227824150015983770) (lf 9298167919530025418806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 2056395) (lf 1107962482066030600) (lf 2056395) (lf 2056395)) (lf 9445881521099197104318))) (node (node (node (lf 13355901063) (lf 3211577) (lf 13355901063) (lf 13355901063)) (node (lf 3020251147) (lf 9297870667660967264284) (lf 3020251147) (lf 3020251147)) (node (lf 8412670172896167502018) (lf 138005219033096) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852564517) (lf 9002902897670079692812) (lf 7852564517) (lf 7852564517))) (node (node (lf 1543675923) (lf 3252619) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 9371900839435329765406) (lf 1450033) (lf 1450033)) (node (lf 130305886871749) (lf 1153059503383511062) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590605) (lf 7674737338654227218470) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7896026205551489900690) (lf 11544059948) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653869361651925158) (lf 9371846805035894243374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839151175) (lf 1153059506470518852) (lf 5839151175) (lf 5839151175)) (lf 16577650871)) (node (node (lf 532511) (lf 14362632278) (lf 532511) (lf 532511)) (node (lf 12685058205) (lf 9371900858127027437632) (lf 12685058205) (lf 12685058205)) (node (lf 15101304989) (lf 1071939182068416520) (lf 15101304989) (lf 15101304989)) (lf 141304224555201)))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 7526983234382605828120) (lf 29140078338053) (lf 29140078338053)) (node (lf 17114341567) (lf 116561923440716) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 891820483057057800) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479093899) (lf 3342663) (lf 112710479093899) (lf 112710479093899)) (node (lf 90673421238059478307651596) (lf 7822284264148849655836) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416071) (lf 1153059502712422412) (lf 5436416071) (lf 5436416071)) (node (lf 7986798663) (lf 7674674275065304383502) (lf 7986798663) (lf 7986798663))) (node (node (lf 99516339658901) (lf 3539327) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482805) (lf 9297978762848117375020) (lf 1482805) (lf 1482805)) (node (lf 12322848423588385046542) (lf 1130512369261789222) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139654017630382) (lf 9445669815625443835960) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 3825410057) (lf 900819985864613942) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 105565196386356) (lf 12953526453) (lf 12953526453)) (node (lf 6510272597) (lf 1062977065811017832) (lf 6510272597) (lf 6510272597)) (lf 1040507))) (node (node (node (lf 2483101701) (lf 3178789) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109418018) (lf 7379508360984463310872) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197744817) (lf 123159664394326) (lf 141300197744817) (lf 141300197744817)) (node (lf 827459) (lf 1071971067906097160) (lf 827459) (lf 827459))) (node (node (lf 96217938911371) (lf 3211609) (lf 96217938911371) (lf 96217938911371)) (node (lf 8707709976289488486540) (lf 6641602572536254922782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912455614661) (lf 1130493676355878932) (lf 114912455614661) (lf 114912455614661)) (node (lf 197919140266084) (lf 9445831925420820168724) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 47830836387863) (lf 711654507528044572) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702591025301) (lf 9371900847131911159852) (lf 134702591025301) (lf 134702591025301)) (node (lf 123159329734856) (lf 1130531061630828592) (lf 123159329734856) (lf 123159329734856)) (node (lf 13724904574675183108148) (lf 9076861042636729712710) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269907) (lf 963875879145463872) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 9372080995515052818484) (lf 1564861) (lf 1564861)) (node (lf 104576584825608356753915930) (lf 1130538762373087342) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9445872513900345000124))) (node (node (node (lf 1543577607) (lf 3359023) (lf 1543577607) (lf 1543577607)) (node (lf 15637880999) (lf 112160387203096) (lf 15637880999) (lf 15637880999)) (node (lf 1728707) (lf 107762541953032) (lf 1728707) (lf 1728707)) (node (lf 1925283) (lf 6789077436038792790028) (lf 1925283) (lf 1925283))) (node (node (lf 5436219407) (lf 3211625) (lf 5436219407) (lf 5436219407)) (node (lf 105015240155279) (lf 100066161770526) (lf 105015240155279) (lf 105015240155279)) (node (lf 59928551710789) (lf 1130500273559961622) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 7674737337554715590692) (lf 16040943819) (lf 16040943819))) (node (node (lf 100615985504407) (lf 900806791725080606) (lf 100615985504407) (lf 100615985504407)) (node (lf 65424633159703) (lf 9371765740242601426990) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 1130538758749208632) (lf 134704470319301) (lf 134704470319301)) (lf 69826975162423)) (node (node (lf 855771350710796430) (lf 1135017065582231619) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8389140541) (lf 7822320312737077985344) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 891790796242665480) (lf 6510321749) (lf 6510321749)) (lf 70927023841345))) (node (node (node (lf 1006739467) (lf 3391803) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 7822194192156302082076) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 140754333728776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241477) (lf 9003074034455920082956) (lf 15638241477) (lf 15638241477))) (node (node (lf 14161191059) (lf 3449251) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 9371954882630858309662) (lf 4362477613) (lf 4362477613)) (node (lf 114912724033677) (lf 1130511269615927332) (lf 114912724033677) (lf 114912724033677)) (node (lf 1135037413930598572) (lf 9002839867066505691184) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 8265096203806836424750) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7986667543) (lf 1062958374113345606) (lf 7986667543) (lf 7986667543)) (lf 16577896681)) (node (node (lf 4362313753) (lf 15033720928) (lf 4362313753) (lf 4362313753)) (node (lf 16980091037) (lf 123158187999296) (lf 16980091037) (lf 16980091037)) (node (lf 16980353229) (lf 936838887815544840) (lf 16980353229) (lf 16980353229)) (lf 3195139)))) (node (node (node (node (lf 1204359) (lf 3375389) (lf 1204359) (lf 1204359)) (node (lf 10773348927598900822020) (lf 9371657641756916432920) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819226783) (lf 123158993305676) (lf 12819226783) (lf 12819226783)) (node (lf 794705) (lf 1098986069003108360) (lf 794705) (lf 794705))) (node (node (lf 112711552966797) (lf 3490125) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 109961632350236) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899528713) (lf 1130494775464869902) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 8781532962685419290638) (lf 16577798375) (lf 16577798375))) (node (node (lf 117110136316053) (lf 711652308504789016) (lf 117110136316053) (lf 117110136316053)) (node (lf 31339638464533) (lf 105564659515436) (lf 31339638464533) (lf 31339638464533)) (node (lf 1712209) (lf 1130533259983028262) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 8560181070686570725444) (lf 16577896691) (lf 16577896691))) (node (node (lf 101715094462613) (lf 12214255651) (lf 101715094462613) (lf 101715094462613)) (node (lf 1515701) (lf 109963242962996) (lf 1515701) (lf 1515701)) (node (lf 6510272537) (lf 1130538761970434152) (lf 6510272537) (lf 6510272537)) (lf 2056435))) (node (node (node (lf 4630618117) (lf 3309861) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 100065759117336) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595545776) (lf 139653010145376) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 106994141370981130044981282) (lf 1153049056546455560) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 95667109314694) (lf 3391835) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189349415) (lf 6715398556030482104350) (lf 26941189349415) (lf 26941189349415)) (node (lf 114362699792580) (lf 882786895388696596) (lf 114362699792580) (lf 114362699792580)) (node (lf 197919140249672) (lf 8781478923887937257494) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 47832446984211) (lf 900805692213452828) (lf 47832446984211) (lf 47832446984211)) (node (lf 9002857885867424759956) (lf 9371954890327439704108) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 1130537658700693552) (lf 16309199059) (lf 16309199059)) (node (lf 16443662517) (lf 9445795929609149972560) (lf 16443662517) (lf 16443662517))) (node (node (lf 85837127663780156267462668) (lf 13087801408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 7896107283534492270646) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 1153059509691744372) (lf 2056413) (lf 2056413)) (lf 70927023792239))) (node (node (node (lf 4764852231) (lf 3375413) (lf 4764852231) (lf 4764852231)) (node (lf 15637881009) (lf 117657945423896) (lf 15637881009) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 114359611817992) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 9445471633052583362572) (lf 7315726437) (lf 7315726437))) (node (node (lf 401421) (lf 3195245) (lf 401421) (lf 401421)) (node (lf 131403384971407) (lf 8265006123018195828766) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947140) (lf 1130517865746268182) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478765) (lf 8781587017975575740452) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 118209782161559) (lf 10940039198) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669491) (lf 7896071250339426730030) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510330671253) (lf 1130512371275055172) (lf 121510330671253) (lf 121510330671253)) (lf 17114783987)) (node (node (lf 8191210140077751713934) (lf 963882476215304259) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094009373) (lf 8265060184905422045248) (lf 4094009373) (lf 4094009373)) (node (lf 8389369941) (lf 1152999578522468360) (lf 8389369941) (lf 8389369941)) (lf 17249067261))) (node (node (node (lf 13624254603) (lf 3350935) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 7895990175650529263644) (lf 15771984011) (lf 15771984011)) (node (lf 118210990497927) (lf 1130494775330652172) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 5534689832924518449166) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 12953460909) (lf 7822203208151649861676) (lf 12953460909) (lf 12953460909)) (node (lf 8707854109071898132676) (lf 1130517866685792292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135037413527748780) (lf 7674728336952530599984) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1677910025) (lf 11678277678) (lf 1677910025) (lf 1677910025)) (node (lf 1405154423445291032) (lf 117659421818926) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 135804116164807) (lf 1130538759688732742) (lf 135804116164807) (lf 135804116164807)) (lf 16577798329)) (node (node (lf 532505) (lf 16912449603) (lf 532505) (lf 532505)) (node (lf 4362592303) (lf 139650862661696) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 1153012772662198280) (lf 8523620447) (lf 8523620447)) (lf 3449251))))) (node (node (node (node (node (lf 286725) (lf 3211529) (lf 286725) (lf 286725)) (node (lf 319523) (lf 6641530511643681980440) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 116561655005256) (lf 8523341879) (lf 8523341879)) (node (lf 1040479) (lf 1153018270220419080) (lf 1040479) (lf 1040479))) (node (node (lf 3020005387) (lf 3195205) (lf 3020005387) (lf 3020005387)) (node (lf 59926403964965) (lf 98966515908636) (lf 59926403964965) (lf 59926403964965)) (node (lf 1035937878814244998) (lf 1130531059214909452) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892455) (lf 7674521152677973508110) (lf 1892455) (lf 1892455))) (node (node (lf 83418980840616371656237060) (lf 3539325) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12282405043) (lf 7822230229749414133804) (lf 12282405043) (lf 12282405043)) (node (lf 7449747527) (lf 1130537657895387172) (lf 7449747527) (lf 7449747527)) (node (lf 8523735087) (lf 8781587024572645507120) (lf 8523735087) (lf 8523735087))) (node (node (lf 3825410071) (lf 900818892459933748) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 9372080992216517935150) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1130533262801600592) (lf 135804116066455) (lf 135804116066455)) (lf 140753999134952))) (node (node (node (lf 1597579) (lf 3522845) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 94568200896536) (lf 15369412773) (lf 15369412773)) (node (lf 35738222010417) (lf 117661971955796) (lf 35738222010417) (lf 35738222010417)) (node (lf 123709958095056) (lf 1062958370958917640) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 918828892453707908) (lf 3375445) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 103915728511117) (lf 9298113862040845713436) (lf 103915728511117) (lf 103915728511117)) (node (lf 7047028805) (lf 1130512367651176462) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 9002947934765865107470) (lf 16040911015) (lf 16040911015))) (node (node (lf 7822122132367603810436) (lf 900803493190197272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93091568025198314593337364) (lf 9371846803936382615596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 794705) (lf 1153059504457252902) (lf 794705) (lf 794705)) (node (lf 16309182643) (lf 9445669822222513602628) (lf 16309182643) (lf 16309182643))) (node (node (lf 12349284502) (lf 900825483422752832) (lf 12349284502) (lf 12349284502)) (node (lf 1515673) (lf 116560312827956) (lf 1515673) (lf 1515673)) (node (lf 6510157849) (lf 1130537662727225452) (lf 6510157849) (lf 6510157849)) (lf 68727329366077))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 127005875364007) (lf 8265006119719660945432) (lf 127005875364007) (lf 127005875364007)) (node (lf 565315) (lf 137998238859272) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 6493893502061884063756) (lf 1876131) (lf 1876131))) (node (node (lf 122893) (lf 3318163) (lf 122893) (lf 122893)) (node (lf 61026049777679) (lf 7084360459103108497438) (lf 61026049777679) (lf 61026049777679)) (node (lf 876619) (lf 1062934734143586324) (lf 876619) (lf 876619)) (node (lf 1908965) (lf 7674593222366639472676) (lf 1908965) (lf 1908965))) (node (node (lf 84023517546408279848181778) (lf 10469531676) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 34638441930791) (lf 98967723868206) (lf 34638441930791) (lf 34638441930791)) (node (lf 1744981) (lf 1130512370469748792) (lf 1744981) (lf 1744981)) (node (lf 16443547829) (lf 9445840980998586548332) (lf 16443547829) (lf 16443547829))) (node (node (lf 990895282651873420) (lf 954873077803057219) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056371) (lf 116560447045686) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 936825693675814920) (lf 1728715) (lf 1728715)) (lf 9445881521099734106334))) (node (node (node (lf 11208351879) (lf 3408183) (lf 11208351879) (lf 11208351879)) (node (lf 127555698294950) (lf 7084261378811794538524) (lf 127555698294950) (lf 127555698294950)) (node (lf 125908377247941) (lf 138004547862536) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693637) (lf 9445561705045130936332) (lf 7315693637) (lf 7315693637))) (node (node (lf 5436219401) (lf 3195253) (lf 5436219401) (lf 5436219401)) (node (lf 8781505959783715651726) (lf 112160789856286) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082885) (lf 1130537656955863062) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127639757) (lf 6789194543922755797030) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 118209782210711) (lf 918828892922937388) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418967) (lf 7896107279136445759534) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098995421161226388) (lf 1130534361507938372) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783927)) (node (node (lf 253977) (lf 14228414548) (lf 253977) (lf 253977)) (node (lf 12953559197) (lf 8265096213702441074752) (lf 12953559197) (lf 12953559197)) (node (lf 15101305045) (lf 747680004065902600) (lf 15101305045) (lf 15101305045)) (lf 141304358772929)))) (node (node (node (node (lf 155659) (lf 3457291) (lf 155659) (lf 155659)) (node (lf 1400995) (lf 85772107743256) (lf 1400995) (lf 1400995)) (node (lf 12953575607) (lf 138551887888456) (lf 12953575607) (lf 12953575607)) (node (lf 17114603743) (lf 1062950674377408520) (lf 17114603743) (lf 17114603743))) (node (node (lf 42334217805837) (lf 3211591) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926403915789) (lf 100066027552796) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1130537656284774412) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 7674638246268285353998) (lf 7047274535) (lf 7047274535))) (node (node (lf 99516339626131) (lf 3441023) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308953267) (lf 7822239236948668891180) (lf 16308953267) (lf 16308953267)) (node (lf 7449862215) (lf 1130500274633703462) (lf 7449862215) (lf 7449862215)) (node (lf 1144045712696983726) (lf 9445615772429915291704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 31337759285257) (lf 1135006073083625524) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 9297978767246163886132) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 1153035862406725659) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140753864818872))) (node (node (node (lf 1089541) (lf 3473695) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8264925054926368129048) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8657575985) (lf 138552693194836) (lf 8657575985) (lf 8657575985)) (node (lf 140752589652176) (lf 1153030364848504840) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 253967) (lf 3408215) (lf 253967) (lf 253967)) (node (lf 6936768500368374268044) (lf 138548935098396) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436416009) (lf 1130538755930636302) (lf 5436416009) (lf 5436416009)) (node (lf 9076870068535266164902) (lf 8707800032884510294036) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7822230220957885309060) (lf 10939990040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 103916265447573) (lf 112161729380396) (lf 103916265447573) (lf 103916265447573)) (node (lf 14027423944) (lf 1130511270421233712) (lf 14027423944) (lf 14027423944)) (node (lf 64329148440629) (lf 8560226107782356140102) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 221203) (lf 954868685058244672) (lf 221203) (lf 221203)) (node (lf 417835) (lf 9371954894725486215220) (lf 417835) (lf 417835)) (node (lf 1549291054011318296) (lf 1130538762238869612) (lf 1549291054011318296) (lf 1549291054011318296)) (lf 141304224719085))) (node (node (node (lf 13221798021) (lf 3391789) (lf 13221798021) (lf 13221798021)) (node (lf 15637733541) (lf 7896107267041817853976) (lf 15637733541) (lf 15637733541)) (node (lf 1614019) (lf 137999849668616) (lf 1614019) (lf 1614019)) (node (lf 1892515) (lf 5534689831825006821388) (lf 1892515) (lf 1892515))) (node (node (lf 3288457225) (lf 3309923) (lf 3288457225) (lf 3288457225)) (node (lf 97318524510351) (lf 9371756724247253647390) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772246155) (lf 1153059503249293332) (lf 15772246155) (lf 15772246155)) (node (lf 16040960235) (lf 7305793448880598712356) (lf 16040960235) (lf 16040960235))) (node (node (lf 100615582834835) (lf 774706001822973982) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 8264961095818015064110) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852433429) (lf 1130533261190987832) (lf 7852433429) (lf 7852433429)) (lf 69826975260759)) (node (node (lf 86441664369572064459407374) (lf 13423108168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1548349) (lf 9371954895824997842998) (lf 1548349) (lf 1548349)) (node (lf 1663131) (lf 1152998479010824200) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054))) (node (node (node (lf 13356032135) (lf 3277113) (lf 13356032135) (lf 13356032135)) (node (lf 7181017131) (lf 9371657643955939688476) (lf 7181017131) (lf 7181017131)) (node (lf 7822338331541218279556) (lf 140746078511112) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6778560549) (lf 9445624755439914237964) (lf 6778560549) (lf 6778560549))) (node (node (lf 82814444134824463330082835) (lf 3277175) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737416622125) (lf 117658348077086) (lf 35737416622125) (lf 35737416622125)) (node (lf 112713566560397) (lf 1130494776941264932) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590573) (lf 9445669805729839185958) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7896026202252887867526) (lf 11543273516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 7822338317239982850094) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376054855) (lf 1130517868967493702) (lf 6376054855) (lf 6376054855)) (lf 140204310192311)) (node (node (lf 794655) (lf 14362001475) (lf 794655) (lf 794655)) (node (lf 16980091061) (lf 8265105220901695832128) (lf 16980091061) (lf 16980091061)) (node (lf 14832804045) (lf 1153003976569045000) (lf 14832804045) (lf 14832804045)) (lf 17248821441)))) (node (node (node (node (lf 1204357) (lf 3162391) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 7895918115857467949080) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819292335) (lf 9298113888429124780108) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 936856480001851400) (lf 17114587295) (lf 17114587295))) (node (node (lf 112711552835723) (lf 3375437) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 7896071240443822080028) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729796874311) (lf 1130484879860072462) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798631) (lf 8781478919489890746382) (lf 7986798631) (lf 7986798631))) (node (node (lf 117108525703317) (lf 3178881) (lf 117108525703317) (lf 117108525703317)) (node (lf 31339638579237) (lf 7822284272944942678060) (lf 31339638579237) (lf 31339638579237)) (node (lf 12322920481182422974478) (lf 1130517866820010022) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1144045712696983726) (lf 9076861034940148318264) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 204809) (lf 900827140072210486) (lf 204809) (lf 204809)) (node (lf 106115288703129) (lf 9298023803242437673012) (lf 106115288703129) (lf 106115288703129)) (node (lf 5839167561) (lf 1130533264412213352) (lf 5839167561) (lf 5839167561)) (lf 1007731))) (node (node (node (lf 4630585349) (lf 3195173) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 7822230218754297856024) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197728433) (lf 138552827412566) (lf 141300197728433) (lf 141300197728433)) (node (lf 827427) (lf 1098992666072973320) (lf 827427) (lf 827427))) (node (node (lf 96217938911367) (lf 3277145) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709974640019669132) (lf 7084324430306089467934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 1130494775867523092) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 7674584207470803320854) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 47832447000599) (lf 819740898585133084) (lf 47832447000599) (lf 47832447000599)) (node (lf 134702322458773) (lf 117659287601196) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 1062946279485440048) (lf 5839167571) (lf 5839167571)) (node (lf 13724936101521842143284) (lf 9445831952908610863174) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1269899) (lf 12885426211) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 8265006136212335362102) (lf 1548467) (lf 1548467)) (node (lf 1827037) (lf 1153059509289091182) (lf 1827037) (lf 1827037)) (lf 9445872513899808129212))) (node (node (node (lf 2617319431) (lf 3408175) (lf 2617319431) (lf 2617319431)) (node (lf 12416589989) (lf 9298077831044803428376) (lf 12416589989) (lf 12416589989)) (node (lf 1613893) (lf 138001863180296) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 8707538819708075819020) (lf 1990819) (lf 1990819))) (node (node (lf 106505) (lf 3260777) (lf 106505) (lf 106505)) (node (lf 131404458762415) (lf 9371765731446508404766) (lf 131404458762415) (lf 131404458762415)) (node (lf 59928820162629) (lf 1130504671606538262) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 9445624768634053771300) (lf 16040943787) (lf 16040943787))) (node (node (lf 118208171548823) (lf 918821190502998046) (lf 118208171548823) (lf 118208171548823)) (node (lf 93696104730989123407855654) (lf 7379562416274619760686) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 1153059505665212472) (lf 117112149942421) (lf 117112149942421)) (lf 69826975031351)) (node (node (lf 999886538786652302) (lf 1144024264971190339) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074925) (lf 109964048269376) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 936826793187459080) (lf 6510321741) (lf 6510321741)) (lf 70927023611969))) (node (node (node (lf 80396297311661228071944203) (lf 3473723) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 15772000427) (lf 7895981168451274506268) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 698136016963354636) (lf 1630279) (lf 1630279)) (node (lf 15638241445) (lf 9076861010750892507148) (lf 15638241445) (lf 15638241445))) (node (node (lf 12013723795) (lf 3187075) (lf 12013723795) (lf 12013723795)) (node (lf 11879702701) (lf 138549069316126) (lf 11879702701) (lf 11879702701)) (node (lf 130306155323533) (lf 891802896575283236) (lf 130306155323533) (lf 130306155323533)) (node (lf 1067481769849749676) (lf 9076626843361478115376) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13745439023113) (lf 819750794189783086) (lf 13745439023113) (lf 13745439023113)) (node (lf 1515577) (lf 116559910174766) (lf 1515577) (lf 1515577)) (node (lf 65426781003799) (lf 1130533262130511942) (lf 65426781003799) (lf 65426781003799)) (lf 16577896633)) (node (node (lf 6509797401) (lf 15033172035) (lf 6509797401) (lf 6509797401)) (node (lf 9298023808193998979228) (lf 9298167925027583557696) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 14832738461) (lf 1153011673150554120) (lf 14832738461) (lf 14832738461)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 3391773) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 7084324427007554584600) (lf 12148121765) (lf 12148121765)) (node (lf 17114325167) (lf 9298167931624653324364) (lf 17114325167) (lf 17114325167)) (node (lf 1056865) (lf 1107993268392067080) (lf 1056865) (lf 1056865))) (node (node (lf 774704907278172292) (lf 3359055) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130303739125901) (lf 7896125283639350624284) (lf 130303739125901) (lf 130303739125901)) (node (lf 57729259986953) (lf 1130500273023090702) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 9445615749340171108366) (lf 15638257863) (lf 15638257863))) (node (node (lf 99516339626117) (lf 774702703288090648) (lf 99516339626117) (lf 99516339626117)) (node (lf 64325255864357) (lf 9298023798844391161900) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223437) (lf 1130534359494672422) (lf 6510223437) (lf 6510223437)) (node (lf 16443662547) (lf 8781541999571487998020) (lf 16443662547) (lf 16443662547))) (node (node (lf 101165338640532) (lf 12215148598) (lf 101165338640532) (lf 101165338640532)) (node (lf 12416622745) (lf 9371846808334429126708) (lf 12416622745) (lf 12416622745)) (node (lf 5839069209) (lf 1153059508886437992) (lf 5839069209) (lf 5839069209)) (lf 2056427))) (node (node (node (lf 2483200005) (lf 3326245) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 7379562404179991855128) (lf 12282290311) (lf 12282290311)) (node (lf 1153027620231151800) (lf 9372081019704308629600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892581) (lf 1108015258624950280) (lf 1892581) (lf 1892581))) (node (node (lf 95668115988618) (lf 3440987) (lf 95668115988618) (lf 95668115988618)) (node (lf 61026184060971) (lf 7084333437505344225310) (lf 61026184060971) (lf 61026184060971)) (node (lf 127556839325892) (lf 1130511268542185492) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638257865) (lf 9445615753738217619478) (lf 15638257865) (lf 15638257865))) (node (node (lf 30238650327047) (lf 918820090991370268) (lf 30238650327047) (lf 30238650327047)) (node (lf 9002839869819446395028) (lf 139649520484396) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 1130538758212337712) (lf 14295916691) (lf 14295916691)) (node (lf 16980549861) (lf 9445831958406169002064) (lf 16980549861) (lf 16980549861))) (node (node (lf 103914386137229) (lf 1144019869408149568) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564843) (lf 109963377180726) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 1153059509825962102) (lf 1810587) (lf 1810587)) (lf 115457138711704186634616894))) (node (node (node (lf 2617434119) (lf 3391797) (lf 2617434119) (lf 2617434119)) (node (lf 101166882275492) (lf 123155503644696) (lf 101166882275492) (lf 101166882275492)) (node (lf 97926681115941660810297348) (lf 138002668584968) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9445480640251838119948) (lf 7852597349) (lf 7852597349))) (node (node (lf 663565) (lf 3244397) (lf 663565) (lf 663565)) (node (lf 131403384938639) (lf 105563719991326) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344237589254090412032012) (lf 1130531059885998102) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429613) (lf 9002947946860493013028) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 100615985488019) (lf 10603749406) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015777091751) (lf 8265006131814288850990) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470204565) (lf 1130517868833275972) (lf 134704470204565) (lf 134704470204565)) (lf 16577880279)) (node (node (lf 2080612377) (lf 13690830915) (lf 2080612377) (lf 2080612377)) (node (lf 8389107757) (lf 112163071557696) (lf 8389107757) (lf 8389107757)) (node (lf 6241820701) (lf 675621309442588680) (lf 6241820701) (lf 6241820701)) (lf 141304359002337))) (node (node (node (lf 11476787339) (lf 3375425) (lf 11476787339) (lf 11476787339)) (node (lf 8633859947400709554314) (lf 95667980976156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 127007083520135) (lf 1130500272888872972) (lf 127007083520135) (lf 127007083520135)) (node (lf 16443547845) (lf 8781316789903305113614) (lf 16443547845) (lf 16443547845))) (node (node (lf 46732801155093) (lf 3416479) (lf 46732801155093) (lf 46732801155093)) (node (lf 105564995961004) (lf 8264925065921484406828) (lf 105564995961004) (lf 105564995961004)) (node (lf 8707800064226900869260) (lf 1130531060825522212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 9445615768031868780592) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 11677491246) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331224) (lf 123156980039726) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 118211661586583) (lf 1153059506604736582) (lf 118211661586583) (lf 118211661586583)) (lf 17248985321)) (node (node (lf 794649) (lf 17046986878) (lf 794649) (lf 794649)) (node (lf 4362592287) (lf 9372081002112122585152) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 882802288551657480) (lf 6510338079) (lf 6510338079)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3260681) (lf 548869) (lf 548869)) (node (lf 352291) (lf 7084252369413516525592) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 9298122893429356281928) (lf 4228243487) (lf 4228243487)) (node (lf 778271) (lf 882806686598234120) (lf 778271) (lf 778271))) (node (node (lf 3020136461) (lf 3293509) (lf 3020136461) (lf 3020136461)) (node (lf 33538393350181) (lf 9297969746852769595420) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466154191170060422) (lf 1062934733606715404) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 8559964868217642598414) (lf 7449944167) (lf 7449944167))) (node (node (lf 86321931657363) (lf 3359103) (lf 86321931657363) (lf 86321931657363)) (node (lf 12148170899) (lf 8264952087519248678956) (lf 12148170899) (lf 12148170899)) (node (lf 5436399631) (lf 1130538757407031332) (lf 5436399631) (lf 5436399631)) (node (lf 140203773485231) (lf 9076734929752535203888) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1677893641) (lf 963869282075697204) (lf 1677893641) (lf 1677893641)) (node (lf 12953526455) (lf 7084369478396991160372) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553951430) (lf 1130534362313244752) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140753999134904))) (node (node (node (lf 1335443) (lf 3359007) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 7084333434206809341976) (lf 15369281669) (lf 15369281669)) (node (lf 4362543153) (lf 123159530176596) (lf 4362543153) (lf 4362543153)) (node (lf 140752589668572) (lf 1071965570347876360) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1171471) (lf 3391829) (lf 1171471) (lf 1171471)) (node (lf 130304812916909) (lf 9371900838335818137628) (lf 130304812916909) (lf 130304812916909)) (node (lf 4899512329) (lf 1130531059349127182) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 9076861011850404134926) (lf 16577781959) (lf 16577781959))) (node (node (lf 7822230220957885309074) (lf 918817891968114712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 93091568025196665124454420) (lf 7822338316140471222316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5436448841) (lf 828759092217905179) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 9445777908613570691140) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12349284500) (lf 900827140743299136) (lf 12349284500) (lf 12349284500)) (node (lf 499755) (lf 9298113875234985246772) (lf 499755) (lf 499755)) (node (lf 1549291054145634376) (lf 1108015258624950299) (lf 1549291054145634376) (lf 1549291054145634376)) (lf 114852675792889672658288700))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 105563317338136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 581699) (lf 137998641561608) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 7674485122781442850828) (lf 1925351) (lf 1925351))) (node (node (lf 3288457229) (lf 3514795) (lf 3288457229) (lf 3288457229)) (node (lf 91276186993368266130636814) (lf 7527082316872943042590) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 614411) (lf 1130534358286712852) (lf 614411) (lf 614411)) (node (lf 1908937) (lf 6789194542823244169252) (lf 1908937) (lf 1908937))) (node (node (lf 84023517546404981246148614) (lf 1134996726765027356) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772698647) (lf 7084369475098456277038) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820741) (lf 1130517868027969592) (lf 6241820741) (lf 6241820741)) (lf 16443416757)) (node (node (lf 8117414155484147122316) (lf 963880277192015939) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 117659958689846) (lf 2056363) (lf 2056363)) (node (lf 2056403) (lf 1062926485121237000) (lf 2056403) (lf 2056403)) (lf 9445881521099734106302))) (node (node (node (lf 13355835527) (lf 3424567) (lf 13355835527) (lf 13355835527)) (node (lf 127555698294948) (lf 8264852999531353325596) (lf 127555698294948) (lf 127555698294948)) (node (lf 117111747289221) (lf 138004682096648) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315693605) (lf 7305793435686459179020) (lf 7315693605) (lf 7315693605))) (node (node (lf 663601) (lf 3277173) (lf 663601) (lf 663601)) (node (lf 8781505959783715618958) (lf 9371864810638310735902) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130306155323595) (lf 1130538756467507222) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127639725) (lf 9445561719338782097446) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 6715326495144419672198) (lf 954857684640227372) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135801968320663) (lf 109962840309806) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269653250196) (lf 1130537660042870852) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 16577781975)) (node (node (lf 4362330137) (lf 14227767363) (lf 4362330137) (lf 4362330137)) (node (lf 16980123837) (lf 116561118134336) (lf 16980123837) (lf 16980123837)) (node (lf 15101305037) (lf 828744798566531080) (lf 15101305037) (lf 15101305037)) (lf 17249050849)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244301) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1466531) (lf 9371648634557661675544) (lf 1466531) (lf 1466531)) (node (lf 12953575599) (lf 139651399532616) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 1071957873766367240) (lf 15101321375) (lf 15101321375))) (node (node (lf 81000834017453136196747268) (lf 3260743) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 90671650296583557193433100) (lf 7379562406379015110684) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 1130538755796418572) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 8707655914397899292686) (lf 7986864231) (lf 7986864231))) (node (node (lf 117108525670547) (lf 3473791) (lf 117108525670547) (lf 117108525670547)) (node (lf 16308920467) (lf 8264961094718503436332) (lf 16308920467) (lf 16308920467)) (node (lf 7449665551) (lf 1130504672680280102) (lf 7449665551) (lf 7449665551)) (node (lf 131407344877742) (lf 8707800052675719594040) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677893641) (lf 1144013269854871604) (lf 1677893641) (lf 1677893641)) (node (lf 1515703) (lf 7527136372163099492404) (lf 1515703) (lf 1515703)) (node (lf 1108007568553853078) (lf 1153035864219058256) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2056315))) (node (node (node (lf 872488965) (lf 3490079) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 95667712540696) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 139652204838996) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843877) (lf 1044949469739221000) (lf 843877) (lf 843877))) (node (node (lf 385039) (lf 3424599) (lf 385039) (lf 385039)) (node (lf 8707709976289488486564) (lf 139648446742556) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 1153006726288506894) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 9445669795834234535956) (lf 1908841) (lf 1908841))) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8265096202707324796972) (lf 101716973625493) (lf 101716973625493)) (node (lf 15034097868) (lf 1130512369932877872) (lf 15034097868) (lf 15034097868)) (node (lf 68727329169461) (lf 9445669823322025230406) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 954868679756505152) (lf 1286299) (lf 1286299)) (node (lf 352283) (lf 138550545711156) (lf 352283) (lf 352283)) (node (lf 761931) (lf 1153059509154873452) (lf 761931) (lf 761931)) (lf 9445872513900345131228))) (node (node (node (lf 1105927) (lf 3457325) (lf 1105927) (lf 1105927)) (node (lf 12416589991) (lf 109961363914776) (lf 12416589991) (lf 12416589991)) (node (lf 1630403) (lf 138000520839176) (lf 1630403) (lf 1630403)) (node (lf 1990891) (lf 8707529812508821061644) (lf 1990891) (lf 1990891))) (node (node (lf 5435940873) (lf 3342691) (lf 5435940873) (lf 5435940873)) (node (lf 97318524477583) (lf 7084369466302363254814) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 1130493676490096662) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906726091) (lf 7674728330355460833316) (lf 15906726091) (lf 15906726091))) (node (node (lf 118207768879251) (lf 810734798842003486) (lf 118207768879251) (lf 118207768879251)) (node (lf 65424633258023) (lf 100067235512366) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135043605) (lf 1130534360702631992) (lf 64327135043605) (lf 64327135043605)) (lf 69826975260727)) (node (node (lf 105014031999119) (lf 13422362691) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575925) (lf 138550679928886) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956932425629850) (lf 792711602964119560) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2105473))) (node (node (node (lf 9740205143286557491204) (lf 3326265) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 90068884478223274941366282) (lf 6641602571436743295004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412634141899923931268) (lf 140747891277832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906709733) (lf 8707800028486463782924) (lf 15906709733) (lf 15906709733))) (node (node (lf 10134659219) (lf 3309943) (lf 10134659219) (lf 10134659219)) (node (lf 3288719405) (lf 123155906297886) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 1130500274499485732) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104127393965) (lf 9076861025044543668262) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7896026205551489900678) (lf 1135001675037114412) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 8265060175009817395246) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667591) (lf 1044943975603830854) (lf 7986667591) (lf 7986667591)) (lf 9372058511608756486326)) (node (node (lf 6510092319) (lf 1135024762163740739) (lf 6510092319) (lf 6510092319)) (node (lf 12684992669) (lf 117660629778496) (lf 12684992669) (lf 12684992669)) (node (lf 16980353237) (lf 882795691481792520) (lf 16980353237) (lf 16980353237)) (lf 1157564759124213952)))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 1335429) (lf 1335429)) (node (lf 10773348927599370608674) (lf 8264852997332330070040) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12819292319) (lf 9371900864724097204300) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1044942872669356040) (lf 1843297) (lf 1843297))) (node (node (lf 95118293049477) (lf 3391821) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390292645) (lf 105563585773596) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453641) (lf 1130485979371716622) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 7305793436785970806798) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516071190661) (lf 734172511369134104) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339638579221) (lf 7896071249239915102252) (lf 31339638579221) (lf 31339638579221)) (node (lf 12322920488879407054862) (lf 1130531060959739942) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7986913395) (lf 9445831945212029468728) (lf 7986913395) (lf 7986913395))) (node (node (lf 466969) (lf 918834384642531382) (lf 466969) (lf 466969)) (node (lf 12953526453) (lf 9371810779537410097204) (lf 12953526453) (lf 12953526453)) (node (lf 5839167513) (lf 1130534363923857512) (lf 5839167513) (lf 5839167513)) (lf 2072827))) (node (node (node (lf 1409392645) (lf 3227941) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 98966247473176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197695665) (lf 139652339056726) (lf 141300197695665) (lf 141300197695665)) (node (lf 942183) (lf 1153035862406725640) (lf 942183) (lf 942183))) (node (node (lf 783713206178758790) (lf 3342681) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707709976289488437388) (lf 94568603549726) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 1130500273425743892) (lf 128107132035271) (lf 128107132035271)) (node (lf 1621353597059760200) (lf 7305658333195195957270) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 30238650327059) (lf 864780749122306076) (lf 30238650327059) (lf 30238650327059)) (node (lf 6936804533563976614036) (lf 123156845821996) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 7718232147) (lf 1130533260654116912) (lf 7718232147) (lf 7718232147)) (node (lf 16980549875) (lf 9445777915210640457808) (lf 16980549875) (lf 16980549875))) (node (node (lf 1286173) (lf 12886237248) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 105565330604086) (lf 1548459) (lf 1548459)) (node (lf 1810643) (lf 1130538762775740532) (lf 1810643) (lf 1810643)) (lf 9335178535360133824700))) (node (node (node (lf 4764803079) (lf 3457327) (lf 4764803079) (lf 4764803079)) (node (lf 15637815461) (lf 116558433779736) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943860034904130) (lf 108862053597192) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 9445408582657800060940) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 3288440841) (lf 3309929) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221903) (lf 7527136360068471586846) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388872717) (lf 1130511268676403222) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224444023324234301610) (lf 8560226089090658467876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 100615582834823) (lf 954849988058832926) (lf 100615582834823) (lf 100615582834823)) (node (lf 93696104730989123407855638) (lf 7527136368864564609070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704470319253) (lf 891820483057057819) (lf 134704470319253) (lf 134704470319253)) (lf 13798732086116386390102)) (node (node (lf 999903581552459926) (lf 1144024269602144328) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4094074909) (lf 9298059838636526469184) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1062927584632881160) (lf 8389402717) (lf 8389402717)) (lf 70926889394241))) (node (node (node (lf 9597722763) (lf 3506491) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 94568469331996) (lf 11745452171) (lf 11745452171)) (node (lf 5839069255) (lf 1130484879725854732) (lf 5839069255) (lf 5839069255)) (node (lf 16443613413) (lf 9076897039547911536652) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3219847) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783085) (lf 139648580960286) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306960629957) (lf 1130512369127571492) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135037413930401964) (lf 9445561724836340236336) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 31337759301653) (lf 864786796906020910) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558581) (lf 9298113871936450363438) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130534361642156102) (lf 65426780905495) (lf 65426780905495)) (lf 17249001705)) (node (node (lf 532509) (lf 15033983072) (lf 532509) (lf 532509)) (node (lf 1564735) (lf 9371954901322555981888) (lf 1564735) (lf 1564735)) (node (lf 16980353181) (lf 882796790993436680) (lf 16980353181) (lf 16980353181)) (lf 3293443)))) (node (node (node (node (lf 1597575) (lf 3440925) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 7527046284777389129752) (lf 11611185285) (lf 11611185285)) (node (lf 17114325151) (lf 9371954907919625748556) (lf 17114325151) (lf 17114325151)) (node (lf 141302345490641) (lf 1153029265336860680) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918820095354028164) (lf 3408207) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 103915728511141) (lf 112160655638556) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436416069) (lf 1130504671069667342) (lf 5436416069) (lf 5436416069)) (node (lf 15638257831) (lf 7674737325460087685134) (lf 15638257831) (lf 15638257831))) (node (node (lf 117108525670533) (lf 783709902542848024) (lf 117108525670533) (lf 117108525670533)) (node (lf 64325255864341) (lf 9371810775139363586092) (lf 64325255864341) (lf 64325255864341)) (node (lf 663629) (lf 1130537658029604902) (lf 663629) (lf 663629)) (node (lf 16443662515) (lf 9002902928456405270596) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268885140) (lf 12214362166) (lf 10268885140) (lf 10268885140)) (node (lf 12953526425) (lf 7822338320538517733428) (lf 12953526425) (lf 12953526425)) (node (lf 6510256201) (lf 1071986464089030764) (lf 6510256201) (lf 6510256201)) (lf 2072701))) (node (node (node (lf 4630683653) (lf 3162407) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 7527136356769936703512) (lf 15503646887) (lf 15503646887)) (node (lf 1153027620231151792) (lf 139654889193596) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925349) (lf 1153051255569743880) (lf 1925349) (lf 1925349))) (node (node (lf 95668115988614) (lf 3473755) (lf 95668115988614) (lf 95668115988614)) (node (lf 26941189316623) (lf 7895990176750040891422) (lf 26941189316623) (lf 26941189316623)) (node (lf 127557309112518) (lf 1130512368053829652) (lf 127557309112518) (lf 127557309112518)) (node (lf 1908967) (lf 9445624760937472376854) (lf 1908967) (lf 1908967))) (node (node (lf 47830836371463) (lf 954848888547205148) (lf 47830836371463) (lf 47830836371463)) (node (lf 9002857885867424645268) (lf 9372080991117006307372) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 1153018272033013808) (lf 16309215443) (lf 16309215443)) (node (lf 16980549845) (lf 9076861061328427384936) (lf 16980549845) (lf 16980549845))) (node (node (lf 846763051944411276) (lf 1144019866924638272) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 8265060179407863906358) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 639588113840177160) (lf 1827027) (lf 1827027)) (lf 115457138711704186097745982))) (node (node (node (lf 4764917767) (lf 3424565) (lf 4764917767) (lf 4764917767)) (node (lf 1044936280432230564) (lf 9371954879332323426328) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 117111747322053) (lf 127553751547912) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 7674638245168773726220) (lf 7047258181) (lf 7047258181))) (node (node (lf 5436219405) (lf 3285391) (lf 5436219405) (lf 5436219405)) (node (lf 7010555477762724118670) (lf 9371810767442782191646) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827885064449117683724) (lf 1062934734277804054) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68726792233005) (lf 9076734923155465437220) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 118208171532435) (lf 1144001175226966046) (lf 118208171532435) (lf 118208171532435)) (node (lf 101717107859607) (lf 105564793733166) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364932) (lf 1130531062973005892) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 16577880247)) (node (node (lf 253981) (lf 1135019264605519939) (lf 253981) (lf 253981)) (node (lf 8389107741) (lf 9298077853035035983936) (lf 8389107741) (lf 8389107741)) (node (lf 8389369933) (lf 828743699054886920) (lf 8389369933) (lf 8389369933)) (lf 141304359002305))) (node (node (node (lf 13624270987) (lf 3408193) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 7084360458003596869660) (lf 1417261) (lf 1417261)) (node (lf 127008023044231) (lf 1130504670935449612) (lf 127008023044231) (lf 127008023044231)) (node (lf 16443547813) (lf 6124994650483552600078) (lf 16443547813) (lf 16443547813))) (node (node (lf 46732801187861) (lf 3441021) (lf 46732801187861) (lf 46732801187861)) (node (lf 1466419) (lf 95669054717996) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 1062939682415673380) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735147) (lf 7674737344151785357360) (lf 8523735147) (lf 8523735147))) (node (node (lf 204823) (lf 13087653934) (lf 204823) (lf 204823)) (node (lf 1405158271937314840) (lf 9371954891426951331886) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 135804653068487) (lf 1044949473161969744) (lf 135804653068487) (lf 135804653068487)) (lf 17248985273)) (node (node (lf 6510092313) (lf 17046683715) (lf 6510092313) (lf 6510092313)) (node (lf 8523358271) (lf 112163608428616) (lf 8523358271) (lf 8523358271)) (node (lf 778327) (lf 891809487940616200) (lf 778327) (lf 778327)) (lf 3514795))))))
set_option maxRecDepth 524288 in
private def p27594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x42c60aa86130b1542be08a85f10ac505be1e983cf07a22c2a0b5c16f003605aa2acc7650ab142b607781229ed3179431246fb8042024c7b446f78df618fc37b50ab8f22177c04587b50dbe0a4c854c901109f238442750a78a3e294a852c68b0d6d428e13482c8a1431a0411645558aaa173a84fc077013942762268681045a0434090802b012611ca84dc1e503f62b7284cc41506d1425e7c1802aa12b20fc0578234a1271e6405f4f5f85921e4c7af509190f62362847c61b211b147c60d4eeb8d161a347754219840600e41468218a11703bc0945089882241fa843c0770175421603b80b6a10701dc05050818b860f2a7bdc1b11ef6173a835c10f20d541fe83f8a5d03da286283fc1e503fa2bba83ec20b20f71aa412350798fda18aa807d00f03e228340ef8a18a0ef41dc52381e515b941de0fd81eb143141d605d827300ee0ad2839c3a1088141c65f9906f83f62972836c20114cf07f45234a0b9406282a316c2fb087d18ae31685b50c5521e648983b1110621e250bc357121a219e47988669417299c50581df142d299e0f281f114cd41ae2f88f46a0d311343408fed021e11ca508d06920d608040f68a10a0d741a450b81eb148941a60f281fd03f62b6a833c1f120cb07ec54b41c5835e0712831c3a108714186100905f83fa07e4503505d8c1e189282dc077013d41660da81af013d239647b88e4a0af01dc05c5055841a09cc0155053869208da828c40f0871413e00e8656a09b111c0308478a09720e4473c8df11cd412618283caa08f082c3528656a08b1c444014835906a410e47b8804a0831c44468503f911623d4401503d8036008405c503b895e125462c503984e20b7a664cd510636332281bc8ff115323cc45450358e4a0f2a819c6570f361c842e75031809611c2817d023201d40b655581df15dd40ae1d8887d121221c2814c3fb085d116e222845aa04f23d4445502584060862811c1f703e2291a810c0d501c6038472f501f8f361c742e7501d8cbe129435b501b86f620fc47a8868a03303bc092501783ae107c20d80be814b185420f87ca8147028c00980a49ec3105c7b0501588261e643ad87e30f911ed61ee86df0f51075e0d881d68b5f1e64209860d0fca1f2435083e70bd21ed4366812c89c7183480a44df89be16bc27150158f321f94809c4130f9540463fd882aa01f28340f28a68940707f40fc81ed140540365f98c3b0fa630e2221c5f30f6904b63cb87b30f6a1c6c33b8656824f049c00a812c8883110c1d984408feb012c23640298a8200a400d858b0b121a9c24247f3801e1fd43f9500b8da6133a803c06b200d40263cc875b0f9216fc3934f8d85ee3e32803c44f0b0a1a9c2445005883a1f32801c67308d5400633082188ab310643e345538aa615642e74fff8d0e1ae27fec7590c621ada7edc00b00023f6a7fdc30506d53fe602581289fef012c2ae81289feb3f8c4354ff391ea23427f8c27f05f93fbe077816c8f9b1e643e6486d91be21b27f6c44d041201340154feb8a72173a7f4c4b51fb913de33c84f708e53f9e35b8fe311a53f96340804d08dd221e46288869fc723dc41a4fe18ad216a27efc4b71fbb1a747e9483d81e20f2a3fcc7f9107902060da80809fb7197c35b8f9f08b93f66044808b14ed22d646f88b49faf01fc05c4fd5889e120a7e9c44f09093f3e35186ab05c13d762278fce905b144c3fe882c91433d744504fd18f32091c35286a90f993f3e35584849f9b082c1234fcb81de059a7e4c52b0c49208e2f588229f8f0fbc0e14fc5823e043c0154fc38216046401541c38be2070a7e0c5ed0ac13efe22784889f7b0e7c1f18fbb85f610e27dcc44f0d5612227d7c1af1f5d3ede10586ab048d3ed61f1843c91d71f843f187db17e9203e475880e9f6717c408a85669f5b06bc7d6489d92122272409c8df1025237647588dc9f631e5c3da48af91ee2212455c90911551ff63fe88a0909b23f442647fb8ff622ba7cdc1af1f353ebe2fa8fad87ca07127d5c2f908753ea644388c510753e9e36384c09167221447b88b29e9317d47a44fa582aa06927cdc5f71f353e8e1d086c70f151f1e3cc87c69f431adc7cfc88511ee234a7cec1b1036a02e27cdc3f303893e6636686f29f2f0be47c54f9590be23cc47f4f938c92193c3854f918c7a18fc38547ff8ffe240a7c7c90711f13e361f184389f170e7c21c4f89872a3d2a7c3c3c305d13e1604c81c49f07083410783ca9f0309c41594f7f85e62c8a7b3c4cb0b9d21261fc8f66903b23f440e47f19ee210ba137c7f1109209ba7bec21d07d20ab20ecc0b503b13dee07b81d690bb23f442e4f7988a2114c2e74f7780d612127bac3051ee709c41f483ca9ee323ec43f4f6f87d63db60898f469ed707ac5704f69838a07041f581289ecf0c041ab4f65871a06927b1c11b034d3d860d8815303ad1c4e33e84708e2323d441f40bf8e22191c38940bd817a006405f4881922610bc400c80111012166400885891931fc4464863a9ebf3d543df4f5d91c2243a7adc38d1eb3055c0d24f5785923d56487885791c2215a429c90910a53d4e077802a9ea306c40ec4f4f8a72158a47dc8fd11f5209e484882692232444417c8c7105d241e48489069e9b0e4c7a5c3e108713d260d7809b10470fbc0e247ff8ffe208a0e1c1af022a070a7a3c1af0385) (q (ReplayFast.packedGroup 6 0x1a341028237108e21ec478c8d911e23ff240cc80b1032433a40bcedf0d121ae20a3c0532232205c0a34ff7a03a1adc767865d1dba0ccc7fb51198062445e0c7806ea22b202c43d88d91ffe3b6c3518488a22703846f951118ae211e286dc20521b5442e34690eea20301ec2e750e780ce3efa848c65f0d0e1ad27bbc80b10f6236435c4ed78cba4292367c6cf0b9d121640590910d691206848880a85a7410c0374179a1ce0b4c2458ed70d3a113c7bb84811dae1e0476e877b1dbe1c5c2428695040a01742b983530eb223b446f8843046d051e0758179028d43f62458fd29eef3ddc75a50f5889e01ac2c28486890b3b5c873869d089e0b4c24584851d8905de02e81768af717b42b14481a1ea3b1476590e7089e0b4c2458ed71be6015487e801100d63ad41a384811dbe1a542b984a7212a05dc7678edd1d5219cc238c55d08e1120687e801d002237cc76b90e70d3a113c169848b19f633e42538ecf0ce611c423785ed090215ec2bf875d0b9e132432b4481a1ce113c76b82d30916120284ac0550d2a425287ed0e705a6122c7ee8ed6a1eb3b5c873869d089e0b4c245848580da1212873cdf31da6126c16948f7831a0c7c86b48db91ee236a86bc3492036414a458c021018121c648488710761205e40b88df100d0b4e16988b11be6019c87344818d3a1202770c6c50cad22c676b82d321ae3b4c6f987830ef63b8476f910d0ade222c47a88b1222543be10290f4a1af3b2c769804f1be6435c76288cb21d23ad2465c5711195435e6f9806521cd431e327870e9197111c34b88cb212f0d1c87b42d385a637ca84ad0530e2e1d6488588468acf1dac1b745658aca16dc2b346c980c21b22818c3470d2e017c2238571223611e27f0c76b0b1923be2268470919743bc23c48b78be20702442c63f0e1d1a4e8428e8a8c6b0edc16f458f91ea2052169ced705a6163c227869d0c6a064c76587811dba19a487e46358b1e0b4c31a87811dba198c3348ed91d9e446472c80d704b63b2231acecb0b1e448434e844f05a618d431780e11d9240c41288ec500de2024462884520a608dc76f91010ee6121c76e84b50cd23b3a319c6350c5e16a61a382368b1f065476980570b521e0c3bd8ee10b1e3b7a2d4ced30b52396486588b68b533b2c769805705a616a475a80e121be1a4a2d4c6590c6618bc2b8888508f23b7c445877311ea3b7445886630cd216a476c8ecf0a8a113402384f908e522de06b86938d263b22446c44d008e445a442c6330c6218bc2bb90c70696224486b8758865b0b341e54329865a0ca41e5469385a618bc3498fe08d93433487790528d27015c037880311ea4254745911f00ee448a2c7d0cd0ade222c47a88b122210b4e88a903105a63b2c3c1877b0f023b8476f8edd0e2e1a4c7698195224201bc402880b11ee21ec44288b70b1d1a4e22390cd0ade1a4c446889111ee2314465884511de1d5c3dc87bb1db61a641288ec5040a08d431d82b90d921c32818c0551fc3094476242d385a63b4c890819300de202446288451fc23b7c82990311d89414e1029052a063094488a4fe1901621ec45b880511ee221489087731dba163e7f090d920610b4e88a82511d8a448c87386970332015c67d8cf900ee421c88f82d300de00b400180350062163c7678ea91d6a113407790dd212d44061a4834722023b7a892c19300dd448e06a8e58a2431a74227803521f9447e1028809118a211411a911d857202ea88dd0f721df43bc4485119889e19bc02384b5222f13e4237458f83321a5c02a83470ae2051c864881711be163a88ac0e11d91444e0ca91118c3a16aa275c4eb0b9d443e3ad8656a21b015c866510b90f623c2884c8f7119618ea86bc8c511dd23a647a88e8a06319cc7674fe18d3a3f8425a8ecf088a00d486b4fe1889e121c7f085452061441e102805520a71a548295105888a00d422e51038d9a1c3a7f7c19b1fdd44062c28eb4a06315242a68ecf20623aa287fc279079543f676784b50909410e8218884a1f700d486c41cb83963a2a87ccedb0a1e3a2a87bc2050d2e08da87ac2bf046943ce15c80c0a19b111c349856f08f13bae7758df30196127474580671da53bae6f9804f01963a2c032806700c63bac76990cd1d6943c620f90e38c2a075a84ac20521294336223857121c611e2152d0cd108d0a661528299079543be4628844a1db004400c865b1db2197c1548ecf09f20282875c65b0d6d43a603190e781963a2a872c6a10ede193c38a50e38d6e438681388d0a1bf00c475480ef006a3b3c22690cb005a33ec67c80e101963b2474580770056083c10690dd0796073c1699084a1bb0a940de909ea1b70b0411a50d9888a19a486bc54908b9163e0e4880700de02b486590571d1516362c685bf0b1d3d760368f5ca1ab14e42c550d38e3619f432b50d18a961172389c44d0e25433e0298147000601ba85cc3532171433643d88d90d65432e019802f1cb143262238479028642d44474a4d830615c452650c78d2615dc23c50c5a14a015c861c8d7218301bc1b8c8c510110dbe1b783bb06e142e610290b8a17f0ae405f50bd840a0d2411b90410d7142ee0088168a08b081411a904500dd42e6346805d046d42de227848082ef08140758177068e08dc0a38843216b237c40b433f80ce121219ec33f076a0cf2859c60b0c49) (ReplayFast.packedGroup 6 0x8ce102823283b3106c0ec47c18f261f023dec7930f791e9e3c887a68f531e443d447bf8f261efa076c88301d920c64418830904b220c4124873918e21ca43dc8c7113521be43d886e901721ec405400f918a003a448c8c5112101d647080749133238444c471991e61c6242fc8f310bd204647e88108fef23f43fb489791fa225a43ac90910e9218e4848862917b237c476471991c61c6231dc8cf0c7522ee466863a8b67230c2d948b9917a16ca43bc8bf0b6521d645c85b290e723042d94811917616ca1d8c8770761203643a83b08fef21cc1d840ed902203b203ac80d00e9003e3fb800e916f06bc45b4ed98bd64172769c06121ed3b3e24d910c867f113c19f46678412428210cc66704313b2e228900a88871e5c22147f5889a1fd2764c40f1f193b163cc90129d6b11348014823835e208a07cc1b301f11c9e3cd872684fb083413e47c58f321f123e4c7990f911f2e3cc87ca899f114426741bf835e06fa0e0c1af0381071e0d781c6845b0824116446d889a11b2239c44d08e51b5e3ce86d68f671e5c3d947b18f2e1ec23d7c7970f5d121e22784868623083c188454388a6150a0eac1b103a9076e0d881da83a706c40e947b78f2e1eda237c44d08dd11ae226846a9d531a9c87a40a58f320292745c06d1f6d39662268fe49be713cc2374cfb87860ef41b54cf982ca08e405e4a4d8a72161a47ac14b005523c618990ac91b3129424442b78cbe08de346820508e208da158c2b1076e0ada465d0d9116616b2453c68d0d6920662d983b110322302123c4a5048d22363538fd28907113c2b4848291171a8c7e946fb8d161bec7f990a4908f19e4446483f882a3dd240cc8c710ed205e352870a902b0c4c094480990f6211a3b6c5b70b0d1bee1028447107e222c11b847906821a4e2b4816c8b03184480244f788460dfa275c6a10d9a195a244c03f203a3e7c1234481a0a611c682086b682f317d437d41479be605e42588146839723f445341479be611c4762805502f211c4762868d0396113c2408df309ee3aa40a38eb50afa16042448ecf09d6235c4628809032a23c2244c179032a448a0a3cdf3028e11c476281790d1a444c764818322463b3c34986b721d6196432e8ed91dba3bac865848900dd1a4e0bc8df3090211c4762868d030608142b488d111ae23d44628815107e202411a806f0572000c8658693028513de6f984711d8a05e43468f772231122640488c5108a42e43ba8ede88e3449c0a34247888a197c86841cb890215a46f981790d5e3b4c25f84470d16015c23c88911116231447a88d710063b5c88c8edd1d52429480e86591d9e11340258470828f12048898ec91be63b2c2448147009e015402980511d8a3ad4745820b0d560b3c123816501aa421472c41479d9612242278df3033205e42408147039615f42c285811dbe1a248918ecf09d6235c462880911e113ae025817919f633e435b90eb0cb2197476c8edd0aba11cc27b84ea83973b2c24481790d5e072c0368262839712040bc8ecb091237cc75a88191dbe072c353844f0332444c764881711961a1c3468edb1d8a0b44123876d017d232e0bc912321a63b3a40bc1791be63ad40cc88d111ae23d4462883f101216a4037911b1d89072e0bc86af0416098a0a3cecb091237cc0bc84811d524464405887b11b2051c2c28816828f12042b48df31d9606640bc8ea92232200c47a881510122314422848922263b2475a88190b52051c0758edf1d8a0d040a1820b00da41ec16781ca891337cc0cc8179090215a43578ed3097e111c345805708f2448c448888b1d9e231447a88d710061adc875806f0cb23b6444690ca8903444c7648df302f2232c24484811dbe1a24526819b01de3ff4035824f1fde3b141a0820500aa08dc423887b11b23fda7feca4d02f2120476f86890912232c6f986af1da612fc02b90cd0ade22444e488c5071e235c7f7901d0d6e3b5c0088ecf0cb211c476e4a4d9196444c7648df3049e3b1402a84891be6120476f8ea9149a3b4c035844f02f2445488c4eeb82f20aa427c90c90de9293602b90cd207e4462240c489119637cc1b184811d5243a47f744819196444c7648df302f21dd41278edd1d8a197434680550d6e120488c44899be605e475a805322523b142448edf0ae60d4c7fe44899d6a37cc0c188cb00a644a4762912b00de432c77581791d6a293435391291d8a1a346f980530306448c767844d091129364658df302f21abc76984bf074a2932895c1790d1a202c404887b118a236442286b72172197476f87751db944a64659127a226093c7645111888e4442891c0352243430c80e40f7a03e173c07b8542919705e435788cb04c520662b98818a237432c8898ec91be6032c74590ed859e421a465c8cb21bf01b47dc455b81e6173a2aac55b0aa9434e0bc86b721d6197476c8edd21a643263668fff1db5232e6f98ecb03323b4c02b88cb1d6a446c478c06f21d2437a465cdf31da6015c0bc86af097e06648898ec9119615c476290c921da2d9240cc34b030223c443d881891e31a24478445d888a117288fc205046d16a6102868d0b51432615c81790d16111c6f9805708f2222c47a880300de000c86590c90d273bac0e480ab0d25446e0bc868b1eed43e6034820b06ce41ea876c2cf05a243e2775d1131d9205e48768eea9ffb))) (q (q (ReplayFast.packedGroup 6 0x18343e4504580ce222a821c03503320b4e16990d8848f00c488c9043048d05d60ba91748a9f153c8225179806a23da8bbc7fd10ed45d60379173900645c68139110a2cf224488851518d1a40728a7c569216d452e438884b0525431e32490c6a26300c425391309e8b1df42158f4482871a040a148158cda20528a3c6131ea11c7e38f8310a287010c226855d005611cc049812aa1db147452e50dd808e11b27dcc681009a11ca7a0c37121293a9e36a827c8d6b452c753450d806a01ba284c0f30a8503a607484859cea0d5e06a8e3c82870134477413182f601ba042c4470406014c01788d311a2235c7f1902706e2226c23c806f026202143f940e9a29e3cfc71e84b11c7a050c02a8eef01d2093c8b540e9a29e03a41338e3d0286014475380551dde013c8764143a2a2453c79f80e91dc619842848f410d0e38f4242806e81d338f486e8eb101d23a9c028911901d23a9c1ab8f331e82453c79f868706e2235c7c286b51e521964244914281d343747588045041214241ab8f33089e453c79f8e3d00ee019c01580e920ae07248a38fb900de200c388858f0a1a15a40af81431d853ee671e805300aa3b0c777815f1f7143761ab8f33065b452c1968ea68a1b019c05d8fbf05721aac286432d808a113c104806700ee00ac0788e3d1b5a36a482b80bb0836038478490dd0659452e0658e3ca27f0b147c648f391e60272284c3571e6638f401a8f2900663b8c34084891e7200048a78f3f1e821424753807700ce02ec15c913f11a21c440728f8d1e120b3c777513f9e82453c7ff8f3e891312cc46643579e82453c79f868706ae011c0218f2909123ac246fc17500dd14367c68eee86af3d0489f8f41229e3cfc3438e3d00ee452c79c917106ae00cc01a80311dc63ca475884f320b6237c03191111d850d5e7a08e3d00ae453c79f868722e21434285847922963ce40418da71b560d5c758818700de20144578fe322ce3ca4279905b210609fc1f7889b1e8e3b8c2f8868108e50d5e8b8807706ad459e32f916686af38f402b8f41229e3cfc3438195222201bc761880306e2018c07788d7223a3bbc105802b089a0d5a8b8d14b1e7238f402b88931122202c46b9159229e3cfc71e8033006a00c47718f291d621a04279847322df15744638f42a2db09548a68f14a29f38f48a7916b81c23c228b4c67309722332389c04b0e25233602388cca2cf117422d85d90a6a45962709163913221da86dc69121b5458671e803304b23b8a7f4c06d1fd1456e18e915aa2bf01ac7ee514f9c7a453c06a8e74a2bb19b422d51498d3a45228adc66b043545660ca806ea2af132436b5155860a0db27facff506f5454e71e805504a23bba8a8c1951c79453e12d8f15229a3d041288eef0d2238f402a82571dc6096c78a9151046a44e415c82c51d86453c75351519c7a00cc422837100de122c24b91511e65125e71e84970922011c79451519c7a1a7419f80cb1d4d453e0319086a29b066471e47818cd61e028a5c5051e811e063c08f42a29312dc19f5147831e38f28a2ce3d04a6066478a512f893638f224bce3d0916125c248912ea287142479c514182f638f289fc50f1d4d44f67d0845aa27700fc18d821aa27301741a3911ea26b01042479135043544de2da858aa26b3f8c46990a489fb16fc31244d78a363ca41088f091cea0ac427e828909ae287a3fcc0410cda44c418d88890ff2086a899c86d06fd44c62a5845ca25f3ce479486731199445621391149fcf3f9c44d512d9fc6234c359512b868e0ada894c11307d617d47a351278cc21ada891c2d7210d2056020845d0436151440a43579f0a3ca218cc80510063f8c388821b204a08d488f83d5063209a420087f710ca0d5a281c055223113f627e85b90a0541a6388911d1da600848344459807e116288ec69700c21c4488e8234a2370b743528fcca22b06141be511180be4442889c7370cad44361c48438853b0a74869c6d121a5442e206843aa1ef213c40650f5860a0cda13cc2790cad43be2b98758a1d3157423950d78daa434e03c827ca1a3104421f44598a961162865c41907954006866856f200143267c9876ea18b17a43d745a980ba16a285ec6a31f7d42ae45788d30c5d428620f909d8c2a3d4284bc341046d425646b862ea0f722bc469901ca0d30d040b6505d8cba1ada822c66908b9404e339846ea017106c0e9500587ca3d1a801c41103a5400644788b50b553ff618380f89fef0c2c07c46bb8bea070235cc39106dd18be35d862f0d713fce30781d48d63234435847138aba1c4a7f2c61503b53f46265808099eb33d467b85ce89db01ec2768eca9f6f01648854f8d8d1a08d27c2c65f0d691c6e3c6871b0f153dde3078f509eeb1fb42204eeb8fc218aa76fc5eb03813b7632d86b29db71aac2434df38d3a121a07bcf7901ed242634690bc91fb015482248f7893a4312479c209213923b634686b889031a3424048e380aa435a470c3dd2155237e0269068919f082c7e848cd889a37ca463c4991dad23161a490949187015447b48c180aa43ba319c05d0c6522fe03090969137080c80047b58f221ed22d7c5af09c5220e2fa8f848f571e443d542178406085a10dc203043506ee0d481ba88af111422b4459888a1162424c377109107360d581cc846308141184479888e11e211ac2050469) (ReplayFast.packedGroup 6 0xbe421f51898dbe177c3d5518787e63ec28c2c60d0fc2189a3dac5df0f69460e1f981c2a3031de42c6517f8e5e38f2270c4c309c145ee3058628a2df1f9c6d6516d848642628b5c6cd0cee1bc2886c40d22193dd61d18f74a2cf0f6439787a69e8b3d14570516187c642547a54f459e8a07ac5ea515388ea161a481c21d066d21ce4398902a29b08f41b451458bd63db28a0c35d09b544be08d8562a22f17ac88b511b8c1a1f74313511790463d1c0218091020e00aa71ec3d91c7a1e9a29ec53d01f13cce3038f32a1fb104c306843d0eea1f22871c39f0349432620987e307c60e8c21e50959f3617dc1548fb0a07f044c19d4da787c60bdc6d350318a7216227a2cf451feb07b46054f459e8a077c54d4f958bd2135a7a9c06500550d5e32083569e970e8c2204f459e923d0e3f68f3f8a5a18aa79cc1e5149d3cce05881cc9e5301ac7e54f158d424322784c40d071610e2777c60f1ec121e63c98755060221e2771c40d071610f2761c6a7216d15d605886070f261c1428b889f11461ff44088831121e07342ba87c09d6f135c5e34eb18c0a130c6f44e758e0a1efa416c607028211dc41681cc9c7b3e541924de98f7e228428b412182423d1a6f2c6df155936b63a087b29b571cfc3d9487990f21f026d3c40f087d21662f590048fe71d543de47818fda12d235ac5e5096a16fc2af44ed860221c226bc60b0c4d02361ea85d9011a131e07f81ba896b1794313449790b2228a1aec87b12050d5e32786f086a310341c08f4a869b08e416f432d894e376218cc7fd0a250a1e2f58fac850717ac0e2428180d63f520bac40d071210f202fc1750502018402f8de4850305d46fc805d1bd105d6029805500ae3ada09dc05509361a5c037903f08f104c68ad831d1fe903de020915b1f524362074c5b70aae03da03ac0e90d6a0cb426b90451e6601d434b8eef04a2094c784817506b901d63c08f531dc6125c07486b509ae41147998357065a029c71e8da71b560a0c76183191e12035c1ae82531dde04c41018447100a200c7f18711204e40947698479050e0a041a8834d027620343f984c700e90d7635a8e3d1dc63b0c18c8f0901ae39d403b821101d20974032835c863303a435a84d7208a3ccc196825104b60c647778f1510061c4445f42838f023b8c24b80e90d6a135c8228f3306ae0cb405386fd1b4e36ac03184b5100a200c7f18711204a086c0ba83d51e12094412d91231dde3c5473a8ed3046a0c54141834522f505d607486b509ae411479984b510061c4479c88051fc622bc0ba8eb101de018c7a98ee304220cb471e8dad1b520bac06b8e7500ee010c06081d109da3ca440a819b02a6121412e44ed808619cc2768f3e8f0305d47588ee309ae19b43358f290e263d0a25ad11b06333d4c24b832d04b612d478a41759dc6125c07486b509ae41147998357065a38f46d38dab1ea63d1478a82531dde1a5c0ba87810632445a3c0cf451e2a3b8c3c0832c82eb03a435a84d7208a3ccc1968f451e2a094c77786971ea6125c1ab81751c793d167a98ee3092e0d5c1968e3d063606340378805100e3f8c436915b1e863d141bf4f5381d21ad426b9045225e3cca771c32d1dc6095c88d449781d21ad426b90451e660cb471e802d006600d4018802f22c23b8c7948eb11cea3c54104824d089a01dc24b8eef20623b0c7a0c0631ea53cfe2aa88ee9e730d5c35a80e905720b747778cf98d2e08d226bc6c7065912d61ab8e3d229a01ba1aec2dd090a02fc060841921c50d5e074832d0d321ad471e804f00a6015402b91531d863bbc799914505ba09347459045096e12d47718fbf230a3ce40ad807709ad0cb635a80e91c7a0cb4027805300aa015c7618eef1e661a9416e8e8b19f23efa196c3571dc60d747998f3f01d21a8c35a806721fa38f41968eb100623d048a08e3c865b0d7479980e90d461ad403390fd06ae3b8c71e832d1cea00bc84a837122834504037916d1e11425679f835d1e6603a435186b500ce43f484a432d86ae0cb477151419c7a460406b8e74911f03c4188435d86ae3b8c79f8e3d08ea0d740168035006200bc7948eb11cea1a04447916f11de3ee427984be911f3cfc3458e3d093a0d740178e75111e0ae435a807711ae02ec03191671d85446e78480e11c79223e35a8e3d06ba00bc73a8077006a3ca422680311d6200b479f849d0d160d5c771820901d2446c23c888f112642d4404880b1f1a3bbc032824b090a00ac78a834101de3b0c0c090cea2371ad471e835d005e39d403b83571dc600d4794844d00623ac40168209228200ac077911aa2831ad4031911b8ae23b0a242c06522350d7679f8e3d093a0d5c771835d06e2235c2428e3c9163018c4588170890b1274317435d9c7a01bc8b6916a86af3cfc35a80a701d21bf471e8da71b56084401983571e66015c24e835d00ca3bbc13082eb2282121403751418cc200cc40288031fc61c4444d821b1f1a0f54134917e890b1ad403191411d850d7624282110d6a03a403b912304c20b7405d435784221ad407486a300ce3efc1ab8e7500ee448c133826122360b748c2835d0182184c0eb51818d6a01dc03380e90d463efc71e91811d86460c02a8eef230b446c16e81650181460e8ac8e3ca30338f40298130a2ff1a3402a8f8d223e45f6180840122f70b2442b880ca2eb)) (q (ReplayFast.packedGroup 6 0x413e7a883b0a04b0f0c1da821d055d3d4e17082e500ee3d4a377c6ef08853f963b0910e9f53107c7f24fa18e0a2d927cec045055608b27c6c0350cbe23dc345865f214a00d446988d1115e409c22e859723fd0eae1d583a910ed36a6019866111ed040e2a68321020503c6078871e9b4701547c64d938cbe3e8487d4815915e3f8c40a4d83809643a26b9c6a30e153586190821a9a9700447e9447188e208d269ac70b0ec63b0a68cc347046d33fe27886f0995319b40208ca899bf01043369024998b007c8274ca988b63ea48124c87897247ca631cc63031a430441d4c638cda44ea478c2b90469230632f845a8b9b12cc8f945bd8966091e2788e58831f1a84387408598c6091c6b98057010a35840c78cff008247ac24585bd19be060c03791eb048e021425e8d731ac2122c4028803115e409c87d8ecf0b9916f60658ca900c63e72123c0851ac2063c67f804123d6122c4609159048e33140c78cff0b7a360c8f584b71b2602146b0866d0082122c0d7880506e222bc7f188d721f6117410d91f51b4615141898da9024e401c3ba81a4848f16f46c191eb096e364c0428d610916091c460c04f00a2484a0c7c18f18c60114879418f810a35848f5848b0b7a360c0c78d93096e318c6b9803500ae09646a58257049a06640378d351a32200c90b87111181063e63180851ac2197c10491eb091606cc0d781b5006a063c6b9844f0056013c035824719be33140c1806f100a22bc22e90fb0a8a47f46d1418f810a1abc8f58475097902162de8d83010a416464340858b7a360c8f58c6311e233140c7808519fe06d40d98fed005e12cc6b980570972364c345848b036201bc4018711204e47fc888856919be018c0348ca91a323edc7698d35068209540d3816a91e3021467f804d0b7a360c8f58c63005e12cc6b980570972364c24581b3035e23c4037837111ae231c6d1920f8aba47f2478c04d18c606cc0d781730332048c1978d4a810b318c017920f198a012c2de8d8323d6318c017920f198a12e46c98661096635cc345848b035e48446d188c711a6021447b8fe319be05cc478821aa423483c66285bd1b0647ac63184b91b2619842598d73036606bc2ae812502e623da907c5bd1b0647ac63184b91b2619842598d73031e23da8f5d21123d648546548067241d485690a8d610b7a360c82c80c5190d483e9078d72a42f269c66f8063019a32a290ac1b10762129c63152139f3a32a2908d2111b2606c463184b10761416602384f320b148462de8d831fbe35cc0d883b1241f126c63145cd9b461dcc6d445bda42216f49098d35036217346cfc2d7017917366cf8d728b7b483c643851b242634d42de81b50362019c17a80b68b7b17340d785bd036a028c04e804709f5484e0728c62a423318c0678ca89b3f14146cf520f81b2318a906c571178d45c68b888d0a4171a8c88152099cb213c415949a7830615c409d44298852269a903c76b06d9481639b87b2a407063418d8a32a3b301248ec4d59894e126c6ac5201809642b28ffc05708f147f619a812aa3f71b3482351f98d16407212fc2090416097a8f9c67923e547de32386f4a3eb1a2435b51f389e211ba8f8c057224947be32386f8a3db15bc09d51eb83620ec2879c0d5190d23060da81b10d2e230487951e989b212a422d51e7858225fa879c23521e632a2896d12d113529961008a64a3cb08e41c68264a3c7114c2278588a3c319e433b855e8da71e7436985cea3bf17c403f80770b9e0ee40e251dd9f36010c8a251db82be058c01551d9866a47228e8c269015e47420b2c4170c2605940eb44bb898212ec34e8fbea3af105c0a981d2a3ab184c0aa81d4a3a7184c0aa81d6a3a30bbc20487051ebd38ee20b816103a50e9e04c81c6852b17142e0858a85230a541d3829094cb07e40f68a648947128c2508e3a9e4f3c9470f84af1e4d473e2f887e70e7e47361f987b2a30f17dc8c351458bee45128e1c3d105da470a8e5c6af0f11472633f822ca37717dc8dd51c7883a0b9e3b186110f910b8e17383bd05c5471608a88b6a3430fac8d051c384d20a4a7b5c7cf0c550ec61d88f6b17a9470629a8874a37f05640d251bd8bd63dba8ddc1132289467e2f4860d0fba18a28a2c3f31e8d3fd61f98f9b09ea110a7abc70505913d1620987e5234d3ce62f4919e901b1c147ab87c087633d145708f3916460ec44064c0b84d20bbc470480d901a0e7c6058b9b03c62a6c417c113034d20365cd83e103be451454d43b19fea1fb47fa83d5073e06ac22082eb05f22d9c0ef80ab080e09a454d83e5038617ac14391a902ea30147a38083181e2ef407d87930c120c048a588710762203436c885b105e215c8d781cd058e30341a3872f064946e61d187e908793e5e2078f96a36f179c29650fd8fca0f9c2f490fd0f6546d61f387eb02e946ce20783e523630e8c3f6843ca31f0e8c8c751af87ce3ec28d6c2eb1ee946ae3f68626a33318242058755233146a62f587e52345469e1f083950879469620586090f7d468e30686268fbf104c3ef843ca343044c0df44978592125c28b43db87b602343978825120a46228cfc7eb1f6103ce079919d8e42150a8cdc3e1087946660a087c11222073279ccf3915c1465e1cb843ca32b0f9477151938bca135a8c8c0fb037d463e1f2843ca31b19fc33d87b6a317) (ReplayFast.packedGroup 6 0xe1c07890d385f20bec86952cb88224b261d0843ca58f30e4948d291166d1bbe1f886eea40b0fc490252c184720e3486044ff8bda140496084fea58b008400d80baa5871d8c86a52c188be14c2276c40109d9048e02181228e4b1c942a08310a57f0c341b5432386020c8a270c5610ac61d0c237430f861e0f2a0a4c64d0ca61c2a04fc021002a027a0a2c4e1183503f639785db01fa38f2004c149001205123ffc7ff21f51cae3959108a57b48dc5f94fb588223ed26d5c5ef1b55145e261851f0a2d4aee61d92b98e0a2df27c5c4111f15418e17d841107c6418a95bc135142d4ad6185836ca5671d5442452b198761fcc61952af871e0daa956cfe50dd717cc375518b8e7e1e1a889c0a505ae42823d7c40f23151bae375873d0f5d110e2f984430f661b943759112a4e349c45be50f78d3a195a18bc73f0f5d0a3e18d831721ee0a3a18ac3d5062949ce9398b4d080a2dfa955c6c704c9106620c876525531f8c3e452a786164262952c37717910eb616d80c8862b206c4108871109e0eb418a828e942f10143aa8a170fe54a8e17c8440a5431d0c39c8708a53f1d0c3c6529d82960c4294dc69b0edd4a6620782f708754a5e3a186569b5b0fb46d64735808a010c19b47318e6a18c439847098e0e1c2292fd29324be028294ac01102494a4e00c801101414a4636f8c1aa51f09dc0498fd0a447488c5f94fc188be3f02946d00d0fde3bda945c6770de54a2603482e2a50f083410582e0a46319ec37950ff8f3a43fa8f8c16102ba00aa7f5c043008a0cf2753c5ed1fd5397e20f923e9b9f004405d40c980fa3a9a061c0c91b9e030c0678e5e825b17dc0d79187025a1b3405250a98e821f6c76d43a78bea0fac1d34179a42e0fac0d785f52252220c0bc923123e10a463da90a90521125e20480af0e0a181428f84c3092d4a161ee829321521eaa8a6c4172299486e182921a9eaf3d5c425480d8c0a2032148c08b0dbe0a42941c7950776469a13ec27d07954a061349274a1a7434c1e5527f8d8a098a92ac11724a93d5e4298f56a4fb018c0b3527b8fc6469a7abc409015e3d5a93cc4111ea149de3e7903ea4eb0f748c490a9242949ce2008409179949c61778b369f1310447c44de98c0a37a28b6c15722d904b63cb910f014a1854350812ca4df192c328870aa4db104421e526b8d4a1c322e0c5c101220202934c0a50ef21f32933c1d700c63d4208ec3e9023a025c0df526591f2241c3f94e8d8b7e075a722d08703a5373e6e78e4501b23a32064cdcf1b8203247004f55a20641d2165c4090e0a18141658f550f81498e3638262a4c3104c21e525f802a05b291dc61524753d3617d8f4ca4bb0bec220525b89161ada8a6c16122991d4e3b2910e85971c1416546b18e9e1d4c46486b0859702bc16548cf8c2a107c4675259877648fa08dc11b0679495e36c8292825b3de4096525584460cf273ac6051ce9494e0238560a4a3107c30a9240a49f018c0cf41058d8e1e32080c15908f61632001c10500060402183c11b060e49227b6c3e9083646847b68091012e16d42dd81d91ee600aa926c79d04ea0f2a115c3e904561d1419c48f582a223d2925d24708ee16c42bc5249829614f2923c52308ee144a922c539215d3dce0d983071ee548d605a9234845308a408b833ca4871ed41aec35d21390e9e08e83a6a48348fc8d05085a10a0044841523f9ea201dc9154ef39de23bdc3d08ef2a47b18547b0523b879648e67a8921f80fa48aa84ec5df0dbe487a467c8cf00ca427291bc2f116f9221631e8884a46b02cc0154f7b897e13c425e487b83ae3dec0b645818ec61602428c2ef04d20f742ef86df01164854428887b09c148ce08d8768824317d41f5812111063d1c0ec817924630434015427d8992132c13e522f9e8e48bc0e242799f0609e41e5522f80860282916c1c51e8e010c8414ac1815e02b4560522b83ae3d4403180baa453011c2395227804205b2390c7210cad489660d809b1555488e1798b36a443443c0c780a48f9b185420f87cc8e131c2432b51eb8be247aa90fc08b09c3147c27052158dbe485290ec27522ad486e20b83caa43309d436b521787d604823b4c45f0ac9091632b875f048a0daa3afc75f0ed2195a90ac08b05250bfe07d82ff067547c61f58f46905b100c41640e98b8a03a28a1c67d228523ce02688f29f1b123c7c64103807a040a6c9c4b11b25477e34690eaa3a306bc8ef51b980aa44928b3c49b23e144d63369134856f129415b4179802605e289fc65d23e935863358d60a12b0f9c8dc503f8c0a47423cac3eb207d1c661f890948a0712c428141ad80aa44fa076c1ad01d909be3ca8718840f081c137513b8c1244ea3f9c4050fe54576020915c99f3018467c50fb8bb6459a3efc3e70fbd153e25390fa807f00fc2a7518987ba4622090c5f10241446e2f4911aa39b10447bb4883835e220a0ecc1b103b13e761f281c2865719ec7ce40f1865603c26c1c67d1b053ce61f38f389db717dc8e64ec580da3b6a333c04d0ccd13ae2098ec509d61f22909c41123a548463078626a3e707148ee80a0a3d73d1c0e280771f8944ee20587bca13308e484c47f38c021fca897c60d08321f2288bc3ef222d0d3620a834ca21f185420f87c8a1e7130c2ec85b2a1d316d42df8747225d43060a9841706d141661f384112371)))) (q (q (ReplayFast.packedGroup 6 0x1b5a8a6c3bb07660ce28a5c021002a02827f5c2091fd5432e2fb87b6a0a30f8482850218362486a7f5c20d055d3d567f590829b8317dc7cd807723e52f8e33886750671290e33988ee81cf039c520859b17c5039e2d08593148503767aa902101ba039c6e0508d87323d8a812c2092049422623780170cad41c631e91ee816f004c00880b6a0df08040fc8a8ea04b082c12e500b8cf248a2590c4d916412ac63cc83052195175617982f11561174e2eb85d50ba63052508c61714213dc600c92269de7006c008812a98c7180c0a081cc95831ce494b43178bde0c5a505c3b30f910a5e0d8829703b527de7e181a6875b0eb486848cf9f1e1ea2316c30125bd0326064862c825b055c121836e8193032409683a320fd18b60968298862b104c18a4145806a318a064c14501920e4e1f2926082d3018c0b4435b8cce08b433d84fa853320045f94297851e0f2a096c145083e18540eb90a1019204b414b90d1014a443c0d7879905324af4911870705b60fbc7a48f8307960a3c07a811d204a402c32186f0853305143cc80c90c2a029414b89f721420d6c242841f03ae06bc14c839323420fac56080771f0623d21c9c299074a032414b8145025a0d6c30a80a52142121420f81d7221e06bc147839307de3dc436287731f3218b495280c9052e43445f9462d828a032409682971de630e21c9d0a1083e1854052879907960b6c91c429981920a5c8689070825b107c0d7879907e63e0c09642978726051430a80c905323d845059113119e0fbc4fb829686cb025c08881be852f444c20f861503ae443c14b862d051d0a660a2841f0c2a03243cc836524ce075c14c8753883e1d4c173816c85330fbc0d780f501de0a640df43658726282c0a2428f86ca0a3a1c9c14501920f949368393075b443c1f2926d083e18540eb836324ce428405281af0f320a3c1e583ad053206fc1738fee9eab40846e280db1c0118b688780a50d42185420f926721420fa410e8f54819303243914297874a107c0d887991f0649341e58fe5052e49fa064c0c9028a104c1f1862c9b9f004c6e74f798026004405c47219ef21c842e747b18dda1cf43d840c981921c8a806c4bd0a61402e91a818e9ee30e941324a0ba2260bf21adc753028903261ad81450826032484a8a0a9cc71b9495640c9828a104c1ad83e70f3206c488780a50c2a1f7c85081d701920eb41e58315051f03d437740c9851e03221adc35b0e452b061cc822304b91c8e7b88bf28ddf1c8c188435b86b6051420991a717561bbc61c48e1a2263d2a377cb3706b60e7c22082f905d60f643c88145155640b45be81a9014a185485082690dfa3d84053917d17910d6e55581f114b90a3e3cc835b06c60f2c16d8fa881931e641ad8363079603247d4414598760a3c56081f703d6398c80691870db223843778f9b0122020c8a2810707e6070c8ee89f313ee2bbc9128c2711ea17640a28895113a3d5c5be92e720153d5e30280af25b92386147900d1cc6461c36c8edb158207ac47092231f36020c8a2810723ba0fcc0d7879713e627dc5778b371eae2df4489841b25ce03c40e983cb04ee23d27abc2691eae470a806cac11ee307dc5554e63a0de2b02263c3d7098d36361d281a4958323845f94913a28a041c97391d6898f17742634903873e4972470c28f07ce1e4c4708175179210141d183e702ea2f24220843d05d61044207902d15de2df48c387191f3646ec0d586d9166e020c5d5826907aa0c048a548e1a0fe29740f892cd155520060f58aee851f20041478bf303f60e9452e48818cee1d2243cc5f502224ba2439c14d254d215644087f290030a3c8068bf313e627dc0fb81fb03d60ffc5558a5d15de21545e488011e9221cc7b6908d0a5e4a9478948739f8e309c1f78c3917e6403491b8b7d10b62eac08991a11ede02442da8903077648aa42dc3d306ee43ec7b8902890032f2461c8bf307a640349118b3710b6106c8e992b12486244c60d880122524a94217485b966e488c61c8bf3201a0bf45be928d04d24a944709129183521561478bf303d62bbc0fd8a5d03ee2aac61c900d0f2605947b08c330b6a17e47b78bab10aa3d247e38c1b211a14bc61385df0986363487d853510e521568eb8c3913ee27cc8068b37207e490c5be8c1b25820ed4185888324690c561c9919a851f0a3c1f182fb088210fc1cf9088851f30e43c98b37051e0f9418a839f1f3a3e5c0ba926d184e2df45609271179249cc57785db04d2182442a8bab23424a0c89480830e524a449424855835609a41ee872f060249d443892df1836216c41488550bea07341638f47068e4b5a18acc39051e0f94965907e851f0f743c9902d155610440d481f1010e178c52e839f2426469c21e844118662eac1da82eb05f22df4204826910f206a418a828f037521e613484090c020f747318bc90e0a21e2731c39f0822054c8a68e45017e4ae47314ba19e922e82976c3e31dc54bae1f38daa864b0f3c19252e981320702973d1dd24694b9615482fca54b4a945d552e38eba14fc2c350338d4e40ca970c26905de125a96fc26907aa1fda868c3e521a14b763828516a5b70f643d552d9a3b2098a84cc38f21314b5e07d8324a5ab1afc1208262a5a702fc35652d1a28a477409452cf8d7e1e2a966d1871db60fcc3cb81af082249b47cd9145087e) (q (ReplayFast.packedGroup 6 0xda413286750c721e743cd84250cae113c33186c70b86171c2278591078a0f041b48799132a27244eb87551aa634841a38ce68cc7198c62a849b1ab5198e24684a718b118e63ce879b0b861e6434d876f23c6195a31bc4a509563572319c499094a356a1bdc37b1b2d160e35385850edd15fe351871488e31a8438a44258f3a1e6c104844d0d02195a1bfc6630a92135422b437b85721c521acc68b0d1a344a181cd711abe124463042bf87ce1eca144cf712455049609291a70255081e1f281be83a31524334873283731a34238413183ae0ec2081c3ed0bd245ba075c41f24f5023e20992a8806f183c20881d6805b00d4332845c801b00d434591208007000c245877b0eee47843bb80031dce38440168037001a09442538dfa80e7384477b8e2c801b1ddc3b987a1000600b47088ee7006e129c0758e431c0a37d4020800c806f3ba470f8f2104a2452477e80cd1d3900b63bb87730ef61e84001848b006e3cac01682571c22478470f8ed11e4200cc7548073026100b60168f251dfa023c74e80cd1c3d023e8a48e111e4101ce1a38ebc806f1ddc24584a7091a00dc7548e2c806f1ddc3d080030ef61234253848b00e600dc12b8ee723c237b47168e0522920d1c02e8ddb057e08c4421886d06fa109c70240738eee1dcc2538e42806f1ddc3d08549094e01cc18e80371bd901ce3bb8df4805b146c77340038eee000c0168073011e3c4a075c24d1bf5023e2568fe91bf501ce7768fe91e2500b60018777005a3c4a01bc18501d500b60018777005a363c2568c6e805b1ddc3b98003006e040c016848b1d52023c3d086c50d3606140dc84ad028e08240a18e590a8a03ac18f8eaf216e113403941b9806e1ddc3b98003020600b42458ea9011e11343d086c50d3637d410481431cb21514075831f1bc642dc039c75d0afe01cc32b40eb868e0dec43480eb0e2218ca081cf3d095a390a016c7a10eee000c2458ea9011e0d1c362831d0cd600b4477854501d606141bd40eb90d621a447287110c6d023e76084ad1bd901ce2648554805b00b40258f0d026100de00187771b2212b46394003889a122c362869b0eee45a4001914900e600dc1e083b90f360f1c3ce8cb11a6a195c8448db50412082c27882b51a1634941748daf051a0b144b0403780e6000c8a4848b1d521e843b98777006e36e46748caf030a3fa46918c6f068e00bc06681311a7e095c68440378916000c01b800309161a6c6a54073800645a43bb80731fd23972039d1690eee1e8424580031d52395c0c28c910ee639e46498347006e00b402681311cb500de01b86c50ee61a6c477846f09de13942aa8e64806f15fc761400d863a456c41c886d006d000e001877722d203540064037884e0dfa006c49b1cd9000e01b87770ee63c5c36287a1001a45a42458dcd1bf638b407582571daa0c7433580390206086c1a08347106620dc41c8ded0e22203c409886d19f20dfc0398eb508de151402580031bc501ce01c84d109e238fc14681b900e607dc04741b989ca0ae46378c731bb606e46f1804b11de15542c181d1116106e62a680038372000a081d01b1da503ae6e680db1c0900de0cb87a0801b45a4245824d04a23b5478b800d009623bc2378c870a8a134401b849b1e0500de18e866b1c0a373471f8219051220dc41c88dd11ce1ccc31c86e2801b3c3475980eb1bc6373401b8d61026220e4006913281d700cc79a915a801b0fe441c88e7102620cc335822f0e963cd46368c711c0a378c6e684250a9a040c1448733001a03ac18186391bda0d6487c88650572081c3fb4f3590760dc46318f039e06035c7364f179c86126c79a4f139e26126c2568f2e9e2738dc2498e2c9e1b06640c88de29dab37d424d8ed49d670c6c18e8eb29def129c7904ee79dce387c24f8e369dcf12b42538f249c23123424d8e1e8f431dec3bb87a11c2139967a790b68f431ddc3bd87a101aa39948b480e31e251e863bd87771c221e840708ef68f431ddc3bd8f0d0ee63c5c708854f1112202c01a87a104a23b9c93fc05522b1413634b904c8f431dec3bb927f1e191cc63d087308c6f1ccc31b91388e6301042a4831d0e62456a825d04b0435379e0bf8de6a51b3c2c2538e08a50f179c8c252838bce135a93fc4a71c2137e6703848d1c1137c66fc848d1bed37be6f7848d1be149ce59886df182549c60f6926183f229a292ec5bf0c45495652b8a5d0b3e293a924c5ed0abd232e2a488caa473006c94a51e1a3c206642538f0ca3c3387c708848d030a38b47548deca29b0f848a6843c8e63412c39847b38fd61eca4fbc013002227da367d1e10de21e74367523786024ada914c41b0c2a42840eb814b2469489e3f491ae9cc71f6c18b8e63221d48961bb842ea4471fa497547c7883a1f1a8b3c40b039904161d2810498c700cc8b347b187e21ec2201c40318c521ce1c68872a4370e6492a51ef87ca49b2834c10b249139d62048e749fc317949084d61807a358237dc0610df53d4e031906897a74a1c7a94575881615d251ecfe117a6168451e4fe18b4a167c5204b47880a2d1a5a9c3ff07f60fe45a94efb87ba1e9a6e2c15b1fc1034e77d8e0109223bfa063c0c3019a031c0698dc4884310841e54dbf81ca037c6df51c380d6121a8cdc019002202728bec6ab0cad402e023846e8daf13e4805427b84f6) (ReplayFast.packedGroup 6 0x19748ec8d1e837306e465a80310dc60b0a0dcc199093a015c21282a5037212740188cc10d92332c3508505198d0a960cc849d084a01342818031054a0a8427986c92106332c64a86a10a1e331a281c49d00ae06e227bc49d00ae11d421286850d020134357879b0f2e11cc0a18749097e0c4c10e833509e613c415282c3033201bc47e8807057221b41a2c4f705f90b0e68d81990cb623da152c02f006231da0dcd0c30c5d038e03a86af04ca0b4c0068c4d00c23104212868507721e3c2e183c10b761e5c3cc84990d9231ac3508c670a1e18bc62288d100c61c448138ed3046a11e41a0834506860ae416185690ada15ac382850b210e22c491581c51ea600840d380e318d21b8c61f8c650f461e9440c40e3809a483a03ac4250d0a1a0422686af04ca0b4c3ce85cb0792170c1e085bb0f320f141048075189a316481986a306d631ac63383490dc62f446328edd11a21c44382823280eb1abc13280e300ea1b8c6ba407581c60b4c35782650d0211343ce85cb0792170c2dd820920661b8c68d807500aa12c448440e385a61abc132800d0b1e109435185c30d02082422685bb0f3a172c1e4903300d6196c34281b9054a035463d848901c634520dcc65b084a1a146908db300aa12c487581b911ae0b141b88cad0a06035466585a9191d163e32d82d30d5e09942128685001a344c1528d7b0d4235dc2c788d111ae1c441b881ad194a018c28180d5197e320c2d4c2a100ee23ca2c7c4250d0a3b72152c2a5220d120e25891b885a700346288d0f0b1e350c1698d45084a1a8c6a7869d1a9201ac026844d0412120c46888d70e220dc40d68c9f0a0632e4077802b00ee16a2241c4250d3a3524342862f095e351c2de848285a7163c6a1842505a61afc6a442d38b1e350c212868518a2343c00686af04ca12743ce87970c72477c1698d4c8c7301543cc88d10e2208d415c80bf1a9e143c64f8063210e16a606a8c7e8b1f343c628800d0b1e351434b84910b52352431c8d4f0a1e327c7c2806309221a5c02a88d111ae1c44813911d06e23b4c23c80210a1a0d042b4817302d918e632f8c51092201543cc90bf037116a6628858f1a8a124468783c70782082412b86751a5616a4360869905c2353c1608b668b5334ac687879d078e1e6c1e086570b520b848f38d4e8b531e64937458f8f3a1e6c104844f0b1e352433a90f68b1f343c104800d18a201542c78d530d2a12a47c2805511ae0dc40ca850c8b1f113c3ce85cb0f360f242e185bb0f323aa42c286a72066122c3b786590d8a0d0411b8d48801b18e412b800d18a2343c6a48cd500aa1a342c78d530b52203c6a18f8511ae0dc40c1850c901f314412b8d490b521a343ce85cb0792170c2dd8209089a1a048198d4522e2314412b8d490b521a344098d51101e0a8c8758d4c90271a3482e480f8b86082422685bb0f3a172c1e48681206635148ec8cb90062269a2d4c4a9093a350c6a286a70849163e0068c511a1e015466a863904ae352485c88450e220dc4468858f096244fc6a891d9197200c446f458f8c72095c0068d491a1e335485c871111a21a3415184839dba35320bbc02f0cb647a2006c63904ae00342d4858f1a2e337402a8695220e060442283711026357c01a806f09160c0c471831302ee203c8e4822d1b3218f48a788c482ef00440248cc3090605da409c2571a2e060440786670626238a407c2570f670a84399c0d51909163e31c800d0b521b8c3998d1b0cb612c42c747338dc61a242d48055220e2114388837111a23b74670818111c60c4c399850d1ac51cce371866705420354644458f8d121acc2c780550901163e46b837111a2163c668834b030215cc86746e38f3a1e5c16946318f3a1e646b945a984ae31846268c4921721c444688843117a0d2434686b30c6243ba169c2a32461003631c8257001a0b4c6308c4d189231ac34685a90d4e1c4421288d1203a3152169c44f0f3a172c1e485c30b7608241698d1719a2348402981810d4e40cc212867f1a22347c407850c85a7015416986850d4e366c67385a903022114388837111a212c4371450d89521432169c055089e1e743cd8209084a195c32c867f0e660b4c34680551a321adc66b8ce50f66234a169c73319ba357c6cc8181006a0b4a407c8050f6722bc2a747338962017e2538d5e801b18e412b83c507820da400684250cc6017c407873318c231348958c548e67203c3d98732901f1e6c3cc8cdd19ce336466b83590ede15a423c90e123f11ece1a381810f6622fc2d48d708f671e6c3cc8843108a42d41b890cf00de15a401a876f1ad11cce68b8cd11a2634440c0865f22f1003602f863904ae1a140068d17189a3344689849d22e6060424e80d500de31ec01882a1196a476468f917120b90036342805f0c72095c00686a11b3631ac6738d7b093a16a40c088450e220dc446886e381aa01bc82e8c8f006236dc15091d91995003602f863904ae0f141e083690e660d1c6248cdd19b2338c24e850f192e1b8c46988d1115e409c826850519b6003466b804d01aa31e403b82a109e60282006c49d0cbe00d4006859708b91cce2e185c70b121a1488f871111a2095c3998d711aee3ffc2588c588e671a1488f871111a2095c90686e398923374671849d1ffd18e613286bf0c7119a66b5849118e518e610483c50782))) (q (q (ReplayFast.packedGroup 6 0x3412a802d0736122c1e383b9094a12ac62a8c5d0d021224904866682ef08cc76982b9058231640388c6680a300b4317803f00a23154016868d09161acc32d8c65048e12ac62e4051a2a200b201fc03f0e222344028802c81b3197c254910480a312c4476403f805a12c40068255005a0144070803e80e31e743cc857e807f1a3402a8d2d006a197c0388d3b0d6e197c46988d7115e0dc4882803f0a1a151465b817300920cbc09480ef02f6334a038c65f0f361e5c198867f0e92151422e8f9f114d0146016800d04b20954212807101b201443518fff1a71014606c84251b460ae46978ed71a761dd402840d9884a234481380d91a721a8c3508d2f01c73b3c69e40d99b460ae40d68c9d01c6036469840e391a21a3407180d518f9038e8138681091201dc6979111223a018c66940d981b231f403b85051a5e019c05d407180aa436c03880e301ca361a071c177005901c6016868d1f6e015486d807111a2035c07181779b4603b615c909281c7409c3408cab1916122403b8d77223a44440318ce280e3015486d84250d021134016800d04b21e742e583c90b8616ec10480710d4240cc6bb88c70eea36c2038d1df00aa436c21280e30d4601c2071c4250d5a16f46d04071884a368c15c80518f324b4a026c49b1ae100b6006825904aa3184010c0e11a6500361e083c5001a0b4c010807100a2099468b802d06d6366c0bb804d0f6603b40718cc282ef00b46cd83490b9616ec6af817705460a846ca8501190a13645e04177806a366c883884506e201540768cc3031a129c03740eda3b21e22071c18d1186238c6cc8313239100b62e1802d041216ec3ce85cb0792038c6af844d206635c424d80e31abe10943508d970b8600b410485bb0f3a172c1e4844d206635c43b380ed0a1e329c03180ef1fda01dc39940ed8a1e329c02a8cc32232200c0d38f5281c700b422a803502ee038c8dc8805115e06e46ca866501da44c48ec8cc283731e743cb82a30df2476426884591985038e22a80e302ef122c754830281c7366401a854f00aa038a076c03500aa0a8464284d908b6038e444880b224900b602a879b0f3218f433d867f044e1a041128d951b32357c01a80e31ae20c0c34b802d223e0d043b78569033204ea071cd5f1b3201543ce879b0f323aa42c2848b0ede0d04016911f04621a441bd402d806a210442288af06e200fc016806f198615140b9908a80a31afc1048675005e095c03882d30f3a1e6c212865700a2356c01a866301c634bc1dc83c10eee1b1c21d84291af9038e6898d7b00eb441c42283712371014602884910d8e2742028c0511ad234b41dc83c10eee1b1c21d8d6b0cc610a2028c0511a2101c601082d30412318412b86750d7e1094017879d0f36195c0388c6b0cc6313c1dc83c10eee1b1c21d842918e501c6626805187820f143a5834906d62682017c79d0f36113c87b402185a600341e083c5005e01446268c550d1a197c0388c5900ea000402c8c45200e0dac63583490d6631ac32f868d0f361e5c46988d1115e1c444748233057200842b487590e2e129446c8c6908ba311c33f82a4804301ac32f83b90b760a0484381c50176122c8e5801300423dc422e81a70a8a47f203ac07118b21a343cd879922a223443889053223e31ac1a0858280e347e432f848f00c2120463584450d1a0814620812f0f1e1e6446988d111ae22bc3889027046a447c23c82b906820d0c2b485ff21ca319c287850b0e0231148848063210e447429b8c4300e200ec007845d08b6176487988b901da00fc1374051805e1abc13282d3001a014403a80350cbe0b0a03ac49d0d16344403a8d6901c6127402b868b0f3223443889027046a447c23c82b9068215a48728d650a1e328c031908701aa320203ad107208205da028c02f0d5e0994169800d04120144688805500ea441c38888d1096205de34680e3a1d61b8c6b140759ab61e6c3cc8d6900ea16143538ea90cb21dbc245909680a30b4c006865f095201440bb80e3115e234c35b88a706b2401c69040e385a60144254865f03720dc446b88a701c506e6169805101c601540c9850c82ef12a432f86890d6e234c46888af0e22441c071c54f1a3d0146254865f006a1e743cd87970cfe038c34486b711a6234446b88af0e220dc4882845b220e151426887490446087419a86f9196a346c0c6817700de31ec02890831935038e33f84a90cbe1e742e5879b0792170c2dd8797041206e4227865720661a1435b88d311ae22bc1b8910501c60a962a283350e9106e6254865f006a344c45388d706e2120a071cd21199601540c6850c80eb1e742e583c90b8616ec6b48d5b089e40ca017c2d30d5e099403a80e303720a94017865b0cba1b8c6d2402f805e0b0e0cc88f6837306e42ae84f6854b0b4c357826501c60b0c0c982a4858710943cb865b0cba32346d282a109f241c2152c2d30d5e099403a80e303720a9424e805708ea1094342800d0f2e1e6424088a711a6234446a88db0e2222d411a82b9015e0b0c350878d068a09fc10e82a305f60a843f78c8d1912322c30b86cb0e0a16b4370872f17610d1645388d510da199c189834485871ab46478cad00c6448a152c425054a00bc63d82a10cce476468f88c711a2409c7678d210d4234742878505193634542798f54854b066416188f70546) (ReplayFast.packedGroup 6 0xad4280828d164113e61d98f4681cf039c27c4507803e19ec8fd4505802a42ea281c52117fd13e65f28bed0b2e29121c1c41702a60e0c8aa44f7920e39d226cc60d0f89128e2dd85c30c5112461ef81ba891f1fa47a544898b6a48aa1c0c3811ff5120e17c843a89030f948864475881e3eaa22ec4090e0a02bc6f4445b9b5e0a2c6a04459800a051c1458d3088a30f1c228442587c2109222bc65f008244f222ac7ff098d114e46791a488a30014157444f89463c9a181c63306050aae17b82aa889b1fa4771443b87ca10e2216c4130fc6463a215c41f05cd10a63a087e91db5109e20b815322a9071e1f981c6884b0e04885437f883e474a1bdc3ed06750d9e20f922a86b30f643f890fa868b10448cb4343873a20ba062c0c51b92032c72540c581aa03146ec4331a4220ec2197c4c30a3e15d2169c0c50196371a125cdd701aa392200fc01f04962742161c7490f190b062089146857f02bc74842ab881e40e2152c60f054717ac313426f91e21c3212cc7710149095620d91d2846316d47a34073893612c42538f1a80b318442e74025891a126470b401f803e122c2988230803f007c22680590936123422786630462314c12a8073004a37f421689ba804b007c02c848d0936113424c8e17089e198c1188c5304aa01cc12d8e07085626ea00fc059091a126c22684991c2e113c331823118a609541d0844104a20be46fb86510c96007c226802501761c3c6e88e19058a25fa119c4a51c450166118844d089e198c12c8c5704aa01cc137805920e626ea02cc44f0462113470984a51c4609bc12882571be237bc227825b1c12065c328864300b238941198dd3054a1bd427a82a2854b113c15482a3818a370a119c44f18ae007c012823305ea02ea119c6510c86007c2288453004a1bcc2f485cf0c1e02e202cc44d089e384c00f80250e6238a43b98e2b0d2a0d241be88690e2208cc82982b900b202ec6e9426f889e113470984a51c4610ac2168df904b637fa12cc231089a113c3318d590962129c12a8f211e360964215842d251a096c77c425993761134227801f004a0e8422082f9019602ec74b408589b2021212ac45108a6187c31085ce846308c4227844d04aa384c2498e1484ab127c2468e208463129c118424d8836075a125c44f089a1b1c25e4247904a43ca118c44f089a12b424d8f18844f078c50642258d9a1b4417242058c7a47da0e8c66b0082412c0e841b980a600cc0c0806e835b010422e41778bd20afa076c6a90f11038e31287ee81bf141469740d986fe22bc46990ea80e341ec86c404d8f3a1e64168926a806b00d4161403f8e0a303a01dc03b18b212b46b6403b8936124c62e402d809a3182010c49918b1003681d8c5d093a35b2002c00d000a122c7ae8005005a00341268c59096235c2002c021005a00341248d2f01c20012010c03b000a0034124824d041200c433f8021006a038469d90ab21b100ee01d8005001a092401f403b800a00b4006824904121a0401880e11a5d00c63ce879b089e45f2002c02d001a092c124824d0f3a1e6c1048c6118b2113c35584250cae196433d867f0442089c6328c5118d218bc46a886d11a622bc62a844500da1aac2a490d908ae001401d84d1188601c46338687006101c63ce87990e1500c662786fd0d96442438b8c6b00623f3487c8341222a3122018c3c70782420c172402d801a092c124879d0f360ee42e183c10f32171c23a802d18a2313c0188c55089a1a04212904704761aa46338c6b0b0e15bc21c842700e100c6006802d0062093423a85bb0b8e115425e80d90cfe31a42af854918090366016800d049a318423a8455097a197c018862f11a622bc223879d0f361e6410480d918ca274460789cb208e195c633823f0d521b2c5de86b118d503663ce879724621bc415584d1188600ec46040cd902e319a038cbf10e0a2d6a02ec50518ce1a943ce87990a0e1c5416e8c4480630034126802d09323182016c02d001a09241268020805b1274317800d005a1094354824911a2409c07080e2805b1274006824b049200b40188d2b1a86354402e8223043a47e401a88d3115e230426880d7019a31fc8418c9e80633e34018405d8cfe1e6c3cb87490a8a47e47cf80d88063064c0168d67093a1a2c02b803100ba47fa018c8931122202c46b806f01aa43ac0188c811ac632f419a832a80bb15a4006857119ae01447678d6880a31e6c3cc86a906ce1dba016c00d049200b401fc0e11a5900b6006824b093a015c1248ed711ae0dc4286819301c234aa006c02d001a095468680e1189900b601f805111a21c440068255189e00b462c806121b6319c0768cf8805b00fc016805111a21c44346879d0f36082422781ad00ba1a8c03884250cae0ae462a867f046a3f6c2a48c6880bb00b4346803f001a0954627805111a21c440bb83410f361e6463390db00ba312406f858318d5037e01f8c6701be31cc0068255189e0b041e383c105c21e643dd8b8281bf003412a803f189e0144468871121b60004005802d06ea235445a8fb7188a1a340bb83a507420e6c0d681b911a622bc10287790efe31ac634865d0e2e43648848c550d96199c2598c650556317406f8c428373313c1e383c10f2e1e6482282e118ce0b0486d8b6916aa28a45b58b4100ba1f4c1808a1701fa07fc2d341ad807e)) (q (ReplayFast.packedGroup 6 0x340a38cfd0272312a006c2eb000a036400682610c5e234c7f1889b0066317402e8c5881cb0bac0c0879d0f2e060c175825301ca096a137c79d0f321a9416e871484b70014625828b18c90906054824084a711646c24241800a0bac7ae8260830719e43794181800a0f1c1dc82ad108e1142038c0a900e203666c080e518c101c606c800900e2357400281470f3a1e5c62e84a9030209fc37b928b09a236248ae88af11a644fc3bc8d8a830312a4002814700821e743cb8ca91136134441d86f1110e19dc2a78d88819b01047f1821b115e06b410184450f2e1e640c0872d18221bfc4644071815203640c184a10f3a1e640dc80e5019a001462580410f3a1e5c343909108ae234c2688fe319be09fc37c867700e231a211bc03f1a0506e6175818d800a09820c1c0e518a904e62578b2281b302a406c8d5f0c6e00146798d6305160f1c17583b9055e2c8a06cc5bb0b9613ec17580a90012001409c8665031a1a0c0dc823701b2051c22c80412259036611b80050942060c06c8d04846f00141e382eb07720abc67e8d810516135459641b9803e16ec2e584fb000a0f1c17583b9055e1e743cd86850cae06e467e8d81051613544b241b984161a3431b8d1509aa27020c6c77f0011060e332804105163f9a09ccd851b2a12843bf801f1b2a00143ce879b0d06369409c86850d1a195c1058d1a82730014680804100e102a63c1800880c30654626404f96f61c1461b403f807e2d9a004c04f1afa002424d8c72801302a46ce804f1afa0024030877b0ade36f2030c0a91b3a013c6be8009027236d40c188931012094c692806121b6096c6a04183a09a094c6924139815236740278d7d027200220c0c041115e3f8c0d6872f043504e634c879d0f32094c692869700c24134449880904dd02a60278d7d088e00240028d0b0406170c3cc85c70cc212640548db5027236f42c3856f18120e3c37f86b1177504e60548db5009e35f400484990d16001468586610eea1adc6dd88d311a23f8c8138d612222143c6668ceb1962066c077836300c605b42b491ff18e502a60278d7d09321a2c004879b0f3202a469286a502720d843ba876f18e636ec2b491ff21c2231a09cc01f0f361e740278d7d0152349482386a504161264357800906ea170c3cb85c71b7a161c2b78c070f0a1d143948ac10cfa2e646018d6b0a8e152c71e8301071e2eea054c499000a342c3308061015236f48fa90e1219902a603080051a1612643458661114e08dc4688341204e1432027c04f1b7a170c1e083c50b8e02a46b5813919d6162c2b98ec51a4a0dcc1a98bbb094e31ca09cc0a9009e36f409c915f1b3904e60028d0b1ad619b402080090f361e5c34484a500e2236480e8dbb199a234c19980ef033622bc40a81ad00861514440828c815302a434e8d9d0272013c05486ab0d3a34940c18c728153013c6de80a91b3a00146858661030247d44698fe3001231cc019889b030634941058031049e19e422d4183800a342c6de8d9d0cc247d401988d706e249fa0c0c0a91b3a04e62588c7281531e743cd867300a733147e9404f8b860f047548131009e3674353888d0f3a1e6c6628c730ce6129c6b5404f98e63aa46758183000a342c01984b100a601bc1b888d70cc2229c7ae8d24801300146858d5518e6002402781391b3a19840c080a91afa3aa467584b100a606e468c83711a4a235c83e86b704ce1a1c1688db4815300140548d0a8303001468581391b3a198402780091aaa31cc6de868904823d746be849d1b5242940b98181031a23446758ccd204e03bc34991fe848304e411ec00504c504e609c8787003e04e46de8c731aaa06640028d0b00661e743cd8671047a195c017869f1afa47b4692423d827236f46398d550332013c0028d0b041634941a488e313220c6c2538ccd0e2635aa09cc01f1aaa0014685879d0f360ee41e2869b0d8a1dcc00186571b760ce418e8984809f08f402781391afa3b141e083c5240e3aa43c5423d809e082c09c8d7d006235540028d0b18e600cc33886731b7635ac8ad883b110e153a09cc01f009e082c6aa80051a161e741e3879b07720f1409c8d9d0d3e195c33886730cde2f8c1288dbb0cd236bc6a082af063a0a2c5814139800a342c6398d550153064c6d4404f868235540028d0b18e60f041e28d2506d60da475480a8801335540028d0b18e60f041e280090682013c692836900d602a66be8ed301522112027c23d00133554639879d0f36170c2e3800900da01a46be8ceb0302013c6de8591069615dc5dd82410cd2127466286731b39013e0368d7d18e60014685879d0f361aa466286c51b523672004c01f009e00746aa879d0b960f242e185bb1a4a00246de81391afa01ac8198ceb0d8a1e3433e83471b3a0adc6b54139801236f46928d550f3a1e6434b8139108a33e489c82b919d6018c65882c508e236d209ccd55000a342c63980a986e2318a004cd25009e355482988451122002403581391af900266aa8c731a4a013c82988451122210c85a834919d6060409c8d7d00ce32c40548569015a002209ccecf18e502a66758d25009e0014685803304060f1c2e183c100ce32c40ed86311b6a0ba4162897515762d2c09c80a9001d1436350879b0f321dbc2b484790932000c6ce428d9ad636bc0028d0b078e172c1dc85bb1926) (ReplayFast.packedGroup 6 0x170c3cc83c50b8e1984006867d0e26195c19b86850d521adc2c388d31fc600045ce8b99043608fc01e8b890eaa332a000c01f00161984003803300761e6c3ce820b0012003433e86570d0a1adc46a88b511a2409c4698fe30f2e00141e283b90e260cdc3a485450b8e170c35485870e521e64010802f219a15bc0008c09180e169c44d823b0bae3bec5b284f711f100be6a2831b197d00860108d52801b007c00580070066002410586af0f3a1e6c006867901da195a006c00700161984019803b0d5e00346a68d751b4a1a2c852831d11a623447f190270f12086c888800119c211e42b48050801b007c003800b0cc200cc004803b0416170c1e08035005e013434590a50096234c46888d71fc6409c1b882192222010463f8cd500d203bc0064041863a318c6344035800a0f141dc8007067200ec5cd40098076002c003800900a600d433080411a86356c85288d706e2318c62a4041808235147c68c508083198407b80571f1a35e402a80410cc21e6c3cb88af1fc606b48ae8cdf0436151418987490cee35d436f8c0c80af19843cd85c30f2e171c62c8c69226a429418988d3115e3f8c0d6915d19be15143a486770ee231942c38c6b0dbe15bc603405591a647d43b88d7a806b00142e585c30b76171c6798cf50cbe001467880351895014e7ae80328077002c01984b109323d7462c403380161abc003823c805f35e418e8d44805b2ebc58486df1745002e005800900b6001c0178251005a1df4634402d989a00146258c510f3a1e6c1dc83c1078a1ca418e8339005a1ddc635402d803e1d2c1a4836b130200b2017c00b00b600240038251000a00cc017805300763412017c00519da33c41e383c1078a12b4253849b028e33cc67b91490c6219cc3bb802f19320ba4681836b1a0e0b141a4897280770014676805519e2172c2e185bb0b8e410c6798673007633d436487771a0d00ee0028ced19e20f041e28777005e0dac6838349132100ce005805b0012001c12880330076014c3bb806f00ae354c02e8d2080af00cc02b877700de1a7400283c507720ce402f819900c20c74471406f9aa2347c03a8db680c3347c18e80f7130a3444339802e80bf00cc6a88d0f00aa017c402915880bf007c3ce879b115e43646a18673139a195a02bc03300ae35146878195027615bc3bb8d5280af00cc02b8d791a2601768ad88352371015e019805718c620144018fe3204e456c86687771b6d014e005877d001100ee00580530cc600ec8b4849b01aa320a029c00b0d8a1e6c34e879d00a5016e005879b000e1e7400f902500590136002804d19e2341418f8cb2809b332418e8321197100b635f8ee080430014683831b1995002e00280070012098c2e183c1004204c4630802d00be002c2568d808043082c6308069009a3aa40188021094e016a010cd490042016e6af867d0f11008600f800519fa170c1e087f900410136034820b000a33f463080331a9235c402b802d009a05cc037880510063f8c813915b1b321dc48668d9a809b35240168c61009a001467e8d4907720f1402d87130672366418e81931465016e0028cfd1a920ee41e283372406330a026c01f18c235c402b800519fa170c1e08d5f06060514010ccc301de03546428043001b00ac03b904e800f0024054800d000e31843cb879901c234cc21b87ef0efe1de430b8d991b3606540108d71009a129c6af800b819603546538c8500160cfa026c00519fa065401985c30782413c465833f1abe18f406a88cd1909008602b849b2001001e0038021015206e2010c00d0a36002400287791eba01346258c6b18b2080c3308689088e00843bf90a518d2234c46887170ade409c47491090eb21d5c23c840500b61bfc2628de8809b0384003400b8c7a2332003c0a90012001c0058d0d189e1de402e8d3d096247d446890271d9e3d74697400b800a08bc130400780120034026805d086e1dfc3bc806100e212c4346879d0f2e31a463587170932129462c8c550c62319c0038fe311a63b74632867919fd001e34682030f2e3584623804b0b9a319410c86cb1dba310c46988d109e6442438889dd000e002c4fd889b181608d2038c01f0d1a170c1e087990d6e234c4688fe30e2201c482781310762018c6348d61188e03bc0cd86fb18b218c419f8c670c9a033401f8c55009648d2038c0331b46226c15c8ff080c3002421b87970f321fbc30b8779009a017403084b1049e3132030c5c30782413c098824f00c6348462680611b5247d468988d5116a3f542b485aa809b00143cb879919de10dc3f7877f0ef2185c03880cf049e0132067c0050962312a026c3b90b860f04827813100c6312c02682b920ea0bf2038c00500e2093c6764071800a312c11780051a0e1e64258819500aa013480082b919ee482c11b405d8efe0172006c00901520034038818c80bb0014330865d1a0901360028ced1a0a341c6d19041227d0036006805d009a09bc6988c9d019e313a02ec009015200341278d311a72037c0028cef040634e469986870cc234c402e820b0f2e00c48938c4f11a63f8c06c8033043634b433e86791a7634dc3658c0d139e1caa06cc00519de1984020913d09aa34dc33b8d931a7501760388f5d00b901c62e185bb0f2e1e6421b80e280bb34cc69884951a5d00361758071030202a4002824101ca))))) (q (q (q (ReplayFast.packedGroup 6 0x3b942178d271dea21f41a78871050a25aa106c16f041226344b789a307f20ddc1808ef11d8e10bc6938d29050a40aa0a4c60f0f9e0b8c1b940d785e625aa00ec3a504160824131826f05fa00743e780c108820e94106820f0d8e06940d38001004606c420d815507960fd408a89cd13d616544f2402383d6256a00ec3a50416083400e8027004606940d3837d230a484426b81710292035a220c26f136d10fe1d282f5204909be1d287ed003a009c0d281a706fa484431384d70b8605c413782d392b6077c4a1424b85a6092a1bec017004e0df2218c3a5034d0df62f285eb02550dce151894686e317948c242e38f9e0b8c0dc894286d31f842154367871e1b1c3c442e38fa627f2060c7e70bd2008c06083f3230e473c1b39211230a18ac0e284f523e61c647a5895b05c607ac4d642e387e617a43f384d70416007401180b923e6052438c82e31e9607ac4d889bd13520d844bb43678182473c01392d086c706ac3038348818303041b8836303ba24b21b1c0c1122e07941b841e18a56188a060c5e90fce48441b3918506e20da41c891b503c2030420a8362818326f4329864d003a008c4bb871501821c140588e9483c30dc40f0894286d31f9c2f484d7242246141d2836886e317a43f3921112b50d9e4ad836706c50da63268017003a009c32a81710ede06848c5812a86c742541b1436786ea1f9c00b8027076636ac09581a686c707ac0ef893686c31764162435382b6159a1a4c4c322c90d1e3f38f94866f1cfc7a7432f8c224b0a190c52b0c550c6e0d7879707e63e0a137c1af04dd0c363e8903e84df10341f28f8281af02e420a82e8818f105413882e5035e0fbc1e5830b061a09bc04880970019030e06180c71b7e375406b8e468607185c8768a528593009470942c78f22176c408423d88363dda02dc5ff0a4611dc28c402b80562edc02d823c846f18541b3405b80562edc02d81fb147508d620d821880b700ac5db805b03d62b4a02dc28b17a217ac0158bb70c1e3b6431387cf0fce2f3c02d83b308360a0c5a7903f046a2c44295823680b717ac30786270f9e0a2c5e8899d1eee075c933814b00aa2c4481f8b4f00de21e402d8bc0856f0bb4814428b8fc206e209fc60b0fce189a015c31b17921fb415b8ad306060e8c1f2843d08262f442078b4f088200ac17d903f162100ae145831b1792040c3e7828b1db617dc1f2831b17923d1c0788287230e1e5c0d7802b21a610fa015c7cf20e6103c5a787cf0516461c18d8bc9050e2e2c04186d905d61c6458883d504d20a4c425882710a62d3c14587cf06362f2438c8b1104d20bac15b8ad3133a00ac5e88609081617dc3cf842309ae1f645e389150e2202ac8b382c9058e04fc381911e86370adc0f68ad285172f3c3e782b715a60a2c8c7830383ca28ea145c7cf056e2b4c211899f13360fdc209840f17a22d3c3e880ab179217ac26b8bc706062f047a48b1105de09a414586dd0db602fc05e8705101a3a443a687510862079431d8e9510de0df2181c41317a21f445e487cf0bd6135c5e3840f169e0adc56985df058b06ac19742b7933a0adc13cc3e50bd60a0c13c8f46856f2f2415b8a3b08220f944ce82c5178a0b44309859b178d0b467a8926700b90b1615b85a114750ade1f281c324262f142c98bc6855f0e84241428d8a82057c2c5428b8bd60bbc134899d050e0f947a3808304f22b4c0f28a3b1f3a3dbc5e28b8b0e5e176c9424279806e06648e6426f84e20b7c7c085070559096e1ce81a084a718343f284130f9109062b192010abd016e2f582530c4e1f3c261805b1622490c12d405b8f9e267402a87e117a2016c22e8b4e80b7006c41180970f9e09c41228ad3081602b46f486fd04822edc20782f700b5096e3f38bce84a7146c31242458c1e0762120c99d040207ac0fd8bc915a628ec30781d900a908de11b823d84022f2211bcbd11782147c4118091012e17ac17883ff0f262f044ce81eb03f62b4c51d8fc701be2f147f985d9014e18143828f57092e130c44f83af102237a429a87cf1d6d08d63e981f7151a40fc588809b0a5908663078f77003e075a101c60b054506e62f591a2835b183405f419980ee010c00f418d9ea20ecc0e241838bd2183c1f98f47050647747bb81d700ee007a0c0c3f1240a1ec47d886e7004105e63b2912e828b019c7ea413ba03e154c3a441398c162932098c0470dae11cc33e87b6803f007c7a04121803e398a07bc01f245103b600f89f681cb007c56040e3803e47c206fc01f11e9036600f8442819f007c48940cd803e1c22054c01f254101d600f817880e3007c090406f803e48d2030c01f04f1017e00f8f6c80bb007c8f5405b803e2f4a02bc01f1fc9015600f911680a7007c122404d803e1d7a020c01f09d500f600f91da8077007c7e14035803e3f12019c01f20a900be00f90468057007c2d74021803e195a006c01f0055002e7e98647099d002630887630f89001e17c87ee800300cc7ae801f001200ec019820b00161abc00380050f3a172c3cd85c30b76171c0008cf50d16003401086a90cae196485288d1204e47fc6254021803e171c2e580050b8616ec67a800d04161e743cd87990b0e30243c4867d208e195c681823b1f41003600285690ade15c46838051199d000600f8007001600cc004803b041600143ce879b0772) (q (ReplayFast.packedGroup 6 0x11242ba855b0f2616f449c89a5135606a4293808909ba225430288748b7b16f44a2455b864a18cc12f894b0ab6077c909895e8c6724e44df81f103be248c1bf89508c5f0c944dc46298bd21fac31345758ba2189c19285750fd624e42f089aa8aeb15d44a485e113bd156e2ad894a8c0f182c2f385ef8c4e173619287ed137116f60f881df125e484c4ae45aba33e1f747fa45838c1643522b5c03b001a119c2b045238002173a192c5ab13ba179c2b5918513fe160c0c189cf0a4611243078f612422267c3e7845d12fa106c11e91d3014e27b419288a10fe516ce85b8fd50c7a004423745af8b5e168c2ce89e28b5f24a42ca892a846b0fbc41180911e8e025c11a45ab8b0613440c181f7128a16a62968ed8867f42c42c48767067d160e0f5895c8aff43c41be8f711d9515ae0fd892e8a2711244cc8979016220b426b89e289bf1f8405241838a26112426f851b0a5615ac4ee81f7128a160c4ff857f13f6060c152841b0f9e11744be457f83ee251430784490fa61174921897d12da106c11e857f03ad160e28981f7051625122bfc5eb07de208c0cc8f4689bf137c0fb851289bf137c4a28ed912b915ae26f895c8a2b0bc481445138b06137c28d852b0a2a144a2b3c7eb0bd24842289c9b913ba1114223844912ba47342b380a70bc2022426e8895113a144c2ff860513e2484c2adc1f1126114562ad89b909c61bf4295851b09be111c224856b12aa277c13c91cd0f2224f405381a90bc6145444f85210bfe276c90981f1124d15ae27186fd08261f9428d84df088a111c224856b0bc2022426e8895113a145428880a70bfe473417389588ad71f9426f8567037224ca2b3c2791289156e87e89b889bf137c2b3911b13fd137e2b387e709be182420585670bd21e7c22384490c56146c29580ad0a26228c41881cd09ae156a26fc4d10c121e4c2b385e90356111c224856b015a144c44f88a3112e148441885e10bb207940f5857f0fd6135c26f457f924626bc8c189388adb458c26e45678afe14ac4ee857f0a56146c4fd85670c0e079c2b6457f8afe18aa2d3c44b088e1d542bc457f8fda159c0f389b883c3179c0f0456793f607ac2b3852b20f207ac4dc45678c0e159c2b5c51f13b9159e0d5844b089215b44d589270afe15ac2b382c7113d15b63c881ab088a112c22485df10ea225426e808313720a1c2b645918bce3f222c7c77f034d161607d81a68b0741e44dc457f9f3a15b62b685758bc6177c49e456d8f2206ac225844910ee1ff42b5c447089202b428945678f2206ac2258447089227642ef8607063302b418c88768abb1f9431344df888a3ce41f386d909be020c14389411232100c0ba89348ab7277c4ed8403026607ac4cb8927236a26aa2a9c6132061152e1f090488a8f02bc0568ac285370a6c050437b860a0dea29bc4e50ab63fe2290c4490896204228ccacf03da2ed2287c60f01c6075a286c3f31b81141e36c87cf230d140e1f781c489ef0c048bf43bb87763e1a262c7e109b1005e00b84c4895f005c2574199802e06620c0c017030108d600b82348433005c10c40c7802e031a168c01705a109e600b8278803f005c00f4121802e048207bc01701ed03b600b80ec89d7005c39040e5802e0392071c01701c5037e00b80de81b3005c06c40cf802e033a066c017019902a600b80a880eb005c03a4071802e01c2037c01700dd017e00b805e80bb005c02e4057802e015a029c01700a5013600b804c8083005c020403d802e00f201dc017007500d600b803480ab005c02a44d5802e450a010c0170041003600b800c895316d40eb444f8ec61f32169c4091ebd0836793844f1e6e12a471b4149a1421fba00bc017136e08040fb81fb13e6250c106892c802f13544f98149002e0b4a0a4c4d513e608340a444d583f207f40f68943125a256c9098f9d13d6164c4f241498292005e3f68345002d05be20e816e898b17c401a8f4e895f1fa41f380d8894317cc3db449d8fce431224ad14b25a108c611881d68907193c37a44798d8a4a7a238c5df098616ca001c78700061e3222dc3f32195005600a801102d9116607d81ba805f3e4401742af881e0aba22bc51d0a050d161f08344804b126c012445186f248da074c5bf01d10d4e2f2917a866f0e441a9431b8bde0cda146c6130519060e18d818288870f8c94c4381881a0e02220c60922cd082e0158a8c82f31f840bc4031841600c221fc6e9243910be0028c4a86fb499c43d4071a25201c21b9c5ff2495014e20a8052869f3dc492f43258bfe491a171c3dd24290af6204880c81d31724074426f8fb636aa12fc4130fc60b9a107d23f238908368de8016838f0ddc180832482df18343e540fd860203f2013c5f7038d008e4838871057a1efa00ec7050162466200bc01d125a0074011816f002e009c09483a10413062c0ca81971bbd05be011801d0f02183c0a4c92d03ca256a06bc18b032a05fc6ee40c187723d1a011c01d125a07ec4db401d818227e400e844103ee0b8a00ec441004603044fc844103ee110400e843f1dde035c17589431f8e26744c4897b10b6279206bc01d0182250c32986451e920fbc3788fea803b11041d280c10ca61914379801d04be035c0fb80231dde0524106899d0f2203040a486530c8a1bcc0b7820906ee2622104c3f9041608243d08ef11d8e) (ReplayFast.packedGroup 6 0x1e7c1d483e5242e1114223861b038224c412f87e312560eb477185990762246c490816b02823af475f84b31d8107062d2859b03d207044ac825f12bd07062d381c087531e7c1d485a50b3607fc0f489a5136604ec4a843a98402248a0e0c9d5027627c202fc2010bae112422587910c3202ec1d488f910ea06ac02f81c11f3a47141d589ab12a221e42e643a980be18742eb83a91f3a070c08a83cd0f4e1ca49228201135626cc3b4859913490eae10089be8753017c10081c080bf186c30e86190bae1e44222844b089217f402f8875112a1374041865080bf017c30c861d0c3617f42eb84db0db2156c26881ab075618e42a681ab07563ee430e864d008e02441d485af12ad0ea62eb861d07521e9c39490fb1316044c325463992ce25c44a6859306fe25a21d5cfc71f3a08044b1405f8c32187430d85fd0bae156c3c8844508961124329808309ba225444c887507561e9c3948fb30356017c2a6c9e912be164c87d89f10c0e263a02fc445035618e40898f6f197616d42a6896712ae024420f805f245518e631c89e68ca7187430d85fd0ca3468431c91c513cd17f62eb855b088a1124480889909ba020c8e291a113ce175c4c585fd01f606fc1f7896c8c9b47147dc91a10356175c3268651129a253c1f791910bf919462c9841f23a627b2326d1c512ce255c1f782b521e206fc139811101bd192e1ce833c8bfb1114225872f21f640dc2a841c18382192c1bf864d0bfa097c4a8464d86fe18442eb8791088a112c224825f135e26ac4a885f51e9244a40d58963130621d43b183dd0e5e229447c85510f4e03ec3e78a0b1e8d192e0e089e1137e17d443c8faf200a024c08383a3064b46fc00641c1838210b44f8859313d102ee05d83248c7727b42c989e6864b27b4192863b0b261f4430d864d0402192a326cf9d13cd192e4d789ab1f8e156c4b1463b8b3624ba192c9ed0b26166c10081ed0c960c944a8863b1f3a246a325cfaf0d7626bc08a8922864b27b42cd85990b26080430d8f490bea1f442eb8445088e112404c80930c9624a44918925123a0f94802852708be0f7483580350b7e492422e8729123e1e9c2ef88f900d6355c192464b8126026406f864b21c60702325cf9d038604544d283b31d1a3f0226dc4450896112426d889912020eac3d4463b92b2164c4ab41c19366164c4d740bb83821f442fd85d70f22112c22480bb1f3a070c92283b3079a1ca48e987a711f221d40d5820112a102ee0e087d10bf6279c31d921302aa474c8ea83b307ee106c303864d00ce02ec03b81c50b6e192c858464d8fa217ec2c6864b8e961ef448588fb21f608044c1463b86861f442fd85d70f22112c224864521f618ec47c464583da253a321c0fb086118ee43a81ab12b918e687d898a8b430e5441741c1925e16942d081c113cd17e62d089e6838307a40e085f912b907063cf8639027607fc4d2413b8c26485c29c85f1035e043c7a78f470ac207043a183b30772118c09d81d700f600f2087c6130a72043c08f818d23a200f4006847b0aa5063630985390be206bc0ea8f51031a00f41e091008c7307fc4a842d384d20b4a2adc6df0ab518de30982c108223e6c8a286338332075a317d23f1f5d181e0aa811304b517e63098526821b15040af810d1ff917be93987a88bc304540e18879238a0ed4049906901be00341d9924f03a5177e20d806f03a517763f480c88b9b024c2d7c0df21e1169e30a85268adb00d445b45458fde0322293c3e508220b421c2c3f30bee04c4013804b1b0611cc33c845a86f70e141bd4521882212a48024513868a0eb218cc18313e907268788f9b228a066485041838a2607242e68319030615b42ca89d5037224ea289c1c90b9a18bc18c85450a4e060c28989c713e2183487e841313de16bc3138f452362179c4c383e313b60f6c4b44513839217340c185df13aa183431591b70c4d072618c856d0a2606a42ee81c90b2a18043c98521115a18bc18c818312a600dc09785a70b2e264c77789248393060c0e483b10ada177e2ca83188a27144c2f385cd0ada0c640c185e08a2715b418c81830a2616544e145138ada18bc18c81830a2606ac2ef82790b2a254a2efc3190306165449d45138bbe15b4289862f088a1124192889509ba020c14389448bc3165419845df8ada0c642ed85d90b9a060c2ca862b13a624ec7fa89c28adb149c4f645138a3641e43174325889611243c9860110e90c6618c83250a2626fc1b889ae8633144c2b689e70bbe252c83c851b03521794225844708921fb43c09223242217e4500895f0f22178c18c45df8c1a1e022b6c5130ada177c8d489e88bbf1fb47ce8183037224c42ce89d48adb144c29391a913e1144e317856d0fda144c3078279096a24fa289c5e10ada060c289895312ae24cc7ce85de8a271fb40c185ef20f2146c30385eb07ca3e748c78ee30a262712303c56d128917be83c851b0bc215b43f68183089202b40f283b1105a24648ca89208bc315b4293894113c609e47ce895903ca24aa289c40f0a2515b62b681df12b915b6317860f0f26149c3f690790f02484428d89e30bce18042b689d88bbf167448d45bd8fce48422b6c5e10ad915d63f682a28adb11142258449035202242b645278c16149c2f585ee8ab7111422485df22821ed2293c6070c160c940c184450896))) (q (q (ReplayFast.packedGroup 6 0x340808779064919960a7800c895f04742dc811d040e12bc0f6825f0a06198e57b87d115e919560a78107034116e630b907e8a3b00cc1e545038fd24582257c1ed1e920474572811d040e097c0f68ac30c662bda1abc20115b9081e0f6820115ba04760d8861302ca12bc1f78f49040e106c1388f5103ae02cc2a9803d012e04740df8503009216ec15a83cb06ae223a1d6c4090a39081e32a8411242612bc31b83ef03fa16e43e7843d040e0eb432fca630fa229822dcc1fd0caa16e4909825f14c516e60fe86550b7212ba103c6130822075c0af926703620474019923f1f5a081c2dd83288b73484c7a48a2f06f318cc5294081812202042dc850281fb0de407e465589ea41b230dc633147d0a361b291d502aa163414690b100ce16dc00680770a0517e6033800c89eb05546c644afa0c610a6100832b83f22a5a102c429009e11f42418edb0e6e123c38c842d0bee3eb47b791af06560f9c0ba84af040a1dbc27a90791f4614b227ac4830c36110c06444af8746451408385f71f5a12bc96a84488907013c3f4847c81e30f2c078888f08b619042414429809e11f4214922325a217dc9138fad0caa452c27a87e90c3617e431580c88cab11f402787e9055317dc7d69227055241ca329c23b04c1187e00d8011025115662fb85588c37013c23e85858fd24b3223ec47d0b0911ee35e847a8c333fd4315447d8d0216bc027421588fa0b7a109c0970019003e1098215001d156630d841d07e606bc3cb90a90fb6186476d91870e6e1cf410280cd00c2156407883112296009a30cc3f30fb63b6c37580d90e6e186230dc7db0f6206049028619819a1d843e345fd8dda1b9c01045c18d521dba2c2c66517dd110e0f68aec85c7106c13883ef06ca08c42ef806f01be17047a842318296041c1184287882246c2027c04f1869017e2f3861f0a56148a027c05f05c6013a02fc61b0bfa017c143804f0c1e0e8c3f68653068a1e0422185e718322ea461283db16690a1e02782e300be0a1c2f386530bf90cb61f182fb1f150a1e2fe805f009e0a1c171c1df15d90a1e3f6861b07460f7c2f181b724da0f8c32f8c19050e16140dd42879042213c5bd82e31669013e02f85fd009e103c30d87ed231e2aa2027c05f0bfa186432a85e720f21fb41909185017e02f4331804f07622aa414384f3065a3a6a32ac5e70ca71fb4908461980be186c2fe86190fda306461b8b7b25c2240c59a4619882646a453d8a9d23620f8c32945fd8c36017c2fe861917de07dc32a86650c1e106c7a881d70166037c43c8aa88cab19540fb8665155208d433a46198516186232bc3b3247d17f62fe86198cae2fba2fec5fd0c3219545f746198bfa017c30d86890c322cd2344c05517de07ac576868782a23632332c1eb15d917f6145805f986607e4554868703da17f4576861b0d02108c02f86650cda19d2343c68103f22aa4216861a8d0b177c2df81071fed1a06619820117dd0d961f783648ceb2cd49218c188cdb0e8c764405f97de30cc02f81f91551017e0f6805f0cd90e7e1cf91ee8ce311247d7465d8cba0c42336caed0c3619b4337cfaf10f2024c06f90e28cdb186c2168b7b186e30649708b3480bf186c7a4842d00be3062334cf8f21f5017e2fe8c370c662dea007c00f00bd19962fa8faf10f24014049810701be177a331c0ad015e2afa32fc65f0116022453a465f9652021c54e465d8c92193c32dc70f0f9919660888097040d186e30d8a5a869f05b41a780ef1dbd195e0fb8aa8846b17ac11a46558fa630da02fc05f1175003e02f800e8ca7214453a461b83f6186a326c7d30c65186e52d861b0c9919461f087ae830b0614730464d83e22aa2325c5db0e5e4b6a171c2ef04d20b8a30dc61b03ca2bb2322c2fb070d18ee86e87f51dbd186e30d827917dd18e6037928e8c37186c61946339eae228473a4297a49a0a5c96283108c3707f452d461996f640fc61b45fd8fa230da2fcc1ed03fa28522e6c4130fc6465a289c7e30a2516be2f485bc8b4f106c11e81d7029601ba2cfc5eb05063d1c021855b882e143c03b8f768aa745140cc8f9a8a3b1c1428e8eb0870f10341c3843a8a9b1f9c15244db8fda369a23ec0f500d205b223dc47d0979112e3f68ee286331a9c225405f80be07e418c444b9f7e401c223c0671f510cbe3b3875d0041076e37687b6837b0554197418d8822184c31982c0823f055c224405d837a047c0c6819900ba019c2a941838c2600f40ed405f8306017c4fa44458e8e48ca1d5d0110af107060378f5080bf25140e083ab038218ec02f81c113f6111422381ed0762167c4ab4447a28a041c8ee8f9b02aa475403b800d00ce1532222c05f038227ec22285a7089645147cd855b020e111c23d84490a4a0e1430e81ed04023c943f489508897169c0c191451f36041c2ad844708f611242974447a28a041c8dd8445088e136c2d7858d08960e1470980cb1d2d16be7cd8445088e1dc43bc845b0dae0cac78f8f0b1d9a0c74322455ba28a041c8ee8f9b00ee06642ad45a7a28a05547cd91dd23aa041c03b855b801a11ec2a6d1bf2302136a26ec1591b19136e8c38445088e3e6c36b861d1e41112e0ac8f9b0893024c04c800c8383017c4fd81fd230624ba087c1c30766474a05dc10f2289017e05d805f03820eae2fc892e87530ddc1ac41c18c3a) (ReplayFast.packedGroup 6 0x385a37cce2f0932388237ac04b08dd14f686388850e910c2e00a90ac82fb0c2c085853c82f705ec0c9817d1bd505ee707817b1d7517ce29c824083d317cc0f4455d834a141e803878887b71f6c39b9008804f0fcc2fb918d004d0cfe19f91d4848f130c123429384d20bb4430885d109e21fc1498507026108861ff885482c71b141108266822f034c0d341098096007a069c109022e0032046ca5d011a294c2ae80d304f2182c37c86f5214e29843f684d70f020d142db8a0d14ae28dc04484c30c0a0f6c2638a251036369c483889d02c628ba37cc36914c5157680780d307fb182c2ba40d381a6294a154c0ad0805034e069804f055229841fe8a630aba1bcc807455d87ca09e450c87ed1dc628ec0a080ad003a110451788291b4e225c84e8a2487fb46a4807860f0bca1572154c0d3009e1fb452b8a610bb214d43c886f914c618041548279068a283451b83fd0352022439780ff098e206c40f882510ea22a4482855109a61eaa154c6010a6a1fb48078a1907ca06ac2058ee31476050405682a901851be60698a6114ae1fb4209860d04a646a420c827b141a403c51b81270112473401b872f07b603fc00a8a2520b60f8c728877508790aa641881cc81a7159c80787eb0552034a37ac5e90fd6135a356c7f31222100a2cfc4c3048e23e22bfc5390bca183c0ec823d016612bc01a92530ad902365298a4714ba023483b81f7141a08d41f7854d145e167c2bf8a630d5a18ca144c60f21e2107c0bc83690511091e2ff91c0811b297483b808d0f3e294c52381f7141a091c3e786ad083e45d43b2857e848f490c512408d94c217a45128a530c1e446c53187930a9a1f9c0818a0d09ae12d451b8a5b14ae180404641498c260522046c1a9011a14d412346f38c1e1e02377c41504720e3c02692be8dbb20c406143b7876e09dc91740d38fce034a368cf23094e38ba164c073059115fe3f080a506d217ac2bf46cb8fc2471a35bc76309891ab65318a470fa629822bfc615083e1e642bf465f8fd20d12316ce7516ad17361d091ee8b4b0f94964454b8c2a107c90f90a083eb09dc0fa451185e62cf21bdc74106f510ae91186f683df00fc0fe8a5283d31fa46d6403f83de1f3c0f481fd007e10ac113ca630faa291a01fc1ef03fa00fc0f4841b044e18dc28742e785ce2c7c3eb8b3e85cf1f543e88b1c83df07a40fe803f03de12bc0fc9243141a477453041ef823a28920f4c1ef03d22862113c7cf05ce197a0f7c1ef03d2291c01f81e9055e089a069c3f30bee3e6c8ee91451b56034a186cab70dbe2bd20ffc23904c507d620a904883d307fc0f48add007e0abc0fa403f807e097c288854b061a07f4515454b8a22308a186c511007e04742a581fd143e07e45048637061a29522a5c1ed03fa284a288c5110a3b07f45174511807e14440fe85b90c6e0b0432f80a7075a298a288c1fd0a1f07e450641f583d207d4534449583f22812238c4090f2618b222ed2431571115e3828af6889f2bd43da8ab687fb0f7c36e43d194fa1c14557405f8f9e017a061c79108e1011602280c2863710342a54303882e143a15bc3fd0d6d09ee1f085cc81d3171c0744071835e01c201fc27b007e07fc181427b8d5200fa0b1c4090e0a1f04288874b22a500fe100803e829300f40eb413187a20ada069cdad229604a201fc03f0262291a01fc03f01a610ac0fe8a3f144e292452584c30fa21172098c1e915b9034e82f803f1f360fcc2fb8dad1b56047424a403f807e04743e7906103fa08042868a1d147e289c6058a4881872d7c1778b1a80bb133413d403fa0c2284401f90a10c2e1fbc30b852f023a0bf40618fa700ba0e1201fd061007e2842022c2f105e62bfa01fc149008a185c297811d05fa030c01f805d80ba0c6a01fc6170a5e0bf406185f707e61f6c22b813102c602fc78280d3007d058e51e86d10b4a3dfa022c61303621f3c00086170a5e047417e80450fde0fcc2fb80c303aa48bc2be9100808b3ea422781631115009e1168049008a009a0a4c61702910166365805885571bbc28e42438ece1ab2063c2f70556090c06340598f320162376c6e10b151bae07287848dcf069c6c184bc8dc702bc15e46e1a2be161a36ec3d9150917262e486ca8db71c7c3778788836706cc41e46d18c2e4952366c3a1259d0b0e38d82c28cf71ddc25e42b38b6e1a7c7948586855b0acc33d82ac8d97171c39283ca810309cc04046c997be1f445f044a58962129470a46c3815a02bc55e46c18a72161c03590d48d6f0ffc1fc8ad48d670bc453e468b8b16161c0ac888a8ac71d9c345433f82aa184c19f43f18076158a0edc3f10e7a076a019c033012a0032353c7cd208a3ea20a7c159029e1a9a358c07f099d1abe1318fb909791aa62948bdc8d4f084c7cd46918bee1d9c34881808d4b37147ae83368d3f16dc89b40338066003219dc7710ef20cea34dc78506661e2a34cc3ff08122d1a344c0910d111a5e7fc84bc8d271af436180208d231d743b885fc8017002c2e7468b8a7203941978465249100ce0198fd08d13025c01e4681a1f62f9a29fc45b0dda1b9c197853f004117f62fe845a8a7f14fc393466582b21992109c091042519d65ef8bd921f62e3a1dec3bd24ce00ca257c61308363d440eb815f00dd081e0ac90e2823b0474938811d0b7212bc3368206864b)) (q (ReplayFast.packedGroup 6 0x8c608d839505da08c41198593040a046c8ea91d3076648b42db816524261a6402685fb21621d2c3de890b11f643ec047820116c218cc33a423382360bb428691d5052508c608d8255052506760a98391046604440ce40f990f203e40a5863901bd03e620d85df03ae041c11885bf01f10e5608d82ed04020e5490991d504aa2f8458f8b630a1a302c5fe43958526046a078c3e51f2d028620d81b10f2e45148ee8f9b019e0fcc050827701e10bb608d85f5052647548e98255258a0ecc0e284dd08910a4e2c9820484673d840a98684838f19a43f9413184d20bb41e78377052604c40e3887f0e52213492b845a84471f8c4704221838211f20f7ca9914e240fc53c41e986ee088208dc1f91546046c20892130b26425402741c1a0b2013a0b4c20114fd046e1008a96821b054c7b240e78712034e0a981a4811f023c06980e703de11f40fe9061242e080408d40e7a0c2485c189803f1422185c086820101cd046e2c98a40822f379454f40d381a6046c7b785b5073a0c4c026841b022e3d4208dc08f0555034e1ce808f06262994026811b01a6045c850411b8e8e486c0e040d3811e0c4c532804d0836474c069847d03d207e432d40d38626023c532804d073a1d04069811b04460702069c313011e2994026841b23a611f4069822b07da1d04250839d0465034e189808f14ca013406987410836474c23e86170a5e1664837839d243605a2106c1f904022a62047c08f041a0f841ca872109a20812247c9070fe600aa1cac1fd011e143a106c5b9011f0f84189808f1f2e01320f4c79f009e07e4386408f83d207b4189927122520834047861f15c90836157927083d30e5441781e920b207e455641e983da0e5430b84cd091e42343a087e903d2453408282571f720ec4299820c889f092467d43c3889e2b920facb150b262c5a069c39d07da1e5c1bd830522da07d406943a780c64a220fac1b503e90c1e39d83a6822f02cc05a811685933d4413b9080800f099c13180070785070620d830721d20702119c6c7034a141c7bd41698d8e3e9c3c4839f08e501ce81e8168804b0b24039802504650e9e3a283a6842b08541e543a7874e0334052423b84761afc13244439d8215c479743c38b821e2a1d3c7450e761dc41d34215878608521d3c0cd0f990896112928a83c701ac02d418384ee3f42086c41b021a0e9c037928f030500fe01f804d0886078c0fe8a0d09a307f490b8718888b1b74381444383fa28621cfc6410c7a1dba1c9c6c704cd00fe01f804d088500fe1cf8227009a11140f69261023a134401f91bb0c921f3c1ca91bb0726198a324cab718162bd230fcc0b156d186e332819c888b07b4222451d85de428a222c04d088a2b948949260899b07e4535449583320692222c04d0b710e7e02682ab840207b456e429b97c61e22113cb45011f14740268ac303c60d0c53e40758e6a01e414d404d8402013403a8b4516be07e42d08a7c80eb1474026c08f00ea013410082270f9e2e4c1d18fb4844f023c03a804d0402089c5c983e3247a43c40a5841f0c2a499c85087990362152c6e783cb05561972195c615083e1e6414bc1b106ca0fbc1188f6124ce397c1de82ab037e0f2c3e690c7111d089e0268227011e01347a48bb10c662e8a13dc6590102037c801408f80ea013404782270f9e08041cf8b92811f0a5c03a8201009a11145c990592426013c30a841f0c2e1f8c04780a50d4248fc915870f0dfe133413d84ff065509ee2c9827a888b0a5c03a804d040210b45c9429780ea0a5c026822720b2185c1f2866f0dee00b422285b5245a14942978ea3019638c2222c4110c2e1494297923f083339bc06a8e30865707e45378a8718162a0214bc04d04022e5c81f8b0084eb0f8c30a8419202a1f8c0478615083e1e640d8922104ea0a5a173d08b0c3e3912113c1f9150901d6026822700e909ee0fc8a82844f08040268b9307ca1c84102859b146d03ae208843a80eb07f424a406580ca38ea02dc319217a1f32026c04d00b603ac02d804d0402185420f92410655016e02d827b0099016e0268615083e06c485090f124ce152c962805b02da2ac41f5906080b707bc03a9060809b089c10081f9009a1684557832d0b4210448d387cf2426120c1ca8f630b2640fc539404d809a2a5c1ce91bb22521c2c36482e700b621445fe405ba3760b9c89492e10d9101361a18a990c3604740268a9515121fcc48787fd00b63d5c548405b809a2a243f9890f0ffa1c14057859300b62a4c2228a8e8c3740fc538422783f2080430d87cf068a08040fc861b03fa089a30dca670cbe19240fe8a071496186c7a4903f143919261f081fd14c628343909217009e193c31986488c9f485c7a4903f0c9d1c860f7871b8bea40140c681c484fb172c13e47198b26295a38ac9070e232e0c3f98b4e84e709cc7e8470d8b262a8a32dc5931549193e2c98a208c93164c52845439b9e420a11bd0f1029642841bf86150f3206c42fa85e1046e109e03f85cf0a861924327875b0cb508ae2cc906e809b0fa41ce81b1082e0c14213822b249a0132385c1132342025c04880df03391c2651c8a5f0eaa2962381c4071e651c060d391d90f1915ae2f6856a8dff440c31e8f988df7053495a40f9876a03e21b3c0e506cd1b4670681871d55129637d84a50da11bee24f84ab095a) (ReplayFast.packedGroup 6 0x3d247e3879f023a013c11f80af04dd023e0658aad03fa298430e80071f8e3d2408e820517f20aac106827b014e164c047861d044508360f68af4819707f4065820d051e2832106c0cb05da16142dc40cb841a2a5c0fe8a47011e187430b80071f8e3d2408e86a9040a05f411480bf0a5e08fc06582271c6508fe047861d047d08a630e82e3000d08360478c3f03da07f40478229041a283c82c8a6c845308a40f681fd011e0bb42c28a1a85db1874281800685cf08e493142d181664a3a155c61d0cda001a09dc37702750a5e0a986b8841f484c1074275882217d41f28faf200a220c1734229811e2fea0b6c08f14c505a61f782131f01023e14b87990c3a05a404782750362185420f804d21e242840ec8f73107e01bc08e816d073a0c1c114427584ea0aaa0b4c2010c3a0a5c13a816905da0b4400381fd14610b4614b804d083e185413a811d07de0b8c0fe847d05a2164c51a42ed852e09d4176416983f205a2176c20103da2b1213ec3b504f90a5e10081f904ea0a5c54b42db85e62ada14bc20104ea0a5c08e861d000e299a14bc27505b60a5c53342db84ea11f430e8a11000e3f1c0bec59302f90a5e20f861506261e6430e800705c60a5a164c2f316610ace1798a2484eb0acc13a87e3222641ca159c2750c3a1f8c6d380070b7109d613a83a10fbd09d613a825f0b36013a13ac2b3059201341898274859316e486482b38566144c30e80070a1d0ace3f184130b4a18740038a02852706ac222428f83da07e482c8a6884fb11240e242739fb22a7c0438b2c80af1e2c3c6867f00ad09be2c98b5881a7034c8e2425988ae2b0a11fcb5f17f60eb45ee422b8d322d8c2008bb8844f1c145af42258c5a2f82004c7630d160022111cc31182a0eb45bb402388121e4c011413b8bb613da05dc0bb02750886938902c82430f3c090420f87ca1c820f7c6410ddd07061f2871a837b089c5a1403f862600fa04ac09504e5060e2778536819b16d415940a99eb20032003c1ed015207b406681bd000e10b457b82af207e2b0a013c7e907460f9c0138f9b231e461c226840f0dae060a0dec00724e101861888060833712540d3417d83da2b620a6c6651b1904b608a843082430fe4912411b871a07fa007c3230e9e003a07bc4f30ac103360f6800706ad02a60038ab6808305340be403b872204b420a86fb0019001e003803b0082046c30b852f0a4a3e7405187e31ce2035471b403b800e107c30a811b0076083c214403b800e046c01d811501ee471402380a88077046c00381bd0082185c297819b0236023c09083f5000e088411580b5016600ec20f87990362069c25d926908c6118416d800d061e0332054c56503de02a43e641218236001c02086170a5e1494090419ba142001a090c41f037a1cfc13787db04420ed4052910f062e0f6c06683190cf211e4221819b0ac9010600381210236185c0d887990c2a107c93390f10296070429d85c507461f8c1118479008248fc27f41218236001c30a841f03ea06f409041f5a38a03e491f41ef81520962090c52503ea001c0f7808f02420fd4878841f0f3206c4147923a83eb001c0f783190242023c1fa8007083e18543cc811b0c2e43c42f681b102a2052c14781c121fe0f2c2e282770076037c23385650ee64a2c80684fa83df048400382210236023c30b81f50f9a0fd420f879903621bfc17e8045218e089413e8fa903de4b146e78311213e0e441b784ff047e13241b3427d82a64a72112c3cb04fa435c27f41f5800e1f3408d80a903ea03da090c0070242046a0f7c6a70a623bfc78385771d7107062f685cf099615aa003c00703de484c0e041ef8236001c23e810f03f2080412a81ee82170c041bb8a1681a704542f890af0ac21d0c80540078236185c00380d323063e743f7852f0216080458d410b8dee042c2948f3b040207a636f8bf8821708045ee40d383f210a42089095000e2a7c53b92431559001e08d85e103f2042c1d1800701a6082a085c0070236080454481ef01db054c1c880ed0215060e36382631d1612f20a3d0070cf5001e0fc800714fa2abc81f8a768217177c08581a0800f185c08d8293074603b420d909503d20d042f68569011e06940d381510296037c037818309963d442df81470e72472426a822509f614c43638006844b0be41124147811e492433384f30a4a051c164831d1d26032c70542c99c6a032c752429382360d0404782930e7e0fd41ca82ed083606c40a580df00de1c7c1644395823604642184293823607d414982ed8bbe042c0cf4293823607d420d81e9060204bc0a5806f1ea216fc924845f0526285c106429386ee166454741f58232119c2b241e9811e2a120cec3cf03d1046e08d819d06fe072411882930a2630b4176820103e90bb61008bd88527046c0ce837f052508de08884308467216c015423181f208da0cec2ed0466067411883ed072a2bec5b6924316ed0fb66188b33182e302c5bc43958c6640fc5934233872a046c0ce82310cde08ca1cac231185d0bb60ce823120b230bc119c20116b240fc58a419d8462046c07c8255040a023c05085d304660e5417683d9033a08041f6845b0fe6242c47d85ee88b7490c58641f5a48607d21f6c0f901e22f621cac2310236023c0508c2c85db2c145cf9243174d08ce6188b332486305a050c0f90141)))) (q (q (q (ReplayFast.packedGroup 6 0x1c5447c408f81ce17ac02682791dde15a4047812103ea088c90887cf008a071c08a8c2f033a2f12111c1f50242013404180e70bd609e477792110f9e011411941f5809a039c13c81f5038e04545f341f581ce17ac02692110f9e04842b48083011e09e430790fb11f2241c58d859503ea16445ea41f5981608920e3c5eb0c1e3b7c32b8f468243013408f80e7800e020c09080e716ba071c5a681f516fe1f4c0ce87f305e6242c57e88fb1f8e43ec5b941f5800e04840738b5d0626020c02690a10c2a107c1958afd04462dcc8e281f50a85088e00382f30f221cbc2ed823116de49d48c483af0b3d071e003804d01061e7c073923d0a89039e0038121010601347ce841116e610b45bf80e7169a463c3e781c681cf039c0264153800e307c9408b3a80cb3d842da839123ae054c20b80648393001c5df8c0b161d04c617782690dc5019614b836d00ca0ed484381c48243001c041879f009a04c42118545000e0fec91e90f1214204bc05380c905e200ac3e7885b024221f4429886310921d2c3e686fd2146309c7e38b368263001c041879f009a06dc098854501923e743e780e7041607b43f9890b11f643ec1074131800e10b45f94083809a020c0988eef04f217ac2d792110516047c5a88b610f9e2e14022819c8263001c5be8083809a020c77782790bd616bc908828b0f9e2fe4178811f187e067481f8b12823f1a1c02a408fa1e2052c20f90a10f3217ac30781af247e48ac8e284268107001c026808f05e2047c0418c3d02622ce413481c90bea02bc15e874b0eaa2f2c20b815307220a5c1b686fb00ca09f20e4c007009a023c08f808305e230f40988b3925c23072098c0070c021e4c7a48fc7183a30a429a85d91eae125c261889f075e2042041c007009a3e6c041914501f64774178842301921f3c0e482fd0446024c06f8f650262067481f8b0e8263001c59d81311799088e00383f30bee48b495d80bf0a5e3a440688f048393001c06487cf228a041c7cd82f11e92084c0f6819d1eb618cc5df411f809a001c0e48c38811f001c08f8c39000e41640478bf683972f6c9708b18811f001c06487cf011e40fc58c408f800e3d24047411f800e10b40e48bf4811f18cc5ed404d823e023c02681cb02ea3f1c2ea8ac3051607347e38af7156e06746058ad300822b920e5c11f011e01340ba828b039a072c56141cd8fa62bda0e5c08f05e2013408f81750516108c1ec81cb0a2a04841ba81cd05fa02f422b80bf057d073602a8f5915a5072e43f88fb21f62ba20bac00715dd047e0f5808e8083045476f8391008102ae1ac8aea81533d6422440418082047c0d0408f811e2b0c04780a9009a06ac30180ab07ca3e748d48b8316ea14d43f681750a8e00ac8cc81410eaa100c414882b058e1fec285857881572d7c047c0a9009a023c0558f9d03962adc57482ef04d21cbc93a8ae50fda0c842ca8ae083970bec7ba40ab95ba023e054804d0f2206ac0558407011e0f948d487ed074605d40e5802b0602100c41492df003a2cf20e5c3e502ea216407d91a91f3a101c0558603035609fc7a48f3f0916069409781cd105200ac0e5801d185d072e18088fb039621741ec85350e5e176c163864b0aa20c9c2698ca8811f02ac054804d0f3e0a2c111804505fa08a48e28bfb1636083437b808f17b908a60228bfb16362f9c10682690e5e49d45ee42239f8e3d245fd8be717ba176c16240a9800e2bbc0038b7d000e02a47ce8bf2815301340b6820f000e10b420380ab0c0603243e790fb11f2209c48381cd0ae644ec61d404d809a02a40e9c1eb15e902a60548ac301960a2c5c1879307e60a0c04191830fce461c36c8b750a6a18643158b710a3617641b140cb800e2df2054c3f3009a108c054828303d6032c3dc82f10fce461c97282a3035a02f422b85471d21032e02680a903d60a2c57b40a9800e2004026c0a90446032c0e98b81009a02a411180cb03a60f94114817515ea1c140569199179d088e05480cb04462e0405480cb04462bd402680a90196088c7ce83e5015608a40ba8c2d0e0a46641b08bc2845302a43f680ca84470c4c013c7eb1f3a009a065c0070152032c61c420f800e309a106cf49008a0bf4100c7b9017a02fc11386c31d2107e613482bc815301340b68bf91f36451408387e7230e0a749728edb23ba0fcc3cb87b9062606bc1518737035a047405e86c3072202a40488045044e3a4208ec88f0841013608e804d085a30fc06581d38fd63fd483c404d800e013408e8bfb000e16ac47581fc823b074c0fc811d03a5009e2818026823b140c08e41fd800e03220fcc42d187d07b60038c3a83a7001c026816d22362fea0b6c00717e504767ce831301961fac013c0271e7d032e00385dc811f07a48428e8e809b2fd41458bfc807f19fc1314007840207e4003803f03fa283201fc03f055e032a01fc007011e032c3cf85b9041e013c2cd85b9009a0f641078411007e04742fa82750c5e16fc0b68a2f0f3e013c2eb861d1cea242c47d87a70e5216642af845f149d04760b68a2f0c3a0de2065c1fd148e001e065811d24e218741968006823b032c30e8007065a023c0f6861d000e3f1c574861d000e1e7c08e8593009d05f620d81d303ae02cc05a85bf0b6a0fc2065c08f152e18743cf8007023a013c7e380cb05c605f2065c61d000e) (ReplayFast.packedGroup 6 0x3fd419080ab00ca0472055c5eb022a03dc8e2408b825a01340018041015602a404585eb24220a2c032c0650386046a032c11f028e0192045c12d009a000c02080ab01520a2c2f592110c56146c5fd879317f22f9c5ee8add163614d42ed81e901160d8a054cf3f003a15a48c180a8815701040268f3f000600742b48fc701530e94054405d8bd604841c2847a80830134020805d238a17ac08a858f0af615942df84f30c49017602680411e92007407c87e70f9e000c14580650236013414580030f9e1f9c00e804101f23d2402e806580ca0adc08f802b0a220ddc0f580aa80cb00745dc8bfd17d6039c03290fa80830e9402687e70f9e000c2b4804101a616a408880b900ba046e01581eb05b6067202ec05d17f1044608a91c52526044205cc04d00821f9c3e7828b01722fea088cedf0342452c0b840b9803a069c08880cf0172047a069c04d003a000c2b4812d0151033e30785a6817307ac06740a988621b1c0888107034a02a40b8806f047902a6034806b0d5d0176340848f11f101060268055034a01a4031812f1f8e01042f583ef1e8e03ec00e8271046a1f9c3e7800305160bd416f83a707ee1bf402e81b7015218043df890d10ce4acc01540a9823e082c09d8c2e80bb01347e387e70f9e0a2c5fd86010f7e242c47d868117ae16545f44041809a01540d2801d00d20bd49554003825a0104026805d064218ac7fa88791e920e4400e84151dde0a2c2f5887304723d64054800d050609dc1da836b0172034c08d8773023a054c00181c38fa6074a001c0030661054e6078003023e051e0f581cc823f07ac57c411d97ce16545ea40d384ae1c0205cc1c305c1017602680410722007479f81c9072208e493186c70e01014e00e85691f361434949811c808304b4026801d0ad2010443c8f49072217ac0d788731eb202a4006828309960ed41004041809a051c31d80410fce1f3c1c8801d082a3bbc14585eb0ad208e47ac80551faa1bdc1db81f5041a034c91680b905ae0ed402e836b03de014c3b887770d05034e30082e90dfa034c1ff87bf121623ec0a940d381a6047a106c257004a0ec20fac5eb076e08e420a834d05c23de40e1cf91045a09720a3c04d072200740e481c305060ed40a341c3809a17ac00e839103920edc77785692526415c08e415383d60f0a08fcbf907b2047c22985db17cd047e56b92431569034e5fc927321f623e448391a515b90106026801d023e01047e381c3076a051c29680d30b7e3da208fc391009a17ac00e8569035e07d408f8edf0506044408383b522da00340a984cb0403105411c836b0eee4674131805f06b5054e026811f05060ed40fa87e70f9e0e4400e8415051615a411c9099028e0dac140863b0eee098c8f2802504220bac6088b25052230020a3c391082a08e4931909906d6199c0a3411f8722007408f80a990e602a208fc04d03ea1f9c3e78eef051630fc06781eb17f504761c8841504721b1c17490bd0d5d03c62d883aa81cf2b7c17180f9163e490c5f040cf88ba2b9a026c007175600740788007019e05b40268007003a039c07c880081cf001c00e808f05c602849218c1a819f1f3c06440a1800e2cda032c8f9104e0aa2026c007009a1ee42a2816d009a007403280cf0142001c06487cf03d60b6c0ce8ad0819f001c00e82e305310196003801d019e0a62026c007187200742ac81ec803b01948de804d168a01948de804d01ce09e41f291b1081a0474564801d1715039e03285eb237a013408e80e72422047c3e7903f1611039e08e80e700ca46f402682011e92054c1068ac50c9a2b1a106c1eb003a2e1a100c11d01ce01948de804d04021f4c0f5903f156508068de8b0110a208345c7415387220724032411d80ca0a2c8de804d1761039e032828b237a0134073827907ca46c4206802717662b2c00e8b8c804f1fb48de8619004d039e032828b0bd646f402680e70b5e484408f8bb324ee2c2a073c065051617ac8de804d01ce0fbc41181f51e8e054c1f785eb035e1e5c3f39205230e0a7408e40e781ce019402691bd008a0bf4100822383d62b220fac39103933d6402a4153959607ac5ca41218fce0602073c065051646f40268acd03d62e5a032c0650195020e7b785bb073a044c1f581af060a43d41c3831b0676113a032c007009a01942d08baa80eb001c61c406580ca01d4041839d225246843858f6f0b6a174492880e70242054c39492590f29054e1e982f102a61f4c0e481cba4ca1e9a090c0072252072c5fb40e7800e44a48dd8c1d16724b8461e4083809a02ba03ac04d00ca02bc1f59129038601d4041808f83d605d2041c0070a322b6c5ed8be50282180c29a829280eb46ec0414065809a0e4403283e51dc6103424080af02260c1487a833b04924aba032c007009a01d47b0923d00ca16d43a58f6f17220fec0474075800e0134057811306f6020c03a912901ce07ac571864d15e5039e003804d015e01d47b785d122522b6c5fb82c517b501d61f5811307220c1487a81af1562468489480748107001c57881eb010502be0038baa811f001c5d68601015e1c143e0890f10ae1ff428e8f5717422c1a041c00717ea46ec5c8404d809a039c77782790bd6023c04192110516047c3e78045038e04545ac8b79033a2d22041c08f01ce17ac0268eef0106484414587cf21f6)) (q (ReplayFast.packedGroup 6 0x4f204dc07921e209e42e68437017e051c0bd4093a07e03da047c451037a485c2cb811e811710441f28fbb1e9201e404d83e50822007c049807901160664047408b87ca104400f809324f216d480280ef04f2022a03cc2f900f1024e0e280930b6a499a03cc0eb072e43443e7801f040a000c13c81b70a26041c0f6802d08a2082a00fc07921e209e41f280a91e92007c77187cf03da032c057d03f0141007e03c90030822075c2da8fad00ee148402183e500de007c1668f08815301e4801841103ae16d47d680770a42010c1f2922d013601bc138801e813709e420881d707ca400c2da922d1f5a4b14045407987ca08140018161013649e42e185b51f5a401402180e300f24084845815d042619c4215815d02c219c413c82050006026c1f292790b6a3eb410985c3200a010c07180792042422c0549223027d02a60b0809b02ba19c413c8205000602340ca852f1bae034471840a58da2064c0c48de081370e2c3228279040a05740b086710aa6026c37b813f0006023484781971e1d026e0b0815d0ce209e42974097874203aa049c1bf038a3fbc254408f812210442449004803f10441f281af011e49e40eb80f5003e0f2c2dd9004811f10441f285b50b8606cc802408b813607f40488411012e05242418003011a0f940d7821324ce170c30a852f211e022c0478437012609c405a80c7042a177a049c0bf028e3c140708e32811f3b2405f81471e21022e1ba81931d9202fc0a38e3281031f3c0fe402d815e00b45d785e9010216f4564402d815e0204564802d0de6023a016c08b17522e940168597146d022e0458a85005a07c451b408b817202bc0408ac901162a1413c808f972600b40fd8a36811700b451b80af03e6022a016c081159202bc0558a85005a07dc5c9402d8152023c5d280811592024c5c99213175214d405791cd082202ac54281a90bb61e7c3c8860f0c4e18ac2f3851b174602240a680a5176218048d883e3005a0d220a6c0a70dfa17fc26191770a2d024e05780811592024c055c27900c9023e0408ac9015e023c7f04081810202aa003c0070e11051e00392ba811b001c046413f800e4b1a09ec007144504ee0038a2c826f001c2d6412d800e2d32090c0071799047e0038b72823b001c615411b800e30ca08ac007160d04460038bac821f001c52f4107800e2972080c007161d03e60038b2a81ef001c59740e7800e306a069c007179103260038c3c8173001c1018baa8103001c5d585eb01722ea430586270fda020205cc1e5000628da040cb930102079c51b40a9800e1fb45d5408f811e2b240548b931f3a02ae0ef8a848153088c047c08f2426043c5c9809383ee2a12047c0071756120c0018a8503ee022e3f68b928103001c0328baa80db2f9c3e98c2c80cf02cc18140658bd63dbc00740618f361e740104059883a45d202ac0070e45014e00680030732044c10291a1009b0d94048861a80831b1c296403b800e2aaa015c7d3155d003e006803b1636010402a801d0076003c56e401d8006081430585f50c4e47540aa91d304aa4b141d9804d0505003e0208003040a007402a860b0b221a942fa86270f9e0a2c01d805303562e4c1ea8bf90f222fec205802b060202b45f389b50e5e43ec47c88ff104e241c438885f088244ec8d2826b04da04f409b834b0d1e003a00ec1150039015601d816c80a7001c0298bf28083000c10280550c1617ac31387cf001a010401d8bf917ba490c58d4055800e010401d800d16322e445ed8055025a2f9202ac00717ea1b7c1ae864a808300ec00182050bee04fc0b6403b8006081401d860b0bd6189c006804123aa05548e98255258a0ecc141922d009b11240339181237d01060068003040a00ec30585eb0c4e1f9c3e790b3051606dc02085910d4a01340f582db03d60adc0e98ac915d20ea4105404d8a7202aa020c00d0006081401d860b0bd6189c3f387cf03d62adc57a924315c900ee01d81eb000e000c102837f15dd00ee02e800d0006081401d91d5011d00ee0039145020e3e6c00182050a1a112406491bf0ef2010200ec879033e1aec0498664801b000c102801d0746195433686592426081c00680bd0101007600182051e920d9402a80070006081400e87630d22151200ec0070006081402c804d0a8a00ec0a791451f36163414a81070426010400e404d8006081402c803b05c609c41b283ef0ab2184420e85810b921a2c2c581010cca0134040403b86ca0fbc3b5815b00761a7c04881c480b3000c10280590d221d8c1b28f4900ba01562f590b300aa006400d860b0c4e0c94296405d800e151202cc003040a0a3405e836500060814040814c809b09c41f78003040a06bc20e8581207a415c7eb87071b3e0b740b482ad066e1bc42fa805880830564033858c803b17dc0ed801b08fe01b40c080410776007429f40418bee06040ed879707de06bc7c985fd00c21dfc3be82d504c9007639b87ad24320082001c343003a01348d980030082007407c82231725014e3f386188083000c029806500ba013400e828b175e07ac5d887d3008208dc067405d809a007411a80030445014e02685eb003a460c3f3805d076e02a40298f3e80bb1f9c8c1805500ba3cfa032c003172501065658ab324862b1a001c04d003a46cc026828b0bd6000c0209211054618ac2df808b1e92) (ReplayFast.packedGroup 6 0x141a08ec62b001d046e295800e822f1acc54b411383f60362088c6c70222044c08ac4bd019614ac6c141138fda03bc803806b0f160e8c1c583970226059c379812682231fb43c683a307160e5c0888113800e0ff4063816a8223049c18585e50be503d630580f481e3031412c81df07a102b600385eb011a044408990790a3614ac00e8a190c1202b408a87cf09ae08143aa8477028220b40788402822b001c50c80ad022604441fe86ad0409044e8d48a628223031c51d410f8bce003a083c0d703460232080c2b3148d03fe0d781b1205d03de0d38209011903b60ca817f1bd5038e349826681a71294260801c81a317a400740c1800a39640a184e51d4d027686f90e705bd015e3638057072500567a881d706fa00540cc80c0802b3dc400a809c819712fc071801c816301ac85e4025804a007204bc07f0bf1007604b801c815f1dac212878b04a20e02053c5e724210296941800e81430e2c3b586ed0f15027e04f8122812f003c83c8083236e0cc2043cf43001d020e3f6800e803b00745ea40818516003a03ec5e70f9e484203acf6b001d00761d8800f010201d419f80d10a5a007403e408180ea108c23e800300fb07dc54d407583f6293a031c257229901762db925c80ab42cc00740538c4a003a026c60b001d00ee87880632141003e04183a5007607f43f1810102ea003c07b80548077013408d800300a6015404b81ed009a046c001822100a6032c20d808101a607f43e787f3121623ec40e803b084641447648439005a02841e68301010e02d426385e30f4e083c0dd831f0149014e026811b000607f402980750fd20152029c1ed009a046c00182210102034c0fe87cf0fe6242c01d81a90f3e0174029808101a63e2c7c483e3015d014e0fe87cf009a046c001803b0bc60f7c04080d303da1fcc48588fb0f4e1ca43cf805d086610d40298fbd0141014e40e81a9080a1e4c134808708e21fdc0dd82ff0059013602680cb04aa05d40f5816d012e103c21d8220809b013405391d5016205d2026c04d05e201f40b6921300a60882026c1ed01da03fc90981750c1207f43e782d30442028400691a10226013207fc05d001e46ec02a40ed8572051a057c02d08e20282040c0810107041c0f881fb20fe00ec003816c8103020405781fd01da020c00180ff08f903b6182810f0442015491e90c107060d440f6822f0e960bac1658096815f00b40fe800f08461f8c05a81ed015e00ec11080ed065a0282076c087207e032c0768455041d02be0078481001a02bc04b410f871605b41c881fb020d04060f5816c801f003c02a40ff8226056c12d40fd811a03e6093820881ef000c303847c81eb1db431340eb871e0b9a073c3e906121cec19c40e381c612b425584931c45038e37c84b109363cb206cc22717f503462db84fc804f0344572802703ca0232068c0d117ba001c54f802703e20232068c02703f60232013c0d901ce009c01691bd01a22a7a06cc0e7004e00b48de8a9f03ee2f72013c0e7004e108c03281f7153d009e0738bdd004e484c572860b0aea0362013c0e717ba009c5e08eef15ca031c06c40279832039c0718ae50ace30840038a9f0bc61e441eb81a908220c040738f750de646c460983e301fe1cbc59680870376206c40f882510be241419392db050a13b401340e3800603660ef8a9e81a3039c1f081df050e2b92064c3b504a20daa063c3e5089502e629c8541025102d605a816d0fd201d205ac7ed0fce2fe2054c7ed068902960fe87cf0396285c394812f02f9026e2f187f30396242c394881d08b20cf204bc2f9004e032a049cf390dca05dc33b87eb07ce036419786cc811f393c0c88e60804f0bec17c808f01262e0401385671585009e0ef81e514fa009c517409389c62bfc0498ac303be079453e8a2f00060ff45bd409387ba1e7c01b860f239a001c09780a714fa021c2f181f1145e3d84909804f0126190c0dd4093969e2e0c3aa881b1042241c44e88ab11321c441b9909d0f9e2d9c1908b70811f0be417d809701262e0c20987e522ea063c31f90fd0dfe431c5c08aff14fa021c0d681df011e0c543c08ac3005a1d245ba923f0e5e39ca04bd1a9017d024e17c87b9017d023e17c82fb0126179c047409395fe1b7c5b8408fa30a2e0a045c30d15c901e608b8a76803f04cc09a8ad2800f001c12f827900f207f43e78411000e184c00f921303820234293863702ca0484064811d01fa3d34088407d85de028203cc079000e09e40e086372426023409f86f70a5e423c75681871c6101e60038279038218dc0c6813f0dee01f200fc00724260704046863704f2007c04b8079027e1bdc052818d00fb14bc847841880f310dc0fe401f800e104430981d7038209e4344801f0a5e037200fc01f04f20bdc065401f8572001c16080a70822184c0eb85270382484c13c83e5035e18143828dcf245648fc03e81bf038a422c2dd8329087210f417587cf05a618cc7a680f8800f104413c82050006007c03c808b01363dc49158615011e04ec0878007026204f2047c0a900f2081400f82790b9a1f3c049808f0259024e2e687cf0152022c00f820504f240fc08084510b2e045490b8092815309e42088079040a000c00f809b1ee248ac30a81ec8137025c80180a721e2022c03c801f040a000c13c82eb013604ec087800703f2))) (q (q (ReplayFast.packedGroup 6 0x14028800d011a098c0b280ef00d2084a028c00f00a2170c2dd86270792172c2e3807107821e6c3ce805f00621a4c0e28005245a0bf4949914b1eee07fc032808d02ce0592028c00f0b8616ec31383c90b96171c038879b0f3a00140714039800e10ea018c039074a003c01c85c30792172c2e385bb0c4e01c402f80310f361e7434980050b76171c09f81a5013e157c3c48461065e014204fc6e70d560392018c00f0072170c1e485cb0b8e16ec313807100be00143ce879b078a1fb434981a5034e03bc04f806b200e1e240a980cd006204fa0a9c79b000a0f1c1e08797025622043a48043056a18f47df91d31ef21e5c12580670115027e0d381a501de0094373804b067204aa01cc00f013e0c4c2e583c90b8e170c2dd862700be02340c5819b02fa057c0bf8333189231a401c878318c100e6007842f0cd6170c1e485cb0b8e01c402f8197189a1a3492d88d31fc6054c10d827f0072028c6214197801e10bc2e183c90b96171c038806906be1de47f78c6b0b0e1c5c25981d118a905f600785cb0792171c2e185bb0c4e017c0be409f801e172c1e485c70b8616ec313805f011a00141e387970316066c04f81270d9e0ad40f88195032d066e0ca8c46832f1e5c03c86f718c9064e00780010f9e128a0c6cc490ae231620c2c21302f102e6007860b1f9602e42c54131801e00340984025897a00920b2c19702c905e6411800e82eb05d4243802482eb3efc25e415b801e056c006823520ed05960ca8de682b7136c00740b582b602d477c415b816a00746ff40c78022404a056c1431e01001e00780c702ca003c0ad80ad2352001c0b582f903ca0e8405f825902f505961fe800e82c702fc37b808b04b236820afc19718a1056e00787ed02e905260f28258805700ac54b413582b6052409a8e12828305046bf814318b505060ad814118bd05761c587ed07c21d1c18284250f1a095c19c409d8d8e02720a9c661042d00368de800c827b155c28440998bd60f041dc82191e8d00562f5860f01321124274855b01de057c27c8014825f0a94007411789ca012c2aa8a428217061472a40eb82f2003a033c1eb00cd01de03f80770a01039e0738e1b028e38a2073c14f003a3c7a055c0ab08e903860708e15029e3c62070c01d028e3882038c7cf0c42148a00cc63d00e200647e940db8fce0c5a03ecf1d029e3862038c63f08ca133a033cb1b03d2009a02dc1e3088e016a024c0db00ce012483b4067801e02b48078049801e023403e808d001e179c02480ad0fda48448074049801e0234523907720460ffc3078a0d1e921534512810114c240fc517807108360914168802d03ae04bc0708a5b021628ec0ae806708921aec2b6804914ae03ac0a940e1801e183c0468071005a05942bf8a3b0752295a06ec4e50aa9036e531800f250e023205ac14f028e37f2055c3b30c69027608283a50f16069480386e68137026c2b9856f1d05026e75085711d11025e74f85711d09018600e814f02863a5c7ee8e988007000c102404180f60632011c00f0c1e02ac03082eb01ba0114020847d0046107c85090f10296373c91f854b1efa10c41b8812a8083183c0d891d302aa47546e792c507823e941cc80410256067a020c5e50a7240c404b85ce8047018406e800f0156038403080dd00460e6402087cf001e3bbc0558a97016a1e7c06d809a8047003c06e80610156038400785af00821f3c77780dd00c204f40558a9703522d7c5db8bf9005a2fec18087f30f22178c1ef86010eaa008c485890d0396206c3fb886705760d5418f809c81c307dc08b40418ad2018406e8045001e0bac77785af074a0104908862b043a039c2f380e12536099a04dc045043a2edc5fc8bfb07be026a020d2110bce18ac7f08eef074a058c1cf80410585058e1d292110bce18ac070c0410f1503768d6800e80c30184007409d81b606ea030c41b03620bac307823d019e474c0c98271065a087c04e847d074a058c1c9823b03360374158852d0dd2139c2f3806101c2036c0d04193819e09540ce82450c1e064c2c88fd50bce08f406d80e105d648441d281a7034201243bb8266834738ac0a38e1c8343066c6e1856f1b950676175847d09063d2a0c9c0cf0156028c17583a501ba069c296804907250586032800e8243058409081f714d1063627484ce8313160c0074187830e38040a78efe830f05240ad8dfe83030e94046417d832a02320bbc591001d04de2a4854f116604da0bac5eb0006135c10241698c1605a20b6c5e509c101663f08775098a016429e41698b1216dc8c084d682c307ac0904137891604da00ec4a70039056e256801c82b3167400e41538b2a00720a7c49b0039053624c801c8293124c00e4147891a00720a1c4b100390506255801c813b3f3c04e406780ce08f209fc3a524c503fe0b980fe827b2d4c11541038206003a030c06109d504ee33986f481eb14148564009801e1b2c35b87e100121d8c8c984d71dd603d434f806b1fbe1e141a3853c826b127c00e41319e920232004c009001d03363a2829a80bb435429c86e0801318443b187e102f20da4098869b0d8e04d4311805d0012033209ac7630fc204c434d86c7250614b2098c7e125060e6c07b412d8b460072094c00f035a189a091c48308fa46bc0274121952e077c56e411f834a069c06584c11b06) (ReplayFast.packedGroup 6 0x20c030800f0ed6004c3c386c5002e023404981c3013e028402e871d0e91005e0018083001e1dac0098fa300ba000c0308083036e003c04f80f8801f000c0788017001e020c01881c301ae01340ac804e806300c40018083036e4bb4051403181064bb40018017001e03c404181b70062013437b827300f2042a026c003010606dc0309223020500c60018017001e03c404181b7035a013c37b8273011e022c0998e4d0322394a00bc003010606dc0308017038202a407e400f81060184039800f01d600c4030807301e202fc2a3814903b500c617c82390155003e00180610a0a020c0db80f5001e4062003c153000701a40018061201e000c041800720e5000e0268031000601a4090403d831a0272018c06920ed00a62aa8472800303cc00080cb005214b4087803d010604a401e800101e614b400b8029074a02640188149009100f61d280b700520e9400080f3001202fc0eb803182ba05340a18e26805314b4014808300c200040798025021e13c40ad804902b2048a014c3a50a5a00a400080f3004a00140c580a5205d00a629680f300020e9401480b7015a009427984f10192013497180c10ca609840cf82b105b2455c0808021025a119407b4029871e0e9400080f3004a13c416782d7059a455c05380db0cfa11a40d58031009e00a481e927d02d100a602680b300de00f401440db804a23bc7bc806903be02da053c0db0062013c2b18138805700ac55640a581ba013405b405580d2037200bc083014d002e028815301a21d22000c00107420e940a2828101ca41da000c00101e6002c02a8001814a1f3c000852d074a0e6c3bc877f002e0e84088c04903f600ba00bc10f009a14e40c486c1036a005c12040f3874a03cc3c1816c814b029429640f785922f9a079c3a1016d024e0308093011902d603481b1016a02b408b818681e3018402440dd835e13cc0b180e307d603740c140c981e2053406440f198be053c6b740c98286315a05bc03108f902be08781c880ab043c02a409f872e02ba038cbe703e62a8a031c4e50b9e037407940618746020c031806103960742031c3a30225018609f806303c201841c4840d0192059a031c1e100c206741d1813f05f60be408d83a3034a069c07781cb0006020c05380bf02e222c48cd80f080c304fc0e5800300e2018c206810d0712069c0d280ef02ae020c3b9811102fe049417c80b70a8e01840a3406380e2072c001808307461dcc0bf81a7034a03bc03182f91de604ac0be817080e3072c04f800322d219cc25c8083074603dc17c813b014e02f4038819701e107860f084b7013d078634e81cb2386438a031c08300c5072e1d181cb0237027c2968113834e04440d241078236360c08341038206049a01bc03721e2093408941dfa5c6090c010400587720012005c0d30016032a036c06d185d077605f82d70315076e73e81911d29051e6e881471ba507463c5878d1d86074401240e181c2034c0d2806b1be5047e1d286c7023d075e0898048839b0b3c0c54047808e012c071417d9b9e05f2063c0c7154d04ee0a981cd00a103de09d80f6822f045c09d416d809a04740b68050833f0984133838f090902b60cf814f0159067e6ff814d1c0505961ce80f6828306940b2804880fb075c0a3807c818f2a843aa8a8a80f3022c0ee80788033408c83240119c2615bc70e400b8016031c7ee400b826a16cc0cf87cf000214e402680910282173c00c846f0dea004400541359d6a11ac236863d1a96032a070c13501c1075e03e801d1c4d074e2b78e2683a31c4c0d341cd821e11aa0e5c10f009a0726041805082db043c296401381061e2a005c09102da0504009800a836b043c0da8f66838f147c013415d9e62053c71c400f82ba003a00ac015001d07161a7800e81b7036c007416982d2003a0b6c16d001d029e053800e822304440074115822a003a02cc059001d070e0f0800e83831bcc00740a98152003a0dfc4df001d024e049800e837b071c00740cf819e003a0ddc289001d06e611a800e80bf017c00741b78546003a0d9c4d9001d06b6314800e8357127400741a1a2ea003a0b7c16f001d067e1a9800e833b094c007419b8372003a09cc139001d065e0d6800e831b0c84007418b847a003a01bc037001d05fe35a800e82fb47340074167a362003a0b1c283001d057e7bb800e82b7135c0074153896a003a09fcf75001d03967f9800e81c73b7c00740cd9db2003a05ccf69001d027e83c800e8133138c00740918bca003a038c60d001d01a6307800e80cf1f9c00740658fc2003a028c627001d0116310800e807317ac007403182b20122017c12d17cd00368c2800e800b003c2e185bb0c4e172c1e485c700be00340188f47038a010c01c922d2526452c00283c11eee1e5c3cc81630fda1e5c37b82fd008a019c69b4005801e0f047bb85cb0792171c2e185bb0c4e017c03880050f3a0f1c3cd8799005e093c09f82e90ef20e6c1c7808d0c6202e40b38483032a0632017c2df005e0b92006c03102b6003c2dd80311e8e071402180910132172c1e485c70b86189c02f800d0072014400785c30b76189c3bc808d00860e6c1c7806521163f2c360816a80cb1e6405f811301d9014600785bb0b8646aa01cc031078200e4007879b0f3a170c2dd86270b960f242e3805f00e200c43498f47038a)) (q (ReplayFast.packedGroup 5 0x2e007847d00021f3c0ad810f0072419c04684f500bd002600480eb02d5000e001800a801b000c369400580060142000c00f000201040224001800200340248015001e01e410480ef002201a406680050026075c05f80170d8e04543c490f92556098c17e82a102f1005e066852d00aa01f2009c00300f208240fd800f031607640598109006a0094363802e802300ec030400d800600047d281a5021a004c0d88015001e069c0068177007a047c3638065000a1b9c012878900960e7c78a80cf01be00a403d807f010d003600181a7034a052c0a88fa5004605cc0d8800f002e01cc05a810f001a014402981dd003a00440218199019e00cc17e401d8006043c3bb806300490046001810f00a601440068017034e06940a58fa50362003c00880cf01be0bf40da8095077a10fc01881cf0f12045c35f86c5009a008415390348023003c23e810d002605cc0258119004a1df4073801d0022068c2a480c703ee017200ec0d5006e15bc733801d1cd500de73b801d1cd100a6001802880030e94001800102ee0054007808d006e016c0978081071e0e6c3638779008e02fc0eb81bd01de1a5c05d847d032a074c7204047800605dc0dc81d9038a12bc023802480b7000c000817700d2023201bc003000205dc0469017006e03b200ac003002a00040bb805b00be003c84d808c80bf003c020405b8006005400081770302000c00a800102ee019c00781fb00d2020403b8bfa802b003c0a0900700d6005402d805f00d203347ef852d0f120824077818523b2098c1c981cd05f901a60f881fb00dd017e00181f1001e03fc0fd8173021e05dc0288053050215f402f84e9152e000c0bb8017050215f40da806b001e15b4088405b802a05cc022c00f20ed00560a0800f002a0124020c01302410056001806b200e01040098131019a023400a8fdf02ee038c3c48f5d25b1010600181b100d6401c0078083011a3e9403480b100b63efc32386bd034e15743c58d8301d2034c00280450b9e1ac4020818b010f03141e881f701b1020e00181770502055402440798006405c01b817a80ef2fe401392430c662c6c0dc8b5e80e7000c046852d1f4a02e409a80e080df003c54b4069800601a200cc039021e0064046406780060344033805080d3051414081d480af019402b406180ca1d4a00ec137003901760308be6809f178c248404d821e01da018c71d0279005e0028192802701840b0400f8742000c041815301064a8c00180310026003c87c8083002e070c80386ae801f03c406b8003010600c4009878d001e06dc030812724720cd4328907d04c500c63638017810e000c057400f8006) (ReplayFast.packedGroup 4 0x21f3c00280030022003c005800101a200e42e88091004e00ac03681a90112001c00484c7005a2fe40138089001e013c00c80fb02c900262ff85351036209412380c30f262ff2003c0d100060004007803903ee00aa001c0010f9e066c0008003000e1f3c007816f083a0b5c0af8120800f00043e780070016004400483a5011a165c0078070801300043e7800302de1c1c02b80128007002c00880010f9e004c0018105011a165c00781fb000e2f9a001c0010f9e004c01e800303760022001c06721e2000c00986c701d60044005856900021f3c05e8547002e006c03a8775074a0e6c02c81a10136023404883bf09661a8c00a86eb1d123a1c7408e7f001a1a5446c80311cf5006e00180010f9e004c363878b031e1b543e18761017a003c2a38017002245ac01380eb0f32002c2b4826504c60bf4150829f043a0474083817500361b6c1e58c75010a328200bc0130d8e00440e3800b0ad2437c04d8097004a1dd4083400380261b1c00881c7001615a400087cf036606fc3ba80bd0a8e000c86f8097020e0092001c00f00021f3c0d987750eb6004c363801704ca098c17e821d0005005e3ba803e802b007c0054013802214b403a8000802300043e7810f0009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27594 : (runProg 6 (evenMask 217) (s27594,get4 s27594 0) p27594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h56 h68 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s27594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3339,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R u8 Z797 8) 16),Z4731,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1564 29),Z5760,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),(R Z6821 u68 68),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z244,Z3619,Z244,Z244⟩,⟨Z1096,Z5118,Z1096,Z1096⟩,⟨(R Z1812 u103 103),Z6064,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z7058,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z482,Z3877,Z482,Z482⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1975,Z6384,Z1975,Z1975⟩,⟨(R u39 Z2803 39),Z7654,(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z573,Z4422,Z573,Z573⟩,⟨Z1440,(R (R Z5582 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2233,Z6608,Z2233,Z2233⟩,(R u124 Z3093 124)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3455,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z922 84),Z4959,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1604,(R (R Z5812 u56 56) u120 120),Z1604,Z1604⟩,⟨Z2475,(R Z6848 u68 68),Z2475,Z2475⟩⟩,⟨⟨(R Z296 u72 72),Z3684,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1133,Z5172,Z1133,Z1133⟩,⟨Z1830,Z6130,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z7143,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z504,Z4075,Z504,Z504⟩,⟨Z1327,Z5464,Z1327,Z1327⟩,⟨(R u39 Z2035 39),Z6444,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u113 Z2933 113),Z7740,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z4500 u56 56) u120 120),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1457 84) 124),Z5620,(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u44 Z2255 44),Z6676,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3169⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z972 84),Z5005,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1657 u80 80),(R Z5874 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2508 113),(R Z6879 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3739,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1155,Z5230,Z1155,Z1155⟩,⟨(R (R Z1870 u68 68) u108 108),Z6204,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u84 Z2664 84),Z7376,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z531,Z4167,Z531,Z531⟩,⟨Z1360,Z5511,Z1360,Z1360⟩,⟨(R u109 Z2122 109),Z6492,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2985 124),Z7844,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4554,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),(R (R Z5676 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R Z6719 u68 68),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3568,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 (R Z1038 u68 68) 84),(R (R Z5052 u56 56) u120 120),(R u84 (R Z1038 u68 68) 84),(R u84 (R Z1038 u68 68) 84)⟩,⟨Z1752,(R Z6008 u68 68),Z1752,Z1752⟩,⟨(R u49 Z2526 49),Z6987,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3830,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1196,(R (R Z5273 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1948,Z6276,Z1948,Z1948⟩,⟨(R Z2756 u56 56),Z7545,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z555,Z4314,Z555,Z555⟩,⟨Z1395,Z5540,Z1395,Z1395⟩,⟨(R Z2184 u108 108),Z6550,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R u124 Z3030 124)⟩,⟨⟨(R u16 Z780 16),Z4619,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1527 93),Z5724,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2338 45),(R Z6759 u68 68),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3357,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4912,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1568 29),Z5778,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),(R Z6830 u68 68),(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u8 Z262 8),Z3641,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1107,Z5127,Z1107,Z1107⟩,⟨(R Z1817 u103 103),Z6084,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2577 49),Z7066,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z488,Z3881,Z488,Z488⟩,⟨(R u93 Z1287 93),(R (R Z5439 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1987 39),Z6398,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2831,Z7680,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z577 16),(R (R Z4454 u56 56) u120 120),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1445,Z5588,Z1445,Z1445⟩,⟨(R Z2237 u108 108),Z6620,(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3462,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z926,Z4969,Z926,Z926⟩,⟨Z1624,Z5845,Z1624,Z1624⟩,⟨(R Z2485 u80 80),(R Z6853 u68 68),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u8 Z302 8),Z3710,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1137,(R (R Z5179 u56 56) u120 120),Z1137,Z1137⟩,⟨Z1834,Z6150,Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z7207,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z509,Z4095,Z509,Z509⟩,⟨Z1336,Z5475,Z1336,Z1336⟩,⟨(R u8 Z2045 8),Z6451,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2946,Z7761,Z2946,Z2946⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4518,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1471 29),(R (R Z5639 u56 56) u120 120),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R u44 Z2266 44) u60 60),Z6682,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1016 84),Z5010,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5968 u68 68),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2512 113),Z6896,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3765,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1172,(R (R Z5243 u56 56) u120 120),Z1172,Z1172⟩,⟨(R u109 Z1905 109),Z6224,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z7504,Z2681,Z2681⟩⟩,⟨⟨Z537,Z4183,Z537,Z537⟩,⟨Z1369,Z5525,Z1369,Z1369⟩,⟨(R u44 Z2150 44),Z6512,(R u44 Z2150 44),(R u44 Z2150 44)⟩,Z2997⟩,⟨⟨Z724,Z4568,Z724,Z724⟩,⟨(R u93 Z1498 93),(R (R Z5698 u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2324 109),(R Z6727 u68 68),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3260⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3581,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1044 29),(R (R Z5069 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1757,(R Z6020 u68 68),Z1757,Z1757⟩,⟨(R u49 Z2530 49),Z6999,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z406,Z3850,Z406,Z406⟩,⟨Z1200,(R (R Z5294 u56 56) u120 120),Z1200,Z1200⟩,⟨Z1954,Z6290,Z1954,Z1954⟩,⟨Z2770,Z7596,Z2770,Z2770⟩⟩,⟨⟨Z560,Z4347,Z560,Z560⟩,⟨Z1407,Z5549,Z1407,Z1407⟩,⟨Z2189,Z6564,Z2189,Z2189⟩,(R u124 Z3034 124)⟩,⟨⟨(R u16 Z784 16),Z4671,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),Z5736,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2358 109),(R Z6770 u68 68),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3410,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z883,Z4926,Z883,Z883⟩,⟨(R u93 Z1582 93),Z5788,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),(R Z6838 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z281,Z3649,Z281,Z281⟩,⟨Z1118,Z5139,Z1118,Z1118⟩,⟨Z1822,Z6098,Z1822,Z1822⟩,⟨(R u49 Z2588 49),Z7114,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z496,Z3885,Z496,Z496⟩,⟨Z1304,(R (R Z5450 u56 56) u120 120),Z1304,Z1304⟩,⟨(R u39 Z1998 39),Z6412,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2837 u103 103) u120 120),Z7708,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z581 44),Z4474,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1449 124),Z5603,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2241,Z6628,Z2241,Z2241⟩,(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z957 u20 20),Z4980,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1637,Z5852,Z1637,Z1637⟩,⟨(R u49 Z2492 49),(R Z6858 u68 68),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u39 Z320 39),Z3725,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1144,Z5208,Z1144,Z1144⟩,⟨(R u44 Z1838 44),Z6168,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7285,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z516,Z4119,Z516,Z516⟩,⟨Z1348,(R (R Z5490 u56 56) u120 120),Z1348,Z1348⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6464,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z2969 u60 60),Z7783,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4530,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R (R Z5649 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2306 45),Z6692,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3206⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1022 84),Z5022,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5988 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2516 113),Z6914,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3793,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1181,Z5253,Z1181,Z1181⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R u113 Z2714 113),Z7530,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z543,Z4211,Z543,Z543⟩,⟨Z1377,Z5530,Z1377,Z1377⟩,⟨Z2161,Z6524,Z2161,Z2161⟩,Z3016⟩,⟨⟨Z768,(R (R Z4576 u56 56) u120 120),Z768,Z768⟩,⟨(R u29 Z1502 29),(R (R Z5704 u56 56) u120 120),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2329,(R Z6738 u68 68),Z2329,Z2329⟩,Z3267⟩⟩,⟨⟨⟨Z194,Z3589,Z194,Z194⟩,⟨(R u93 Z1070 93),Z5091,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1762,(R Z6027 u68 68),Z1762,Z1762⟩,⟨(R u113 Z2550 113),Z7015,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u8 Z1209 8),Z5305,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1962,Z6360,Z1962,Z1962⟩,⟨(R Z2781 u120 120),Z7638,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z564,Z4367,Z564,Z564⟩,⟨Z1411,(R (R Z5555 u56 56) u120 120),Z1411,Z1411⟩,⟨(R u44 Z2198 44),Z6580,(R u44 Z2198 44),(R u44 Z2198 44)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4691,(R u16 (R u8 Z788 8) 16),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1535 93),Z5742,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2362 109),(R Z6797 u68 68),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3430,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z906 u20 20),(R (R Z4933 u56 56) u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1592 93),(R (R Z5803 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6844 u68 68),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩⟩,⟨⟨Z291,Z3675,Z291,Z291⟩,⟨Z1124,Z5147,Z1124,Z1124⟩,⟨(R u44 Z1826 44),Z6116,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2602 113),Z7131,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z500,Z4051,Z500,Z500⟩,⟨Z1315,Z5459,Z1315,Z1315⟩,⟨(R u39 Z2002 39),Z6430,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2916,Z7733,Z2916,Z2916⟩⟩,⟨⟨(R u44 Z585 44),Z4487,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u84 Z1453 84),Z5611,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u44 Z2247 44),Z6664,(R u44 Z2247 44),(R u44 Z2247 44)⟩,(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z967 84),Z4997,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R Z1653 u80 80),(R (R Z5864 u56 56) u120 120),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2499 49),(R Z6870 u68 68),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3733,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1148,Z5221,Z1148,Z1148⟩,⟨Z1856,Z6192,Z1856,Z1856⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z7335,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z525,Z4147,Z525,Z525⟩,⟨Z1355,Z5501,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z6480,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2975 124),Z7810,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u16 Z682 16),(R (R Z4539 u56 56) u120 120),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1488 93),Z5662,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),Z6706,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3211⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3543,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1030 84),Z5042,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1734,(R Z5996 u68 68),Z1734,Z1734⟩,⟨Z2522,Z6951,Z2522,Z2522⟩⟩,⟨⟨(R u8 Z366 8),Z3800,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1186,Z5261,Z1186,Z1186⟩,⟨Z1943,Z6260,Z1943,Z1943⟩,⟨Z2734,Z7541,Z2734,Z2734⟩⟩,⟨⟨Z547,Z4231,Z547,Z547⟩,⟨Z1386,Z5535,Z1386,Z1386⟩,⟨Z2179,Z6534,Z2179,Z2179⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z774 u80 80),Z4595,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1507 29),Z5718,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2334 45),(R Z6744 u68 68),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3290 u56 56) u60 60)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3596,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),Z5104,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1789,Z6040,Z1789,Z1789⟩,⟨(R u113 Z2554 113),Z7035,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R u84 Z1232 84),Z5312,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨Z1969,Z6370,Z1969,Z1969⟩,⟨Z2785,Z7643,Z2785,Z2785⟩⟩,⟨⟨(R u44 Z569 44),Z4395,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨Z1416,Z5571,Z1416,Z1416⟩,⟨Z2215,Z6592,Z2215,Z2215⟩,(R u124 Z3085 124)⟩,⟨⟨(R u16 (R u8 Z792 8) 16),(R (R Z4714 u56 56) u120 120),(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1554 29),(R (R Z5748 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2382,(R Z6809 u68 68),Z2382,Z2382⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3351,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4904,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),Z5768,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),(R Z6823 u68 68),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨Z247,Z3620,Z247,Z247⟩,⟨Z1101,Z5120,Z1101,Z1101⟩,⟨(R Z1813 u103 103),Z6068,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2574,Z7059,Z2574,Z2574⟩⟩,⟨⟨Z483,Z3878,Z483,Z483⟩,⟨(R u29 Z1266 29),Z5433,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1976,Z6388,Z1976,Z1976⟩,⟨Z2805,Z7659,Z2805,Z2805⟩⟩,⟨⟨(R u44 Z574 44),Z4427,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1442,(R (R Z5583 u56 56) u120 120),Z1442,Z1442⟩,⟨Z2234,Z6610,Z2234,Z2234⟩,(R u124 Z3096 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3456,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z923 84),Z4961,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1606,(R (R Z5813 u56 56) u120 120),Z1606,Z1606⟩,⟨(R Z2482 u108 108),(R Z6850 u68 68),(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨(R Z297 u72 72),Z3688,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1134,(R (R Z5174 u56 56) u120 120),Z1134,Z1134⟩,⟨Z1831,Z6132,Z1831,Z1831⟩,⟨(R u113 Z2613 113),Z7147,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z506,Z4079,Z506,Z506⟩,⟨Z1329,(R (R Z5469 u56 56) u120 120),Z1329,Z1329⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6446,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u113 Z2934 113),Z7742,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z4506,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u124 Z1458 124),(R (R Z5621 u56 56) u120 120),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u44 Z2257 44),Z6678,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z979,Z5006,Z979,Z979⟩,⟨(R Z1658 u80 80),(R Z5956 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2509 113),(R Z6882 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3741,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1161,(R (R Z5231 u56 56) u120 120),Z1161,Z1161⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6212,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u124 Z2668 124),Z7390,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z534,(R (R Z4174 u56 56) u120 120),Z534,Z534⟩,⟨Z1362,Z5516,Z1362,Z1362⟩,⟨Z2133,Z6496,Z2133,Z2133⟩,⟨(R u124 Z2986 124),Z7846,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4555,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5678,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),(R Z6722 u68 68),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3255⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 (R Z1039 u68 68) 84),(R (R Z5053 u56 56) u120 120),(R u84 (R Z1039 u68 68) 84),(R u84 (R Z1039 u68 68) 84)⟩,⟨Z1753,(R Z6010 u68 68),Z1753,Z1753⟩,⟨(R u49 Z2527 49),Z6988,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3837,(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1197,Z5280,Z1197,Z1197⟩,⟨Z1950,Z6280,Z1950,Z1950⟩,⟨(R Z2757 u56 56),Z7559,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z556,Z4327,Z556,Z556⟩,⟨Z1396,Z5541,Z1396,Z1396⟩,⟨(R Z2185 u108 108),Z6552,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3031 124)⟩,⟨⟨(R u16 Z781 16),Z4651,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1528 93),Z5732,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2339 45),(R Z6763 u68 68),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3359,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4916,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1569 29),(R (R Z5779 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),(R Z6831 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3642,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1108,Z5131,Z1108,Z1108⟩,⟨Z1818,Z6088,Z1818,Z1818⟩,⟨(R u49 Z2578 49),Z7087,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z489,Z3882,Z489,Z489⟩,⟨(R u93 Z1292 93),Z5441,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1989 39),Z6400,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z7688,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),(R (R Z4455 u56 56) u120 120),(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1446 124),(R (R Z5594 u56 56) u120 120),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R Z2238 u108 108),Z6624,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z927,Z4970,Z927,Z927⟩,⟨(R u16 Z1625 16),Z5846,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6854 u68 68),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R u8 Z308 8),Z3716,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1140,(R (R Z5183 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u44 Z1835 44),Z6156,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2617 113),Z7243,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z510,Z4099,Z510,Z510⟩,⟨Z1343,Z5476,Z1343,Z1343⟩,⟨Z2067,Z6452,Z2067,Z2067⟩,⟨Z2953,Z7767,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),(R (R Z5643 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R u44 Z2267 44) u60 60),Z6683,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1017 84),Z5011,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5976 u68 68),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2513 113),Z6897,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3767,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1173,Z5245,Z1173,Z1173⟩,⟨(R u109 Z1906 109),Z6228,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z7514,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z539,Z4187,Z539,Z539⟩,⟨Z1370,Z5526,Z1370,Z1370⟩,⟨(R u44 Z2151 44),Z6514,(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z2999⟩,⟨⟨(R u16 Z729 16),(R (R Z4573 u56 56) u120 120),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1499 93),Z5700,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2325 109),(R Z6729 u68 68),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3261⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3582,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1050 29),Z5071,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1759,(R Z6024 u68 68),Z1759,Z1759⟩,⟨(R u49 Z2531 49),Z7006,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3854,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1201,Z5297,Z1201,Z1201⟩,⟨Z1956,Z6292,Z1956,Z1956⟩,⟨Z2777,Z7597,Z2777,Z2777⟩⟩,⟨⟨Z561,(R (R Z4354 u56 56) u120 120),Z561,Z561⟩,⟨Z1408,Z5550,Z1408,Z1408⟩,⟨(R u44 Z2191 44),Z6568,(R u44 Z2191 44),(R u44 Z2191 44)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R (R Z4678 u56 56) u120 120),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1532 93),Z5737,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2359 109),(R Z6775 u68 68),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,Z4928,Z900,Z900⟩,⟨(R u93 Z1583 93),(R (R Z5798 u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),(R Z6839 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z282,Z3651,Z282,Z282⟩,⟨Z1119,Z5141,Z1119,Z1119⟩,⟨(R u44 Z1823 44),Z6100,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2589 49),Z7120,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z497,Z3886,Z497,Z497⟩,⟨Z1307,Z5452,Z1307,Z1307⟩,⟨(R u39 Z1999 39),Z6416,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7711,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z582 16),Z4475,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u84 Z1450 84),(R (R Z5604 u56 56) u120 120),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u44 Z2243 44),Z6654,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z958 u20 20),Z4981,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1641,(R (R Z5853 u56 56) u120 120),Z1641,Z1641⟩,⟨(R u49 Z2493 49),(R Z6859 u68 68),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z340,Z3726,Z340,Z340⟩,⟨Z1145,Z5209,Z1145,Z1145⟩,⟨Z1845,Z6180,Z1845,Z1845⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),Z7291,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z519,Z4123,Z519,Z519⟩,⟨Z1349,Z5493,Z1349,Z1349⟩,⟨(R (R Z2082 u72 72) u120 120),Z6472,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R Z2970 u60 60),Z7789,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4531,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),Z5652,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2312 45),Z6696,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3207⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3536,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z1024 84),(R (R Z5025 u56 56) u120 120),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5990 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2517 113),Z6921,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z363 8),Z3794,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1182,(R (R Z5254 u56 56) u120 120),Z1182,Z1182⟩,⟨Z1930,Z6248,Z1930,Z1930⟩,⟨(R u113 Z2719 113),Z7531,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z544,Z4215,Z544,Z544⟩,⟨Z1380,Z5531,Z1380,Z1380⟩,⟨Z2170,Z6528,Z2170,Z2170⟩,Z3017⟩,⟨⟨(R Z771 u80 80),Z4583,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1504 29),Z5710,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z6739 u68 68),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3591,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),Z5095,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,(R Z6028 u68 68),Z1763,Z1763⟩,⟨(R u113 Z2551 113),Z7028,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3861,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u8 Z1215 8),Z5306,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1963,Z6364,Z1963,Z1963⟩,⟨(R Z2782 u120 120),Z7640,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨Z1412,Z5567,Z1412,Z1412⟩,⟨(R u44 Z2199 44),Z6582,(R u44 Z2199 44),(R u44 Z2199 44)⟩,(R u124 Z3080 124)⟩,⟨⟨(R u16 Z789 16),(R (R Z4694 u56 56) u120 120),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1536 93),(R (R Z5743 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2363 109),(R Z6798 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3451,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z907 u20 20),Z4936,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1593 93),(R (R Z5807 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u44 (R u16 Z2453 16) 44),(R Z6845 u68 68),(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z293,Z3677,Z293,Z293⟩,⟨Z1127,(R (R Z5153 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u44 Z1827 44),Z6120,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2603 113),Z7133,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z501,Z4055,Z501,Z501⟩,⟨Z1321,(R (R Z5460 u56 56) u120 120),Z1321,Z1321⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7735,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z594,(R (R Z4497 u56 56) u120 120),Z594,Z594⟩,⟨(R u124 (R u84 Z1454 84) 124),(R (R Z5613 u56 56) u120 120),(R u124 (R u84 Z1454 84) 124),(R u124 (R u84 Z1454 84) 124)⟩,⟨(R u44 Z2249 44),Z6668,(R u44 Z2249 44),(R u44 Z2249 44)⟩,(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z969 84),(R (R Z4998 u56 56) u120 120),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1654,(R (R Z5865 u56 56) u120 120),Z1654,Z1654⟩,⟨(R u49 Z2505 49),(R Z6873 u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3735,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1149,Z5223,Z1149,Z1149⟩,⟨(R (R Z1866 u68 68) u108 108),Z6193,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),Z7349,(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨Z528,Z4151,Z528,Z528⟩,⟨Z1356,Z5502,Z1356,Z1356⟩,⟨(R u109 Z2115 109),Z6484,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2976 124),Z7811,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z696,(R (R Z4540 u56 56) u120 120),Z696,Z696⟩,⟨(R u93 Z1489 93),Z5666,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z6708,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3216⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z1033 84),(R (R Z5043 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1735,(R Z5998 u68 68),Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6958,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),Z3811,(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1190,Z5263,Z1190,Z1190⟩,⟨Z1945,Z6264,Z1945,Z1945⟩,⟨Z2743,Z7542,Z2743,Z2743⟩⟩,⟨⟨Z548,(R (R Z4238 u56 56) u120 120),Z548,Z548⟩,⟨Z1390,Z5536,Z1390,Z1390⟩,⟨Z2180,Z6536,Z2180,Z2180⟩,(R u124 Z3026 124)⟩,⟨⟨Z776,Z4599,Z776,Z776⟩,⟨(R u29 Z1508 29),Z5720,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2335 45),(R Z6747 u68 68),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3613,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z5109,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1800,Z6052,Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z7037,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨(R u84 Z1238 84),Z5424,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z1971,Z6372,Z1971,Z1971⟩,⟨(R Z2786 u120 120),Z7644,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4406 u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R Z5573 u56 56) u120 120),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2229,Z6596,Z2229,Z2229⟩,(R u124 Z3087 124)⟩,⟨⟨(R u16 (R u8 Z794 8) 16),(R (R Z4715 u56 56) u120 120),(R u16 (R u8 Z794 8) 16),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1555 29),(R (R Z5749 u56 56) u120 120),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),(R Z6817 u68 68),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3352,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4908,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R (R Z5770 u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R Z6828 u68 68),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u8 Z250 8),Z3633,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1102,(R (R Z5123 u56 56) u120 120),Z1102,Z1102⟩,⟨(R Z1814 u103 103),Z6080,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2575,Z7060,Z2575,Z2575⟩⟩,⟨⟨Z485,Z3879,Z485,Z485⟩,⟨(R u93 Z1281 93),Z5436,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z1983 39),Z6392,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u39 Z2807 39),Z7663,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u44 Z575 44),Z4430,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1443 124),Z5586,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2235,Z6612,Z2235,Z2235⟩,(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3458,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z924 84),(R (R Z4962 u56 56) u120 120),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1617,(R (R Z5839 u56 56) u120 120),Z1617,Z1617⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z6851 u68 68),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨(R Z299 u72 72),Z3707,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1135,Z5176,Z1135,Z1135⟩,⟨(R u44 Z1832 44),Z6136,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2614 113),Z7149,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z507,Z4083,Z507,Z507⟩,⟨Z1330,Z5472,Z1330,Z1330⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6448,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u113 Z2939 113),Z7747,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R Z616 u68 68) u80 80) u108 108),Z4515,(R (R (R Z616 u68 68) u80 80) u108 108),(R (R (R Z616 u68 68) u80 80) u108 108)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z5634 u56 56) u120 120),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u44 Z2260 44),Z6680,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z980,Z5007,Z980,Z980⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2510 113),Z6889,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3756,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1167,Z5236,Z1167,Z1167⟩,⟨(R u45 (R u39 Z1885 39) 45),Z6214,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u124 (R u84 Z2669 84) 124),Z7493,(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨Z535,(R (R Z4175 u56 56) u120 120),Z535,Z535⟩,⟨Z1365,(R (R Z5517 u56 56) u120 120),Z1365,Z1365⟩,⟨Z2136,Z6500,Z2136,Z2136⟩,⟨(R u124 Z2987 124),Z7848,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4563,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1495 93),(R (R Z5689 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R Z6723 u68 68),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3258⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 (R Z1040 u68 68) 84),Z5062,(R u84 (R Z1040 u68 68) 84),(R u84 (R Z1040 u68 68) 84)⟩,⟨Z1755,(R Z6012 u68 68),Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6991,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z372 8),Z3843,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1198,(R (R Z5281 u56 56) u120 120),Z1198,Z1198⟩,⟨Z1951,Z6284,Z1951,Z1951⟩,⟨Z2768,Z7567,Z2768,Z2768⟩⟩,⟨⟨Z557,Z4334,Z557,Z557⟩,⟨Z1402,Z5545,Z1402,Z1402⟩,⟨(R Z2186 u108 108),Z6556,(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u16 (R u8 Z782 8) 16),(R (R Z4658 u56 56) u120 120),(R u16 (R u8 Z782 8) 16),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1529 93),Z5733,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2356 109),(R Z6766 u68 68),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3366,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4917 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5784 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2411 109),(R Z6834 u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z267,Z3644,Z267,Z267⟩,⟨Z1114,(R (R Z5134 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u44 Z1820 44),Z6092,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2579 49),Z7110,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z491,Z3883,Z491,Z491⟩,⟨(R u93 Z1293 93),Z5447,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1994 39),Z6404,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2835 u120 120),Z7696,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z579,Z4462,Z579,Z579⟩,⟨(R u84 Z1447 84),Z5596,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2239 u108 108),Z6625,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨⟨Z35,Z3464,Z35,Z35⟩,⟨Z934,Z4974,Z934,Z934⟩,⟨(R u16 Z1626 16),(R (R Z5848 u56 56) u120 120),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6855 u68 68),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3718,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1142,(R (R Z5188 u56 56) u120 120),Z1142,Z1142⟩,⟨(R u44 Z1836 44),Z6164,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2626,Z7267,Z2626,Z2626⟩⟩,⟨⟨Z511,(R (R Z4106 u56 56) u120 120),Z511,Z511⟩,⟨Z1345,(R (R Z5477 u56 56) u120 120),Z1345,Z1345⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6456,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2956,Z7770,Z2956,Z2956⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4526,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1477 29),Z5646,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6684,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,Z3195⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1019 84),Z5015,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2514 113),Z6901,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z359 8),Z3773,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1177,Z5246,Z1177,Z1177⟩,⟨(R u109 Z1917 109),Z6232,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2708 113),Z7522,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z541,Z4195,Z541,Z541⟩,⟨Z1374,Z5527,Z1374,Z1374⟩,⟨(R u44 Z2152 44),Z6516,(R u44 Z2152 44),(R u44 Z2152 44)⟩,Z3011⟩,⟨⟨Z750,(R (R Z4574 u56 56) u120 120),Z750,Z750⟩,⟨Z1500,Z5701,Z1500,Z1500⟩,⟨(R u109 Z2326 109),(R Z6730 u68 68),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3585,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1051 29),Z5072,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1760,(R Z6025 u68 68),Z1760,Z1760⟩,⟨(R u49 Z2532 49),Z7008,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z429,Z3855,Z429,Z429⟩,⟨Z1203,(R (R Z5299 u56 56) u120 120),Z1203,Z1203⟩,⟨Z1957,Z6352,Z1957,Z1957⟩,⟨Z2778,Z7611,Z2778,Z2778⟩⟩,⟨⟨Z562,(R (R Z4355 u56 56) u120 120),Z562,Z562⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨(R u44 Z2194 44),Z6572,(R u44 Z2194 44),(R u44 Z2194 44)⟩,Z3044⟩,⟨⟨(R u16 (R u8 Z786 8) 16),(R (R Z4679 u56 56) u120 120),(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1533 93),Z5738,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2360 109),(R Z6778 u68 68),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3422,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4931,Z901,Z901⟩,⟨(R u93 Z1590 93),Z5800,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2424 109),(R Z6840 u68 68),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z283,Z3671,Z283,Z283⟩,⟨Z1121,Z5142,Z1121,Z1121⟩,⟨Z1824,Z6104,Z1824,Z1824⟩,⟨(R u49 Z2590 49),Z7124,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z498,Z3887,Z498,Z498⟩,⟨Z1309,Z5457,Z1309,Z1309⟩,⟨(R u39 Z2000 39),Z6420,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2839 u103 103),Z7725,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4476,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1451,Z5606,Z1451,Z1451⟩,⟨(R u44 Z2244 44),Z6656,(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z959 u20 20),Z4984,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1647,(R (R Z5858 u56 56) u120 120),Z1647,Z1647⟩,⟨(R u49 Z2494 49),(R Z6860 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z343,Z3729,Z343,Z343⟩,⟨Z1146,Z5211,Z1146,Z1146⟩,⟨Z1847,Z6184,Z1847,Z1847⟩,⟨(R (R Z2651 u20 20) u56 56),Z7312,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z522,Z4143,Z522,Z522⟩,⟨Z1353,(R (R Z5495 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u45 Z2084 45),Z6474,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2972 u60 60),Z7795,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4537 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),Z5658,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2313 109),Z6700,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3208⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1026 84),Z5027,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1712,(R Z5992 u68 68),Z1712,Z1712⟩,⟨(R u113 Z2519 113),Z6927,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3797,(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1183,Z5257,Z1183,Z1183⟩,⟨Z1936,Z6252,Z1936,Z1936⟩,⟨(R u113 Z2720 113),Z7538,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z545,Z4219,Z545,Z545⟩,⟨Z1382,Z5532,Z1382,Z1382⟩,⟨Z2171,Z6532,Z2171,Z2171⟩,Z3018⟩,⟨⟨(R Z772 u80 80),Z4587,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1505 29),(R (R Z5713 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),(R Z6740 u68 68),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3274⟩⟩,⟨⟨⟨Z218,Z3594,Z218,Z218⟩,⟨(R u93 Z1077 93),Z5096,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z6030,Z1765,Z1765⟩,⟨(R u113 Z2552 113),Z7029,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3866,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1228 84),(R (R Z5308 u56 56) u120 120),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1966,Z6366,Z1966,Z1966⟩,⟨(R Z2783 u120 120),Z7641,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z567,Z4375,Z567,Z567⟩,⟨Z1413,(R (R Z5568 u56 56) u120 120),Z1413,Z1413⟩,⟨Z2205,Z6584,Z2205,Z2205⟩,(R u124 Z3082 124)⟩,⟨⟨(R u16 Z790 16),(R (R Z4695 u56 56) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1552,Z5745,Z1552,Z1552⟩,⟨(R u109 Z2364 109),(R Z6805 u68 68),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3452,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z920 84),Z4955,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1594 93),Z5809,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),(R Z6846 u68 68),(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨(R Z294 u72 72),Z3680,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1131,Z5159,Z1131,Z1131⟩,⟨Z1828,Z6124,Z1828,Z1828⟩,⟨(R u113 Z2604 113),Z7136,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z502,Z4063,Z502,Z502⟩,⟨Z1322,Z5462,Z1322,Z1322⟩,⟨(R u39 Z2032 39),Z6436,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u113 Z2927 113),Z7737,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),(R (R Z4498 u56 56) u120 120),(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨(R u124 Z1455 124),Z5616,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u44 Z2251 44),Z6672,(R u44 Z2251 44),(R u44 Z2251 44)⟩,(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z970 84),Z5002,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R Z1655 u80 80),Z5868,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2506 113),(R Z6876 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3737,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1152,Z5224,Z1152,Z1152⟩,⟨(R (R Z1868 u68 68) u108 108),Z6196,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u124 Z2662 124),Z7361,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z529,Z4155,Z529,Z529⟩,⟨Z1357,(R (R Z5505 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2116 109),Z6488,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2983 124),Z7816,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z714,Z4550,Z714,Z714⟩,⟨(R u93 Z1490 93),(R (R Z5668 u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),Z6712,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3234⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3564,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 (R Z1036 u68 68) 84),(R (R Z5047 u56 56) u120 120),(R u84 (R Z1036 u68 68) 84),(R u84 (R Z1036 u68 68) 84)⟩,⟨Z1736,(R Z6000 u68 68),Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6970,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z3813,(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1193,(R (R Z5264 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1946,Z6272,Z1946,Z1946⟩,⟨Z2752,Z7543,Z2752,Z2752⟩⟩,⟨⟨Z550,(R (R Z4239 u56 56) u120 120),Z550,Z550⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨Z2182,Z6540,Z2182,Z2182⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 Z778 16),(R (R Z4607 u56 56) u120 120),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1509 29),(R (R Z5721 u56 56) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2336 45),(R Z6748 u68 68),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3614,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1091,(R (R Z5111 u56 56) u120 120),Z1091,Z1091⟩,⟨Z1801,Z6056,Z1801,Z1801⟩,⟨(R u113 Z2556 113),Z7049,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z475,Z3875,Z475,Z475⟩,⟨(R (R Z1251 u72 72) u120 120),Z5426,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1973,Z6380,Z1973,Z1973⟩,⟨Z2787,Z7651,Z2787,Z2787⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4407 u56 56) u120 120),(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1438 u20 20) u60 60),(R (R Z5577 u56 56) u120 120),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2230,Z6600,Z2230,Z2230⟩,(R u124 Z3089 124)⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R (R Z4718 u56 56) u120 120),(R u16 (R u8 Z795 8) 16),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1556 29),Z5752,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),(R Z6819 u68 68),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3355,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4910,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),Z5777,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z6829 u68 68),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R u8 Z261 8),Z3639,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1106,Z5125,Z1106,Z1106⟩,⟨Z1815,Z6082,Z1815,Z1815⟩,⟨(R u49 Z2576 49),Z7062,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z486,Z3880,Z486,Z486⟩,⟨(R u93 Z1286 93),Z5438,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z1984 39),Z6396,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2828,Z7665,Z2828,Z2828⟩⟩,⟨⟨(R u16 Z576 16),Z4447,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u84 Z1444 84),Z5587,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R Z2236 u108 108),Z6616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z925 84),Z4968,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨(R u16 Z1623 16),(R (R Z5843 u56 56) u120 120),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6852 u68 68),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3708,Z300,Z300⟩,⟨Z1136,Z5177,Z1136,Z1136⟩,⟨(R u44 Z1833 44),Z6148,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2615 113),Z7165,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z508,Z4087,Z508,Z508⟩,⟨Z1332,Z5474,Z1332,Z1332⟩,⟨(R u8 Z2043 8),Z6449,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2942,Z7758,Z2942,Z2942⟩⟩,⟨⟨(R (R (R Z617 u68 68) u80 80) u108 108),Z4516,(R (R (R Z617 u68 68) u80 80) u108 108),(R (R (R Z617 u68 68) u80 80) u108 108)⟩,⟨(R u29 Z1470 29),Z5636,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u44 Z2263 44) u60 60),Z6681,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z988,(R (R Z5008 u56 56) u120 120),Z988,Z988⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5964 u68 68),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2511 113),Z6893,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z356 8),Z3763,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1169,Z5238,Z1169,Z1169⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6220,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u124 (R u84 Z2674 84) 124),Z7501,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨Z536,Z4182,Z536,Z536⟩,⟨Z1368,Z5521,Z1368,Z1368⟩,⟨(R u44 Z2147 44),Z6504,(R u44 Z2147 44),(R u44 Z2147 44)⟩,(R u124 Z2988 124)⟩,⟨⟨Z722,Z4567,Z722,Z722⟩,⟨(R u93 Z1497 93),(R (R Z5694 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2323 109),(R Z6726 u68 68),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3259⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 (R Z1041 u68 68) 84),Z5068,(R u84 (R Z1041 u68 68) 84),(R u84 (R Z1041 u68 68) 84)⟩,⟨Z1756,(R Z6016 u68 68),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6992,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3847,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1199,Z5284,Z1199,Z1199⟩,⟨Z1953,Z6288,Z1953,Z1953⟩,⟨Z2769,Z7587,Z2769,Z2769⟩⟩,⟨⟨Z559,Z4343,Z559,Z559⟩,⟨Z1406,(R (R Z5547 u56 56) u120 120),Z1406,Z1406⟩,⟨(R Z2188 u108 108),Z6560,(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u16 Z783 16),(R (R Z4659 u56 56) u120 120),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1530 93),(R (R Z5734 u56 56) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2357 109),(R Z6768 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3375,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4920,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1581 93),(R (R Z5785 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R Z6835 u68 68),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z272,Z3647,Z272,Z272⟩,⟨Z1116,Z5138,Z1116,Z1116⟩,⟨Z1821,Z6096,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z7113,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z492,Z3884,Z492,Z492⟩,⟨(R u93 Z1299 93),Z5449,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1996 39),Z6408,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R (R Z2836 u103 103) u120 120),Z7707,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u44 Z580 44),Z4467,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z5599,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R Z2240 u108 108),Z6626,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3105⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4975 u56 56) u120 120),Z936,Z936⟩,⟨Z1628,(R (R Z5849 u56 56) u120 120),Z1628,Z1628⟩,⟨(R u49 Z2490 49),(R Z6857 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3719,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1143,(R (R Z5189 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1837,Z6166,Z1837,Z1837⟩,⟨Z2628,Z7271,Z2628,Z2628⟩⟩,⟨⟨Z512,(R (R Z4107 u56 56) u120 120),Z512,Z512⟩,⟨Z1347,Z5489,Z1347,Z1347⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6460,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2965,Z7775,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4527,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1480 29),(R (R Z5648 u56 56) u120 120),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u45 Z2299 45),Z6688,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3205⟩⟩,⟨⟨⟨Z88,Z3531,Z88,Z88⟩,⟨(R u84 Z1020 84),(R (R Z5017 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5984 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2515 113),Z6912,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3774,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1180,Z5247,Z1180,Z1180⟩,⟨(R Z1920 u103 103),Z6240,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2713 113),Z7523,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z542,Z4203,Z542,Z542⟩,⟨Z1375,(R (R Z5528 u56 56) u120 120),Z1375,Z1375⟩,⟨Z2156,Z6520,Z2156,Z2156⟩,Z3012⟩,⟨⟨Z767,(R (R Z4575 u56 56) u120 120),Z767,Z767⟩,⟨(R u29 Z1501 29),(R (R Z5703 u56 56) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2328 109),(R Z6736 u68 68),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3264⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3587,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1065,Z5089,Z1065,Z1065⟩,⟨Z1761,(R Z6026 u68 68),Z1761,Z1761⟩,⟨(R u113 Z2549 113),Z7011,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3856,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u8 Z1204 8),(R (R Z5303 u56 56) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1961,Z6356,Z1961,Z1961⟩,⟨Z2780,Z7625,Z2780,Z2780⟩⟩,⟨⟨Z563,Z4362,Z563,Z563⟩,⟨Z1410,Z5554,Z1410,Z1410⟩,⟨(R u44 Z2197 44),Z6578,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3051⟩,⟨⟨(R u16 Z787 16),Z4687,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1534 93),(R (R Z5739 u56 56) u120 120),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2361 109),(R Z6796 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z905 u20 20),Z4932,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1591 93),Z5801,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2435,(R Z6842 u68 68),Z2435,Z2435⟩⟩,⟨⟨Z290,Z3672,Z290,Z290⟩,⟨Z1122,(R (R Z5144 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1825,Z6108,Z1825,Z1825⟩,⟨(R u49 Z2591 49),Z7128,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z499,Z4050,Z499,Z499⟩,⟨Z1310,Z5458,Z1310,Z1310⟩,⟨(R u39 Z2001 39),Z6428,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u49 Z2895 49),Z7731,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4479,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u124 Z1452 124),Z5607,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u44 Z2246 44),Z6660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z960 u20 20),(R (R Z4987 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1650,(R (R Z5859 u56 56) u120 120),Z1650,Z1650⟩,⟨(R u49 Z2496 49),(R Z6862 u68 68),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3732,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1147,(R (R Z5218 u56 56) u120 120),Z1147,Z1147⟩,⟨Z1850,Z6188,Z1850,Z1850⟩,⟨(R (R Z2652 u20 20) u60 60),Z7323,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z524,Z4146,Z524,Z524⟩,⟨Z1354,(R (R Z5499 u56 56) u120 120),Z1354,Z1354⟩,⟨(R u45 Z2095 45),Z6476,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u124 Z2973 124),Z7807,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z671,(R (R Z4538 u56 56) u120 120),Z671,Z671⟩,⟨(R u93 Z1486 93),(R (R Z5659 u56 56) u120 120),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2314 109),Z6704,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3540,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u84 Z1028 84),(R (R Z5038 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1733,(R Z5994 u68 68),Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6931,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z365 8),Z3799,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1184,Z5259,Z1184,Z1184⟩,⟨Z1937,Z6256,Z1937,Z1937⟩,⟨Z2731,Z7540,Z2731,Z2731⟩⟩,⟨⟨Z546,Z4227,Z546,Z546⟩,⟨Z1383,Z5533,Z1383,Z1383⟩,⟨Z2172,Z6533,Z2172,Z2172⟩,(R Z3020 u60 60)⟩,⟨⟨(R Z773 u80 80),Z4588,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1506 29),Z5715,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),(R Z6743 u68 68),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3595,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R (R Z5098 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u39 Z1770 39),Z6036,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2553 113),Z7034,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3868,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1229,(R (R Z5309 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1967,Z6368,Z1967,Z1967⟩,⟨(R Z2784 u120 120),Z7642,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z568,Z4378,Z568,Z568⟩,⟨Z1414,Z5570,Z1414,Z1414⟩,⟨Z2209,Z6588,Z2209,Z2209⟩,(R u124 Z3083 124)⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z4696 u56 56) u120 120),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1553,Z5746,Z1553,Z1553⟩,⟨(R u109 Z2365 109),(R Z6808 u68 68),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3454,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z921 84),Z4957,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1595 93),Z5810,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2469,(R Z6847 u68 68),Z2469,Z2469⟩⟩,⟨⟨(R Z295 u72 72),Z3682,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1132,(R (R Z5161 u56 56) u120 120),Z1132,Z1132⟩,⟨(R u44 Z1829 44),Z6128,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2605 113),Z7137,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,⟨Z1323,Z5463,Z1323,Z1323⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6440,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u113 Z2928 113),Z7738,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R Z613 u68 68) u80 80) u108 108),(R (R Z4499 u56 56) u120 120),(R (R (R Z613 u68 68) u80 80) u108 108),(R (R (R Z613 u68 68) u80 80) u108 108)⟩,⟨(R u84 Z1456 84),Z5618,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u44 Z2253 44),Z6674,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z971 84),Z5003,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1656 u80 80),(R (R Z5871 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2507 113),(R Z6877 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3738,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1154,Z5229,Z1154,Z1154⟩,⟨(R (R Z1869 u68 68) u108 108),Z6200,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R u124 (R u84 Z2663 84) 124),Z7369,(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z530,Z4163,Z530,Z530⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6490,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2984 124),Z7835,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z718 u80 80),Z4551,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5675,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),(R Z6713 u68 68),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3235⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3566,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1037 84),Z5050,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1749,(R Z6006 u68 68),Z1749,Z1749⟩,⟨(R u49 Z2525 49),Z6974,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3823,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1195,Z5267,Z1195,Z1195⟩,⟨Z1947,Z6274,Z1947,Z1947⟩,⟨Z2754,Z7544,Z2754,Z2754⟩⟩,⟨⟨Z551,Z4251,Z551,Z551⟩,⟨Z1394,(R (R Z5538 u56 56) u120 120),Z1394,Z1394⟩,⟨(R Z2183 u108 108),Z6548,(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4615,(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1510 29),Z5723,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2337 45),(R Z6753 u68 68),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3615,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,Z5116,Z1095,Z1095⟩,⟨Z1811,Z6060,Z1811,Z1811⟩,⟨(R u113 Z2557 113),Z7055,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z478,Z3876,Z478,Z478⟩,⟨Z1254,(R (R Z5427 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,⟨(R u39 Z2801 39),Z7652,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R (R Z4408 u56 56) u120 120),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5580,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2232,Z6606,Z2232,Z2232⟩,(R u124 Z3091 124)⟩,⟨⟨(R u16 Z796 16),(R (R Z4719 u56 56) u120 120),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1557 29),(R (R Z5757 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6820 u68 68),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3337⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27594 ok27594)
