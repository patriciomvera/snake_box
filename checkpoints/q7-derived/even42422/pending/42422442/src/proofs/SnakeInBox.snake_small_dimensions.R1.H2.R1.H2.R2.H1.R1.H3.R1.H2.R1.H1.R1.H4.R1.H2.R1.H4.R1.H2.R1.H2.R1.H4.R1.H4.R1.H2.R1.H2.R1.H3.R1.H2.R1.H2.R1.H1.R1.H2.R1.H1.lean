import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s37860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277077) (lf 1163278) (lf 57349)) (node (lf 8412526040113556504708) (lf 12886237248) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953559225) (lf 7527046293573482151976) (lf 12953559225) (lf 12953559225)) (node (lf 1597603) (lf 8855337980866691924032) (lf 1597603) (lf 1597603))) (node (node (lf 7305658333200028598407) (lf 3260743) (lf 101165136543766) (lf 7305658333200028598407)) (node (lf 11068316684945203691532) (lf 1080987063388209187) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614601) (lf 9371756731943835041836) (lf 114912455614601) (lf 114912455614601)) (node (lf 136905372803241) (lf 8855401037858544992332) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 6420178585566483398790) (lf 783715955024183312) (lf 107763280150566) (lf 6420178585566483398790)) (node (lf 134702591025331) (lf 9371765723749927010320) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178546321) (lf 1116992774823395374) (lf 132505178546321) (lf 132505178546321)) (node (lf 1657386792527921232) (lf 90169080578056) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 1237141) (lf 954870334661230632) (lf 135255903092846) (lf 1237141)) (node (lf 12416622761) (lf 1116988375703076894) (lf 12416622761) (lf 12416622761)) (node (lf 189122443116616) (lf 8855355988668131672116) (lf 189122443116616) (lf 189122443116616)) (node (lf 9372063017957968363702) (lf 7305649320498383061004) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 1204363) (lf 3490079) (lf 7231799298206673846292) (lf 1204363)) (node (lf 6715398561535624495238) (lf 13423108168) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 1116992774420742184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 7896161332227578953792) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004101) (lf 3359067) (lf 7674728322658879438870) (lf 13490004101)) (node (lf 1433647) (lf 1116979578670399504) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 7527172396562072010796) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1941613) (lf 16644751446) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 1080943082922860560) (lf 107763280150566) (lf 9731940489)) (node (lf 9002857885867424645268) (lf 7822338300747308433424) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8929188018558074372242) (lf 7822338317239982850094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662515) (lf 130851011411976) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288063580368977934) (lf 1008900880973791267) (lf 9003056044246666379320) (lf 1288063580368977934)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 761941) (lf 8855446060660679245876) (lf 761941) (lf 761941)) (node (lf 16443613373) (lf 1146892) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 4630814725) (lf 3457325) (lf 107762072190996) (lf 4630814725)) (node (lf 10920724715757726105608) (lf 14227767331) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12027736542807803314182) (lf 123156577386536) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 6912794663) (lf 7822338331533634011208) (lf 6912794663) (lf 6912794663))) (node (node (lf 3020005387) (lf 3211625) (lf 8707610890496253411364) (lf 3020005387)) (node (lf 1071961176664260774) (lf 6715389541134645952528) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510062301381) (lf 131952938975276) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 1117015867252277334) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5704687637) (lf 878307491057238046) (lf 130854232637496) (lf 5704687637)) (node (lf 135802102669479) (lf 1117024658647810064) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269653364884) (lf 9371900848231422787630) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 134706483601589) (lf 8560226073697495678984) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 136351120121902) (lf 114362497499206) (lf 303139)) (node (lf 1548469) (lf 7896107270340352737310) (lf 1548469) (lf 1548469)) (node (lf 17114603743) (lf 7896107283534492270646) (lf 17114603743) (lf 17114603743)) (node (lf 1148553160883421374) (lf 134149814779916) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1543626759) (lf 3440955) (lf 134150351650836) (lf 1543626759)) (node (lf 1044936279962452104) (lf 1008922877850550356) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 4899528713) (lf 7084333445201925619756) (lf 4899528713) (lf 4899528713)) (node (lf 13282128667113555558440) (lf 8855401035659521736776) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 774698310208405636) (lf 3277175) (lf 101166076067876) (lf 774698310208405636)) (node (lf 8929043885775664726162) (lf 9371729694952907980816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535388905489) (lf 1144050656337707052) (lf 44535388905489) (lf 44535388905489)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777031044682629126) (lf 136350381883422) (lf 134153707094086) (lf 10256777031044682629126)) (node (lf 35737953542185) (lf 94568603549726) (lf 35737953542185) (lf 35737953542185)) (node (lf 122609976533143) (lf 105565196386356) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775538391) (lf 6051198665889813790732) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274378863047984037892) (lf 12215148598) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114341567) (lf 8265096195010743402526) (lf 17114341567) (lf 17114341567)) (node (lf 876579) (lf 8265096208204882935862) (lf 876579) (lf 876579)) (node (lf 3383707) (lf 9076536752677232869390) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3293463) (lf 9076626824669780443150) (lf 548871)) (node (lf 88859811084653856798556166) (lf 954868679756505152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 614467) (lf 95668786282536) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 7822338327135587500096) (lf 7852597349) (lf 7852597349))) (node (node (lf 40134926016521) (lf 3342667) (lf 127553416003606) (lf 40134926016521)) (node (lf 11068532865973856010252) (lf 1144037459110920227) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128106595131529) (lf 7896026213243641315372) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150666052579048063144) (lf 1117015866581188684) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 783713206245908614) (lf 819744752043212816) (lf 129753513033766) (lf 783713206245908614)) (node (lf 103916265447589) (lf 7822284257551779889168) (lf 103916265447589) (lf 103916265447589)) (node (lf 1080978823225868432) (lf 105564793733166) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057856721) (lf 90169080578056) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1515671) (lf 783720904101576748) (lf 7305793459875714990136) (lf 1515671)) (node (lf 136902151184553) (lf 7527082316872943042590) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827037) (lf 117659824472116) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 90169349013516) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1597587) (lf 3260709) (lf 90169885884436) (lf 1597587)) (node (lf 8486322024707295297670) (lf 963880284506996808) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 8265006128515753967656) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 9371900858127027437632) (lf 16443547813) (lf 16443547813))) (node (node (lf 13490266249) (lf 3318163) (lf 7674737329858134196246) (lf 13490266249)) (node (lf 11142328850567594852390) (lf 6641584550441164013584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 44535388872717) (lf 8855337969871575646252) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507057873069) (lf 139653010145376) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1543675923) (lf 1144003925214478352) (lf 8560226090190170095654) (lf 1543675923)) (node (lf 31339772698647) (lf 9371864802941729341456) (lf 31339772698647) (lf 31339772698647)) (node (lf 7852433477) (lf 1117004869451481134) (lf 7852433477) (lf 7852433477)) (node (lf 1108019665060905138) (lf 7674674271766769500168) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10671546511) (lf 1144021519279570988) (lf 8707755023276515573828) (lf 10671546511)) (node (lf 104466222563498) (lf 7379562407478526738462) (lf 104466222563498) (lf 104466222563498)) (node (lf 1843421) (lf 9372026952319524274228) (lf 1843421) (lf 1843421)) (node (lf 15839494332) (lf 101164465455116) (lf 15839494332) (lf 15839494332)))) (node (node (node (lf 10000375941) (lf 3457327) (lf 134150351650836) (lf 10000375941)) (node (lf 92919941079177) (lf 15033720928) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 7896161319033439420456) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 9371864833728054919240) (lf 15638257831) (lf 15638257831))) (node (node (lf 5167521805) (lf 3162479) (lf 101166076067876) (lf 5167521805)) (node (lf 8781505959233624260750) (lf 7822194185559232315408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629957) (lf 8265096202707324796972) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826572574827) (lf 1144050659156279382) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117110136283283) (lf 918841536971112478) (lf 108864805060676) (lf 117110136283283)) (node (lf 135802505322663) (lf 6715371534432717832222) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 9371909855430677545006) (lf 1761367) (lf 1761367)) (node (lf 136905641205973) (lf 8707908112678497615880) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1351843) (lf 918833285130780707) (lf 9076897071433748742214) (lf 1351843)) (node (lf 4362592303) (lf 7822338308443889827870) (lf 4362592303) (lf 4362592303)) (node (lf 17114587295) (lf 7822338321638029361206) (lf 17114587295) (lf 17114587295)) (node (lf 3219847) (lf 7305577264003856629774) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3350935) (lf 7231862349700968775702) (lf 4764917767)) (node (lf 7181017131) (lf 136353670258772) (lf 7181017131) (lf 7181017131)) (node (lf 44535120437257) (lf 7895990184446622285868) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789404873) (lf 1144050658216755272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 918828891648401540) (lf 3219847) (lf 8781532974780047196196) (lf 918828891648401540)) (node (lf 29140480991253) (lf 98965710602256) (lf 29140480991253) (lf 29140480991253)) (node (lf 62128917192777) (lf 98967723868206) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080995317913796782) (lf 78074452492296) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14429642899) (lf 878296496611885096) (lf 129756331606096) (lf 14429642899)) (node (lf 101717107974313) (lf 8855211861385427648542) (lf 101717107974313) (lf 101717107974313)) (node (lf 999917328870719638) (lf 1116998272784269364) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 140204444672183) (lf 8559955859918876213260) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 95119098552453) (lf 954863182198366262) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 8265105202209998159902) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 8855401025763917086774) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 7674593210272011567118) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 8781541969884674048014) (lf 1138821)) (node (lf 96218610196615) (lf 963877535526600768) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663171) (lf 6715425583125804515368) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1117004870659440704) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152082650513412) (lf 3178833) (lf 135249997512726) (lf 9740205152082650513412)) (node (lf 130304812884133) (lf 6346391609265000529936) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 7527136367765052981292) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9150666052578913616040) (lf 1144050658485190732) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 44531361898509) (lf 918841536031588368) (lf 7231952430489609371686) (lf 44531361898509)) (node (lf 103915996881045) (lf 7527172381168909221904) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728595) (lf 1116998272381616174) (lf 1728595) (lf 1728595)) (node (lf 132507124990160) (lf 8707610875103090622472) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1515657) (lf 819749701120606252) (lf 107764488110136) (lf 1515657)) (node (lf 516157) (lf 8855247890182446678046) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 139650057355316) (lf 1827019) (lf 1827019)) (node (lf 136905641238713) (lf 91268860657676) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 3211559) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 57727112241189) (lf 13690830915) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377182341) (lf 7822320299542938452008) (lf 125908377182341) (lf 125908377182341)) (node (lf 7986815079) (lf 9371909865326282195008) (lf 7986815079) (lf 7986815079))) (node (node (lf 2885804043) (lf 3490145) (lf 114359276273686) (lf 2885804043)) (node (lf 96218744414351) (lf 7527028265980833103888) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114947140) (lf 7896125292435443646508) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16175177957) (lf 1117010369559838804) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 878294296917508126) (lf 9076843010646034153510) (lf 14161207443)) (node (lf 65424633258007) (lf 131951059927056) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726246480931749908) (lf 123156980039726) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1675403390463148084) (lf 7305793433487435923464) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 999903581552427150) (lf 918829986595848227) (lf 8707800059272789360708) (lf 999903581552427150)) (node (lf 532541) (lf 7896071241543333707806) (lf 532541) (lf 532541)) (node (lf 1826911) (lf 105565330604086) (lf 1826911) (lf 1826911)) (node (lf 1720444884563640382) (lf 8560181039900245147660) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 13221666949) (lf 3424565) (lf 8560117993903508357140) (lf 13221666949)) (node (lf 128105521160357) (lf 16107724912) (lf 128105521160357) (lf 128105521160357)) (node (lf 8486466154191170060422) (lf 9371900844932887904296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 131954818023496) (lf 16577781959) (lf 16577781959))) (node (node (lf 5167751181) (lf 3408241) (lf 127554355527716) (lf 5167751181)) (node (lf 7717953587) (lf 6641611572038928285712) (lf 7717953587) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 8265105209906579554348) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826438291503) (lf 1144050660901109872) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136283269) (lf 954852741804097566) (lf 130855037943876) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 92369580261406) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839052823) (lf 1117024660661076014) (lf 5839052823) (lf 5839052823)) (node (lf 16443547829) (lf 129751499767816) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 954862082686738484) (lf 130855843250256) (lf 1351717)) (node (lf 4228309023) (lf 1117004868377739294) (lf 4228309023) (lf 4228309023)) (node (lf 15101321425) (lf 1117004869988352054) (lf 15101321425) (lf 15101321425)) (node (lf 3293443) (lf 9076473702282449567758) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11208302727) (lf 3473729) (lf 9076536757075279380502) (lf 11208302727)) (node (lf 15772000427) (lf 1008923977362178134) (lf 15772000427) (lf 15772000427)) (node (lf 7047094345) (lf 7084360466799689891884) (lf 7047094345) (lf 7047094345)) (node (lf 128108608430249) (lf 131955086458956) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603766799) (lf 3408255) (lf 9002902910864219226148) (lf 25840603766799)) (node (lf 64325255864341) (lf 9371756716550672252944) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716465226405969936) (lf 9371756733043346669614) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1974385) (lf 8707529810309797806088) (lf 1974385) (lf 1974385))) (node (node (lf 12282159239) (lf 819747502097350696) (lf 1704016) (lf 12282159239)) (node (lf 12953526455) (lf 7084333437505344225310) (lf 12953526455) (lf 12953526455)) (node (lf 6510272597) (lf 7822320306140008218676) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421719) (lf 7305586270103599759372) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413499013) (lf 1008906383028650038) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 8855446048566051340318) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 1117024661197946934) (lf 1990887) (lf 1990887)) (node (lf 3244303) (lf 107761669537806) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1138823) (lf 3359007) (lf 9076870019049658892302) (lf 1138823)) (node (lf 100617059360903) (lf 1144019866924638272) (lf 100617059360903) (lf 100617059360903)) (node (lf 55531042021381) (lf 1116991674909098024) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906709733) (lf 123158187999296) (lf 15906709733) (lf 15906709733))) (node (node (lf 11342520455) (lf 3211609) (lf 8560117995003019984918) (lf 11342520455)) (node (lf 1062944631225090188) (lf 7526983229984559317008) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12175328511995280900106) (lf 8265006130714777223212) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 15906726059) (lf 16644735060) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225023080250851336) (lf 954852740864573456) (lf 9002839861568947552294) (lf 1225023080250851336)) (node (lf 9002857885867424759972) (lf 8265042144118633463824) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14295916691) (lf 7822320302841473335342) (lf 14295916691) (lf 14295916691)) (node (lf 7986913395) (lf 108860778528776) (lf 7986913395) (lf 7986913395))) (node (node (lf 156136825651220) (lf 11544059948) (lf 9076689898154307928120) (lf 156136825651220)) (node (lf 417835) (lf 7379517371482252951582) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 9371900851529957670964) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933496) (lf 114358605185036) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2483134469) (lf 3457321) (lf 7305658332095684329492) (lf 2483134469)) (node (lf 31338833158153) (lf 1008918479804039244) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670170696942895236) (lf 112161460944936) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 1117024661869035584) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 3195235) (lf 6789149506826970382372) (lf 13624270987)) (node (lf 131404458746023) (lf 1116985076228620304) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724082829) (lf 9371864818334892130348) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177901) (lf 1117024663211212884) (lf 16175177901) (lf 16175177901))) (node (node (lf 3556941843) (lf 810734798842003486) (lf 108863999754296) (lf 3556941843)) (node (lf 101717107957927) (lf 1117009265484791824) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 7896161322331974303790) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905641320661) (lf 107761266884616) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1581201) (lf 954858789453594670) (lf 134153572876356) (lf 1581201)) (node (lf 12953559221) (lf 9371810767442782191646) (lf 12953559221) (lf 12953559221)) (node (lf 8523604055) (lf 1116998272918487094) (lf 8523604055) (lf 8523604055)) (node (lf 140204243271902) (lf 9076734909961325903884) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1006706695) (lf 3211577) (lf 8560181044298291658772) (lf 1006706695)) (node (lf 1044936279962468516) (lf 2031811) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 57729259987013) (lf 9371954888128416448552) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731139051561) (lf 8265096218100487585864) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 95117487743109) (lf 3277173) (lf 7305739405685070168100) (lf 95117487743109)) (node (lf 16308936883) (lf 7527055287578597376016) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 1117015864433705004) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140203907735787) (lf 7231754255613330292744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 47830836371475) (lf 963857187447791646) (lf 114362497499206) (lf 47830836371475)) (node (lf 1515577) (lf 6420241643651337650206) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 7822239241346715402292) (lf 135804116164807) (lf 135804116164807)) (node (lf 69826975260727) (lf 6051171644292049518604) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 55528894341157) (lf 136351522775092) (lf 135255500439656) (lf 55528894341157)) (node (lf 8523341855) (lf 123155906297886) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 123157516910646) (lf 942181) (lf 942181)) (node (lf 3416479) (lf 7231862345302922264590) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 7231871356900223533078) (lf 13355835527)) (node (lf 1417261) (lf 136353803845699) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 7822230229749414133804) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835899593) (lf 8855392030659290234956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 96216999387275) (lf 734173610343907344) (lf 9003056033251550101540) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 100065222246416) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353741) (lf 7822239238048180518958) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 8559964864919107715080) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118208171532435) (lf 11275624488) (lf 1900648) (lf 118208171532435)) (node (lf 16711622839) (lf 7822203200455068467230) (lf 16711622839) (lf 16711622839)) (node (lf 1549291054145634376) (lf 9371846808334429126708) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 140204310323383) (lf 6125057699778824273932) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6641602578041397330052) (lf 900827140743299136) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 175926223028284) (lf 9372026940224896368670) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 109964048269376) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 129751902421006) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 155653) (lf 3162391) (lf 7231952417295469838350) (lf 155653)) (node (lf 1368103) (lf 12885450816) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 94569274638376) (lf 106115624304824) (lf 106115624304824)) (node (lf 8929278100447367282850) (lf 1117002671636152384) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1122313) (lf 3293511) (lf 107762206408726) (lf 1122313)) (node (lf 11068532865973856059428) (lf 136354475016227) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 7084369473998944649260) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789159081) (lf 1117010369022967884) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 711647915559436422) (lf 878297594512916496) (lf 108862791794726) (lf 711647915559436422)) (node (lf 99517816152213) (lf 7379562399781945344016) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353681) (lf 9371765740242601426990) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107241) (lf 6789140484234552836104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659209) (lf 963877533915988008) (lf 1949806) (lf 10134659209)) (node (lf 136901614280873) (lf 9371729702649489375262) (lf 136901614280873) (lf 136901614280873)) (node (lf 778333) (lf 1117004869854134324) (lf 778333) (lf 778333)) (node (lf 9372063017957968232630) (lf 8707601870102859120652) (lf 9372063017957968232630) (lf 9372063017957968232630)))) (node (node (node (lf 1335435) (lf 3522847) (lf 7305586274501646270484) (lf 1335435)) (node (lf 8486322024707362447522) (lf 13423370312) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 7379562412976084877352) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 8265096213702441074752) (lf 15906676933) (lf 15906676933))) (node (node (lf 11342585993) (lf 3391835) (lf 8560172038198548529174) (lf 11342585993)) (node (lf 61026049810447) (lf 9371657637358869921808) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 109962706092076) (lf 1679437) (lf 1679437)) (node (lf 62129722466349) (lf 139652339056726) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026940557) (lf 1080971122617221136) (lf 8560181054193896308774) (lf 14026940557)) (node (lf 1499191) (lf 8265060158517142978576) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 7896125293534955274286) (lf 1744981) (lf 1744981)) (node (lf 16577880275) (lf 134149546344456) (lf 16577880275) (lf 16577880275))) (node (node (lf 1288081172555022350) (lf 1080971124496269356) (lf 127555697705016) (lf 1288081172555022350)) (node (lf 1564851) (lf 8855256897381701435422) (lf 1564851) (lf 1564851)) (node (lf 761933) (lf 1117015864970575924) (lf 761933) (lf 761933)) (node (lf 16376496348) (lf 7231952416195958210572) (lf 16376496348) (lf 16376496348)))) (node (node (node (lf 9463472261) (lf 3522861) (lf 108861583835156) (lf 9463472261)) (node (lf 10920940896786378440740) (lf 14228414548) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 98531217821732469624815622) (lf 131952670539816) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 7896125307828606435400) (lf 16040927463) (lf 16040927463))) (node (node (lf 5167489035) (lf 3260777) (lf 9002758795676143108132) (lf 5167489035)) (node (lf 1071952929991475342) (lf 7084324422609508073488) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306155323589) (lf 16644407340) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906480301) (lf 9371954913417183887446) (lf 15906480301) (lf 15906480301))) (node (node (lf 10182981059645083369476) (lf 900809546275553310) (lf 134152767569976) (lf 10182981059645083369476)) (node (lf 135801968418983) (lf 9372026932528314974224) (lf 135801968418983) (lf 135801968418983)) (node (lf 1098995421161226388) (lf 8265105211006091182126) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114405) (lf 8707800026287440527368) (lf 16712114405) (lf 16712114405))) (node (node (lf 319523) (lf 1144009973803499566) (lf 9003056051943247773766) (lf 319523)) (node (lf 1548461) (lf 8855337962174994251806) (lf 1548461) (lf 1548461)) (node (lf 15101321375) (lf 8265042165009354391606) (lf 15101321375) (lf 15101321375)) (node (lf 3162371) (lf 6051198666989325418510) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 6125057705276382412822) (lf 2617368583)) (node (lf 1400875) (lf 1080980466318344227) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 7527055302971760164908) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 1117010368754532424) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 918813498284261508) (lf 3342711) (lf 7305793448880598712356) (lf 918813498284261508)) (node (lf 1482805) (lf 6715425569931664982032) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 6715425586424339398702) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485231) (lf 78074452492296) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10256777044238822162438) (lf 136352529367070) (lf 135253218738246) (lf 10256777044238822162438)) (node (lf 1405154423445291048) (lf 7822194193255813709854) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 135804653068439) (lf 7822284277342989189172) (lf 135804653068439) (lf 135804653068439)) (node (lf 136905775538359) (lf 81373255860236) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414891845003001860) (lf 12214362166) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819292335) (lf 8855392005370522796062) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 8855392018564662329398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 91268994875406) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3326231) (lf 107761669537806) (lf 155659)) (node (lf 88859811120682653817520134) (lf 954870336271843392) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 680003) (lf 7822203205952626606120) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 7896125303430559924288) (lf 7047258181) (lf 7047258181))) (node (node (lf 9740061023700435124228) (lf 3391821) (lf 129752439291926) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 139654621061246) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 8264961094718503436332) (lf 128107132035209) (lf 128107132035209)) (node (lf 8855486620552901755048) (lf 9371954907919625748556) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 783713206178758790) (lf 864780748316999696) (lf 130853024677926) (lf 783713206178758790)) (node (lf 101716973625493) (lf 8855301925681393827856) (lf 101716973625493) (lf 101716973625493)) (node (lf 1080987069898653840) (lf 7822284274044454305838) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1085498367919587536) (lf 91268592222216) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416376969) (lf 878297596391964716) (lf 7674728341350577111096) (lf 12416376969)) (node (lf 16711688377) (lf 98966650126366) (lf 16711688377) (lf 16711688377)) (node (lf 1810643) (lf 123157382692916) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 91268860657676) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 7158066364012550996100) (lf 3309861) (lf 6789140490831622602772) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144024264971190339) (lf 1384489) (lf 1384489)) (node (lf 125907571875973) (lf 1116998271978962984) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 8265105220901695832128) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 8560181045397803286550) (lf 7379454313395251101828)) (node (lf 11142328842320922066958) (lf 6715371526736136437776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 59928820162573) (lf 1117002670293975084) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 16644964464) (lf 15906726093) (lf 15906726093))) (node (node (lf 12013707411) (lf 1143993478645571600) (lf 114360350015526) (lf 12013707411)) (node (lf 65424767508519) (lf 116557896908816) (lf 65424767508519) (lf 65424767508519)) (node (lf 5704818709) (lf 9371864819434403758126) (lf 5704818709) (lf 5704818709)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157))) (node (node (lf 14966579351) (lf 810743601377476654) (lf 9076689904751377694788) (lf 14966579351)) (node (lf 1548349) (lf 7527136360068471586846) (lf 1548349) (lf 1548349)) (node (lf 14832804045) (lf 1144050656874577972) (lf 14832804045) (lf 14832804045)) (node (lf 134156258083004) (lf 7305793435686459179020) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 11074117765) (lf 3506479) (lf 1212436) (lf 11074117765)) (node (lf 128104447402149) (lf 15033172035) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575462789314) (lf 8265096200508301541416) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 116561655005256) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217707533) (lf 3285391) (lf 107763145932836) (lf 42334217707533)) (node (lf 1466419) (lf 8855211853688846254096) (lf 1466419) (lf 1466419)) (node (lf 121509793800333) (lf 8855392013067104190508) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574823) (lf 1117024664016519264) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12147925125) (lf 10940039198) (lf 114362363281476) (lf 12147925125)) (node (lf 135801968320663) (lf 7084306415907579953182) (lf 135801968320663) (lf 135801968320663)) (node (lf 7986667603) (lf 8855446057362144362542) (lf 7986667603) (lf 7986667603)) (node (lf 136905641205941) (lf 9076842994153359736840) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1368227) (lf 918833285130903604) (lf 134153707094086) (lf 1368227)) (node (lf 4362592287) (lf 7896125284738862252062) (lf 4362592287) (lf 4362592287)) (node (lf 1144037465621446814) (lf 7896125297933001785398) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3227907) (lf 6051207674188580175886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3375425) (lf 7305649325995941199894) (lf 4765048839)) (node (lf 90068884478223274941366282) (lf 136353670520916) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047028805) (lf 8264925065921484406828) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404841) (lf 116561923440716) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3416479) (lf 107763145932836) (lf 1171471)) (node (lf 64324987412517) (lf 7822230214356251344912) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750363153) (lf 7822230230848925761582) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144046262788374702) (lf 81372987424776) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 10671546503) (lf 783718705078321192) (lf 130855843250256) (lf 10671546503)) (node (lf 12416639157) (lf 1116987276191432734) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951382) (lf 9371810779537410097204) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905775440087) (lf 81373255860236) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 125905692598437) (lf 954870335600754742) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 8855401012569777553438) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163)) (node (lf 3326217) (lf 8560036925811680657422) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204357) (lf 3473693) (lf 9076689875064563744782) (lf 1204357)) (node (lf 127005338443943) (lf 1080969474624847936) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728707) (lf 7379508369780556333096) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 9371864829330008408128) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205152083120300038) (lf 3211601) (lf 1228822) (lf 9740205152083120300038)) (node (lf 130303739076749) (lf 6420178585559972954128) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747592) (lf 105564659515436) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449976939) (lf 117661971955796) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 10939924496) (lf 7305739406784581795878) (lf 44531361898505)) (node (lf 134702859460757) (lf 109960827043856) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 9371810776238875213870) (lf 5839167571) (lf 5839167571)) (node (lf 132507124957392) (lf 91268592222216) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 101165137297544) (lf 864785697394393132) (lf 7674737348549831868472) (lf 101165137297544)) (node (lf 499763) (lf 1116991674238009374) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 8265096207105371308084) (lf 1728715) (lf 1728715)) (node (lf 136905708437736) (lf 101164465455116) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 2483101701) (lf 3260711) (lf 8707601874500905631764) (lf 2483101701)) (node (lf 31338833174537) (lf 13691805772) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172896167502018) (lf 7896107275837910876200) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047274567) (lf 8855446067257749012544) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3514795) (lf 9003056025554968707094) (lf 9597722763)) (node (lf 131403384971431) (lf 92368640737296) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 8265060173910305767468) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057823949) (lf 8855446078252865290324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161436819) (lf 774708756708950046) (lf 127554489745446) (lf 14161436819)) (node (lf 65424633159703) (lf 16644177936) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319301) (lf 131953073193006) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 7674728314962298044424) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1302673) (lf 918829992434565166) (lf 114362363281476) (lf 1302673)) (node (lf 4094074925) (lf 8265006123018195828766) (lf 4094074925) (lf 4094074925)) (node (lf 6510338135) (lf 7822284278442500816950) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884563509310) (lf 9076689873965052117004) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 7305793440084505690132) (lf 13221798021)) (node (lf 128104447385737) (lf 2031651) (lf 128104447385737) (lf 128104447385737)) (node (lf 1035945575395639430) (lf 8855401018067335692328) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 16644636744) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 3457393) (lf 129753378816036) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 6715398548333900709904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 8855401020266358947884) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503584177088541573222) (lf 5460866824533992112136) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 954862087049461892) (lf 954849988058832926) (lf 134153572876356) (lf 954862087049461892)) (node (lf 9076626847213796245654) (lf 8264898036627138740254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7986667543) (lf 9372026949020989390894) (lf 7986667543) (lf 7986667543)) (node (lf 16443416757) (lf 130851011411976) (lf 16443416757) (lf 16443416757))) (node (node (lf 29140078370853) (lf 963869282075697204) (lf 134154378182736) (lf 29140078370853)) (node (lf 8523341879) (lf 9371864810638310735902) (lf 8523341879) (lf 8523341879)) (node (lf 15101305041) (lf 9371864823832450269238) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 6125057700878335901710) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355786375) (lf 3506497) (lf 90170020102166) (lf 13355786375)) (node (lf 11745452171) (lf 1080981565829988419) (lf 11745452171) (lf 11745452171)) (node (lf 5436416009) (lf 7379508371979579588652) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803301) (lf 16644669516) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 25840603750411) (lf 3441023) (lf 9076689887159191650340) (lf 25840603750411)) (node (lf 33538661720085) (lf 7084369458605781860368) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556937) (lf 7084369475098456277038) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946281) (lf 81372987424776) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14429642887) (lf 864783498371137576) (lf 129757942218856) (lf 14429642887)) (node (lf 136902151184567) (lf 7379481342685233922078) (lf 136902151184567) (lf 136902151184567)) (node (lf 5839167561) (lf 8265042163909842763828) (lf 5839167561) (lf 5839167561)) (node (lf 140204310421687) (lf 7674521151578461880332) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 136351656099875) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1117015863494180894) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892547) (lf 9372026953419035902006) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 108861181181966) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1204359) (lf 3408159) (lf 6051207677487115059220) (lf 1204359)) (node (lf 127005875364007) (lf 918844280247222307) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 7379517376979811090472) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443580645) (lf 131954281152576) (lf 16443580645) (lf 16443580645))) (node (node (lf 13490004103) (lf 3277145) (lf 9076626829067826954262) (lf 13490004103)) (node (lf 1062952877763674252) (lf 86871082516496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 8855301941074556616748) (lf 15772262603) (lf 15772262603)) (node (lf 16040943819) (lf 139652204838996) (lf 16040943819) (lf 16040943819))) (node (node (lf 1225023080250834952) (lf 954842291477438480) (lf 101166210285606) (lf 1225023080250834952)) (node (lf 9002857885867424759956) (lf 8855337954478412857360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309215443) (lf 7896107279136445759534) (lf 16309215443) (lf 16309215443)) (node (lf 7986896947) (lf 114358336749576) (lf 7986896947) (lf 7986896947))) (node (node (lf 156136825651212) (lf 13087637548) (lf 108863999754296) (lf 156136825651212)) (node (lf 1414164371881738282) (lf 100066161770526) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 6510321741) (lf 8265105214304626065460) (lf 6510321741) (lf 6510321741)) (node (lf 136905708339384) (lf 127552744914956) (lf 136905708339384) (lf 136905708339384)))) (node (node (node (lf 4630618117) (lf 3309867) (lf 7674593213570546450452) (lf 4630618117)) (node (lf 57728185999397) (lf 1080976071694614604) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 7822338313941447966760) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 9372026958916594040896) (lf 7449927719) (lf 7449927719))) (node (node (lf 909820592747806859) (lf 3309923) (lf 7231871364596804927524) (lf 909820592747806859)) (node (lf 131403384938639) (lf 9371702673355143708688) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 116559775957036) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 9372026969911710318676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5704425491) (lf 819744752982736926) (lf 114361557975096) (lf 5704425491)) (node (lf 135802102669491) (lf 9371900831738748370960) (lf 135802102669491) (lf 135802102669491)) (node (lf 134704470204565) (lf 8265096203806836424750) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641320629) (lf 7674737322161552801800) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1843345) (lf 963865983540641827) (lf 135253084520516) (lf 1843345)) (node (lf 12953559213) (lf 7527172388865490616350) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 9371810780636921724982) (lf 6376054815) (lf 6376054815)) (node (lf 140204243271870) (lf 114358605185036) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1543577607) (lf 3277113) (lf 108861583835156) (lf 1543577607)) (node (lf 1044928033423917192) (lf 17046683715) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 40136939708425) (lf 1117024660258422824) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 8855392028460266979400) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 112709673787525) (lf 3309941) (lf 8560118002699601379364) (lf 112709673787525)) (node (lf 12282388627) (lf 95667175669776) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 9371954890327439704108) (lf 1712209) (lf 1712209)) (node (lf 132507192090799) (lf 7305541231908302716936) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650327047) (lf 963877533244899358) (lf 127556637229126) (lf 30238650327047)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 118211661586583) (lf 8264961099116549947444) (lf 118211661586583) (lf 118211661586583)) (node (lf 69826975031351) (lf 78074720927756) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 55528357404677) (lf 1144013272338382900) (lf 134156257230956) (lf 55528357404677)) (node (lf 12953575607) (lf 131951999451166) (lf 12953575607) (lf 12953575607)) (node (lf 827427) (lf 131953610063926) (lf 827427) (lf 827427)) (node (lf 3482023) (lf 7305649321597894688782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 7305658333195195957270) (lf 11208417415)) (node (lf 24741897609229) (lf 136353804738646) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 8264952087519248678956) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899561) (lf 1117009269511323724) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 96216999387271) (lf 878288798419763216) (lf 9076843009546522525732) (lf 96216999387271)) (node (lf 93091568025198314593337364) (lf 7822239221555506102288) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178579089) (lf 7896026214343152943150) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510992464) (lf 8707538817509052563464) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 100615985488007) (lf 11274838056) (lf 130857722298476) (lf 100615985488007)) (node (lf 106115288703145) (lf 7895990176750040891422) (lf 106115288703145) (lf 106115288703145)) (node (lf 189122443133012) (lf 112162266251316) (lf 189122443133012) (lf 189122443133012)) (node (lf 140204310192311) (lf 90169349013516) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113757855906) (lf 918839882200670272) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028280) (lf 1144050655398182942) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 7822320312737077985344) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 130851414065166) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 155655) (lf 3211543) (lf 7674674275065304383502) (lf 155655)) (node (lf 30239724216359) (lf 13087801408) (lf 30239724216359) (lf 30239724216359)) (node (lf 565315) (lf 8264916056523206393896) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 9371846814931498893376) (lf 1876069) (lf 1876069))) (node (node (lf 22541129293831) (lf 3195211) (lf 108861718052886) (lf 22541129293831)) (node (lf 11068532857727317475340) (lf 136354475565152) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128107132035269) (lf 100067101294636) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835670185) (lf 9371909871923351961676) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 783705509597364358) (lf 810737552788455440) (lf 114360350015526) (lf 783705509597364358)) (node (lf 134702322573477) (lf 7527136352371890192400) (lf 134702322573477) (lf 134702322573477)) (node (lf 1080987069898653896) (lf 7379562416274619760686) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507192107217) (lf 8560027915313891016712) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416376981) (lf 1008898686447255592) (lf 1998964) (lf 12416376981)) (node (lf 16711622837) (lf 7084360459103108497438) (lf 16711622837) (lf 16711622837)) (node (lf 778315) (lf 9371864822732938641460) (lf 778315) (lf 778315)) (node (lf 9150697582724241866934) (lf 9002749775282748817420) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 1597579) (lf 3178789) (lf 8559964871516177481748) (lf 1597579)) (node (lf 8486285992611741450374) (lf 954873077803057187) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 105564391079976) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 8855392024062220468288) (lf 15906676901) (lf 15906676901))) (node (node (lf 13490069641) (lf 3490139) (lf 9076680872263355498518) (lf 13490069641)) (node (lf 61026049777679) (lf 6346436645261274316816) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 7822320301741961707564) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177963) (lf 131956428636256) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940553) (lf 136350381768720) (lf 9002902911963730853926) (lf 14026940553)) (node (lf 31339772796967) (lf 8855355968876922372112) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852433491) (lf 8265060175009817395246) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 135249057988616) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470870) (lf 136350985904172) (lf 7674737355146901635140) (lf 1288081174635470870)) (node (lf 1564843) (lf 1116992773749653534) (lf 1564843) (lf 1564843)) (node (lf 15101305045) (lf 9371954894725486215220) (lf 15101305045) (lf 15101305045)) (node (lf 16376496316) (lf 7674674273965792755724) (lf 16376496316) (lf 16376496316)))) (node (node (node (lf 11074084997) (lf 3359023) (lf 114359142055956) (lf 11074084997)) (node (lf 10920940896786378440712) (lf 14227767363) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023060679) (lf 16644374568) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 8855355999663247949896) (lf 16577798375) (lf 16577798375))) (node (node (lf 1140957189) (lf 3309929) (lf 9076545771971115532324) (lf 1140957189)) (node (lf 1071961176664260750) (lf 7379472327789397770256) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912724033677) (lf 139649520484396) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855504637150434525356) (lf 1117024663345430614) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12147925139) (lf 900806791725080606) (lf 135252279214136) (lf 12147925139)) (node (lf 135801968418967) (lf 1144050654458658832) (lf 135801968418967) (lf 135801968418967)) (node (lf 9003002017000365523092) (lf 8855401021365870575662) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 9076734907762302648328) (lf 16712114389) (lf 16712114389))) (node (node (lf 352291) (lf 1144021519413788718) (lf 127556637229126) (lf 352291)) (node (lf 1564735) (lf 9371846796239801221150) (lf 1564735) (lf 1564735)) (node (lf 17114587351) (lf 1117002670965063734) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 6124985643284297842702) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3506491) (lf 90170020102166) (lf 4764852231)) (node (lf 3154485291) (lf 1080980466318344259) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 95669054717996) (lf 5436416069) (lf 5436416069)) (node (lf 13282160193960214593576) (lf 9371909869724328706120) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 918828891648401546) (lf 3449251) (lf 8560172045895129923620) (lf 918828891648401546)) (node (lf 31339638579237) (lf 7379508356586416799760) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395921) (lf 7379508373079091216430) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452463) (lf 6789041405042750504968) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671546515) (lf 1144021518340046878) (lf 1622086) (lf 10671546515)) (node (lf 1405158271937331240) (lf 7895981169550786134046) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 135804116066455) (lf 8265006135112823734324) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204444672231) (lf 6789068428839538032652) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 88255274414894044026257412) (lf 13087719478) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 1117009266424315934) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 1117009268034928694) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 7231871352502177021966) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 7674737325460087685134) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 963875884313002048) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1614019) (lf 8264925063722461151272) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8265060184905422045248) (lf 7047258149) (lf 7047258149))) (node (node (lf 9740205138888510980100) (lf 3457357) (lf 130851950936086) (lf 9740205138888510980100)) (node (lf 130303739125925) (lf 139654621323390) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747652) (lf 9371765739143089799212) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9150634525732254580904) (lf 1117024662674341964) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1187857) (lf 878307490117713936) (lf 135251071254566) (lf 1187857)) (node (lf 134702591025317) (lf 1116998270368350224) (lf 134702591025317) (lf 134702591025317)) (node (lf 1080987069898621072) (lf 7896071250339426730030) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507124990184) (lf 6789149491433807593480) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1220745) (lf 810742501865848876) (lf 8781532985775163473976) (lf 1220745)) (node (lf 16711622825) (lf 7822230222052832739358) (lf 16711622825) (lf 16711622825)) (node (lf 1810635) (lf 131953475846196) (lf 1810635) (lf 1810635)) (node (lf 136905775554745) (lf 7231871351402665394188) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 1089541) (lf 3326245) (lf 7231862348601457147924) (lf 1089541)) (node (lf 31338833174565) (lf 13690830883) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377247941) (lf 7527172394363048755240) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 8855401031261475225664) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1138699) (lf 3408225) (lf 9002902903167637831702) (lf 1138699)) (node (lf 11142328850567594852366) (lf 7084306408210998558736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59929625468997) (lf 112161729380396) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726061) (lf 139654083887216) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 1144021517400522768) (lf 8707908129171172032550) (lf 14161191059)) (node (lf 65424767508503) (lf 117657408552976) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852433429) (lf 116559910174766) (lf 7852433429) (lf 7852433429)) (node (lf 1675403390463279188) (lf 9076626821371245559816) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 12819095695) (lf 810743594935025710) (lf 108864805060676) (lf 12819095695)) (node (lf 4362575925) (lf 105563719991326) (lf 4362575925) (lf 4362575925)) (node (lf 1810645) (lf 7379562420672666271798) (lf 1810645) (lf 1810645)) (node (lf 2089087) (lf 8560172032700990390284) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13221601413) (lf 3277107) (lf 7231952420594004721684) (lf 13221601413)) (node (lf 128104447402121) (lf 15033983072) (lf 128104447402121) (lf 128104447402121)) (node (lf 963880284776317062) (lf 8855392010868080934952) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 117661166649416) (lf 16040911047) (lf 16040911047))) (node (node (lf 3020005381) (lf 3342703) (lf 108862657576996) (lf 3020005381)) (node (lf 3691421747) (lf 1116987275251908624) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 1117009267363840044) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826572574767) (lf 9372026976508780085344) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295408773) (lf 10603749406) (lf 127556503011396) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7379454321087469649950) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5839151127) (lf 1117015864567922734) (lf 5839151127) (lf 5839151127)) (node (lf 136905641074869) (lf 127552476479496) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1400995) (lf 12080021539) (lf 135253218738246) (lf 1400995)) (node (lf 8523358271) (lf 8265060166213724373022) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 8265060179407863906358) (lf 1843297) (lf 1843297)) (node (lf 3260675) (lf 82472901722126) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3408193) (lf 8560027923010472411158) (lf 9597689991)) (node (lf 11745468587) (lf 1144030864524427348) (lf 11745468587) (lf 11745468587)) (node (lf 4899512329) (lf 8855220876281263800364) (lf 4899512329) (lf 4899512329)) (node (lf 136904835915977) (lf 117661435084876) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 17043571204107) (lf 3359103) (lf 8560181053094384680996) (lf 17043571204107)) (node (lf 31339638464533) (lf 8855247882485865283600) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 8264952088618760306734) (lf 62127843385361) (lf 62127843385361)) (node (lf 1144046262788341934) (lf 7231790284410349322248) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12282224791) (lf 878297596123529256) (lf 134154378182736) (lf 12282224791)) (node (lf 136901614297269) (lf 9371720695450234617886) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 7527172400960118521908) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775440055) (lf 82472767504396) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 99517145063557) (lf 963870381587324982) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 1117010365935960094) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 1117015865104793654) (lf 1876131) (lf 1876131)) (node (lf 3162383) (lf 8781397854696597929998) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335429) (lf 3490077) (lf 9076734911060837531662) (lf 1335429)) (node (lf 100616656707719) (lf 136352328081472) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 7822230227550390878248) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 116561118134336) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205152083120300036) (lf 3539285) (lf 7231952421693516349462) (lf 9740205152083120300036)) (node (lf 846771849111306380) (lf 7084261372214724771856) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249731208) (lf 7822284272944942678060) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16040960235) (lf 123159530176596) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 9664225296) (lf 7674674288259443916838) (lf 44531361882121)) (node (lf 134702322458773) (lf 7822320286348798918672) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430150867) (lf 7527172397661583638574) (lf 14430150867) (lf 14430150867)) (node (lf 132506990739664) (lf 101164197019656) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 156134677839884) (lf 900827139401121836) (lf 8560181064089500958776) (lf 156134677839884)) (node (lf 499755) (lf 9371756724247253647390) (lf 499755) (lf 499755)) (node (lf 122060556353738) (lf 8855392017465150701620) (lf 122060556353738) (lf 122060556353738)) (node (lf 1121531563521933496) (lf 107761535320076) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630585349) (lf 3309863) (lf 91269397528596) (lf 4630585349)) (node (lf 57728185999399) (lf 954875276826345539) (lf 57728185999399) (lf 57728185999399)) (node (lf 7822338331541218279556) (lf 8855337967672552390696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 1117015865775882304) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624254603) (lf 3539297) (lf 9076897045045469675542) (lf 13624254603)) (node (lf 131403384971407) (lf 7822176171160722800656) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912724082885) (lf 8855355984270085161004) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057823917) (lf 1117015867118059604) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 945853788350218387) (lf 783715955963707422) (lf 134151559610406) (lf 945853788350218387)) (node (lf 93696104730989123407855654) (lf 139647641436176) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 16644423726) (lf 117112149942421) (lf 117112149942421)) (node (lf 1675403389523623988) (lf 8707745983091911983112) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 1581215) (lf 11677491246) (lf 127556503011396) (lf 1581215)) (node (lf 499765) (lf 8855301933377975222302) (lf 499765) (lf 499765)) (node (lf 8523620447) (lf 8265006136212335362102) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884026638398) (lf 8560226075896518934540) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 8560172037099036901396) (lf 7231862348606289805445)) (node (lf 128105521160329) (lf 2031779) (lf 128105521160329) (lf 128105521160329)) (node (lf 1646665) (lf 8855446054063609479208) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 139651399532616) (lf 15503777959) (lf 15503777959))) (node (node (lf 112709673787531) (lf 3482023) (lf 1343524) (lf 112709673787531)) (node (lf 12282405043) (lf 7084333429808762830864) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 9371909854331165917228) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110621361578709332567834670) (lf 76974940848136) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 954870333990141982) (lf 135253084520516) (lf 1237015)) (node (lf 9076653869361651826838) (lf 1116985077168144414) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426781003799) (lf 1144050656471924782) (lf 65426781003799) (lf 65426781003799)) (node (lf 9150688575524852891828) (lf 134149546344456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 55528894308389) (lf 963877534721294388) (lf 135253889826896) (lf 55528894308389)) (node (lf 4228243487) (lf 116558836432926) (lf 4228243487) (lf 4228243487)) (node (lf 123709958095056) (lf 116560447045686) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326211) (lf 90169483231246) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 91269531746326) (lf 10134610055)) (node (lf 15772016811) (lf 1080981571400237142) (lf 15772016811) (lf 15772016811)) (node (lf 57729796874249) (lf 7527082324569524437036) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789388489) (lf 139651667968076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 25840603750407) (lf 3506559) (lf 108862657576996) (lf 25840603750407)) (node (lf 64324987297813) (lf 7379517363785671557136) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178579145) (lf 7527091332868290822190) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946257) (lf 82472499068936) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14429905047) (lf 918826693899681832) (lf 130857453863016) (lf 14429905047)) (node (lf 12416639145) (lf 7527055295275178770462) (lf 12416639145) (lf 12416639145)) (node (lf 6510272585) (lf 8855337974269622157364) (lf 6510272585) (lf 6510272585)) (node (lf 135805995245751) (lf 8559964867118130970636) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692565637) (lf 136351656992822) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702584) (lf 9371954882630858309662) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 1144050657008795702) (lf 1892515) (lf 1892515)) (node (lf 3375377) (lf 114358739402766) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1335431) (lf 3440927) (lf 6124994653782087483412) (lf 1335431)) (node (lf 127005338427527) (lf 918844288233209928) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681079912863791333380) (lf 100066832859176) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 16644571200) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731907717) (lf 3293529) (lf 101165136543766) (lf 9731907717)) (node (lf 8707709974640019669132) (lf 7822131135164449013776) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 1116998272247398444) (lf 13758980235) (lf 13758980235)) (node (lf 16040943787) (lf 123159664394326) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731956877) (lf 954870333050617872) (lf 8560172046994641551398) (lf 9731956877)) (node (lf 9002839869819446395028) (lf 1117002668414926864) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134419) (lf 9371846805035894243374) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 1279072875734794252) (lf 954857689941966892) (lf 8560226100085774745656) (lf 1279072875734794252)) (node (lf 1564861) (lf 7822239229252087496734) (lf 1564861) (lf 1564861)) (node (lf 794717) (lf 8855401024664405458996) (lf 794717) (lf 794717)) (node (lf 136905574121656) (lf 129751768203276) (lf 136905574121656) (lf 136905574121656)))) (node (node (node (lf 2483200005) (lf 3375405) (lf 8560036929110215540756) (lf 2483200005)) (node (lf 57727112224777) (lf 136353133387852) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 8265060171711282511912) (lf 1630279) (lf 1630279)) (node (lf 7986798663) (lf 1144050657679884352) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 3539301) (lf 7305658340891777351716) (lf 1155085)) (node (lf 131404458745999) (lf 6420241635954756255760) (lf 131404458745999) (lf 131404458745999)) (node (lf 112713566560397) (lf 117659287601196) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676941) (lf 1144050659022061652) (lf 15906676941) (lf 15906676941))) (node (node (lf 3556941829) (lf 819741998096760862) (lf 127555697705016) (lf 3556941829)) (node (lf 135802505339063) (lf 1117010364996435984) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098999269653364932) (lf 8855392014166615818286) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443662549) (lf 8560181037701221892104) (lf 16443662549) (lf 16443662549))) (node (node (lf 1843393) (lf 1008901980485435427) (lf 8560226107782356140102) (lf 1843393)) (node (lf 1581245) (lf 109961766567966) (lf 1581245) (lf 1581245)) (node (lf 8523603999) (lf 7527172402059630149686) (lf 8523603999) (lf 8523603999)) (node (lf 140204243140798) (lf 127552744914956) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 2617319431) (lf 3359035) (lf 114359142055956) (lf 2617319431)) (node (lf 8560118005452542083208) (lf 17047249022) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 5436416071) (lf 1144050656069271592) (lf 5436416071) (lf 5436416071)) (node (lf 13282160193960349040680) (lf 1117009269242888264) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112711552868493) (lf 3211639) (lf 9002839860469435924516) (lf 112711552868493)) (node (lf 16308953267) (lf 7822203192758487072784) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395977) (lf 1117024660526858284) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203907735783) (lf 7674476113383164837896) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447049751) (lf 1008895937332641822) (lf 129755660517446) (lf 47832447049751)) (node (lf 31339772813353) (lf 7379472335485979164702) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804116164759) (lf 7379562419573154644020) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798700558169410289718) (lf 6789041407241773760524) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 88253503491431971867082756) (lf 864791194952532022) (lf 135255903092846) (lf 88253503491431971867082756)) (node (lf 12953575599) (lf 16644292638) (lf 12953575599) (lf 12953575599)) (node (lf 942183) (lf 16644489270) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 8560027918612425900046) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 3293509) (lf 7674593214670058078230) (lf 13355901063)) (node (lf 59926403964965) (lf 1144031961552699459) (lf 59926403964965) (lf 59926403964965)) (node (lf 110514274869385) (lf 8855247897879028072492) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108474212521) (lf 9371900864724097204300) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 96217938911371) (lf 878294295977984016) (lf 127554355527716) (lf 96217938911371)) (node (lf 93091568025196665124454420) (lf 8855256889685120040976) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353737) (lf 8264961095818015064110) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657386792662171728) (lf 82472499068936) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 118209782210711) (lf 13087604776) (lf 135255768875116) (lf 118209782210711)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 189121772027976) (lf 7822338320538517733428) (lf 189121772027976) (lf 189121772027976)) (node (lf 135805189939383) (lf 6789140486433576091660) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412490009117514285188) (lf 918841539252813888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011896) (lf 7084324435803647606824) (lf 175926223011896) (lf 175926223011896)) (node (lf 1990851) (lf 7896107289032050409536) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 134149948997646) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 286727) (lf 3277079) (lf 8781478919489890746382) (lf 286727)) (node (lf 88858040197222780681601030) (lf 954868685058244672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 581699) (lf 1116987276862521384) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 112163071557696) (lf 7315726437) (lf 7315726437))) (node (node (lf 40133315338247) (lf 3244363) (lf 114359276273686) (lf 40133315338247)) (node (lf 11068532865973856059404) (lf 136354475827296) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 114912455598217) (lf 7822239236948668891180) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063176) (lf 8855446073854818779212) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 783713206245908618) (lf 810727102260609040) (lf 127554489745446) (lf 783713206245908618)) (node (lf 134702322573461) (lf 105562780467216) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 7527136368864564609070) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507192074449) (lf 8707601867903835865096) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237129) (lf 1144006675268616232) (lf 2015350) (lf 1237129)) (node (lf 12953526441) (lf 7379508364282998194206) (lf 12953526441) (lf 12953526441)) (node (lf 1558297154291384394) (lf 116560312827956) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 9372063017957162926262) (lf 9076536751577721241612) (lf 9372063017957162926262) (lf 9372063017957162926262)))) (node (node (node (lf 1335443) (lf 3195173) (lf 6125057704176870785044) (lf 1335443)) (node (lf 8486322021408760414342) (lf 954873085252239432) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713432342661) (lf 7822284270745919422504) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 1117009268706017344) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261177481) (lf 3539291) (lf 107762206408726) (lf 110512261177481)) (node (lf 11142112669538808283150) (lf 6420223621556246741008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162629) (lf 7896107278036934131756) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057873101) (lf 16644833376) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 936828446616682632) (lf 136349106069520) (lf 108862791794726) (lf 936828446616682632)) (node (lf 65425170178103) (lf 1117004867438215184) (lf 65425170178103) (lf 65425170178103)) (node (lf 46734814781461) (lf 8855355985369596788782) (lf 46734814781461) (lf 46734814781461)) (node (lf 16309182643) (lf 1114120) (lf 16309182643) (lf 16309182643))) (node (node (lf 1288081174635470862) (lf 1144008874291871788) (lf 8560181070686570725444) (lf 1288081174635470862)) (node (lf 1466539) (lf 9371765731446508404766) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1117024661063729204) (lf 15101305037) (lf 15101305037)) (node (lf 16376365244) (lf 9076626823570268815372) (lf 16376365244) (lf 16376365244)))) (node (node (node (lf 13221568645) (lf 3408175) (lf 127553281785876) (lf 13221568645)) (node (lf 101716168335525) (lf 14362001475) (lf 101716168335525) (lf 101716168335525)) (node (lf 118210990497927) (lf 139649252048936) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 1117004871196311624) (lf 15638257863) (lf 15638257863))) (node (node (lf 3020038157) (lf 3342697) (lf 91270471270436) (lf 3020038157)) (node (lf 1071961176664227982) (lf 94567664025616) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130306960662733) (lf 7896161321232462676012) (lf 130306960662733) (lf 130306960662733)) (node (lf 1957999) (lf 9372026971011221946454) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 900827138461597726) (lf 1507384) (lf 14295408787)) (node (lf 105015642742935) (lf 6420223629252828135454) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653250196) (lf 1117010367009701934) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712114357) (lf 114358336749576) (lf 16712114357) (lf 16712114357))) (node (node (lf 417827) (lf 900818892459933748) (lf 129755660517446) (lf 417827)) (node (lf 4362592311) (lf 112160789856286) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 112162400469046) (lf 14967038111) (lf 14967038111)) (node (lf 3195139) (lf 81373390077966) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3522875) (lf 6789140491931134230550) (lf 2617434119)) (node (lf 3020251147) (lf 1080980471888609364) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 7822203208151649861676) (lf 57729796874309) (lf 57729796874309)) (node (lf 136905372803303) (lf 9372026963314640552008) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918828891447050372) (lf 3187075) (lf 8707745998485074772004) (lf 918828891447050372)) (node (lf 31339638579221) (lf 7527082309176361648144) (lf 31339638579221) (lf 31339638579221)) (node (lf 62127843418129) (lf 7527082325669036064814) (lf 62127843418129) (lf 62127843418129)) (node (lf 1144046262788374758) (lf 8781289765007005958152) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12282159251) (lf 774711505823563816) (lf 127557308317776) (lf 12282159251)) (node (lf 106115288719541) (lf 8264916051025648255006) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 8855301945472603127860) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204444672215) (lf 7674512144379207122956) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 99517413531813) (lf 954863187500105782) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 9371900852629469298742) (lf 1925349) (lf 1925349)) (node (lf 3260681) (lf 7305658328797149446158) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 8560181040999756775438) (lf 1106053)) (node (lf 100617059377319) (lf 963875879145463872) (lf 100617059377319) (lf 100617059377319)) (node (lf 1630403) (lf 9371729708147047514152) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 8855355995265201438784) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605864921497911300) (lf 3539277) (lf 134150485868566) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 6198817656675055681552) (lf 103915460010125) (lf 103915460010125)) (node (lf 936859236700815496) (lf 7379562415175108132908) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9150666052579047833768) (lf 9372026965513663807564) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9346855575561) (lf 900799095143686160) (lf 1359910) (lf 9346855575561)) (node (lf 134702591025301) (lf 9371810759746200797200) (lf 134702591025301) (lf 134702591025301)) (node (lf 8855446076609772716176) (lf 8265006131814288850990) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587536) (lf 8560036922513145774088) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1515669) (lf 810742495423397932) (lf 9076680890955053170744) (lf 1515669)) (node (lf 9150449853405433594024) (lf 8264952079822667284510) (lf 9150449853405433594024) (lf 9150449853405433594024)) (node (lf 1827027) (lf 16644472884) (lf 1827027) (lf 1827027)) (node (lf 136905775456441) (lf 7674593209172499939340) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 872488965) (lf 3162407) (lf 7305649324896429572116) (lf 872488965)) (node (lf 22542605918217) (lf 13691543628) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 109962437656616) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 1117010368217661504) (lf 7449944167) (lf 7449944167))) (node (node (lf 1006739467) (lf 3473761) (lf 108861718052886) (lf 1006739467)) (node (lf 11142328850567594819598) (lf 7379454313390888255504) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 7822338316140471222316) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 17047683198) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 756694358199435294) (lf 9003056034351061729318) (lf 12013723795)) (node (lf 30239992635415) (lf 123154966773776) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327135043605) (lf 117659421818926) (lf 64327135043605) (lf 64327135043605)) (node (lf 1675403390463279156) (lf 101164197019656) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 14966579343) (lf 864786796906020910) (lf 8560226106682844512324) (lf 14966579343)) (node (lf 4362575917) (lf 7822284265248361283614) (lf 4362575917) (lf 4362575917)) (node (lf 1810637) (lf 7527136373262611120182) (lf 1810637) (lf 1810637)) (node (lf 1720444884563640414) (lf 7674737324360576057356) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 11074183301) (lf 3391797) (lf 7305739396888977145876) (lf 11074183301)) (node (lf 101716168319113) (lf 16107462768) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035937878814244998) (lf 1117009267095404584) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 123158724870216) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167489029) (lf 3375473) (lf 114360215797796) (lf 5167489029)) (node (lf 3557187603) (lf 9371720687753653223440) (lf 3557187603) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 9371900847131911159852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 1144050659827368032) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14295670933) (lf 13087522846) (lf 129755526299716) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 7527028273677414498334) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986667591) (lf 9371954891426951331886) (lf 7986667591) (lf 7986667591)) (node (lf 16443547861) (lf 9003074032256896827400) (lf 16443547861) (lf 16443547861))) (node (node (lf 1466531) (lf 12080930868) (lf 127557308317776) (lf 1466531)) (node (lf 4228309039) (lf 8855355976573503766558) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401457348688) (lf 8855355989767643299894) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 7305586271203111387150) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10134560903) (lf 3440961) (lf 8707601875600417259542) (lf 10134560903)) (node (lf 11611234443) (lf 1144030866671910996) (lf 11611234443) (lf 11611234443)) (node (lf 57729259970569) (lf 9371729710346070769708) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 123158993305676) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 17043571204103) (lf 3383707) (lf 8707755005684329529380) (lf 17043571204103)) (node (lf 64325255864357) (lf 1116991673298485264) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 8855247898978539700270) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144045712696983726) (lf 8559955857719852957704) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14429708439) (lf 810740302842593320) (lf 135253889826896) (lf 14429708439)) (node (lf 106115288719529) (lf 6715398556030482104350) (lf 106115288719529) (lf 106115288719529)) (node (lf 1108007568553853078) (lf 109963242962996) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775308983) (lf 7231799293808627335180) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 125906229469349) (lf 963877534855512118) (lf 125906229469349) (lf 125906229469349)) (node (lf 9371810785588483047582) (lf 9371909846634584522782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 3211535) (lf 101164599672846) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1597573) (lf 3522845) (lf 114358739402766) (lf 1597573)) (node (lf 127005875314855) (lf 1144019869408149568) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734412161093) (lf 8264952085320225423400) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076773038304034852) (lf 117660629778496) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 9731907719) (lf 3178841) (lf 7305739397988488773654) (lf 9731907719)) (node (lf 1062952877763674276) (lf 7379409277394614468624) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 7896071249239915102252) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 131955623329876) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225023080250851340) (lf 13087408144) (lf 8560118003799113007142) (lf 1225023080250851340)) (node (lf 6936804533563976614036) (lf 7896107262643771342864) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16309199059) (lf 109962840309806) (lf 16309199059) (lf 16309199059)) (node (lf 1990771) (lf 107761266884616) (lf 1990771) (lf 1990771))) (node (node (lf 156136825323532) (lf 918828892922937388) (lf 9002902921859335503928) (lf 156136825323532)) (node (lf 516139) (lf 7084369466302363254814) (lf 516139) (lf 516139)) (node (lf 1810525) (lf 1117009267900710964) (lf 1810525) (lf 1810525)) (node (lf 136905708437688) (lf 108861046964236) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1409392645) (lf 3326247) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 57727112241161) (lf 963882476215304259) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 9371846801737359360040) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986864231) (lf 9371954901322555981888) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476787339) (lf 3162467) (lf 91270471270436) (lf 11476787339)) (node (lf 105015105872015) (lf 8855193839290336739344) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323595) (lf 1117004869317263404) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177933) (lf 9371954912317672259668) (lf 16175177933) (lf 16175177933))) (node (node (lf 1220629) (lf 810737553727979550) (lf 107764488110136) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8855391997673941401616) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206597) (lf 139649654702126) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114419) (lf 9076680864566774104072) (lf 16712114419) (lf 16712114419))) (node (node (lf 1843359) (lf 13087653934) (lf 129755526299716) (lf 1843359)) (node (lf 499757) (lf 1116998271307874334) (lf 499757) (lf 499757)) (node (lf 6510338079) (lf 8855301946572114755638) (lf 6510338079) (lf 6510338079)) (node (lf 14093884494345342271550) (lf 9002947933666353479692) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1105927) (lf 3178809) (lf 107762072190996) (lf 1105927)) (node (lf 828755251310133384) (lf 2031683) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 4899528773) (lf 1117015864165269544) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 7896161336625625464904) (lf 1908841) (lf 1908841))) (node (node (lf 112711552835723) (lf 3195253) (lf 7231952429390097743908) (lf 112711552835723)) (node (lf 12148170899) (lf 7379481334988652527632) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 8855446056262632734764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503521126143666995246) (lf 6789032397843495747592) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 30238650327059) (lf 963859941058854942) (lf 1605700) (lf 30238650327059)) (node (lf 9076653868811560468630) (lf 9371702681051725103134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 65426780905495) (lf 100067638165556) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023543) (lf 135249057988616) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338053) (lf 1008905283517022260) (lf 134155988795496) (lf 29140078338053)) (node (lf 8523341871) (lf 117658348077086) (lf 8523341871) (lf 8523341871)) (node (lf 843877) (lf 117659958689846) (lf 843877) (lf 843877)) (node (lf 3350935) (lf 6789140487533087719438) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 6789149499130388987926) (lf 11208351879)) (node (lf 15771984011) (lf 136353803845667) (lf 15771984011) (lf 15771984011)) (node (lf 7047028745) (lf 98967589650476) (lf 7047028745) (lf 7047028745)) (node (lf 132506789388457) (lf 8265096220299510841420) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9961448974183116652550) (lf 3539327) (lf 8707908128071660404772) (lf 9961448974183116652550)) (node (lf 93089501971846011145191444) (lf 7527091316375616405520) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 114912724066449) (lf 100067235512366) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856913489) (lf 7231799291609604079624) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615985488019) (lf 918841537642201128) (lf 134155988795496) (lf 100615985488019)) (node (lf 136901614297257) (lf 95668115193886) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510256201) (lf 1117002670830846004) (lf 6510256201) (lf 6510256201)) (node (lf 140204310323415) (lf 82472767504396) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229436549) (lf 1144014371850010678) (lf 125906229436549) (lf 125906229436549)) (node (lf 1441187619047702584) (lf 1117024659587334174) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990891) (lf 7527172407557188288576) (lf 1990891) (lf 1990891)) (node (lf 3408145) (lf 127552879132686) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 1597575) (lf 3473695) (lf 82473304375316) (lf 1597575)) (node (lf 127005875298439) (lf 13422362659) (lf 127005875298439) (lf 127005875298439)) (node (lf 97926681115941660810297348) (lf 8264961092519480180776) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 139650862661696) (lf 15638241445) (lf 15638241445))) (node (node (lf 11342520453) (lf 3342681) (lf 7305793441184017317910) (lf 11342520453)) (node (lf 1062952877763625100) (lf 8855148803294062952464) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 9371810775139363586092) (lf 15772246155) (lf 15772246155)) (node (lf 1071986469458493610) (lf 131955757547606) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940559) (lf 963877532305375248) (lf 9002893904764476096550) (lf 14026940559)) (node (lf 9002857884217955877012) (lf 112159850332176) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309182611) (lf 112161863598126) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 1302559) (lf 954857684640227372) (lf 114361557975096) (lf 1302559)) (node (lf 1548467) (lf 7896026205547059920926) (lf 1548467) (lf 1548467)) (node (lf 6241820749) (lf 1117010367412355124) (lf 6241820749) (lf 6241820749)) (node (lf 16443613405) (lf 135249326424076) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630683653) (lf 3391789) (lf 101165002326036) (lf 4630683653)) (node (lf 57728185999369) (lf 1144026466477916236) (lf 57728185999369) (lf 57728185999369)) (node (lf 12027664485213765386246) (lf 1117004869048827944) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7986798631) (lf 112163608428616) (lf 7986798631) (lf 7986798631))) (node (node (lf 1140957195) (lf 3178857) (lf 8560036937906308562980) (lf 1140957195)) (node (lf 855780147877691534) (lf 6641602564839673528336) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130305886871693) (lf 123156845821996) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676909) (lf 8855446079352376918102) (lf 15906676909) (lf 15906676909))) (node (node (lf 5704425477) (lf 864780749256523806) (lf 129754720993336) (lf 5704425477)) (node (lf 101717107859607) (lf 1117015862554656784) (lf 101717107859607) (lf 101717107859607)) (node (lf 990909030104334484) (lf 1117009267498057774) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16443662517) (lf 108860778528776) (lf 16443662517) (lf 16443662517))) (node (node (lf 123158188507280) (lf 1080971124630487086) (lf 8707800060372300988486) (lf 123158188507280)) (node (lf 12685058221) (lf 7822320294045380313118) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 109963377180726) (lf 15101321431) (lf 15101321431)) (node (lf 140203706269886) (lf 129751768203276) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4764803079) (lf 3391803) (lf 127553281785876) (lf 4764803079)) (node (lf 1044936279962468488) (lf 963886881576763476) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7047028807) (lf 6715398563727063498796) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 9371900862525073948744) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835717) (lf 3252619) (lf 9076626836764408348708) (lf 112711552835717)) (node (lf 16308920467) (lf 8855220860888101011472) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418185) (lf 9372026947921477763116) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507192058031) (lf 8559919828922833928200) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10256632915856606773254) (lf 1080971123556745246) (lf 130855172161606) (lf 10256632915856606773254)) (node (lf 35737953558569) (lf 7527046288075924013086) (lf 35737953558569) (lf 35737953558569)) (node (lf 135804653068487) (lf 7527136372163099492404) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204444672243) (lf 5534689831825006821388) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274414894044227608610) (lf 918834384642531382) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953575583) (lf 139648580960286) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 139650191573046) (lf 843811) (lf 843811)) (node (lf 3547567) (lf 8781388847497343172622) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3162439) (lf 8560036930209727168534) (lf 13356032135)) (node (lf 59926403915789) (lf 1144031966183538774) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107132035271) (lf 1116991675177533484) (lf 128107132035271) (lf 128107132035271)) (node (lf 136905372803273) (lf 8265105227498765598796) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 96217938911367) (lf 774708755769425936) (lf 101166210285606) (lf 96217938911367)) (node (lf 101716973740197) (lf 1116992772810129424) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709085524113) (lf 8855256906177794457646) (lf 123709085524113) (lf 123709085524113)) (node (lf 1657386792662138960) (lf 6125057697579801018376) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 7896026205551422750854) (lf 954855490918711336) (lf 1933420) (lf 7896026205551422750854)) (node (lf 136902151184565) (lf 8855220868584682405918) (lf 136902151184565) (lf 136902151184565)) (node (lf 189122443133000) (lf 8265060178308352278580) (lf 189122443133000) (lf 189122443133000)) (node (lf 9372063017957968363734) (lf 7231862344203410636812) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526037914533249156) (lf 12885426211) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 7379472340983537303592) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 8265042170506912530496) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 135249460641806) (lf 3195157) (lf 3195157)))))))
set_option maxRecDepth 524288 in
private def p37860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41f27e4c11500be06048ac8115010e043402e805900ae49ac7f4903b03520404010817f0a924a8a7e2c3270646016c02f8fc5210a0c8c1938fc500b6017402b926b20e93f1608681811f8a499c7e44feb91323f9e47488269f930214043805d00be016402b8fe71f92072c114852b0c9e1924808841d201d3f1602b926b081e0214043810d00ba016402b800900022d1c9338fc51fd614ac305841d083e3fb443d864d0f92114c44c85490af9499e0d48106968f11fc460c647252d20b609583a88faf18bc30580070002499c33080cb118e07843eb882c8cbf14ac20ec0090002182c31792a4864f0c8c93f8b47064e04340db850b0de2141c1f48115010a021c02d805d00be016402b8009000e000494c908520ea3f34207847f03960aec844908d0c1618bc32f88c10f92209c43d841d083e12bc065852b0a52422c0f0901f211e41940278621062a0804148927a968f04540438b46a54f182c952c6612482107a951c52b019249325a3c41500b6017402f808300ae00240009159210e4414207818103961954822929708a6089c29584950a92092c86786150afa492420f4327a4fe0214043810d00b6017402f805900ae0c9c28392950ba617440c0916500ae103c22692970c8e2d1a193c05b064e424a950c8c3253f232c44d52838e420b82193c32300be060419385d30ba245940428087021a017402c8057081e11fc5a3817f08a6008432a81031fc52d1e08685490aca156c0648057250616545a3929b8172040a941d0470a56493293fc11500b6017402f805900ae49fc941929aa53b103c226529ba532421a941c05b00ba017c02c805725064a6494a528389460214043805b00ba017c02c8057253242149419074a53306a40b78ff324da3f8a93fc0c724fd4a5e207844ea4ff045405e8327010e043420a805d00be016402b927f252e45643f09104a52f015c02f805d00b6016420a927f252a169c2e88ca3253209b425b9297245d4a56842840f25294a6602f805722ca103c226855b0b294a5e02f8057073a48748b2844f2527193432a82c0864f0c9c944c10d037d1f862079292864f06d405e8115064e031c3f0528783d200aa40cc59d1ffd1f8602f805b07ba0c8c02e80570fc20eec1368295039220642015283a5063f3240cc38703124a223f0c05b00b206f45b081a110321f844559297250e167465f52978b6e32fa948c02102fd4a26842925d20e94a069408818a50f173c65f52858d8e0b1292cc3dd0776100a7ffd25910312d1e5a38ffea4f709b40d480fd210e421483a850b005619541d486a905be180a5a3c63124850c9e08a8085010e016c02e805f00b2015c93d8b4707a20f3c1e3810d017a4a145d48b4b16e2031c5ad826d24420c9c9448b85030206fc0648bab09e6108c8228141175d4a169439285081a4a4494ad08520ea4a4e32a844ea52306a40b7844d1fe54a3e3298226a4f3072c1144b47818e0f441e783c5036a49e45ac8b47251b0eec945c387080549e606381b524f10c9e8a49083081e06241935285a50e4a240d49284a513421c23c9084a50f3fc40d49082a50b3fd423c8ff2864f45248809083226e195419384530aca455293fc4f324d23fd424e8102a4f749ec1e883c7175a0f1c1e7927b1a12021c93d80c7022a021405e80c9082a0f1c6128df91926381c13692211ac249fc09b81411c2a16ac29f85930d86135a93fc05b00b249fc02d805d00be06a4843908520ea4a0e23f82bb2112499c846528191de22aa93fcfcd03023f1a93ec147029a00aa93dc0c707a20f3c0da8b7724f302f406483d116c22f1c1dd92778d8648ba93ac26d058949ce2d5853ea4e31944937c40f08a549b6207865508a549ae0e58655045149a62d384f309a1499e31792429003232c4005265a49215e2931c5a924c30f043d4525f91d221ea92ec655044d496e91188ac907f23ac41f52598fc2495e45585cea4ab16bc26b5253877648ba928c6a10e01493e3428494a49b0024000841b249715f4924c87b11d22262407c85111ca20423ecc7d9101e0662923c389248b1a143cd524380120004305841d0cc2490643d88e9118148fe1e683d71a09233e46786fca47b09b4160523b8c8a1a1a348c26d0d8207ac14b468f8d1e179434852398be217dc37352378bca179c37348ed8c961e02467c8ed11de233a469c6fd0fb71f6c469523586ae48ce1d382c8a46307340e783a8a45f09b414d522d893a1652915c3c30d861eaa914c075020548561e39214a44f1f6c3fc8116a44b21b4911c8eb101d1fee43981170fbb1f743fd522183ce0efc14a521f90da213e475884ea43b10442098594a437037c0f8829ca4330b5490bc26d077e0ea290ac2cd066d484e3138438a4232094907c8e7105d1bb68f983fa8dd71bac2f786ec820f041c00c8108a41b21ac1fa520b91ee21d61fa87df8fbe21d2424c8d5109121164778844a41314542a0520783da0972902c3cb07f2480e0d3920190d647fe4778818a3fb069c8fdc8f5104322cc41051f991de23b28fbc3bf052d47d61fc91f391da23bc43551f18b6e2f728f7c3c923db0ec41fc80c710e6066c3ee8814a3d7031c0cd91e9822e479e40788eb0fed0ff61fe8cb701922b321fec0c701a22c9a1fdc3fd07220fea8f2c59d076206628f1c5b7079606928f0c49b099d477e75584e31ce5) (ReplayFast.packedGroup 6 0x186c3c8868ca4ff070493f530383864bfa980c7bd0ddd1fc646f87f0a5ff18d4033820aa5fb1c743c687848897103c22552fb838604a4194820b02c64be641992f79196201a97ac079089d0c860f68151063b0c841cf831ca5e747ec0d2525d80fe4972978c16f0b8e15aa977c58925db0f9c3de52eb8ed2021a974c1c9009607e2973c4f30b4e1362420c8d51081210e43b8842a5cb18cc33052e384ca0ab2970c62b04014b7e29a8594a5bb02cc070422987ca0fa411452db87c60d3296cc4ef09ce39ba463c869118d07860e0803904fe07823c3c0b302011e0e3c185f10f0d45ae8b4916b0de6459a96bc1cb25ab194c11452d387ba49d2968c10504de02cc14e52cf881a16942d3843a90cf23dc1cd887710cd23ce19b88f310ab239442a52cd852e0a7c13780e2a59702cc07152c98a2e1ca246bc8e911ad4b1e0598102a58b0734137802aa5870cac10552c1803a180a95fc6410883101c22052bd9052236646588d8a5770b541d452b98396193c30152b7a41e1f8a95ac08f104f209c959c8e90fc94ac690788be90ff21fc47387e2a55f006c30452ad84da0afa955c4ef15654aa630187230b294a9e3218688a54b0e6c43588ef10b94a8e1e483f4a5430ec41fb529991ce21fa94ac1c103c14a0e374826d07511c7e38f8594a4ff0bb4306803d03c549ee305846b0cc120be1b1882f11ce215a926c7530f4d490e0b7915f8b8e06c2074c5c907da1efa072c0e5002203a28aec4e5022d442e2d5842309a142a62e2877b0f79423e33f84f50e2942363a7873d0c0541f62e7903b87f2404645888b310e5403e1f085c10f7a192c1de85a90f521a544644fe98b823f227f2c5ad0e8a1eaa7e4c3e10f7d3f162d787a891931e9c3d4871d0c42180a127c1c9008a18a4186824f03fd226e02884348f93008400d85c702051f1e00687c90f8d114e03e845290b71d7c3de858f0e511f5e2e787b50f9f47e44554453881e159432884528cbf0fac3e0462f8c3a10ca004c60d03c1001e02d805f000e0024842410986f21e6a043c3e70f750026003811500b6421c003805b00ba41d400486550396103c003805b00ba017c02c80571f9a4a548468b4708a611e415d908324d608941ba800700b6021c2a492a3203e01647e68057021a0aec08280b70042004408481af035a020c13085490c5e0d0c3bd83a90dd60c4438281532116148c257924c8c5f0d442b582d50a2a054a004c655081e001c086805b00ba017c02c80571f9a4a545a3845308f242242a490830f9e04140088021000e016c04380852112197c80f862f00121f5c291852920ca423c18a81528f9f001c02d80591f9a021404382b1056e18bc0e5924300121f5c95184af0a52419480f908b211e013c18a862103fe08041078291075204ac94145378a6614dc2ca47c58b9a06fa349c649044d001e02f800722c9182601081028013002400092a6898f0b741d4441d8b5613520d1cfff0345001e0c08007081e04540428087021a017402c8057220a40d4349852b168e441c20e92a3221615247e2444d9fce2162003c00706cb04548b84327881e05d42294007821a016402b8007064e11347f8432780b2001c32a8087081e015c229854903024a8c7e340078caa103c0038085010e043402b81a924ce4a6c94b8453057611e42b085650ab60c9c8aa91510b2a174c5a3914d0c6e06a40c49137098e142c378866311861f3c42d836507e206fa263c5d3098e453c0df86f307e2198c1b288c31196216a193c0570caa103c2298549010e0604951904a800f045402d805f064e001c842805b210e016c02e907500b6015c32a87c52105001e08a805f0c12456402e805f0c12001c88145638a2a1652003c609021a017c02c800724ce3fca003c60900be01647f982bb05620a8402f8609031244e40c09043064e4524206915f0352072c1918085010e043405e805702064a6c008802102fe001c242861d0c92232421b8439044e130c28a85410496457434f90cd0532180c176827f0e8231ca003c54900be062420683230106015c8ad862f1f92226c2e8856322c6001c8ae86230986142c21d86f10a46198c950857c9137226c2ca4fc9881a157428a9163000e457431184c30875226e2a4840d0396162c2e984c10ace142c32986f1044e198c13088c30c561f3c21d889b0a4615f2304c32706460454086805d00b2015c304926b1f92499c7f44fc9864649ac08692671fca113623c840f252e11342f285ef0ac2156c4648595096a128400884369193174c26085068c131824193811500ba232488248db88f62302464c10d00ba016402b8693881e44047f184790352040c94d9297089a00442f285610ab610dc21c85ab0b2918261938115010a021c0868059010606040c486931fea015c32a914b208a18248b3847b252d1ffe47487fe8c130aec8b5913b03520c8c02b81cb0caa089c150865704c218ac0298608916f239c46447d3877206fa304c40f00ae114c94d85490ac215942ad916f0b2a001c8b484c90876148c29b857d22da227417886090e321ccc3e988da8d270c9c34947c588f24a5a36ac62b00a610da349c0570caa4a5c23c9156800f18dc00480070c0e1bcc3498661117e1f1445b88c90bc61d6436a487d915221f27e2c64d08a50c9e1938323022a016c02e805f00ae3f147e490a924d6)) (q (ReplayFast.packedGroup 6 0x2bd485d9027218a1014305832d1837154c9a54af5865208d460d80a315e90256836906720d241c4831860b00c60252470c60b0129232e4708073119643929b4cfcb00e60d5446a8fe11fa60ccc2a98dc11cc64d361bc835291bf154c6e04665a1e2237c0c3931e8cc719942eb8662a63f3934866930d8aa24192985c2350652154497f53078a76484a878c0732539237e86788df21e247ac22e8fdaa3d701cc46550f1a60e01cc04c809711be061c867930b022206340c890f123d619143c5934ca61711747c051eba3d61174879855316594c1e46f88cb2607433c22e90cca5cb17240d850f1a5ca0c7422e8f81205e43c408882f115d14b9622e90d8a3d7117483548dfa19e47ac03988dea46b127405d521587c648d28f5d0cf253a237a877c1111ef54396238846521c9403e9a090ee88a319342284883a57e220c98f4fe98f3a1c743cd48ef8c4610da475d2390efd23a62c7854091cf434411a90b691cb193c11248e188ca117487148df88e2117487648d58caa1142465c64708a122f690e93828adf192c2b748bb88c64b92459c3b723d5025631a8094916301749b448a9846a4c0a453c40d2731176e03385da914b103498648a380d64c1a004c1c1001122868078fe883bf07040ef41e5838207920eec1c103b9078e0e081e28837101420d4421880a108244ec35b242908360e1820c840f070c1034443880e110a43bc46b2615208e43b8822902f21dc40b486591662192434c8b311611f5643487d48fe721a43f947eb90d21faa3e8c8a90fa12236454889c901322a4404488b91aa223241cc8d510711fe646a87f890a32394428486391d6218a3e6c8eb0f992226475888a910b23bc442485391de214a169c8cb05a5221e46588e090c3237c430485f91d2217a3e1c8e70f85185e45e86168bc722ec2f14587914e161a442c8a10b0d2196452858690c7228c2c3449991121262430c8870931217e4428498873721941cd484d90c20e6a41dc86307351f3642f839a85a72134169426b907609aa006c7cd00191f2e3e5800c8f871f0c00647d18fa200323eac7d500194e76326844aa63f01ac98f4355881e0d5297ac40f25e908a60e58228a5c3072497041e18c1e078295fc06b257d49fe11d927e9137103444d462f881a18ba112c1cb0449088e0e58222894310442504201839208020ffc1c903fd07ee0e481fa83fb07240fe42218396088221ac40d086910ee206843a88a3103c22842e1839e0b82290c4130a4107e60e481f8886f103421b4433881a10ca1a5c07b069515963288564a1530f9c854526b80fe49aa36ac40d0da948ae2d7922aa73742f4871863511c54e662628436a72f0e9c1d2834ea72b00ac2f98224a72714542b3528f82ca00aa14fc653053d238e23588e2853f1c743c4420b8c6a070c947820a85330a641d0829ea72311f494b52ff80ce070c9a292f925fd4e3e0399296a61700fc985538d804203829c5c0732713193494b53418c464d0290cc3e32431205640a839b1166219241bc869106d4d1e11a9346a4f7127426a48e3807e49ec920930a90171d74471880a812b08d404a928fa56219821a5c1cb06964a3a995c1cb26554c2e202860b26154e1e01a8090a70b48941f95373880e4dca9c1c71f0b2a04c429053818042054a9bfc12d0b294b7e29c92dea6fb1544726420983860a94104441f880a107a9bdc1c304154d1e0e18635268d4de61e083a8a6ef192c99452d580f6072c1a592d4a6eb00c404853738aa2110a9b8c07924dd4cae329932aa6df01fc93648c7918e1faa99dc55f26751596207807d0aca114297dc06725f54db62d585408017002c07b47d78b6a1f5a9b5c53903254da6119882f865620bc04a47ed91ce1fb242ec8ef10ba0e6a403c80711961f9a996c64726594d9e09493658a5600fc0a153638e3a1dfa9b0c6190d2a1c0c362443f880e10fa9afc5f70dd14d761e08316a6b7019c31f92fa889f103c3238483089d49760e5925ca6b31d7447188368d271dbc1a9454783961a4a2a1c5430b16151a9abc76f0ad910e62068438a6ab191434453538b2616442b353518c361a329a7c649049a4d36244932ea69700fc2958129083e058c43c880391ce200a9a4c04902a5176e2ed85d7268f0ca41055341881a01349a040958386025243dc87b0a5623a444c8580a68b04a40b153198352040a983c40706664c1c98f8883a632220a9a1c61d091d4d062668436a67f016c048533d899612f42ca532d8c3a4cb299dc5590b294ce602480e2a66f06bc08153358ebe180a1a1c34306920ea2999c47b0d15238e43488e2917323a445c85e2844f072c11353318c8e11ec997c61d0d19000e0018162a587008407340958c7e4b0a049c6950d890006049800101294cb623d8686a6570d0411353298d2a1ba2993c7030c861ba2992d22310354c8e13a83a8a5674acc43d5321838618fc199820aa63f070c320820aa63b04140d9810a8c7b101c31e854f08854c6e0288192a60718d4194930325624c5298cc8a910694c5e2c884cea62b181c33053138c961e24988c5f70ddd15be3c086e30c0515b62b6858f0add1f8603f87e0a61f14542b5530d8e3a189c301530b8a56107a909c40d24254c2697b8880a60f18f42ab8442a5cb4b9402f88c501221fa645487e886ab1944039845086a70d4c1d18354a60b) (q (ReplayFast.packedGroup 6 0x1b841f582c100ee0b12a0dc519026950661179106a82f0a54a0ac62503fd504e0f38318a82314542b4540f840a0cd2a06c0770055502e36688cea8131ae43d454078d76501606e829a919f233c3da5403911212ca7bcc64b1ef150061ec91fd0f654ffe328844aa7fb0e9c14b53fb8a2a14f29fcc3a5052d4fde2c284b2a7eb1d6c3d953f3859a21729f8c3b30b3e03449f7c14103394fb63248222a7d719449c753e98c5207ea9f3c4a10b294f962a093e38a7a4f8602888eea7bf013c0fc53dd82aa1d5c1a853db81a22da29ecc20f057d4f5e30f81faa7ab07ec0fc85e5001e08929e9c07d2539457606580f1034e45749e8c7f9103d4f3e02e84610c82024443f8442a79b187c9e5c04503f947ae24191eaa667187499953c9a7320bbc22653c7871a1a1a9bcc75505aa4de2440c07711014f16059811d02094f0e42382aca78317043de53bf80f24e222bec0770af94ef642e883d050d4d7e2f8935ea77721ac1fc41dd85da07729d3c62b274d4ee600781fea76f0ea49dac72105c14ece31580531fc10cfe03d833f044d4ec60278629062a07fa9d7c04d08694eb62b0926ea75718ac029843aa75317dc2f38754a74f014c21c53a5896a165259ecb3d03c54e8e23c88a6a63301d498c53a18c3a1214453530780a24c1a453c04d114d4c6608f9318a053092c814531f8c3a4c7a9cfc54924dd0c2e18581fe91b701fc46d539985de4e629cdc07d11814d2e323934aa733184c0f15383829e0c6a9bec49b0d3d4dce16a8350889b11341b14b3d967a050a9b4c791071d4d2e23f92f4a68f01ec814531f88f610da986c65504494c2e01f82ed03c54c26033832926f54c0e31481fea57f0b541f18350a4db16242b552418bca4a5a877c3bf245d434e06e84d2a0cf053c904506582d204d2817c61f03f940a6324861f1fc3089c11281ff243207f27efc62b03fd3f761d2829a9fb7011c24380aa9faf18ac0fe444f80e6113a7e5c04503f13f0e03988c0983701cc24180aa967b20044144a1b808e122405544d9898a4b2a269c4d30b1a1362473cb3d167e23962b88b3891c31aec3874881857618e632792788afb0aec47244078aa2286a032c3e506a100ee470807100ca00ec9368fda80770194470803b08aa02a42038fdf0c72061c7e580690aa215f444092f700e206340c88fc31fae4d14191832d044e194c7f044078152101c03884550c9e089c191818d030e3f0c7e580690aa24d1497b88810afa175c319934b1fba12247ec457d80d24dca21fc7370c050196470857d049a01c43248227064600ec22a818d030e239c0329065087e40a245fc55120cd22a6420883a8afb40bc03290cf087a00ec22a848d008e490487790d10c6611044409299253e22fc60d90d30c46133421d8523030e4c342be443f8aa222a421f5241a05e00ec0528b2d0aa2061c83250f385aa0c5a872c6530449438e0788d2ea19b0b74964502fa05e4332862c2750c0541ce310879ca0e3154c3ae506f8e9a1d2c21d50638a7610ea817c8e100e249b246fc8df20d5196e43b92410cb523864708fd491d7192c4754fd3a46e4a9a470d0b7007611540c3902f032241940c688e109124afc8658881253e15447e99028a05f00ec0c8818711c2239e24190cc91c3115433288e120ca239c85b48e1a16e19940318455219a11f447090d0a04f190c30c87030d11406e30c8688a01f13bc74f4fd38a5615f27c3c6450f161a227c0c3e707512c5e94f88808c7b18f42a78b169ef348e43c44f598b521e8a72bd22323c9306e30386f90cb52c5e440929f0afd238e326926e90f721ec43b48e18c6a2c5c45f920f031a18d4470934720d2238c80d4b178cc2182c87548e1a1b618d44704149829204d2473c8e721912bd61ce8356812b025407b4a25808e232e30e8436910719143c7868c807743c4465803b0086061c4418a251f963f6c2a88069031a04840c88fc310f23f5c7e983290c824d149848442944b220c87888cb0076010c0c3818d0242064443c90cd20ca01942a8843f11024bdc86490b720520ca49a24883a1e2232c01d8043030e433c4418071144a3f2c7ee8fdb0c661544034844311024a6494f88bf0afe04840558b17045613bc3314a25910601c487888cb0076010c0c390cf024202ac11590cd20ca01942a88b17087e220494c90d1253e22fc33184ef0afd286e2a790709107064487888cb0076061c0c688831f963f0c7eb8fdd1fa64c2c7ed48839106419c9be90d89107286c72688830aa242f2441c0610652220c11a90ed20624afc2a888a991024bdc9a248838652220c876902f1152403c9cd4a1ba0d6406c8369063046a18d495f88e3253241a445f9341262a41ba473c3291105238686b902b11c6436a465d0f1260521e6126807101551fc6322878b26c5199647390c8812b1fc43e5403b8cca061c86788cb00763d647ec8fcb09524da47ed85511c8606347e1852b11c2395a01dd0cf0cca232c0c3809523d606348398061219e4df48718f81205e101401d80af095204a4295841b10f21f0c50d8a2511c316ac29f859309a1025686786651196061c04a931e91bf15442a990f2812b433c33288cb030e01cc1aa88d5031a06441a9809500c2237c57a81111efe3df47c388e11ef1237e87d90bf0666237a57acaf521ae40ac86f90b9080a182c1998c1a95eb) (ReplayFast.packedGroup 6 0x33f2acec0250209566e0c492e4ab330b641d4559781e2069aacad5091ced564e6a680f117e556462f485e50f0955ee1df957aab1f34c40788bd8ab1b013421d558b8a1645c2ac4c06d25c9561e24a848d00e649baac2c07104414ddea8c937701d1560e21184ceab031094285557faa32537c074557d83e20a62abdc2972af30bfc1d455778b920fb43e055758dca180aab9c7730c0555c610780a904bd55be138937caadb16ec0d3556b8796069aab4c3f710da559e9119508aacb1b8c9be556387ca0ea2ab0c2710d3d55263419548aabf0574aaec5bb0349556e2c984ceaab3053c2a15557aa821c32aaac6c70551554e2118542aaa30744142554f8ec61db4301554d81960a1aaa5c2cb0635019616a8064aa9302a4aa3c1e704c155161df81f32a8709b414b55418db61b7c301515d87aa4572a05c3d7281554fe2d793a4a9f7122ca7d53b384924eca9a3c24b268d21ee235887aa86f0f5ca1b4dc587ce3712a43c5af290d50062de9400a8270efca0941dd807a0772169c1c705a509ae0e2826a90c31024430485f8812217a24cc409093154f61db94aaaa6316f4a9853f587a64fd2a89c3c12a254cce3239332aa0719349d643078c4a540a095c3070255418e31390629faf014c7eb5465877a51929e6c253279928962448a2491ab01fc46a52e180a64b82a9dc3d923fe47e42de9531034a1d5c0aa856aaa730fac3728213247954de2cd84e30b9d52ae2d194aaaa6b168c1fb9225295554ce36a9341052954c61ec87b2aa5f0f040a78753063554b610792daa7eb16e49fa52ed8b824bb2a95c5a709f21752a94c3af07e5549e2d0947caa4b16f48ff91f9034a0cb43d955098b465422a91c2130dbe48f2a90c6e101d1547e1af83faa87317241f687c106f205b4a1c92e4a7a3069c9e88118aa3b16dc2e787d711561b1c8ff92d301d6069aa8dc7cf0f654f661f193d8aa3317241f687bcaa2f16242c794258e9a5092a8ac16d07ca0d32a89c7470f4954461d3839f03ce0a5aa06c2c1058a02cca06550f87c237e2a86c3a5073a1aec14d48898ece1e5a3fac5a30192045c3fa87f723fe22249fb81a6aa171b0c7e255098192066aa83c3eb0dc21eea99ac765266954161f685c901d21ef436e9334a5cb0fb4972550380960a4c1005501897613242ca54ff8c4252faa7ec1ad07d6041a45dc0330c1a22ea961c04925864d22095c12b2769418e02890629f8712247e154fb8c92093443c84fb0d154ece0388653276553e67718ff7046e3f8aa7bcfd51fc608bc77154f58d2a193437354f3801e4a5aa78c4230929082e194820aa9df1d143d354ed80ea042aa75c38704ad4b0600f92c08423084415f54bb890a52eaa74c11d258d4c2e30a930aa9cf09e407354e588f252eaa71c04b29c5002e0058162a9c7189414981fca9c301849a253558f1e4d52a6fc64b0dd12cf630982f51679537655f80d115cd48469089294a9b7010c05552b58c2a010495a9294a9b316f40d354d780ee042a986c07f261953564208870a9a70a9456d520da3fe4832a68c37d0805533e30c868aa99b1d9c2b353cf8aa24f3aa65c64125f552de3118047090e52daa64c37902ea1dbc1a853278d2a4c9aa63cb1101a22b12a62cab101a22a92959d2b30835530e39b8728a92b05d40c9491f809e525248ec91f0ae22472a60c0d1157952fe34a92b8a97b10342078490a977188ca5b54b983e20a52a5bc4c3086d52d611c8090a9672b140648ca08003115400054b182060b12a57c3cb07ed49362d683c1249952b632a807f276552ae068819aa953083c1ba825ea94f053c1c08192a94b15dc58e54a3871a1a040c9804f04c11ace35386b30c05528631186210a79527e2e3876f02fa15aa437c3f710ab2154437549d8d361652a4dc1cd03960afaa3fc4f50d6e16bc28a842328fe14f48f0908ca93316d42ce8862a92f145429f5495862a51e2a49c273058952462068411099d523e35886a50c05523639f87510c05522e2f885e50ea9522624a848f0c8e49baa43c6b709ad52162ce947ca9071674a3e9481a4b6173aa3fc669088a1232144c5930b2215aa142c289072a0a12a3ec3b7018e066a234c5b50b6e2ee2049c7050125119e23484671e9911d68d98f3908ea46d2a3dc697094151060519440a1ef0ebca2250c19e0e43dc11b90c0a8f318a410054778422095aa3ac3eb28e71d9c163c5c50f790b0e16383a5058551c635b84cea8df083c1a9546d8dc2519aa2bc757069d37163bd94569aef35dc1ad8dc4a8d74e5c16054698b82519e1f587bea8cb16a43d454638ca6088aa30c51d0269517e1de87a8a8bb162c2b5545b80ee0882a2cc6cd28a9515e0ba8350a8ab0f642de87b4a8a7214417c54518b8a3f22096c12d289f1c8c290528581d64a12a26c84b0559512e31281faa8931da43de484b9042212aa23c205054d51161328286a8871b849755441871a1a04130543f8e8e1e9aa01c21925b51aa635a86a90c054a8e1e687b291a30d8495148cf919e1bf42c2940311a150f60f382d7062d508e1e19422a86b0364a1a543b84da0fac16254398afa0d4aa1bc6cd0f6950d6069802aa8670b5418d54318e8a50a2a17c59109a950b63ab815506a550ae2c984d4a8530f0ca13c5a90f4d50960a78540903b215440e54238b525022a10c627086d507e3278222a83b)))) (q (q (ReplayFast.packedGroup 6 0x100c1d283db052e0a6c5d081f101c65a2c00c8220872b0e5425283bf288d516e3ab81552c3d511ea858403078a0f6c67e8def1b9a37ac07895970192139c91344a5877e043435c924d2c4e100c3d283a5078a0f6c14b829b19fa37bc0f88315275603c4acb92cb1f8e208c7fc84a51fe10e5619183952ce2595462b439586460e54101822328b6561432495f28feb1ae43864395ad160e5476783d11d9635341029602872b5a2c1e883bf0e8e48ac3d387a50806165c35083a3063604dc0c6967d01d60e547458ecd09ce1fd21cac3d129b2206c40f922310920664b4d8395288e3492b4dc0c9032d59f6ac7967cad170efc08686b92caa3f1420183a5052e0a6c0f892cb1a9a0814b4556998d8e5152b4bd339003249e40c6864904c15a5628d87610e76571ab49c18721255a460c3856ca5e70f642de92f328a9234e35088d2a3f70f648fd568f85aa0d32ac4c06f2b115a36793806d20015a2eac78fe2aca359447935689a3f24fd2b43c18704ad5a167718f5b022a3fd2af9d58f2be55a0e7718ed502223c6aaf9cee32be608fc7fb56818cd6180ab3fc6450f8159f67f18ee304663fba2bec34b0afa4b92b3dc689254e19143dd567980da02ac0088100acef14842ca56758b760f649fa815d25e559ce1ea965cace3303462a8c1f16a631641e7965c86070c0c1d4566f826e064ab36c6c70f7d494632b9250acd71a1412e565facbe3862b34c0430529580e07895970d9a580c40f51fb84da0afc91e80eb0d8e47eca6c5667a83e518c3dd566580e24392b31c071044d598622a86608c7301c431c565f87e24a82b2ec6cd2b2e47ee8fd9454ab670facad9565b8ed25462b27cf272b0a443ab17c5b9286d551635a9544abd71dbc0be8350aaa3518c935822100f615b2a26c1372c9d4dde95e87328b3f1dec3e045278d9a5132252cde11b9a2e842cf8527094a16f42c352a1abd64ddc1e6955106b24a844369223070a58baaa8d5eb07624ddc1e683f910da3a9c3a39551197d59663ab9530acaf2d9ca938be0abd73a9c3a3922b26ee0ec41e695eaacab1ae4a8956538fb221b2b28cfa1021e4002b27c0bd032958ce2c18198aad30ec4ab456298e9a57060a7831cab7b192c3c453779d4e4ddcb2795bd19b60ebc1e08747070a031caa8886d2b8237bc16a831b063258cc0e8881310820a041cb83f8ab830e143a395bd19b6554443683af2b81554606383af0782488c41f96292c665542b27cea726ee56f4b2792191bdd593e3a3922b1d1658561d896152a1156f61e08747070a544c3d385890b5e519cade964da6c21e72adec74707821e9c2c494670dc61b94a8986bf149a56f2addc16d037d56d633f8492ab671b9437195b4a6ef3a9c1c2937705aa1d1c1e0952f063604dcace8d4f1d6e0ec41e485a12bc20662acec76925de1e9a9bbd59f1d4e1d1c1e093771a9e567466d8265018e0ec41fc91ef10da165c41f87ab0d420a1aacec3b10e8e48acb1e8e8aa6ef3a9c08695132b3a4ddc0df559d821a3a9c1e09513070a1ac4add81bf2a320fb4ad9875f24625672addd5130d4a1ac43a383c10f4e162418e831b03920e8cadd87bcac971d2c0f7831cac931aec14c550581d21b64a82564789ce39fab22d58f022d590e0789000865f03c4197564187c605b4a8a83a905624b92b1fc3b1079258f6af09508ac7748744645639ab62194c160554d8d4655320f6c1ed063958de1f586e5058258d63299576ac6704dc0a78199032a16840638cc8ac630ec46f595a71d0d58be9268cd92a4e3ad2759ccd72a4e3acab14c5af0b5a58a2aa8c7ab063a1a84aa8562d819247a2af5c3f910da488caf5562b876254d2b14c3b12b2a5424a938cb2ac4f1adc7e2562587625422b11c5a103353a26a848e88ac4349742b6561fa5e654c29eed53127ba0692b0ed3a72c37162c2c984d6ac331a0438655ff829e0b5caff561783a20c72b0ac3c72bc1584e0c392e5037d58460e795b8ac1f0f1c9c25285a8aa4a14a6c560d8b1250bab05c3e502da0d44aa7960984e20ea2b03c3bf03e61d2c18c432fa3fe2114197885cab2f16f4acb4875aa4a21d2947c16b251d581603680aaac07212415756018e9619cc3ce5227a44e207aaffc165283557f62838710abf70fcc90081a4abf30f540d355f785ae485aae5c0ff2b9557d60f8814b063957ce7f7945b21fd57c607883d52ad9574ea8a816d2ba6089287bd0f72bdf210440955ed98ae0d7c6f655ebaa1239baaf4d5091a49579e0f892caabcb02a4249559d81d21b7436c950525825672af1c07b0449578691283f8abbf16acac155718d0655c2aeed1ff2775576e21184d2abb33f5c2a155d782aa064aaeac695052d574e03b92e4aba31a1481755cf840a0d7c87f4425884a561aae6c3a707424312ac0c4912b02124aae5c0fd00555726342879cab8f0b6439455c586320c6cae1c04f03f957061e383f8ab7f0b6439d885aab7b0facada55bb949a4cd2adcc2d7005556de2e4816b036156ce2e495b2ab6b0efc90b923105b2180aad9c1810361556e2d584232ab614f2197c2a7065e0682ab9c7792ae51f763ee8872ab630b04ad182c4ab5f09cc16455ad809a1252862d231218a0ea2ad5c04b25b956a6083958f29f1567e1e4959eab4f0f1cab455a580ee4caa122c2030489568e03b8226ab4348941fd559f878e) (q (ReplayFast.packedGroup 6 0x31cb9f5749801e0412766c3e51d9922a617682e711520a029c6c049271a4d22b95c3b32e555d1e1e483d71c6d57bea2295ef29555d1638e948b0f015d0e2d687549d673acc67e83d31a9d5d0635086a31f8a35fab9fc3b7244620fc3e681952e7b0ba4140573b841e4852b9cc68504bd5cde1ec85bd29b2069407581552e6b4f641d3952ca43f1c9490f573390da5afab98c2db2a595cbe1e49528ae5b0f1ca94572b901a204c42e88412e4d5ca60229478ae4f0e641728280ae4b0f4c3ad88f327e91f5609c813d0fa950e63b49438ae470b6c1d4572180965c7e30f81feae3b0b74b8dc73925915c667d092e921a95c5e11e913c855f47fc8fc93dd074e4a12155c2af072e0aaab8ac76f02ea1a4c986856cae27012c0ff57118c3e0a62aedc4f52bb522769398593221521be437889cae1f01140c947498e921e72b86c3b50b4205040cc528587b24a12aafc3d12abd5c2ea9d880cae13488c43683fb1c315c1e0298fde903b204442882f6866f05742dd8337103a069290fc01305c10be61f9921f05f15c160e990e0ae070a1c6c5570186b6451ab7fd6ff1ab60d846da56ff86ba0d7c6b2480f901e0beab7ec7490c055bee14d82972df3012c9815005804600540714fa58e8e16bcb784ec18096012418b47358b5e142a398cded1d9e1d6c76045d98e6a17643984f299f4a3ca40879004adef0ebc141565f84261b9aabac6e32ae90a1eb2f837d050d5bd628592d901ca5bceb428f98ade30f0441d87aaaddf0c6c0278318addb3e2c1948f6ca5730afc162966925715bae086850b25b23e62b74c83b0f490a1e14383c12c3d5b9e012801701c154961e9952510195b962de83d903495b8e1e087530b5a1eaab70c3d92a495b7e0c696d8a9b30f64a6c52d9a5b23a92a68c3dd07825342b6ec48b0a1915162d584d70b261512b6dcea509da393ab6cd563008a0c5aad7c5f30c9656bc01556d7878e0fcab6ac6c701d60b0ab69c5f70bde1e12b68c51524e7108c93956cf8ca61e12a0cc6672831482e90587b4ad9b07340e582c0a3fb51541ec85bd23f95b2e16282c100ee4b1aa4dc1032935558e18b956303f91ebe36387aead931d6c3db56c78a2a05ee2d584230a7905de0bd8177005501eeb62807b057d0cc61e985bd2a620cc40d256c5858a0afc3278226ad7b0f04a1f45638b56158ab42c0c7019232cab41d6832d0a043c0898f98ad771a843d256b98b5e3f143559696ad6f488ca3e4287850e0df4b2f56578a3a1652b0bc3af07f155561019554abd70f94af555c5a3e64fd29eec5bd07b247fc8fc93dca8930f9ca245563862e18a418d41ab835622f2950c2d52ac50e6e1cd95968a4f03c42939596873720841cd483b86321894ae243959ff209fc7ea432581e25002143c3c1064a0e549509657076e031c13296172d7a0b2cb5b87ab0d420a1c42096bb079220eab5bc265076e165c8f796baacaf0e54b2b48cf8b5e233a950c3952541233e35b87aa872b0e54b5b8d3107820c9492687a50f4e1a842cb85af2d72335c65988cf2be6336a467c0c9119d5ade1e08325249a1e94b1386a11a625adcb5cc3b7018e0994b5c96c3abde0a1a0f6c14b03d95b06054868304bd5afe1e683f8ac2f0edc406883d032a585c14056bd876e0c6418d81d1026e5af23d8c7570f615af6b578194ac2f04dcb0b56bb85960b5442e83cf1b6959b633f879ca5434a846875657872a4a8464c4325864a597aac9c5ab099d515e2c187b49d9b171c0be81b0864b06d41924eb3879e0f5c6f74325ad6e34c41928bd907c209943a983b901e20ab441e880d076e031cb5c8287065f1a847e242ad87aa47fc42281a7055a16c4b364325ad6e34c413287530e8e0ee41ca8f0d064a0cbc16a83db1d662fd4b2b8bf1101a1b348fc884505521ec410194569d6703c413283b7018e3acc7668eb70b42549c459880d1026211442082ad0dea0a1a759d5971036488cb398eb2865f3c345f98265076e0cbc40695271d6659cc75b4325ac4e100c1ed810d01ca3c3413283b7018e3e4cac996b9101a2114153832f17420c9442e432fa3fe0cbcacb8deead730edca939594ad6f0e5465f56b58ca61e02b59c32f10195ac63408714ad5f57bc14056ad83020c5a787c23b220d3c361ea83d717e93bfe7868eff04763c3ab55c6dd0f755aa6409884105093b9608a8ee4ad4f0f5cb52d1ff2b2d5a8e0638f5aacff172490e56238c8659faa0cc6530f29233e27383d70d9a233a8f3d1e7023543461d896228f0f1e1c00792ca9e033c0486894191e393c067808237047a42dab50c06d00e20afab4fc17128055a761d38305052d5a5ea8c80e90b92192cb1d4395acbe0efc1ca837b2c3e0efc1ca837b021a5a5c2015141a28244fc379913cad2f079c1bd83bf07460e941ed83172442542cb4b818d04ad5a2e35c93f9080559f6793910f045e4352780cf0104623c2a1cac37d072959c621d93ab009a0a52b34c5f30bf21b9a1cac395077e587e1ee8402ac070efc0f89668872b06d41ca83bf2be70f842015447877e1d4435f87a4894b19243444395877e0e545be8bf5094a2fc4366944717420f6c201544796a62df41df8323040a57cc5f987472456100c5e683a30192511aaf9c223283e56143248f21228208fc8ba5447877e3e2c5f987472a260a4c18c44a596a60efc08686b92c4e) (ReplayFast.packedGroup 6 0x48f491c82e100265dbaba1c28707d209b41d4975b24620434ba195430d861ab435f850b25b24b2c75990cf009a0124a7791d3236641742978d9385ea364abb4c26d041e0ddc9ec97692edf542c965574381fe03f41f4826d03d607a4071802b2eda5dba108c68107d2548c136810d04225d0c15f42118d02084407e92cb2dd607a41c68260aeeb142c96c9170aee70e343cd577187d20ea2bb7c26d04260aec30186af26f95db616f83a8aed307a40218256aeb717f401482e0aea30b84ba7c0210026038aba1d7430d520ea43928721071a1e52ba1c68104220fa413695430e1a07ac0f482472a82038c01083a9276a5a2e392879484230fa413686910d7648bcaab80df01ae0ea416f95cb042200aab22c2952dd6095a786c36f040e3c347534e8997e64ae44068e88a57347fc8fc92849e1b0eecac74eb38e424ed495c801325951ec6aa187a50f5207ac390974286df31047548d3106de3acc10382871e1a5914acb91ff10d65a2c3d883b52b2e47fc4359750ad173c34acb881b24460f0c143968b0d72517ca8585ad2b2a368ab45cf0d2cba3a92b22ceb317e60dbe1b797028f6335941c4c3b107f10dbe1038eb31a620ed4786836f07121ec4aee95968f630dbc1e187b10d721a047f2950b0e2a56545e684db10260324b2247b19e1a0e241da83c30f6203241fc8bcd10da1b0c9118fe52e1a2f821c4c3b51766565c40d92232a125c3470697471c450dbe78683b507860e241b7950b29de5654406881123fe2144acb8ba117c25d3c16681412d161ae40e887a50e560bf2acac3b52b295d3e1e1950b076a2fc45e680c92a12139c40996458ff25912b64c5b92d913ace6208eb31d4d58f60b685af0b8e1454987877d0b2a126c8465631876258f2b05c6830e193ace0da8207050e582c759963119da33f468783b106b60fdc43692232bd25c3469d97478e8a48aab18d60b1d6606d410382872c6237bc6d28e3707620d6c1f9886d24465424ba38e8aac635d3cb058eb3040e04341e1950b29de0e34b1886b90d021e94bb4872b259a07446ec82870762362c17cc2cd06b60be2b18c287076258c46d0976d1afd58c61d896312eb60fe4064886d1cee5dae911970cac6337ac1ad9630ac17582c754574787620f0c3618fe51d6e0fe4912970cac17582c6985733a4465ccab05c3e5040e0f0c9188377021a542cba386b90d021ea43d287150b121d0c0b6976903624b2c283829b01520e9ca5e960aae8f081c0da974707860a1ca8594ef1c325dac6d08d7f07625db6064975aaed70eb41fc886d24465656b869594aed307a404f8260aecf0ed41fc57658392072c12c4a39821a009400b8a3901c603247d057638ede1e6aba8d6bf1c315d2e1b98402a9df16b4a77480f8282203aba0cd310d9a3a92b80c10503615bae02180e2aae30b6c1a84207840e32faa9ac6b70f4552ae1ad8da2a90f171c9875457878e0f346f754538152064a3fdc7fb07f527c604f8192840f081c62042ada7864cd2103d741040e0ab470c8dd9078e0edc14389f11afe5784a5549f19bb20f1c1db835b2a6a39ba156d741055a4a22426d4531099275e20684112dce521a156c2072e820ab475385af018e0a1c08693c31c320e34a2b85c901d2546490e86e50dc61d7c3018023002a275c4f880e106b63e4aa2bc38d050e3764a2b97011b49515e1e383e9018e0edc143810d1b165d44b5f835b04c63e4cab882c50d8e515a9e1c5af278555c696e81a900925d2aa2bc3cd10d621b48fc922328ae51f284ed09d0f6d081eba0810d037e0ab406382072dd6083c14397632a420f8c107816d06ea5454a379571039e0e7c1d382dd27b20b040d793bf0db61b7cb1d877f0b1615a2bb1c3770d02096412f804528f21e72b75c10d01ca5baabb0c6830e295ca612c972904bd5d7e2dd8ec2a2371d143cb4207ae82043410381bea13b1b1c164476d82da4b92103c2ad041e031c1438a4d040e0d640b6951528de073c1cf876d1d4d081e6c58a4d07c6083c150975f06ea16bc25183231f52446c0b69515213a0e7c1d382dd00ce3f143d382070d7a0c1c266883126f243848c8925f0a4607640eb8420aebf083c1bb816d2a2a51bc0e7839f0edb1db421f57538e3a1e02b7ac10d2de95d0615683bd25163102b9fc21b24294a2e1ee928aab1f0f741c48402a88b0e1caf942ad997e5d4c08682ad037d4f0e35e883d8e861e8a2cfc3e70b3d10fe2d78fc50f4e1aac35e843e8f632fc45fa975b17650ab608683bd055a589c07296852ea61ec21b7c3db06de100a3d8c10d2b1e149e0838f5a855b031c1db83bd2ea60a1c3d88b8f1b4233b407882650a4e36941f082ad2e8220f4a22452787aa149a3d8cd312ea61ec49e183d517b14f0eac782652e7e4f0c40d86c717b23f242d881a68f633aa413297531e1a5cfc423881b11e20edcacb8b5317e21b341548203070e1ec4a3e8583286d1ec6406885d05960b345d083db0f620d3aba9d753197d5d76b868cc8aeb70f241fc886b10da47e491194370b06066aba9d7531a615d661cf8350aeaf1d143ce5753850e5d4c6c557558e8a1e8aba9c1b52ea603a43638e1904ca0edc1e4973f278621b407583f325ca0d6c0b68dd8a7870994b9f93c2aea706d4ba3974f04ca5d46b9f886d2c2d5d3e0da8e18ae9b0d6c6a6965b19f95d2e0218192ae7f))) (q (ReplayFast.packedGroup 6 0x565aad2c69104da0a5c14a86bf0d5a5b2c37283a92ef6180c39287210f7a16243d3521fa43e56dc99a52c78022003c081456f84da0eec1f0822b0ade5a14b62456f84da08acad282c1258e09b40e4922f07521894392975b0add4b1e08692c72d0b006cb33d595075156a6115810d2cce56a2b3dc61f2cf5574e1dd8eb2a43f179cb04921f03fd4aa690e92a89c6b0d8471a55b7802e07faac0c6bf26871d0c3d24341ad4e04340df812b2d4e0a1c1a096ff04560124a8c80e907da192c8139343071e451a9a1c12b050e51cc11593430f1e064478092e903f64f0cb425343845643fc6cd90c927ae07e4022913d046e3c52813c3ed044e568cadb4d9b846208bc89e8f1523d61e2c0c3818d2272450c840903f0aa20bd46cd4341ad4e04341a081be8e6b4fa4a2587a2868301241f390a9021a04ac11582872a3203a4b2d87792ba6566c1a081912d92179ca6f80ff24de1cd4780958128964ba497096db0a1a134cb7947358c36409c9a187350f455b2611581fb2cf63c02b42d6852d773e2c76a82371f354d0e34793432cf5574e02495190ef203a41f3812b04565bd4b5c839f02da574ca8a82bb25c95ae691896b8ad4f0ef4143812b04565e4c86a8cbf0256074cb8156a587c20ef4b3d861b0c321e92b2ec3710805565e3108721211a1d52097c12f2b2b1c941704337859a0f4419b53ef876a4fbaa85c1d318514fbe2d093eea5f316b429e52d985da4352744c1672e613a1e3a6938291530574b92433bae5622a40ce404980923aa20afc3cd2c61012614380491b1502161ee8eb28093012408681bf00925e24b8c82872e8209b41f495e907860ea4743808502be0e3ca7797092b29057e086850b2a150216150819f02560434191816d0a164b64858919f031e064419d833920ba3d1c8ea912b0252021431f815f25f20832743c04902560d8470c4049ae3206d4af48e872b2e0f74024826d076a3a22acbc1b51d0e565c69883d72cba2fcaacbd71900923a1aa85d2d9233d3a1eb8c95e91d0e0ed4a84880d23fe565c13683dd2572542aacbcd4b07ae565ca85c1b517e14ed60c8879aa7030f4cb6440498776542c0958287021a53bcbc8838b036a100c1ee93b5076a5654b5296a7101a204c40888450fb62144b5d903f1f2601249c09338ad770d7411c8233047e5aec67e53b5ab2a5a94406881323fe1fe408d84e7276a3494acb8bccad771b341eb82a905560e6408982fd2d761beab52d595019220349da8d252d4a2f32b53d5950282203469d96a717c15e5e1eb9596855f0f8c157579598aa074c66b4545a7d2512c97492e127be1512b8cd7032f1232fc09581d3050e031cb8c5793a7d2512c3d256bb8e565aeabc8c3bd2e970f6cba5578f859a203abc6c3bd29dd5e2e152910eaf1308ac09557418dd65d048c1578786b63762bc2c33303495e0e1d683af18f55e063b0851b0acd5dfe78e845f1e315dd63b0876b0d5159c632892a8acbf09941d987ccac8b17c4988545b87c6083c1ec85bd2a5a516c1a742eb907e1f341758282abd30f0ca85412b82563102a4dc551227104aeb38810d025606fa51cc3c30e6e1e9a348c023003a526a103d2012dad04ae0868207025657a41f5977d01d21b8ca8c96452eea1a441cf950b147159160868287040e04acaf483eb2efa0f0c1f5826d2cbd1a46136820f27b20dd4bba957301fa0e7c0f586912c895df61e19230aef75d6cbbcc3c307515dd610783752a2957a6af483c3040d5da60f5829890df0d6c437568b8b56135cb4584d4ae9b189c3aa55e9ace20434af481bead0319dcb4055e9aed204ac10382872eea362c1d897792bd25d34ad0577987920ec4a5585ad2b2a488c43683f306b63764b2d8ea6aeef0e34340825eaeeb542c103480f876a203a9bcc62726f1203e407970caee302e425054ab87da48c4a5587a8aedf008400d8104aed359c470c57438ece4c3ab45c4230a1959c6095820718820f84946565f87525d6c136963701d2546437187250c060b8434881eb0042004ca7ac0e3052952ae3569696a7e70f3c9f953b59a4a0f545e6520b8ef64c3a8fdc0df05293c36393851d05c13ace1c584029bdb0f0c36196fb2455364e35c96fb0f4904ae6208f0d02564a22451ce35295637b23d8c2dd069d14be10783e323f50dbe10783e3247904ae10383c302550d961e6920a84233c9c1b28fa082570dbc103812b245e1ae4103836f025648bc361810d2ee904ae095836f07d2081c13682870752084435c87b084230dbc1f4820704da0ea4918812b050e542c3d886ad0d7e0c1c10888a307d20ea408692cb0a164b64759804d0092433c82e91b30f4e474c29785ad1b2508461f4820f042248f402186e70c86096a337c19104b5084613682112ee104ae1b783e9040e09b41d49231025648bc14a86b90d5a07a4108866f114749d4b2f82be8cdf0a1c1f4826d07525d6c35f86ad0d721b0c918810d2b96142c96c976d025e180c109866f247a53d432594ef23aa44ac85891cf238259c44518459236508461f4826d041e4f6416d923d2cd2572a095c3e9246209b41d48287021a5da4bad8211050e0fa4136810d2ed25d0c93a82bf042604ac35686e6825709b41f482bf0752550c0f4824b048e0924095922b01c60084b4582e082574ed4095812f03255d0e086976907d209b41d482872e86) (q (ReplayFast.packedGroup 6 0x462a616cc2d192a15dc64c4c2d985a358c7048c3183a65a92616cc2d0d46357c70681d309d214148674c2d985a105c2bb8e0c985b439c2bb95a897ff30d4c0d867b0c32187c33c8bff1846544cb539581278635746fd8c8f1bee05040e980d10d4640cc9618f8297ff30d433d861d0c3219e43c58c732d4e56049e18c3117fe40ac6164c738f161e3c33c86190c3a30d47be8c729ae3074c86e852921ad31cea8996a72b024f0c6b88c731ada40ae35191da9efb0d848a34e5babc2479261ad81b0cf6187430c86730c3e19e43c7878b186932a68538329224131362da94a5254530d6a8996a72b021e949e187a30b5230d47198e010aee389261acc4d186a35d472d8ca91c8a0d840a081d301a240ac9618f7c989b5e54626857718a95e56bca836130423682bcad819078e6074c0f9795304315dc6ca581da1ba435c2948ccb2c5639e2bcad7951b416066c0c8de30aee37aac0cc76f303a6064c0f8d9d0aea3682c0fc1d32f2a15dc665581d873a0e7c2b288d50699606e3c586193001606686b845721b1605e8938457224160562c9858d0a79604e2df9410b023169429e92bd8b1e175258dd2bd1636137459252bd89d6139472251dba57a476aa6dd7d329b5603e1e9980d8b6a546ac05c5ab0a79602627484ef1621601e86791d305de467a95ec529236d176695e85d8b00b169c98b85d4b00743d422b90eab0030ef43d257ff8b4a4822bfec38b2cd95fee99281a4a7070b541b59382aff31d1cbe257f78d6e5a9a156d6a72a321aac15657f5877a589abf9c3eb0f755fc6323844aafdf1aac9be57ed8d7a1d3c3d5486784ca219ca1b4c49876a0662231cc4908de118c8a453b9844608842f293b8afd707e40fd800f0bca089ab4dc5a32d3557261c695c8917708f445d558187865602744c3751d1107b61c081ecaacb09d4ab2550380fa540aa8ec3d92a395036b66940ca947027ca514cf387a633cabeec3b12fb95fa61e683c9078e340abf3c3b703355f960ba9356abb3053c3a695d92c512e5e5cb93f517715f8ebef8a290ae2289ab14c3852c515f8600c800f01cd5f7e2ba857714bd4e560e59394afbb4e140cd5065828a4192bedcf1b045e4412bdbc61d2f6d5f662da85b70b662fbabebc62708755f562da85b7154534366798d132cea3432afcc0f12bf15f4e00c800f01c13e067c085ceafa30f643eb558d899a5632be7c2770d3d31268a6845b22b530ce6248c310ae230ca624c5770aea3122be6c5b520f95f2e1d8907c88b33c7478b84591e315f262c9858d0a815f1e1db8198af8b0f043d554a5a94a23d2a8dd51b0b9d5f0e2da92a2af830e8c1ce8318af7f16d41e6907caf670724bd955e7877e0a5caf3829aaf7b0f343eb53fd874e0b54ad84ec181c607c49fe8ec0829314640a4577d85b25df2bddc6b92dc55ee62ce88b2af6f013421c57b58762066abd9c1cd052d5ec62cd85991c115ebe9d384d2a0cb14748324807900e0582bd6c35903255eae0ba968eaf5313ac2728e46af4f187421c5201a402585abd2ce1301922c3abd1c3db07ba49aab4ec3bf2d393b2676485711d795e861e0948d0f555e7e2d784ceacef0b5cb3b579d8d621adc21d567785b259dabcdc3b1295d5d560e49754834716dc0d14a0daabe283206dc0db0055052616b8148a79718949e5506585ae4192bccc34b05855e2676080e2af0b341ca848ad4aefb1d04964577b87464b22badc31d06360efc0fe57558396095aba4d2232a795bfe3118432ab1b188cac65579976e5bfc5aa477387ce1dcc3d852818296015285cc073008a02aa7c0d28103493c1618495789e070b547c04eff9e0a3cac7818231047a3bfa795cf05047e08d477f4f039e0608dc85c4f059e0a3cac11682391dfd3cae88b822f1e553c1686d90bf04663c12b98c1a90325441eb9890ff220e08fc7855731ae623c7411a8f14ae6308dc119913cadfb5bf4717572b85ae051409a572582de15a2b76d6ed1f2556e691895b90751529643485ce80eb529459c406d80ea01b40c957198b6e0f2cb84c5cf2502069ab81ce270aee380ab7fc35f1749345627584e51a29503e1e7940eadfb15c47135285a3f247fc13683e325095bd6b8696f3a64a557ab6dc01b001e054ab65c7392df95b26a9e96b9a44a585ab54c3ed2d715a9e2d69754ad4b034435196a92a7959ee1e683cb17e957be06886a32bdd04be09781b0a5d33f5ca2592e909a5592e0e990d4ab6f16b484687a6903b050440e970c908f1b342de82cd07a6597c13288f11036211c3db9785055156a60e98d64ab4b05c410c835286730ea419c82bea43f186431087949b371474aca486f86ee083c9cb93d88c131894100457da5c2080431284ce825f04bc1d4456fadfe307c60b835b18510d161c1964a825f0d140974341878e21ba024c10d0ade01240df412b80ea18240bf4049825608ac024951901d20fb41a0857d1b35409e98181ff0c4a1e926cdc22b221e366c8a381912cfa3c9cb3d823722f1366e115822d046a4354b3d91788683012407495190c960fb4095822b0ade0a1c1a094732cb65bfc81383c32b025df490f8d9b0f1e1a426cdd0ff1b364322acbc0112e911a460c88f008adf04ac11582870682012408683e10776100c0da838b06e20644b5295a904da1a44ad2856f0f7a1eec2c486e50dc61e9ca2f83a92ef6) (ReplayFast.packedGroup 6 0x6440c380a906a20b14a65d1872c9e40048b280630c794be62d492ad8b821752857c40d081e2a1c90e848c950f176451149bf92be03c44df49c592ca03c44e24a618b7e15a246cc1250a1923361ee92ac8fe723343f980f68bb34be422a801f002e1764bef92f90322298446c822b25f2103c2068a87235a11ac0c3818d238a42bc82d8253049a600cc0b82ed26160ca42264a878456103c206845708be46d40c3818d049a429c82b94cb302d2366207840d11b129862ba8549300e29845388a86b043456c23591488bb3103c20685d8b03f16a4c0ec5bf0ba94cde00f8025266d5f7e09280aa94e31d1453852f9881a103c3994a71881a104c97c4a61afbe29c42b98a60a99b1714a66581b881e103433f80a509213e062db83d11f01606633f848ca923169ca485807881e104420684130bb2174c2e88594af570dacbd55795838a071c3e654cd881e104ca665725881e104c4ad94cd12c95c16207840d0d0a02a4248521d8ba6487253ac3cd07ed299e0548688923b299c48e8a7494cf15c4533891d89de029448e56f99466138c5285693814a123ab46c5c72e4948762e8921cab5b010cad656718e120a6232dc63108d6182c32d54fb8bca17bc36254b5821e022a231c05b006652d222cc46308b14e0e3a99382a84314fca108540a9e7138c71f54a589ba13a47384fc38b523f0aa1fc76b0acd4f2623e90f0a733393472a8dbf2cea2ef29c3c4e51d194c267388e3f146619a430152c380be4dd2185c04f0615474e324834ea33739543668e50a3231c243455135902e065a875cd771c05439e2079670a18f11bc9c3502ba74e13cc9d54fc3877a1e9a77ec019094135c60388045049202aa61ac50309f2286e0728fa091b7189cbff485982822c52330c6350cc1215e36687d690530f2c287c5b720f913061e085a9287d079601e861303c900e618696f880072ffc3c7878b08aa286c11586810072000c260885704a609348959121226a431c3088529302e01049cc91eb105220ac2a4929f10fa15ec21085cd09460494287485780725292399d0e726123cfa2eec7e11e25176e4139398898300e48ab803908aa13042b291908983286c23685db0982094c79345db8f162ffc50d80390f1e000c22b846d2396474c61a8f5489832ffc50d803908ae08ac29484c1300642bc2afc2ef06c513065ff8a1b0a5211b411584c105de0d8c84944c188aa19149c78f08800708ac22a84db25861764129824d23d615942a484c108ca46e48758733214e215c19480671006000c9e444c188ca448201cca1b007213042af845d0bb656a412691268bb73f0c23988db1e25157e895824d11b656a2260c039143608ac22a8bff09be1e3c3c584c12b52011c12984390abe601c8e9852306c6061c858455f80721304ad4845d205513063c5803910b2130422a85651dfa286c1158bff09be19142ed8473219e07249d386d50a460d8c178905d089610342af45db9f861e2c01c8859098211542b28efd081a286c1158bff09be191478481c9274e1b54291836305e23bcc225855f8ec2157c6b8860286c70ca41b188570bba483c2ed4859a3a611cc7e18f5489832ffc01c84550aca3bf41948a1b0456137c1778613098210e429183630bbb216442b88d7241e177277ed0b108e63f0c77e4d7189364b7a260c02d279100e622a8039098200e422a864529e513068c284df0f16191421c8437098212d496f8d70a30b157c9ff4039a7423e8450d919b221e5a3450d8253230a00e486a5185ad1a286c3c58bff045653ec8c293c906525a4aa7dca1b04a643528cdc24d2d19286e50d94fb008e003c22a919b2d1b3c9c2309164ab5356a42308473238156a67a3845d1e7d17662ec91c108ca46b2a7dca1b08aa003c8cd9190a0c30bb41779060a9a70bbc60ac52d182946468c89164a337191494b4a1b9436466ca52cf2708da455a984c46d23594b0e9618f3908ca3d1a961c47308da46ca8cdc4551436466c793847309be10e421b85ab22e212d48b291dba6764ffa8cdc4611e4d439e22b84611e71286e50d90e72323115c8ab45d9887a11742ec50e7a2ca191422a938ea067126c26a4a1b943640ae7e191649f0708b48874a1b88aa137c21b84390c8a1a2c3c7878b08ba061c7c1810d10f2286c00e9171296e1c1c25a818d0b564db4904858f0a2e4aa49be83a7074a0d343df87889f0745c426f84370106191434594fb0e0e13ec50d96050586443cb4694d323053df60db81069ae348242254bff8f1e451a46cd19b08ae46422ecd1b308ae470226fc8d909be2ffc30e861f0f1e1e2cc01915708ae466c2ec91ca8e6746448dc90eb214e448419482ef06c5177639985dd26112366322872f0cf24e3a397c4df17fe19ec30e861f0cf218143c7878b0e5e23647aa8f091e5e1766020852905de17649cc48d98f161e3c30286790c3e187433d8bff09be3ce4397c46108da43ac8dc919100660bbc0f193c9104a20a4191920f11b21cbc2ee91ad0aca49748909309214d31ce1778f22986b01cc5a34c2da28614a489b44df97fe30d4c0d861d0c3219cc30f86790f1e1e2ca8996a72b024f0c3d185a9185a137c63985771efa0d846b84f7d9afe105c351914e98e731cc6be86a322fd31ce1b0970489bf137c7be8c7889bf137c2bb8cb289bf137c1b0857718f5137e20b84df0a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x29342ce8093305a240c4af83cd1246247445a87df071125961e6838892bf293453f857114dd024e04980e8929f21aca5749319cae22b248bc5ad2cfd24363b78a2691fb17043dc4857881e4a8c3ab856d02aa478c4a74819876229d2206ca05002f06e448b81b514b210344db81bd149a005c5058017037a293452c898110ae257c1ea9705137e20640d34857837a2934b8284ef10ae25942ce802490af06f452683d501e2069c8ff88ab09de2502014c3db005117f62da94368bd713bc012c3d710ad007e800978b2305005e00f83bb012617ac00b80250fea1ae4bfa982b0bfa609c0dc88fc8bfb0eec0dc837d1d8217f247ec68103fe4b322fecfdd080517ce2808410881b007c1dd974b012617cc1ee826d2b1e56c21b3c5b52ab10a9e09b819880530d9c9b9401f94b20e2c1de961f054e06f4526859d071606d400b85eb0bfa07f40dc840d09b617cc014801f004a4e5447e86650d16122cb3e48fd92d223f4498896d01e222ca153c1bd149a0ef41c581b50bfa06e420684db13ae587cb2782a712d223f4498897722ba25b2153c5eb002e07f448b82a7129d1996332890d045a3c3a496c67f0f35248e535857114f5219e1db83d710cd240e2da85b314fd17f600f85f30bfa26541ed9279037206f452683df07c20f141c3840d09b6240c4eb96c10a0d240e2ce898b120624b442b8922932b0e1c4ea439b87b20e6a4c5c98b13522714459498b8b6a173c45588ad23f2488ca4289a3286e262a4a0c59d0b9d180695c92568bfb0e1c1ee81b90126007c012961f074206d4a5844118cfe1c4a206c40d037210422fcc45b238110360de8a4d081a288c20685d9002e009407389951f7510368b88455037a2934207840d091a5be499b96f90de218042fc85eb0bfa4c24272891692235f6c867490da1fe08c489e4093812623ee8578a4c81271b1cb3480930b3a5ef4363899b2cd2024c4a088fb121a16744fe85b50fae173c1c89808921b2444528890c91f7024cb34899b0d8e23ea4a0c0932cd21b1c0dc81b30b3a5ef4be889408127266c0498a23946613745114093afc64cdc04957e3922e266c2728a32adcf46cc8e0845b1e8d59a6049822514b952f626d85ce91f706d40dc88fa94a3166cbde49f983a63dea4cdc9d70125251e97e87bc8dcf0f2cb0b4467817a049a092c46708e9024e2fc85f30dce59a4b7384db215e29342ec97e3012616bc27b967f13f227bc4a34093a15e5b9cb3497e30246049408f85f90be61ba41f58505297a606c52885eb2dce024c0918a3313361a8c0688f9cb037007c00b83c304da0a5481482beafc706fc28585af2cfd59a68578a4d0b3a5f8cb7384db0d8e0ef42d796692cfe3f1435098330b9e22bc3ed86fd14a16026ab388acabdf0edcaf757e3837242bc28596e6ae0b16d42db8964adcf42bc5269669130253365438a67881e10345335251a44e069a208c411081a5b9c4a4c5af09a123ee2ce85b50fae173c1c883d9115a23ecab3894894cf299c24749bf937e248a533c5f30bd6103c2068a670919297e1e58388840f0d6c1d682072abd289e1bb946e94230ee4c184a0b94a213bc48b49ef8b3a60224c0c981071627ae1f089d5877a100a4c1d2510f392606538859d0bb253344c18a5f144e282c1d885b32e0a24744c088b50fbe547c1fc89eb0796596c4aa498394e25334bf18a710b3a5334b8285711422260c4ea922310da22b4a8f891d13de596cb2749d5881a5c348f289d50a5a14ac3a391b8b0330eb42cd8828b0130ec44144b1b9636138cc044225b0362964c0c822507e2173400f80252a420414b099829150d606e112981907e21f12c0cca5930362a1aa38c88b115d51161f59818a65703ac26d9718a43b5d2445649e587920fe24ebd21d2bd2275a4bec3c30f5110061f69472844b08940dc8400909347fcaaf4401a8e2089648b9445306e60e4112894e854f26dc4cd80f107aa09948ae982f27a228cc40f80891092288c15384f5045e433a112c025003e040c2f9932b044a26dc4be80f11fc6100410295f306e22792995c3e10dc2541cc0c82c326560e84af944018be6007c11285eb002e0eec20081fd1faa3fbc1168fe2b0731f14c1bc1b5140960d69119484a88b5114c1a8683015252f2c1ac5d913f151161de9444ad0f5a1c1a658338b6e253ac18c37f080560be0d380f1136d60b620784132d1960ae1e186b90f4950261e19408a43b13ec2d7921cb05319fca5e5325834a4c94b8658278bd617f43aa98258b5a608e35c945eb0331b8416258178d72550ac03c5af2d79600e3a397df87820c6ab92c40d082654462d6853ea8275444a094a1d8cfe1c521c1c38303ce0c724caca1d01a22652b49c36107f52476bf1840f081a173c26d848f2fc6103c20684db30322472b27c5b10b6a16dc2d99724aab313942e754cb82aa478aa48c74d2ab151c62ec89f9266f103c20685012d254876208840d28e142be543921d215e19fc52c521d8376487420885a9081a4cdc2688025002e524436180e0a66f176451192f9215e16a42ea85bf0bf217acb2786c507861e9c3f88017004a038c207840d091e020c99b85cd0be606440c380a90d1213049818295074e0e9413683510bb2103ca65564f881e103424780830b52175499b85bf0bf217cc97c86e7215e17342ec87a90f460e7c1ce83a10fe2) (ReplayFast.packedGroup 6 0x244c1c6881f11be0f2c1d683f3128721b49119625145d24fe1e583ad28521d141f9886d24465c3452148df8376007401181b702060054af480e111be242e2d4952b09f21adca1748df832217d42f6968309e61a2c4bc81cb03921a4240fc1bd1401101e20388de8bf70d644e781cb039217ec40f839d29de25440de893f06b60d8449d892f0d26255c2b98943015259aa40fc1bd06b224fc1ad8361127624bc0e781cb069a061cbaa45fb939e29b40de85fb0b8249f4a3987bf0d8e207c7c38a0c903f4be426d927d037a0d6440d881f24461f6c4f396a72eae1a8438486572cd117ee53681bb139e00540e681c9004617ecaf483c329e917ee48581bd039607342fd897f0b7a0f647c3899313ba0ed40638f2b101a47fc8fc96e529b25e5c19680eb213a26ba7c3c35b13c13cae1ac801513ce065409b94ba92ff285c1ad89f68bf7005401180e1121606f41ac85a9039600740e7834d069e05540c0818729765d542fd897f0f161e8c38481032d0525fe1ac81cb03923cac4b9898712ce25fc1e585bd2ff6549a2fdc015004603841ac81cb039217ec795961112fe281e0a08f628bf716a42fd85f50bda0074011868b1f0e1e8c08186c509e65a0a485c1bd06b2072c00a81cf121624a41ad83cb0b7a24241a6815503020694a5d8a0694db06f40dd8a01139e0eb41ce94ef078a281caf08a6c941b28344ee4a6d93ce49f41f1970d14da2464bcb89b8940f206c8ff922310d65d9c50349e7940e0d6cb8689e6940f5c34503469382ea1a4ab34c6fb1bb60d6c50956538e8a4822a5dc5a92d4e1d142a1879d0a8252ec95e527f8b8a5d0a3bfc5f5039617fc0e7834d06a60f9c3bf444d85da113493f564f8b6e16f475443258eae072c0e79515126637140ba89a725b60c944c4563d873a0d32b08c0c712cd573606389a4ab971d943af8a052d4d56e61ad8336ab6f1a94adb87bf0b1216443d483a10d3d56de1ce83a50f5256ce2c6869e810f299c04355a18eee4cfaabac35b2f1d07a604f81e904ad55ce37087c0a0cf1d4c83355578c8e4dc2aa7cb132a8313ac2748b30aa0b13bc66054ff858a294415f54f389de3aaa58cc2871631539616296cd14f5533600c800f01c552fea4886d52c5152d61249662a963053cbff54a585aa0dac18d548f87925b22a46c3cb2bba57e2821d01f0aa2410aa3fc3cb076247d2a38c2752fdd50d60aa81a0a81b4a1c3de41798a3a05e42b553958eee1dc4301539189b64be293ac5b72bf11fce06396c32909023e1369275057e48bc04782948daf1fcc36b537b8762594c40c47dd8fba046a258d47109614cfe2e287b8a66f16a42df85d52d4e1d14bff93fb28220144a72533587821e9a98fc5c10b521ef494387bea42300cc117805d24224dea984c6450e4a180a976c5c10dd54b36196832922194b16848832b20e9026e050809b0055431e3d385890f7a48c452c4661a6aa1e3cac8460b8c16017411b90c7118e198295fc75324114ace1e087472dd14a96ad0947ca51f0f0c51c95810f521ab430152878c961ea434a88c8a4fb1da4976525780f24a728cdc6950c9a180a017c059005e52d28c8c4d325c2433a872c67f0f254316a7796a7073e0e7442d87bb0dba2812084c769021142be30c9190855b1e14781877e802f005c156508d802e5e827efc0172c213c3e00b95b89d83005cadb4e57802e5b2a0bbc01702ed391600b963c951b005c9474a87802e5dd221fc017087d29fe00b957494f7005cae54a75802e56ca538c017218929be00b95cc94d7005ca824a67802e55ca52ec0172819296600b933494a3005ca5f4a4d802e53fa354c0170d5128ce00b95409453005caab4a23802e553a505c01724f9281600b948e93fb005ca3f46b3802e1aca4ebc0172919275600b9434938b005c9624995802e4232450c0171141232600b88c88c07005c301402b802e00aa403d2970bde128202dc05b0252201c4ca49bf968e003c98f49b78b8a1d9c3dc49a980e64e424d1c0470869266e872835104412656019933e93170d6cb6b403bac0a00ea4c0cc7901a235f24bbc0172eaa5a0231ec05f08c218f21fad2a507e925b6b2f886c92d33a8c69786cd1d3d258e8cd8d1692bf19143bf495b824603924aac5e50efd248e1e583b10b3a2476af0819a922f13bc83e472f802e0a6c14b80b3250d17661d383a1062d104e0298fd721de3f7a207c68f0c8a1cbc345440d83a60a1206dc01701aa036a047c0170c4a52fa01ac0352566023a112d4a529e63912049c4a309ba53cc7284017a15e293400b89810126258c8578a4d002e260420789230b6e1034112859d2e4a04dc8f29223115a173c26d94cc881f42bc52685b7002e08944c0840d081e104c2e2856902aa478c8ff88ab150e299c26d85d90b9d23ee1b592be90af0d641574017802e29622ecd0af0b3a293200bc01710d610344b28a5c802f17642068a5d215e293420791ff23f25f0c3ab885723c605542b680170aa628a200bd0af149a10342ce840f14ba47e4be1875723fe215c8f181550ada024cb82801714e2247445688b524461f7c8f28819026e0d640c980a5037d215e47d8093081a42bc5268a5d23f247fcb82885691f742bc526809314e225542b8895a87130f34b0b409391f61034049891707120f341d89725120704dc72d438994e22a32049c40d036e)) (q (ReplayFast.packedGroup 6 0x50347e4498d855e21aa4c3c4ef188526161f0947292e30f0c361940492cf0374b24495d87d60ea2480c901295d22a616688a8903f168cbee46ed8dda516237dc3b1079616dc4f783f90222480a2ffc59d07bf0ec4bdf43418762050472d429d8b6a52020e6c3c3302d00761ad962a802b00541e19231021a007440f89b8803b0f1400e8015078607340e4897107d2261c1a089ab07be0a7435086c30df625744b385ff2c6226ca4b3d631147d2576b188a3a8df7285c4d78a130bff16d4a0545fb8762396a1efc015021a1bea1a0c01501c30f0c35c97b280470eb448b401d802a0f0c00e83e12461007600a83c3073625c200ac10d002a008c070801c85cb072c0e4967d03220f7a013c3af291900762fd8a4913b6261401385af0bda17fc00e84db09de13ac5278a212c4e1adc1e087a309a6273c39584230eaa290c4ae957513c100764ed8999021a26141d8859d0bf6072c00e81c900465efc4d3839b2a320f043ab898d06824b94082952105ca259c8b886912dba59f21a0c15502da0d044c84999a90a031c40987f90236020c172899912f1276e4dc8a0093b316d4a4149878bf629224c2c9b912e125d62cc85ce92e716dc90249718bf64a224b5d223115a54da49bc5b722b924261da9508804f0b94013818d032224244b58937039607244b7cf7b1f1608b47c9496b8392259c4ba896f01963dec7b182ed1f2524260e781c926b9009e17280270bf604340e581cd039225c449b81bf1ec63dec4cc898512e6259c4ba84e52f7203ac4c3839d07820afc4b7896b05da24224c3d23107360f144c3497193b225c24c3c98512e6259c4ba8987075e166cbe6497185ca072c0c7818113b625c44b3897501965bb24edc9371331276601385fb021a072c0e781bf031e54524e3c52127cd270eb1696248d231a4433245fb8bf629524e0c3cb2c6117ee26085fa937307340e483bd052a009a4d5c4ef149d26960789226933b0de4b8a49978762168c0cc498989c627ba18bc1cf03920efc18b496186be0fda349c3790d2525760e581cf06f254524a8d45d0ba924ee2d091ec926f031c0648996926b0ec4aee47d9826e1f62499c86b10da2174911827b2fcd24962e0952a92331704a36490190d647fc8fc877e8f0b0ec4494477fa9b25b54a2a418383061e1417281b31249060e480878505ca060c1ac8375070206443bf8919124a25840dd8929150924be2d79534925316dc2ce83f72fba21ac43980bd23fe21a40d385cf01d6136c093491987960f1c49d4909879258aa480c9010f0b0e340c1477f875a0ebc4c642e583060e340c1838105c90e6e1f6923085cb009c50a810d002a008c070818305ca063c0c483590bea072c2ff81c9134a27d44ec95cd075e0f1cb9682cd1ef63e2c7b18f6d2c5621b419981410f9a28f49118f9f14d209f42d594850f0a14547ce8a850b7e540429f4325b06a21b2172c3750307072c00e81cf0392008cbaa8183031a252c0c3890912325454b4383532a5a1dfc1ce83e702020c5c4928325075e25844e08a8b13b209941cd80f11faa0b947f74919924a061c4fa81cb13ba5734b764909830624060138a1491ff21acb0b4183aeca1a14baa822b031a061c0e581830f16451c849910f230e412c2a9935a8307072418e879703922ffc00189c720c24352013c9e7004e060c1ce81cf03920dfc3a383188307060c01389e707b60f841ce85f50bfe073c0e4878111fe0df4b5648ff83960df447cc8f911fe4b1484048ff86664b3487f48f9a28a4b348484183804e279c1ed839d039e07240c1897106f60c5c0c697548307060c1bf83df8396072486a8f83228d060e1ed89f4804f279c1ef802707ba24d4499893704ca0ecc1ed893b11fe24bc1e282cd1f0e23e40de895d102a5212013c9e707ba0f6c1f083df039600740e48023004e276c4d389f7138623fc4c38951070e3e1c080892901e23f547f18fef06523f3417681831f8d23fe0e581c9040a074c85b402793ce0f7400e802307be06e408083db078a009c47f891912022424bcb892492130b3440d965f13492406b21890891ff06e401389e707ba007401183df02020f6c00a80e1123223fc4c889011211246600a802301c22634482890181e25a8a47fc1b913ce0f14166890110365e5c47f978d145e2462480c9e7078a597cbc6899c804f279c1ee8023002a009c4c489ab12024014bc689b902a603840638a06a00b0f744e04f8781462542795c6c7003d29b640a93f0945f0b341d9826510ba2034b86499d93ce0f741f083df134e26344998989133a5c3440691ff2f2e06e447f4a0d89ea560a4f3c1cd039e0ef41d449dd802a008c09080e09333072c0e489939f163b541178f7a92ff0d748704957a1923c5411790fe92a3072c0e494ea9297028cbaa494386b60fea208c4fd082124fe1528c6492270ddc342879891bf13cc2ea45fb836e252c0dd85fb1225207e00a802301c21beeaf490048bf7273c0db85fb103e06ec00a80230df6508c070890b127d1bee0dd8023036e273c2fd88df103e0eb400a89432bd203844a883cb0bea072c00a85ff039e53bcb5394bb22365d5c1ce86a10302195c1a693370f1217043df92f90d8e136c1f988710fb61bec5274951802a009c0a98a43133205040638f64928706dc4e785fb103e24fe1e58943127e54a44cc48df8376) (q (ReplayFast.packedGroup 6 0x28143de565394d21ac435296498ed61d842fa5643826e284a00ec3c7003958ee2d687a70f460e7c35e86ab1446021c9648a58ac33146cae356118d2e1ea2af5c6d92b6d577635f87aaab9b2284b634a078ef6281aae5c16f24fd56be27b889ca357154c8d553e784e209bc9f34953931a585a4a2c9530aee2512522ca470ae22912258c6210ea9101620284090b36138c2589536ab43108c27b981509a1564e1f69473148d25664ac857112a5292e0d08a4aab071b74ad055738dba26daa7ec3ed248550161c5892ca1a71b0c915853b21a5267eb0b899e83430684a0252ff86664bfaa55d7d3253950b62df930ea0132654015842f0a7d278e3a9922a834306ec0d049b58e2225ee39b89fc922b013490942ab8aa654c20d0c1b714ae245415581a110d50aae52f894c834325348ff81a113c649f41bc8a5b2f2e0abc4da41a1a3fe25341e5840b0812557c52385bf0342296ca1688852a761684a5541a1a3fe557c5238845136e51cc3b386c707d653f44da80f1055606841028333065225ec1c69008aadf112c94e85e5001e10daa9ac437140126b622593ff13594f862d285d50b1e1d14b53981127c21502a96c65125e9490621a8433001e49024d6c6dd11f9241e48389ad01e224e2a8ac4332dfe189c3d14a7993a65af453c54f587d6395a49ec76f127953ae2149496a9771a8438554af85aa57aa6e2c2d506d63712a55c5151489518e3ab8a68a8bb5b940d283cb1431237e2d388dea8b3069ca26d1ff10d6297aa17c40b0812161c4118817034e04440cd542d8b7a296aa06c0a50325502e24e8994a80b06f450153fd8b8e50429fdc3b925754fc61e087472b394f3e69980f117b54e5632889a8a4230ccc908538b83d619dc1305383946606c21fac3cd04ca0ebc1fa490187c6083c1608901074e0d64a2d49a581922694afc537785aa5f7a9aec36726b7496c484532d84da27f4b0c96faa64310242058862a63f16ac3a298150a7a564c28b8eb18d5617d2731ce630aee3ac2985c70924754c2626196fea5b316d42db8be6a59b173c2da85b717f54b161e4907c86cf166c1b352c3875e5efa95fc6b90e2126461f083bd0b5e2642954cf270466443a84bc5530a9e425a58ccb191ae51d36b83874d274d48ce1d19232a47b0fac91e528f831215b2943c4ef2905426e84b854f2135466e17a919aa0e31c64838519ba6ee078a85bc6210d2e17d200ac015216d29a600a8a689477005451d408f802a023a4c8c0151321269e00a89a6935700544d5465f802a197a043c015010d026e00a809aa1cf00548cd50c1802a4e52846c015250d3b0600a928e9caf005498f472f802a1cba06dc01501b5005e00a80169c8b00548464a8d802a4aa2545c0151d812a1e00a8e5694ff00548734177802a05da53dc0151c8929ae00a8a8c94cf0054543443f802a10fa4edc01513b5296600a8a7e9467005453d4a29802a29aa511c01514cd282e00a963a940b005452c46a9802a1aa24fec0151465275e00a8a2893ab00545114995802a282a4bcc0151409252e00a89fc8d6700543594905802a275a464c01513a9229600a88a4914300544ca466f802a2282301c015119117d600a86028057005401545ed80ce4c8218bc39f0f421ca2172c0531491072e0a781c9941a164c939401585ca00520c1c54f22c90386296803d151500564bc8317071a06440c781890cde060c2fa85ed0396072400a80e10d0e115482590d5221e424c793803d00ce4f3c860932d22c90c5e4bc81830396072412b894b031a0c5c00a92bf120919be4bc81cb039219bcbb252bf8392451c96c904aa56b0eb4bdf512d8b7e49ba860c979030609e40e48f2721aa4ad48ab4f49a1824afc896822f1e914afe11e82311e214ace1e08754a463166c7c05227870a4aca87bc3612c5511d606890f72a79049623a8125239e11bc7a3520b825200dc04a52039dc209fc7a8515d8b6e520a870d1f923fe16f487081a49e070efc78150e1a85a54c2864c3e92ef143160f59542809f3f5c0278542a16f0ef421f509d8b5e1eaa848d41f28c61ee2814c7130d2a1c52802c1f11fbd3fbe12f804504b13f8603880450c523f827c3c12900c21f0a04ac061015e02527c1c2e3060d3a1e22d92c29cb708e498545db80fe40a2231c4630472176a621c62b06152a2e0948b3c950b1d8c16e835094df16442c7910b289a49ca474c5d5031e23a2534c5ad0e8a5a9c35886a50f4e1e4c1cf86672592180a3a4c4df0e9129563cb80030f39293e30d86190f452926186930284335c1c269408f87c609b415f82190786023cb9189d4811f0f0c1f1826d098e023a0c5c56d03161242521c3a3147f0e14c014a178b8a285a51ec35b26f528eeae58745218928be1f183a705ba53fa510d0112c2d0be61d682f88417019c105439b87365a5a506c5ab141908962d692be8127024c1124a1782ea482a50ac5a53039073e0e79308942716b4b2941798b8e05e2503c3eb2ae528062d293fa93ef0f049c149f58b5e5fb20f2c2f503c9279e1d28a6e93c31abcab749dd89024e2a175c3b305d50cee1db833a86730f8c19c49db8ca656ba17cc3c705f1082e11a820a939f0e8c9fe439387265c9a4dcc3851d0d26ce1bc9762935f0f0ca55465f8b8a197ca389394935717149ca87bc934f17141de83e11321266616e87289323) (ReplayFast.packedGroup 6 0x6dc192c3251d3928361e186b93056560439b932c907b1b84adb946d0b12541c3b2875f13b225e441e44b3ab022812192c1bf1912385c59684b30649274eaed8a0d03925f4ca0544b3879a167487743259912274c70b84b3165a3a8cb139521075632f47ff832507f13226af489d294331c840df4a0f87622472390d22b039a18a41e186b7245e012c1368a3507d24c0cbbc95230e4227f44f6c9e10be9274e70b89d3165a27b42ff4a09a4b60d9a4e9ce170966274c7c349d9940a5fca4e9cb2d07861ae42ce89ed13b20734136922f00964b2ca2289d293b32cb44ec94e5165927664f6859d0d720f0cb2a958130560ec439b932d13b228a450c49d9acb213945e5945d1a4512ce2598e9c8e4720fc1d683c904ca5cf4b2f44b3965a12cc3918e2d201e16741d88a088e4712cc59684ef1c2e283c39189d91d45283eaf484ef0b3a0f7c2ce84ef13a73a14b129223115a274a0ecc1d703b2395a259ce9f141e2cb470b96870df62f5c25996a31d4112ce2ce83b109de29ccbda881324461fe4436811707f203ac1e392e502da32242598dcaad4703a4a8c93c30b095a1e50781bf1d42560407485852a31283e70b8b2d141e32f42ce91ef1a5d283e5078ea0acb329144f796311795283e70b8b2d2bd239b40df965b141e58c2b23d5811d8228e452c87652fe555360b1888fa5ee0032421c3cd0b3a47b2391c5ff19a916163af8a5889670ebc277859b01961a8caa695370b0a12cc44787df10861c8aaa6c3af115a22d441f87df0e4755341cb96168a431c8c098c1310a41564e35f86ad0be955661d68958aa4b13bc2ce8a64a9cb351cb1f8e8293a31a041c68fe90f3a27443cd54bb8ca61e22392c3430e4a5b3a37ec6a30df952361da819aa8bb16dc1d8948ca85f49d48ff88ab0b6e166caac540f885e150a990d06309294876ad692ca944f05b4a1c8769144d280e1e68a02a417109c2694a0f8792283a877d1ed1979438e26d84d49fff0f246974f87965a03945398fa09caf1f442f14bef8b6e2f5a53ec107200229e68718bd694e703240638cb094cb16dc7ff927494b713bcb234a578d021e52122c6570489292e1e683cb17dd248e1e58922948f262c21c41a183423e1a04ac1a101291f560d087d48f9706843e5400d834200323e1c1a10f85178e0d085e29173068445c47d183421f423e3c1a10f8d29161e583c916f528de1dd974a946b0fa435d83bf04da5514877959901be27f4afb94e49463169c27992ac94571234328958694335efc7514a0f878e33ea504d7bf1d8d280e1e48d4893f70b34a0749ed89ca39b2156d599055904beb04812f2ede0b824f4c4ef09ca3a024efc6c72975274e2e785b51d452746b948653041e1e22491c3c7173d1bee37d8922939713bca8e497f83a625fa4d3d1f92cb1267e1e18e56931f0f84759498b802614824acc3cd23ea50da4a6c3850f312516bb588ac927b167483e492b87b247fc8fc833110b907e60fc93e9009d246ea6c891b2f69248690e95369237068490591e4903f168c1ec881f2a4a5ed2483c81b11e254c4b72875702aa00a2202c6512d0d068652b890714b60684200891b127a292c4a28921080a28242b88a0e9243292c4f4857113d910161d8891b1256292cb6b835b129a15c44e884052cd62992202c91b14960ec449596d706b625342b883c7133e292c4a685711242246c20295e91469101652584050d4215c4a8989d0929b248452589d314f2544cb3585af0d4229cc2028a36928b596c0d04921928a292a48dc91b1256068449e94ef2cb6005c92683ab13be27ec4c589ca92370684525891b0b66564a48dc921123622b2490ca4b0b3a06842e7953709ca28ec0d98920925706844a6840112552536436891ba446246a4a2c5b3148d06860d0894c927b06840da894c9273028c09344098b8a1022205c5c50a2a16b43d187a90e9e10261ce89ab293a1efa0d0ca4b0b6e167499088ad0b9e102420585870fbe068452f8a02834306e40d04927878657a421996ff0c4e1e92411c62708650686411819f149606840df8939134e26142d7892709ca28c249cc90714b5208e411892b948a292a487c747121d208e52b8a4b0b6e241c2ce840b08125e342c3932110461f7c40b88ad0b9e246c50c8a7d28ba0ec41e583f723ca15d40aa942f06b204dc515940d1255246e3a285ad14961674a7796a7073a0eac0cc81370a861504311858f0f7a1efc34a8a04921f0f04a52490794ae5b54b608a4b0b6a16742058409293222b42e781b5120e24e44a283d9285e06e44878577123524e6b6081b5127a06e449c493dadaa102c2048a4b293223c42da87572a621ecc4ac83d3127924e6b6096d50716292c20584090b6a5a8c40b9499115a1e5c3cd892d0e8e19b400a96dd2a6e0d9c4904907ad8206d41c58a4b081610242da9499103623c41c883b5076e1ecc3ab87970e8e24e44c794d924b206e448356dd93965c3451a56d5af1a5b02b66c7970f361c4439b96cb8cce25e2b60ca031496102c204949910da2592b56c5ad11421e8ab51ca4b0b3a102c20485b50b0d5a5e5268352ad0f49bc229807925c94bbe3b494490b1e5a0497792eb0dba1b644bc883d0be95a0616e94c2acff5a54a898747070a25e43b58796acd75af4a8983c10e8e162c2c486b10d4a431c50283a30e521ee436e8978acd3)))) (q (q (ReplayFast.packedGroup 6 0x4d5c93684451d814cb62ce86fb1716521c456932ca90f488cb1293f9abd235ea996c5cf0b6a10046c843df87be2c1c99683df16654cb61ef8ae9265a250cb2f8af8a65b21b4911970d265a2caa503c5c5140d4f8e5d7970d17094cb628a85ad07861d145098fe524564f8a1efc5cd07be06fa968d70d1ac1397e0788d08935f15ac2b381732711249e493948687bf0f7c4d785ad2811249e3b5932c87bf249c1ef84eb1ca5395e714970d1ad50f7e1ef89272e050f7e4d783df07860fa439081cd1bae5cf492143df8b9a26bc4938e5707861ae41ef85072456522c9fc97450eea5c543aa80eb2a365dbcacb86291cbe054c96880bd00da0d643fd53f9a91605bc978856d0a364bd43aa92430c524fe21efc9af124e395c0b783c30d725d8c766951b2b2e162c2c987ab24265e7c1ef576387be48ac2d7974505125e7c48a84d49caf53f472b951a924f249caf48e3e924f173449395e90a0d5c8e7808c24ac3b4a5c8e7d6db0325397eb0e8298924f26bc20085c7141a249caf49409305616742c5816f25e215a43ab878b27d6049472f4d9b933a1a044d949af8b9a1434aa08d9b02de26bca4393fd0a2a4fac328951b29fa5c5492185e907d23d1c343952308ee473a4d7cd9b135e5c0aa96cdfb2e1a35724d7cd9b135e57a472b83df07d2546c9214e578786162c28d87a71cae1ea2a8dc16f0b8e4bc4a968568935f26bca7e523f8c3e1a1a7c3d0eb07f526be0b785c7276e1ddc97a85690b1626ba6cdcffb2a823e1c20095e91b3616746fc85771c4a48fc0128d0a9f0f1004aa095e91b363e1a864c26d2191366e0b785c704da0fa492197792a365d54bf28d9b0ad1546e3f0869325ea17c43b5817905c13e1e2ce97231f0e546aaa0d54109de3942b91c5772e464ad491f5755835215b2ba1d1712002044c793573d80964b2ab91cd7d2c7e33aa1efc59d2f525c8c1ef951aae4713acb91572d8d725a9ab93c4e514c95c9602388ee9ff705bc1e18ffaae475c0c2bb8d97256a3af2b8ad4fd1d9a1e027eec39d1fb95c2628d86aeac1f0eb4b86835b2c1d57761e187432bb95c169ae8bbaa6734ce40c94e5f9cbe546e7028d1d2c7e392291fce7d1c5258fc6a04e5f8b6a48fca8d4d799af2050472f56f98ece4eda877d0ef01ae00aab76cb3109c62c7ab74c3ad258955261c09548adab16dc54d495d84da2572b67c1890f3525a6b67896915515b3e1b0835f15c54a0e3b8928305c2582486052838bca17a42f382e125053ee62db97089e8b3ee47a2810f20294edeb67856ca6035b549db9300adbb09c414d56d58be217dc98056cfaaee4efc97242df85be518234dc69b2ee14e1e2779386ad8310ac02a51f783ce47dab4ec4ef09ca383ab43c4e3105159a659886cd15b5597ebf287e10d2521d61e688ab10ea22d2b2eca970aee2a72a57c36d295d49b62c5926c8d831a7c2fa46af8d821abc2fa50efa1de00aab2cc6ef0e194b063be87752581576e3a3922aab6f13bc2728e70aa471bac4b191d0a9eb02ec144849f2c9133ce1e683d719e5539633686790be951de2728e74a7070fa49c1545d8a3615aaa05d707260614f29dbc2e12c113feea438ffb1fc94e463b09592a65b1454543964925fb10b4c0550ef938a48d2807c6cd1ce138fe27584e51c7d3ffe2da83670b9e13bc7384ffb8d7e1ab4b244f8792c65ef2751c51b0e513a4e0ba88fa9d0b0e040f3809928ed29ce0b98a729cc313bc6c04e578d7e1d526ebc6b9245d372e16d97789b3f12842fb85ef0f0132262728e06973f16642cd8bc894fb13947394a798a2a16aca124a7382d200aa52dc447091d292e59384e3168125a61ad8aaa8a4f0c941de85270d7260ac525898f12d248bcb0f80390399263e1ed965c92d3149c4f48a5b131e57a42ce8b2d12d22cb4af489e91496149c52d898f0f060c94c1586b9077a0df4b4e8403074a0a6ca669789044200840bf88f91b9623e467d942f173d296e19298230b1260ac1f089eb1f921ef436e837125f9292e4f4898f064a149c35c95e90b3a0ef4596928d074a0f8414b81e712d33a0c27289692599263e293982b064a1ae4af485cd077a595451b8737131e3acc1d296fb0d021fd438a95bd248e141a293cb2d0b9a57a4293958a93d306d419247af8eae1ebc1614969915a488c4848d9e86f70ffc1bd93b69247288ca8346fd89de13ac730452794b627a475f4325864a1bf42938ea10d6e13e49e197f712166014026908f0871149e6448527165a385c52596311cd9149e59683250dfa508c53980e51232322453c85268dfb1bf474f48d3ad4e446c35589d48dfb385c37e8c8911a657a44b48ea107622cb465e89231d2653bc1d0839d14963a8c1fc8bd7257221aa491ca4b1275234e6448e17165a1bf419285c1124629f472b94670dca4e4436386e31bae5ab446988709caf2cb470b8c890dfa0c94af489231cae375e52f8bec94fb29f45964923abd2170426093c324fa0ec44918dd707e6395ca7796a7073a1aacb344dd79b120d6c6eb4e5790da488c65e95271d25280e4ea879692d32cb44b486eb020e29e47fd46fd9d3e385c1928b2d1cae39b419285c11c2e2cb42738a0329ea519c1e186c72c4a204c3ed86fd1979395e7369631036e292a522c3c329dd280e5968e1714062914b184a039c2e0c942d48b2d1f0e26bc50196309913) (q (ReplayFast.packedGroup 6 0xffcb22837d0776263c0c4856d0c9a1bbc35482712c125d4414d41f581c60df42e683bb131e431496b9005283e17141f087bd0dba1b640c781890ee2430435487150a0e07d42b4808109221474786842b138907d62e680e30776263c86285c507c21ef43b886dd0d521c5428386d921824b5c802941f0ab2111c0fa974f2b2a0ea41458691188907d6b16829903ea5dc2862c3bb131e1bac1f0840306fa4a0a802c3bb131e0e1c20183a507c21bac4769645218a2944bcf93112d2129463278a51200a49e2bebc3bb2af6100abe8c2532e855a361f089aaa5070eec375850b0b8a0f843de96832e9e4a0a988c9dd0c9a5a32476c8ed0c964c42aeac2712ba95f3678c810f1f2d5ef67fb8f1d021e3e6abd9c0ef01da1f42bd4c181030e015453942c78dd6537c16357a18f521e942d6948aaf3f0e1c12f579794e6064abc7c21b2ed94e4613683bb27215e2e15d8352af131454a8857118c325c42bbac4450c8a15b298bc589262d5dc61d3813513891ba699486e8a7631b0c91593b105315dbe2e2859ea54f124c247861d254d5db63be8352adbb146c3c046e9adba1ba2bb2c3a704e20d44ba5c7750be9266628d8998a5ab4b542b4573d888e0202b34c7e127d60d4a4ccc775133148fe12f923f04ad56a64e2872ea5af038c1dd808525ad4e46929973d052d4b5e07183bb0b9a5d2caf4966908060e949c896550d7260ac14d96fb299a1a04b58879b0a0e4b5ca91c0a92e714e4607195e9077659a420183a50b9a2614adb850b0dd656a49c8876b0cda191ca915391ab023b042c693910e6e1e7c3604f2b97be03c469b4c0f9e561f5c60756698716038a9c8c7a527221e5a894c48d2252124aa91d6912a4556ce3cd96690f3946763b584df0d1544a602397d6a22b433c88a823b045a44a288ad19d04624452ad4d5810f363fa43b596492b263b0413895b2aa4756a4a9157638d5e486aa0bc26d0776505c9295755820e5be60da80e289af16242c884d6ad6b17a42f8868a831711140c5879a9e5729945ab83d71e555a3638990290ddd3cae79587d6acd318a4b245659ac921e6ab16c29b0c4a0a52b0ad76d0d5d3c3678683a8ac2303c43668bdeac1f13bc2728d26a67f57ac86085f50dba4cfa8d9c0f117b9299e340838d0e1a299c3cd50c58d6a179c2f290c52cb124c6ab995eb0be9038e49880e31c3917e60928f4723661a1c32385f8a87f138c01240e381c647eeb4a87472d7a47ec2c585890ed650fc3c9844508922302b01c5c702de4e0aab3c4eb1bf1419e2d69066a92f13bc70d4e5f9cbe2eb2a43c48d008e124aa23c5c528d9486e1df921aa5030284940532d878e0f24569526784e217d28fdd5932a2524c6af48930974f5ad42b64931974e24c459950e38ca2191424949038762240a5d3c0e32caa2e9a802d4cd05352e9e2e680e3070a06fc0b790650b8e2e9c13683e92706490c0a596032e612e9e2e6850b0b9a2e9c49896ed0dd647447ffd66916692e9e20081be92bb14542b3807d261d24c62e68931037d252e1e683c7174d24c6071894b12620fa413683bf2b3255144fe82c1146a0b14af386a90caa194cbaa493192960ec44ae89311ff61ae41fc886b10da47e491196251ce616bc2ce97b5017a0ec475797c302de1d5c14490e32f7d3fee1e683c91a6d24c64a5893101c525764a5965501c5252e071895d129657a490c8ffa92973ffc4ae83b101c653f44a595b701d639ccb1695089fff038ca5784012bb63fee1d8859d1ff616d41e68fff122e22b4ab38e709ff739d4b0a8dde92bb57a44ae4dc58c8e15b24aec59d12ba37147fd88ad24465894adb8e711a3e009473a4ffb87623fec1fc83cd079235527fdc59d10da488cb128ffa9b8b038c6e2895d076240141fc8d01878e0f24680500592ba21b491196251ce525761d880e3295e2574bf4903b01c652bc4ae97e90b3a58c47fdcfff1ce9257607183bf29fa565c965976f0ece55dc93397552df2111c32689c526520a6a4a5c3e904da0efca7e895d2bee03fc07e8a33200a47ea498c5c707da1ef407494470db243021efc5af1c89038e0718b0701c62ccc07183df12965b54af48a132e5a2c7c09b8b31126254da4a5cffb07bf038c5748b2b075a5c34911886d12862be459993572d7e2cd2071c3df01c64cb4a4b9487175a16dc2ce960f244622b44a585ceac1f24246248e07026e5b424a5cc8909de252c70d5497a65a038ca438e15175a1664b8685b7101a488c8ff88ad24ea173c68484ef1c3a283470d5487a65a038c70e84011c3e4d74af48e06a65b3584071d32d01c61bec5ee40e387be4cb40719487292e13bc53e894b1d55525e1d884ef14fa3a64755970d0e424fe69118d3510da2792071c5cd01c606fa14eca590cbd038e2e3932d290e038c14e851527f10a762ce8e991d5e0a74b8640e38b8e0f7ca7e83c32c1e14542d6859501725a349788651088e57a43b88105132a564ca4b842901c648bab07d487265a42a474c960f1bb9521e9968d8ea7f30f0c2d685952d1a4bc43288a0bac22282a996d32d09ca4fe437d95e9178d4fe69fc84011ff6521c1e695e909ca5c561a08e6aa90f57a4a3b53f989ca4fe2996c5cd265a06fa9abc5c528914cb699683df1ff616749ab85b526ba173c45692232e1a57a4735535788023a6cb86922310da250c6ef876f02fa) (ReplayFast.packedGroup 6 0x9b41ee83bb0d72375c091982b2c3e4e44beb974f2df60ce41bd56af81a25abca9e496d87920d6c166896d2e5d5fee2d180d1067658aa1fac35b059a0fd2bf7c5a32f695fb61e187ab2dc65beabf1c3c30d7e186c3d557dfa08614ac841855322a9372e13683e31b95582624a8647091d56f62228490aaab1d9c47e519b95ee13bc6e746138c26466a3e0d60f15b10d5e1f387c12aaa0d5a980c4ef153144d6139802aa05357aca04982b2b0212cc2c4960894af54f46474a4d877657ca491d5eb0dc251b449185890d62293c38643778d020ddc389871520521ac44ea87950e6e2934b94436d87821d1ca89836d05aa1ac4352883b13aa295a206c6a10819225689a889483eb28dcc158737141a5954a04858907861ae495f96b10e2a56f46c981f50c860e940099300afa3208447a9380af9f0da4b4753f789c64fdc49056098e6e1ee436e85f4a7ef1a8c9fb50c7877e1d1ca8995810d5a431aa6fd6d329bd50761f595f704da0efca22941d01f22324a5c8f0ea577138c74f4d0384e64aea646cc8d14da340a0bbc2d507ca5de413783bf2c1205dabcfc3a707420c6abc5c137121d0e661cc82f6aee354f456156079b2a5e346d347af841e1ebc437417786da1d1cb0396ef13aa05dc9b94d479a725e346a357558d721c3aba8d6a714d21ac435289d4869f1e6c1a8834f0d02199caf15745a7ea2e9201ac05900695ce6592947d19695c4e2d694a108155be60e98abaad871a8cb6156ed8a222212486c3af075a2afa0bec17d12195b764648dd6ad870ebcb6483972c15530e28d94c2ad2304f409c8094ac4347e48ff96e50efe0554b1052bb87c64aeab46c0d1152156de28086df2b6d5a161e68bfaaaf703e407d802a84a30ddc10780a72e71048e1de961f07ba09b4c1581cd1bae1ae4abd96fb04a2048aabdc6b92af55a06047811d1bad599e2718bdaaca7595c015561189c6139456f560baa7a0344b6143738ede0dcc49646d98b6a2f7a354c3070e1d048e0918714842b0d441a983a705b60b7410b82150d521b621bfc3bd0e8e544cb2a8a1106fe0e8c41d55fb8e8e0dfc3cb4e6789ba138c73352d5a5aa159aadbc6690e2556862729004aa9f16dc4905541aa7a2b1aa60c0c9298153ae06480d1159d4e1e2d694ea991332245834f2b9e562cd2525d387149550f62d595a0a33b4674347540faa82553a188d5b72dd90c0e1888302a7f70efca1e530b829a503a1edc3db27f53f8630c930a88c700cc231424984923f824a5c3cb1295375e1e18dd6941b5954506452780ea149aaeac7632d01565613693d892670edc4995533879657ea226c23b08992cf601e8b3c8fe70edc3f955239c9213a4747547787861ae43d554519c8e13a4746543f87920f1c67a541787920f2c5c0531187920f341e58b82a5af0f241e58b7ea44357ac1e09221120a162c3d286b112f24304ae352d3a8ee2cd2954ce0709ba37e2945d53d192548861e089050f4d48462718e1aa3a3386c2718e06a18b54f464f5091819e04a404a480190020032786c5b7175929b61e4961694cf009470f4a51aca65a9a466c50114391ba646492208db3232414d464f876e0b34536460b8d9a386a237c49f2f9d038e237860a80eb038c1dd8075036a534494588cd0c9d167e2e2859f0ef65e2a03ac0e30dd2609403a462981521a0cbcf41f58e2a1c44333971f2baa1bba03ac0750dd25954862407583ea18a407183bb0dd2263c2e6982330562944ba286d9074a01d46c946d9880606249364075877660ac9d486b92f421b6403a4a51b0561ae4af483bb131e0e2cac08eb30e6e0e946c996b114ce294428346d98dde582a314c0e30dd207d41dd89850b8a3f24af986d9070e3c34848982b0c52186c7808ab88dd307d490886e921224742374c1f501c606d43748adb0dd6041c00f528da552451a374c0e307760f8490885c50f7e1ef432582c70bce09c4201932907760df43749713052d42462e290a921214a0e11e90d4a4b3166ca1f521181c607d494683e123a357a4b7691d094a32944a9151d1a3a2166c58f51d195b62cd40128b308f631dd43d851b38daa54cc14b50c583ea2cca80bc63f242140165a184e3165107d607181f5200a193cb7c94d1119b233403c92c729d2505a466d25903120eec4c794d107ba09b42b692af2ccd193e92c83dd04da0eec96988cd0c9e0cfca68898f2d8a4974b42856ca00b07d407183bb25151b6636c968c9e1b0eec0c895f29ab316ac216853e981f088ca0f86490e191fd6178852d1ab107d6af480e3036a07d4a2892d7181e1fd426d92be8feb4b5c0fa80e328a206d46078f0d200a1ae43fa848b0e21401607183bb131e4b5c0fa9451036a303c786810722e25944a66982330561fd42c58589168e19a4ba98566981f041c2e6850b181d3c362e68e3f0a0e45c260dd6dd0ad9303eadb901723a24f3cb088d3491db46cc69a442baeea1a220fad75503e90ffe33b85f483eb4b5c07183bb131e07d4321932707fe1bac47686ef0e0e09c414d829700965f44ba18c1b2d210ffe0fa80e30776263c2e683e1080606441be92830db25a3430d982a83eb038c1dd898f25ae07d40c88403030e0f8437588ed262215b20fac0e30776263c96b9005283e06d436381f50806441caf983c50b3a5d0c26d8c0e83eb173407183bb131e431496b81f511da))) (q (ReplayFast.packedGroup 6 0x5544ded75913792a060d289d98b763a7221fc3eb2786276421f839f147e2964a3885f4947f1cdc42d4a0394060ec41f88a3f019d27662f786e513b128fe09b83cb0b5e28fc53a96bd029e3ad42d096b9033129d6bc38d8a947f0f2c1f98a0f90d647fc74e955f1bb1280e501839f0796585c74e85bb07ce0f2c43591ff034a0554507835906a21da47534a0f87963a742dd886b23fe06940aa83e7031e0d349b7949a94070f2cb0b83f1019e16bc1e5886b23fe0ec409b886d244658cc0d28155031e3a9c4dec3e70ed2567454292eb2d2e1ea24d5c6ab0d7a288a4d3d64f075e256475449a18d7a0f7a4bbc26514da5354b7b471baa8e09c439f89768cb3090c06786b91d4e2914466982b0e561964b2f8e952aea376232cce951c9e15cc74e45e39bde55d475b42d3811a316213ac1b317b1090e067824304ea178c1698cbf0e362684340838d0cb21d1c3ce49a18cb20e143a39513244e1ac41d183a705b225e44fe941905811f461d187cd874e0b64a7f471b907a067c38d80d1103e376238dcda517ea59fc76142d384ea090c06785e305a61c6c645883d19b6515c3e642d38486033c2f1827505a620f4a2b87d1036643dc5a947d1907a5104340838d0fa256cc7f485e70d4a275a3e8c2e313a10b4e067824304ea178c3e882e3107a168c06897e7101a47fcb728155134e0d64169856f0d0226844e849a7907a515cb1549a1ab66528c2f382008fa3067c1d6883d19b637bc166835b17ea1f44a9e8ec32882204452881d110a23adc0a082f68bc73364b7985e2931b57aca83946d0b12180a13ac0cf048609d41b68d8b197e1edc49181b30fa226341b0885716a51f46b3d90f718b11ede0518681295109d606782430fa2268466c8923036659ec1f1962b06b2368c5f983c105aa16f4a9e880d23fe47e4b7294d902aa03ac47d968f28061d5c10d87b70d8e0b14a4982752c8e2414a5249a199b2248c0d9967b17e654f487b880d18ae47fc1ba9736931b248c0d9967b2c55253e2d692088fa3248c76746e9931a0fda121c0cf04861ba43e88d4e915300ac4ca93868fa331ac1e696c88f9b0d6c1d688a907e633444368a5124465d72374d48f197d19660d98b8e8bc706cc5f942438bc61964635824319da59ac6a6424399fa567c121835b059a0ebca9e90f7101a204460691ff10a2557c6a186e91a7605046a682f703a2510232cc659197d1c6e0d98b668dd357ac37446598bc6567c32c46e9ae264cfc4d590c10e7a5dea368c0a32eed196613283af2bd619641e0966b2c5611d4b5783592bda1a840e880a30f4a098433589048cb30ebcb1596af03a20b4a2f1d2ef1d4d0b4e2b7944111450a8eac19220848706cc5be40cf819e39ba0a2c3810dd205149fd41d58b46283a067ce19036628fc53a80cf04862fc41d88c55079a5b2466b82a31bd659d41af96d703aa3afa151d219129e0d846d0424383662f641d882a1079a0434121826d05460b4c1bd83590ade0fe4435886d2572488cc01437b87620f3440c886d2f2a5cd2169c3cd250a4eea151c10d0542090c1d882a32bda2a0cb9a42a3929e38d490c8d8a84875b0c1d883cd180a26841fc973510da0d841af922319b231ec645978b132d075643581a1934e5882067c1b3021a26f45408bf11a96003462a40c38e8e0de4501408d87620dea006c3b10b7a0f341fc973310d621b443897ef132e47fc8fc88390186033cb7281a728aa54c4094806103421b4436782a3054a1f4400687e30f9a24ac38d85e305a607541b082430482196404649bd836604345ec83cd0b7a0ec41fc895910d621b44de91ff24465b940d397ef2122265a53aca3f14ea3b2cc0b81b31d4e168c742921f171e2e844a1835b10d64dec8fc813702824fd45f08a1317d1487e7429817054204346ec8d8b07620f344a1835b059a21b4b9a81c50f993a163a38e850dd2487c1c157358b7a0ec42d183cd10325f74a99937b10d6033c09491ff012a069a90fc0212c8d3b2e1e681b31d960e3490f8cd717e203442de85a32fce20348ff96e5034e05540759735103e37aa765d21f1d9529d651f87ad2e8129761d8895883e70f0c1368297245e0facafb81f314ea2972c0bc20f1d1256541ba98169c6b38d462b581781f603e40f4802a8dd309b437458118ada49b487387a8b0131de491f5647828a052c0155245871a491251fce191d5206cc51f8bd88967544c3a383850d5a12cc3cb4a3fb01228fc753546787d6591c2c494670f7a1b8c2594a3f948a0f2cc08981728e61d9c1d183b11bb23a5451f922310da0fcc1ac835b0f2e1d1c6c54a3f932e5c3409b8a3f1b15605e5228e9d1bb23a54aaf96f51036362c91190c7070a600e4cb83a3026e600ac08d4490ed24bac1bc85891d82190c3cd46e99d0a1ba291ec26d07d60f0c047811d245e58b4263959314b2086c91e5809a43e3a92b89c5152e255f5e1ba9734ade70f2cb64521fad8632fa83ad4490ed24bac1bc858f0b121b9437195d50bea1d0c90f87a28f3f062483a47298b161ab4ac9879f09661ca25facbf51bde336cb79953cafa3034464c48019002050a0e3c1c5038e21720f8c1f100555bb62de96ed2a755d86be8955e929f4a144a7496187922582b97c4fd2ec14e4639f897890af54f440683cd10ae58aa9c2c9790f510deeb86836127090ce63ad95b88247) (q (ReplayFast.packedGroup 6 0x2fc46369485244622b42d9859d23da173c2b883cd2c1e34f400b8d5297e31d1c1c2836d2cd6601cb368d152fd216cc49ec3b112792fa62ce967f080252bc63697e923d92f365e6859d23de31da5f0c2650fe52f361f8859d2c7e47bc5e683250aea33043a38385300e59b46504bcdacfe33025d9c3c716fb16741d889168ec71d8cb8e4b6787f221ac57ac57123f22cec9fa8afa94530e14b008a28951313942b88e7c95070fb4863421989f6037435d821912cd2a06280849494eb14042494a5b8b564022517c3cb0119283e9ea91069407433ca25919093a3059cab849bd873e2bd24dac013001e05fa4b6cf4108be3cea430c051086d090e06c957c819f090caf480ce90b70e941d383750699033e0dc80ce8e37025c2808a5a843f0e941b5817520ca5eacbb2821f1389196635c91f701460e0438d9412819f033c12186592caa3a9a32cce191b161964737484d8f065d4c32893fc8f9716b439e9476819f06e4067465f8b5a5fb2067c2432bd2033a2f1c3b704ca29b4435892b04910bee1fc82498b420edc435886d23fe488ca6c96e52f6a066403080cd01820bea121c249048626f42d786b72ff23a9a175c8610f950b4e4c686530585090e1248ea703720b4c64c82430d6e13ecbfb88f32d62216a121c1b905a632641218cb285a7362c0d98ea705a6092453487572d4e1a84bfb8a3b136a53bc1d0839d2ea229440dc85e3176638347158db5059a0bac68789d10ade197c363963885d70b341ec83b304ca0baa2f1c1b904862f3473f95b91b990b4e0d983b304923a9c0dc82d3137a16bc35b84fb11e61e8c39585e319e65ac42b7896d1b6a343c61482cd04ca074c426496d837233cc4b68cfd2aea34ea4b6c96d1bc2023460f45e39d4e26f412484fb05a606e41bb8e1918820f340468e9485a7092475381b9137a16bc35b87a30e560b4c4ec85e31c6d27662d786b70f461cdcb13839d278657ac50296ab0be90b4e1248ea7137a13ec0dc92ef06ee3adc71b967b05a526f60dc8e190372090c73749b5837238dc1218e8a91df027447747bb8d6e57acb1396ad073a1b743dd86450e1526be1cf963c85b70b6c0a3941a92030edcb0547b187c6028c1ba820f295224043d8867713f9269eb0684d3114a1ef24cdd5eb2a3203a432596ac91f71a9435889792c92530a479c5af0d6e13ec9e189b50f45234e1f196a729de1a943588a2f07422754b8d94fe90b731ec6358c0519920f24046484f982e0b3460f484b8d4242723bcc7512f89197e1ec815d0eb623cc9c042eb99325f449de429d8a2a1dec2e2865f053a1dc439e82ea8e4713dcaad424983720922053c0a709ee049a124c2491c31021e391963b0d561af439e8a59010d09267528249197d1c8eab2963b2d5a1d3c372808684eb4f0ca7787452d4e0e7c1ce885b0d5628142fa87bb0c861e4a124c24904e909ee26984d5085e127401542498492593c1e5827b2c2e21b4911886b23f247fc3bc872305420ec408681a7034a212c3d997950eae419c7498e951bb216840ab819905ee066a425c3cb049209ecb0b886b23fe069c0d2886d24461de439182a10762043454490671d6e16840cc819b0f5f04a417bc13f012909ee124964f0ef21c8c1e583f1019e0ec43d7961710d621b48ff91f92446069c0d287b50f6603ac0aa86c70eae362c17b856d10963764166835b04f6590c753484ba8e2485410d95cd0fc11ebe1248ea88ef31c8c12483cb07e2033c2d787af0ef2585c43591ff23f2069c0d280eb02aa212c3d9875711f63a74b3a8dd890973b0caaf8def07c60dac16a88fb2fae5a3cb78821b0e8e4d8a3d7c5bd2ebd1de6391824907960fc406787af01d61de23d7cd8b07963aa4b0b8e9d10d621b410391ff23f2488c6ec8ea7034a1ed43d982f707c61ebc1bc874502aa1b1c3ab93dd21c22a14a388799073e086c7e294e5299d1c8e12489a71a610d5e1bc93c311a50656911872303290baeb6389ae849309241f880cf05d60d5c1efc3df0d561af414e90c10b071cfcb0c43df8b5e5f14ab283df0ea21b9432f435787620d5ca3a83cb07e2228c1f9886b10da47fc91182f70b8a145442781370332160c0d281551095213e28a85af0a82356439e829c90974c3c3b8829d0ef71d3c97e43578b5e5dbc3bd86e30dca0d5c16a89051c8a3a8c35e829c86af0f2cb0b886d2446285c17b42fb8276553217bcd8b2e1a3a52175c24907960fc406785af07620d5c75396bd1b1651cc53a839d07e653bc436976b1d2909ee4279223032a0bdc17d827f04f60baa1abc24907624d5c1e5961710d621143bd85c502ea35341328357059621721f3c84b25c5092612483e68ef348040d34769a4020692233c46703350f9e1e58a0f2c2d0da637186e51515092650183f1019e0ec43b4836906b20f2c12481552c2e21ac8ff8a8084934ddc1e090f307ce5a3c9b987790492064a1b4c3c107960fcc43591ff06d227640d28155294a23ec3a889bc86d321ac8ff83cb06d60da40aa8a8086d30b541e083e706d2558cb47800f13350da61e083e70b5e5f3c1b490f326e6092c84689ab228126f62d7908d28e2288a3b4c3cb07e2033c5418359137a055475387692892362c88d85b1264a3a524dec35907ce16bc753876913792a0e1f383cb07e2033c2d783b107e621ac8ff8ea70ed251242d88379034a) (ReplayFast.packedGroup 6 0x2e7c36c8b5896df138c5e34b5987925f2a533c9bb0492295c8e883850e8e419c44497b114cd295ec0389ba948313bc53249bb9102368c70e8eab04920f542db859d076227bc1fc84db09d221ac43691ff2446069cbda80eb017a394c4d8c0a5024d2006520880091c3295c6fb488182ee2f7243acbe725b22972349c4e91779085606e84fb04320e3434080a30da25434470812711021dbc0ba94c9073e0852124cce9005334d40bb82490d2626c4b2a802881870b544dc4029936216745ac80c30372149c5b7887513760f642da9675301a173c3ab88ab23fe5b940aa80292f1a33e25b7c5710a4d030e2da8b7f2a26601cac091fb0d5a2dd4a9b8b7b018622acb448b6e96b326c4bc691fb1a8215c46a44a758372149a3e0d6110f8126c64d887472f1a59fcbfe8a111a8e15d468c4a118ae215dc68d49bbb00e583a4d8c1b9136216dc4dd85b7300e583ca418c6493772af456f980712422b624d8cb5917061d1cbc698070b6a2de45ba857716e65ff44908b7e8d2709243498d3490eb5e3456e469387c2284217bc14b0325092669a81771b460bdc124431987620f2c81d42f7a49a0e1439495db0b3a595408689b11a120f2c18c8a7513760bdc67f96751a890bde2db82f72a6e34842b88d2285ef0ec41e585b7115622b443a91ff24465e5467c8cfb23c6069c8f297b502b20bda18cc3850e52576c2ce9655063229d469983b1079616dc0868c5f115622b443a91ff24465e543498cf898bf54dc68f4a759aa6262469547298e8e5af486395132b0216241d186ad0e5228143ca86430f7126c6aed859d2caa2dc45bf8b750762138c25997bf1705092669a8249126b0f04a7747af8cfe29d2124c1771a6a2ddc1248da28d2717ec8f181a70f5e5ed2124c74707820e1412488cf2cfe0db4b35966d1a1a1a4c49a96751942317cba48cf4926b35042bb8d1c8d27348c6a48c690d2633ea124c59d021a34246f58def049224d418c89b118da349c67f8d530d27034440f43198e8e0f041c282d52fca1dbc34996ef0632176c3cc49b1876216dc4d88c6318be31bc43a953693630f2c37396c310d626c46958d4b19e924d63a383c1213a1af435589349bdf0f2c2b88d412cea33e44ddc903121d09261e5859d1a9234e463489bb0dce21ac6a58248926b0f2c1c296952c921e642fa86470ada055449a91e29bd71d1c1c29807111237ac2b88c671a7a5b0c6904deb9a8a31a4b618d229b6b47fca65940c9a9716dc8ff96e123c6069cbee937b02ae352a6d1c1770f89350e2718d429b4340443734d59acaa0db26a5c0370129350e0ae8f80854f0edc153428d8782589a0e5c28d0516134a0bbc1cb02ee06d468441cb839605dc393c1b51ac10b8639382e09a2b13947304cf38192031c63a412faafe09c40974cf189de3632677c6651f96441a304c2591fde1822541d09322ca155c8c341cb8366072a514c40511c655da0e5c1b5145205dc0e58a831c3928a60da81cb02ee28a46778325160e16cc70d9287192528a60bb81cb14523872677c075036a0a8ca7e80eb19d716745838e1b192613bc45944258cea1092163c5c907da03a4a8c82c729bd072e0d981ca99c738bc2ba8e02839705dc0e581b51c39072e0da81ca99b715c459541cb82ee072c70f8b070b3a336a0e5c1770396387a3f9d0e30f11072e0bb967f064a595458385b519260994a4187f30ae215d464486a11c2a072c6fc41498352052266dc5eb1c35335e3ad8afe99a31394a414177836605da664c3b11b2216d46c889591b19259e06e86bb2f5e259a650c8f127ea15c467c4c5798ae3a0495d85ce98af16cc74f42c78ac6126c1634bf581b6482a5f9c5af0d8649825f4c0bb14d5212e137923482ef212c0bb8d34979b5204b12484b909605dc6c7484b909605dc5994ad387fa0754593484b9096149c1e48177179a2d9c3a9922b15a52f36bdd8b678ae23a62569c5270b66292c49e484b82ee212a568cccb10863aea565c5b51989212e2ce91ef198505de425852715962d9c56896552bb605dc541859d15b24cb45698ae12c222fa25b3c84b15962ba4b2a87472bb605dc541859d0762149c2d98b67258a25648024b678a4e2bf45a193f511ee15c43ef8b3712c2053c1c18ab69597212c2938acb16ce16cc2ce83b1179a33bc2778b7d2f7e0f1c678965b19c52f36b96857119d52d9e2d996552bb605dc541960f0b3a5fa45be97e919fe2fa46a94acb8a4e16cc1e48b7d0a4e2b2c6c6972d2bd258fc2b88d7c9597149cb2a95db02ee2a0c565963f1d1d2b2e1d8859d2f7e58fc4f295c52335212e5658b6715b60fc41e4884b157e29b443591f90bfa2bc420083250ae25b24575801715cd212e1c2859d0e8e0f041e483b10bf60fe409b886b10da0c7418d91f9244620fc0e882d90bfa5ed442580e92a32544c3b286950c4a17d2425cacf29d60994594884b2ded2d9e5658b67179a33a25f8c5b329052f362778bcd0b3a0ec4bdf8bf0979b1d1c1e0838517992fc62ce8c6f1ff647b25e6c0e92d525934a894b6787920fc42ce8b7d23da17ac2d9832508023312565c3f1179a2b2c56f8ad12cfe4934192857115b92b2e5e68ae90e8e0f041c283c916ce2b2c13283b12c2e17ec43581372a9621725b3c3b107e20db4b35967f249a0c941e48b6697d31d6cc064bcd979a33a41f88be9064a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d5c1808aff301e2d12180c3c10f4e0d6426d859d02de49b43ab8e1d189a1feca758e9084270d6426d83c1036a0fa4180830d07520ac4348859d1572084c5e585ce842722b445a92230fbe52141fd8bfc83570a340a8c1b508560c940a8838103561e0c2e683110a1647542a3936f0a9e47020d5c3c10b5e1e9c39f89a11f8a1aac2fa8213070249341f485cd0356151ca0780a9063e481c12e8315060a0ea41398a6b0325151e3c191d52256467c1958ddc83571cfc4d086ab0bea084c2d783810a1a12dc054831f0356097418a819282a310ac3c18151031206d425fc325065b424c2a9918682a317346fe842b249a0f041f485af13423f143d3873f065a136ca07898702a203f407f81af2c8e262c25f84bb0a8e0ea478783052501151e1d382b12dbe4a320a8c1b50f060c941f4815129fe09cc541816b14d6151ca43432d878216bc3d3873f1f8a10ac3c1924d13e203f407f81af0352591c4c584b7233e42c48ea832d1bb9262e1e096770b2a262cab149f1836a10ac4f8832481030634040964693e30fa40a88783030510ae2e3816f20ca4e0c0a5842b070227c2215c5c720ca05bc9c183e9248617345d381911bfa03fc2e383c10b9a16bc4d08fc50f4e1aac4828e0b22e2503c2158445290d382e28684c316d656f25d3c5cd174e37f6188958a974f171c832816f2706052c1e085af13423f143d386ab0e7e24146fe83e9252605bc5d382c10c9660426fec3a72db2064a6fbc81b244619c210ec94b2c2d020610e80809bdf09cc07c849d01aa02ea6f5c4f722152fbe2d98bee9b6b4974b318d498ca615b24d0c5e50bce26826a3d1391e3208fc8ad44cf8b56602cc0a84cf0a2e1aca691ce4d09d23a7a0a4c14914651d2e3a58d1a9a3b52d40934d1b94b203a2686d0b10aa2470267dc58b285533a61f480fd01fe0ad47874cd3a2f2331e9418f2699430b0c15f864313cd261e9558987156d07be0f78a5898df5b1463783a72ddd31be89a96c48e4b0fa41d3872518d9295eab38b028ce30edc2ce81988307060c8c3431f8ce219f42fa4035a0023c9c01a915682a34dbc52b82c2809f0544027831e98db0e9c16c8c6394b20b0218dc3e92646241418d4c1baf3255da5f0c2bb2c6a568a02dd05d21625f6c02d8f46979716d462345479fa6151c1614b838426481a5b5d775168e2d9660d856894eb13ec1e086b7119e1d4439f89fd28e20b0c38786491209295e15f9239246e19344f34a4184da0efca5c49a580fa28a249bc2732469241e75684ef16690ee62f485e50f110cbe342826085473894b178e28804f009c53a832f0546009c124817706fa0ee40dc97f5165a11d62ce95f32fb211d4afc972710365adc658447596ca33445e5432f804e29d41248177004e0a8c197890708ea24dc66944758b6e138c4d28474926f24dc23a490782ee092401382a3065e29044838e809483601c48381b914ae2cb2483c59d148211d60dc8b2c865f0ee45f581b9165a149c5b295ef17c20cbc5e542a3804e11d45c181b902ee092403a8b6b06fa59fc15184a301ca166cb938b45159a0344a9e8fa9101a488cb70890715fd2dae0dc967f054601d462f88ad244654f45b54c5f8b364b342728aa0970709245c1802708ea317c63181b900e9318e0dc859b2e4e2cc492c95ef159d317e12484750b362e0cb9385b7004e26140dc8075168254dc45692232a812e0e013847502ee06e403a84a301ca1734b33850b1f7603249ed8a912daa24825b6c5b72bf2206c91194852e7217ac65c447588ea009cbfa967f1ce5264610f862888eb009c0dc8475049226442ce8075163e16dcafc8a411036488cb9c499188ea0924c03899094af16dcafc881b2446521466e49918b3a3aac5208b3288eb009c124817708e91ca69be85f488eb11d4c038bc688eb06e45e397f50e5211d2440c59d0bd51ca62ce8aa10bd62fda23acbc700ea11d45fc8aa316da13bc2ce9485244622b496644758b8a2642121c6810f39009e12487290486220470b8027070a0f043a39655249a1e94b3686a108ea331c2bb8ca6938b0e143a3924d2cda38842bb8dfc9103090c75040278486009c73642438e5259fc4408e1d04921ca452b82a314f2149c35c824307820f548328eaf07625cccbf78997017a04dc14d826f138a29cc04b97ad125129e6a478cc294af009c739421fa4d64b52013d8071d42601c01341cb9d7a15dc73440279c3a295c394824907821adc92688cf0ea241940138527280e037432c82990486271427d826f0396087c9d89551274e0c34539809700da5cf2013c2a30b3a16bc35b802709f63abc1d89733033602f426a960d092e5bb44358a6d1985009e2db8b33004e330a52bc177300e2f724ddc6730f25222605297968e53222474f8889137609240bb8a5714f20c94394838507aa0ec44f785fb07f2138c274813710d636d472147298b3a382c27183852bde009464b87291c6129e65d88bcb070a138c2cd83c92bde5f2c5b287292fb122260bb82491376222453c8e1b17b60e141e485cd037e2d661d885fb13de0fe409b80931b6a21aa53cc9bb11125a541e08747213a1af435585f52c920e1453c87991d2e19b42bb8e5094cf4f3c5984889937609240bb8a67300e2d642db83850e8e22241d889ef12b2138c73a4b7f8b9e54dc9804b5996de0e143a390671112) (ReplayFast.packedGroup 6 0x41940ab96c91d21084ea23898d042656dc73142d38dc20b4cbf941db83b6534470a41db854e53440ed967f0ae2271218fc3c10e8e1e9c2c587a50f2a571cb6541dba9a238720abc5010d6e29d46f780fb17ea00aa07bd1f92a62018449581570eb2099c07b87ef10be1f1c45c85870832076c2928616854f0a9c15082e3019a0a8418f4345870a0f0402d890e865b0f2c1d78321a77607162ce86fb0796352c0e2892a863f1bec2ce83cb075e16dcb0b85fb10d621b409f813b23fe488c8f181a72fce5e5404a40cd8df616741e585b72c2e17ec435886d23fe488c8f181a72fce018409480cd0182050c07b87ed0ff90c6e3a383851306544a153c2a706360c7c712431b8b6e4a1c59581b91c290a9e2ce82a70b6e0c6c1c285710aee0cb41a28321037238b470083a91c1e54f491188ad2422173a1d4d6950e8e0f044d0909d0d5659241c0d4e50f310d162ce85b728fa520c40684e52d7a601c2c585891d1e54ec740432196860c8459696bd2a7a162c2c4970a865b0c6c2db8921250e0cb40dc98071c0d0cb6c038b1e8643601c592431b863638e418fc1b9009d0c6e2db9287166606e470e42a785c60a9c18d83cb0b3a16dcb0b85fb10d621b48ff922323c6069cbf3812900c20334060880086370a9c18682a10df60f2c2ce85b72c2e17ec435886d027e04ec8ff922323c6069cbf38a5301290c361f583850e8e5af421f95130b1259343df42a78b3a0fac2db804f03720c341c287472d7a10fca8995bf0b1247443df85cf14b222b43129223054e0c72186c04f037216dc71c96fd12420f7c708430995922b345618571130a2cb217fc94b07f10bdeb72809529b10ad637d8e1c84d70b541b5826a855b01145b0426b80b65b62125d7b304d5084e2e688e6835703240638b5e809f06ac1be804e83ef0574a9941ef85864cac38941eda4ba089c3248492835701142e687d32c3e06fa0a4d25d1a92089a02dc2d52d3e340cb2340558b6e1b62027c5cd037e01160d98149008a0e14027805501fa03fcb23831d00b64f343ce405b808a0e140a4832100ab013c513838507d24b940b58181063a5e7cb628345058a0afc371824b140a1e62027c73b0e9501160a4804f2b1206440da85cd2c2603f4b2383c1061a0114054809f042606ac1568324808b0f0407e958907d22f84b6c8fdf18da01143a8831c809f05240f6959b029254840f683e90b9a03f407f9647009e05bc1ef821301ca142c18880552aee4edc97886e50dc60ad428d85f51e0a5b0202ac21320ce0f7c0b780ff01fa591c18f838117c2067c3b8877703ee0154867805b2a3610ccb7f858b0ef1016e2a4845500b5013e07f80fd2c8e052418f81ed07022f84a9083c107d21734514804f2aee0ad46748f05075231b44d080e50a160c4402a92a7122210c4619404f836a05240f680ff14520c7c1c08be12a420f04ac886610e4a07bcaff8753009e28ca0f7c32503de0ab62ba832c83df0c942488fd70d2215c462741ed87820c7c17b832125ca05940b5818105fe07b4abb86e50dc6241418d831d05b207ba0f6d2e503020f04ac896d306120ab40f68b8312090ab60b5816507d229ac4ed827305590c261e085c907d2588c0e7831a85ff4b941e083e918de1d4439f8a59183507de1f4830905fe07dc538432d8ae23972190c0fd01fe591cb98431f85aa05b41b5969f25ca5cc407e9646861b0b54b2042f782de0bdc109424380f6064a10dce9b108632ea109d0652c0506aeaff8a6b00560264a534151831212fa0a5c189065905261e0814905aa05b41b5969f25424b6c139821b2c8e0c6a0a4c1510e8e06ac0f683c1042603940a485cd042605440d582430a160c343a381ed036a052c1928385063e15d42b88b1484871d1c1c28242863f02a4342924f0f320ee421d430d842606ac0a88747061a572471f430d842603940a88747035607b40da814b064a0f042b8830d029357fca8b814f137205249c197c9074e2fa2186c5b30b3a173c45588ad23f2488c18f93f50856589473e421382a21d1c0d581ed036a052c19283850782233c84e830d04260c8426d8907281e02a434284930f32114c0c981370ae22bec58483d30bf50c86109859d02a21d1c0d581ed0782427418681b502960c942d985cf15ea22aa109c3c102a21d1c46781b50426241ca828843292d084e0a88747035607b41e0909d061a233c109430dabfe545ca4881492706133449b8a6a842706d40a583250ae216cc70a8ad116fa520c1e68cce83570544aec81b50e8e052c1928cdb035616740da821325a632241e6830c842706ac0a895d9036a1d1c0a583250ae216cc2ce85cf115622b445a91f924461f7c18f93f518a2547c21541ab82a21d1c1c283c107d226847d2909d05ae1f3407e80ff1466591c18e80452e61052e1c285c702de41949c1814b2e1e0c720a8c1b502a206ac2a3878304260e041f496e30ea60c84bbe952f0d6205241d394fe8a8f0e041f485c702de490c83293830296027cb98442ba18a384a18fcdc92c4a36ca0d5c1b503564934109c3250b9a3b24b7e8571079a167447391ed199906ae0da81ab0b3a084c9698c89079a2b4c186c4e523da32b2109c21301ca0c161fe8f9886035dc458242138b3a41941f4924301fe03f4b2380eb02de171c1e081b50b9a136c2838b6b0136064c10987a724da)) (q (ReplayFast.packedGroup 6 0x32449ae8c70861b0c344848e7486db06d413581b3062216cc2ce85cf115a488c18083b12f6a5efca758b2884d706d40d9826b16660db41d48e1b108633721d4c5b3250e1004649436d966616cc483948319c109ae0d985b306da06d41bf817d02da0b6c2e68379075209ac1ef83db02ee106470d859d1086541495a44198b3a4a1c2f5840118c10f6e9c1858f07b6386c2ce8843079a5414be543db8b3a011427792870b9e22b4911840118e21d141ed8c48880313bc2ff43df8366241ca418cc484d705f40d985b3036a2cd4583859d079a17ecbe581370e8a09aa1edc13726d90ea62d58011001e05342178a5b0326164c02180a111b213421bfcaf91bb64a1c642436d836606d42d9836d06fe0ea44838283292d0ea62ce94830b9e22d43ef894319250dfe1b6859d0b660dfc2e7890705062c1a1bfc8ab116a47e43ef93f512862c3a1b6c59d008a0c341e9875b301a33c4574432d81d255fc34a96a686431d140528723084613dcb0486bd263d0c662728e6a82fb0c8418c832d064206cc0be8b39197616748f78d3e82fb05f4200832d064206cc4f48cbb19b616748f78d2c865b0c8418c832102fa0cb4a3a8e98865b06cc4f485b316ce0c840be81b3144e5484196836d190e2ecc665436d8b3a47b494383c71bc50cb6a908ac9166e5b0cb518b20864305f419681b50642100470e4321865a05f41d8832102ee10049fc970c86430cb40b781b302fa53f4a3a832106da330cb86922310da250c2cc92a506b2167c6ee436d8b3201141b68a0718ee47b41e38d5686db03ac0228cf12f720d160228c76864305bc190970d244621b44a183fb06b2167c57f432d83660cb210dc571165905f610d817d063306d470a421b82fa086c0be81b3165505f60d9859902fa0c642da83452e1a488c45685cf0aee136c0da8c8914ae2c1ca4b8e1d0d6e28721a2c0450e4d0cb60da857106490c660da8e1e82fb05f40bb814106320f342fd431982ee5c34911886d0762279469b417d83660c6419683f1008a0b2c186922310da15c41929693188e05f4757431986320cb61e68341079a1664022832123da31da190c04515d10c6e1e68a2086330114165922310da0c344a18dde861b01146c842cbae1a2bc4a938c8085470dd4a37401d98ce33e400e8d2085074fd48f9894283b7333c6f3801d1cf9072e9fa8e1681cf26d4bf0929101cd013e4f3869e808b013c18c81cb05c60c341c28045004e00a42b885750641013e02782e3061a0e14022802702ee1d1c2ba857103b64934b368bbe83b70b8c02280270ae20c640e5804f061a0e142d9854902ee00a40ed96292dc654bc0e886a1059625dc5dc88671769076e5d7887503b5072e1718045009e05dc1868027078253bc2b88b62809f167418c830d0e8e0b8c0228029070a009c0278283249a59acc03836d2cda15c42ba831b03950a0e1718045004e00a41868319009e15c42ba838506420a0c4fb890f026e5f1c406922323f221b453682a286431d1c1e08935300e5af4a89879d0b124d843df83a32f825bbcae88dfb0637523c7204283809e0edc1718045004e00a418683190ae2099418d83d50b660c84b1495d92dc60a9c0e886a102aa069440d883f05050c860e58a6d10d647fcaaf8dd4839f39e4a1b8e7c8397055c6d9404f861a1d1c1718385008a009c2ba8571009e4934b368ca4809f0b8c02280270ae20c6418685b30a9200a402789f727e2072c6658a5d039d013e186980705c60114013857106320c342a4804f126a332c18fc989195d0c6e17180451b460c66171830d070a011401385492d7a1624c0395130e8e1e5c3ce84df26c23f2418c868106fd0c66a7d86c50bee1a641ed8788861b4934171804516ce009a17dd62b17a10ab68e885ce854f028ca5342859242381a135c3112aa6503a022d24d0089084e188894083df36ec0abd6750ae238a2027cc9b190632446a18c96808b0114156804f061a013c1a28747070a01140ab967f039e2954b3681ef194d055e0278345008a055c0e78cbd03df15c4b3a8c86839f333c2b88cd4839732542b88c9682af167402783450b6e01140ab8c930632072c64283b107960a8419041cb99be601ca9b8cb882af16dc0dc980702ae0c442e74157ad7a16242c581b9115622bca9d87db19be2b3c277831a809f330c022c157009e0f0402283850e8e0c7c3d2879d0c8a1a0438189cf107501160228bdc82af01140278157061a0d140e781ca83b72f8c2b88bea839f252cc0381cf2d922f3a0e7d6c3178d072e0ab9807009e01140ab830d03962ed423489211755072e0ab830d0e8e0e14022804f0b3a06e4a8980e50d4257ec52a879d17fe072c063947d1f82204c420828503a20c740c0818d1eee118c77041cb95325f544908a9e82af01145ee804f854e0f0402783850e8e59fc1b6966b063e1e941dc86a50f3a1a040e7883a809f013c0ed83cb076e167415383c102ae3af40e58de505aa0dac1f193dd2775072e15381db009e0f042ce815703963af20abc6e12fe62634329864503dd013e0ed82a70542013c1c287472cfe0db4b35966d0ae215dc6e0832d1cc9013e0ed83cb076e0a9c0ab85710396013c53b82fa809f013c1db83c11bba0dac0ba87b100b609ac0c941cb8f5a0edc02282a10646071443582fe82af1bec1e583c10ae2084c76481cb168a) (q (ReplayFast.packedGroup 6 0xc7e23185250b3a161c2ab8cc106820c7a2abc4630a4a16742c3810d0bf217fc73c948f0aae34f22ffc59d0682161a2fcc58707965b0cb8a4587876201142c38c752d0e31f22c3c0451b1a5b0c6bd452588c614942c3859f868232ea2c3c4630a4a0d0474b834107621674373886d13de488c26d84e9033602f44d88e4a8aaf298c1d8859d079616dc15086e710d621b48ff922323c6069c0cc969103350d061e583408017018427888910fda200c0054525808a31dc2ce85b7008a36842e784db0aae361c086857107621674373852510d621b415091ff2446478c0cd8155017a36246c78767136e16bc144856d0c9a4ca426a4557876216dc02285571b3236544ac80cc8aaf04340228cc90a49151e0228d8c8a4b0ec42ce83cb0b6e1b9c435886d0bf647fc911813b027e478c0d3819b139a0252285c767136e4f0ca39935f073a604225fc017093f2f6c5e396c316c111a600b841888c7005c20c842b002e10642318bd50ae22f5ca3a8bdc88c72f54b86922316c210c64369617079a2f7a215c01716ee2f541e4834088535c345ea4419808a2e2a202c36d192a0e6eb868c7086db54f43388e090282357a169d44507420b4a196d4410d021aa2182cc95184e074c5014213ae1a2eba0bec0bd291905be9bf815282d70de4ad283e313a200aa0b2cf6705ea3eda00bc1b502ca005c0b785c9036605f42d6816b062257ac4cd80e92a320e6c3d086b10dba2a3434d97c903024b920b5c0e502d628ec4cd80e90e0a0c120b5c0e50b9a142c196830482cb005c0d980e502de05f42e685ad2a42142c0b582130852059420280e8858f4a2c70341658b9205941f694fd2c264b944d28a6b092609ccb1180bb2f92127c450421382fa06cc0b780170b9a54842858311058e0db410985152a35084e0b7817d002e16b40b59521036617342858311058e0db4202957701fe03f44ca8213008e581451984371d125642109c1b313d216cc1b680172e620d6410988b50fbe0fec67144058b921a6c2ca85190a2e28cc2188a5886db005c0d983110b9a142c072816f008a53f4b0992e513d205b40c485b3042622d43ef836d1e5215d4875416b8366005c2e6816f2a42142c0be85ad02d6101407e80ff132a5e2429f846929111016a7e841925c905ae0be816f02d603f407f8995097e150a0b5c17d036605bc00b85cd2a42142c18882c7008a53f4b0992e513d205b40c085b30a86084c3a7873d115a22d452c92230fbe05acabb42c787da572c3a294ef13d20e7c07495192d4e28fc52c84050c461d2468681850a8505aeac885f91f0e238200bc17d061a005a0b2c14703024e0a00bc46302fa05bc00b81b313d210ac292842302ca4b94acb92dd02d626acb0d92550ef6126c511416b86fe005c16341658846101400b85ab07da17240b6816b02ca5b4cac8826b0b26061c5469623092114962ba8e5288d3146404d442b82de17240be846925ca03fc07e8995085612fe3a7873d1a3511a6231816f0b9205f42d5801702da5644b69816b02ca09ac2c98a8d0ca6145c52c81a90585118ea8c816e885716ac2a085430a3210bc9c1441982d6061ca44437f8d6e266a1b6cb0715d2250c57c4301a2b245bc2ab908684d716ac2ca849d14b505be0da817d04d606cc19284190b9a05bc2158a511bf905be0be85ad04d606cc19285150b8e05bc2b4930f0ca21d5c20c83010b6a01142ce837f08c6457c766836d078a5d4c64487b30a8224343ec88f088c7171c0b7930f0a2a15a42d6933b0ca2546c03c80b9094226542fb93870f020b6c015437f8b3a14542da949f14a20c44c07837e883306d40be81b304d60c34192436d82de457c1e2980c861b14542e3816f0ad24c3c328856309362284b63980b2a3654048af839d21390c060da81b3060209ac192817d25a60c3420c836d0857171c0b7930f0a2a15a42d6933b08563b3416d951b00f202e4454442b8b8e05bc98785150ad216b499d865101ca21343c085410a7a17a42fb814d086e4e54250847901725a0a20ccacb07bd0db60d9830104d60c940be92d301ca0c342e68a510a16031c7cc4301836a05f40d9826b064a14541808ecd2a3629ecb63430182fa09ac0d983250b8e05bc98785150ad20c042d5830d109a5b1cc05933b2a364fac99e84b52d050c064f485ab0b8e05bc28a8569261e249c24d933a84d70db4180826b0832139465643a9959e139465c426b86020db41d4826b09ca210c0da8e0684d70ea40d9836d04d605f42158b332a7a20348fc93f52ea22be2215c1b3163d0ea618081b306da4b4a180c1b506020db413585b3036601141ef83a918fe2b349ae8cb6875316740d9817d008a118c1da842b2f7e0ea2215c59d08562b0a231c59d18e210aea318c4c87bf16740228acf197232041edd35b0b9d0c060da85b3290616741b681b30b9e22b491183012a7a4b0c594436d84d606cc0be83df06da0f6c27597f70d6e274c65543db836a16741b6804507b631fc1da8ce12f7e32721edc17d2fee09aa1b6c1b507be09ac0d9817d085613ac231884307b60db4701446384d60f7c21584eb036605f4bfb86b713a639a2215cbf107bd10660d98ac687bf09ac1ed81b316650f6ebfb817c86db1adc4e9430d83662cd2135c26b03660c442d981b506da1674a4185cf115a488c18683a92c4a100465a43a9808a) (ReplayFast.packedGroup 6 0x27bc43684db24465ed405e809505390d062d68540865b16dc68f89591ce90a764d88092812b1674373886d24465ed405e83cb0bf627bc27484db07620cb409b889d0b6e025413a8e52812b256472a4087827e002c04a808719820a742a3834106ee0db46ed8a171d890dde1d883cb0b6e0d6ca99962b02aa3a0493f8e8c8683151c150834107960d6c0e2962b1d1d0db683a8dda853b011414e82070683376c1a091df13dd0d061e5837916b10a761e596c91b01021e04a813f0016151c1a08275053a021c76282071be10d061a08def06da0c8418f8ec486db0d042a38eab0b3a37bc15083cb0e8a4c2c75681c506da240c509436d9a460db46f443418a8e15242d582a10682029421184f706425824247849529123b44527807d038a1a24beb8df0868315d4728413d8aea369c1908d74812b04fc005852306820254066c3b1079616dc81d9537195902562ce82a1079616dc08680cd2d861b9c2fd886b10da04f409c91ff2446478c0d397b5145a02521a0c13f0682002a1b6c16b0eae31321a0c2a11bde0d0413a82a1065a330a1a0c32d008a0d046628c77197a071418f8c852cbe330a1a0c57519860c84651432d8b3a0f2c2db8523021a033437389ef0bf621ac43684db09d204dc09e813923fe488c8f181a72f6a02f404a889d143d0c7e052842309ee5b442478447132904fe0058017027e0c7c5b492d72d9217ec5e7813705530aa45f58a1317ed0c7e25f82ab802e0aac5ee431b87621b645bb895917bd0aae13a86d90b3a09d419093110d265f2a09fc00b002e011409f8b91093e0aa45f5859d053a2fe45fb83211426597c09b8a3d17450aa62ba82a8827f12fc0058017055604fc13a82ad802e2f7209fc3cd027d0aae1d8859d0bf604dc5ee832114262fbc349907c85532f0c1908bf6827f005c5ef4109817a56ba053c21d16ae2f141288bfa803b005c5b0400b80163854005801d04d216dc2ce80450aee15c4154813f101a488c45685cf0556136c08680452552029470e867f2b6a029c540810924d64b843689722814f01146b083b52552136c8fc86f1014e387c7038c931c3a5154132867f13be2402155c10d05421bc40228d61076a0b4c053c0451ac247fc2db8c93014e387a154c5b7021a011427d82a91ac20ed4b86880d244622b42e791f923fe128c37882ab07aa06940d38c931c3a13c4030826513b2224470f88030a490aae35b8d111a0a19fc4ec8d132d321c2a154c8f31c3909a62ce8017008a2ebc9f19223176e22b42b88bb11e1a173c26d85771752029433f95b5150226cc222844725c251045a582271e0100760058017003a09a415485b70556389464a89211c110aae00b800b003a09a415485b70b3a011409f9223115a0ab2154cb5b176a2eacaf78b7084d3007400580171c2a15c45d68e1b008a076e2db8d612e1a20348ff91f91c2e387468483d50bfa069470f81550a1500760058017003a076c5d78e25192a553c70441db8b3a011409f88132446222c45681db0b6e0ab20edcb5b176a2eac06893f6827f0db41cd401d8016007470a40f7a3fe47e415596e4803b0434005859d002e15dc5d680f7003a37e207bc5b70ae20a840228d67193638e41d9970d101a47fc21f8e3b014f0f64a6c82672dc9007627b85b70ae237bc25182a1021a011400e88f1103622b42e78d6113fe324c70b8e1d07665c344068817087e387ca6c96e528aa54c40aa86c70d961b2437b86f50eae15b4a3880f7088a36c41f197d706f22a140b592e90bea539421387430d7a18b200ed22325a1002e231831f0016167c1a2400b8b3a0f2c2db804500160d04053813f0182076c690801d1a7e54f487b9223181622b4a5e837683b70c6c0ed8e7b10ae37920edc0c106360ec437883cb0b6e04340ed953d101a47fc8fc91e3034e09a43d941db879637241bc87b70dd20d8461d413f827e076c154832d1a7d0aa6154832da91e39aa154d2ef0039076e73e948f1a8104fe09f82d31d7904fe09f81db288637520edc3cb03b639f43db90f718a104fe19182d303b5029e1a0813f055203040538d3e81830c6c1d8859d079616dc536973310d617ec0cd91ff23f2071c09e81390182478c0d387b30aa603d44479344814f04fc18d834105520f2c0228cf911fe13ec1e585b723fe47e48f187b50f66154c3638d39133a597c19680a686370fd40e242a989f60ec42ce810d11e60aa4406886b03365a4c05e8939189d0aa61d883cb0b6e47fc8fc91e30f66154c1e585b723fe069c8f182a10de2099a134c55304cd07161d88943038a21aa09fc3411d36276474c400b8796011409f800b2d9235f2005c0450aee15c4134831b0016523c4e485e2801716742db85cf0de2092400580d110ae207c6ab400b89b60ec42ce810d1ada002c052880d08cd09a602282690492523c6bd42698796011416996c91b0904fe0228d8709460ec437883cb0b6e04342bb857104d229b4132886b13de17ec27891ff108a04ec09f88931122478c0d38803116e018407993450f8e24ac0e185e10bbe1b4c15442698ae215dc251859d0de20f2c2db810d04920b4c134831b0b9e23fc005c3b123fe07140054269808a23cc6d541f786b607da133d1f900c21ed43d9863704ce2174292892b05a2202a133c26704d21b5a005c3cb0b6e478c00581a68a4b24ac42e82cf02c5)))) (q (q (ReplayFast.packedGroup 6 0x20843ab97032dfa327491188f52fce515405e86c709aa134c387847b26a504261ec83d51a2503562ce8003002e3c3406a91d101f7173c45680f9a4460b1a06ac11d0006386c07c80cd0006002c02280d509b60a7405280fb1c2a108c247849506ee555a07dce1d087e15c40ed40d581f2033400180171e1a167400580eb008a3ee42e781a3078a0e441e883d5115a0554911819b033202f409b80fb2b5e042406a84f7014a5c346d98305041e0dd4a54877310b619f463140d580060352084c2492e1a342a07dc00301f20714066859d001603ac7dc83910006005c78685cf115a488c0cd80bd034605541ea83d101f201146b0970d1a1636cc21f811f060a028c107837530120a8a07cc003001603ac67580031c3603342ce8003001603ac0228d6101f20a746498e1f29b2206c6fb9223026e0504bf381091c2903e60668003002e3c342ce800b01d601147dc85cf03460f641e883d5115a055464f8dbb1a26488c07c80fb2fce395c4ca80bd05b656bc015809d085e5e242ce80eb1f720f6470283d51a2603ec94e811f2dcd033600180cc823b005c3e240a789f6029a001c0170b9a06fc1d8800b01d625cc00e80170006002c08e813d178e523c5bb413d802e03ec5b08017083204f441e892317360f1c1ad82fa827b005c20c8bdd0b3a1b640b58267027a21b4911970d2a7a2f241428bba827b099c4a19693177a2e6c1288b50823b005c001849e814f27643dd84fb0d6e57acb13892f073a522c08e89a68007005c5b0801717ba005c00180a7083204f443692232e1a5fdc5ea413d802e29b45bb40a7814e000a07ac6e101e904d60b382da814f23cc15640038016000c23480a70762005c2158275026a21b491191e5026e0aac1544135a82e0fe2053c01706362f6a04acb91172a17f41244003802e2d8407c8003087e0ab2001c01717ba005c36c804517161674001886d10e6488c43491e52f6a5c342e78137017a2f6c5ea95af0d25000eb499617086208741e69223014e2d5cb8680a317ce52a4001809481eb1adc38840c189ca0f6a043c96b1211002e00b85cd001606fa01ac0d11581002e0608087006a002c079ca3b1c3903560228d608183021c00b80c101aa011470f8bad07b2324c1db8d091c0e35844ff928b04ca0344406881310ba47fc8fc8841059e0b44a6c953128aa0a0407a80f30c6e1b3c0ec40d581aa021c70e40d5818200d400b800b0b9a04f40528501055d030604380d51c39021e01a800b010e09dc060813505a6523c51d8cc285a728ec69a4135947639ca060c277002e021c01a800b0b9a04d40528501055e005c5ee80c114f234d2060c0c1008a35ea157c5ad14d25a9c52895b521c61ac435285cb24de3bf453f413584ee005c0438035001604d42ce8bdd0b6e0bdc06082af0b9e137468b948f19450abe45692232a7a330a060cd1f1cea03046564135802e29a452887572ea22fbc989859d026a0abc2e784db05a613749cc42d3aea229a4389800317fe0d6c6de42af915622d48fc87df2f86250c6464135808a04d213bc03505a600d413b800b010e140405281272fc202f400b828517ba0f2c17b83ad0b3a24a4bda835906b620341578cc31d5e215c6ee42af9d220abc6e842f7808a363a142c501014a56d452888e30be509de01a8087001609dc09e804519860f2c1428e472c5635dc42b8e68850b16742db8e732a7a1374a404277802e04f45ee426789ba2f1a0b5c5cf115a488ca9e92c317a504f62d68a692d4e1d144698a51077253bc1ce83a129fe145c9f24087806a002c27d87bb010d04d66b785751b11021e01a800b010e04d4bfb8d351d5e01146c780c1198504d600b8bdd01ab002cbfb8034810f00d427d800b1bde035409a84fb1bde021c1d8880d23fe478c8fc83cb05421bc408697f7027a16dc8ff81a7008a363c7578267198504f62ba85532f8639a206acdef09f6005c0228087101a488c8fc886d01aa04d60528423063e123cb04936f099e0b0c36d88a081ab2f7406a8b8b17ae250cb2f8b9a81ab15d45e28b872f8620649fa83610eae2e644378b4c810f16748f297b5026e02f449c8127012e02740c3802b05b6146409a83a3074e5b1201ac0871c3600d406a8087050900d60438e1b010e324c06a8087001607142d584a30a46043409e8455014a108c27b8321092a58245278689045600d209ec3b70b3a16dc14e85cf115a488c338819b026e02f409e8e171426387209ec5b7053a173c455854905ee338c3a2816b06f204f42a197c90a2e02ec21683a7074a09dc4ea85f523a61e62142cc930b6e0a1217bc5751c0a59d46d6429d89d237e20e2c2751c3905ae3a2936c827f47fc1ec81c705ed04f68fc91ff0e8a284c985936d0a3200ac04b813d1b62072caaf8e30827b0de40b8819281ab021c066c017175902560b587452615021e04a8cc1001604fc0438095008a033406a82751d55033606680d59a66523c73840cd8b5603340e2813d063e108c27b80d5093a134209ec0cd027907166a28d9d01823b1a09ec13d053a363209ec2491aa234bc6a9965f038a33fa066c575027a3944066829d81823ab2066c3211aa10256043813f0016025414e80cc86ef029427b8423091e14542e296d1088e051c135436d89d227ba14ec29d04ea330a14ec3b10b6e31944ac8cc4812b002c09f859d0dce) (q (ReplayFast.packedGroup 6 0x38f47688bfb07620f2c274850e802b06e400a421b8b6a167430040158b6a000c00a82a1001a16740868eab09d2173c45588ad116a47fc91187df02724a1410d96e12f36387210dd6e50b3a36e44f9891a827306cc5ee40158372005201bc9591d55005600680032bd2005410d8e3d13de06cc5fd401580060034af4859d021a06cc15680150492009471c827717ed00562da859d0b9e22b491188ab076a0aaca468c49006e04e400a88291c710ab626e945085572fdc5db8959170100360068e5284ef16741d8882909ba15d40138d82801b06e4001800d04da25c4001800d036601542ce810b115a488c2ce8dd7017a5ed470e410b84ee173a006c00d00061aec1e18fc4801b06e408582491d5e000c0d9810d17ba39cc70e8a531b1e003432c8c448217000c17182ab0432037427d893903661aec0ec841d093a042c03c94ed0936164c02a80a3037258341da83c3119e434c450866b032615a4baa83590d8e3abc1b28ce2855706cc00186b9037239cc00183c300aa0ed42ce84dd0b9e22ac45688b524461f7c0cd8199017a0a6c1318e1d26220fdc173885c85530f0c35c95eb28121e9438887150b12186c36e8683120a17d4b7d871d074a1ef214ec71b2db90a1635c865e85030eb4468427b87d60364afb81f32af61afc3e8921684ef137473940fb8cda03ea02dc36b00b509d61158cee84d316ac13d4267876a2072128c3e328d5092e1e590f6843f0edcb57421d86322caa10dce672a4507be25195a0802f164400b41edafee4f820edc5a511d1076627d896682130f2c08440d981b229020e2c3bd2c3d048ebfa8122834f1d84a61416b849233b2013c2e3004d04ce09982e0827f035c425402985c600a2042c3c31b25005e2c68a0a801700f430940038016000c6614015804a04fa001c16b0006005400585b70b3a0ff4bf39223115a173c53e8b328007000cbfa800b1d5600542db928702d6002c5994015802e2f74005c0032f1a002c00a8cba803b47fc1ec94d904962172005c015003a05ac00580032fea16dc2cc81a7010a2b341fe8cb727de062e2729480810b005400e816b0016000cbfa85b70ae202140e281d903da062c1b981da83db4d7465641db80060e2c0c58ac12e1a59b4166880d0e565b8440741d9965a4d746584085802a05ac001800b077a02142b8838b2fea0fc400b8985061211d463441c587520f7a0d3c0032fea0ef40228c7f157e31d404281da8017007400a834502d62b1c2db970d244622b400541a389de52020c5c5771589007600e8015802a000c00b8bd50316068cbfa85b70632520a0d1c0150316005c5ea85b7250e3a5a0c5c01502d62caa00ac003002a5fd40d1816b034e16dc0e2818b14fa520a0c5c5b70316000cbfa80e52ffa19fc063814129063dac26d818d264107160b581a3002a15c45968b3300060ef4022838b125a5ff433f808506e61c743b5897928be162c2c4821f0c525e4c3328ab2834f05ac0d18015034e005c5ee857100065fd40728017018e062c1de8045071624b4bfe867f010a3ea438e8fbd038a26141b9876b12f2517c7df858b0b12087c3148f912f2608d47c48b4916ae2d3c13e83d30c9d0716001801708ea2dea0d3c16b002e2a6a0c5c0032fea039400b80450832062c2db80032fea16640228571034e33446c141a780065fd41de8017008a0e2c49697fd010a1d5c38e8743049211d449880f12e4e50046c2418b95ce15c4068953d15de2cb4406838b130a0dcc7d48af12dc22b8a00ac0151d56069c0c58017002a2f720d3c16b166600560d1859902d6000c1c581a7038a07640c581ed22ba13940f78985002a2db4b0741ef8b3251f4406857123fe49d46a241ed8316000c1c583bd2b1e0ef48ae84e503da005418841ed8b32031ca3e88130ae221047408c53081a3f1200ac3bd002a4f0c7e286ab0cda59620ecc0451b1a07142db816b03464a1c0d341c582d6068c0d3801717b6000c00b92870db226145f741a79662000c022801715360e2c0d38571165a26142db83bd0b3225142e784db038a076405492470d0a493c249876f25c249ac12d41d9933a5e4cb258abb1556211c55341c580060e2c1de80452b1e5e4c0e28af912fe2aca0e2c38b02ea5e3c00a8310834f16dc1de8aed12422b9c00a93c31f8a1aac33696590435068e0d185771ca5068e0018045002e05ac1c581a30aee16641de97f52c3e069c0e2898503b216dc71f948283b75c9c12441d9970e5c145e241c5802e15c400184751421069e0b580e5002e000c1c580452cba2b94a638ad71f5209941ea833a834715dc2b88b13034626140d3818b1ca1069e5e28bc30b6a4a1a0d1c6fd22ba2f020c5c5b7250d05ae0dc800280ef01dc0f6413d97f65d145f6411f81aa3a0a07dc76b031503e60f78e3081eb03dc9dd40f387320a0206ac5711cf5029e2b88e6a801754144ba8cba8007167400180171e1a029c0058c8901f5002e005800301ea03cc06a400b802e000c0538bad001603ac70f94d901f2206a07ac0a70006005c78680d5001603ac0228269080a20348ff94d9034e387c1e883d51a12248c41e8db8814f005c2e681bf0006035405380cdafee3872053c0cd0006005c78680d5001603ac02280f5014e04240d3881b023b488c9688e1481eb13ec479811d01ea38f208ec5af0d6e1674a6c94011036) (ReplayFast.packedGroup 6 0x16741bf86c3078648ac59994f30a4e16cc1d685cd0b9e245c96288ad116a0f1c91187df07f60d84a4680bd2d16126c45082ad1a0254e461042ad93ea288cabb83691a690aae02a8e1c81ff0aa413d800300aa03041d6821f064a16742d69409043222b445a92230fbe250c59989e505c658946e880ff1a51030610f83250b66167458680c11c210aa602a821f16ce0c9214fd6251a4d03fe136963707860fb43b68dcb098e03fcac987ab0e5e5bea14ec3b52f090a1601b827b80aa1f1210fc0750005015601b80550b9a08546fe42198b66292c2e741458a4e000a097c5c9025d015602a80030716293202ac145006e01540014145808a0df45264055828a01520fac0c9192107ae06389f883b3565c96e903283a728dc0fa95d3074a021428394052ffa0a7c31441cb86f227543cd41a7a3d252320d0d0150a9e40320cbd55f1bb9015603a80551499055e132821f03a62aca0a2c3bb131d04e63c993e90d21047e2f284f5084904761d696d6821751cc1d181a7073a1d9c4db981124da1d0c3d340f9a1ee074c1cb821e81b355cca3983a3073a069c47d9343267d02962c7831681474dbc12f4093801e49e2047c3a12b61020635b908e80ab0f841de98230d7260ac2c497a1128d00de0dc800d8006024c1368971001a042c05280370b6e1674047805523a2173c45692230146000c049826d0786519c08e8e5701b248641c28db101f23e04b4a906502aa55ec0c98137032e02f4b16922f29ea564c2228080823b00dc2db859d011e01548e885cf115a488c45591f90146000c04992851c2a36c4b8681cb034205146b0410b8006024c0069467011e387c01b85b70b3a023c02a91d10b9e22ac8fc91ff0006024c1ec980d0efe5b9494287570fc205546d8856d0395028e00680030146047406e810a823b015404791d10126003400194671c3e003400183c31fca024c01b85b70b3a173c45591f923fe028c136808f07b2603410d92852dca1d5c1d18db102aa5c6c0e5856d088a564a02ac00300aa024a051c003012609b44b880370b6e167404792a90b9e22b4911800d0006024ca5f826d0b3a047c09b8c491ac1027671285711c59024e10a8092812f59d46d74093811e00dc0068093012e387c2db859d000640a425991d10b9e04744564097812e023c01b800d0b3a000c3d6809d0a0207aa04ec3d904f5025e04780931bf215dc70a4093801a2914001408f8006023c01b95e9001a000c8148156811f000c09c826d12e2000c09c808f014a003401b83cb0f0a0d6450683cb16b1023e09c8037000609b42db800d0b3a17341e18a0d0a0a024cb8c85cf01d622b404792232f6a479405e8137245e0a5409380a3012e0274b628a43282904e601b813903b20856af4800283b308542a48027001a0f2c1d8800313de136c0ec81eb07f221b49118e972e1a363210ac003001a27bc26d81eb0b3a0ec44f781d907960fe443988691d2e15c462b41578796055c5ac41eb8786595435c92bf30565604b5887152c8a5bec3339266827304e401b41d989c60cb20abc3cb06b206443c24139801a0f2c2db859d00060f0cb968fe50d8604e42e78093014a1e141ac8b588273000c00683c31fca1b0c3a288ab115a22d48ff92230fbe478c8f2979b02aa04dc1ac854303265034477410b814a13dc211943d1bd6134cb048739216d03d63058e1e806f042c001803704da25c407a8037001a0ec400181b30b3a519c5e38bdf2cce5efa08fc3c30e8a46cc2a140f5800600dc02aca0d001900de01b81b3175a000caf4800d00aa16cc5f7802716ee2e2c1e485fb026e05045098bd480ab0ec42ce8b7717b62dbc9624037800600348148037000659540064037801a000c01b86bb01ba13ec10a82190366028c368893926de535c05c87af083a076201bc10b0006003435c88cd0366015401b8bc709ba2ef201bd311127900360dc811f01ea000c01b826d12e204e415785b70b3a477c2e78e1d027222ac8ff85b7034a05544569223001a02943c291e506b259ba08fc0f5000600dc13689710272167491e83e3011e477c075821b2e3238f207ac003006e09b44b88139001a02942808dd7039a5a0415480f5017a4eac15782852a9207ac08f8ddd053a055c717429d8f0a207c1af8c5c850b1254341972083d7419414e40f584da14040e687cb050a07ac34189fd2ea900de0dc8e1d01ea04e401b802700063aac4c48e730ae2278c74c40f5855600dc70e81391a6a0f5401383b101ea3aba01bcd8f1a6a00dc70e813907aa003400189ef23be17ec06e8137028256bc74c4037806e0aae155800c806f363c09c83b51a6a0ab470e85b7006e3aba156ceaf1c3a00340528139000604243c2835b06c20d6428083b50b3a5cccbda91e5188a377405e81370d0624e4a06806d2eaa124c0ba88e28557000c154c501055109ee8e887d704ef182c684410b83662eb2006ce53037204e416782af0556000c13b81b3001a47c41f5826d0b3a17341e1827b12e20ab4282810b1f7222b4075922328760afc37282d1017a5ed4a468d6885a309b468e8294859f000c13b923d00190abe1e883cb1b710aae001800d04ee50741e186b92f42263213bc1b91c3a04e413b836d1d5509de13b8575004d09de006800307861ae4af597a1151615dc74c401589c66032006ce53037200540d9800d0b3a))) (q (ReplayFast.packedGroup 6 0x2dfc92d80c2842b00940cf85b70006025450682150df657a40664215abd203fa0fbc8a12199073e00685711bcd062e006890682fb00345d58b970f9e0d9a0bbc3cb0b6600341d6802303ee37ca066c00d161e2a8c80298191651015635c947704da0dbcb7d4025804a009e00180370a4d009601281b500aa0334013817d1a69015601b8177042a009c02a8ada82ef009c0068d36819b009c2b88d2c80ab167402a40a78b6a0f340114055821a16d4013802502ee1f042e788ad24460a741e68023053d009e0c581cf004e00940bb80cd021a000c293802502ee015443988690aea009c1b385b507ae21ac8fc87b30f6a21b4911800d014e08742ce97cb0bf652342a584db026e02f4a4c889d092e258c35d841c843b403cb968e72814f043429395e9014d033608680030a4e16749ae85710bd6381c70a80cd1c35073e10f802502ee009c10a80370b3a000c29385b5039e15c42e7821d06225cb401b8b32843f00dc5834219a6ba3822109c16d2699073e1d683d7207504be01b80030a4e15c458440a786ce029a07fc00d006e03fc5874027842a009a043c00d1d5d009e012817705c6003401b859d0006149c2d980270792073c04396e900461394748972d1d1d021e01b85270b661674097972d010d073e2d9859d001a00dc0f98a892dd1062e0da8024804f003401b80030a4e16cc0128177004e06d407fc00d006e5e94709859d03165232013c1b5161d009601b802716ee000caf4800301fe009c01281cf04265cb45e8935d2f762e4a109c025004e000c07f83d70a4e073c10c821f2caa000c03a800d0b9a074c1098b892c7e2e1210fc3670ae22f22109c8ad116a488c3ef9767042508660128027000603fc29381cf001a2f4462f963f078622ac5db91f9131e5d120e7c52715425cb42b88a9c81ff009c07f417dae5a000a013c003004e0094c12972d056a5cb45994095810e1bec0068e3c810f00345a24027804a17340138029afea06fa013c21f004a00342e680030a4e021c04a8029004e15c469f40958006149c2ce821f0b6e00342e69275285e47fc06a88ab0df659540e982a8810f00940018527043e00342e688e52caa009e0e981be804b00945ed817d012a021c013802500065d1c4408b8082fb00340128087012a000cba38bfa812b02540a240ff801a2f7a04ac025004e025407f857116f103fe2f5859917a9025600680fe810f021c04a8144810f003410f97d9004e00940be924d010d05f6440817d0491021e0068b95010e2f4a04ac025001a009c5cf821f2fb22dfc45591f9115a488c04a80290bd603fe2b88be6812b003404a80ff286e05f69ae8b7481ff0034061c90917a501561d689e4804f0514012800d153e2a4c5518571153a496454c80032e8e2a82012c5b7004a0114014802700aa03fc93a942f104223d42b8817d2cea030c4f185b7285e49d441088f50ae205f4b3a80c3008a576c75c40c3808a0efc0068dcf039e030c746417d808a003474789e31d7503fe02a802501fe0114aed8b4081ff009c0068b432cea2bf416a8029008a0efc07f89b904f5015601280292a4a00a4013804500aa05f4b3a925913ee278c57b417d80aa009c022800d13ee278c5808b29200a05749184055804e00a40be92590ae20154590417d83e6009a02acbf3008900960be8d33028a009410c817d00aa128c2ce84ef07b209242db85cf301a3ee43eb88ab115a03bc07686c923fe5b942aa88850932488c1da8c492f2a1f5210cc59d02fa00340128d530502350410c978d1aa90a0612484ef0b6e16644a285ce82fb1674012927502fa03c4a0096731036015453284eb0502136c2db80030a4e152c43184970d86577c7284281ace6000c29385711d2d05f60be800d1d5905f6a92802595b62ba40a281f100aa2cc42ce85b7286e23d436692f311e2488c01284db0a9a219424b80030b5e1b0c0be84d483e3003459a405580aa07c41408d1f26ba0922140c2490b6e003469580871aa5086612485b7001a04240118d1283e3087c93a882111ea50bc2db800d03e259cc740857100063a3452281ce83e350bc00695251d1d015610f8b2d0b6e003402a8ae115be2b64a9b80f71155015610f8b2d01fe07c402a978d04320a0492c857116410a0610f8b2d04f715c459b4219af1a07ce0068571167507c62db800d03e22ca45739559164907c600183c3043e2cb42db859b025e4964b3a8aed075a15c44148b37163603dc7f2874510d61ab41408afd0d7e27544898ab6825f003457890052dd103fe0068b45168249645934055801a2c3c5858b0524b22b52006c00d01fe0a14a908176801b0aac097827b008a0facafb805b00aa0034293826d077e12cc0f9959903e2086445688b524461f7c1568e1b2a3e316a156cafd1b6e58946e742ab855604bc13d804507d657dc02d8055001a149c2d984b303e60ab40f841f384da1b0c90d81f2855b0c441568bb3115a488cb128dd0855b167457f83c72f950aae13d804500aa12cc70e4219877e079ca9c95932a8507c62ce821880b70efc1b58d0300b60b54879969f03e109ee09780ff0006519c6c7412f806e03fc0bb827a81ff03fc001902900aa0034001828501fe0b8c1f6965b0786519ca8c875f025d0aa610f83250ae2173c58484e51c1103fe01b800304f60aa407f837f1d5609ec15480ff0556) (q (ReplayFast.packedGroup 6 0xc61e42a98006315214fc003167d0a760018d24850f000c687428580063532140c0031a9d090e0018d728447088c1218231213215448ca427b847608d48614249a25e43e411691a08487444c2a89076844722fc86c421f8d6a5da210ec9e70589084e2d485d481d303a493e866d0d0a19e40f78a31098207cc33792f909fe2c1c4868969265a0fcc43692232a822c7a0abcaa915622a940ab8aa681d349f433686850cf207bc1118a31021a084c26081f30b5219bc97c80e503f6122c0748e5f020e3d6ca7b821481d35464074878b264e1e8a10ac0c701923002109c10d0cf207bc7be867903de19fc1099001036e4f3a109d27d0cda1a1433c81ef044619fc518821504260874001848b08fe3c9c946916526aa18f48c3421da4fa4ab48b8859709ce0ec4a1f891c842b04341f885c1017a085495682110b16061c241821b8ad2086684991650aa20c9210ac0bd021a19e40f7848b1efa5942109c10d146219b41098fa103e60392109c67903de49f4518866d0d0a0324a1f821283df07bc0f84213ac62031c60081f38b523b020f8c3eb278107be2c2946883d3275410941cf800631020d1c003197d062e0018ea482fb000c74a40cf8006033a0bbc0031a6105163a293e52d4d04f622593ff0c8e1e6a09bc0031b1504ce0018ea6825f000c0dd80ce81ff1adc4979317122a583206ac1910f39033626293ae81873c5489d81151f2503060018c992a16359205dd13d226e11ac001913d226e40fc43b852b24c9029e0019782813b000c727409780062cba04ac0031c31021e0018bd880eb0f344a9405580060a1a022c0031bb100de22a8090804f335c5a2402580061cc2011c3c9241a57c200acead166a13b472a400dadf22b3a001c025000601141df826d006e008c1f49599001a551451a89fd058a1ae4af3400d801a00541e680270762021c006801500ea10040018045004a09b401b802300aa53445f98dcf14120ab203ac015076200341e6802700ea021e8fa93f480eb000c022802504da00dc011805515f1005600a859d001a000c022802504da008c02a80270b6653445f9969d0b9e22ac8fc93f51b6100562ce800d00060114012826d006e008c02a802729a22c2c5798bf307a61d6c00a8b04801b01d404383c70762167400180270b6600dc022800d17e6025448b8e8f03de2f3204ac003001a01145f98075010e0f1c1d8859d004e16cc01b900520f9021e03a859d00060114012826d006e008c02a80270b6600345808df317e613bc5e68dd280eb16740018045004a09b401b802307d2015401385b329a200345878e3b17e613bcafb8e132f4a173c45688af24461fe4b4d8137010e0e143a395f5070628cc08d8083048501561df92a08047000c01b802529a21f12001c03700ea00940018123014e01d401280030b9a2864012800300ea283402a8023012a488c45683671b050256012800300ea2834011809480eb01d42ce809700aa027401280030a46008cbc681b52c0e272c5c9409d80465e345774097812e029c01385b30006167401195e91a2a173c04e88ac814f008c5744097804e16cc001859d004600345788da90346025a04ed2230006008caf48d61080258946c04097801a2bc46b596252bd2361203ac0550b6a008c012859d00ea2bac6ca809709de4a1c63c951d036a2e3204bcaeb1ac610046ca40959b0635a4b128aee80eb15c40134055801a3644011c03700460ef401283dd1d66025c01385b300460094001812300ea0ef400680550b3a02543619253036a02f4a46880d23f203dc09e40958046009c00183bd004a048c2d9805504da0f740da8094812f009c2d98023004a000c091826d00ea0ef41ee800d06e2372cbc881b500aa02543618ded041e07a49ec836f2b5223acad240959496086c550935d17a10156012800d1da22d142ce83b509de173c4569223291a542405e92771d21008e01b8055004602540128003004e15c41418097141a0274ba380a726ba10046e740a785062be204ecafb0802378a04bc283004a2bfc2ce935d0df6029c6e88ba50e4237c204ac095004601541da859d0b6a0094001802700ea283404e85ad0e8a5d1c04b90c90266150409b81990622520204bc0bb26ba025c0be40bb95e659d454a409d804e15c46d9812f013a0f4c3ad84ef3019015601b859d004a008c00183c300aa0de450680bb018216b4ba38fe50e8a577435689d5219a0e0458d92b4818300940018a0d004e15c474b83cd0b6a2df459540bb8006291400180270ae22c24af4821880ab009c00183c30046009404a80bb0b5a57a406094770f9601543a789fc81830f342ce85b514965f2a05dc5710b3a23949ae86fb014e03545f287211d71025600195e90181008e01b8027017615c404a85710b6602ec1da859d004a000c0668a0d0186432409980230b5a1d142a081370332062ca4040238b6600340f981cf1c523aec1e38022819b16740068bfb1bea38f45a283c706b6008cab48ed10e423a4204ac5b30b3a00940cf8095000628340a2974701fe1bec0664145801a07cc0bb8e288177051410a85b30ae215d4043859d004a000c50680c30316173c45692232bd20de40b6859d189204dc0c9948d017a00940018dcb04da0ed400681f12a1239f472487450142026cbe48a330175030e0128a0d001a2a8c5f38bf92e8e) (ReplayFast.packedGroup 6 0x533402581cd052e088413796eb1e0260ac9b4895680970f0c0259026812b1ae414c8f932e0e0e3c7ca958130560c2c3c8878d1ec63e6c32d8f9e810f015408681cf010e0ea4053802501ca0aa404a89f91f964f5cbf596ba812b0b9c17d95a705ed021e0d180550552043407283bd2f26073c4fc8136808b0f3c16796b32a11009618880cb062d000e0c582cb0052000cbfa928880071adcbfa810d00aa0ea404a8003026657a4b1393c313b224bc053839d074207ec1d3872b0e6e0fcc4369223050e00944fe94710bea199c38584db09ea011416d82ad2aea0afa022c10d014e0fcc43888390ff221ac429841906da022408c811b01d6490c16483250406194c3ad824122fa0cd413f82cd062d00961d4841d02d610641028c0f0d221e4487f4003812a5fd402a83a9021a1adcbfb899b061a0e3c1d38325004a1e0c8be8045014e274c2a283f321be21ac0d1809d04fe09f47d3885d29b6000c0448f2c808b5fd41d4872107f621ac8fc804527ea0c14140840d055d00a6165818b010e05dc0144095afea0252053c0a7076a0c220bbc133021a0e343408177038a13d4497872b2fea57a4b13839d300e074c007809f03a20974133927883a3003cacb9243253a074497084590485074e1c6868102ee24bc39b95e92c4e0e849e198070d6e51e40e9937d0bea076412e82678ca61e6a0b5c37d02d60e64133834483b3589c35b9807071a1a040bb810d05fa07149e184f50872136cbfa839d010602640c381d9017a046c3fc8871012a01144a1813683b3495426b83a283a75ca431c8260838b589c1ce89d9278657a435b85af0e221e6c989924303b25922014c2cb021a062c014808682ef1adc34093c3125e1cdc4eb40878596062c1698055021a06fc1de8387038a27ac20183a5010e609435c829b305653340bb97a1275249e437786292bf905dec1185890b161ae41c389eb038a074cb5889910a0d021e08680e5055204340838f5b02ee021a154c10d05510b4e16582d303150bf61c686812ead0b4e0da809502660b4c0da8055071a1a04bab82fd06e610ac1b48467078e55d4911872b10da60aca9482f685fb04cc169838d0d025d5c484922310da0bf402283c706b655d4a94872b3056068a17ec94306cd0b4e02a81368597033c04b42a981920e5c17b417781e205da143c2cb067506561d680c70329099689c8551210107ae2f48954833b45cc37a917481e716a406740cb82be032c07983088197057c06580f38b464a92065c27902be032c06085a301e605041b281f9021a09e425180e50182032c7bd40f3876603cc0ce415f8196128c13c810d06b204cc02a83a901ca0a1c1d9815f0182168c0f58265055206747b0881310222104428839305fa1cacba883652cda226c18d84171efd0aa609980cb05e205047c2874506c9099615a8fd727be4fa47e593d70a860f840a0836483d709e415a80cb063207ac351944b1f39057e143836102be5b0c154415f850e01541b083a904ca04cca21815f055d0a1e02a8309075e54f4911886d061204341d48133037e50e4b5f830484cb015413284c7061109960868279094603941ac80cb04ca0ad44fc8fcb27ae283a132c28704ca0f24bfd428785a605ac1b08286898f04dc1b081ce872f031c0688396897f09e406394c6896719fc27e864d0c9644a4872449f892e54d2104c63b04111266a608d2083eb031c0fa449794020144bff43ff9ea21bcc7a9436f86de414c235905886df117c22b905485f319ac1ff424384860c6c17c836e88eb168472044699f363d8c7ca83d38a560f4a233c4670b420da2233c3b12c4a066418fc31102820da214ec31f053a573c1b94463add64ce2218c6bd1d6110ae18f831106b60dca213c0472635109644d8435008e064a20ec2b5057e0b6c156970d0773489408e436d877202341b6441986ee02341b3440d875a258442a89fa86f71bb41bd440b881611cc238845d1e79102e4b6847708c246f2202d097233108c688c8231049109de2d497e281eb09dc07a8d1288030daca4a41f783ee17d2151c20f07c65b9415194d887ef06ec59843f5a66e0604509426786b60b3413385a11266250a1f6c5a926690fa602688ca87cf5dfc230847722b50d362ae8d9f0b290a8e075815505460d341cf908d24650f867b48f65047e3b4a079c8131022210442880f287ab0f5407883e72be10f7e27c871487471274b8041a78192168c27381a6853f0e8c02a829e87bb015404b43db8912011c21c41e58a5a07947f5838287af14b459e43d388d6492c43b43c58a2a16a42df840b2e26165434b840921822a2c47e864d2725000e001884e8773000c58c43b7800618f2024c00300910ea6001856e874f000ca2b43a38006228a1cdc00310f50e660018c6a872f000c5914391800615e21c1c0030af50e06001857e86ff000c2c0437d800633f21bbc0031ab50dce0018dcc86df000c6e1436d800639621b4c0031ced0d9e0018de086cb000c7114345800634ea19dc0031d6d0cb60018ba08643000c5c7431f8006383218dc0031bfd0c660018e32862f000c63d4311800635fa184c0031ac90c160018da485f7000c64542f7800632ca173c00319310b860018cd885b7000c60b42d380063032168c00318090b3e0018b52857f000c60f42b5800630a2157c00318b10ab60018c4a8557))))) (q (q (q (ReplayFast.packedGroup 6 0x6f409b81b709820204c0f81ed064a10ccb66875702ee05b42b981aa82ef3e642328f9482bf16a40af40ff826e1bc401280032fee13e407f952a82bf3d643d4873707421b0209cc6f1004a000c09b81bd00f204e40dd942301ca05ac0ab81ed064a04646df85a9036e130404096cd0fe21e9c1d580c1101a21245de4157826e199c37880250006112c0dd83250e123d643c58f970a9e3e7a09cc6f1004a000c09b84c100f21a04a1193d7037616fcc0f952b0e12256c047816b181e25bc61740798de2009400181bd026e06ec0db942309820204bab8fe90f3a1e6c3a1815f09f210cc0be80790aca061c22c8139064a5924352870c82731524a5d89b528f204e203cc6f1004a000c3cd879d0e8605f409b975702be13e421985d12846136c7f481bd037606dc2608195064a4ffca5d81570326020c0bb860904ea01e404241778de2000c2d494230f520eac0cd836f02ee068a0d5c12313022becadc8b0882ef15cc0bb815d1ba9068e0b68a9b02361fdc3fc922310e24f8c2b98b9d12862e320cdcdbf02d60304406881323fe1fe4aaf811b152d055e0c6891f08b209740ab4195826e1bc401280030b52130404096490ed61a943d483a10d3e164c2b4938f2c3905f6af58a0482ef05dc8518457215505de1cd845f213d05b60d5968d1531057e040871282af36fc042822306ba0d7c6ae413984ba3bfc04241378de2009400180810821048e06480c7195d047608e847708da415208eceef08d63bb207cd29d0032006c4e3408f8de2009400185a901021c2433386810f520e7404740d58e8a5a9c384879c810b36fc6118c3718260ce45a64025810a1a9435881cb004a16a404287090cce25e495e95d4804b5e4406781bf1ab2021435c80cf0d6e0de435286b107ca05b40f48a8512f2085ca258024818354b40cd97ef08e902166ac80812f221c44386867f0d0202149eb80c101aa033c01240d58cce19cc040892f2c4e1cdc1d087288183020438686670ce61c442d48f590f521cdc3c8878b073e0e741d085f506a20d3c162846f26310096072809705523dec1bc802501823e4c1b082d102be0aaa042d4232bd20472040c6f101020354067800325de356407c867f0cce1a0438196a72f2204dc0918a0d010a1a74377413781f21bc406a8003125e589c3c881370f160e7c1ce834e8247025c9eb862f01ca0aa40128f951f323e747bd8379094e03047c98361055503e637880d5000604e435886a5039503560dd81570d4a1adc35880f9010216a4c0f94230d8e05dc0f6939d086603540be81370f4242340de85a90baa170c08384c12ee6048a0bec40b0b5217542e192f9303e13047e187930f3a0c944ea838d0312063c6df90431af25d8406cc0d9177503560ab80f902fa1e8406a417d81f216a484693b482ef055c35b817702fa1d1439b84b312f105f60c8966c82ef055c35880f90102607c249849511c6439c00787371fd2076cbce415781f204e6040871481f302042d485d50b86607ca1184c10cfe1a0438181ed273a3d64a3287a901fe1e4409b878b073e0e74317834f283e06ec1928107024606340c380f8824703943999683152e2c445628ae5155e092c58140f991f25f7c6ea40d9969a2e1c5d480f916b9020638286f10102000c27c8503284613f461a816b0b525a9c0918743086604dca89870700f24e743f0864d271227742df80d90dde003ca4e94790ab2096c09c8c390192055a040c1230e8604dc38296a70e0e020427c8503284613f461a843302d601e46cd939c82d712fca59407980f26082040d7910e0a5a9c38380cf02d602041bc879b0ede0c9404e857302f905ae06781230e86141c22a87052f22544c38383791366072c3cd869d02ee56ec0b54177810a0f0c05483432eed05ae1928097055203947cd8f9d1f263db4303820b0aa23e2c9b78f9682471c143788f5900060de4b368122826f1d0c4bd4123925e3d6408ec0cf0a0d046626092f924fa36fc0db81bb023a04646728b730cde34144a1820710da0c9491183c52e1a346208cc919023104760dd81b70cde170408e950f17522c0c3df899f28e61b1c64783d5064904762608d6f037606dc337927d1b7e0d6c08e886d24465c340918a97162a081c1fa8324824749f46df835b023a21b4911970d10d647fc1e781bb036e19bc0ca8137040e03c40918324826f2efca188b5c824750d40854119887e1422065c78f0ad5029e3a18f58812b10dc46d8434810f484c31388a50a6e126c21b407988ae117c8a6404b825e06fa022c3bd131d00e601c80490de20eec4c78002807306e404b402980f2238a001c2cb021a062c014800300aa021c1e186b9009660940919801036a02146078263074a574c201818f032200e41da828506ee0c4416d8321040a03240788f8b0f0e3f8a01cc10d050a011401c837706e60d9c19680c9028203c47b187871f8d00e61029035063e081408680c92a123e2c40680390f0e4fcca7b80f10641011615f80450555012e165805500960ed41d8830880970b2c014800300aa012c1d482db057e0aac15a83b92a11012e014818b0596000c02a83a9021a021c35c804b0532375c04a97072772029c89f9137095e0a72053c6b907860a6c13882992e0e375c086838f2b0260ac8139597049e1e4439b96830e1a17d4283864d0921012e1d486b90786) (q (ReplayFast.packedGroup 6 0x18ac21d865513521f8423c802900c25a0a05ac595035e041a01cc65500fe01840598193028e265451980b925be055c01c40b3830206a404885a5007300e40df40918a824eb404840618a2a4dc202ac0310c56014c21d865513521f8423c94ad00525a0c086807f25c2529c02a81a902ae0184048d29b0a6d0186a589370806318ac029865513521f8423c80292d06043403f803125c20154967815700c21654937849b093a4a6c2fa802b020a06b40d482df05620c0a030c0530fc211e43158655135200a401892e100aa4b3c0ab96830b260184b2b937080c300c497080530caa26a43f0847900525a0ca56824700fe00ac03081ad035203f4937926b0ab24dca030c0530caa26a43f0847900525a0c03f802b016e00c497094ad048e04340308303056e041a030d6830326156c9b8403180a61f84211862b0caa26a423c94ad048e00a4061968303ce018401080b70172054c01886c319f500c623c9683021a195403f8031012215840c94091aa02165439785a707765cc40df40618caa26a423c9683021a01fc0158031020604140bc82bb041e2784b2480c0806311e49b8968280530434029865500fe18ac01880b300560184ad58029267a1f2493740298a3a147c01489ec80c304349654031821a014c3f0847908aa52b4123822b0c5619544d4807f0bb600c40ae813700c2024405a843a80c304dc018810d0fc252b412386551352018421180b58326118c05a92de80c3014c3f084791fea00c484380610caa26a478d8137295a176c0ae845504564eac99e81250cc6230c462929f0fd20e049ba85490aa64114096916e824b4eac26594ad0caa26a40188125048e04e40c983152f8904e602985db0fc211e4a56862b0caa26a4018812502ba057c3788142826f52b4029865513521f8423c85db02ba00c40928455045601fc2c4859102724eac937854926760e0444688c5012245a48b78631262902460488113026d057e8b586f70df245ea0aecff71e3a044c8b341578caa01fc89641458e1e062c93785bf2cad050e9d584bd09960434123807f040243bc147828b0caa01fc0c9882d02de5e8c11482b925da06fa09cd4ad0c56014c32a89a9024a091c0c994a70a7614e4100828f0f55049618394a72b1900c6a5680530c5619544d487e108f21154115807f0bb600c478d8f1d012210ec291837f111a231433186f10dee1be47908f1f0d2a0a4c3624091899a049478f4031a95a014c3f0847908aa08ac2ed803122ce3fd402c8181208a4dd43f387e9253e23141bf83810cc6148c2968549275656348b684cb097a45aca8188bc806352b4029862b0caa1f8422a822b00fe176c0898ff703023f1c01881370876148c1bf8899113e22343ff87eb118a024433180050df2050c7c18ff8826f13347fc81258df2198c461929f273e0e02053cf29014e3b947ae41238a2a4d4c2ca411d91da2cca08ccd350d9a3aba088c125092a007207fc0cf07b903ce07985a907b903e636a93a701b312d42b14027804e2cb206ac6832bc903060db81b5053d029e08981111dad0296249840b0039027622c801c811f105c00e40858b7e145450a953f2f1102062df952a80f31aec27c9804803b01e400e8df880f306f404e401d803a3954729811901390076729801d0006394200ec08f010a2c4c03c83cd07620fe4435886d23fe47e40e39223177a16f4b3980a52ad60694a2a80ed0d92029c72595270b42023465197b5033235bc062812901020cc400e40a7a3f254c43ab83cd23fe16f40d28155010a02741f8942d01ee0c9203ccc2f00f2029c04e81b71779029e1d880a50b7a067c04283cd0f5a02744b2886b10da47fc8fc92232ad60694a98945501d6055458987570d8e5cec9cc942d1c9657a4a938ca2814b16f44ac8d1680f3027403c8e52811f06dc04e408583760272040d2191b7d01e60db83cd076213040408a45037657841e680852c62265c42c8078810b35b4b868e4081030f341d883f10b520204b53874527ca14540dd832502d60fe40ea886b01ee2eea040c3cd07620fc426081bb02d60fe491280c080f32b942608b1c804b162c95e401f8b7e2542001c6f1004a000c2d48137003e0e3403c86670f1e4c147ac87a70e1225e405285d480f3007c1c6838b01fe04dc3788025000606ec0db9423098206440c780e5010215241fa8079010a0474047816d014e050467994dc814f048c4c08b2116122ad41258ac8811f023c7d6846d1dbd023e1e984771db102163788025000604dc07f808107ea01e42a481bb2846039400f818f02d611a2040c6f1004a000c0dd80ff2846039400f8189031e0e341c58137036e130419280811b7e05ac042807901b205747ba8f6f07363d7a042c0250de2000c26081bb003e0e2c19281b7026e020408c838d010a03fca1185a914d205140fc851729761a42040c6f1004a000c00f80ff032204dc0408a6927fe0f9a040c5a900f2049422c85d1089617c42f780f880f310ccb7f80a6803f03fc09b86f1004a000c0dd81b72846130404081bd00f219cc333868127ae039409c817701aa1c2404784331eb2303c0af872b0e6e1e2c2fa846f003e055cbd48288803f041c00f914f22a244048658ff104fe24fa00fc01f0192105c595401f803e126467a8d072aea339a0bbc0ff02721bc401280030376508c07280790ce6) (ReplayFast.packedGroup 6 0x4d140b084ad05d20bcca4683d11029023e06c8647252e003cbd38f170c2a1f84785939b1dea006c9a580cb011e3c940828f23061e054a047cf0b1dc61e3c91d87071e420b0c15282851a7e13e40478d28819703643239297001e5e9c78b86150fc23c2c9cd8ef50bce186c7918529019604140878f24820b14a4199863f0e3241c446e88d70e59032e78f8f172e223b54257827f195e333426b961b019503663239297001e5e9c3f0939b0a924d2c00e914f21063fc488080d9045e04142f3861b22a60384820810f1f2a0784413802e821f191c94b801b0032043c99d80f32691043e25c84a0820b1e3c880822f1fe248ec38382c322a204141528f95050a13e428194cc81b300cc8a7908322024554307822f066618fc2f6883110663f9c44381e320e21d7417191530e2e186c3c887548117082c323929700ae1f849cd81272696025c28a8f2701b249b4a16808b274214f43c88132811750b493685230a920a64107808b05c21e440c7920881174354019827f072a44248be908b021e08bc04592b70bd9083e4c98f8b1f3e083c7b640d98416025c0938f270c8e4a5c00780190fc243548c280d9003a00cc2918549229e44043078225045e0e0c44c8fe703c24a54a738f94844b1e3c28a980b0ac64c1430d871d09360be491d40d981b226fa107c3830bda20dc44f40978416191c10797f104424d0404b42218442057c0618f1684433c6c00e914a812f088497a80968443285401285bf2a025bfa107c6190c8e1c249e390ae841745940a28f268413082478d814522b1082609c815f1e31049e793815f22e1025eb418127012d041601787e50fc63f9c90781e1020a45ea0cac18b24920652102c5bf0ac508060128a6083f718cc0fcc19b162e05f20f6c5ed06664d620f4d1d923aa1bdc8ee41ada13615442024061835a01820edc4fd303d07660de809683a746fc09691b083a31b6c36f89fd150e26ea0e7c64b114907362c5926d27d629820e3cfaf0aa23dca0e2cfb30aa63dc20dcc047086a06d62d29420835f3db42a88f96810f16fc0439410835b15442a790b483574534096915a8353050c8a441a3a39a04b48dd419d88aa0e420cdc4550701066622a841e832b115420d418b88aa0dfa0bec455088505e622a8440803b11b400e417788d60072044c089003905ae270801c82d313b400e415f88e600720a3c57300390516230801c8287117c00e413988ba007209bc45b003904b622b801c824b11dc00e410b88e20072082c063041103fe2ae852081fb18741ed40e787da03fa06ed0f12fe2044206dc61d10c1021e2d285bf285a1454bff86510a7e4a5c007808681a70124a39839d28ea555406980db264e1ea206dc7670f36062408540d3809255542e287670b1649b42b3807d271203a4b6740c388ca0072024c0cf012e000c02440c1898203fa05cc7a925661e8a05bd45f064902d628a895d261e05a413540b386f20e3411340918092025a032c76128b901868e490ad0ada154c7e1832480ab42142a991628063124405284f320c500a65a880f118110086029862b00fe19543f089a908f20084014926b00ca049c018843b00aa04d44644055805249ac970862b00a600c421d865500ca52b403f8327054d00c602987e108f2008432a89a900ca049c03f85db01ba036c26684cb25c200c402a851d24dd015699e95032e5500e63878039166100a6010802900a61f8423c94ad0c5619544d4820f00aa0184048862b00a610ec0d98127060e0a4c153814f044a039a032c029012e055c3158053259e1f8423c85d480c319544d4807f099a12ec2648127126e025c032802a80ab18ac02985db0fc200a402a82b9056611e4059820100c2008401480530fc211e4a5682470caa26a403f8097024e034c464926f051e20b444440b38c56014c32a89a9295a091c3f080290bb6015415c82b30606064c097950308f2025c96785d48123025c030d2cf02ae175202ac4790e1e00e41fb818a806300e425e8144804300a402987e108f2176c02a82bb00621c3c01c818b166255ec03f80290376008201cd16b02be0672010c021012e06dc08140318caa4dc401893ab099252b402a82b1056e00a402982470c5619544d480390122163c03080b304020a44b0a40b385ae0c0ca304091899212ec2ca851b0d5e4b84181819280cb49bc0ab965680ab00c49d594ad048e014c32a862b24d601542d78091097602cc99d80b50b8e01942ca9709040102d60598031275602442d7810729ae02dc4b893ab09764cec32a92e10b0610c2059c65526e1024631587e100624eac02a85af08f219549b8926b0caa01fc9e28cfb2c1a13542b5849b2e950156935865500fe0c9a01cc55b0ac25402018c0310a6a00e4029802900aa051c030c07f005655ec05c809702ae165202ac07f00a600e401885350a7652b412385db263a195403f926f0172165499d81570f3204ca018d4ad048e19544d481930caa00e403f81a9006201840484031a95a091c02987e10caa01fc018926b2af605a4937403980a61f8401494ad048e195403f85a50a72025c01c957b24de05a4a064039a95a091c32a87e10a7200a42d2809724d600c6a06817526e100a602987e108f252b4123862b0caa26a403f810d00525a0c018843b00aa00e49358135005602e406080b326d602d2060c0530062))) (q (ReplayFast.packedGroup 6 0x6d402441b983720122102c2050091055e0ab8048806300c40244087810e0122040c08100910bdea138048804b00940244095812a0122179d81f00910ba624f804885cf0fd402442e191be012216fc3df009103a607480488427084c02441ef83de01220f9c1f3009107c60f8804885bb5cbc02442db9462012216bc8fd00910b4e956804885a33d6402442cfa7820122166d52b00910b2e49280488593285402442bfa962012215dd27d00910ae64858048856f4be402442b5986a0122159d02b00910ac6a148048855f4b3c02442ada5ce0122155d26900910aa62df8048854f169402442a58b82012214fc5c3009106de0db8048853b13e4024429b89e6012214bc5d500910a4e2e9804884f7174402442638b520122130c5a70091096e0619188820b0494082424980921694a054241865208d460e42318bca10e2112c07311c50276248809c81171a3c0458686844308e486a4217a1aa255c11682391e15081e839965884034fb49359585014907367fe811322d906fe7e38113208906ee0898fd51fee3ff47e38fcd047a03820bac827006d046628e8a60821f008413040f18786509c3d495930e3a5172073d157003a3c9a041c23104f60922025c12502163c6a022cf1d02be459a014cc7f27de333200fd0d522ee4124226914280330464755400d801a06ec041400d808a145400f800d0a1a096c07881be801b007c0068175285a604c500877d252e006401484b5040900a650097ff092e16fc0144045803e00344cc8175008a012c0c896690ada1df408780e68267472c0a191d681cf04cc2844091a39604b48dc4045812201140df404b82ea039c02581cd01b206ac0eac4272f4d012e073801f001a05d41ba804b168e15b40d5861d110507363f0976d252d039e00681cd01ce5b6a0e6c01f001a597c0ba819306ea012c34787091eb1012e02580f2826725e47ac410f88623d62079c10f024a00748da404ba6123d6200fc175008a012c2df8a15003e08042ea877d27d606ec2d380f3252e088400796db012a0442025c0450095032e0af813901863cc2042d19501fa4622041d65f0265012e048804a8053226c21b826325bd005e347808b2475003602481750b7e00342d281bb142a4c3ca0887750efa1f8494b800f002e26bc3d482930862142200bc515031e02140da400d810606dcb2f8175002e0dac1b883752752522c98281bb001a15b4452809c801b16a4a459305275216fc3f09297001e4c0c006856b137a146c25887a8801b4a5c00c92f50fc216a41ac85bf21520cf430192c107420f0c99d97d3094254ac91b82c521aa3c0400680292f7a0494771400d96622a9c5548a8f001a1bb455640178106597c0ba8193260e032c04e81110fc2174c1a9877d252e5b6c18980172675032e06581cd0ada3f8410041cd8c361f84460864706a65b6c343877503a9032e2df80cb1182498cb6d40cb8c3615b42b487750b1602e2041c5bf2cbe05d40e685d5032259a42b698130eea020c5278fe10171020e0ba81912cd215b43be877530260734b2f8083086202e431381a8810705d40c89669302606ec2df81cd0baa06dc284842528460394065808302d9032e0658fbc83ab0f041494137840e2cb2067c3cb0ed1020e0678241033e020c0678b1f019e008c09b8083166a2c1c1ec81d4810706f426d81370106085c1128c9323ce5fba112c4db026e020c10b85a323ce5f9a10bce07195a1f7437341bd8192031c656419fa846000c1fe4137837a03c606797f50481008e01189190091008e14780cf052e0c942dd8049044e26b4112819f020e13e426d829b07960a7468f83b101e2008c92893d106b2031c0418089195a30e410b8136853b012411280c9284630d214dc19f05350a5e112828f033e012427c84db01a60a5c14dce5f1c0e168c459942319250a5e7398d3501e2270a149c5a927090896067804909f22c7ca1180cf044a30d2148d42300910a3e0de8048844b034456340cf8a06033a10bd38b044e1b54453967104c1077e30681de83671acc10b8608812308940d98090850f16e41e691f5254508c611890dc850b396c4138e868503169c93d41d383a6030c09c91a884fb04b487a4275a29604b48ac408b811619f42f2938f0c3a09c68ab812d22c9022e33e808b0fc218740d5408b811619dc33e867b0bca48fa137cf55003a46e209bcee31fe204dc7f941ed8c7e07b212ac26f1e6605148d2408b84aa187c33e808a84df3c6c09b915884d7218496f85e504c6006494b4197832e3a82133d06d1df208bc83f42638bce10b425042218442162c2d2825b037d0886317822084b7546c766424fa096455c1cd91788093012409941aba2ae459409b8f2681b303640a28f3f024a47120d4c1ab02ee06a2125d70d244a0e22123d4bb0cc9090e849855122c90906113850684530644088422789fa08960018132841f231c01b41e185ba5de20b0c1610aa6153c7e74161a02615447e841539f5e050c7da410f9e9a04160bb8f3881b33d340a18f3e8197050c0bb8faa81274e9cbd3809304ad02c69c880e6809b013426c40978606054a047cc210eb63172045c20b2fe2152410581272696025c32390d503824a5c9cd800f00ae022cbd380d91e2e3c7c7718ef5008218540478eeb0a5604a41c18899112e497c3ff87c7100610849b380af0162) (q (ReplayFast.packedGroup 6 0x2c00e8f508017002c8b991b701f20252116c2a900ca126c14484df0be902568db956f055208b404a8011001e4a5c40385e5086614dc17440f984c21874bf888c10552003c21c8205096a0a5a005c657024a3cd4097810b1e86002c7a793071de209ac13084b504821f848be8f110462152415480f90b2a3d242ad92ff1df509ae3138823086e0044007956f100e09d2005c10b1e86002c8be8255a30a0904127c65127fe08b494b800f0129090613084b523b5002e0858f43025e195c38c800b04c212d43f08f110462152415480f90b2a3d242ad81f91df508c605b93d30aa63bea005c6570daa3c1c92085230fc23d240058ef12ade0aa4116c26b1135083613180b68407042c0af8f4a83f31c640f641f1a2fe078e8bc86f3230507762f284df0115074e321808a8387281416b41c18a6e1e8a0cec2d703e24d7a0b1c2630f51056e0ad854f0aa242920add1ab213d04ee02090f08177074c25384ab01763eaa090cc391c0e0d7c1b08dc71ce635ec1a989af0f165292065ca830649031e0c38a82817f09842688591052d02ee09c8551214102be09094da815b032c12a409b851e0c92034c2a914e61574184406380c620ba027c5f513fa013a020c00501760102024cfd72756035c140404180d201240578005030e04bc020806705f603f4023818d001a4e9c9098db5217a449483d9123207208ec0704069809202bc0028187025e010403382fb01fa011c0c8818d0a92026c03480bf274e484c18e8143217e44bc176852d1b0d01a680e903d00d207ec0a1409b825e010400280711fb60bca042c2ef1b1d01260c3812f008200140338049018e026c05680af05f603f42b68415032206342a4813b010a445c8289099276636d4094806921b60c8c9a281c1007a223a09dc187025e010400280670092031c04d80af05f2146c2b682fb0322063409d9113209e4ecc6da966506924364bf2827326f20c748cb852d05ea365a09dc187018e06442a4908100d207ea063c0af000a061c097804100ce0bec07e8191001a36d48898143222d02be0c3812f0082001403382fb01fa064405780c70276050c8d1413b815e1524320806b03f1031e057864100d615240fc80af000a061c097804100ce0bec07e8047032206340068143274e484c18e80c7204a41b485982ed045a3052063c31d04060ca40f1822d01061fd481840af800a061c097804100ce0bec07e80470322063405780bf001a4e9c909831d018e090482c90ed238608b407040c7a04642ac83590ad046a534a05fc0050177121c17940af825e01040028067032244e2033c04700e611f4055402d85520a5a002c041030e06440c681b7025e1524002819d001a497405d80bf209a4254888802d06664fac8c7402d80ce42e486b81c1025201cc05580431f4600b49a2880510121f1c41a80af200659e49df82a1018e463205fc0bb025e00140398041033a02ac021802d001a497485c818d030e06dc2a4824f017e42ec8348f7f0386019c094832902c6201440487c7106a02bc7ec9679277e0a8487480c78c76083205fc12f051e06dc0c6818700825e240ce800d000a42e492e80730156010c05d824f005a0644176827d2af208c4296831318322ae4610813b063a176405f832906563dbc85280c70192194438e8c072ec630fa05fc1c120f23e340ad80bf018e1f0c41281dc862708ec116911d223e191c9a8427da1724974127827d047608b4227911c84fb09f492e8ca884fb0bb40608c10849f40848169037045a078e1948c1c817706740c6817703c6417c0ce8005031a010400680bb03c65e240c8828f0a5608c49f5879a8463389c627835f1bc9078e227800481770014227818d0322152405d419d800a120417940058082061c0c6854903c60284118824f04fa14ac1e9803f033a226492f87ff0332181430a8005215643b41899366800b00fc295819d1132497c0cc86150c0a175c44b92990ffe0f4c0be800500d24d94836831385c607fa13ed05f0a92066c44b929920b618cc0be8069203d093e11891b503c615240cd8897253246b40c385490c6605f403490a68463061c0f182f90b160aa4245829683c7061c2b6818d2f1201040c881b7051e00340d4919d00060be42c582a90ada467414b864516ca1a34011861b17aa55e4616409f813e042c189409f813e04e406191a6813f0c548d74041830e0634054831b09460c8404f82310ada08ac127812d04a609343c58bff01220c7c308827d20c201040f1882b10fa14a4210424f860604b618c812d20b60e6c8e24231813e0634227824e813f02a404c809f030e08c404f80a905e60c6ca5b8261030e0bec90987a28463063494b808704610c86040831a863f2ffc82b90a7224214b4178c2f106c50c6e179812f06360a440cf82b4863702a4097850905e50c668d6814323690c5e0978508862b04b48de4313828605dc8d2431191f23072187d1391e32440c4589162861b168444a853086173a64661893b1c390c26130922c860f381c58384e71c350c160978b32821f043c12f43038116005c6e24275855214da12dc2750272096a13ad18b025a464a08cc2750272030c8a4404982320122078c0f10091067e0cf804885030a04024427784ee012217ed26300910beec09804880f301e402441db83b60122030c06100910be65308048836b) (ReplayFast.packedGroup 6 0x575c04640c387965a12046c0bf034a2d545c9808d17a902fe1d8881b23fe488c435802907e6029c1b095271b2d029ea938c4e8133020c00f808f044e02942478669016219d414881b700460434072843b258e109c053815501760f2c04c40bb96aa0d845c9409980f2008c086829107fa557440d91ff244621ac3738028811f020c043801f044e084c0068157011e4cc49e48eff1889023e00f82270522008c086800d011e0444a4495572fa65a0a047c01f044e003424182250e25021e1488263003e089c39a8fd705fa02c49e59608810b17dc45092c9073e2a2a041c01f0046043411380a90d060b74ba182110d6e487203cc00d051e01860978324804704bc011404f851e2c1a011c00d003e0a3c0018291036e2c1c01182b90d6e24bc14697d313a6522c937804f15722a8459c8a2f15dd013e00f822701a900ee4bc804e8047007c1478227036e0adc59a82d31535007e01d812f001a007c384820d00c200ec00f829d0046232c008812f0c5e06dc00781030daa004c51280db001a5fc45998681010605fc3b18379058e0d2c03c408383261e3c54140618076007c14e80231196004409781b7001e040c36a870927420a64512800d2fe20184be68ff280c305140de8ed48047007c00697f104e1007e006803b053a007c878956f01e5007e097800d0136036400f818d0259007e00f80d90006003401d829d008e1b5421b862703d604bc030401f835200ec01181b701b2000c14e800d008e1b5421b8627030e06340c8831d1506410c86a95910646007c17a8b92810309d4092826680df07d4583403b801a00ec03780150322020404f83550f35020601d806f002a00348f5811880df003403797f1041101e633986670d02578c1a381d1043901be00682310149010e0af82030216154c77c403b801a010c01d819100de5fc408882b92add01be01d8191041100ee147803b00de01e400697f121e2043a03cc07901020294006812f018e0c9203cc06f010202940238079059600340f5843900f200ec04080a50132010c165800d0f0604d413486bb0d4e01bc25d8047085a0984041857d029e0ba42fa864b0e25020e03c803b01020b2c00680832b824d8c3298258810701e401d8081014a026402182cb001a1e0c09a82690d7606cc0c682e880f301bc04080a5008e01e401d812f008610dc10f83fc81030824037800d025e0c9451280fd0596061c0c680af150501e6037803b008602040418253269e01e2041c1530272042c7d8408181023ebc0a28edc8103057c09c8eda80f301bc01d800d025e0c94021825704b2289407e82cb030e06340e380af02720712037c00d01ba046201dc00d0076037401d809f00de1924040406f807602b40c38079001a04bc192806f0186056a037c079025e010c01d809f017e02b40c6818704b6003419286450d1a186405d8120807701e4006812f064a021c04786d5010a039c0528047134610dc055803b0c4e01bc03895c10106088c1778ae902d635ea073c6d5144a4cbc3248216810b04bc042408f80860ae2043c12f001a23549988067188a3bfc9d39707029e4f4c0c94085957205ac61f4079801a04bc1928087010a55bc00693ff05964cc4021812f00ce003446a929d08964f4c92b800f0bca064c21c814f0a6a092488a80791e8a2ae2042c043001a04bc1928087057206dc04780a5031a0212047c12f001a232c9978011001e109c32286490c8626d4128810101ce0682043c00d025e0c9406e809f015a061c1808645010303e4346407984ba3bfc1a9808e8087021c0408043013e063403c8085804a06e203cc0430102027c9a082de80c3061c0c6819100c2101c18e80850359010e043804300f25e9c040811880f3021c03c8a25031a0094a884079810e01e400682cb036a048c0c680ae836b020426681188247021c0c38081025e00341538a83016d039e097811c815f0ba44af40878102082203cc081010e01e410480af002a039a043c12f299a021c15080430156039e340809e810f02b41f480a480f3020403c8015041102060068081025e52aa040c00d010204bca66929c81031aec006939d2fe21c3a006c081000604bc183800d07fa0ad2006c51501ce076c001800d0552021c1a081810ad2093c98740878552145415393e705921b549838627036a229c0088295081209ac091834d010d0ad618382b505910c1e0ed80e70866179421a800f252e076c073862f13460362073c04103b6039a17cc04102210b1e10b8ab2839b07347914215842a53120ecc075000639cc0ec807505220a3c0b581db064a03dc4069625058d02c605882fc83b3076403a82d3963e2c1c1ec82912d922b1a03ac4db036e0adc03a82f905a62a6c2738bc685f32cd42738e7485a7136c147830704c600b4192816994be03dc4354075851e0c1c0db8e71166227045ed4015851e04ec00182a104c20b4c09782f9008206dc0c8832500ea00545ed812f00820c9402396751bb64f0c1ab843880eb09840db82d302d204bc00a8a9b160e16e41d8967512b22be456d95e9160e01d456342f9830e010409782ed9a1a0c92174c5170e3a0d02150c9a32e4a5a9a140c6310cba4ac42f6427d9e3608f48b342759dee05dc77c427382220a6c079402b893612742fa8449005508c69ce871281f3098c5274095812a3d440a291c6812b)))) (q (q (ReplayFast.packedGroup 6 0x6e166868a801708ac00597f10552012a005c12f0456016400584c30089002e11580590fc2006c005803901123c6c78087e104560164883826100a64e9c5248c43129e4ffc9e98043016d002e015822b00b2105400587e1220e000c9d1805f0566014c0fe8a491886104c7ee8341129e163c92b93d329f206c40f18a6680bf08ac02c87e11e0100ae3f0822b00b200aa00dc7e10456016400d802b8c563c0200dd389001e006c9ce82a9087200ac2b1405d8df23c7a025c2cd26650116025804480b304bc033403d807a435411c823b1e3900f686a97171e2900ce24780ac801306fc7754007800604bc5988b1f15925b0c58440018cae04bc053800700b2017c01e806b022202d404690d51e021834019800100ba021a000cb1f00021f943f48fe7118a0022046d70700a63f5c31593ab070a41bc1df82af029e0afca128519286602340c940098c1a00ccb3080090c6a09e406880e51f1502d603580070157055c1094087a20a044c08a8fe3243a3e2a035c657000e017c23c806b007a443c071915680d749744d9936e80bf0164053812f000614240254059814e017c02c804b0986025400387e1098a195c0358ed50482021cb83874d1299021e05390d505323c0413f8c0280d7049402fc0c1014e195c003805f053653c4130879b005a114c8e7927080bf029c02c80070cae0e141bc925d2e0e4354780860d1e4e443c092803300bb18d402e820f2cc1016632b810500af0a6c08840318aa607e2003c657014e04bc05280d9053600c400381b71e4e451c11f80b4809b04bc07280a719a602aa003c0070a92029c32b80d9014a0a6c04e818905f64eac86a8cc7007a00cc8b2863300be05f443f8036807b029c7934031806206240538657013a00c41c2970721aa0364003860d0a92066c44688c5007a08f478c8f012fca052402b81fa807b59843199164806304bc00380a70cae0364052829b013a1e6c3ce876b010e0d2c149910705ce3b049d580e5042a435476a88bb1f2d001e053865701b2029414d809d000e014cb838031070a41bc3ce40318062029c32b80a5036e04bc06c829b016900c60538657013a001cb8380a5056618ac147812f064a00c46a38f19031208dc541804d220500c60538657013a029400382b32e0e04bc315828f064a00c411b823f051e04bc19280a70aa2153c01e804d150606248a2404d829e0ba41a58653032617d41c2836b2da500f6053879f220d00c605385510a9e3bd479281890696441a003c12f051e0c9432b80a721aa001c780823d1e3215442a78ef506963c92003d0d5025e029c32b80d9013a029405d827900623c64019800910561fa40008037000e01647cb804d1fe500c6097828f064a029c32b80d90aa2153c05f8ef51e4a0d2c785806b03be002401e8eeb030a00c46398f1480d701ac3198825253205e205fc03300be05d400440bb825e029c32b80d9014a0a6c07280ab842a3e82053c0c7015202fc26d80bb0156029c00780a105f24a740d440ab825e019c0c3828f025e010410c40a7817e136c05d80ab007e029a055c0bb025e02ac03981a8814f02ec05f84db091a01040c3819114564dbc0538310817f061c0c680c70176035405f8481051e04bc02083252086030c1cd915b0aa2422206ac0c7025e0a3c243847d030e010417640c7817604bc1478041064a43c4063915b0aa2061c84440c7808243c40a19164817704bc14780bb0a9247ac0c38242818745242a8908281770104192403f822212340c8818d008200fc81f9047046a4dbc81a403f822206440c680bb045604440c680bf091a030c8a6803f0a5606540c584a7095222648b98f9b24be538c0cc861521a9030e020839b046a4dbc88040bfa296459c1cd9044817744dc89e839b207d023603e81b702fd01a6046814d055201a205cc2670aa63d2c898822f21f502d61478b5518562ae44e08c3e81630ec452f96bf17f1029e0c883528133122c32281dd0d15023e00b81d305ad022e323808a811b0aa4bc4842f00d301a405a40878536121c8318192810b000c28440838dd6047400c8ee7200e40644588fec80f3000c18b403b81e600a6bf881aa803f540421d400d82520f5c8b040038006007c11382b7001a008e1478e1c801b06dc00f828f00f2008c0868227001a0a441d880830186021401d83590322063c0c483f310da21c49118839010e0394be994e90d6e24bcb13828d0392522c9b1838f005249bc0b089bd014e029418081130489021e00f80790046020c1d881b70186021401d835907e621c43fc8189031e064404382270426003415c808d0236045c86781c71ee603ac2a981571e8a3e3c3c190e326c608bc1b5816518310236086808c810b008c08680bd0572067a01dc085003e00ec0c3808f036e030c03c80230522020c131810d001a026407286b7125e589c146811f01720e7c1ce80bf0e3a06b41a881970175026600f803b030e023c03c8023036e043411382b9038e02365ee81d91d5d021600f803b030e0634047807900460a441138025021a49cc07283fd035d00ee047801f00460a4411382130b2206dc086800d014a123c33a8669011a108c07283fd0132060405780850076041cb41409980f2008c086829101ca06ba046c01f011e089c0528669016206dc06180230522020c10985b1021a026415c80bd271a) (q (ReplayFast.packedGroup 6 0x1cd2000c00122f1003e1548261052e0014079855b274900360c4800480175b9475640058016003c002813b03510016005844f002a000c097800f0016001404d801d013209340078015025e002c002809b003a000c00b878b01220264129822b0322003200ec00f0346153c02a4015825e003c0059093002a027c0398003000a06340c880252a22026c1aa84510f36051c2a981e91d710056005844f0232003e097800b2126003c0c68015004a01040dc809b04c20a5c87882a50aa2007402a80af01f900768e0810b2389003e0058047000606340c8800f04563f6c038801d0cca2894b5a8008803b08ac15986d50c565c1c00482d90e825d6a007c00b296e0a4c02080b704f606440c68085096a43c400782b31ae2148c849855104ca416c893801f05e2472a007c00b0082021487884b5296e0a4c05b827b032206340239093001e21e42a8800d003e472a007c55121ea416c00f80e10265003684981470aa20994893855f21e9002e093800d0016036412a80f280170034079812f212600ac2a9809b055215b42b5930f0a360acc98480cd012a007441192130016003c3f0938900523d3478983ff0c0e0a02014c12521fa3ef4899860f04fe405a00ec02b0aa603cc00e802880573d5c09291d8805300a40928f551e123bcc90181e48053475c87e8fbd20be09fc0f2401d9136002c3f0801d024a44cc0fc91d6803b3d540188f12801b003421e81ab000604bc849855101360c0c2b682fb0f1e0752006c003025e424c00e802903560144029905b21ea00ac147832500aa005c006840e8057424c181856d233a00363c5822b001900a600e800f168d0076016802b003a00a4154854903564d2c77480030116191c849802f0c361e443c5868b261e0a24936822b0bba3d5c79780630c7e0b8c97d816f1de500be00e80290552000c0d5808b00ca1524323812f212609bc2948383112e483c28487e104c208b40048f13267617b47ab402da2ca232cbd384b5040a5fc2015c003025e142400181ab01164d2c80590931e72191c13087e12fe244842a482a9045a4cec03285952376002428885ed066607b441988350e324bdc94f87e929c20e0c017830c804f4c24a8a82d1096a007e38f86270b2a14dc523401b819200d2004c009007a0a6c00d80a70065006e01e829b0012012c01e829b003618ac1158fd7005a00e4021970700a612243228649003e48641b593970055007e0048003051e04bc00d862b00a608ac7eb803d0846010c016829b007219b4179801f0c921914321848900923284b418fff004e4602024c009051e04bc01e829b036e006c315805304563f5c211802d00720bcc00f804907dd007e1928645054a588c7ee8a830262007a016c043007a006c1158fd72e0e014c315829b036e0a3c004828b00b2029c052802d00560adc1f7402b8536000c781836b0dd600ac871864906a6059c0b890ee805b00f414d80090456006c315800300b2029c052970700a60b6c375802d00560b541b590e323a500b602c822b007a0a6c1008009003618ac097828f0006029c05280432e0e0b8c0298261036e00b4375802b21c619b40c4808280b3006c1158fd7051618ac021970704c200f414d812f051e002490c80592d8a5a8403d82c514b200b202cc03d05360024024804b814e0292024c3eb003608acb838fd72432010c09f82e300a6098401e829b025e0a3c0018009091200b49a38a7305860c949538f79070a0c3c02583b7228a08cc886402d805a0c943f98a82808700f4211801b04563f5cb8380530c560a6c0db812f051e0024957810700b609b405380a500ee010c024922900b20af401590e32eea032a02cc00304560b049538385012e064a021c01b04561b0c7eb403d801209c400d822b2e0e4e9c4f18fd68037029c00d812f051e0024130803d005a0c9402180590f1e085c3c7822b0696435413282391e32154477a4059801200f4147812f04c200b402bc1830649012e78c854f1e49010e11580330c3a000c252967c807f0624541403d8036002401e829b035500f6001822b0536187434586492cf9006e00480a7003500860018e1a8037029414d80d88013006c01f822b00b20024001803d00420a6c0558f00807f08ac00d8009000600f4010803f0caa199414d8228807f006c004822b000600f414d81110082561a01ec64708f60aac156849b29ca406a004c003025e006c14d8043004200fc0258111099a12f421195ad045600f41308f0102ae4dbc03f865524ba4c3419f9657270653a40c7840101665d3486a827d0012015c563964b15d1015e0dd805d02b900265988d8d00120bd40e640438036008414d80ab089e59f201fc01b0536098401f80430c8e1abc8f082770be9010e010804300970644020936f0cc9010e01f8057003500fe11580590042006c23d826101be035c25e803f26de3c0201fc2a9088e594a01cc2610bea1abc8194021845600fc7eb801b00720084172922a807f08ac00d829b007208a4010403985360984323847b0c3e17d424d91e129c62522010c01b0536008423e803e8043006c14d81110042441a015c5f513c207f200dc12f0456006c85c80388037002c00d802b008200e6005801b01e500ae3f090f127fe4f4c147812f064a020405c855302ee049479b401b8fc208acbf8844f0c8e0aa400d861f2cf9) (ReplayFast.packedGroup 6 0x49143cd8385002e03ec0f980150099005e097879b07e20542008c12f00f200141f8847f0022005c2b680ca802f0024097801100f219b433c848b08fe03a434286570526136c002800b17fe1e3c0c98017151a0074bf2801f01ca3e84ae18f270442085200fc3b105fe21c43ed86ff0e021b1c3509560803b04bc1f88218802f002409783f10b26086a008c00900f211fc14980112f02539400b878b0aba165434b82d0802f01e423f848b00273c9c8b283b7230d0046097800507e206040c4807908fe0a4c1928011003e150a008c00907e201e423f80170022004c00e878b289e1654a3d82d0803b04bc02b4017825e00741f8832500f2122c23f8685002e00848a38f27209643548b2803922ad0086817971f077e50cc00fc78b0305005e003812f00f2122c0bf80172e9e594200ec007025e01e424594cd00da5942005c0050056000c00380310796002c01740199382001a005c0070062003c14d804f030e002c06982bb0076005c26296508017000c0278155289a002a007c009042500161478021051e38740978009000e2eb4014821301820074192804105ce0014170802d12b60064770819b1926358444f8c312d4a069c3f581d701de00da002c04100f200140b9801f168e003a00fc12f000e01440d597b72f4e4b1cb28401d801200a410982630a92007c03c8005004a00740c380270355007e00482e10032007a014c009025e084c06095e9005256040f980330d5a01e433681cb007e0c9401a803d082a010c328814b0f35010e0978325013a061c0c880a901422a0c61281ff048d00fe33682070ed61114947403dabd2291470a802d05621cac0608513000e032418681411ac100d61e1803c803701a40274017825e04aa003c28f025e2c1c0978305018200d40db801b17aa2bac0038b3b0576034c09b8afa800f000c097803500360ec418280c115d606dc5ea83f1002e2c7c59885bd06f6001c4ac835b06c22b740258afa8037000c0978305036e005c58f8b3129de0b9c522839f07562cb401f801b0b720a0c4ac96c315222b0455e837b06f2516c1b08aa480370024097803f060a0b9c59694ef073a29143a281b70182084c00b8b1f00f2572402382bb059e007c00d89690eae0cdc0b6403f825e0c140608ae8806b002409780171666084c060807915d200d40f99581056217bc336872b039655d457c4035800604bc5988017006a2c7a01ec2f702c6188407481f30d5a1d940e1879b0c9a00fa01ad6c3158d005e024803d002e002413082b7006a130c25a81c0806b029c01d800301a6023c1394017809e00f402293d3030e005c01a804303560024130861d148e4e9410440438006067201ac04527a6061c06c40178012098407f80430006005c26f8645006a0aec00681ef012606aa022c0410006002401e80d3008a098402a80170aba010e02180a480ab000c01e80d300aa074c06c405580121ee401e4045801209849cd855b008201142ca84b501e5014e027845300fa4e2416b4051818e036201ec12f007a0074599404f80120b84002401d80120984b53874505c24f0c10986ab003a003425b911b0c8a2a3201ec047009e04bcaf4803d16562ba41258ac6809f04bc0608b32809714bc55a404980120b82023c12f1669010e9d2809c807b04bc027403984720a1201ac003081d00ce1318a388063000c5ed402d851e381a014c26312f9008e001868e803304bc0374009851e0064004829f17b90066004829f175a04bc00482a9064a0a7c1d8801906f2008cb5f828710da1d5c91180c1223610a45c54023854a0a7c0048bde80330ec4004829f054a0bfc43591f917be04bc00482a9064a0a7c9fa8b9a801304bc01182a5001204241548003064a0a7c00c8a672ada47fc43591fd016203d200cc12f005a0064011800905520c942d896752ce6342467b802906f20ec469682870eae446a016c12f00460a9400480031ffe515447b87df0059006609780230012000c14f82a5023a00648fe402b80063aaa011c12f0012008c14f82a5021216c4795945880470a9470f4009854a008c00483cb1c3d002615280231c3e04bc01182a5166a04bc1d882a9054a008c19285b114be58c4902886b10da03ac73a91ff2446557c0d2815500123314a9380311d3500261528ddf07c609b4aca8c4703c20022011c12f005621ac011802d94be2c1a015c12f05520c94011967507b216c48ff91f92ada0694a2a953101d605540158af8804704bc154832502d2008a015c6c70eae48549b78a828053144c1ec8a5f2c620ec42d0886b10da4814bca947f23fe221491180ef01da51540d290d10d92056406282ea804704bc15483252cea000c6d8802b1c2a008c016802900ea06f4072827b1f7500b62c4858f06f20304aea8d6100125c34612880d23fe0a8a015c02d025e0aa419296751b6200ac0114031800a0a6c537402b8b12163c52296a70e8a324ca5085410a7a0d5c0158860805b000c70d802d025e0aa419280031d5603046c6970d01ee2032016c12f05520c94b3a83d9000600b4017d6311ce100b60018eab1bb6000c1ab8e9680571d140608d610b1e57240bd8e0718623092014c12f0182358415483250b123b04522958112fa1ab470a96f5028e36c433681ca804b003409e401b8946006c00fc12f1435006e097801a803b00343ce401584c6))) (q (ReplayFast.packedGroup 3 0xfc400680612aba0554027401180920032001c04f0092061c001805301b1003e00080050b7a033c661400d800239cc002801900132f74000c00f00020a6c027818700124e6c1054009801a01442b2879a800301e40088009090e121423c82930002004c1c695c9065e073c9d58533002d002603c8011090e121423c800b0002004c0f8838d2b920cbc12f8fe92756194c85b80088023004400a80a7000202741c680a28007000c04740078616001a004c0090a6d0076b398006802f0024a4e4015800a004400a80790526010404e8453002e0e34ae49453003a247c197401d8012114c07d80f0802f0044000401580f2) (q (ReplayFast.packedGroup 2 0x1400483cb07e20034000800b14be21ac8ff91f90022000c36186ab0d7a3abc003801d001e5364a989455003634d40aa80eb0eae1b1c0cb973f03ed0046002800914be21b491183cb07e2003400080110026006c02080071d325c348688d8f017a0a640f393a7004603ca009c0050012297c43591ff0796) (ReplayFast.packedGroup 0 0x36e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37860 : (runProg 6 (evenMask 217) (s37860,get4 s37860 0) p37860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4437 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h76 h80 h88 h103 h108 h126 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u77 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u61 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u44 := (R (R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108) u128 128)
  have good : Claims4 f s37860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3417,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R u1 Z3 1)⟩,⟨Z934,(R (R Z4522 u39 39) u103 103),Z934,Z934⟩,⟨(R u80 Z1644 80),Z5318,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2520 113),Z5713,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z139,Z3647,(R (R Z7332 u24 24) u88 88),Z139⟩,⟨(R Z1116 u24 24),Z4693,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1851,Z5442,Z1851,Z1851⟩,⟨Z2672,Z5803,Z2672,Z2672⟩⟩,⟨⟨Z347,Z3994,(R (R Z7568 u24 24) u88 88),Z347⟩,⟨Z1337,Z4848,Z1337,Z1337⟩,⟨Z2075,(R Z5529 u60 60),Z2075,Z2075⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6794 u24 24) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4288,(R (R Z7683 u24 24) u88 88),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u76 Z1453 76),(R Z5232 u60 60),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z5621,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨Z3047,Z6950,Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3465,Z7178,(R u65 Z28 65)⟩,⟨Z983,(R (R Z4558 u39 39) u103 103),Z983,Z983⟩,⟨Z1737,(R Z5360 u60 60),Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z5732,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3733,Z7354,(R u76 Z182 76)⟩,⟨Z1148,(R Z4781 u60 60),Z1148,Z1148⟩,⟨(R Z1920 u103 103),Z5464,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2734,(R (R (R Z5825 u39 39) u60 60) u103 103),Z2734,Z2734⟩⟩,⟨⟨(R u80 Z390 80),Z4035,(R (R Z7596 u64 64) u128 128),(R u80 Z390 80)⟩,⟨Z1359,Z4869,Z1359,Z1359⟩,⟨Z2133,Z5552,Z2133,Z2133⟩,⟨(R u113 Z2928 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4349,Z7720,(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5643,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u126 Z3202 126),(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3531,(R (R Z7228 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R Z1010 u24 24),(R (R Z4621 u39 39) u103 103),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1788 u39 39),(R (R Z5392 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2591 49),Z5754,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u14 Z255 14),Z3794,Z7496,(R u14 Z255 14)⟩,⟨(R Z1196 u88 88),Z4801,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1961,(R (R Z5484 u39 39) u103 103),Z1961,Z1961⟩,⟨Z2779,(R Z5854 u60 60),Z2779,Z2779⟩⟩,⟨⟨(R u14 Z478 14),Z4212,(R (R Z7639 u24 24) u88 88),(R u14 Z478 14)⟩,⟨Z1395,(R Z4898 u60 60),Z1395,Z1395⟩,⟨(R Z2185 u108 108),Z5571,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2982,Z6857,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4410 u60 60),(R (R Z7775 u64 64) u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5271,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 Z2411 109),Z5666,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3263 u125 125),(R (R Z7035 u64 64) u128 128),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3593,(R (R Z7291 u64 64) u128 128),(R u1 Z99 1)⟩,⟨(R Z1041 u88 88),Z4656,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u44 Z1827 44),Z5420,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R Z2652 u60 60),Z5775,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3855,(R (R Z7521 u64 64) u128 128),(R Z294 u78 78)⟩,⟨Z1304,Z4825,Z1304,Z1304⟩,⟨Z2043,(R Z5507 u60 60),Z2043,Z2043⟩,⟨Z2822,(R (R Z6730 u64 64) u128 128),Z2822,Z2822⟩⟩,⟨⟨(R Z534 u12 12),(R Z4242 u60 60),(R (R Z7657 u24 24) u88 88),(R Z534 u12 12)⟩,⟨Z1424,(R (R Z5214 u39 39) u103 103),Z1424,Z1424⟩,⟨Z2233,(R (R Z5600 u39 39) u103 103),Z2233,Z2233⟩,⟨Z3028,Z6903,Z3028,Z3028⟩⟩,⟨⟨Z906,(R (R Z4482 u39 39) u103 103),Z906,Z906⟩,⟨(R u93 Z1583 93),Z5293,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2501 49),Z5688,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3341,Z7093,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3428,Z7126,(R u1 Z11 1)⟩,⟨Z959,Z4527,Z959,Z959⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5332 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z5718,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z160,Z3670,(R (R Z7337 u24 24) u88 88),Z160⟩,⟨(R Z1121 u24 24),Z4705,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1860,Z5448,Z1860,Z1860⟩,⟨Z2676,(R Z5808 u60 60),Z2676,Z2676⟩⟩,⟨⟨(R Z351 u103 103),Z4002,(R (R Z7573 u24 24) u88 88),(R Z351 u103 103)⟩,⟨Z1344,Z4852,Z1344,Z1344⟩,⟨(R Z2079 u103 103),(R (R Z5534 u39 39) u103 103),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2878,(R (R Z6805 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4314,Z7688,(R u80 (R u76 Z597 76) 80)⟩,⟨Z1457,Z5238,Z1457,Z1457⟩,⟨(R u109 Z2313 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R (R Z6958 u64 64) u128 128),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3493,(R (R Z7203 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z988,Z4568,Z988,Z988⟩,⟨Z1753,Z5368,Z1753,Z1753⟩,⟨(R u113 Z2557 113),Z5737,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3756,Z7362,(R u76 Z187 76)⟩,⟨(R Z1170 u24 24),Z4786,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1937,Z5469,Z1937,Z1937⟩,⟨Z2764,(R (R Z5831 u39 39) u103 103),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z408 1),Z4046,Z7606,(R u1 Z408 1)⟩,⟨Z1368,Z4875,Z1368,Z1368⟩,⟨(R u44 Z2150 44),(R Z5556 u60 60),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2942 u125 125),Z6831,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z755 80),Z4368,Z7736,(R u80 Z755 80)⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z5258,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5649,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z6991 u64 64) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3540,(R (R Z7235 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z1018,(R (R Z4630 u39 39) u103 103),Z1018,Z1018⟩,⟨Z1811,Z5397,Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z5760,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3818,(R (R Z7501 u24 24) u88 88),(R u14 Z262 14)⟩,⟨Z1200,Z4806,Z1200,Z1200⟩,⟨Z1967,Z5489,Z1967,Z1967⟩,⟨Z2789,(R Z5861 u60 60),Z2789,Z2789⟩⟩,⟨⟨Z495,Z4220,(R (R Z7643 u24 24) u88 88),Z495⟩,⟨Z1404,Z5196,Z1404,Z1404⟩,⟨Z2189,Z5576,Z2189,Z2189⟩,⟨Z2986,Z6869,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4433,Z7794,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1555 29),Z5278,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2424 109),Z5673,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3320,Z7044,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3613,Z7310,(R u1 Z103 1)⟩,⟨(R u29 Z1051 29),(R Z4662 u60 60),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1831,Z5425,Z1831,Z1831⟩,⟨Z2660,(R Z5787 u60 60),Z2660,Z2660⟩⟩,⟨⟨(R Z299 u78 78),Z3868,Z7527,(R Z299 u78 78)⟩,⟨Z1315,(R (R Z4830 u39 39) u103 103),Z1315,Z1315⟩,⟨Z2047,(R (R Z5513 u39 39) u103 103),Z2047,Z2047⟩,⟨(R Z2836 u103 103),(R (R Z6747 u64 64) u128 128),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u76 Z542 76),Z4256,(R (R Z7662 u24 24) u88 88),(R u76 Z542 76)⟩,⟨Z1441,Z5218,Z1441,Z1441⟩,⟨(R Z2237 u108 108),(R Z5605 u60 60),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3032,Z6911,Z3032,Z3032⟩⟩,⟨⟨Z921,Z4487,Z921,Z921⟩,⟨(R u93 Z1593 93),Z5298,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z5694,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3357,Z7099,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7141,(R u65 Z20 65)⟩,⟨Z968,Z4532,Z968,Z968⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5340,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2530 49),(R Z5722 u60 60),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3689,(R (R Z7341 u24 24) u88 88),(R Z165 u12 12)⟩,⟨Z1139,Z4769,Z1139,Z1139⟩,⟨(R Z1868 u108 108),Z5455,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2680,(R Z5815 u60 60),Z2680,Z2680⟩⟩,⟨⟨Z357,Z4016,Z7578,Z357⟩,⟨Z1350,Z4859,Z1350,Z1350⟩,⟨Z2083,(R Z5539 u60 60),Z2083,Z2083⟩,⟨(R (R Z2890 u88 88) u128 128),Z6813,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4322,(R (R Z7696 u64 64) u128 128),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1468 29),Z5243,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3093,(R (R Z6970 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3500,Z7209,(R u1 Z37 1)⟩,⟨Z993,(R (R Z4591 u39 39) u103 103),Z993,Z993⟩,⟨Z1758,Z5375,Z1758,Z1758⟩,⟨(R u49 Z2577 49),Z5742,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R (R Z7376 u64 64) u128 128),(R u1 Z206 1)⟩,⟨Z1186,Z4790,Z1186,Z1186⟩,⟨Z1945,Z5475,Z1945,Z1945⟩,⟨(R u126 Z2771 126),(R Z5840 u60 60),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4192,Z7621,(R u65 Z447 65)⟩,⟨Z1376,(R (R Z4879 u39 39) u103 103),Z1376,Z1376⟩,⟨Z2161,(R (R Z5561 u39 39) u103 103),Z2161,Z2161⟩,⟨(R (R Z2969 u60 60) u62 62),Z6839,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨(R Z776 u77 77),Z4385,Z7743,(R Z776 u77 77)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5262,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨Z2382,(R (R Z5655 u39 39) u103 103),Z2382,Z2382⟩,⟨(R (R Z3233 u61 61) u64 64),Z7003,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3566,Z7242,(R u65 Z70 65)⟩,⟨Z1030,(R (R Z4636 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z5764 u39 39) u103 103),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3827,(R (R Z7506 u24 24) u88 88),(R u14 Z267 14)⟩,⟨(R u29 Z1261 29),Z4813,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1972,Z5494,Z1972,Z1972⟩,⟨Z2805,(R Z5870 u60 60),Z2805,Z2805⟩⟩,⟨⟨Z505,Z4226,(R (R Z7648 u24 24) u88 88),Z505⟩,⟨Z1409,(R (R Z5200 u39 39) u103 103),Z1409,Z1409⟩,⟨(R u44 Z2198 44),(R Z5581 u60 60),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u126 Z2990 126),(R (R Z6877 u64 64) u128 128),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z883,Z4443,(R (R Z7814 u64 64) u128 128),Z883⟩,⟨(R u29 Z1565 29),(R Z5282 u60 60),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2470 80),(R Z5677 u60 60),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3325,Z7066,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3617,Z7318,(R u65 Z117 65)⟩,⟨(R u93 Z1077 93),Z4676,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1835 44),Z5432,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2664,(R (R Z5792 u39 39) u103 103),Z2664,Z2664⟩⟩,⟨⟨Z308,Z3882,Z7536,Z308⟩,⟨Z1323,Z4837,Z1323,Z1323⟩,⟨(R Z2053 u39 39),Z5520,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2840,Z6759,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z546 76),Z4266,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u76 Z546 76)⟩,⟨(R u76 Z1445 76),Z5224,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u44 Z2243 44),Z5610,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3037,Z6923,Z3037,Z3037⟩⟩,⟨⟨Z926,Z4494,Z926,Z926⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨(R u113 Z2512 113),(R Z5702 u60 60),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3385,(R (R Z7108 u24 24) u88 88),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3460,Z7168,(R u65 Z24 65)⟩,⟨Z979,Z4551,Z979,Z979⟩,⟨Z1732,(R Z5349 u60 60),Z1732,Z1732⟩,⟨(R u113 Z2549 113),(R (R Z5727 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3726,Z7347,(R u76 Z175 76)⟩,⟨(R Z1144 u88 88),Z4775,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1894 u39 39),Z5459,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2714 113),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4022,Z7585,(R (R Z378 u16 16) u24 24)⟩,⟨Z1355,Z4863,Z1355,Z1355⟩,⟨(R u109 Z2116 109),Z5544,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2895 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4338 u39 39) u103 103),Z7703,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z5248,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3102 u108 108),(R (R Z6974 u24 24) u88 88),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3512,Z7218,(R u1 Z41 1)⟩,⟨Z1003,Z4604,Z1003,Z1003⟩,⟨Z1762,(R (R Z5382 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z5747 u60 60),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,Z7490,(R u65 Z233 65)⟩,⟨Z1192,(R Z4796 u60 60),Z1192,Z1192⟩,⟨Z1954,Z5480,Z1954,Z1954⟩,⟨(R u126 Z2775 126),(R Z5847 u60 60),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u14 Z465 14),Z4203,(R (R Z7634 u24 24) u88 88),(R u14 Z465 14)⟩,⟨Z1388,(R Z4886 u60 60),Z1388,Z1388⟩,⟨Z2180,Z5566,Z2180,Z2180⟩,⟨Z2975,(R (R Z6847 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4394,(R (R Z7767 u64 64) u128 128),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1527 93),Z5267,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2394 45),(R Z5660 u60 60),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7014,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3582,Z7259,(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z4640 u39 39) u60 60) u103 103),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1821,Z5411,Z1821,Z1821⟩,⟨Z2644,Z5769,Z2644,Z2644⟩⟩,⟨⟨Z285,Z3847,Z7513,Z285⟩,⟨(R u93 Z1287 93),Z4817,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R Z5500 u60 60),Z1976,Z1976⟩,⟨Z2815,Z6721,Z2815,Z2815⟩⟩,⟨⟨Z525,Z4231,(R (R Z7652 u24 24) u88 88),Z525⟩,⟨Z1413,Z5208,Z1413,Z1413⟩,⟨Z2229,Z5591,Z2229,Z2229⟩,⟨Z3012,Z6887,Z3012,Z3012⟩⟩,⟨⟨Z901,(R Z4458 u60 60),(R (R Z7842 u64 64) u128 128),Z901⟩,⟨(R u29 Z1569 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3331,Z7085,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,Z7322,(R u65 Z127 65)⟩,⟨Z1095,(R Z4683 u60 60),Z1095,Z1095⟩,⟨Z1845,Z5436,Z1845,Z1845⟩,⟨Z2668,Z5798,Z2668,Z2668⟩⟩,⟨⟨Z329,Z3982,Z7554,Z329⟩,⟨Z1329,(R (R Z4841 u39 39) u103 103),Z1329,Z1329⟩,⟨Z2070,Z5525,Z2070,Z2070⟩,⟨Z2852,Z6773,Z2852,Z2852⟩⟩,⟨⟨Z551,(R (R Z4282 u39 39) u103 103),(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z551⟩,⟨(R u76 Z1449 76),Z5228,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5616,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3043,Z6946,Z3043,Z3043⟩⟩,⟨⟨Z930,Z4516,Z930,Z930⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5309,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3395,(R (R Z7113 u24 24) u88 88),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3422,Z7118,(R u1 Z5 1)⟩,⟨Z936,(R (R Z4523 u39 39) u103 103),Z936,Z936⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z5319 u39 39) u103 103),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2521 113),(R Z5714 u60 60),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z141,Z3649,(R (R Z7333 u24 24) u88 88),Z141⟩,⟨(R Z1117 u24 24),(R Z4697 u60 60),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1854,Z5443,Z1854,Z1854⟩,⟨Z2673,(R Z5804 u60 60),Z2673,Z2673⟩⟩,⟨⟨(R Z348 u103 103),Z3996,(R (R Z7569 u24 24) u88 88),(R Z348 u103 103)⟩,⟨Z1341,Z4849,Z1341,Z1341⟩,⟨Z2076,Z5531,Z2076,Z2076⟩,⟨Z2867,Z6795,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z593 76),Z4292,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R u76 Z593 76)⟩,⟨Z1454,Z5234,Z1454,Z1454⟩,⟨(R u45 Z2297 45),(R Z5622 u60 60),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3048,Z6954,Z3048,Z3048⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3467,Z7179,(R u65 Z29 65)⟩,⟨Z984,(R (R Z4560 u39 39) u103 103),Z984,Z984⟩,⟨Z1749,Z5363,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z5733,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3735,Z7356,(R u76 Z184 76)⟩,⟨Z1164,Z4783,Z1164,Z1164⟩,⟨Z1924,(R (R Z5465 u39 39) u103 103),Z1924,Z1924⟩,⟨Z2750,(R (R Z5827 u39 39) u103 103),Z2750,Z2750⟩⟩,⟨⟨(R u80 Z394 80),Z4036,Z7599,(R u80 Z394 80)⟩,⟨Z1360,Z4871,Z1360,Z1360⟩,⟨Z2136,Z5553,Z2136,Z2136⟩,⟨(R u113 Z2933 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4356,(R (R Z7722 u64 64) u128 128),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1489 93),Z5254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z5644 u60 60),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),Z6982,(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3534,(R (R Z7229 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R Z1011 u24 24),(R (R Z4622 u39 39) u103 103),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1789,(R (R Z5393 u39 39) u103 103),Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z5755,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3797,Z7498,(R u14 Z256 14)⟩,⟨(R Z1197 u88 88),Z4802,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1962,(R (R (R Z5485 u39 39) u60 60) u103 103),Z1962,Z1962⟩,⟨(R u126 Z2780 126),Z5856,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R Z483 u12 12),Z4214,(R (R Z7640 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1401,Z4900,Z1401,Z1401⟩,⟨(R Z2186 u108 108),Z5572,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 Z2983 126),Z6858,(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4418,Z7784,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5273,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2412 109),Z5667,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3317,Z7039,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,Z7307,(R u1 Z100 1)⟩,⟨Z1042,Z4657,Z1042,Z1042⟩,⟨Z1828,Z5422,Z1828,Z1828⟩,⟨(R Z2653 u60 60),(R Z5776 u60 60),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3857,Z7522,(R Z295 u78 78)⟩,⟨Z1307,Z4826,Z1307,Z1307⟩,⟨Z2044,Z5509,Z2044,Z2044⟩,⟨Z2828,(R (R Z6736 u24 24) u88 88),Z2828,Z2828⟩⟩,⟨⟨(R Z536 u12 12),(R Z4244 u60 60),(R (R Z7658 u24 24) u88 88),(R Z536 u12 12)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5215,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨Z2234,Z5601,Z2234,Z2234⟩,⟨Z3029,(R (R Z6905 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨Z907,(R (R Z4483 u39 39) u103 103),Z907,Z907⟩,⟨(R u93 Z1590 93),Z5294,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),Z5689,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3351,(R (R Z7095 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3430,(R (R Z7136 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z960,Z4528,Z960,Z960⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5333,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z5719,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z162 u12 12),Z3672,(R (R Z7338 u24 24) u88 88),(R Z162 u12 12)⟩,⟨Z1127,(R Z4726 u60 60),Z1127,Z1127⟩,⟨Z1863,Z5449,Z1863,Z1863⟩,⟨Z2677,Z5810,Z2677,Z2677⟩⟩,⟨⟨(R Z352 u103 103),Z4006,(R (R Z7574 u24 24) u88 88),(R Z352 u103 103)⟩,⟨Z1347,Z4855,Z1347,Z1347⟩,⟨(R Z2080 u103 103),Z5535,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R Z2887 u128 128),(R (R Z6806 u24 24) u88 88),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u76 Z599 76),Z4316,Z7689,(R u76 Z599 76)⟩,⟨(R u76 Z1458 76),(R (R Z5239 u39 39) u103 103),(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u109 Z2314 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R (R Z6959 u24 24) u88 88),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3495,Z7204,(R u65 Z34 65)⟩,⟨Z989,Z4587,Z989,Z989⟩,⟨Z1754,(R Z5370 u60 60),Z1754,Z1754⟩,⟨(R u113 Z2558 113),Z5738,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z190,Z3758,Z7364,Z190⟩,⟨(R Z1171 u24 24),Z4787,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1940,(R Z5470 u60 60),Z1940,Z1940⟩,⟨(R u126 Z2768 126),(R (R (R Z5832 u39 39) u60 60) u103 103),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4047,(R (R Z7611 u64 64) u128 128),(R u65 Z440 65)⟩,⟨Z1369,(R (R Z4876 u39 39) u103 103),Z1369,Z1369⟩,⟨(R u44 Z2151 44),Z5558,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨(R u80 Z757 80),Z4370,Z7739,(R u80 Z757 80)⟩,⟨Z1500,Z5259,Z1500,Z1500⟩,⟨(R u109 Z2360 109),(R Z5651 u60 60),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6992,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3542,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),(R u65 Z67 65)⟩,⟨Z1019,(R (R Z4631 u39 39) u103 103),Z1019,Z1019⟩,⟨(R Z1812 u103 103),Z5398,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),(R (R Z5761 u39 39) u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z263,Z3823,(R (R Z7502 u24 24) u88 88),Z263⟩,⟨Z1254,Z4809,Z1254,Z1254⟩,⟨Z1968,Z5490,Z1968,Z1968⟩,⟨Z2792,(R Z5863 u60 60),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4222 u39 39) u103 103),(R (R Z7644 u24 24) u88 88),(R u76 Z499 76)⟩,⟨Z1406,Z5197,Z1406,Z1406⟩,⟨(R u44 Z2192 44),Z5577,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z2987,Z6872,Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4435,(R (R Z7795 u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1556 29),Z5279,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2433 u103 103),Z5674,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3321,Z7054,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3614,Z7311,(R u1 Z104 1)⟩,⟨Z1065,(R Z4664 u60 60),Z1065,Z1065⟩,⟨(R u44 Z1832 44),Z5426,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2661,(R (R Z5789 u39 39) u103 103),Z2661,Z2661⟩⟩,⟨⟨Z300,Z3875,(R (R Z7530 u64 64) u128 128),Z300⟩,⟨Z1316,Z4831,Z1316,Z1316⟩,⟨Z2048,Z5514,Z2048,Z2048⟩,⟨(R Z2837 u103 103),(R (R Z6752 u24 24) u88 88),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u76 Z543 76),Z4258,(R (R Z7663 u24 24) u88 88),(R u76 Z543 76)⟩,⟨(R u76 Z1442 76),(R Z5219 u60 60),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2238 u108 108),Z5607,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3033,(R (R Z6916 u64 64) u128 128),Z3033,Z3033⟩⟩,⟨⟨Z922,Z4488,Z922,Z922⟩,⟨(R u93 Z1594 93),Z5299,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3359,Z7101,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3455,Z7143,(R u65 Z21 65)⟩,⟨Z969,Z4538,Z969,Z969⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5342,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2531 49),Z5724,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3690,(R (R (R (R Z7342 u24 24) u64 64) u88 88) u128 128),(R Z166 u12 12)⟩,⟨Z1140,Z4770,Z1140,Z1140⟩,⟨(R Z1869 u108 108),(R (R Z5456 u39 39) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z5817 u39 39) u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,(R (R Z4018 u39 39) u103 103),Z7579,Z360⟩,⟨Z1352,(R (R Z4860 u39 39) u103 103),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z5541,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6817 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4326,Z7697,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1469 29),(R Z5244 u60 60),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z5633,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3099 u108 108) u128 128),(R (R Z6971 u24 24) u88 88),(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3503,Z7210,(R u1 Z38 1)⟩,⟨Z997,(R (R Z4592 u39 39) u103 103),Z997,Z997⟩,⟨Z1759,Z5376,Z1759,Z1759⟩,⟨(R u49 Z2578 49),Z5743,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3763,Z7385,(R u65 Z221 65)⟩,⟨Z1187,(R (R Z4791 u39 39) u103 103),Z1187,Z1187⟩,⟨Z1948,Z5476,Z1948,Z1948⟩,⟨Z2772,Z5843,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z452 65),Z4194,(R (R Z7622 u64 64) u128 128),(R u65 Z452 65)⟩,⟨Z1380,(R (R (R Z4880 u39 39) u60 60) u103 103),Z1380,Z1380⟩,⟨Z2170,(R (R Z5562 u39 39) u103 103),Z2170,Z2170⟩,⟨(R Z2970 u60 60),Z6840,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4386,(R (R Z7747 u64 64) u128 128),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u29 Z1505 29),Z5263,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2383 45),Z5656,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7007,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,Z7248,(R u65 Z71 65)⟩,⟨Z1031,(R (R (R Z4637 u39 39) u60 60) u103 103),Z1031,Z1031⟩,⟨(R Z1817 u103 103),Z5404,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),(R (R (R Z5765 u39 39) u60 60) u103 103),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,Z3829,(R (R Z7507 u24 24) u88 88),Z276⟩,⟨Z1278,Z4814,Z1278,Z1278⟩,⟨Z1973,Z5495,Z1973,Z1973⟩,⟨(R Z2808 u39 39),Z6714,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R Z510 u78 78),Z4227,(R (R Z7649 u24 24) u88 88),(R Z510 u78 78)⟩,⟨Z1410,Z5203,Z1410,Z1410⟩,⟨(R u44 Z2199 44),Z5583,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u126 Z2991 126),(R (R Z6880 u64 64) u128 128),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z894,Z4447,(R (R Z7816 u64 64) u128 128),Z894⟩,⟨(R u29 Z1566 29),Z5284,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u80 Z2476 80),Z5679,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3326,Z7082,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3618,(R (R Z7319 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u93 Z1082 93),Z4679,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1836 44),Z5433,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2665,(R (R (R Z5793 u39 39) u60 60) u103 103),Z2665,Z2665⟩⟩,⟨⟨Z314,Z3883,Z7537,Z314⟩,⟨Z1324,Z4838,Z1324,Z1324⟩,⟨Z2067,Z5521,Z2067,Z2067⟩,⟨Z2841,(R (R Z6763 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u76 Z547 76),Z4270,(R (R Z7673 u24 24) u88 88),(R u76 Z547 76)⟩,⟨Z1446,Z5225,Z1446,Z1446⟩,⟨(R u44 Z2244 44),Z5612,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3038,Z6924,Z3038,Z3038⟩⟩,⟨⟨Z927,(R Z4501 u60 60),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z5304 u60 60),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2513 113),Z5704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,(R (R Z7109 u24 24) u88 88),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3462,Z7174,(R u65 Z25 65)⟩,⟨Z980,Z4553,Z980,Z980⟩,⟨Z1734,Z5353,Z1734,Z1734⟩,⟨(R u113 Z2550 113),(R (R Z5728 u39 39) u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3729,Z7351,(R u76 Z176 76)⟩,⟨(R Z1145 u88 88),(R (R Z4776 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5460,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2719 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4023,(R (R Z7587 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨Z1356,Z4864,Z1356,Z1356⟩,⟨(R u109 Z2121 109),Z5545,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2908 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4340 u39 39) u103 103),(R (R Z7704 u64 64) u128 128),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z5250 u39 39) u103 103),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2331 45),Z5638,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R Z3103 u108 108) u128 128),(R (R Z6976 u24 24) u88 88),(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3524,Z7219,(R u1 Z42 1)⟩,⟨Z1004,Z4606,Z1004,Z1004⟩,⟨Z1763,Z5383,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z5749,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z244 u77 77),Z3773,Z7491,(R Z244 u77 77)⟩,⟨Z1193,Z4798,Z1193,Z1193⟩,⟨Z1956,(R (R Z5481 u39 39) u103 103),Z1956,Z1956⟩,⟨Z2776,Z5849,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z466 14),Z4206,(R (R Z7635 u24 24) u88 88),(R u14 Z466 14)⟩,⟨Z1390,Z4888,Z1390,Z1390⟩,⟨Z2182,Z5567,Z2182,Z2182⟩,⟨Z2976,Z6848,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4397,(R (R Z7768 u64 64) u128 128),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1528 93),Z5268,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2395 45),Z5662,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7015 u64 64) u128 128),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3585,(R (R Z7264 u64 64) u128 128),(R u1 Z90 1)⟩,⟨(R Z1038 u88 88),(R (R Z4647 u39 39) u103 103),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1822,(R Z5412 u60 60),Z1822,Z1822⟩,⟨(R Z2649 u60 60),Z5770,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z286,Z3848,Z7516,Z286⟩,⟨(R u93 Z1292 93),(R (R Z4818 u39 39) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,Z5502,Z2030,Z2030⟩,⟨Z2817,Z6722,Z2817,Z2817⟩⟩,⟨⟨Z529,Z4232,(R (R Z7654 u24 24) u88 88),Z529⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2230,Z5593,Z2230,Z2230⟩,⟨Z3018,(R (R Z6889 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z902,Z4466,(R (R Z7847 u64 64) u128 128),Z902⟩,⟨(R u93 Z1580 93),(R (R Z5288 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2494 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3335,Z7086,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7323,(R u65 Z128 65)⟩,⟨Z1101,(R Z4684 u60 60),Z1101,Z1101⟩,⟨Z1847,Z5438,Z1847,Z1847⟩,⟨Z2669,(R Z5799 u60 60),Z2669,Z2669⟩⟩,⟨⟨Z332,Z3984,Z7555,Z332⟩,⟨Z1330,Z4842,Z1330,Z1330⟩,⟨Z2072,Z5526,Z2072,Z2072⟩,⟨(R Z2863 u24 24),Z6774,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z555,(R (R Z4283 u39 39) u103 103),(R (R Z7678 u24 24) u88 88),Z555⟩,⟨Z1450,Z5229,Z1450,Z1450⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R Z5617 u39 39) u103 103),(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3044,(R (R Z6947 u24 24) u88 88),Z3044,Z3044⟩⟩,⟨⟨Z931,Z4519,Z931,Z931⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5311 u60 60),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2517 113),Z5710,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3397,(R (R Z7114 u24 24) u88 88),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3424,Z7120,(R u1 Z9 1)⟩,⟨Z941,(R (R Z4524 u39 39) u103 103),Z941,Z941⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z5716,Z2522,Z2522⟩⟩,⟨⟨Z147,Z3663,(R (R Z7334 u24 24) u88 88),Z147⟩,⟨(R Z1118 u24 24),(R Z4698 u60 60),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1856,(R (R Z5446 u39 39) u103 103),Z1856,Z1856⟩,⟨Z2674,Z5806,Z2674,Z2674⟩⟩,⟨⟨(R Z349 u103 103),Z3998,(R (R Z7570 u24 24) u88 88),(R Z349 u103 103)⟩,⟨Z1342,Z4850,Z1342,Z1342⟩,⟨(R Z2077 u103 103),Z5532,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2869,Z6800,Z2869,Z2869⟩⟩,⟨⟨(R u76 Z594 76),Z4294,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),(R u76 Z594 76)⟩,⟨(R u76 Z1455 76),Z5236,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u45 Z2303 45),Z5624,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3049,Z6956,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3488,Z7182,(R u65 Z30 65)⟩,⟨Z985,Z4561,Z985,Z985⟩,⟨Z1750,(R (R Z5365 u39 39) u103 103),Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z5734,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3739,Z7360,(R u76 Z185 76)⟩,⟨Z1167,Z4784,Z1167,Z1167⟩,⟨Z1930,Z5466,Z1930,Z1930⟩,⟨(R u126 Z2762 126),(R (R Z5828 u39 39) u103 103),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4038 u60 60),Z7602,(R u80 Z397 80)⟩,⟨Z1362,Z4872,Z1362,Z1362⟩,⟨(R u44 Z2139 44),Z5554,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2934 113),(R (R Z6827 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z4358 u60 60),Z7733,(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1490 93),(R Z5255 u60 60),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2356 109),Z5646,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),Z6984,(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3536,(R (R Z7230 u24 24) u88 88),(R u65 Z64 65)⟩,⟨(R Z1014 u24 24),(R (R Z4623 u39 39) u103 103),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1799,(R (R (R Z5394 u39 39) u60 60) u103 103),Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z5757,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u14 Z258 14),Z3799,Z7499,(R u14 Z258 14)⟩,⟨(R Z1198 u88 88),Z4803,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1963,(R (R Z5487 u39 39) u103 103),Z1963,Z1963⟩,⟨Z2783,(R Z5857 u60 60),Z2783,Z2783⟩⟩,⟨⟨(R u76 Z488 76),Z4215,(R (R Z7641 u24 24) u88 88),(R u76 Z488 76)⟩,⟨Z1402,(R Z4902 u60 60),Z1402,Z1402⟩,⟨Z2187,Z5573,Z2187,Z2187⟩,⟨(R u126 Z2984 126),Z6861,(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4420,(R (R Z7786 u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1553,Z5276,Z1553,Z1553⟩,⟨(R u109 Z2420 109),(R Z5669 u60 60),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3318,Z7040,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3595,(R (R Z7308 u24 24) u88 88),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),Z4659,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1829 44),(R (R Z5423 u39 39) u103 103),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2654 u60 60),Z5778,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3861,Z7525,(R Z297 u78 78)⟩,⟨Z1309,Z4828,Z1309,Z1309⟩,⟨Z2045,Z5511,Z2045,Z2045⟩,⟨Z2831,Z6737,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z539 76),Z4252,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),(R u76 Z539 76)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5216,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2235,Z5603,Z2235,Z2235⟩,⟨Z3030,Z6906,Z3030,Z3030⟩⟩,⟨⟨Z908,(R (R Z4484 u39 39) u103 103),Z908,Z908⟩,⟨(R u93 Z1591 93),(R Z5295 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),(R Z5690 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3352,Z7097,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7137,(R u1 Z18 1)⟩,⟨Z962,Z4530,Z962,Z962⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5335,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z5720,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z163 u12 12),Z3675,(R (R Z7339 u24 24) u88 88),(R Z163 u12 12)⟩,⟨Z1128,(R Z4728 u60 60),Z1128,Z1128⟩,⟨(R Z1865 u108 108),Z5453,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2678,(R Z5811 u60 60),Z2678,Z2678⟩⟩,⟨⟨Z353,Z4008,(R (R Z7576 u24 24) u88 88),Z353⟩,⟨Z1348,(R Z4856 u60 60),Z1348,Z1348⟩,⟨(R Z2081 u103 103),Z5536,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R (R Z2888 u88 88) u128 128),Z6807,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4318,Z7693,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u76 Z1459 76),Z5240,(R u76 Z1459 76),(R u76 Z1459 76)⟩,⟨(R u109 Z2315 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3082,Z6961,Z3082,Z3082⟩⟩⟩,⟨⟨⟨Z35,Z3496,Z7205,Z35⟩,⟨Z991,(R (R Z4589 u39 39) u103 103),Z991,Z991⟩,⟨Z1755,Z5373,Z1755,Z1755⟩,⟨Z2574,Z5739,Z2574,Z2574⟩⟩,⟨⟨Z194,Z3759,Z7367,Z194⟩,⟨(R Z1172 u24 24),Z4788,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1941,(R (R Z5473 u39 39) u103 103),Z1941,Z1941⟩,⟨(R u126 Z2769 126),(R (R Z5834 u39 39) u103 103),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4048,Z7618,(R u65 Z441 65)⟩,⟨Z1370,(R (R Z4877 u39 39) u103 103),Z1370,Z1370⟩,⟨(R u44 Z2152 44),(R (R Z5559 u39 39) u103 103),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R Z2967 u60 60) u62 62),Z6837,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨(R u80 Z758 80),Z4371,(R (R Z7740 u64 64) u128 128),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5653,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3211,Z6995,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3559,Z7238,(R u65 Z68 65)⟩,⟨Z1025,(R (R Z4632 u39 39) u103 103),Z1025,Z1025⟩,⟨(R Z1813 u103 103),Z5399,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),(R (R Z5762 u39 39) u103 103),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u14 Z264 14),Z3825,(R (R Z7503 u24 24) u88 88),(R u14 Z264 14)⟩,⟨(R u29 Z1255 29),(R Z4810 u60 60),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,(R Z5491 u60 60),Z1969,Z1969⟩,⟨Z2796,Z5865,Z2796,Z2796⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4223 u39 39) u103 103),(R (R Z7646 u24 24) u88 88),(R u76 Z500 76)⟩,⟨Z1407,Z5198,Z1407,Z1407⟩,⟨(R u44 Z2193 44),(R Z5578 u60 60),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨Z2988,(R (R Z6873 u64 64) u128 128),Z2988,Z2988⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4437 u39 39) u103 103),(R (R Z7796 u64 64) u128 128),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1557 29),Z5280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2435,Z5675,Z2435,Z2435⟩,⟨Z3323,(R (R Z7056 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,Z7314,(R u65 Z115 65)⟩,⟨(R u93 Z1070 93),Z4670,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1833 44),Z5427,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2662,(R (R Z5790 u39 39) u103 103),Z2662,Z2662⟩⟩,⟨⟨Z302,Z3880,Z7533,Z302⟩,⟨Z1321,Z4834,Z1321,Z1321⟩,⟨Z2049,Z5516,Z2049,Z2049⟩,⟨(R Z2838 u103 103),Z6754,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u76 Z544 76),Z4260,(R (R Z7664 u24 24) u88 88),(R u76 Z544 76)⟩,⟨Z1443,Z5221,Z1443,Z1443⟩,⟨(R Z2239 u108 108),Z5608,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3034,(R (R Z6920 u24 24) u88 88),Z3034,Z3034⟩⟩,⟨⟨Z923,Z4491,Z923,Z923⟩,⟨(R u93 Z1595 93),(R Z5300 u60 60),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),(R Z5699 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3382,Z7103,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3456,Z7150,(R u65 Z22 65)⟩,⟨Z970,(R Z4542 u60 60),Z970,Z970⟩,⟨Z1712,Z5345,Z1712,Z1712⟩,⟨(R u49 Z2532 49),(R (R Z5725 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3715,Z7343,(R Z167 u12 12)⟩,⟨(R Z1142 u88 88),Z4773,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1870 u108 108),Z5457,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,(R (R Z4019 u39 39) u103 103),Z7580,Z366⟩,⟨Z1353,Z4861,Z1353,Z1353⟩,⟨(R u109 Z2110 109),Z5542,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R Z6818 u24 24) u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4332,Z7699,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1470 29),Z5246,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),Z5634,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,⟨(R Z3100 u128 128),(R (R Z6972 u24 24) u88 88),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3505,(R (R Z7215 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z998,Z4595,Z998,Z998⟩,⟨Z1760,Z5378,Z1760,Z1760⟩,⟨(R u49 Z2579 49),(R Z5744 u60 60),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,Z7395,(R u65 Z227 65)⟩,⟨Z1190,Z4792,Z1190,Z1190⟩,⟨Z1951,Z5477,Z1951,Z1951⟩,⟨Z2773,(R Z5844 u60 60),Z2773,Z2773⟩⟩,⟨⟨(R Z455 u77 77),Z4198,(R (R Z7631 u64 64) u128 128),(R Z455 u77 77)⟩,⟨Z1382,(R (R Z4882 u39 39) u103 103),Z1382,Z1382⟩,⟨Z2171,(R (R (R Z5563 u39 39) u60 60) u103 103),Z2171,Z2171⟩,⟨(R (R Z2972 u60 60) u62 62),Z6843,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4391 u39 39) u103 103),(R (R Z7758 u64 64) u128 128),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5264,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2385 45),Z5658,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7010,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z7251,Z87⟩,⟨Z1035,(R (R (R Z4638 u39 39) u60 60) u103 103),Z1035,Z1035⟩,⟨Z1818,Z5408,Z1818,Z1818⟩,⟨(R u113 Z2617 113),(R (R Z5767 u39 39) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z277,Z3830,(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),Z277⟩,⟨(R u93 Z1281 93),Z4815,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,Z5498,Z1974,Z1974⟩,⟨Z2809,(R (R Z6719 u24 24) u88 88),Z2809,Z2809⟩⟩,⟨⟨Z512,Z4228,(R (R Z7650 u24 24) u88 88),Z512⟩,⟨Z1411,(R Z5205 u60 60),Z1411,Z1411⟩,⟨Z2205,(R Z5585 u60 60),Z2205,Z2205⟩,⟨Z2996,(R (R Z6882 u64 64) u128 128),Z2996,Z2996⟩⟩,⟨⟨Z898,Z4448,(R (R Z7817 u64 64) u128 128),Z898⟩,⟨(R u29 Z1567 29),(R (R Z5285 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2482 u108 108) u128 128),(R (R Z5680 u39 39) u103 103),(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3327,(R (R Z7083 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R (R Z7320 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R u93 Z1083 93),Z4680,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1837,Z5434,Z1837,Z1837⟩,⟨Z2666,(R (R Z5795 u39 39) u103 103),Z2666,Z2666⟩⟩,⟨⟨Z317,Z3885,(R (R Z7538 u64 64) u128 128),Z317⟩,⟨Z1327,Z4839,Z1327,Z1327⟩,⟨Z2068,Z5523,Z2068,Z2068⟩,⟨Z2843,(R (R Z6767 u24 24) u88 88),Z2843,Z2843⟩⟩,⟨⟨(R u76 Z548 76),Z4278,(R (R Z7674 u24 24) u88 88),(R u76 Z548 76)⟩,⟨(R u76 Z1447 76),Z5226,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u44 Z2247 44),Z5613,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3041,Z6926,Z3041,Z3041⟩⟩,⟨⟨Z928,(R Z4502 u60 60),Z928,Z928⟩,⟨(R (R Z1628 u24 24) u64 64),Z5306,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2514 113),(R Z5706 u60 60),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3392,(R (R Z7110 u24 24) u88 88),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3463,Z7175,(R u65 Z26 65)⟩,⟨Z981,Z4556,Z981,Z981⟩,⟨Z1735,(R (R Z5355 u39 39) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2551 113),(R (R (R Z5729 u39 39) u60 60) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3730,(R (R Z7352 u64 64) u128 128),(R u76 Z178 76)⟩,⟨Z1146,Z4777,Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R Z5461 u60 60),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2720 113),(R (R Z5823 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u80 Z381 80),Z4024,Z7591,(R u80 Z381 80)⟩,⟨Z1357,(R Z4865 u60 60),Z1357,Z1357⟩,⟨(R u109 Z2122 109),Z5550,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4342,Z7706,(R u14 (R Z696 u13 13) 14)⟩,⟨(R u93 Z1484 93),Z5251,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5639,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R (R Z3104 u108 108) u128 128),(R (R Z6977 u24 24) u88 88),(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3527,Z7221,(R u1 Z43 1)⟩,⟨Z1005,(R Z4610 u60 60),Z1005,Z1005⟩,⟨Z1765,Z5385,Z1765,Z1765⟩,⟨(R u49 Z2589 49),(R Z5751 u60 60),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,Z3783,Z7492,Z247⟩,⟨Z1194,Z4799,Z1194,Z1194⟩,⟨Z1957,(R (R Z5482 u39 39) u103 103),Z1957,Z1957⟩,⟨(R u126 Z2777 126),(R Z5851 u60 60),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u14 Z476 14),Z4207,(R (R Z7637 u24 24) u88 88),(R u14 Z476 14)⟩,⟨Z1393,(R Z4891 u60 60),Z1393,Z1393⟩,⟨(R Z2183 u108 108),Z5568,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z2978 126),Z6850,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4401,Z7770,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5269 u39 39) u103 103),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2398 45),Z5663,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7026 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3589,(R (R Z7271 u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1039,(R (R Z4648 u39 39) u103 103),Z1039,Z1039⟩,⟨(R u44 Z1823 44),(R Z5416 u60 60),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R Z2650 u60 60),(R Z5771 u60 60),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z289,Z3852,Z7519,Z289⟩,⟨(R u93 Z1293 93),Z4819,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2041,(R Z5503 u60 60),Z2041,Z2041⟩,⟨Z2818,Z6723,Z2818,Z2818⟩⟩,⟨⟨Z531,Z4234,(R (R Z7655 u24 24) u88 88),Z531⟩,⟨Z1415,Z5212,Z1415,Z1415⟩,⟨Z2231,Z5598,Z2231,Z2231⟩,⟨(R Z3023 u60 60),Z6890,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z904,Z4470,(R (R Z7851 u64 64) u128 128),Z904⟩,⟨(R u93 Z1581 93),(R (R (R Z5289 u39 39) u60 60) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2496 49),(R (R (R Z5684 u39 39) u60 60) u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,Z7089,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3639,Z7324,(R u65 Z129 65)⟩,⟨Z1102,Z4691,Z1102,Z1102⟩,⟨Z1848,Z5439,Z1848,Z1848⟩,⟨Z2670,Z5801,Z2670,Z2670⟩⟩,⟨⟨Z340,Z3988,(R (R Z7556 u64 64) u128 128),Z340⟩,⟨Z1332,Z4845,Z1332,Z1332⟩,⟨Z2073,Z5527,Z2073,Z2073⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z6778 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4284 u39 39) u103 103),(R (R Z7680 u24 24) u88 88),Z557⟩,⟨(R u76 Z1451 76),Z5230,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z5618,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨Z3045,Z6948,Z3045,Z3045⟩⟩,⟨⟨Z932,Z4520,Z932,Z932⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5316,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2518 113),Z5711,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3412,(R (R Z7115 u24 24) u88 88),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3427,Z7124,(R u1 Z10 1)⟩,⟨Z957,Z4526,Z957,Z957⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5324 u60 60),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z148,Z3665,(R (R Z7335 u24 24) u88 88),Z148⟩,⟨(R Z1119 u24 24),(R Z4700 u60 60),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1857,Z5447,Z1857,Z1857⟩,⟨Z2675,Z5807,Z2675,Z2675⟩⟩,⟨⟨(R Z350 u103 103),Z3999,(R (R Z7572 u24 24) u88 88),(R Z350 u103 103)⟩,⟨Z1343,(R (R Z4851 u39 39) u103 103),Z1343,Z1343⟩,⟨(R Z2078 u103 103),Z5533,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2872,Z6801,Z2872,Z2872⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4310,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u76 Z1456 76),Z5237,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R Z5625 u39 39) u103 103),(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3050,Z6957,Z3050,Z3050⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3489,Z7202,(R u65 Z31 65)⟩,⟨Z986,Z4564,Z986,Z986⟩,⟨Z1751,Z5366,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R Z5735 u60 60),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z186,Z3741,(R (R Z7361 u64 64) u128 128),Z186⟩,⟨(R Z1169 u24 24),Z4785,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1936,Z5467,Z1936,Z1936⟩,⟨Z2763,(R (R (R Z5829 u39 39) u60 60) u103 103),Z2763,Z2763⟩⟩,⟨⟨(R Z402 u88 88),(R Z4039 u60 60),(R (R Z7604 u64 64) u128 128),(R Z402 u88 88)⟩,⟨Z1367,(R Z4873 u60 60),Z1367,Z1367⟩,⟨Z2145,Z5555,Z2145,Z2145⟩,⟨(R u113 Z2939 113),(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4366,Z7735,(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1493 93),Z5257,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z5647 u60 60),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),Z6990,(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3538,(R (R Z7232 u24 24) u88 88),(R u65 Z65 65)⟩,⟨Z1017,(R (R Z4627 u39 39) u103 103),Z1017,Z1017⟩,⟨Z1800,(R (R Z5396 u39 39) u103 103),Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R Z5758 u60 60),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3800,(R (R Z7500 u64 64) u128 128),(R u14 Z261 14)⟩,⟨(R Z1199 u88 88),(R (R Z4805 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1964,Z5488,Z1964,Z1964⟩,⟨Z2787,Z5859,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z489 76),Z4216,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u76 Z489 76)⟩,⟨Z1403,Z5194,Z1403,Z1403⟩,⟨(R Z2188 u108 108),(R Z5574 u60 60),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u126 Z2985 126),(R (R Z6862 u64 64) u128 128),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4430,(R (R Z7790 u64 64) u128 128),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R Z5672 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3319,(R (R Z7041 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3596,Z7309,(R u1 Z102 1)⟩,⟨(R u29 Z1050 29),Z4660,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1830,Z5424,Z1830,Z1830⟩,⟨Z2659,Z5785,Z2659,Z2659⟩⟩,⟨⟨(R Z298 u78 78),Z3866,Z7526,(R Z298 u78 78)⟩,⟨Z1310,Z4829,Z1310,Z1310⟩,⟨Z2046,Z5512,Z2046,Z2046⟩,⟨(R Z2834 u103 103),Z6744,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u76 Z541 76),Z4254,(R (R Z7661 u24 24) u88 88),(R u76 Z541 76)⟩,⟨Z1440,Z5217,Z1440,Z1440⟩,⟨(R Z2236 u108 108),Z5604,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3031,Z6909,Z3031,Z3031⟩⟩,⟨⟨Z920,Z4486,Z920,Z920⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z5692,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3355,Z7098,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7139,(R u65 Z19 65)⟩,⟨Z967,Z4531,Z967,Z967⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5339,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2529 49),Z5721,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z164,Z3679,(R (R Z7340 u24 24) u88 88),Z164⟩,⟨Z1138,Z4768,Z1138,Z1138⟩,⟨(R Z1866 u108 108),Z5454,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2679,Z5813,Z2679,Z2679⟩⟩,⟨⟨Z354,Z4011,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z354⟩,⟨Z1349,Z4858,Z1349,Z1349⟩,⟨Z2082,Z5537,Z2082,Z2082⟩,⟨(R Z2889 u88 88),Z6812,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4319,Z7695,(R u80 (R u76 Z603 76) 80)⟩,⟨Z1461,Z5242,Z1461,Z1461⟩,⟨(R u109 Z2318 109),(R (R (R Z5629 u39 39) u60 60) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3087,Z6963,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3498,Z7206,(R u1 Z36 1)⟩,⟨Z992,(R (R Z4590 u39 39) u103 103),Z992,Z992⟩,⟨Z1756,(R (R Z5374 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u49 Z2576 49),(R Z5740 u60 60),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R (R Z7369 u64 64) u128 128),(R u1 Z195 1)⟩,⟨(R Z1173 u24 24),Z4789,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1943,Z5474,Z1943,Z1943⟩,⟨Z2770,(R (R (R Z5836 u39 39) u60 60) u103 103),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),Z4190,Z7620,(R u65 Z446 65)⟩,⟨Z1374,(R (R Z4878 u39 39) u103 103),Z1374,Z1374⟩,⟨Z2156,(R (R Z5560 u39 39) u103 103),Z2156,Z2156⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6838 u64 64) u128 128),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨(R u80 Z759 80),Z4378,Z7742,(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),Z5261,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z5654,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7001,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,Z7239,(R u65 Z69 65)⟩,⟨Z1029,(R (R Z4634 u39 39) u103 103),Z1029,Z1029⟩,⟨(R Z1814 u103 103),(R Z5400 u60 60),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),(R (R Z5763 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3826,(R (R Z7504 u24 24) u88 88),(R u14 Z265 14)⟩,⟨(R u29 Z1260 29),Z4812,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1971,Z5493,Z1971,Z1971⟩,⟨Z2802,(R Z5867 u60 60),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4224 u39 39) u103 103),(R (R Z7647 u24 24) u88 88),(R u76 Z501 76)⟩,⟨Z1408,Z5199,Z1408,Z1408⟩,⟨(R u44 Z2197 44),Z5580,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u126 Z2989 126),Z6875,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4438 u39 39) u103 103),(R (R Z7807 u64 64) u128 128),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1564 29),Z5281,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5676,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,Z7059,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,Z7315,(R u65 Z116 65)⟩,⟨(R u93 Z1076 93),Z4672,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1834,Z5430,Z1834,Z1834⟩,⟨Z2663,(R (R Z5791 u39 39) u103 103),Z2663,Z2663⟩⟩,⟨⟨Z305,Z3881,Z7534,Z305⟩,⟨Z1322,(R Z4835 u60 60),Z1322,Z1322⟩,⟨Z2050,Z5517,Z2050,Z2050⟩,⟨(R Z2839 u103 103),Z6758,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z545 76),Z4262,(R (R Z7665 u24 24) u88 88),(R u76 Z545 76)⟩,⟨Z1444,Z5223,Z1444,Z1444⟩,⟨(R Z2240 u108 108),(R (R Z5609 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3035,Z6922,Z3035,Z3035⟩⟩,⟨⟨Z924,Z4492,Z924,Z924⟩,⟨Z1604,Z5302,Z1604,Z1604⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3384,(R (R Z7107 u24 24) u88 88),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3458,(R (R Z7151 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z971,Z4550,Z971,Z971⟩,⟨Z1723,Z5347,Z1723,Z1723⟩,⟨Z2548,(R (R Z5726 u39 39) u103 103),Z2548,Z2548⟩⟩,⟨⟨(R u76 Z172 76),Z3725,Z7344,(R u76 Z172 76)⟩,⟨(R Z1143 u88 88),Z4774,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5458,Z1871,Z1871⟩,⟨(R u113 Z2713 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4020 u39 39) u103 103),Z7582,(R (R Z377 u16 16) u24 24)⟩,⟨Z1354,Z4862,Z1354,Z1354⟩,⟨(R u109 Z2115 109),(R (R Z5543 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2893,(R (R Z6819 u24 24) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4334,Z7702,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1474 29),Z5247,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2329,(R Z5635 u60 60),Z2329,Z2329⟩,⟨(R (R Z3101 u108 108) u128 128),(R (R Z6973 u24 24) u88 88),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3506,Z7217,(R u1 Z40 1)⟩,⟨Z999,Z4599,Z999,Z999⟩,⟨Z1761,Z5381,Z1761,Z1761⟩,⟨(R u49 Z2586 49),Z5746,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7489 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1191,Z4795,Z1191,Z1191⟩,⟨Z1953,(R Z5478 u60 60),Z1953,Z1953⟩,⟨(R u126 Z2774 126),Z5846,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨Z459,Z4202,(R (R Z7633 u24 24) u88 88),Z459⟩,⟨Z1383,Z4885,Z1383,Z1383⟩,⟨Z2179,(R (R Z5565 u39 39) u103 103),Z2179,Z2179⟩,⟨(R u126 Z2973 126),Z6846,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4392 u39 39) u103 103),(R (R Z7762 u64 64) u128 128),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5265 u60 60),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2386 45),Z5659,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3237 u61 61),Z7013,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨Z88,Z3581,(R (R Z7256 u64 64) u128 128),Z88⟩,⟨(R Z1036 u88 88),(R (R (R Z4639 u39 39) u60 60) u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u44 Z1820 44),(R Z5409 u60 60),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2628,Z5768,Z2628,Z2628⟩⟩,⟨⟨Z283,Z3843,Z7512,Z283⟩,⟨(R u93 Z1286 93),Z4816,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5499,Z1975,Z1975⟩,⟨(R Z2810 u39 39),Z6720,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z524,Z4230,(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),Z524⟩,⟨Z1412,Z5207,Z1412,Z1412⟩,⟨Z2209,(R (R Z5590 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2999,(R (R Z6883 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z900,Z4450,(R (R Z7841 u64 64) u128 128),Z900⟩,⟨(R u29 Z1568 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2490 49),(R (R Z5681 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3328,Z7084,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7321,(R u65 Z126 65)⟩,⟨(R u93 Z1088 93),(R Z4681 u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u44 Z1838 44),(R (R Z5435 u39 39) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2667,Z5797,Z2667,Z2667⟩⟩,⟨⟨(R Z323 u39 39),Z3886,Z7552,(R Z323 u39 39)⟩,⟨Z1328,Z4840,Z1328,Z1328⟩,⟨Z2069,(R (R Z5524 u39 39) u103 103),Z2069,Z2069⟩,⟨Z2846,Z6769,Z2846,Z2846⟩⟩,⟨⟨Z550,Z4280,(R (R Z7675 u24 24) u88 88),Z550⟩,⟨Z1448,(R (R Z5227 u39 39) u103 103),Z1448,Z1448⟩,⟨(R u44 Z2253 44),(R Z5614 u60 60),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3042,(R (R Z6931 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨Z929,Z4510,Z929,Z929⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5307 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z5708,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3393,(R (R Z7112 u24 24) u88 88),Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3464,(R (R Z7176 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z982,(R (R Z4557 u39 39) u103 103),Z982,Z982⟩,⟨Z1736,Z5358,Z1736,Z1736⟩,⟨(R u113 Z2552 113),(R (R Z5731 u39 39) u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3732,Z7353,(R u76 Z181 76)⟩,⟨(R Z1147 u88 88),Z4780,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),Z5463,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2731 u125 125),(R (R Z5824 u39 39) u103 103),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u80 Z388 80),Z4028,Z7594,(R u80 Z388 80)⟩,⟨Z1358,(R (R Z4868 u39 39) u103 103),Z1358,Z1358⟩,⟨(R u109 Z2128 109),(R (R Z5551 u39 39) u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2927 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z724,Z4343,(R (R Z7711 u64 64) u128 128),Z724⟩,⟨(R u93 Z1485 93),Z5252,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2334 45),(R Z5640 u60 60),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 Z3201 126),(R (R Z6980 u24 24) u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3528,(R (R Z7227 u24 24) u88 88),(R u1 Z44 1)⟩,⟨Z1009,Z4618,Z1009,Z1009⟩,⟨(R Z1787 u39 39),(R Z5387 u60 60),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2590 49),(R (R Z5753 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3793,Z7495,(R u14 Z249 14)⟩,⟨(R Z1195 u88 88),Z4800,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1960,(R (R Z5483 u39 39) u103 103),Z1960,Z1960⟩,⟨(R u126 Z2778 126),Z5853,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u14 Z477 14),Z4210,(R (R Z7638 u24 24) u88 88),(R u14 Z477 14)⟩,⟨Z1394,(R Z4895 u60 60),Z1394,Z1394⟩,⟨(R Z2184 u108 108),(R Z5569 u60 60),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u126 Z2979 126),(R (R Z6855 u64 64) u128 128),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4408,Z7771,(R u80 (R Z827 u78 78) 80)⟩,⟨(R u93 Z1531 93),Z5270,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R (R Z5664 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R (R Z7282 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),Z4652,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u44 Z1826 44),Z5419,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2651,Z5773,Z2651,Z2651⟩⟩,⟨⟨Z292,Z3854,Z7520,Z292⟩,⟨(R u93 Z1299 93),Z4822,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2042,Z5505,Z2042,Z2042⟩,⟨Z2820,Z6725,Z2820,Z2820⟩⟩,⟨⟨(R Z533 u12 12),Z4240,(R (R Z7656 u24 24) u88 88),(R Z533 u12 12)⟩,⟨Z1418,Z5213,Z1418,Z1418⟩,⟨Z2232,Z5599,Z2232,Z2232⟩,⟨Z3026,Z6901,Z3026,Z3026⟩⟩,⟨⟨Z905,Z4479,Z905,Z905⟩,⟨(R u93 Z1582 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3339,Z7091,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,Z7326,(R u65 Z130 65)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1850,(R Z5440 u60 60),Z1850,Z1850⟩,⟨Z2671,Z5802,Z2671,Z2671⟩⟩,⟨⟨Z343,Z3990,(R (R Z7567 u24 24) u88 88),Z343⟩,⟨Z1335,(R Z4846 u60 60),Z1335,Z1335⟩,⟨Z2074,Z5528,Z2074,Z2074⟩,⟨(R (R Z2865 u24 24) u64 64),Z6793,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z564,Z4286,(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),Z564⟩,⟨Z1452,Z5231,Z1452,Z1452⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z5620,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨Z3046,Z6949,Z3046,Z3046⟩⟩,⟨⟨Z933,(R (R Z4521 u39 39) u103 103),Z933,Z933⟩,⟨(R u80 Z1638 80),Z5317,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z5712,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3413,(R (R Z7116 u24 24) u88 88),Z3413,Z3413⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37860 ok37860)
