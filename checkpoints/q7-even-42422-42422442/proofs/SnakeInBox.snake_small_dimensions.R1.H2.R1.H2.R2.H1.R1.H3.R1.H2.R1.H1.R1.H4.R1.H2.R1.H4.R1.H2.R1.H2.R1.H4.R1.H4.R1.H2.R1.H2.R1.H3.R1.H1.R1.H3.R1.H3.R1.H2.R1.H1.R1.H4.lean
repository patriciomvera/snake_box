import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s28210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495940796446) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 7822194193255813709854) (lf 95119232770189) (lf 95119232770189)) (node (lf 135804653084887) (lf 123153758814286) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577880243) (lf 738668407435853838) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 109962102554696) (lf 15944059559947) (lf 15944059559947)) (node (lf 65424767508531) (lf 783720901618548780) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980386013) (lf 1130494775464869902) (lf 16980386013) (lf 16980386013)) (node (lf 3350935) (lf 1107999868549251108) (lf 3350935) (lf 3350935))) (node (node (lf 117108525670533) (lf 783720896249823248) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 7896107279136445759534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 1130522264732368932) (lf 7852564517) (lf 7852564517)) (lf 3162439)) (node (node (lf 1843357) (lf 6641602571436743295004) (lf 1843357) (lf 1843357)) (node (lf 130305886822541) (lf 918834387998048310) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 1130534361507938372) (lf 68726792233005) (lf 68726792233005)) (lf 3277175))) (node (node (node (lf 1597587) (lf 1134996726899245086) (lf 1597587) (lf 1597587)) (node (lf 91276186993368266130636814) (lf 810734799580200990) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5973401685) (lf 1008923972731666518) (lf 5973401685) (lf 5973401685)) (node (lf 1135041812513980628) (lf 972891878251495438) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 918828891447050372) (lf 138551552344142) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135252212596886) (lf 7527172396562072010796) (lf 135252212596886) (lf 135252212596886)) (node (lf 8523604047) (lf 1130534357884059662) (lf 8523604047) (lf 8523604047)) (node (lf 3440925) (lf 114362497417264) (lf 3440925) (lf 3440925))) (node (node (lf 118208171532435) (lf 963865983540641808) (lf 118208171532435) (lf 118208171532435)) (node (lf 1035945575395639430) (lf 9298113871936450363438) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 1130531060959739942) (lf 7047274567) (lf 7047274567)) (lf 3162451)) (node (node (lf 11611185285) (lf 810733700068573212) (lf 11611185285) (lf 11611185285)) (node (lf 132506252353737) (lf 138550679928886) (lf 132506252353737) (lf 132506252353737)) (node (lf 9298240007368016167116) (lf 118761215451224) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506559))) (node (node (node (lf 11074183301) (lf 13087637548) (lf 11074183301) (lf 11074183301)) (node (lf 1369155862660497452) (lf 7822338308443889827870) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 761939) (lf 1130481581190922252) (lf 761939) (lf 761939)) (node (lf 135805928128694) (lf 972891878654148628) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 86871016292486) (lf 123158389571680) (lf 86871016292486) (lf 86871016292486)) (node (lf 137450900242586) (lf 94566456344620) (lf 137450900242586) (lf 137450900242586)) (node (lf 1843421) (lf 1062934734143586324) (lf 1843421) (lf 1843421)) (node (lf 3162407) (lf 118761215164472) (lf 3162407) (lf 3162407))) (node (node (lf 153937533648916) (lf 1135007169977434128) (lf 153937533648916) (lf 153937533648916)) (node (lf 119311039013061) (lf 7896026217641687826484) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577781927) (lf 138003205521456) (lf 16577781927) (lf 16577781927)) (lf 3473761)) (node (node (lf 15503581351) (lf 8265060165114212745244) (lf 15503581351) (lf 15503581351)) (node (lf 46734814781461) (lf 1135017065716875336) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192058031) (lf 1130538760896692312) (lf 132507192058031) (lf 132507192058031)) (lf 5234778128))) (node (node (node (lf 13355835527) (lf 1135002774548742190) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864357) (lf 8265105202209998159902) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728667) (lf 1130522263121756172) (lf 1728667) (lf 1728667)) (node (lf 16980484317) (lf 1044949472826425366) (lf 16980484317) (lf 16980484317))) (node (node (lf 12013723795) (lf 819740897712504848) (lf 12013723795) (lf 12013723795)) (node (lf 614467) (lf 1135001672554086444) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1130522263792844822) (lf 1990891) (lf 1990891)) (node (lf 3375413) (lf 1062968273274765400) (lf 3375413) (lf 3375413))) (node (node (lf 85837127663780156267462668) (lf 1080980466318344208) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15772246155) (lf 123157382692916) (lf 15772246155) (lf 15772246155)) (node (lf 16175145161) (lf 129752774836280) (lf 16175145161) (lf 16175145161)) (lf 3195245)) (node (node (lf 15772000427) (lf 954848891365916700) (lf 15772000427) (lf 15772000427)) (node (lf 134704470204565) (lf 1008918475173527628) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 8707538819708075819020) (lf 16175194345) (lf 16175194345)) (lf 783715955829489692)))) (node (node (node (node (lf 1138821) (lf 918841536971112478) (lf 1138821) (lf 1138821)) (node (lf 95119165653132) (lf 774706005782396958) (lf 95119165653132) (lf 95119165653132)) (node (lf 135804250415255) (lf 16912449614) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727329415253) (lf 7969741115451901263886) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 42333143965709) (lf 1080976073842098252) (lf 42333143965709) (lf 42333143965709)) (node (lf 65424767508503) (lf 8855247897879028072492) (lf 65424767508503) (lf 65424767508503)) (node (lf 16980353229) (lf 882790748645785614) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 972868784883105830) (lf 3514795) (lf 3514795))) (node (node (lf 954848892909928580) (lf 918828887084204048) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 47834058006599) (lf 7896125293534955274286) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638241477) (lf 1071946881670430756) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 352291) (lf 7895981168451274506268) (lf 352291) (lf 352291)) (node (lf 8707854109071898132620) (lf 1135007169977630774) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873069) (lf 138002669551686) (lf 132507057873069) (lf 132507057873069)) (lf 3375485))) (node (node (node (lf 2483134469) (lf 783720904101576748) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971407) (lf 810734802801426462) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510288981) (lf 138552827412566) (lf 6510288981) (lf 6510288981)) (node (lf 9298262528114529304756) (lf 1098992667818098702) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1171471) (lf 14228414548) (lf 1171471) (lf 1171471)) (node (lf 171527639580724) (lf 900814491930394668) (lf 171527639580724) (lf 171527639580724)) (node (lf 14967038111) (lf 1130493676355878932) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 127557308317744) (lf 3359007) (lf 3359007))) (node (node (lf 118209782210711) (lf 819754091852234768) (lf 118209782210711) (lf 118209782210711)) (node (lf 57730333745223) (lf 117659421818926) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1130534359494672422) (lf 7449927719) (lf 7449927719)) (lf 3424597)) (node (node (lf 99517413499013) (lf 9297969746852769595420) (lf 99517413499013) (lf 99517413499013)) (node (lf 131956429430984) (lf 1080973869248528456) (lf 131956429430984) (lf 131956429430984)) (node (lf 1957999) (lf 129756331991148) (lf 1957999) (lf 1957999)) (lf 89620801110032))) (node (node (node (lf 1543626759) (lf 900815593925050414) (lf 1543626759) (lf 1543626759)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 104576584825608356753915930) (lf 1130493675819008012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 936838892513165334) (lf 1040507) (lf 1040507))) (node (node (lf 783713206178758790) (lf 1135039060579942512) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094009373) (lf 8855401020266358947884) (lf 4094009373) (lf 4094009373)) (node (lf 1843409) (lf 1130538756333289492) (lf 1843409) (lf 1843409)) (node (lf 3309863) (lf 1044949475913433156) (lf 3309863) (lf 3309863))) (node (node (lf 1269787) (lf 13422362640) (lf 1269787) (lf 1269787)) (node (lf 14564270277) (lf 109963242962996) (lf 14564270277) (lf 14564270277)) (node (lf 13282160193960349040712) (lf 138004547862576) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3162467)) (node (node (lf 127005875364007) (lf 918820094346887196) (lf 127005875364007) (lf 127005875364007)) (node (lf 64327135043605) (lf 1135019264605536332) (lf 64327135043605) (lf 64327135043605)) (node (lf 131957436268718) (lf 1130537662458789992) (lf 131957436268718) (lf 131957436268718)) (lf 131954482479120))) (node (node (node (lf 1646727) (lf 918833290969448500) (lf 1646727) (lf 1646727)) (node (lf 93091568025198314593337364) (lf 963857190132301854) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510321749) (lf 1130533258238197772) (lf 6510321749) (lf 6510321749)) (node (lf 14093884496544902398014) (lf 972867685371478052) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 3556941843) (lf 1008892084880637968) (lf 3556941843) (lf 3556941843)) (node (lf 1663171) (lf 98967723868206) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1130537656955863062) (lf 1990819) (lf 1990819)) (node (lf 3178809) (lf 1062977069367787624) (lf 3178809) (lf 3178809))) (node (node (lf 990878240020267148) (lf 15033171984) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 59928551661581) (lf 138550545711156) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040960235) (lf 138005219033144) (lf 16040960235) (lf 16040960235)) (lf 3285391)) (node (node (lf 1417261) (lf 963856090620674076) (lf 1417261) (lf 1417261)) (node (lf 9002984002601856041108) (lf 13691240524) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132507057856721) (lf 114358604922892) (lf 132507057856721) (lf 132507057856721)) (lf 918841536836894748)))) (node (node (node (node (lf 1138823) (lf 954870333990141982) (lf 1138823) (lf 1138823)) (node (lf 129753983254668) (lf 7822203200455068467230) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798002144061571270) (lf 123159530176596) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724904574675183108148) (lf 1071934784022118414) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 112710479093899) (lf 112163273293900) (lf 112710479093899) (lf 112710479093899)) (node (lf 93694038668630720082395158) (lf 7379517379178834346028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1826911) (lf 114359612325902) (lf 1826911) (lf 1826911)) (node (lf 3408145) (lf 1071971071664439334) (lf 3408145) (lf 3408145))) (node (node (lf 1237015) (lf 1080958476085461008) (lf 1237015) (lf 1237015)) (node (lf 98531217785703672605851654) (lf 954858784151945262) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 91269867372582) (lf 15906676901) (lf 15906676901)) (lf 3244363)) (node (node (lf 1400995) (lf 774704906270769180) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 117659958689846) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823949) (lf 1130531063107223622) (lf 132507057823949) (lf 132507057823949)) (lf 3473789))) (node (node (node (lf 4630814725) (lf 900827139401121836) (lf 4630814725) (lf 4630814725)) (node (lf 130853629149326) (lf 8855256897381701435422) (lf 130853629149326) (lf 130853629149326)) (node (lf 123709622509781) (lf 1080987064327864416) (lf 123709622509781) (lf 123709622509781)) (node (lf 69826975260727) (lf 9076861011850404134926) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 43432789811215) (lf 14362001475) (lf 43432789811215) (lf 43432789811215)) (node (lf 516123) (lf 9298077842039919706156) (lf 516123) (lf 516123)) (node (lf 1585320401457348696) (lf 137998641856532) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490079) (lf 1044953867785797680) (lf 3490079) (lf 3490079))) (node (node (lf 963870386419851410) (lf 12080021520) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 114912455614661) (lf 123156980039726) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927463) (lf 16844783664) (lf 16040927463) (lf 16040927463)) (lf 3277145)) (node (node (lf 1368103) (lf 7822239228152575868956) (lf 1368103) (lf 1368103)) (node (lf 102158438002440724053245970) (lf 116561655005256) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129856700463) (lf 138005085552756) (lf 62129856700463) (lf 62129856700463)) (lf 95668450738192))) (node (node (node (lf 4764917767) (lf 95668451000366) (lf 4764917767) (lf 4764917767)) (node (lf 12148170899) (lf 1008893184392675358) (lf 12148170899) (lf 12148170899)) (node (lf 2056413) (lf 137998104920076) (lf 2056413) (lf 2056413)) (node (lf 2072701) (lf 936839992024809494) (lf 2072701) (lf 2072701))) (node (node (lf 149536802742286) (lf 1335422) (lf 149536802742286) (lf 149536802742286)) (node (lf 4228309023) (lf 8855446056262632734764) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 85222217875478) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 9003056050843736145988) (lf 3359023) (lf 3359023))) (node (node (lf 1302683) (lf 13690830864) (lf 1302683) (lf 1302683)) (node (lf 15638077641) (lf 9298077846437966217268) (lf 15638077641) (lf 15638077641)) (node (lf 1621357445551800392) (lf 138005084799024) (lf 1621357445551800392) (lf 1621357445551800392)) (lf 3342691)) (node (node (lf 1908903) (lf 10469621788) (lf 1908903) (lf 1908903)) (node (lf 119311307530389) (lf 9298113888429124780108) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946281) (lf 1099008061853302892) (lf 62129856946281) (lf 62129856946281)) (lf 138549404860432))) (node (node (node (lf 1006739467) (lf 98966986276916) (lf 1006739467) (lf 1006739467)) (node (lf 134702322458773) (lf 138549069316126) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241820749) (lf 1107962482066153484) (lf 6241820749) (lf 6241820749)) (node (lf 1974497) (lf 936857585150640164) (lf 1974497) (lf 1974497))) (node (node (lf 3556941829) (lf 85770362912784) (lf 3556941829) (lf 3556941829)) (node (lf 97926681079912863791333380) (lf 819750794927980590) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 137999715532836) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 1108016364176457838) (lf 3506491) (lf 3506491))) (node (node (lf 10551960982613777399830) (lf 16912449552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 114912724082829) (lf 900819986267308086) (lf 114912724082829) (lf 114912724082829)) (node (lf 9224444023324234301610) (lf 138002669535300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393)) (node (node (lf 59926672416805) (lf 1080949680932519964) (lf 59926672416805) (lf 59926672416805)) (node (lf 65426915254343) (lf 1135023662652096590) (lf 65426915254343) (lf 65426915254343)) (node (lf 1990771) (lf 936857583540027404) (lf 1990771) (lf 1990771)) (lf 1080971123422527516)))) (node (node (node (node (lf 1204363) (lf 10603487262) (lf 1204363) (lf 1204363)) (node (lf 61026184060967) (lf 9297942726354516951070) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798002144061472918) (lf 14228111444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 7969876223440722624526) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112711552835717) (lf 1335374) (lf 112711552835717) (lf 112711552835717)) (node (lf 135801968418967) (lf 8264961094718503436332) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1130531059349127182) (lf 6510338079) (lf 6510338079)) (node (lf 3408153) (lf 135247849521200) (lf 3408153) (lf 3408153))) (node (node (lf 5838921751) (lf 819750793317302288) (lf 5838921751) (lf 5838921751)) (node (lf 1035945575462789314) (lf 11677581358) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 9003074085041038983332) (lf 1130512369261789222) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359055)) (node (node (lf 10773348927599370608674) (lf 7895990175650529263644) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12322920488879339945998) (lf 123157516910646) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104127590605) (lf 1130537660177088582) (lf 139104127590605) (lf 139104127590605)) (lf 3383707))) (node (node (node (lf 1613957) (lf 107213927071788) (lf 1613957) (lf 1613957)) (node (lf 62125695688749) (lf 109961766567966) (lf 62125695688749) (lf 62125695688749)) (node (lf 123159866687700) (lf 16107159664) (lf 123159866687700) (lf 123159866687700)) (node (lf 135805995245751) (lf 972858889278455828) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 81605370723237347941498886) (lf 1080987068958376032) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 2056371) (lf 1008900880974069804) (lf 2056371) (lf 2056371)) (node (lf 193520556802136) (lf 114359612375060) (lf 193520556802136) (lf 193520556802136)) (node (lf 3227941) (lf 1108004263508508720) (lf 3227941) (lf 3227941))) (node (node (lf 3825393685) (lf 100060793061392) (lf 3825393685) (lf 3825393685)) (node (lf 14027399367) (lf 138550143057966) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 138001997414448) (lf 16577847527) (lf 16577847527)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 7822320292945868685340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 16309215443) (lf 131954818023496) (lf 16309215443) (lf 16309215443)) (node (lf 69826438291503) (lf 1062968269717995608) (lf 69826438291503) (lf 69826438291503)) (lf 107214597963792))) (node (node (node (lf 1368199) (lf 1008913530592428078) (lf 1368199) (lf 1368199)) (node (lf 16308920467) (lf 86869874950174) (lf 16308920467) (lf 16308920467)) (node (lf 2056415) (lf 1130512367516958732) (lf 2056415) (lf 2056415)) (node (lf 14020088513050138345532) (lf 1107967979624464406) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 3422724115) (lf 138551552360572) (lf 3422724115) (lf 3422724115)) (node (lf 8523341855) (lf 131952938975276) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 1130512368188047382) (lf 1925351) (lf 1925351)) (node (lf 3211569) (lf 1071971073811923014) (lf 3211569) (lf 3211569))) (node (node (lf 10478020865789331144716) (lf 131948912164880) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 5302231115) (lf 8265096207105371308084) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 13959913528) (lf 15638257865) (lf 15638257865)) (lf 3260777)) (node (node (lf 3154485291) (lf 8265096193911231774748) (lf 3154485291) (lf 3154485291)) (node (lf 119311307415701) (lf 117661435084876) (lf 119311307415701) (lf 119311307415701)) (node (lf 1657386792662171696) (lf 1130537662861443182) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 734173611149213724))) (node (node (node (lf 11476787339) (lf 13423108168) (lf 11476787339) (lf 11476787339)) (node (lf 1098977826827436180) (lf 783720898397323308) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241755165) (lf 1130485979371716622) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1044949473765949476) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 918821190502694928) (lf 99516339626131) (lf 99516339626131)) (node (lf 125907840344261) (lf 9297978763947629002798) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852630117) (lf 891802896575283236) (lf 7852630117) (lf 7852630117)) (node (lf 3178821) (lf 9076897092324469669996) (lf 3178821) (lf 3178821))) (node (node (lf 14966579343) (lf 7379409283991684235292) (lf 14966579343) (lf 14966579343)) (node (lf 130306155323589) (lf 900819989488533558) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 1130531062973005892) (lf 68727060930637) (lf 68727060930637)) (lf 3309941)) (node (node (lf 90673421184014633310388236) (lf 6715389548831227346974) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 65426780905495) (lf 1135024762163740750) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577896691) (lf 1071971069919608844) (lf 16577896691) (lf 16577896691)) (lf 1135014318951071772))))) (node (node (node (node (node (lf 548871) (lf 783715955963707422) (lf 548871) (lf 548871)) (node (lf 130303739125925) (lf 7895981169550786134046) (lf 130303739125925) (lf 130303739125925)) (node (lf 122610110881943) (lf 16107044942) (lf 122610110881943) (lf 122610110881943)) (node (lf 16309182643) (lf 936838891976294414) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957888523) (lf 109964250038344) (lf 24740957888523) (lf 24740957888523)) (node (lf 34638441930775) (lf 7527082324569524437036) (lf 34638441930775) (lf 34638441930775)) (node (lf 14832804045) (lf 85221681004558) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 9076770951952484466724) (lf 3416479) (lf 3416479))) (node (node (lf 117110136348821) (lf 810742494416699408) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 8855337970971087274030) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 1130531060825522212) (lf 6778560549) (lf 6778560549)) (lf 3211591)) (node (node (lf 15033680028) (lf 6715389547731715719196) (lf 15033680028) (lf 15033680028)) (node (lf 8707854109071898132676) (lf 963870381587415094) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630630988) (lf 1130537660042870852) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 1134993975838007326) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 91277957943850287122169870) (lf 7896017198347805163550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332287348809) (lf 131955757547606) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513980596) (lf 1044949472289554446) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 918828892453707914) (lf 13087260750) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 135252212498582) (lf 900814488709169196) (lf 135252212498582) (lf 135252212498582)) (node (lf 6375989279) (lf 1130537656418992142) (lf 6375989279) (lf 6375989279)) (node (lf 3473693) (lf 972886377069330480) (lf 3473693) (lf 3473693))) (node (node (lf 118209782145171) (lf 11677319184) (lf 118209782145171) (lf 118209782145171)) (node (lf 1646665) (lf 954858786970566702) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1062940781927301158) (lf 7047274535) (lf 7047274535)) (lf 3277139)) (node (node (lf 15369347237) (lf 8264952078723155656732) (lf 15369347237) (lf 15369347237)) (node (lf 123159329734856) (lf 12214845494) (lf 123159329734856) (lf 123159329734856)) (node (lf 9298240007368016167084) (lf 138003206504536) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 116561319460899))) (node (node (node (lf 13221666949) (lf 1135014320024813612) (lf 13221666949) (lf 13221666949)) (node (lf 11216124826914795126800) (lf 7896125284738862252062) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 761931) (lf 698139315498287116) (lf 761931) (lf 761931)) (node (lf 135805122822326) (lf 1071971070456479764) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 95667109314694) (lf 16107044931) (lf 95667109314694) (lf 95667109314694)) (node (lf 4094074925) (lf 8855392013067104190508) (lf 4094074925) (lf 4094074925)) (node (lf 15101272273) (lf 1130533258775068692) (lf 15101272273) (lf 15101272273)) (node (lf 3211559) (lf 1108015258624950328) (lf 3211559) (lf 3211559))) (node (node (lf 1261056277933637652) (lf 100064014286864) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 128107132035269) (lf 100067638165556) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 127553751547952) (lf 15503777959) (lf 15503777959)) (lf 3490145)) (node (node (lf 12282290311) (lf 8855355975473992138780) (lf 12282290311) (lf 12282290311)) (node (lf 64327403610181) (lf 963882476215320652) (lf 64327403610181) (lf 64327403610181)) (node (lf 131957436268774) (lf 1062977065811017832) (lf 131957436268774) (lf 131957436268774)) (lf 10939383824))) (node (node (node (lf 11208417415) (lf 1135014320159031342) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864341) (lf 8855401012569777553438) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056395) (lf 1044920335097200652) (lf 2056395) (lf 2056395)) (node (lf 1139548161054703836) (lf 9076861016248450646038) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 7748434236364146507923) (lf 918820090991050768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 6715425586424339398702) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 1130531059885998102) (lf 1925315) (lf 1925315)) (node (lf 3391797) (lf 1071975472529522776) (lf 3391797) (lf 3391797))) (node (node (lf 10537312397) (lf 14227767312) (lf 10537312397) (lf 10537312397)) (node (lf 1053954476615417994) (lf 131953475846196) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1080992019110461640) (lf 138004547862584) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3244397)) (node (node (lf 11745452171) (lf 8265105201110486532124) (lf 11745452171) (lf 11745452171)) (node (lf 9003002018649834406084) (lf 131955086458956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 936838891842076684) (lf 132507192074449) (lf 132507192074449)) (lf 878297595318222876)))) (node (node (node (node (lf 1204357) (lf 89620801503262) (lf 1204357) (lf 1204357)) (node (lf 129753983303844) (lf 6641611579735509680158) (lf 129753983303844) (lf 129753983303844)) (node (lf 118211661586583) (lf 1032270) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329415221) (lf 78069084061710) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 13690830915) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 98967589650476) (lf 65424633258023) (lf 65424633258023)) (node (lf 14832738461) (lf 1130511268139532302) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 1107976775717486630) (lf 3383707) (lf 3383707))) (node (node (lf 954862087519248530) (lf 94563234840592) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 56630151012359) (lf 8265060175009817395246) (lf 56630151012359) (lf 56630151012359)) (node (lf 15638241445) (lf 1130534359360454692) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 417827) (lf 8264916049926136627228) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 100064014483510) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639757) (lf 972886381565771846) (lf 139104127639757) (lf 139104127639757)) (lf 3391869))) (node (node (node (lf 4630618117) (lf 878297596391964716) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 7527091324072197799966) (lf 131403384938639) (lf 131403384938639)) (node (lf 5973385289) (lf 14362329174) (lf 5973385289) (lf 5973385289)) (node (lf 1135041811574325428) (lf 1107999867072856078) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 17043571204107) (lf 14227767363) (lf 17043571204107) (lf 17043571204107)) (node (lf 516157) (lf 7822338316140471222316) (lf 516157) (lf 516157)) (node (lf 123160269340830) (lf 1130494775867523092) (lf 123160269340830) (lf 123160269340830)) (node (lf 3408159) (lf 129756331606064) (lf 3408159) (lf 3408159))) (node (node (lf 118209782145159) (lf 98961281417232) (lf 118209782145159) (lf 118209782145159)) (node (lf 57730333745221) (lf 9298122879135705120814) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 1130537658029604902) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 125906229502117) (lf 810733703289798684) (lf 125906229502117) (lf 125906229502117)) (node (lf 1080987069898653896) (lf 13422411848) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856897103) (lf 138004548681836) (lf 62129856897103) (lf 62129856897103)) (lf 107212987154448))) (node (node (node (lf 2617368583) (lf 900827139535339566) (lf 2617368583) (lf 2617368583)) (node (lf 3691421747) (lf 918821193858514974) (lf 3691421747) (lf 3691421747)) (node (lf 1827037) (lf 747682759690207244) (lf 1827037) (lf 1827037)) (node (lf 2072827) (lf 7969732112650693017622) (lf 2072827) (lf 2072827))) (node (node (lf 26939175854093) (lf 16912769148) (lf 26939175854093) (lf 26939175854093)) (node (lf 8389107757) (lf 117659287601196) (lf 8389107757) (lf 8389107757)) (node (lf 843877) (lf 1130493676490096662) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 1062963874422947908) (lf 3326247) (lf 3326247))) (node (node (lf 237595) (lf 112155421147152) (lf 237595) (lf 237595)) (node (lf 15638012101) (lf 900818889976905780) (lf 15638012101) (lf 15638012101)) (node (lf 1621357445551800420) (lf 130852286480432) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3195235)) (node (node (lf 8486322024707295297670) (lf 954848888547295260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762089264516544363790356) (lf 112158642389068) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 131957436235950) (lf 1130538761970434152) (lf 131957436235950) (lf 131957436235950)) (lf 1335312))) (node (node (node (lf 1646725) (lf 954862087988478004) (lf 1646725) (lf 1646725)) (node (lf 99517816152213) (lf 123155906297886) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510321741) (lf 1071941932861472780) (lf 6510321741) (lf 6510321741)) (node (lf 14093884496544365527102) (lf 1071946878650023972) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 29139004465171) (lf 1080949679992307728) (lf 29139004465171) (lf 29139004465171)) (node (lf 1728707) (lf 9297969756748374245422) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 1130538756467507222) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 1071984268622545000) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 1135030259721961488) (lf 1302559) (lf 1302559)) (node (lf 12249052438445024641036) (lf 12080627764) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 15906726091) (lf 891820488761327684) (lf 15906726091) (lf 15906726091)) (lf 3342703)) (node (node (lf 26941055131685) (lf 8855446047466539712540) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002017000365523092) (lf 1135019264740130892) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175177937) (lf 972854491231944716) (lf 16175177937) (lf 16175177937)) (lf 107212853329948)))) (node (node (node (node (lf 1204359) (lf 1008913529518686238) (lf 1204359) (lf 1204359)) (node (lf 1433647) (lf 7895990176750040891422) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 131955623329876) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 114358739206158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112711552835723) (lf 116561319460942) (lf 112711552835723) (lf 112711552835723)) (node (lf 93696104730989123407855638) (lf 7527091331768779194412) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510338135) (lf 138002669092878) (lf 6510338135) (lf 6510338135)) (node (lf 3457297) (lf 8781623047872106397734) (lf 3457297) (lf 3457297))) (node (node (lf 2080563219) (lf 11543085072) (lf 2080563219) (lf 2080563219)) (node (lf 98531217821732469624815622) (lf 963865983540903982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443547845) (lf 137999849750566) (lf 16443547845) (lf 16443547845)) (lf 3391821)) (node (node (lf 1466531) (lf 7527055294175667142684) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339946054) (lf 9298122883533751631926) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057823917) (lf 1062958374113345606) (lf 132507057823917) (lf 132507057823917)) (lf 3506557))) (node (node (node (lf 1155205) (lf 918828892922937388) (lf 1155205) (lf 1155205)) (node (lf 130853629116558) (lf 100066161770526) (lf 130853629116558) (lf 130853629116558)) (node (lf 119311441764553) (lf 138553498501216) (lf 119311441764553) (lf 119311441764553)) (node (lf 69826975162455) (lf 936838892378947604) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 43433863553039) (lf 14362894422) (lf 43433863553039) (lf 43433863553039)) (node (lf 94905178124558540946620442) (lf 918828890439909420) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401457348696) (lf 1130511268542185492) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3522847) (lf 1062968266563715120) (lf 3522847) (lf 3522847))) (node (node (lf 963870385950048390) (lf 1135006070465789968) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 128106595147973) (lf 1008901982499110958) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577798375) (lf 107762541953072) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 10846928735012479320070) (lf 7896026204447548293148) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14430150867) (lf 117661166649416) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324303) (lf 138005219770486) (lf 69826438324303) (lf 69826438324303)) (lf 107214061027344))) (node (node (node (lf 4765048839) (lf 107214061289518) (lf 4765048839) (lf 4765048839)) (node (lf 16308936883) (lf 1080950779504345118) (lf 16308936883) (lf 16308936883)) (node (lf 1810587) (lf 137998104985612) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675347548) (lf 82467130572822) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 149536802742284) (lf 1032259) (lf 149536802742284) (lf 149536802742284)) (node (lf 8523341879) (lf 123156845821996) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 137998776008726) (lf 1990885) (lf 1990885)) (node (lf 3457327) (lf 9076861041537218084932) (lf 3457327) (lf 3457327))) (node (node (lf 1269907) (lf 1135019264605519888) (lf 1269907) (lf 1269907)) (node (lf 15638143177) (lf 12080234548) (lf 15638143177) (lf 15638143177)) (node (lf 1621357445551784008) (lf 138005219033136) (lf 1621357445551784008) (lf 1621357445551784008)) (lf 3178857)) (node (node (lf 1908901) (lf 1134992876326469660) (lf 1908901) (lf 1908901)) (node (lf 134704470319301) (lf 954875279644983372) (lf 134704470319301) (lf 134704470319301)) (node (lf 62129856946225) (lf 1130537662727225452) (lf 62129856946225) (lf 62129856946225)) (lf 138546787147792))) (node (node (node (lf 9597722763) (lf 918834384642424867) (lf 9597722763) (lf 9597722763)) (node (lf 99517749035156) (lf 10604232734) (lf 99517749035156) (lf 99517749035156)) (node (lf 8389369941) (lf 1130538755796418572) (lf 8389369941) (lf 8389369941)) (node (lf 16913400032) (lf 7969885242734605287460) (lf 16913400032) (lf 16913400032))) (node (node (lf 5704687637) (lf 783713199668314128) (lf 5704687637) (lf 5704687637)) (node (lf 97926681115941660810297348) (lf 7822239238048180518958) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 137999715598372) (lf 7852597349) (lf 7852597349)) (node (lf 3522875) (lf 9076861052532334362712) (lf 3522875) (lf 3522875))) (node (node (lf 10551960982613777399822) (lf 1032208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 130305886871749) (lf 7822320307239519846454) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 972885282054144068) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 59926672416781) (lf 138548935098396) (lf 59926672416781) (lf 59926672416781)) (node (lf 48934106488855) (lf 116556688949326) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 972891878117277708) (lf 7986913395) (lf 7986913395)) (lf 10940022812)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (node (lf 34637904994319) (lf 783713205037154334) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798001593970114710) (lf 1135023662786642004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 8781532962685419290638) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 112711552966797) (lf 639043) (lf 112711552966797) (lf 112711552966797)) (node (lf 135801968320663) (lf 100067101294636) (lf 135801968320663) (lf 135801968320663)) (node (lf 6376054863) (lf 1062934733740933134) (lf 6376054863) (lf 6376054863)) (node (lf 3424537) (lf 114362363183152) (lf 3424537) (lf 3424537))) (node (node (lf 47832447049751) (lf 900815587817930768) (lf 47832447049751) (lf 47832447049751)) (node (lf 963880284776317062) (lf 1135002771931119662) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 114360350629926) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 10773348923200854310916) (lf 95667980976156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12322920488879339913230) (lf 1008906380545622070) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590573) (lf 1130538759688732742) (lf 139104127590573) (lf 139104127590573)) (lf 3408255))) (node (node (node (lf 10000375941) (lf 954870334929666092) (lf 10000375941) (lf 10000375941)) (node (lf 62125695688721) (lf 9298059819944828796958) (lf 62125695688721) (lf 62125695688721)) (node (lf 123159866687688) (lf 16912466044) (lf 123159866687688) (lf 123159866687688)) (node (lf 135805189939383) (lf 1071938082557001748) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 96217938911371) (lf 15033720928) (lf 96217938911371) (lf 96217938911371)) (node (lf 1400987) (lf 1080958476085739564) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 972862741596012564) (lf 15101321433) (lf 15101321433)) (node (lf 3260709) (lf 1071984262045827120) (lf 3260709) (lf 3260709))) (node (node (lf 5973155863) (lf 954863182198259728) (lf 5973155863) (lf 5973155863)) (node (lf 128107668906183) (lf 11677974574) (lf 128107668906183) (lf 128107668906183)) (node (lf 16040911047) (lf 13959913520) (lf 16040911047) (lf 16040911047)) (lf 3375457)) (node (node (lf 88859811120685952352403462) (lf 109961632350236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14430134419) (lf 1080973870188331080) (lf 14430134419) (lf 14430134419)) (node (lf 69826438094895) (lf 1130533263338471512) (lf 69826438094895) (lf 69826438094895)) (lf 109962102112272))) (node (node (node (lf 1630343) (lf 1080971124630487086) (lf 1630343) (lf 1630343)) (node (lf 8929043885775664726162) (lf 8855392005370522796062) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826971) (lf 114359612309516) (lf 1826971) (lf 1826971)) (node (lf 114852565098911132447113276) (lf 936856484699471894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659219) (lf 774704900767711248) (lf 10134659219) (lf 10134659219)) (node (lf 1597507) (lf 1080958477025542188) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 114359612391446) (lf 1990887) (lf 1990887)) (node (lf 3244337) (lf 8707836089169320017990) (lf 3244337) (lf 3244337))) (node (node (lf 10478164980977407000588) (lf 638992) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99740291179273090748661770) (lf 8855401024664405458996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789388489) (lf 16846028856) (lf 132506789388489) (lf 132506789388489)) (lf 3309929)) (node (node (lf 3020251147) (lf 8855392004271011168284) (lf 3020251147) (lf 3020251147)) (node (lf 134704738771093) (lf 9298122895628379537484) (lf 134704738771093) (lf 134704738771093)) (node (lf 1657386792527921200) (lf 1130538762775740532) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 878288799225069596))) (node (node (node (lf 13624270987) (lf 13422362691) (lf 13624270987) (lf 13624270987)) (node (lf 134152566636692) (lf 7822203208151649861676) (lf 134152566636692) (lf 134152566636692)) (node (lf 8389369885) (lf 738675560569667598) (lf 8389369885) (lf 8389369885)) (node (lf 3293443) (lf 1062963872275464228) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 86866653331472) (lf 117108525670547) (lf 117108525670547)) (node (lf 125908377215173) (lf 819750798149206062) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 1130512369127571492) (lf 7315693637) (lf 7315693637)) (lf 3195205)) (node (node (lf 999886538786652302) (lf 7526983236581629083676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 130306155323533) (lf 8855355989767643299894) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930605) (lf 1062957274601717828) (lf 68727060930605) (lf 68727060930605)) (lf 3342709)) (node (node (lf 90673421238059478307651596) (lf 7379472335485979164702) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103366625961301253300994070) (lf 117656200593486) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 9076861010750892507148) (lf 16443662547) (lf 16443662547)) (lf 89620667678748))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878297595452440606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415303) (lf 1135039055815114830) (lf 135804250415303) (lf 135804250415303)) (node (lf 9224480056519836713138) (lf 7969732108252646506510) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15944059559941) (lf 112163272900684) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772698647) (lf 7822230229749414133804) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980353237) (lf 137998239137806) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 9076861023945032040484) (lf 3449251) (lf 3449251))) (node (node (lf 117110136283269) (lf 819749693805658128) (lf 117110136283269) (lf 117110136283269)) (node (lf 8412670172895966150788) (lf 900815591442022446) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 1062939682415673380) (lf 15906709733) (lf 15906709733)) (lf 3227975)) (node (node (lf 303139) (lf 7527046286976412385308) (lf 303139) (lf 303139)) (node (lf 8117504253868195217548) (lf 1008906378532208694) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016382146554406048989228) (lf 1130538759554515012) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3187075))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 98966650126366) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288983) (lf 9298239994716249522262) (lf 6510288983) (lf 6510288983)) (node (lf 1135041812513849524) (lf 1062963870799069198) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7527046286980775231620) (lf 1008922877850550356) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1107986125593821334) (lf 7822320301741961707564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8523603999) (lf 1130538755930636302) (lf 8523603999) (lf 8523603999)) (node (lf 3490077) (lf 1071965570347876400) (lf 3490077) (lf 3490077))) (node (node (lf 100615985488007) (lf 1135002771930857488) (lf 100615985488007) (lf 100615985488007)) (node (lf 48933166964805) (lf 8265105211006091182126) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1130533259983028262) (lf 7986864231) (lf 7986864231)) (lf 3375445)) (node (node (lf 12148056197) (lf 8855247889082935050268) (lf 12148056197) (lf 12148056197)) (node (lf 131955422757064) (lf 1135007170112225334) (lf 131955422757064) (lf 131955422757064)) (node (lf 8855504637150434525356) (lf 127557308735592) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 89620666875920))) (node (node (node (lf 13221798021) (lf 107213927465004) (lf 13221798021) (lf 13221798021)) (node (lf 1369155862660497424) (lf 8855355976573503766558) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 778323) (lf 698140415009931276) (lf 778323) (lf 778323)) (node (lf 1112522164304265398) (lf 9076861015148939018260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 95668115988618) (lf 16107724912) (lf 95668115988618) (lf 95668115988618)) (node (lf 4094074909) (lf 116559775957036) (lf 4094074909) (lf 4094074909)) (node (lf 15101272273) (lf 1071941933398343700) (lf 15101272273) (lf 15101272273)) (node (lf 3227943) (lf 7969885260326791331908) (lf 3227943) (lf 3227943))) (node (node (lf 153937533927446) (lf 109956397858832) (lf 153937533927446) (lf 153937533927446)) (node (lf 14027399365) (lf 9297978767246163886132) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 138004279394352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 15503646887) (lf 112160655638556) (lf 15503646887) (lf 15503646887)) (node (lf 48933972254741) (lf 1080976068271784012) (lf 48933972254741) (lf 48933972254741)) (node (lf 1080995317913796782) (lf 1130533264412213352) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 13086867472))) (node (node (node (lf 13355901063) (lf 95668451393582) (lf 13355901063) (lf 13355901063)) (node (lf 64324987297813) (lf 117658348077086) (lf 64324987297813) (lf 64324987297813)) (node (lf 1663131) (lf 1130531059214909452) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 936839992964333604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1220629) (lf 85767141687312) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 810743595673223214) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1062934734277804054) (lf 1925283) (lf 1925283)) (node (lf 3424565) (lf 1098997070293794904) (lf 3424565) (lf 3424565))) (node (node (lf 14832345237) (lf 116556688949264) (lf 14832345237) (lf 14832345237)) (node (lf 1679437) (lf 9298239976024551850036) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 138004682096696) (lf 1925227) (lf 1925227)) (lf 3309933)) (node (node (lf 15772016811) (lf 8855401011470265925660) (lf 15772016811) (lf 15772016811)) (node (lf 8117540287063797563540) (lf 9298239989218691383372) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175194321) (lf 747674507715854348) (lf 16175194321) (lf 16175194321)) (lf 810737553593761820)))) (node (node (node (node (lf 1335429) (lf 86866653634590) (lf 1335429) (lf 1335429)) (node (lf 129753983303820) (lf 7527055295275178770462) (lf 129753983303820) (lf 129753983303820)) (node (lf 122609976533143) (lf 138546921832526) (lf 122609976533143) (lf 122609976533143)) (node (lf 68727329300533) (lf 882783596853985294) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 42334217805837) (lf 13691805772) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 9297969755648862617644) (lf 65424633258007) (lf 65424633258007)) (node (lf 16980353181) (lf 891797947900542990) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 972891879862108198) (lf 3244303) (lf 3244303))) (node (node (lf 954862087049461892) (lf 954857684640038928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 98531217821735768226848834) (lf 112161863598126) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16443613413) (lf 1130537657895387172) (lf 16443613413) (lf 16443613413)) (lf 3457353)) (node (node (lf 1351843) (lf 94568469331996) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 954863185017077814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639725) (lf 1130522267014070342) (lf 139104127639725) (lf 139104127639725)) (lf 3416479))) (node (node (node (lf 2483200005) (lf 810742501865848876) (lf 2483200005) (lf 2483200005)) (node (lf 96218677297294) (lf 819741998834958366) (lf 96218677297294) (lf 96218677297294)) (node (lf 6510288969) (lf 131956428636256) (lf 6510288969) (lf 6510288969)) (node (lf 2023543) (lf 8707836058382994440206) (lf 2023543) (lf 2023543))) (node (node (lf 43431850270727) (lf 14228676692) (lf 43431850270727) (lf 43431850270727)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 1843297) (lf 85222083657748) (lf 1843297) (lf 1843297)) (node (lf 3440927) (lf 130855843250224) (lf 3440927) (lf 3440927))) (node (node (lf 819742003734659206) (lf 954862082686615568) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1477237858288345158) (lf 963865986225324078) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 125906229436549) (lf 7379517370382741323804) (lf 125906229436549) (lf 125906229436549)) (node (lf 1728595) (lf 1135017065582280776) (lf 1728595) (lf 1728595)) (node (lf 69826572574799) (lf 130855843618926) (lf 69826572574799) (lf 69826572574799)) (lf 94568939094032))) (node (node (node (lf 4764852231) (lf 918829992434565166) (lf 4764852231) (lf 4764852231)) (node (lf 92487031301390908245950482) (lf 954849988058923038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810643) (lf 1130494775330652172) (lf 1810643) (lf 1810643)) (node (lf 2056435) (lf 9076536757075279380502) (lf 2056435) (lf 2056435))) (node (node (lf 149534722342924) (lf 16912449603) (lf 149534722342924) (lf 149534722342924)) (node (lf 8389107741) (lf 9298122878036193493036) (lf 8389107741) (lf 8389107741)) (node (lf 106994141370981130044981282) (lf 747682760361295894) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1071971073677705284) (lf 3391789) (lf 3391789))) (node (node (lf 253979) (lf 954875276826345488) (lf 253979) (lf 253979)) (node (lf 128107668971721) (lf 8855355988668131672116) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282160193960349040712) (lf 138004682096688) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3228003)) (node (node (lf 1368229) (lf 963856087936253980) (lf 1368229) (lf 1368229)) (node (lf 102762974726248130400632852) (lf 8855392030659290234956) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407344877742) (lf 1071986464089030764) (lf 131407344877742) (lf 131407344877742)) (lf 548880))) (node (node (node (lf 13422870660) (lf 954870335466537012) (lf 13422870660) (lf 13422870660)) (node (lf 134702322573477) (lf 131951999451166) (lf 134702322573477) (lf 134702322573477)) (node (lf 8389402717) (lf 1130534357749841932) (lf 8389402717) (lf 8389402717)) (node (lf 2072817) (lf 114360215601188) (lf 2072817) (lf 2072817))) (node (node (lf 3557007381) (lf 10469212176) (lf 3557007381) (lf 3557007381)) (node (lf 1613893) (lf 7379517380278345973806) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 1071986467645800556) (lf 3391803) (lf 3391803))) (node (node (lf 10551816850382935736334) (lf 16107044880) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12249124504285601153036) (lf 1135006070600597556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059)) (lf 3375473)) (node (node (lf 59926672416811) (lf 123155772080156) (lf 59926672416811) (lf 59926672416811)) (node (lf 9003002018649834291348) (lf 1080980466318344270) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16175145169) (lf 1062926485121531916) (lf 16175145169) (lf 16175145169)) (lf 954852741669879836)))) (node (node (node (node (lf 1335431) (lf 1080950779504255006) (lf 1335431) (lf 1335431)) (node (lf 34637904994343) (lf 8855220868584682405918) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076798002144061571222) (lf 1080980467258097748) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 1071934784022183950) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95118293049477) (lf 131954482479182) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 819749695416352812) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510338127) (lf 972862741193359374) (lf 6510338127) (lf 6510338127)) (node (lf 3522833) (lf 9076861025044543668262) (lf 3522833) (lf 3522833))) (node (node (lf 3691241495) (lf 1135001672419213328) (lf 3691241495) (lf 3691241495)) (node (lf 98531217821735768159698950) (lf 1008901980485697582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443547813) (lf 137999849816102) (lf 16443547813) (lf 16443547813)) (lf 3457357)) (node (node (lf 1351717) (lf 783712102304301084) (lf 1351717) (lf 1351717)) (node (lf 12322848423038629232654) (lf 963870384271835190) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091597) (lf 1130533262130511942) (lf 139104396091597) (lf 139104396091597)) (lf 3539325))) (node (node (node (lf 1220741) (lf 918841537910636588) (lf 1220741) (lf 1220741)) (node (lf 1071952929991475342) (lf 7822320294045380313118) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709622493385) (lf 15033417824) (lf 123709622493385) (lf 123709622493385)) (node (lf 69826975031351) (lf 9002749779680795328532) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43433863667727) (lf 1135024766928781398) (lf 43433863667727) (lf 43433863667727)) (node (lf 1466539) (lf 954857684640317484) (lf 1466539) (lf 1466539)) (node (lf 193520556818524) (lf 891797948303196180) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178789) (lf 1071975465952673840) (lf 3178789) (lf 3178789))) (node (node (lf 963870386419851398) (lf 98964502642704) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13490512069) (lf 131953073193006) (lf 13490512069) (lf 13490512069)) (node (lf 15638257863) (lf 138001863180336) (lf 15638257863) (lf 15638257863)) (lf 3391835)) (node (node (lf 10847144912193109418018) (lf 100066027552796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16309199059) (lf 9298122893429356281928) (lf 16309199059) (lf 16309199059)) (node (lf 69826438324271) (lf 1044953871208480856) (lf 69826438324271) (lf 69826438324271)) (lf 98966985670672))) (node (node (node (lf 1171591) (lf 954870335063883822) (lf 1171591) (lf 1171591)) (node (lf 12282388627) (lf 10603839518) (lf 12282388627) (lf 12282388627)) (node (lf 1827027) (lf 882790748511567884) (lf 1827027) (lf 1827027)) (node (lf 14020088513050675347516) (lf 114359276011542) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1204243) (lf 1597566) (lf 1204243) (lf 1204243)) (node (lf 4228243487) (lf 9298167914032467279916) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 137998776074262) (lf 1876163) (lf 1876163)) (node (lf 3506479) (lf 972891882009591878) (lf 3506479) (lf 3506479))) (node (node (lf 1269899) (lf 112158642372624) (lf 1269899) (lf 1269899)) (node (lf 8560262142083443769540) (lf 1135006070466002996) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 138001863180344) (lf 132506789404873) (lf 132506789404873)) (lf 3211625)) (node (node (lf 15570616484) (lf 85770363322396) (lf 15570616484) (lf 15570616484)) (node (lf 121510599237781) (lf 8265105227498765598796) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913457) (lf 1108015258624950299) (lf 62129856913457) (lf 62129856913457)) (lf 138551552344080))) (node (node (node (lf 11476770955) (lf 109962102161480) (lf 11476770955) (lf 11476770955)) (node (lf 134152566751396) (lf 1134993975972691998) (lf 134152566751396) (lf 134152566751396)) (node (lf 6241820701) (lf 698139315632504846) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 9076689887159191650340) (lf 3187075) (lf 3187075))) (node (node (lf 29139004465157) (lf 819741997224149008) (lf 29139004465157) (lf 29139004465157)) (node (lf 97926681115943859833552900) (lf 7896026214343152943150) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 882795697320525860) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935))) (node (node (lf 10671546511) (lf 138546921832464) (lf 10671546511) (lf 10671546511)) (node (lf 112713566560397) (lf 109963377180726) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727060930667) (lf 1130522266879852612) (lf 68727060930667) (lf 68727060930667)) (lf 3195253)) (node (node (lf 59926403915789) (lf 10470015004) (lf 59926403915789) (lf 59926403915789)) (node (lf 65426915254295) (lf 1080981565829988430) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679219) (lf 1044949472155336716) (lf 7852679219) (lf 7852679219)) (lf 10469531676)))) (node (node (node (node (lf 1597579) (lf 10603749406) (lf 1597579) (lf 1597579)) (node (lf 61026184060943) (lf 7379508364282998194206) (lf 61026184060943) (lf 61026184060943)) (node (lf 1777753) (lf 8855446079352376918102) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 936857583674245134) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 774704907278172292) (lf 1597518) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 100617260679318) (lf 9297978762848117375020) (lf 100617260679318) (lf 100617260679318)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 3375389) (lf 972885277557686320) (lf 3375389) (lf 3375389))) (node (node (lf 84023517546408279781031942) (lf 95662746484752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1035937878814244998) (lf 95665967972398) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 138002669289510) (lf 7449944167) (lf 7449944167)) (lf 3457359)) (node (node (lf 10773348927598900822020) (lf 783712105525526556) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 123709085556937) (lf 131953610063926) (lf 123709085556937) (lf 123709085556937)) (node (lf 130307497500845) (lf 118761215164443) (lf 130307497500845) (lf 130307497500845)) (lf 3441023))) (node (node (node (lf 11074117765) (lf 1080971124496269356) (lf 11074117765) (lf 11074117765)) (node (lf 62125695672337) (lf 900806795349000222) (lf 62125695672337) (lf 62125695672337)) (node (lf 123159866671304) (lf 129752774959212) (lf 123159866671304) (lf 123159866671304)) (node (lf 135805928259798) (lf 114359141859348) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 96217938911367) (lf 15033172035) (lf 96217938911367) (lf 96217938911367)) (node (lf 2056363) (lf 11543363628) (lf 2056363) (lf 2056363)) (node (lf 15101321425) (lf 1130522263658627092) (lf 15101321425) (lf 15101321425)) (node (lf 3309861) (lf 1108015258624950320) (lf 3309861) (lf 3309861))) (node (node (lf 5973155861) (lf 1080963973643681808) (lf 5973155861) (lf 5973155861)) (node (lf 14564270279) (lf 1135002772065714222) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 16846028848) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 12282355879) (lf 7822338307344378200092) (lf 12282355879) (lf 12282355879)) (node (lf 8929188018558074372242) (lf 138551887888456) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 110620845065368920025317422) (lf 1130534362850115672) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 109964249595920))) (node (node (node (lf 10134610055) (lf 11678277678) (lf 10134610055) (lf 10134610055)) (node (lf 1482805) (lf 116558836432926) (lf 1482805) (lf 1482805)) (node (lf 1728715) (lf 138002669076492) (lf 1728715) (lf 1728715)) (node (lf 16980549869) (lf 7969876227838769135638) (lf 16980549869) (lf 16980549869))) (node (node (lf 12013707411) (lf 783712100156669968) (lf 12013707411) (lf 12013707411)) (node (lf 565315) (lf 138550008840236) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 138002669158422) (lf 1892547) (lf 1892547)) (node (lf 3309873) (lf 9076861042636729712710) (lf 3309873) (lf 3309873))) (node (node (lf 10478164998020038606868) (lf 138546787237904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 15772262603) (lf 117659824472116) (lf 15772262603) (lf 15772262603)) (node (lf 16175145189) (lf 138003205521464) (lf 16175145189) (lf 16175145189)) (lf 3342697)) (node (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 134705007206597) (lf 963882478899740748) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107241) (lf 8707529812508821061644) (lf 132507192107241) (lf 132507192107241)) (lf 774708756574732316))) (node (node (node (lf 7453250302387237781643) (lf 13423370312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 7895990184446622285868) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1130493675953225742) (lf 15101305045) (lf 15101305045)) (node (lf 3318163) (lf 1071971071530221604) (lf 3318163) (lf 3318163))) (node (node (lf 117110136283283) (lf 10603446288) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377247941) (lf 900815588220796974) (lf 125908377247941) (lf 125908377247941)) (node (lf 7315693605) (lf 114360216412196) (lf 7315693605) (lf 7315693605)) (lf 3293509)) (node (node (lf 1302685) (lf 7895918118056491204636) (lf 1302685) (lf 1302685)) (node (lf 130306960629957) (lf 112162400469046) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722466349) (lf 1130533261996294212) (lf 62129722466349) (lf 62129722466349)) (lf 3162487)) (node (node (lf 90673421238057828838834188) (lf 7527046288075924013086) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151126) (lf 1080987063388209230) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16443662515) (lf 936830095883141134) (lf 16443662515) (lf 16443662515)) (lf 107212853723164))))) (node (node (node (node (node (lf 1106053) (lf 900809546275553310) (lf 1106053) (lf 1106053)) (node (lf 130303739076749) (lf 9297933719155262193694) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 131949851967566) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007157) (lf 936839991487938574) (lf 2007157) (lf 2007157))) (node (node (lf 24740957921293) (lf 954875284275494988) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 8264952087519248678956) (lf 65424767508519) (lf 65424767508519)) (node (lf 14832803997) (lf 137998239203342) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 91263223595046) (lf 3482023) (lf 3482023))) (node (node (lf 810733704834072708) (lf 900814488306286608) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1630279) (lf 7822338317239982850094) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1130533259848810532) (lf 16443580645) (lf 16443580645)) (lf 3260743)) (node (node (lf 319523) (lf 7822194192156302082076) (lf 319523) (lf 319523)) (node (lf 8707800064226900869260) (lf 12214452278) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057873101) (lf 114362498113606) (lf 132507057873101) (lf 132507057873101)) (lf 3219847))) (node (node (node (lf 1409392645) (lf 107212987940894) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 9297969747952281223198) (lf 131403384971431) (lf 131403384971431)) (node (lf 5973401673) (lf 1080981566769725526) (lf 5973401673) (lf 5973401673)) (node (lf 1103514964915290292) (lf 1071971070053826574) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 918828892453707908) (lf 1080980471888609364) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3825655861) (lf 109962706092076) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1130485979774369812) (lf 15101321375) (lf 15101321375)) (node (lf 3522845) (lf 118761215164464) (lf 3522845) (lf 3522845))) (node (node (lf 118208171532423) (lf 95665967710224) (lf 118208171532423) (lf 118208171532423)) (node (lf 57729259987013) (lf 8855401021365870575662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1071947981182058534) (lf 7449927751) (lf 7449927751)) (lf 3391829)) (node (node (lf 15369412773) (lf 98966515908636) (lf 15369412773) (lf 15369412773)) (node (lf 131956429430988) (lf 7822338331533634011208) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298226494919463764140) (lf 138004280246376) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 107212852920336))) (node (node (node (lf 1105927) (lf 810743601377476654) (lf 1105927) (lf 1105927)) (node (lf 1369155862660481040) (lf 112160789856286) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 778315) (lf 738675560435449868) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 7305649325995941199894) (lf 1024123) (lf 1024123))) (node (node (lf 95668115988614) (lf 1135039058432458864) (lf 95668115988614) (lf 95668115988614)) (node (lf 8389107765) (lf 954857687458938924) (lf 8389107765) (lf 8389107765)) (node (lf 1843417) (lf 1130537656821645332) (lf 1843417) (lf 1843417)) (node (lf 3260711) (lf 972891881875374148) (lf 3260711) (lf 3260711))) (node (node (lf 153937533927444) (lf 963880277192015888) (lf 153937533927444) (lf 153937533927444)) (node (lf 128107668906181) (lf 7896107282434980642868) (lf 128107668906181) (lf 128107668906181)) (node (lf 1908841) (lf 129752774836272) (lf 1908841) (lf 1908841)) (lf 3539297)) (node (node (lf 100617059360903) (lf 9298077833243826683932) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995510293) (lf 13690847308) (lf 51132995510293) (lf 51132995510293)) (node (lf 1080995317913796782) (lf 1130534363923857512) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 116561319460880))) (node (node (node (lf 13356032135) (lf 107214061682734) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 9298122870339612098590) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9224371956932425629850) (lf 1062934733606715404) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14093884496544902529086) (lf 114360215535652) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1946329107) (lf 954848888546885648) (lf 1946329107) (lf 1946329107)) (node (lf 1630403) (lf 7896017207143898185774) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 1130534358420930582) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 1108004269548552280) (lf 3424567) (lf 3424567))) (node (node (lf 14832345229) (lf 14362001424) (lf 14832345229) (lf 14832345229)) (node (lf 42336231399437) (lf 1080962875072053300) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976939) (lf 138005084799032) (lf 7449976939) (lf 7449976939)) (lf 3211631)) (node (node (lf 8633859947400709554314) (lf 117658213859356) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 9003002018649834406036) (lf 138552156323916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175177961) (lf 936839991353720844) (lf 16175177961) (lf 16175177961)) (lf 900827138327379996)))) (node (node (node (node (lf 1597573) (lf 107212987547678) (lf 1597573) (lf 1597573)) (node (lf 1062944631225090188) (lf 783713201815928862) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804116066455) (lf 117661971955796) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329169461) (lf 114358739140622) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 95118293049483) (lf 1135019269370642508) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633159703) (lf 810742499382820908) (lf 65424633159703) (lf 65424633159703)) (node (lf 9298167940976408625308) (lf 1130512367651176462) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3293455) (lf 1062963872409681958) (lf 3293455) (lf 3293455))) (node (node (lf 954862087519248516) (lf 1008900880973791248) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 98530627489893313900199942) (lf 9298077843139431333934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676933) (lf 1130538757407031332) (lf 15906676933) (lf 15906676933)) (lf 3162443)) (node (node (lf 1368227) (lf 9297933718055750565916) (lf 1368227) (lf 1368227)) (node (lf 43435743043599) (lf 8855401025763917086774) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 1044943975603830854) (lf 130307900154029) (lf 130307900154029)) (lf 3441021))) (node (node (node (lf 4630683653) (lf 878300894926897196) (lf 4630683653) (lf 4630683653)) (node (lf 130853629149350) (lf 8264961087021922041886) (lf 130853629149350) (lf 130853629149350)) (node (lf 12691792317210438565960) (lf 9298240000213807661152) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 69826975260759) (lf 8781623034677966864398) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 25840603766799) (lf 1135023667417153620) (lf 25840603766799) (lf 25840603766799)) (node (lf 516139) (lf 112161729380396) (lf 516139) (lf 516139)) (node (lf 1585320401457348696) (lf 137998641790996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473695) (lf 134154378182704) (lf 3473695) (lf 3473695))) (node (node (lf 963857191810515078) (lf 1080962874132037648) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1477237858288345156) (lf 8855446057362144362542) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 6912794663) (lf 10402332720) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 8412526040113556504708) (lf 7527091322972686172188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5839167571) (lf 109959619133512) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574767) (lf 138004682899566) (lf 69826572574767) (lf 69826572574767)) (lf 107213926793232))) (node (node (node (lf 2617434119) (lf 918841538044854318) (lf 2617434119) (lf 2617434119)) (node (lf 12282405043) (lf 963857187447881758) (lf 12282405043) (lf 12282405043)) (node (lf 1810635) (lf 85221546786828) (lf 1810635) (lf 1810635)) (node (lf 2056427) (lf 747680004737122326) (lf 2056427) (lf 2056427))) (node (node (lf 1225005488064806924) (lf 16913031292) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 4228309039) (lf 963864886713696300) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130494776001740822) (lf 1892581) (lf 1892581)) (node (lf 3457325) (lf 9076770969544670511172) (lf 3457325) (lf 3457325))) (node (node (lf 1286299) (lf 1080976068271767568) (lf 1286299) (lf 1286299)) (node (lf 14564335817) (lf 112162266251316) (lf 14564335817) (lf 14564335817)) (node (lf 1621353597059760200) (lf 134150821412912) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260771)) (node (node (lf 15637733541) (lf 1080949679992717340) (lf 15637733541) (lf 15637733541)) (node (lf 119311307530437) (lf 116561923440716) (lf 119311307530437) (lf 119311307530437)) (node (lf 1974385) (lf 1130534364192292972) (lf 1974385) (lf 1974385)) (lf 1597456))) (node (node (node (lf 1138699) (lf 12080930868) (lf 1138699) (lf 1138699)) (node (lf 134702322573461) (lf 1080950780444147742) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321693) (lf 1098963530625744908) (lf 6510321693) (lf 6510321693)) (node (lf 2072801) (lf 936856485638996004) (lf 2072801) (lf 2072801))) (node (node (lf 5704491029) (lf 1134992876326060048) (lf 5704491029) (lf 5704491029)) (node (lf 97926681115943860034904130) (lf 7527091332868290822190) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876069) (lf 90170355744804) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 1108015264664830060) (lf 3440955) (lf 3440955))) (node (node (lf 10551960965571011592206) (lf 131949851967504) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 130306155323595) (lf 7527172402059630149686) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943819) (lf 114362363895876) (lf 16040943819) (lf 16040943819)) (lf 3408241)) (node (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 14227767374) (lf 1761367) (lf 1761367)) (node (lf 1085498367919587536) (lf 1062926485121597452) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 1080953531236483100)))) (node (node (node (node (lf 1597575) (lf 1080971123556745246) (lf 1597575) (lf 1597575)) (node (lf 26941189316623) (lf 95668115193886) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076770979996205891734) (lf 138552693194836) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 936856484162600974) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 112710479093893) (lf 639011) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617327796375) (lf 7822239236948668891180) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523620447) (lf 1130522263255973902) (lf 8523620447) (lf 8523620447)) (node (lf 3277079) (lf 118753161838640) (lf 3277079) (lf 3277079))) (node (node (lf 5838725143) (lf 94566456066064) (lf 5838725143) (lf 5838725143)) (node (lf 127008023060679) (lf 1080959575597367342) (lf 127008023060679) (lf 127008023060679)) (node (lf 15369543845) (lf 1130511269750145062) (lf 15369543845) (lf 15369543845)) (lf 3490125)) (node (node (lf 10773132750418740527108) (lf 7822203199355556839452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12322920480632667160590) (lf 8855446061760190873654) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057627309) (lf 1130534361642156102) (lf 132507057627309) (lf 132507057627309)) (lf 3359103))) (node (node (node (lf 1351813) (lf 94568939372588) (lf 1351813) (lf 1351813)) (node (lf 26941189365777) (lf 8855337962174994251806) (lf 26941189365777) (lf 26941189365777)) (node (lf 1008925627905638600) (lf 138554572243056) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 13798700558169410289718) (lf 114359141793812) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 81604190059559036492267526) (lf 1080987066810892384) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1466523) (lf 963864884029276204) (lf 1466523) (lf 1466523)) (node (lf 193520556818520) (lf 1130512368053829652) (lf 193520556818520) (lf 193520556818520)) (node (lf 3195173) (lf 1098997064119550000) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 918834384642424848) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 128107132035271) (lf 1080959576537169966) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257831) (lf 108862053597232) (lf 15638257831) (lf 15638257831)) (lf 3440987)) (node (node (lf 10847144907794593103878) (lf 9297978754052024352796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14295916691) (lf 963880279876485192) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291535) (lf 1130531064315183192) (lf 69826438291535) (lf 69826438291535)) (lf 107214463729680))) (node (node (node (lf 1237127) (lf 1008901984982138926) (lf 1237127) (lf 1237127)) (node (lf 16308953267) (lf 1134993975838097438) (lf 16308953267) (lf 16308953267)) (node (lf 1827019) (lf 891797947766325260) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675216444) (lf 972859988790083606) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1543675923) (lf 138549404876924) (lf 1543675923) (lf 1543675923)) (node (lf 8523341871) (lf 1008900882987483180) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 1130511268676403222) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 1062963874557165638) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 116553870327824) (lf 1286173) (lf 1286173)) (node (lf 1663051) (lf 98964502855732) (lf 1663051) (lf 1663051)) (node (lf 16175145191) (lf 138001997414456) (lf 16175145191) (lf 16175145191)) (lf 3228009)) (node (node (lf 1400875) (lf 7896161312436369653788) (lf 1400875) (lf 1400875)) (node (lf 134704738771141) (lf 8855401037858544992332) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129722695729) (lf 1108015258960576620) (lf 62129722695729) (lf 62129722695729)) (lf 13087260688))) (node (node (node (lf 13624254603) (lf 109964249645128) (lf 13624254603) (lf 13624254603)) (node (lf 134152566751380) (lf 7527055302971760164908) (lf 134152566751380) (lf 134152566751380)) (node (lf 8389369933) (lf 698140415144149006) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 972891879727890468) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 900806791724777488) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111747322053) (lf 100067235512366) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258149) (lf 1130511269615927332) (lf 7047258149) (lf 7047258149)) (node (lf 3547567) (lf 9076870070726705397868) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 6641539521041959993372) (lf 14966579351) (lf 14966579351)) (node (lf 130305886871693) (lf 9298059833138968330294) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792478765) (lf 1044942876092203076) (lf 68726792478765) (lf 68726792478765)) (lf 3277173)) (node (node (lf 90671650296583557193433100) (lf 1134992876461064220) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 65426781003847) (lf 14362001486) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986896947) (lf 1062963870664851468) (lf 7986896947) (lf 7986896947)) (lf 13087506460)))) (node (node (node (node (lf 1335443) (lf 13087522846) (lf 1335443) (lf 1335443)) (node (lf 61026049777679) (lf 7527082316872943042590) (lf 61026049777679) (lf 61026049777679)) (node (lf 53332287348821) (lf 123159664394326) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 7969885230639977381902) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 918820095354028164) (lf 138546787237955) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 135252212596902) (lf 819749698637578284) (lf 135252212596902) (lf 135252212596902)) (node (lf 6376054815) (lf 1071941932995690510) (lf 6376054815) (lf 6376054815)) (node (lf 3391773) (lf 1071964470836232240) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488019) (lf 954858784151683088) (lf 100615985488019) (lf 100615985488019)) (node (lf 8486466154191170060422) (lf 116559910174766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 1130522264866586662) (lf 7986815079) (lf 7986815079)) (lf 3539279)) (node (node (lf 12148121765) (lf 6715425576528734748700) (lf 12148121765) (lf 12148121765)) (node (lf 132505178579145) (lf 1080963974583681078) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104127393965) (lf 118761215713368) (lf 139104127393965) (lf 139104127393965)) (lf 3473791))) (node (node (node (lf 13221601413) (lf 11544059948) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227842879504) (lf 918821190637289502) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 778333) (lf 698136016963354636) (lf 778333) (lf 778333)) (node (lf 135805928259766) (lf 9002893894868871446548) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 783713206178758790) (lf 15033983072) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 2056347) (lf 1135001672419491884) (lf 2056347) (lf 2056347)) (node (lf 1843423) (lf 1130531059751780372) (lf 1843423) (lf 1843423)) (node (lf 3326245) (lf 1108016358136594480) (lf 3326245) (lf 3326245))) (node (node (lf 153935386165268) (lf 12214255632) (lf 153935386165268) (lf 153935386165268)) (node (lf 15638012103) (lf 7379517383576880857140) (lf 15638012103) (lf 15638012103)) (node (lf 16577781959) (lf 118757658394672) (lf 16577781959) (lf 16577781959)) (lf 3440993)) (node (node (lf 11745419399) (lf 7896125283639350624284) (lf 11745419399) (lf 11745419399)) (node (lf 1744981) (lf 13422805064) (lf 1744981) (lf 1744981)) (node (lf 132507192090799) (lf 1130537661385048152) (lf 132507192090799) (lf 132507192090799)) (lf 112163272884240))) (node (node (node (lf 11208351879) (lf 13087653934) (lf 11208351879) (lf 11208351879)) (node (lf 31339638464533) (lf 954849990877544478) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056403) (lf 972862741059141644) (lf 2056403) (lf 2056403)) (node (lf 16980549853) (lf 972891878788366358) (lf 16980549853) (lf 16980549853))) (node (node (lf 14161191059) (lf 810733698323546128) (lf 14161191059) (lf 14161191059)) (node (lf 581699) (lf 11543756844) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 972862741730230294) (lf 1892515) (lf 1892515)) (node (lf 3277107) (lf 1044953874765250648) (lf 3277107) (lf 3277107))) (node (node (lf 10478164998020038606860) (lf 8456355856) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 13758980235) (lf 963869284760207412) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 138004279394360) (lf 15638241481) (lf 15638241481)) (lf 3178861)) (node (node (lf 11611234443) (lf 9298113862040845713436) (lf 11611234443) (lf 11611234443)) (node (lf 134705007206549) (lf 123158993305676) (lf 134705007206549) (lf 134705007206549)) (node (lf 16175194349) (lf 936831195260567564) (lf 16175194349) (lf 16175194349)) (lf 878296495806578716))) (node (node (node (lf 1155085) (lf 1135017070347386952) (lf 1155085) (lf 1155085)) (node (lf 31339772796967) (lf 95669054717996) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101305037) (lf 747682759824424974) (lf 15101305037) (lf 15101305037)) (node (lf 3326211) (lf 1098992669294493732) (lf 3326211) (lf 3326211))) (node (node (lf 99516339626117) (lf 86869874556944) (lf 99516339626117) (lf 99516339626117)) (node (lf 117111747289221) (lf 7822320302841473335342) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564549) (lf 138002669273124) (lf 7852564549) (lf 7852564549)) (lf 3342661)) (node (node (lf 1843359) (lf 86871887822876) (lf 1843359) (lf 1843359)) (node (lf 121509793800333) (lf 9298077847537477845046) (lf 121509793800333) (lf 121509793800333)) (node (lf 68726792429613) (lf 1071964473856475204) (lf 68726792429613) (lf 68726792429613)) (lf 3252619)) (node (node (lf 90673421238059478307602444) (lf 774706002561171486) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311441748119) (lf 15033172046) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880275) (lf 936831195394785294) (lf 16577880275) (lf 16577880275)) (lf 774708756708950046))))))
set_option maxRecDepth 524288 in
private def p28210 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fc73f46fd8f0e1d2c266467d8cfa1bf27f9c52d1fe50cce1998562a0eb1b24836507387de09f4099506985ca41a2820d0410b4141c62fc865d0c4141be0f282c0a0d3010c834506d830e14bc0dc506b877e0f641798e6ea0d30d1c181506782ea380a832c5e11cf9418e10b81b6a0c3084c064505f8e1241540db505d82c600ec7e1505b85be14ac1f88312a0b3151c0ea501d830e40723aec75d0d95415e263843aa0ab1ce436450538a723cc4828c4e10b89413e278854ea09b14e432284e10b99412e20183ff08cd41262a78fd50ea5411e10c81b6a08b1974821c5a320831384310503f85ba13fc1e182f28833256c4b685ad12e5105e20b8455083140f60338f72a0770ecc20a5039878a0bca81bc51307ae3f623a4c2e50e9140d601d81631ff9408e14790228ebb1bd43ae854aa06714ac1fc831282ef05dc80a50318a7e016c18f46438066190a7e3c1851f8d40be310825309a5408e0c39022a05b061c14381b91fc21542815c187042e06dc05b86c520531dfc3465027880e0c7a812c007025d408e291804f03710c6617383188d2f1da434b462b80c20c7209ac1a5020a09ea098c135002604c2312c0db020d134e31584d30c494086323847701163ee42c081fb0f231e44367c7730d9d407e290854ea03b1b0438081b701663fba80dc073013940662fc8622a02f17e42898622a02b036c0974f13844619247895013811627020cdc185005207d40cd50118bf23cc2807c0db021938967078e250bae388a806c10304ed402e03980be8c8701cc05046418c82136c32150099d563ab42e88ea8a00f063c0e5c54103951bce15986f70de540161dd84a90821400e149879d8f3a1b9e3c186e6a003082c10881df013d3ffe31f863d0536104a7fec073013d3fee0aa814f013d3fe61da86049fef01cc0604ff58322077c0114ff3850e06e27f8c01509d93fbe2978fed85be0c427f5c2df00a60c4a3bbc7690eed3fa612782c09fcf063c29e84ec9fcb1dfc36d4fe38a9a06dc7f0c5cb0ea53f7e3c286d69f0b004c7c24fdd83ba08b27edcd6704be331a394c7830e513f66172834900720c0a2ffc4ed0c9a17fc233478b8f161a0e341873d09653f5e16e82f09fab1e143804fd3830a066a32ac6470ca93f4602b806c9f9f07540df806c9f9b08b42e34fcb8a62158a7e4c64d0bf6119a7e3c25f09ee00b40ce4fc589ea0cac2a7407983ba01e405f4fc381b604221b5c35908d60daa051c0a30012029a7e0c48305ee0e127dfc14d05a204540b84fbd829a0b5405a81729f77186430984ec9f730b2c2c08658821f0774118410b8216002c0874679800a19e433b4fb78ade0d8a7d7c0651f5d3ed625a866b1f673c1c39d4fb18e7e1a6e3c1869a9f5f0b9c207853f06413eb62ea851d0aa13eae27b819a87bb0f6c21c43d387a60f742334fa980f2089405f4fa782ea3e960978f8580320302001c00300023e127d1c25705813e86127829e9f3f05d405f8019025d3e763c2875282d3053c0b44f9b81b604ca7ccc2e5031a01140114f978766119a3bccf950a9d19f633e8778993f328464f84669f2b1adc3aa4f938e721bf27c8c175025a006405f46b78f0e1ada7c7c17501893e3619b8f8b8a6a3e027c4c0dd05811e7e06d804104e2043235fc1750f3d1a0634086be9f0f055403e4f8589ea153c7a582f28e631da43984f5180f60302354cf510d513afe28e851f1d7d3e0e173831a9f030b9c18e4f7385ce3dca7bfc1a100453dae7b586a89efb16a41184f7b872a3de634386ae8d171a2c3544f778a221692329c6470ca51e7e060801902591c763cf871c9eeb15a42e14f738a860c727b8c18f03953dbe070812c9edb036c09647198e323dae3cc873a9ed3040407d80229ecf120c1f24f6585ce0c827b1cf5309693d86173854306413d7e0c7854303953d761d983ea9eb71e6438c47638efe1d8a7acc7870df51cae3cc872a9eaf1a7c39e46878d0e1c72366c78d0d991a2e3458f558e7612d27a9cf0f0e793d463cc87888e5f1d1439746858d0a1cb27a7c6fd0e721af27a6c4890715176e2b985da9e971bec3c387549e9305440aa80c08edb1db42ec4f478dca1e0c3c74f458a72170a3cbc7970f321b827a1c1dd045d3d0629985629e7f07742ce81a304153cf6283862309b6158a79dc4cf0c7d3ce626d84e10b853cde26784d10b853cd634487929e6701fc2b98f2a9e6314e431f476d8f2e1e643b647718d0e1dc278ec2c91e393cbe32484a10b5a1992152c2a5056a08d2796c19103260b02795c1dd04193ca6325859f0cc53c563238f149e4f1a1c34980ce8d3f1e3434f4f25833e0822371c78d0dc53c8e17482eb08cd1eee3de87bb00453c861d783fc9e3f039430383e69e3b11ec2bd86589e3707741604f19829611ec0ae4f17928a02d447b4f1588f6195a3a4c5130605172e3c286c08b93172426c85ca818f02c478540c5818a004406346758cea1d242664f139e2619aa3cfc7730f3d3c4e3cf86d38ee61b4a368c7990da13c461d983e69e1f1e343c54f0b8c923c2a786c7990d513c2e251814d0b5a0b6433581731e131e84358c7450d613c1e3cc87969e0b01fc1064f03855e07ea780c49509322952344c6890d493bfe0a5808702be3bf6067869f0f1a1a426fbcdf71bd2174c6fc4efb892a12d225cc35d070512de25c843f096d) (q (ReplayFast.packedGroup 6 0x413c7378e7f09de173c73d82e507c2411482e8ff50411029e7338e3320ce02e4738852105be407c3aa87530eae1e1c3c2877f0df61c0436d831306220fbc0bb8e810a8239e42639067006a10e41df83d91f4a39bc01582ef1bc60d940b180a71ffa07a47018247016609020bbc0b91ce2148416f9067203e1d4c3c2870106260fbc3aa87870df640cc72480db006a01640c78cff19fa05dc263843907aa0f641e88fa51e46119c737802b004601dc6f1509f84ba0432179ce6d027a39dc84d84c705e5426e05c84f309ea39fc81b8e6e85e702e4738852105be407c3aa87530f0e1e1437d870106260fbc21c843b077e0d24737802f05e51b2e37a86caa0e7061c16f86c10e0206e48398312a12f016405c83290a420b7c189905b07de3a0414d8132a12b00d47e85067817213bc27a9066a12301540364fe38012030a7f0c5390c791cb60c382190baa3f8a1e3cfe10a990f060178fc51e9640e2178c02f05be1d543a987870f0a1bec38082f105e60c4c18883c70782126c1ac84490e5a0ff2846cff321173f842a74fa780ae3e9a83bc40720ad1c9e3c68726a0730b7427a9038a08f0b7c823507185ba0bca835c187037141a60c385232119417e0c386e9043e417a0e5c063031e0a6c0e550658a1a41c2831c163020d411e1f983128e6f061c823472d8e5a1e0c39b4fb58a4641527b0c07708cd1a0e34187269cfb13cc80f4e798172173c2eb85d51cf63dd473e476b80ce3d8218ecf4b203d06ee2eb854c817339e405c853505ce06ec191831c8ea31b2c26686f50ea10cee032833a8ecf14d4173876a8e970b9c032840f063d16f62de84cd0ece1e1c3a5431d80b60c723b5c3230639159624b8fb4817339c405c80591cca14bc02a8e0300ae392402382df1cf239b41f686cb0dea1c2c3b58e770aca14c42998e7d1d020e441fc83148ed702e402b813b1c91159605c80571c9239b47338e790aca39bc1e790968acb02e402c8e6500ae39247368e710a5e0154701804705be39e41f686cb0dea1c2c2b28e8107f20c541c88e7d0ed6157479b476b83760c8c73c87618bc2158a2b2c0b9008e39c402b8e4900b239941f686cb0dea1dac02a8e03042e14bc73c85650a0a157473d90a30722159c2e985bc8acb02e40238e7100ae392402c8e6507da1b2c37a876b0d861e1c3a580551c06085c2978187002a005c16f81bb064639e42b185650be217e473f84ff099a17842f390628acb173c276856521164192375c7870ec11b5e27f83c90c211b160f984fb06d2409a346c187212102e605c8e70879f142437540b9a0d239942978053030e0b7c0dd83231cf2399c83590a109aa135c28485051cde39ec84f8e03042e426c0db86c30d821b143c387850efe1bec36b868d212a41dc1e78e3301b600d4011806f01720e44851cf371cf90f3e2848e6f09de0f3c01782f4a0ef0da483b477b8d96184437a877a825f05d409750a1a0d23994733852f00a6061c0dd83231cf2427c7018217036e1b0436287850efe1b5c346909b212a158c2988e7d072202e40389076a13f41ac0dd832300da0024842509d855238ca84dc0cb20ed42562e781bb064639e42f382431cf607cc83bd08f1bc541d601c806ca0d706ec19182a91cda425c724506983a239e2375c3d920d10dfe3cc86eb056506ee0dd805b06fd0cce29a833286ff06ec1bf8e78a0cf41dc7ec8e6ea0c739f42b38e7aa0ab061c831501d8bf218f21e7c5090a0e0f3c737437f9ce239b402b8e4920ea0164732852f00aa380c02b8e491cda0b7c02380070026004467f8cfd06a604e47198949210240747338e810f0a032c37c8de306fe058c7378109013e0efc83b836505dd19de1f986769f4b41dc83546e98a4e0e447f6467785be14bc82a83ed850a41b20ddce7907da06ea154c03500d906ee33b8e791ce239b484d8e4905be07447328e67030e014c29781bb00da0d4c7d282a906261c2439c86c920da06dc13e821720ce3db2154c3ef1cca014c06d813304fa41b436087850dd2405473381751c06032c6f181630c4a09741544fa59cda425473b41bb8a5e014c0c38009001600cc6f180cb1c0605d405f812d1f4a084c13e81bb0e11426e02882df03a23994297828520da1b2c37a870b06260fcc73b8353213301b401a9097827238ca33bce790cee0fb61738535067e0c721f4c3e9089a0fb2844c0532111425609e8e32a0eb04ec73b46778cee39e2181c2e5060519de7388e6d03a2399473380530a5e25241a9806b1cee04ec09e8e491c66036c3e587cf004642546f186771c0605d47d28f6d20ea1c2284ace671cca01cc03a8e03042e08b44915055a0fe0c4a0ddd0550375424e22e8457082119de2978053030e0b7c10b8071036e40ac36186cb02d61e1c37a86770e160c4c1f79015025e38cc06a8027000942460db82451fbf3f7c360508f806601b2846c285037141f6172803f20f9422e1c885bca0ef0f641ed90771cdd422682d907f1fe7061c7f9508785e20da473d50278ace161219dc53505ce0cec813508582ea0302841c4dd09be008a7d2c2df06260fbc7d2508185be0a3c819906d20ff4154384507d87020c02199c509066541d639c827d20e912ee10980c2879f0f2473f437f85ca14241a3803f06020c0c1bf8375079e119c20084bb087541ee0b1803b013d41e60bc80c0a0ef) (ReplayFast.packedGroup 6 0x37ec19283c503de3eaa7afcef31ebe3c7476e8ff91f7a3edc77a4fff878a41c27dbc0571f6e01b27dece8500ae148419484f71ffe3b0c2a787551eb21adc7e38e4501b601b41c68fbd1da53ffe75e8025007200d40198ed31c8a37ec1e281ef1fdd3fe678e8edd1ebe3bcc0e98ef51ff2073474a4ff9806e0ca402b80531ff2391406d806d07a23ef427a8ed29ff300dc290805707823b4c0368fbd868a3bba78ecf5f00ae3bcc75e8f1d004a00e401b803500663b4c7428e451bf60f140f78fbd03de3fbc7c58ef49fdf0cac7d54fbd86463eaa78ecf1d1ebd3ee62ea8ef69f6f0d4477747618a621d827dac03700d93eae2818fd31e9e41c247bc947022e23da7afcef31ebe398a7d4d07520d2015c7314ef78d4a3bda7d2cedd1f3f016c7c54f9d869e3bba7c8c6b703393c7602b8f1d00d93d7e09d8ec29e533be41ed810c9c97013c1428e4a9e3b0ce4777438d806241c40ce83bf213d0e1e1c3844f071912ee2e584bb036d3c562cb85ee99f314f47b845538aa60fcc67c4eff80a2411a741c4b30de21cf2740c42512cd391e0f284ec8997132c72345499e96152273fc425184539de1f1810c9ceb12b40c14e718a1e0c12737c057202939b629d8f649ccf013c8344e6582c6042a726c4f50a9d392e27a81b89c9303f40714e3389e6153a701c4ff20e11dce03887729bc700e4284830099ff1c2408b831499fb00e402d806c99f30fe474145539c960fc472645518a664072265c3f307ea39d206bc55309961542013c0d7004e01c433c474987c21d2218fc05b063d1e661af8f868f1b33e467d84668f0f0a141438e4c800b0014364478580963ed23c1c4f50a991b6e36d8781a0fe1d2a3bfc5f91fc114d6026852f042e14d436d477d89e6154a385cf371f951b2e79c8fe08a6b1c2c36581b6863f14d418f47758a823ffa3b9c04b20551da6291902c8eb70b2477f470180761c02396c5230e5906ee27881ba8e9f148c846474d8a4e417a33bc0530ced1d1616590208e8701747c8473980ba3e7a35fc05d0d7d1b162e986c48e6b014c840473385be40ca1f6c05307d906160c28faa8e47191c7dc415d829605720b6c14d02d905ce0a681728cb7191c32d4199830a06620cbc185032d06760c2819c82bf052c0af4161829605820acc14b02b1056e0a5815a85df0b7417742f585ba0bd20b8c14d02e105be0a6816e8367061c0d9431385be0c4a0dbc187036d06d60c381b48ccf192433346698c9219a2332c6490cc91c863238f1c8caf191c32b430f85be0c3a18ac2df0629196632386588cd7192433546f786561d6a359c6f70d651a9e37b86a68d2b1bdc34a47178e8a1d0a37ac7450e2d19fe37a867e800b1ce400247098e721c22347c7390d1d1c563b987148e1b1dcc38646938ee61a4a372c7830dc91bc63c686f08cf71e3433d47138f1a1c4a224c79908911bbe3b486ee849b1da412647118ed21e021adc77f06b50ec63c283b08ddb1e1437644cd8e9e1332387c74d0999112639984488de31cd422443b18e420ec2377c72307610d6e388835a8ddb1c3c1ad42b38de20aca36fc6ef056519ee37682b2849b1b7c12640058cf6001233fc67f00091d5e32e850d20851ba602686e88e97014c836462b85ce18aa37dc64d1ff1066e27e819a8db7014c7f746c185d23eda331c4a31f79181602f8fa881c7054c07145718c9a18120f3c19103cd0d8e1748362835f06340d7430585ca0c12206c64f0ae10c7e173831e84b7064c12d43bd85d60ef20bdc15102f50f7e325866286430b3478a430185ca0c0218dc53f0e95019e0338f5e8623122479440a7856a0a7a03ec07d1ce2029c0298e65009a380c188805706361afc09481bd01890c6e03e8e71014e01347018fa706210c3629082df20920c3205cc33d20ed01f61888057063639b481e833d1cee04f4719803501723ebc740851f0a860b9c190840d08160fbc06d818f00460cd473784f50646153c3aa87530eae1e1c3c2877f0df61dd43be86db0d8218dc13e82a71ebe0f7c35f8de303c6084c7338cfd1c0608c403e80cb06c209142e785c287bf0c4467e8cff20ba01dc1df84670c220f7c73f46c186220c6c2a182e700ae0c84206840b1f5e3a04736903d067a39dc09e8e3301b6063c01a802301720cd473784f505ba0c8c67e8cff0be217cc73f86c108ce0d8403b84ed1bc6143401590868d8305941ef8fc2880b17cc308431b81720c6c19a8e6f067a39dc73285231f8a1d4c3c286c11cda02e419a8e6f09ea0c8c291818706223ebc7408287211a06d402582131f1e380a18dc2e70622015c18d84071cee39b41888057027a42721e0c32b078106e62918187211606e2188ce490622016473681391c660aa47368e49027639dc191833d080a01447384e7d866a3e0273dc32b20710c467248e65009e0c441918e6d1cca013c053805b21310c462028e770622392273cc05b1f011d6e01790388e03058c083801901391a9629d8f80880b02e405383d51d02147c19e909b00b639b48468f731cc90f5619e82e7080a40c21e8c52120e63e7480f4311827639b2179c50f20f9029e05381b120b202e2053c0b91ce2399402c80a706460c9c83a8e6e82ef1a9415987450de1029e73282f31c6601647388e6d014e39dc09d8e4901b6425c38487390eb6036c01a80b90a423f1473e901f0aa2))) (q (q (ReplayFast.packedGroup 6 0x2243d6447182aa0544297805308e1052615d820d21fe348c63385a902aa054417282e71af6364c015852f00a6052468281ef0a063f4c24d86b4829305240e98dc28937172c238d05520c1052669182e71b26014c29782e51af600ac61e82bb0292053c19384f522023e4c38490711fae3fb4189847106ce0ebc24d86f10e360e640548217045a1f8c046882aa203014c297815502a21b243c29061836e418464d50ff88ca054c2298155031e008c172838b2202319c87f81cd1a0943fe0a781ef21fd4406229846505ca0e2c17390f903e213f441a910118aa315c01881d118c6175c290832722073d7c0c2510185ca0da46b7910103a235da880c1f10bae179441e50f9829e43e40f990ff906a43f63ef90fb81121eba87cc1cd188d43ce6338c6b21e643de6358c6709e20aec1068c4f02a60554625822f043220a40f88c47031a3e640118c5505ce315c02983270e5920a60a98155105620a401150f38a3a13c42e7815302aa063c01182e505ce315462b83270a9a1d4c7ea90f2a1eb07c462350f385ce315c19386e91e9230fa878c11702dd1646046815e8b0f161c2c884ec9f8b11ac046815f1f8a4362877c50f0a1a0f8a876c64f0ade119a875c191031e08b2874c46f2041439e0908127004516561cf859509120ecc21982f70aaa0f8c25c8fbaa1cb125c324814b08de1bc2871c41708360ecc21e50e1876610cc1f250df84e242da86ec1e30461436e17282e90705436623590a0a1af185430d84ec9e2707640598f12a1ab136c26786269e2708dc16b85bb1e25434e23790bea1a311bc85f8f570965433e24a90cd88de42fc865cf57096943260588173218f3dac25b50c5896e033c34ac6950e8d15562aa831706a9430e04b8168a18305cc0ffcf6b096507e60ff82ad03f142fe164808702bd42f61d48386a17706f411950b983860a8a1e6c3af08420f3285bc515035d1c8e235878b0e4542d62ca8382a16706f415150b1814e08ba7f1c1d71fc51d160ec82370e8942be1dd80e28f1f092416047298e521e3a852c2d9094a19aa82fc0e520bd058616481610c1e1a9c3ca90a4a15b0374086505189b64142855c4770cb13df60548f7c8dab088c35886d4a153145428883dea14f076411c81faa14b160423b865aa14711dc39150a186b20db284fc4730cad1ca639483cca0fb071c14e50458b261624276476f894241f2397c2c70c1e195a1fec72f07f91db63b685d9088e41143b7509d833e0944139509b89460b6483e5099833e09ca84bc5370ac542362d7866aa117093c13b508788ae0e22842c62d02220a8a840c1c305391e763ce86689e8f0b1c7a38656a0ff3c1c335507d8b5a19aa83bc2cd08f615cc32c5073833e41a4836c65d041541a60cf8274a0cf0ecc209505f8c0e09da82cc3590731412602f8022a08f16bc3b6c76d0cd54116389836ca0873de41cc503985b219a4819cf0902e540c625083590e3940b62dd866aa05718d4611502181da05727a3cf4704d11c76335871d0731405615a820a9ff318d43344161858611c404680f702c13f8e0d8822e8d331a6409f4fc58e2a1a8a397c72f0f4139e629f8e788deb1bd43c94fbd86c6119a34cc69f0d313ee6088862d05413ea60de822c9f4b01947c14f9d8d261aba7b9c50309750c7e19f831e9e9f00c46eb8f4f207d3ca629781b69df33fa4313412f80ba04ba77bc0610d49380e1e48e029deb148c7e24ef384be065a74ac5171d290e36281838c9dbb0b04769c5fd04b53b0e27b84ba808b145c02283048d8301dc36044d189c213443134ebd89ee14742ea8f5f09753a5602283029d0b0174842474980861d2239bc5290e6d39960b1901a9cc70fbc7b24dd784c2375a722c5070ac538c60328f8a9bf7140c7eb4dd78a0206726eac35d0819152612782a0837306e476143d19fc601b219dc5491fad06e67798f731d2a06e477a8353067614bc7d2433b87a20cea25dc02903de3f4a1e8cef309763a14280850307a112ee0dc81d31de90cee0dc8ef51ee63a5419d8e6305e21b0c35b84bb03a63a1225dc1b91dea3bcc25d8ed3206e0f3c77c8e4504c6375225dcebd1de600c4777819d1fa6391412e826103de3be46fd83db1cc90cee0dc8ef51d7a3dcc74a8ef306763b7402984bb1c62415436186b71bae3b4c0e98e851dde00c4722819d006a036c12e82611e513bbe017825f0339375e0dc8ef51de640dc1e78ef91c8a074c1318e851bab00b40ce44bb83723bd4779833b1dba0d4c7b98e9500a6015c75e806d0012009401b80331d0a37ec0f78fd309761ad2178c04f050a41aa0dccebd1ee63a54779852303723b7402d833d1f7237542a587530b960bc402790771cc5375677984f509e60f4676990371df10bc629181b704323bda0dccf731d2a148c779805303723b4c81b83491df213cc7778fa90b961d4c2a585cf09860ea20dccf731d2a014c2918ef3083a37546eb84f5064e407c0dc82851cc60bc402b83d101b639127b9cef31f3a07347428f7304be39147c8c05905513dce0e88ef51ee601640364f73807200dc7698e8509ea01647db8f911ee63b727dbc031064e06747ca901e9f233bcc191833d06923b74769901f00623e443aa4f5f8d6e1d542a64f1d8062140c7ff825f0dfe1a040ce4ef39de63af478e8edd1ff23a147af8025007200d40198ed31c8a) (ReplayFast.packedGroup 6 0x5221a1c51f0a9d0cde69d88291a7d05261bc8300826f34ec627815502a60e9409b802305ca34cc1738d370bd2032415d834d1a7e0c940e9820902a6053c0aa83510fce20c404387ba826f0e942f480c9026e34fc1a681371a7e0aec0c6820909ca0e940648505189e11942298149070a179c2d24149831a33bc0a782b7079e0d1c656830307ae353c13c82650fca20b404387b4826f313c0c68cef00520aec10484e5074a17a40648505029215842d283651a760c8c0c68cef06860cdc6998d370a0604dc37c8fd6829314140a44137831e3444029852f02a605442e58fd51dfe0c4c66883ef026e09f43a545e982a6055484143a5807234cc01280c90a0a0aec1d28d3f0bd217742b48037006a08246778cad0b4a140c1e2836505ea1bfc3408eef1a5d17a61d28d3f007234cc62782bb08a6118401b8035041232b41f283c503a2352c15d814f1a2208bc3ff8c83043e29ec4cb8087123d0e964148d3a869b14142f4834d0ac505262f38562819303240a483a50bc700e4699442b8ba2152a1d2c149189e351c06483a503ea00dc67743a588a61194176838b0292313c6a383690576083455741498192009415d820d0292319c01c8d7b006e00d461e8d0519820e942158da906a20d3c6e18db9078a3fba215c42b1b26032c6d48907064a15364148db8874b05241d286a5067236a21d2c149019200dc6828c3d007235ec6338dcd1ee61ae47f283a51b86175438d842b9e92326a1d2c149019200dc68280391af6009461e803519821d9c7d583c51b7220a46d4414981920aec106846508a611840a4854d106600e401a838b07ca0e9421587ad1ae635bc1a883391aee29dc6b5442b83e60da455589090856032c7a48c74874b11842298039006a0f94232838b0a9a07cc1d28369155610ac65d8a830d4a32d2215c14f01de26121d2c46108a600e401a83e503e61eb46b983a50fba2a842158aaa874b1a946b58a771aee178c1d24a7789fa175c290832914ed2a0e232845305da0c941c58aa094ef3d7c0cd48338576083406481490a9a20cc53b8829829e05444144a77807235ba419c45308ca00e41c581f314ed20a626281828d7b053c4c28035006e0adc076827315051536012846508a600e401b80350716315461e8c471886153463186bd10521f7455748298a620d4441946bd9886311c62a8453056e1184637827907d620a22a6c4fb0bae061435e86b71f261d5473d8c5b18be0d3c3528c57064e14842a64a7786d22aba419c5e31c891d963b28f931fad20a61e4826515091f8e35b86d88f5b00e401b8cf482930aec0a48f490461126e2368471893243020a4c2bb041a03240a48471187a126c62384fd0ba600947e986b91fca1ffc61f821d0481126e2298465019200e41c582bb041a052423885d3187a05540a8849b03361ae43b18fe50d8a1c6c05f8c888e3708740658242893700e40aa815119ea0da453b821d017e31ea238cc3d1a1213f4635819b0d7a3e4c01c8c6b004a11940a78453071635fc1b4898505ea00d40778cc4829300dc064c2bb041a11940a9845302aa0524238818d032a3e6424d80230716032438d81f321f243dc0e98c628e37114c232838b0576053c6338dcd039a08bc6918219109e02343f140c985760834238815502a60634011845308ca3e641c5814f10661f7c41482bb041a114c232815502a611c47cc838b031a008c24d8195029243e411780c888e3052415d820d02a6055438d8471187a20cc3d6822f031e008c1728c4b0fba31fc63585d3107a43cc2f68c6298ff053c87e4c4b987a053c3ef8829a1f6319a3d6cc3d02aa054441480c91b9a087405f8c9a819320a40aa81510192054c0aa8837031e008c17287ac987b30f487a8c6688e31c6c0a482bb041a11940a9845302aa0e2c1728023031e08bc3ff8837105230f42388c66987b07bc0f98d04906f20dc10e82171a4d20de232845b08a6118463f8219193d1ffe0aa815101911c6e0a482bb041a11940a9845302aa05446a38c4f1a9633bc38d81f507160b94011818f045e3444414821f0192320a0a4c2bb041a11940a9845302aa05440a48d47189e126c67781f50e360e2c1728023031e137c3ff8d111cfa066c69b86b50a5e014c2e581b70426032441b80b519051c6e67781f502a6055441983691a7634cc172802309ae0d14180449b989e351c15d820d08ca054c0a7845302aa06347cc8023071634cc1b488350fd2021c3df4471989630fc623821703e220a20a4c1490576083487f815302aa126c0f881f3188e06340118c5b1e92138c26e82bb045a11c224dc2bb041a43fc0a4849b08a611941c58f490e3520ce0a98155106620d401147dd98b60da46b7471b8576054c0aa8151045a20a43d68023106e1ffc38d88328f5b054441c883510021c6e05a8c8906d230fa24dc2bb041a11940a9814f08a6055417280230fba126c1a2838910661eb40448c5a893705540a982e50046135c232845306020e240aa815305ca008c27284df1e9243ac238c5e50b8d052615d820d21fe11940a9845302aa319c69181490046063426b84df1a0a07bc38d8d7b1cfa364c24d8301071211c436186b71d86370c2f185628937319c15d820d08ca114c24d8833068a0e2224dc14f09361f7238dc2bb041a06346828c6703de053c3ee846508a60bb41c588330937)) (q (ReplayFast.packedGroup 6 0x405413a46b588f6057a2f4c08902bd177613980f91fe909fe13f822086fb0dcc1be846688cb143419b442789463dec0b743d781ba3b4a1c6cf590d6e0e321e3c0571f350d360a98155132d0c762869040826f19742618672808f0f1c0db4027808e0324483831d150a009c1918ffb070205540a7809d03d20d941a68d6f0d0201f2023c069004f009c18e82bb08b6118402380c900e2016c02c805500ae08b420983d7084e119469b8cd11a7e04dc1f9894688cb009c02380c900e2016415d8055045a109c1eb805b08b6118402b8413063a054409b88f7199a085c63b4137826e0524232442780b6116c23080570826054448d8921084e23ca1ebc0470192016c22d8461004e015c209831d0bba17a40e983d68bd3016415d8055045a016c69b8d1114ee1b5a1ebc0c900b6015402c82bb045a01c441b8c431236248448e83090f75011e4838027063a053c0aa834d013a2a1417981e907ae17a4023805b00b201f43b381370a621ad23b3c155029e02740f48ffb06ca1a046b743d7863a241c17983d700d91a06281868087af241c7fd831d02aa053c04e858f03d22aac1a6804700b2015455086b4804f009c02d833d174d009e3f18ba71052361c414805519221f8c3b388291a76016415d8055045a015c0238907063a053c0aa8151004e0f5c03882f3013a027c5428d6f03d20d943ff402785be0c741938d6f1a36336c2878fd905e6061c3c283d918b61b0c0138cb88ecf20a43b38da4974f423c06447e38ece0d241a789070fc63692483c007006603223f1cba7063a053c0aa89070fc52e9e3f18323029e055404f8365013a07a46b787ff89ea1a0403e474d80a61d323f1c069019111962328d3a8ecf0d4c18e8505174e425c18e85dd174e0c7428282bb045e30f43b38055106e1f8c3ff8c4380e20aec48081d304111ffe0e988290ffd1f8e3b38007029e05543f181e901391f8e18e8767000e011c1a682f30d6b0c740a78155013a081c03e8d6f187e1f8c35a4c3f8062140c7e94767819200cc18e8ba70a0a1d9a61ec2bb045e34dc6888a770dae032401987668daf34dc0298d4b02a2015402b8c830dae33441c8821f0d9233fc5074ba78bce0c72555c14f02aa0274552c597013d2a8615d8fcc950b053c0aa89069507017c7fb4a7b802e3fc253bc5270a5e349a3f1c5cb0fc526e62d080990b45237e07980ef11bd265e0c6803d0045241e103809c868f13d47eb433186620d1a36bc5290e6e06dc10f8c828cfb3d8c32c454d9ea61962232cd1b042e3242229c67d0dad0d361bd8ffa863b11946d483391b260d446e1854d1af60d34682850306460c742328da9069e36e42a68d7b069a341428180310646054c0a790711ffe0efc660803502110d3601b84651b520d341a88dc2869b15342328da908a611841a7890707c60d346d48465069e36e44838dd10a9a35ec1e1846108a60f8c19c8d930a4213d40c6832302a60554660802f1ffe1be47ea8eff19ca015c4568022920f11946d4834f1b723584483813d1981241e0a9814f04e2041a2a6cda9068a1196232854d00ae33922a6cda9105236e409d8d6088cb36a44838dc320ea35ec232832b0a99119603690751af6114c232908f0716319c6d482bb029e11844148035006e36e41f28cc1041e0f144dc8ba7011a2a92340c0311bf61bfc3408fd2930b0aec0a78155013e028c01e820a920f0aec0a7815503a603241058033013920ce019809e905b12940b947e39a7636b439b8d1a8f6b11ec16686588f5b11ec32c4427884e045c66f46bd8d4e1e5432c42439d861f8c1214679851e2bd2038c0710192015c02d80550d7a1eb4414867918ae032c64647ad9922032c62d46bd988a032c63b467980e2032402a867900ae116c230805b0826053c0a881830576016411682b707e60a7433885c9106e284c08a8af48cf3317c0658c9480e3032402382bb029e116c2308151189e01546418d3b00ae016402d882919a234441168d371a7e104c0c3852f07e601c418aca130166293a038c2df00e202c4057831513321c0c08980850cf112ee0d0806c87af3c5c48d40c98192053c0a883d6826f12ec09b83270656362a25dcd6b1aee0ca46b94137826e363a0a4c50f00720d140a44137864a36d2064c7ad019207446d240c98f5a063c3da8d6f09ea316c064882d0ad211942298385026e0aec0a98155039a08243ff807d09761adc3aa86bd00460b9c26a8d870b4a0c9c29085cf0f051af603e8d59029e0adc01a8cb904e61af412f89810112240a416c7ad031e1ed409b882d039a316c6b78dad1b4a01f47b9851d0baa13d4352482d83a21eb23ffcc5b03de01f23eec3351ded1eee232845b08a6118462b81ef0f191ed60a9815505ca00e401147ad98b604dc3d680cb1e9232423d6cf491a36316c09b82bb02a605541168c91042e1ecc3d88023006e082403e81ef1201177628285dd1f951d9e2f485628e5b053c0a881828e37010486f46a58d6e1d542a545e380a61cb21e7c5df0a723dd21d2c53b1ee90d360a9814f0082042219bc5691fcd04de09b8337031a063c0ea4337826e350c19b8d2f01920d341d2841d02a6053c0aa815100460b9417383cf06aa0f5e2648182879f04dc6a183371a5e03241a6806d074b00e401b80351a6633bc78e8cac869b0cac2f18323065634cc69d83478a1e) (ReplayFast.packedGroup 6 0x197c0ee90731e4a082c129859b0b3e197413d903520f608c4116801d066d197e2ee819f0cda192c36b824f20d209cc839861d0c2a186c32f865d057606440f0821120ba39f415081c509da22dc31e885911823c8c16b84a91f96204a36bc5dd033e19b432581e904ba1cb479686d70b3616342cf865d20d2352c13d82531e4a00ec83d8011003a33e236bc5dd0c961cb4796819f0cda07a412e87e304161b5c10882731c8e187430a861b191a00ec0848021002633e627690610a6e30b461a8b31047616bc67c506183aa1564036505f81de0f3282ac4dd09c6170a0d4c1a91d49412660880ef13d93ca625282d9049e0a7c73e862d02223ca281cc08902b5408616685e89e4f16a48524f19859a3c62777c2d9094a3c9c8524e6b8d5e1a4c05880d08bbb40840c785dd03ba3bbc0cf8f25037e060c45f8e6a9d3f0b6474f50218bba3d0c0cf81d51d7f17843394e7d849e0a72552c4a120fd2296166847b1cf91e566dc86b48cb71e5432d46a9954a0822329cf07150917766199039033e3bbc2ee824f038641a413986070306053c75f81630206059407c8f2504220af47fa857320ca21644098f23114a0a84057849108e604440b786a90ca517760cf818f00b240847b884dd030639ac79282b50bb93bbe6198eef02fa27b281cc19f03aa412481c81829ddf067c1668eef20d209cc30380e506423cd478c4eef88f60b3415a87e31e4a15cc7775049a042067c82a906904e6141c0b1810301f23c9410886210322077c2f384db09ce412282ad02103260ad412887e31e4a14142f3809b011e168427184d92093008c0348562a083015c0965039833e40840ea815102fa40e483482731c8e141c82080170026005408486170ce6155c276504180da158433950398fc640b62f38672a043067c7dbc03500663eda80ac4a90c813ffe299863e9ff3002405f4efd877a119a24fcefd0d69046e24f82d9150a046c7934ff185aa3f2a5fec5bb17f93fbe2d88c008d330b3434c8f189fdb09ac1604fd38f261a245554fc58cd22e9c3cd4ebf835203fc1394e6b812a39aa75dc05702653a9601982089d3f07741168f43015216a47e2882c9cd7058c0478d4304e533e60ea806700b233e47e98ea51d7639ac75f850309ee3a7c0cc80390d6e01b43aa83230a9d3f660ea8fd380b2401a67cc05919f13f3601a827a9f9716bc13c8fc59e1242927dcc12521013c8624e8c768357164c0d5442188423c82149c11505253ede7928fab856a09ca66fc48719bd3e6e2528fbe9f3306c41514f9393da304423a815c9efb07041174f75833e08427b9c59704213d960d282729ec7197413d4f5f8b2e082a7a4c4a12059380e7018168928f0ad44a34f29987a3c9e78481709e2f30f47dc81709e2b113422e838a9e27064c6a14ef3a14a3df44164eef80fe39f632c8f350d6939ee22590869c8f193c0f082c09c07122c5ef4279894a09e26fdcad1193627aa69dc09b1a75378e79386ae9ba30b540b94dcd82a6094478d4d4788f60b346dc815c99b702f46a346f5a1461bd466d4dc381fe430a662c0af05aa33126dccf35064136d636786a29b53113c0b44da5873e3c526c9c1a91ff932361008c8c9b1f10846084d8b8c4209da6c3d09f182135fe07c80ff004535ee23983cc9aef0ad41174d7385ee0e1a6b5c6072019336e23b858119b5358615a826b041135660eb82c099eb30b45698c9113d90be617c8cf49a9f0ad415d8d2e9a970ad413a4d478176008a45cc2530ae1114e229802e916f22dc45c84ec86830e2c1a08388938311dc23d89c09a8709440114d3f9e363cb412984ec996b120c17b8cb507c51b5633182d50da91af6165847b0d7a326a69dc48b02d134de0f180229a6706fc05e8232846b078c11a4d2f9e5a391c1604d27970a02c45174d2394f613b400e80c29a37094c1604d1185ca0b9c1aa4279815e05ca107c20f04f1342624381689a0b077c06143058ea63f54374403f807e0c1267fc019026533d61aa805b1ec933be17b838299cb02c4251817299bf040c0b44cdb81164282668c1e11ba933360b1838a998b127c0b94cc1813608320b6c11502d932ee0cf87e304e532e608d849f02e132d622e8382995b15e48554c9b88f642fa64ac2f90a313246390847b1e6a42fa107c2b5041d182630486fc991b058c13941ab835632260ee820a990716fc2e084ec8acb19242b24c7f892a432263dc2c91f89140e2818fb698ef0b5c846441f8926107a63ac4a11e2531be24f90f098d7129481c4c67858a4082631c02d1de5317e0188faa98af012c82a43b185c60ec2377c2e30ddd09360c5824c86b70b841ad46ed85c21bb262ac2c90b2130f62528c3c950b0b4c54246b5859a1ad2627c0531e511cbe239872e805f00bc701473380a21cca1ebc26f07ad312e1a58de2988f426c7d98efa988b11ac25a459188f21642621c10102d130f616c8668974f0b3423d869f1e1e057482f8320955711cc07782cd02b92a860de829c950b12747fc4a7788ea42fa4cbc4a51e1a3c1c0b882890cd117a623c85e8928f09443b34921838217047a1491b892611bc259490798c2317c23348f782e63e7406848f3893e045c0b848378932192425a85650e7616a4786810f015205ca414c4b30fff3ecc334441f883e3c823f1c2b50f77067c1054767845e08c403990488daf)))) (q (q (q (ReplayFast.packedGroup 6 0x30b4569823d1bda15f45ef46a78d32055432585dd185a2b4c4f6823d010e1a9a34ccc2d0bba2b4c4f682c902aa187461a869920922ffc7c98cf90edd0a062b98027050243d456a901b1a360cdc1164ad5803a003c04e4ad1894a0b640b84ab98c3a12141ef499785b2265a416c2d910592a96336815495070bfc0828f6694a3120c1c5845d07d5262e14f81750252047c4c584e909be18f24c5c2350c7a139c69b8d1a846b137429c82350045251e0f180910f311e4605490688bf716a4054823286e310cc1d9828d85ee3d9a0e7c12520f906b628685a282cb06b413d415582aa05941468673049e09d40c68277211a05f40e78371037a2a840d3829f190618e47374371849e07b41b8428d8ce642340aa814f02ca17ec146824f093e05f42f081cf0f22320c7f3818d03a91e468468515037a0752146c24f0bf20a3468d478f8322063c11745fb82aa42340b2824f03da05f41b8c1bd217608bc0f180c083db071c83e805d0465073e409878f118105966198673211a05540be85dd15a622fc0b281cf03da2f7c6e183710326094c64a437182fa42342ee8ad3039e07b45ef8dc3091617942ef88bf201a09dc13a80f902c606340d38389070e0c0c1af80690045073e0be88bf0bba2b4c84681cf03260ad41298231045e017c0e080c11fee3d440048cdf03da2f7c245858707120e2c1cf85ed1d2a3f3a0f6c2cb21461bd43c48b8503da29420e7c8bf211a053c24f827704ea03fc07c818d034e262c0f18ab9004505960aa817d117e177456982cb211a181c0b285a90b8216fc1b881cf19be187c30b8c8314f63fdc8754371973628bc69390a505b2129481941cf94d607b41b8416582aa05f42ee8ad3211a059415a826f046208bc2fd805f1ede073c0fe8cdf205e14346f78ddd027237820fec231150608ba0e7c2b5046208bc02f8251032622fc2b9858117be122c6e18dd5128e07f20b2c15502fa22fc2ee8ad3211a053c24f90c1039e040c07c816502c61c6c55c8791154a13a426b8620954b053c24f802303c60b044c5850d1a9231a40f78d068f2322fc2b9858117be07f400d8655818243aa0fec02303c60d7c4c585130715073e0aa85dd15a617ec1398195031a421c846814f093e181c165898b039e075c32a879103f917ee03f808b1c05073e8468155029e127c8438273031a262c0f190c10c0e17740be8ad3059615cc2c08bdf091605a455284ed0c2e073c1b8c7891b0d073e2fd818d1572008c06080e3046604440e785ef06e23f242488a6b1e1a07b4693816e957306fc02a823283db3c3414581ed18012a960e08233153301547fb498b829e346c11781c109d9199e0e082328ae316a4332415582aa30ca24fc64f20dd0a36113829e82ab127c1468154893f177467a4281a1e6262a0aacc33206a05542d4828082ab40d40c181550cce27b484685710152127a2b8c1510ae1199e333903493d70ecc219879589060bdc1f141ed9e0e3c9c32482d1029a3c34783882d03da02a43ca837e9317406c87a82308f2b075c1184689824a047c01141558ce60554146d08d049e1cb40c1879504ee09d402086890b823ee40de8aa1053e05d40948fc31f5218f415e84e705191a2612786888f2b06f45508689053e04a43bf478f837a3ca2344caa102ea42ea146cf2d04ee0b0407e8d3685170b4467241ed85a6129461e828d02e1055681a81ed02aa16a4619828193da326c61a869917fe2a9434e41ed8bba404a0aad0350d1205540c18c33211a01c42b881ed03ae0ad411282cb0c8e30d45cc89ed0d322ffc0a58c9b09421a747e2837f05020a2c6f241ed8596191c0388b9913da1a640a586bd19361e3c0f6869d06fe09241408c53058115c687582310466437415a82bd1a9609dc0208d330382069c45f80231a5e036c06f817b202a15c23c7c071211a346c11781c10c7e31cc3c78c710596191c35e8c9b03da1a741bf8699986a0b4c5cc4689a06a30cc333c607191a27b2159cad3047a30b20aac5dd014601fc846879521e6406c04e90eb003a05540f190dd0b52346c64a898b047a30bc6188b9713d6191c6fd82cb05a6052c35e869d0d1207b478382b30cce0924140828d04ee039434c498b95aa2b5c54c898b15a21ad41698ab8992b17842ef8c83034e32547e74d1b8c9a346a879c03b007a09ea3cac07f0bba181c8798794a1eb0ad40f1809d1ecb00ec7b250f393da3234619479595aa1e544c5501395a6021c4f64f9789063e5a556d013131602245565013810e404a6e1c48b1b853cee2fc8f3b0c4143c62ac81d4a1bf0ecc1f583e708660bca864c3bb08cd430607f8f64a1570a240a0509f8c3a40320a1c6ad0d36050a84bc60701ca0f32846c5dd16622b4c61a8c7517fd3c5e25282d91e1a3c1c78b508784e6145413b508383b21b5209fc6ad0d3604fa6acc1d500b23dc2353cd590d4d42066da81faa0e706c414f46a7859209d413b819501ca1a9a55cc69d1e0e1dbc55c46a78d4e0562834c4a902f541962418382a06b17745694fcb895204a40bd46d58b621b526dcc5410c7d33e634487a0991b36e464d46a79b6a07da13fc6ab0d5e19ec369827e8cb71a9c32d449f810e127a3b6c23b05ae16bc3b6485988ea216247bc5c90a891c76250871c916f0b4447b485981de057236bc05500b208b232fc2b504da082a2eec5dd033e) (ReplayFast.packedGroup 6 0x98c22940478a46011a5cbc2b5172d44ce2d785649fd702bc7f55083816a420a898c2cb0af619f27f5c49908da05ca0a1c1151f7e0a9c0a14fdf80a6086439b8fdf04811d962978fea8d8b0da401587650d8938f61328e3ca25f11f41f147ff892e1ffa341c48307c50f3623484930d060f32788c11505a207fa218c47d08623c42107c19f041d03d612580f4a25b16b477d912b8bb21dc43a0512988de23b2893c58b1ba943a62cc861907bd410e05a90428dab02d436a47298e5e183c394503985ae20a223cc479207104de2f58136938311b44e04f4985ae3d2283fc2c521d10aee15d80270ae6083241bc2d9106d1d9e3c787668cfb11b433e4de582a63792402c2d710093a4e24b907f09653a262128aca843f3a4c10f8e88a24b0b2c32b5123803204223fcc46d08de1fe2890c2c902bd447e24b8499092629a288ec69f1555446e7df8942a16302bc85851199e6a428a782c69f174e1ad415a8f049ba302bc6e8511795c240844c851158022001c04e50f5a1ea12d22a1c54309d92aa62168aa8870310b45df403f870200fa227c45d089e0f9a3ffc7ff096941fe83f873a81bf037c084510b831a442a6c9c20b1b260832889c48d07bd252621689489c930edc72446fb84a61bea888c1511fd11d6e237875aa21f042413d4529843214a2886c4970969442e0c8820a960f11ac2348b06a10f35fc78990869e9715cc013494d8f063d2c1a3479d88d611a44a6450b8a0e142c13a468d89ea178a294c5290d190a563ce8294937b11bc23584691379442686b83de9053125c414425184a20ae41298efca20f3c4c13b8275031a35fa882c48b0705440624c868b02dd02967b280a49c93094472450ff8c3e09d287ec46d08de11ac4e346fb8c2e1bea87dc46d08d6254a87cc425085a2eca4efc46d08de11a44ef50f78d3e057a01fc50f007d43d67b5817083ff12640ff8170976310a42168bb080bf017402f8e7ca1d711b42358a489d6b053c6a1cf2d1a860b02749c21d042e3a4a10fc21f1d6942de26d84cf0c413ace2148a5c9bd73acc6f581f51cd105ce25a8f6b02e542c616a847097a311b4235846917a1421e0b48023089a038a6c5c2770bf2421c6c550a78e2e12da607c4250852303a67fc01119fd3bce27384d50c4d1646046857d0b210a660a8829902f51eb6166869f1e1e1ad43d6807f1de53f363038fcc98bf0c9c62f429385a20a4a846c5150c4502fe7a880bf09d93fe602a8ff900d941ce28881ae9c5738ac8398e1285330a641605073850e381a837c2851bfd40ce24383e485330a64819504980663ff265cc009197140d60048007018102fe53d801d017d40ce07086018c02096a621c487012a310a817c0631edd09e616b827893b303b44ec4f799ef2416280ac4a9207504fe16984a5022a04fc0b8501387020fa2806c04104111d460c3875103693f2635580e51f9117fe29f85fea00700dc7e842938d5a1b9c1494fef85a20b645cd4fcf8b2e3302149c24b054e0a4a7e6c0e504d13f26371826884931aac357867b0da6092483982209bf706846fd46558036005432a4fc580f63c9a7dcc1a304213c9e241838b1e4e0e227c9c1a303a93d9e10485690a2216827a8c01b002a02fa7a3c4671e6701ec1b14f298032004c0614f2785ee0ea21bac48308ce0dd41f54ef38ae608422fec5fd0c45380e160819504920ace16280ed0566319a353c2cd0d4d37ee04c82088c07180c1dd825a9bdf095c14f4ded837a3d0a5eacbd50112278a6f2c64d04b20b02409cf0d1e0e204a6f0c60f08e603cc7a34ddd80163ff26dac23b019d276607989d8986303dc79a872e966707842e64b2f965e30c45994bfd834202641084b2f97fa2cbc2d68b1497fb16bc5fe4d87818605ea07ac11901e935ce12a82a0800b0b7c0024c7198e2075269bc0b118dd349e2fc863e99f311e48504c319fde30c267ac5b1073132e600380c2995b3c1c63b4591a14e36d42c846e58bf2435431f46df8dca1b7a002c053000a313a358c1bd195a1ac43d08c3d214a18b42d490b0995b0b64252882d02e202a40888c959f520ad45504c73876e0ed412d4c71806e42da33fc1bd014e42cc0ba8fa881eb0b4c31a9003150903ae07580f50cfd2e5e14b822c95af3c347838f17056a204a556c1dd0d321e6c3558812954b0e7c6b9498b85fa1462460c47b18cd03de162847501ee057234cc2cd08f61a7c787869890270b6477946a7a0423cd465646a185a232e234cc6b51e66196232dc2d30edd0ace35086e504cd0a0637286ac83db141c31141cf88f60b3432d86b482ab42340aa864b0e5a3cb45528281049e0b040f181cf091a05f455081bd21820a7c159869902d203e401181ed02561b2a34cd08d037a0acc127829f21821cb40aa864b0582078c24f8f2d02c609dc86b86990a72004c7fb82328d33093c01190d70a7207b2159c8131e5223020e7c24f0306073c396849f0c963cb41598699154206f44c54699801e435c2eec277008209d2159c24f039239f414f81750a7208ca140c28102fa2a946168a6b186a031c5ff428182aa1cb4552908d0bba060c34c86a7056a094c1288ad70cc20a046388aad05662e5a638c64b1e5a16642c58c71185e06947e64c71845a08c482a8fe6985f05e47918cda972f0e9c6f44281814643cc2cc828095af0f7c24480a3155a)) (q (ReplayFast.packedGroup 6 0x193c15c8003005e0a7405c85230f0a06dc09b864d08b2117c66a8c7900aa06d467582bf19b2104c02986450e6e14e467342bf8a7e337419c862a836b338422c845f0c5a0a1c8448415036a336410c8e6d19cd06de3c28523036e335463c82bf19d60a1c3a581b519b2086419e8ef719cd0afe1ea8cd900a6313c3b2873704260fbc8268ce6836f148c3278137809e0bc481181b70e6e35946b4821305b902e60e682b9005e0a740dc80031faa00dc3268ccf0172451c68c8eff00a21ccc68f83131a5a0fbc3228539227e320402a8d1d069e01b205cc02f039a333c68a80370172016c19e806c817304ec68f402f839a06e400181370eaa3d6405c851b0a4600bc8a340b9839a06e400185cb0c9a0afc05c8785036e41ac109827d05de0cc429f8347881e1912198cfd50b961cdc835827d036e084c3c284630c9a1164228845f0662191429c8743193d0cc61f783130e86323a177c27d05de1d0c64342ef8372172c7f98743194902e615f81cd0372000c7ea80b91a320c4c1f7834705de193c15e8539066217321a3d13f1f4e3202177c1cd1a3206e47ea8d2d20b6347c801834f1a3902e60e68d150372000c09b87551eb200dc15c82ef053e00bc1a38cab0172345c19a8fa5080e04f468f40b9878202e468f434780ae0f1c18b806c805f0ae40e682ef053e0b9c01b864f0c9a114422f818d037613b468b8515034e34ac0178cab078e036c2038e7685df14b418d42bf839a06e400181370eaa3d642e5864f08c6193415f845908a2063400082ef068e0b9c29f83d5081e17fc0dd86450a2a09f41bc8d1f1a2e40fc69543798f0a06d41098739192e322c81f8ca2868f0bbc00081cd0372000c09b87551eb2172c327834700a61c241bc86f704320b746cb46f7836a09f43a14379857a1934109822f036a14e413e81bb0c8a35b420484f520e236341df86f7207e32dc3cf8d98868f073417780010372000c09b87551eb20af41bc822f0a7206ec68b83470a7206ec68b8d19009a320402b864f0c9a06340ba8ff70182170c626801d19060da42888d2486f334640268f8f19010bbe0e681b90006172c17783790e1234640268c808e131e140298c8e86f30ae41bc46c99aae014c68a42ef85de1afe15c81cd06f30a7c35f42ef85de07340dc80030b9600dc1bc8785194a0a1c64343799a3a0ce47e842ef8572073414f81b90006172c32782bd05de08b436487090f0a08641bc8ca08e13193c640821d06f234a2364c1b50a5a2bb2177c2b9039a0a7c0dc85cb057a0bbc0da8743045e3bdc296c3391a390de629d85cc85df084c15c81cd053e1d0a001c5cb0572344c69885231cce334c17787551eb20de414f8d53050e3fcc3a581b5009634e464280b91a82000c69a83350fba2de46a685bb16e1000e00080370782000c81f8caf077e3544138900e86f3172c6988e6719a63f541bc8d3906360ce469e43799a62399c6698c4f0e961d94109827d07de41346a6874d1f4e32120dcc1cd03a61d4c0dc8d451a260bbe291854f209e13d46a48d35029234f20dcc7530df207340e98037026e357c69081b91b220bbc84487351b6e338c6d3834f1fa10bbe0e981cd0ea604dc69086f90372364429780531b960bbc0db86c90e121d941f7852d0a720de2296cd210a5e014c0db86c90e121d946af82bd057208bc6e3874d1932369c0628175053a338c1f982851b6e0d3c57643798c9a18f2198cfa704590bbe0e98dcb039a348432782130432371c16ec5390b9906ee327864d031a0b9428b84ec8373074c0e68d210c9e0af423182bf08b2114422f818d05ce06e46bc81bb1b9617fc1ea84ef0a2a068c6db83e31b920f0c81f82ef00560d946328da70c860ce41168c99042e2bfa0ddc1d3039a06e46bc82dd05ce34846af864f0c9a0ae40c6862d0a5a0a1c14f81bb09da13bc28885151b8a37242f983311b8e0de43a7c2130b990de669082870a5a016c0da86c70e22398c31b43318432159c3a841bb9a420a1c15e853b045e371c10c8aed062e0cf457a8db707ea04f467183c7197d06e61738d211abe193c15e84630c9a0afc22c84510572063428b83350bfe13b46e5829f0a760a1c1178dc704322bb209bc0370c9e19340c6813705ce06e428b84ed0a3614ec0dd8fad1b9e0cc46d741b985ce193c326818d037213b428d853b1c9a3eb46c041b98a2214540dc85231a4a34ac2eb877c837306ec7198dd2826f45141bc91472286084c6ad91371c6606ec0dc8d951ada366477a8d8d026e36220dcce33037619340298c4f0d921c243b283ef037235f46c1874f0ed23f846c2474f8c9e173c2e18d710a7204dc6c290891ae906e60298e33037613d43c18ef50e9e173c36581b91b8236cc09b8dda9ab7451c3258d550f06173c6ad914b899219ca8a3c5210a4634628a1c0d70b9e172289bcd19226e345a1bcc0370c9e19340c682e50a2e13b428d853906f206ec69281491a390de61bc91430376451c84491499b2a05246c45147837205246d951439ad20d0c278914286f306ec7199141069240dc1808dd306f236c28a2d1451f5a365a8a2c5211f5a34a40dd8e331b9e37648a28d81029236ba8a2cef51b7a04dc6d751439ac605246ad51419b7605246d1513f9faa172c3c28d290dd2346289ec4f509e6360a89dc053008d44e62bc867ca26f13d4193901ea26b) (ReplayFast.packedGroup 6 0x11fa36fc2e905ca165c37542678dbe099a3a8c40105411d3e17282eb20651d3617282eb0c3a12141f5474b8c96053c2468f228e873d5c25b473781d603bc4574733815205ba388c7ab0f8a198c3d946eb8916026c1c544818152033221acfb3095d06e61d08435037111fe17482e5216906e626482e50372120417486eb070a0074007847f0b3e060404e46eb8372192c3758017001e3fec06447099db23b8c77890891d2106e638483c50992138c26e85c30372228446c85ad1b5e36b437541b9837205fc0c087db0f4e1ff406387ea8e130f1446481b903021fc237fc0031a0e37146e78c691d7a352237cc817015e216a2bdc827015e219a2bcc5791112160441e45798af215ec41a46c385b202c438e46098c123a8a2d5c1f50b551afe00b801d20f118de1c888948b570da441a4575a14e1e4a260c17d025912f61e4826510d9129e24c82d121e911fe23f90da81d70f1407544538d863c621e2c32307410f0e88c8c548743005c007806c873b06240c5867a85eb0b547f540eb81d622fc0dcc4c70982003c0ab801d10fa0e7404f83c503721afc1e186ab097a0e843df82f508a63c8c2538891110a202427fc0b11059114e2648d9e87430f141b48fd30f6906e60078157003a21f41ce809f0372221c3e3845301120e8462d8c5d097e3c8a25ec2e905d6241c25e8df288a71f1c35388a6886b0b9c17283a1061715841aa41b990fa06e421a863685b7041c1f4420f849e2e9a0dcc8bf01d711ec3648709111a0f1443e82db05ca1cec39e8f5b0d3e3c3c35f8f190d6a0c843da80e500fe06e430385730df21bfc52883870f460e7c45387c7112632442ba8081092a20ec075860b041e21b2075c4ff08a619d407585ab015a0c2c1cd4709878a1c2439e869f1e1e1ad41b487b48e1311ec36446f7a23a1cf21e2c3c508f622fc384807f0dee0f1445f871108f60b94446889d070e12542b984b51ea61ed2388c0890f9d1bde37b83c5117e11ec384c6b50d3e1cf4364c6c909691bde3e78089010e0f1445f887d08f613ac27184dd09aa139c172888d073e231444e88411df61cf434c8d2310be171c05985b11c350f1626482e51ae235bc375439d873a11fc1e246eb897e130479146c9892a2272363c42511651b0e79a87b48d7f1a7c7878f1907920c8231bc2e505d611f431b83e50c8b181c0728d468c6f0b94175912e878b0ba417290db070a15cc03f88a487870f0c1e28d468c570e7c68846099d720fe472b45ff9be601f40f78ea68b970b2c2bd846d0cb1150e286865d203106e627d81b88a5f00c4838452d9dfe3352291c3170821145e2568672898b192c3394331a07a0cc221bc64f057a170c2e4853d045910c629e85cc837300ac0dc442b885616c42dd8bba88572ebc2d78ba8830f192c26285ed0ce500160c38004864b35c46d183251b110fb6327864d05ce150a1eac6eb0c12160a1bcc409068d0a6e3268541053619121a3c64d0a8218f2198c64f057a14ec77b822d0b990bd62648da285e31e043b242ef881218f20ddcb050b5a2c0a0dcc3691fad04de278842a8173192c263867280a7345466a8d570e6a35a2017c64d1ffd000e0e68003064600bc05c81371cf2014c15c829d08b2117c2098640836b35741948d5680a70c8c1ea81b903763a541ec80531aae0bbc66c405387aa06e41ec9037036a14e415c829d0c8210c40298d31195e04e46694053a28e192c02985cb0ea6152c2e7867280a70bc40298ccf027232aa178cd151aca1b2439b405380a60fb4669873719cd06e615c829d03720c9c66b8d171aaa0a1469a8d17057a1934798822f1b02086457b41b9a28e0ae414e8d571a72346466c8d6d1cce13d42e587530372152a16ec3db0c4106e632685d51e62365a09bc0b9005e000c19181cd0c9e1164325845f026e451c20d81b905ba0afc17883311aae34e468c8cd91ada399c27a86c30b963d643a9854b0b9e175c6ca84c30a2216841bd836518b200ac17a83bf086d0cc6191832719ae345c6aa8e67050a0fe426286c7027210dc3888cb30c6e0f6c2f98d8285e3366c1938d8485bb116422f841b006e0ae428b8e95060240dc1df83d904ee06bc69d82dd1ad233ac09c8cc885bb0ae413b829d05ba345466a8d5719620a3c1fc8b4101da26ca16ed14705ba333c68c8cab1a560a241fc826316810b7614382dd19d2329c66c84f304c617cc3bd874a85bb399c363871105ba0fe4177c139196d0b76143864b02722e4c5a086370c16331a0dcc45908be106c8a382b9053a06dc0dc8d8d1aae346466c8d9b050a0fd45c842bf9b120c9c6b841b98652347c6a08d5d1b8245040298ff309e2175c3ae41b7836e0c9c1948d74836f36341958d6c836b13c4279913d1b6206ce0a48dd2805f000c01781d3039a34846af8ce3050a0af401b800306460ae414e9091045a351464c821715ed04de001805b06463ed205cc003005f0c8c801400383a6000c01780b91b2100be00181d30372172c6af81cd1a4235140178ce31faa014c2978c4f0e961d9439b8c57042609f417783ef209a371a05cc00303a606e42e58d5f039a34846a2802f19c6193405c8c99042e012c62b81b31fe6146c13e83471b9502e60e981cd000635140dc85cb1abe34840178ce31f5e1afa017c64f009e0bc414287370a3606cc3a78dc6800706e47ea85cb039a))) (q (q (ReplayFast.packedGroup 6 0x126c17a81b90cda0e9a173c4dd09ce18fc173449b85ea06e427883a9093605f40a780eb090e3c8c0dc82e905ca0bac255843321c20f8c0b1865d1e99126e278817d090e06e445f84e309aa0ba417285a30716058c3ae874f0c0e10742bc90e1096e1cec39e8f0d1e1e126c2bd846d0a9a195c4008839055631fa2bdc825114234dc45a457985ea06e41d444f182fa0bd40dc88bf0cda0e7c2bd841d096e1cf478784f10f5e15343ea44f18af213c22bdc66d090e135427382e505d60f8c1f281030c4515e625b873d1e1e153446c8825097a22822a6c48705d20b94175846d0596449432c86070ae633341f544f1908a2004418883905b210b463f449b8f5e1f54236912485cf0b9c0108017025a105c25543a1837222fc23787f686d320f485f87f0861702bc24d42f590820bd417482e506160e1424584890f3d0c2e1d08369118a0c2c20e82f50cda0ba4172800f003a02748828573037222fc467846d0596153425b430b85ce0b9418544bd85b231fa1b4c2f50b9e03ac1b487650fb50da617a85cf06d201fc24882e505d2112c1c184f10fb605f40b1857b00fa138c26a85a30b0212f432e875c897b06e445f8ef30af21cec25e823d0f8e11a411c85a50f6512f617284bd1d3516963d587d71e222b5c3dc458189c613542d1827b0e9a1d5a2bdc5cf09c613542d18573037222fc0078195035e1d342bc873d0d9a07e411e87c70f5611a4788865d21161ee22bcc4b108d222b2278c5cf05ea0da41d081b9117e10a43ed82e50d8e22b40b190e086d30ba417283850f8a0e1a19dc2c910b10c9e23684b485eb0e8427184d5001e0b9400e832305ea169419d857900fa0734050857b06d213c47648df5064e3aa21b4c47f1bf23ab40f9836889e313c4007801d01420b9c2e88889107a1f240458df11bd2178c6f3457b88fe0b9c1728ed71dda3b2c7748e8f0d1a3aaa2bcc33b05ea11fc2bc857b1dd6160441e88450b5a20e22c0c00f003a07d40508df48af715e417a847f0af61604756436988fe0b94766800f003a20d41b480a11bf116060f885d7107915ee2bc82e705ea174441e81f503e237a475086430c6e383a2bcc33b09c6135417a85a508fe3bb477488c50baa3aaa19dc2f503a601f427184d50b4a11fc007801d014223146fb884103ea07bc755432789f61b1217ac56108fe138c26a85ef0cda169a075c0eb0b5611fc0dc88bf01d60bd444a83c508a20b941748383064e220c325887710fe11b42b98831059619643c48f071e92212c15e888f04610c9e2b0862a85eb114432584e309aa168c86d857881d706e407583a705d20b9432584e309aa03ac2d18451071601fc1b281b91192225445f82eb10ce0c9c0be81630f020f9417a8469096a1cec3a08f0d1e0e1a4c38880d3019a1be42bd833b0ba62012193c327057a11fc11843278c9603ac27184d50b46114445781b9074e03ae2c083c5037222fc00b801d01d620c43de80c110ee433c0be87e681d7160446488950c96138c26a8017003a18ac2d388a701820c9c44287bf105603ac0be87e90dea2102415c64b119d160615e847f0462232444a83c50c9617ac4518853136618ac44287bf1056160446c8c7510c520ae42288351056213e1ac871d85ae16ec059871c8b0316044488c75109d1efe3df87d50b021eba4d9c831110621dc4258c750f7923262f6864b116706e433948af802e0074457433b800611fc17382e51a9236546e78d071afa37142ea8527067522be060817d10cd225644a834f07410c9e1728d7d05ce365423f8dc5064e1bfa453c00f003a0282429c47f057a08c46e78c9d1a920e4410e885291470b9c6ca82e7000633ec647847f1b2e0af41188d3903e20874415433b864e0cea44ac41d08a2192c0dc88bf08fe0b9c17482e50b560e0c2b98daf1b12229c64983911146228441c84971129229e2d5888f85ca11441748385002e00744478ad4912b11b416588878f1619622d5c64b09c613542d38dab001e0074050800305ca01f46b885ab18b9221645088850b0220e22bcc4e30c9613542d385791b5511fe23f88bf0373131c0dc447f910e11fc82a85a90cda1e0c2b282d90f3e05f440f4805a14a201433544bd9d5e12f471b4893821a05a216ec2dd04e5221e82a866d11b21f5c23f889105ca221c17383a10bc20d5420e85df08d616a427184dd0b9a228c24a83590dea12bc422873b03ba3d6c1058399039a02a47ee488f82fa0302407c2d30ac91dee3a1907e8e6f125c3bd447fa0aa0ba4172847f110e177c882447fa0aa1cdc2f2847e8e6f16a417482e5101e125c44387f708de159425a82ab0e7a1a7c0af815d00fe0e142418736910f179482a486d83e21a0219dc4f500620cea3e2c4e309aa1f142d24843892a12c22bcc5791192210c2be888e90cf003c17482e5003a204604e838a85eb0bd4408485ba25612da42ac2af055607ea413d0f70e79205e16c8e928b230b242c8480f91b203ac3fe480980060af410542f590aa1f1c17a88ae8fbb15f463d47db89c6135417482e515aa0e141c387c58912168a37cc6f90f911e8e237877a83ff109408b81fe8f3f1fdc07588ce8f0b10a42588f5710b11e0e236846b111d1e0624a8499101d1df607981428ef712c47ab907e8ecb053c2458f228ebb0b94175848307d51bae2128f108567092c159447f8912) (ReplayFast.packedGroup 6 0xde41f69149036d0de6289850d1af906ce6d881b31b050cc61958329031e0de41f683a10a260cc46ec43a1866236021bcc00f0c9e19340db8d991b2e144c7f3432586360ca4001851d207a06dc6cc8cfb0e9232dc09b8f951f8d0c6e6df831b063f40f40db431b801e000c68084f7031e193c32685130e923f9c2768cbd228236f428d8fc70ba21a92177c02f05bb151c00181d484cb1934228864b08be188c269851307c907d6269901707c907be0f68329037507b66ae82611b7d06ee6cc82611aad061e327864b0a0a16820b0c00302c233cc6868263195105867ed826104ca32c2029c003083e33c462881f51a9100be0f781d100a6058415e800306f2082432784630c9a114432582b908be00bc14f862d06360e840948187099206ec2f08761086e135c284850b03da0604054832505ba31ac5df42dd947625e450e8c31146906ee0c384c900a6058401782b9053e0e840918129063614cc02b82bd00060de4104864f08c61144325822f1f1e06ec26b84050712312c19288071102212401088748377003c15e84631f0e000c104864f0c9a008c27680390a0a0c9469e841f154d061e007805302c200bc15c829f063614cc1bc864f08c61934228864b0ce6179c2f6838918960c9443c855d09d900be02b845908be00bc71884110266002c036416180ae0de4001846308a20ae422f8187098e02e416e843d0bce09d41c48c4b07d600d40e880db0c4a0bbc260405388b20ae422f805320ae074414e802f1f3e106a029c4590572117c029802f07420a7481e841280a7074422f8459082a0c7c15e800306f2082432581bb00aa01b401a803900a617b48a5405388be11441f2846302d2000c15c82730542192c1c2832502c2014c1fa878719d90fd61fa8285051234b20b0cb3f135a2a445b78b7302c22dda1facce1194e3c7466b41bb88b205ec22f841507ea0af4116800306f2082401a81bb00d910162f385a2837700540098035063e193c231864d08a2192c22f81bb021a07b600781ed07c6142462584ed0aae168c33984c9071106ee00780030c9e193432582b904ea142c3a4862109da1d8408185570306132419281bb0e1235921bcc003057a116415c845f0066074403680110026016c02b8055053a08b40bd8379082600bc1fa816320f6041c88a818306ca142c0f4842b099219c43b0832500fa1a040dd8d8087eb0ae414e8003080a0fd466a8ccb04be329a1fac00307ea04ec65e825f1a01126e0018d0f04be33221fac2bd045a35a46438d5d1a6234541fa82170cf1101600182b904e60a742028d691aba345466a83f5051e2d02202c405027204ec65e4405994e04f4670437988b2415c263802f21c507be00182b91abe075402c849b09aa09cc8478cbf0006340c6a282bd08a2192c632820902d207bc6318a8d151e260435d813d027203bc23d87771b6e338c2638379150e372c24b84b30e7a3c3c1908501080913560018f9103a9126e00181d500b2340c6af825f055232fa23fc0031a0207c48a081b6857f0afc6d3441f800611fc20f8d0688ff07c40f78c688857000c15e820905e62022018c5d709f600c40f89102883f07cc62443c5878a107c59385ad1659107e2dd85b1184d0f165fd8b130b5e2fd20ddc42b03762bf21d0c64d0a6618f2121c0cb04850bbe32682b9053e0a7429982ee85bb000c326864b0572141c16e81ec86d303bc0ad434d801e083410580731efd090e0f7824285eb003c288833683cf003c1a680c881d7002c81240c18bf237ba010cf491e12198a00ec24f1e2d005e316841e801f1f3c00780eb08fe005c00e80c1001e079c01041b985b223cc21290c68043231440f88d51fe2217a007c8d5001e00840dc81e70ce603ac0be81b9117e125c0a8847f0c9612243fb8f2308de05e425a810f0e7632b442f402183ce2312007c1e7118a008400785af10bd003e01081e7037211fc00b800f003a0e9c0618e2702fa027c75680cb1bf100860a881e701d606e423f84eb09c61354010800f003a043c1d3889d0b5a36bc0be8c2f013e3cac33085a085d708ec16b9046852b092c14a42e9892e31da173c2d722650306060810e85cb045425341e78cda1e7c33681e7037222fc0be878109ba12d20f3c0eb037222fc3c186df0ff103ae1e2866d01d60e840f380eb0ffa06e445f82f501d6079c3d387df0fe208f41e28ad505d20b941d387eb09120e2c2b9912c83cf06e445f83c508de0b9c39e869f20fe079c3db87af0592057442c80e50e9a1f1a0f3c1b9117e03ac23782e70e7a1a7c39d8f07078a0da485f884520fe20bc23781e7107220ec3b7874d055603940ae42e783721b2445f41e790b20aac164883d10721dbc42240eb878a06e4336849b078a12342a683df05d6053c07584e3003a0b9c273857903cd0b9e1e2874b037205f417344e789aa139c77c4579878a12342a682e905ca0e2c3a581b908fe005c0be8ff721760b9a2a6c2f5078a1d2c24681b905d6053c075847f09c60084007801d06f605a40be86bf021a0b9c12782c12176079a173c8bf05ce107425b84dd8e763c3444e87cf11aa13fc40f43c591660bd41e2887d073e22743e78841111a1bd4467449b874e0bd2175c49b09ba053c07584871e46003c00e80a102fa337c0dc82f509aa139c17282eb074612ac219862307c513c616c88f289bb)) (q (ReplayFast.packedGroup 6 0x14c41aa40a58572000c13980e504ea181c32782bd08c61934325812d030205fc2648671035a0294310810507c203f483284d500a626346a38ae1122a281c55888130d3a11e2052c64f0572000c13a864b025a19c40d684c9098e05fc0c0827301ca181c00082bd08c61164228845f0a26142c30f838300d602940ea81bd1f86014c79d841515be28144098725052a351c56e4295930e263c6bd8988825b0ae4001827304ea193c15e84630c9a1144325812d02c600bc0518231045a066c14a851307061794339412d8c9619cc15c800304e600d415c800304e6000419182750c9a1164325812d01f203f406d81830c4205ec27785130a16143402981d5045617bc37f8aa1069e0ce479d84e3200a139a096c2b9000609d415e864d0c9604b43108cdf03061374275c2310f1e0c32096c2b9000609cc13a82bd08c6135c285861f021205f436b80231f0e0754115800106460ae4001827304ea193422c864b08be060c081862109de144c285850d0bde1bfc02981bd1e7604b41a7841509c6139e6078155121d138e6a08c611aea1b146de44dd8006193c326819b0bc2075226ac02f057e066c11644d380060af440482090bbe0afa052c0a51eca448a261c011000e027a260c59f198112760f291268937108c25b447f89fe3dac77d44738d2a0342232c425096510de00c8013001d10c6212891a885f3aec0058fd0885712646e84427810e4204869441f891a04048614405892e0fd6234878b0e5d0bd60ee822d1e560bd410443f38d3e3c3c78c8f1f0cad0fc682186628407080c160428985120a1474543d39cb20a1c72743c180c23e0a1d0c5690a7605221c6c46909650de60588359084d0d0e2b5807706c5003e0079106866f003c8844331801e3c4a195c00f210d0ca60078d42864b003c75a431f801e35fa18dc00f0d110c360078cda860b003c69f42ef801e34ba16ec00f1a9d0afe00787668537003c19b4295801e11920fac00f208907c60078c8283df003c87341ed801e16520ddc00f0b0d06de00790d6836b003c7b441b3801e3fd20cdc00f1fcd06660078fba8293003c2764023801e008a06bc36307a5010e28f84f30a9500c62368497110d00be01d8e64800300bc16e80590062010c017800108b2114406b908f098e0aa40b4806d030600246c340d78292016481e80d702ea3fe206bc0030332035c6cb8d0b09ee423c80f8c6d0eaa1adc76140d78006175406b875503361adc67d8ec3211e31620cdc0030eaa1d4c35b8fd50dd231f4761908f188106660018cf11a9a34e464284f7060a407a018c02f0002118c2288059017200c426185eb211e01b401c838b074505263278430808700bc000903d008600c402c84c7211e10f400782bd0006082402c818f0c9e1934228845f055201b40e0803909da0fac2868053154d010e02c80b9057a193422c845108be130c2f28231211e0aa421d81c1037a05a431f818302ea106a018c059207a151c83a82be805311cc394400185de40f417780290002117c231800308b211443c680310292010c31684111765010e177800108be000c22c864d0eea343a018c00307de0fc41f98d0f0536332a000c00f005e0bbc0188149031e000c327864d08b20ae422f84f70086144c3a484ed04e6146c2a0854f08221d5435b800116962d1c0ce81c5005a2cfc31a8cc88003003c01784f705de0524326864f031e00c4021851309da146c2a787590e621d4c7ea87550d6e192c00182b90e9209cc31483bf08be11642a084110c0e00a40cc819b20b60fc40008bb7176a0c342178185038211b48928b010f1206c67838f488337355c12f8cb68333126c6b44043801e00bc27b82ef005200c40a4818f0362000c327864d08b20ae422f82750086143c276851b0a82153c208875317662efc5a48fd5093a07140dd8eff16ea0fc416982948087000c15c82750292010c6b18dd304c22d22021c003057209d401784f705de00a40188149033206ec0b08521203e010c3aa87530d6e3f540cd8eff0366314c66a80db20c506ce13081b719d1066600182b904ea05245a4402980620524017800308c61164228845f1a02357427b81b31b1a407c3aa86b71f8e32f43a48dbf03da375c0cc8029120e0bcc0da403182920bbc01780311aea40f40018d0109ee19343258d8d0a06407c12e81ed0eaa3d6435b852f187e0efc314850d036b36ec0f88d4080630524177802f036606d427b80311aaa35b4290901f0eaa1d4c35b8fd51f8e3bfc6598cd7006a06de031806c806300c46ab852109ee407c1e087550ea632c40db8fd50a5900c627b864d08b2117c01881ef0eaa0d0c3ba8d9a83df3c7465b81b702763362018c0591e3a3d3c27b864d08a2192c22f8503203e09743aa8f590a5e0efc1548cc703ea18a42868030836f036c01a838c836b000c231845908a2117c67b878d0a42000c1e08f91195106ce81e82ee8063330c6578cc90a3e00c20a4c2ef005e0c7c01782ef0366181c00184f3029234040f6903d1b1a14848a081b50d6e1d542a585d71a8106d60018d01033211fc6a041498366181c00182b904ea13cc194903d19f607bc6c481491b2a06d46cb851d026e1d5435b819903e234e20dac00319f6179469c842b03e2175c54441b3831e06cc6ae81b51ace0cac1f685131aa906ce0c7831b06520cac19883250366) (ReplayFast.packedGroup 6 0x24404b80148a0b141c282911285bf0f8c8778300831b158c46684a10af2234c216887b031a222c23584970c92144a0c6c18d1136230c2d682df0e3e05f4359881d09fe1f322bdc4291155158e2b188d28af310944584563892e11b4323851385c60b8425a873b089205342b144a18fea234c2a984a108da19242bc856289cb121c1d9857a8943234c2a987f509ca144c25b873b1eb605f4336881509422032289c66d1186144c3e644e58fea234c0be882305b213943e942f38766121c2c0861d1572040c66f82f307d5161e147848d21be444a2c0c48d07661874081857b88660f9a16fc2df05c212541c9457985c60b840a684991d0515c624a83948ad7181c188456382fa20722a9c8bd0a9f153c33888c28a9f234c0bf87cd103a144e063889a89d3187418844e59046139444f44e78c0e19642b98cb48943128416f82e10b5a0e4a272c4a305be0b840588f7b19c9138e25c801e89bf181c4f544dd8952419a26bc4d7016602bc52944d7962e02c450a447782c64034086444583ba09541058f2b007a00521e9c31b08861c721d0c2db1eae14821a6c19f1fb10cde23b910c805310a439780290f26111438b838c86572d84608860f18650c9e55090b3037a0ad43168571045d0c7e24b849914bd0c6e16b85bb0ac90c362cb8f2a85b711ac88642bf892e0c9a10cc5db222507d63bc819c801b003415f41f1801a0d320f7c00d066d07b6006832a8377003418f41b7801a0c6a0dac00d04310666006830c832700340fa4191801a07c20c7c00d03dd063600681ec829300340dd40bf801a06da029c00d0369008e0068198803f00340a44015804600360068053031e06440c9818d221615cc013821d205a0752006c3a100a600340c084dc801b137c26b818f031a07542b183530696144c26f84d7031e06340ea85630646014c2728191002a00342d0820a801b135c274862300a607a4006801f06ca026c16d83d2802b137c26b818f031a07542b18323002a014c0f484e5032213a410585a106ca05fc01d80bf09c638043408e0c89c7138c3e187a9016a1ec21e9c4d709d2188c006801f020e06341e984e71c6a1a0471f454d892e44c22a0c46d1df505c67838f0d094a15040b8454b849619ea2a0d085187914360d18c888a1312241ef4037806e075223ac29705810c7632e831c886f095485741378eaa04da1f6c00b000e04ca1c1c50920fd032624180c88407000c101436988ea0da21bbc239210503d615380f4826f147409b4343801610da16ec48921d109fe1bb834284a3063c1f642358b1e334210dc2cf04fd08662a08234842b0adc1284161857a0b7200dc1dd1f9d00560298191032600548858573004e0874885857303220634104854b0136143400d8861108e219442682c708ee19643c987170302443442b401b8706063c00d818102fa41ec7a8821502c222ea10ac215043632020b0c4d709d2188c27285a1043205844344219831e08640b08870843311ac10c450d8a9606440c682090136006c83d850c8a97152c43084dd0fa208ec463454b83220634104807f221615cc45287e10f4a137411d87ee843b192c16042198aca086410e85eb1c0d005602984e509be063c0c88015031a3d0c7ee82090b863fdc0be84dc89c7138c05980b11005138e42880af10150e8632584e3074114be24b82ea8743003400d851307420272296c23701661d6a290c2c50bd1144e0c8818d0412014a287c42b015e378a286c193031a09ca284c69f0e7a10c2280c2750c8a09ca27dc4991f7d13b641685fb2149135624b866a88c3021c0ac438d88520e321e9c46109aa21aa147c48d02d10a26276828907a6394a144c28f05123a1a276ce9905123962064c39f19dd014e27680c9107e1f2c006801b09f6027402985730d7a1fca27dc17d11a2206c32a889900422172276c0c90c96232a064c1910326032416044e7919621bc30788a88193003400a801b029e027406444e38322064c8858f4b058113760068191031a006c354910a89ab03b43f644d3851a058c7e044cb8c0e09a2264c24b1bc1118607780f30fc9116e2a984cb1ce50e860a7864b1e590e0e0a78f2c860b126425284a318010afe0ee8231029e0b0412a825705ea023c04a8022839f06f47d040a5811602244c8403b814a0adc01d90988353116c2308411098e1cb2052c0a51e3606a43f141ad8556209a0d4c03b035a081c13d81dd1a36143405281cf095a0a5415f8dcd03510afe103827b0a1a19747968dcd0ad2177c4dc85a1061a026c0c1429584620a6c11641cf835a00ec0e78295040e3d8a14ac0a50fc63c6a0e7c0a51e361f8c0d681dd014a073c04980990dae0ca20e7c03b035a081c13d850d039e02940ee8dcd0b4215a40d4c1a9057d073e0d6807f03ba346c0528f2d1b9a19b433881ab03e2055408782bf012a02648798d9312d623a43038573039d06b60ee8f24825b167c339403b83ba029401d8d6105760b0201dc1dd0f7604b40ee803b014a373415f85df1e6d04b60528573004e077468d803b1b9a0afc1038569060a066c29881d4814b0ae4325864d000609d405288090a1a188415c800304e60af4052820902c63d9413a88090a1a039430380010c9e193432583db07c203f415f84d3033619cc0bf84c9025a06b46a388211d3e235a0d6c7d91d3e1fea096c1490742))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5c603f86c9096e1cec3a086930512034c33c8689037a1ac434684aa8203447c32e8573051e06040a7809b0b36163410286e90e763c3408086df078a10ac3148b2d003e0b640e28170820308742fd825501fd037618a816302fa18ac06e865d1e561c6c08081bd03aa39bc2a890b2820303744b3862b02fa06040b183150cba0f74795871b02020bbc1f0814f0c960f5c60f82c103c6014c0348055217a1bf2177c6c9077a0bbc60f4101829e192c13782c1093e078c08042ef959612dc39d8f0714ca09ac6f54101891a07bc0dd81c103aa0154298823281bb0c540b1818102fa053c315896701ba03ec2fd8101037a39bc14e90b3056a095c7f0822e8203307c8898cdf020241cc307841d21f2444c246814f0c961a2c2cc82f707c631cc1da82ef038243c2345c0ff03c601a4029460f896e1cec78685ff8c1e2992135c26b159517ee18881dd01fe37b47d48629025e3f8485940ff983e447c374873b1e1a299440986be81bb18ac18a818102fa259c07f80dd05120ef60de8e6f006a42b414e42898d9210e460f84b715961cec7838a6504d63a5c6158997172109ae344823d0d1630f206ec14f03ba11dc06e821c81ff060436484390c560c540b1817d029e192c4b3815501f203fc01d83bd04d60b040f1800f037e160425b873b051212aa2c0c05715410a260988641159608f41448b9089573c1c7868a6309da309a1dec03b0c56444c0be848d029e192c13a8253077a12ac23385810bfe2b2a2c0c36f074d0f1688f85810bf63c3439d86e8862b06040be862b12ce0c540628709078a172437f86ed0752384433c831109820f740ef80691c5e014c607470982fa03144b3831503020e9c37fc3c50b92389a2c0ca4308d6160237ec3ab21f210ec37ccdf31d4e032c71046ed984230745928ff114c11ba636284b508d62f7236fd11f14c6284c1758a688d93303c60f43b781160eda152c1c7054904ce099822c8d8f26641e989cc8d8b0b6c5ec46bf9f7e2e5204ac09500291af623489d68d771a7c39e85848b03160453443b78afa0db2146c3b7051907ee045857d03f51ace237846b137d1aa62cd858d003d1a96531868d847a280a345cc2720562e3a344cc27047a2b3a33cc679164e08f453e4679847608dc5644675942608ec531465594462d044cb8b5e87ab13e41ea464f9ea63bea19bd0211eae0cda0afc2c502bd0f561ea90268bbb11b425a8f5321450c562ee83148c87279431b89e88c7b1264345842a8c6f278c17389988c57092461446118c221ddc26646298c9a3e8a1eac7630c4106360c683d48c43063438745e3831a1bf2266c18d099913ae0c686748493086c2f18671043613ac3108c2302fe259c64886290492280a314ca65155a30aa124cc910492031c567462192ce13ac10d817f018a17241e28a650bba188435584c70d3e3854717813d1e3118864168b2d0cc62fea307c60f1f3613fc5c1460f972a0a2c5fd45fb9ba23efc57a45f983b208dc0fd44eb843619c44f2896709d625f44e680c713d113ae0bf821a835705442cb81dd03563cac68d8809013206446e684ea8bc7060410d45dd815e02c458945db905a3e7406645d18b2e026c552459584aa06622c2cefb0b2914ae2db86650a560e4a1d8c09b1ee5086e10d8c1e849316144e6421b876230a410d817d0492259a2decacb07862f62124c9e70b561a6439e82488b572fdc8678aca8b4f0d5c1cc444f85ee10ec227458597ea324455b457b9e52096a1d8cc290436259c339817d185615ec59481e908da125c25a873d1e1e1a7c39d8f070b9e191c16b831b0aca19a42da89cd0296408435a8aab1e320c843da808101ce13e42f985850ebe1bb41d884488af7125c2bd8999219a29f22bdc46d092e0c6c2bd90cd156d15ee236857a8b4b0b1c89c45a3892e12d439e869f0b4a0b9c2d145a596b641fc4f245a3933241fc5734595896a125c5fd457b86362732273c4e70cad15e60c682cb05b211b425a85650e761cf47868f071e1e13fc61e91250cb217cc29284f90aee16f2185cf07187a18b47868ad102220a8c0e38f1704aa141a15fc6990e7909e604d8f2a843730ac60f821b12ce15ec13c81dd0af22994409873b057d09e6185846d04f2160650982e714c515ee10d81830af6077400d858114ca204c39d83370a822f0a2c0c01b03ba299c5ed88130e760b6a2bdc9670af6160413cc2490e763c3413c8b288b0315ec2368a130636293a2bdca67165600845fc421b8436307a2bcca67184a031c5fc430b94ce2cac7f88c24843715ec2c0821a849315045fb421b92ce15e453282d90616092461482cb029a19245948b9104f202bc0ec821a849330a41658b2905b205343248279015e0764635862d04910c2e1858a7c8af715ec2c0ca650d6230a423682e5172115ee59489670af215ec0988e5314ca04545c8457b92ce0b5c18581d90af2299413c80af0d5e31ac70586d30c5a1ce47cc822086172b34744830b140515e65948237159511160c984448ac716ec8184553894616c405a8f790cc50a4e1498fbe8a03067c127850085c707746f68fa90b5202a482c413381c2018c09942e183ba1302146c0fb051906364698553092e063423782e305c243942a7c73d096912862ee81b6831b153c0c688bc831f12a40c7817a831b1fd4250818d0af5144e7b6828e8a0f) (ReplayFast.packedGroup 6 0x381c7258e228d13087c18386f907c2125403584ad0222403c34489bd0f263bec0ef8f870e760d5c7ad8571072602cc25585ad16691a260be828f1d660de434447cd9f96060c04a8163086f048c21b421f895a087c3e287cb80661f26049809b0f251f1e20b86730dca0c423e1c3110ce5087e10f87c5211e130c5d8812b02c604e67608e5f0272390210fc7c30f8e015c02c84171762414c7108ee31daa397c363821f07222bc23e3d08f0f8b2ec437c47c3a07a016c7c584ba818308441ef81a3039a030431347bf8ec242c439841f1836607c239cc2e915ca426c39c44c997de426c26447bd933627bc17387248f732d8c39287b785ce2ba23d9cba11e2229c22edcae921622892253c4a721622972247ceb307c212ac05885da813f123c04f8ffb1ec11ec62558eb309fe0f82387c7610c7a40e438747119e561c4410547758f6202bc3ba47b194b202cc50d400b8032002c794818e8e3f1c7c75b47af801206841b184d91ab11eae0d081d482bf03343498741096a3bec24b815e8ec7135c880876314291ea60ba8182894f28442538af28f4f40243d38ee90baa3bb23d3c5d30bae3baa3d2cdff1bbe032c72a479fa0d2060a0a9c1531f111e4e0c781828f1f067c6a58f248f1b060c0ba90148f17019c80384168f0f12a40bd81270f0e12ee25d81d48f0f12a40e5903d08210f4602a83d08ec312dc39d8f0d0ec212647df8ae315e600a457c47618ec228423c2c49f03350d860f0801506c21dda3c1c4d7173a41bc70345c5a1da1712288c20d0a220822086c10d0e9e35ca3c0c6290b1d1de682885c50b1e1b12301cf6f1c8d117e22f860305811dde00a80951f0d1dd60588b1c8ecf11b42358b0e8ecb126425a873b1e1a3efc57d847f15e11d8e52983d314dd1d8650c8029141511d609181b308e915762ae8f928ebb02cc0578a548eb711bc3c247598bd615540c946f78dee0e323a9c03906a91d3e09581230bf519e647e867912e51d360cf806b221d1d2e2e4823485fb187c17e406587661044032903a8e9312240f7464593d619141b84739944228a41e98a0a8e63295453983d3142d1cbe78084b48e530bfc04c83868e4b2dac60c80f713e91c7e71c83c91d391c762028c3113e91c6e15a82088e2300f47fe47098e122592387ca5f145200a453a470991e224d461889748dff25944b082e7123d1bf60a990c88ddb10a452d45fb8bf6024c00a46e991be239c076892c8dbf126424a88fa8d8f3a341428ec08d8b078410646bf8136167c1c346bd92e2258c01489308d7708341088041036505ce24c81728d6737f47148e13226a385a352c58d09a2444a2b7c56f1e651a3620d86011c8e0d8a345c12b02460052344cbe7169e00a45e743418836105c871845d068119e64ad86758042248a2e6c14f0582391c0ee85cc8cbf10a44b1465592ba24ac01489568b1f16742c7801e8bf717ec00a46438036031231bc63b0c7229ea2a2c63b0a8911ce23984b68c1f000c7f645ff88da11ac5f3444d889a0eec449415f82be2d5a014c0f300510bbe17784b685fb0bf434145fb83661e622d5c3b30952137420d841d0c5a20a22d1c10d002a023c147458584aa0a72287c01907763ef21eecefb07b9132650883d3149902560478094895710a460c43bd88d20ef21f0c42917dd0f7616d8bc682bf2e2c5f9815f18190f160ee8208877b11ac5e943b596720f4c604431595d20c2e1e98b5284d72c7c1e98bee82bf0a9c264410180c2005207fc4ad00ea060a050c62b0cde028460f40dd8c5a19fa050c96700ea02842d589e68143028401d862b0cde01d44b38c1f01ba167c795807f13ce11bc2c2873d0d3e057c5ae40dd93ce30ac362810117b10286315866d0cde01d44b3872d0142037460f826b08de03fa135c6c713d103fe2d18c2a81bb0c442cf864b02aa2ae432f86c90582025c03f820101fe039406e846f0e86056a06ec9e913ca1af431b40a18c5619b4337807512ce037460f86b30c86028408082db1855040639e869f0a422d7206ec07512ce18ac337866d01ba05543598643020205c60cf80fe820301d4315866f12ce055435980e50d76056a07fcfab20da09ea06ecbd50d66190c04480a197ae2f741738b08812f067c79282110cba352a03ac62b0cda01d2003c013000e043203ac17d0c56259c0c08c1f223e03741478101222601d404b80a1007a14540d7809b04021ba439d8f0d1eb629942158b2901fe204c5ee82e317f502860c08c1f014205c433c86890d6209ac3d08717096e39fc11e8e8882e302840c08c1f223e026c1058c8902e21ba415a83c504761cec78b8c26814319d464486a4812f060460f81012226447c147807f012e00f428a81af0136080437487410d26033c0548a650a1e2ca47d480fe812f060460f911f051e01fc532850f01420bbc25b86e9083a43e40488097051a0a26034801482e3060460f911f0136082c64486e9056a0f145968f170e75028653284390d923a5c71c8e69096e097c594873b0caa1ac45af407592ce18ac0be80dd0302307c080828f00fe053c55c86c9096e1cec3a08f0d1e0e1a4c0b882b500ea3eac86082010142034c33c86890d4a0c2c13541718c963fa42ff41018cba0a3c03f8181223e04040b882890e763c1c17786790d121a94358826a85df1d0434980d2851312dc374841d2025)) (q (ReplayFast.packedGroup 6 0x1e9a06dc4d70f06384a025c3b3090a072c0d4806d0096105483380778a7e0cd469383e280971cb424283b30c96119c0d481cb009601dc0c7860306c5012e1d98485039601b4396864b012e036c19a86890096144a06dc485076643841f180db0cba1aea0e5c039006a0f920d4c05700b6419a070c6730622167c5fe874f01c218ec3a5802280c7068c0318499142d068e2158730830f105c248862d030e018e031846d15f22bac1498a18830f1cc431e80af08da31ac61d4167890a1aa41ef840d0045057e09587cc82771d9c031c765142d011603383b30396018c0d484111ee2012c22584db1eda188c1f3403f895a00fc022815f1f96060c0868d3b02761f2c1d485971eea001c154410d8b3e2ff41888fcb0f96060c69d80970d4a084486a810d0346027a0afc045007e12b40af839f069e0ce4034806b0f961a242fd817d1a7603e47b687c682bf011401f84ad0f9610f41d485970bda2ff47ba815f00da1a240038d3a82770e7c3394045807e12b4022872d07460d3c034806b0f9a0e9c2f5813b04220ad40d981cd02460a7205cc2b503c20a8404fc639003d011601f84ad008a0d3c21e4045807e027c2f6815f0bd620243368bd1095a1cb41d1806900d601143cf841702fa02e41f084ab08fe3aca022c0451eea417465d404582222f44025872f0e763c343d88044809712a4025415f8672016c03384ba813f12b41d3803e809704840d98206807f12b401f809f0095038615182a104aa070c2fd409f887a1f2c1a483870b2e0d240968386809700fc256843d0096158404f80e100d21f3409e86390c76064c1068b330bdd04f615182a1039a1c6a070cfcb030604ac09187cd00d606cc79284771b521dda04fc03f095a10f4025866d083a027c3cf817d01c201fc0b18069012a42745e8813c81c312b421e841d00d201ac07081ed03be3c92070cbd10f7d02e65e8862d069a1c3a04fc03f095a10f4025866d083a100c1ff806900d602e482e815f013e0ae4001827301c1057e82e807f17a205f404a909d027b04f40af40b9807e12b421e804b00d619b420e80b90f26077c79280e1896e1cf434f872504d60c5438e83b4817301a40888bd102fa3db4820909d0089012e01f84ad087a012c05c80690f9902e6025807f007e12b420e80b90f3e05f425b87410d260bbc06684d704762c1c09c40b9809600fc05c84ad0e5a107420183ff02ce060c2618121006620cc04f81b300ee0b0423386610fc626f407041678172059c825808f0a2e09fc1b181e10f761a92025c03f017212b421e872d00d201ac0258fcb0306061c33980970b46123435282550ea2143a0c3c409024611d47d080a70b460d8410685110b41012e01f84ad083a012c3cf817d096e1cec783813908d611a41de84c9179904e6398863d0ec9012e01f84ad087a01ac20e804b137a1e4c0ef8f2501c312dc39e869f0e4a1ef439b87b880970444034817d1eda4104147909d17a201162538f010bb60fd43d9403f895a012c01f859717fa1f24108820d008a073415a874f053901162cb8bfd10123dd4108820d070e39ec0e982b503be3a546d2818f0f2601a42e68d3b089a14e47b68414807f038403f804b0cda2f44256803f1f961f340c181c30256058c2ae829d1cfa17f424785db1c823b941318ec0807f038403f804b0cda12b401f879f02fa058c2478138807f00cc256905d00ae01b42b08187030612a41028355007e01148004205862e102c6ac8003013d061e03f8bd102fa025484e815f091e04f63ae876081c301c402587c500d201ac070813b056a06cc09182a1053a18e431d81cd0326084209dc209041a18a4022875881c3012c3368bd1095a03843cf817d0e5e1be439d8f0d0f6103863e28069009619b407086f917a212ac1f083dd07a61cf459c869f163e2aac4cd40e18df2103c1f0404b895a012c3e5804b043e12b4034806b0bf6006400587931a76036c37c83e11d6602c43d2813b1c25012e10f832307de12b4034813d0f9a012c0c38ec11daa03843c58e5f1d1a0a1417840e1830e38840258ed5009a3b0475384ad043e01a409e87cd0e5a0c8c1f7905d1c8208140708535061e3a3438181cd03a21adc03e8fc71dbd08166d1817d1ede135c16082051dc217242e98ee2830f04f403f83e101c205f424740e1809612b410f8069027a1f3403f872d00d626f43c981831df600640ef84a90e7a1d043898693019a02cc07081d304160c740c3874d040f0a6422f841081c30d54176836b1619012e256821f00d204f43e68323062e0cd419f80671ab203841038e211d4e3a347638edf1dc2012c10b84f50bae011a070c21f07c20cfc19a8317027a12b4396832300ce3564001819f040e080416080e10f3e05f475980b11c2638943c140e1a0ba038412d8ed309c217c42e386b30f4e02cc59a413d843e01ac034832307de12b437c83e1027a1a240be8eb30162384c70e867704fa0bc470381cd03a2084473883548cef1be40be8eb30162103c3d2878b0cee381a344c7930306077c7c384a91e4a118c14c9092881f04440be8eb31eda02c41478bd1220104f610f86f907c212b4396806b00d21a247e58eb30162324c709813d1bfa103c09d87a4881f103c80784751f411a2610f833f066a0c5c37c83e1064612b40338d59033e1a243cf87a502fa3acc0588e171c26) (ReplayFast.packedGroup 6 0x9965f48c3b204227d2130c1931011097e5b5877b13e9018e0318416842f1d7458c80b1142d080624a905880f301e4805820883db3ec40a241e79d523a6c62f8ea0838f098471e41a9838e06a40f382c080e302640ee872d0f96060c2ca82c0801301c400484ad025a077410581cd00e200240ee84ad025a33041058f2b01321f2c01d8183017a20240cc81531bca072c7a18f3f0321072e33983110a2a189c1b8806c80e300240e581bd095a00240e5807103ba18a410b8201007e3d0c2ef81ec842f043c7ee82f5038e1f32100c4ad0012072c03881dd0c5200fc0c1803b0ce6192c10e848d04aa00340549035040e1aa40e4863b02be3d0c088805d0ade0e942d1904b076610442488201042e3a7c880846b17d1085e5398a4705c61c6416d4207895a0774314803f030619cc325800d03db3cac36b8ff6801b3f740e3800c807f05f47e5812904a2057c0c9803e82bf07240af41cb801207740e581ed1e8607f40e6820884032f1c6058a5508d620da0f6c1cb001200ec03884ad03da08047c2825b1e72177c54c8f2a840312b400481dd1fba081c100409583ba06fc28680951bca066a100cfdd0a7a07743398f390d5208020e5c00900e2077401d845f095a12a40be81cb021e3d0c05d8175042e0ae4128821f0ce6095e2c98589106607741e281a103323794490801e84a30774388421f8cc216347de421783ba087416086730c9a20242c98db904a2106a0e5c17d0952002403881dd0076117c25682170ade07b415c84670396177c38841cb8ce63ce433081ca83db077410e81ed0b8219ca10bc4a9001201c40ee803b1fba05ec29e812103da096c79c82078bbe08060e6820a83db077424f82c10b86177c40441cb84b63774795412d8b2e04b2038c02700e2070e2b989848353095c0e484448347071c7ee41678d5208320a1c3170a66105a061c73121622c6423f80c2827b068475240c394e618f459d400980120314256872d001201540ba816702860f440358f29018606cc0f880730c52064c31d813c830f12dc34a80cc82cf00240ba84ad0e5a01540a180b91e52030c0d981f100e608243148673039a1aa40afc63b054502e60d080330412084415a829d0ce607142cd80b8828700240ba84a9095a1cb402a83d100d63ca406181b303e201cc1048f2508be080c3008415067a106a06bc42d065901de20b84130aae018e1dc863e807f1aa43394009895a00fc0048063086601a403585fb00320a343c94063801201dc2cb8bfd0cda00fc24184ad0f9601b47ba820d0022015c02c805b056a1e4c0c7829d1a76035c20e83d90716115c25b83410e7618b4786806281af016c02b8187035101de004803f095a057c7e580770306035c69d83d90752050a0afc009007e12b409cc00109060ecc39687cb0752036c233835f02721e7c3c9909503421ca46fd82ff07d6167c2ce8fab1e7a188c26d8d588273120c06d81391a760f640a1c6bf0ce504e61d981cb035201b206dc12d1cf5002601f84ad00123f2c06d813900d201ac2b0872d03061f34243816900a603ec35d81df06c2177c2c986290412007c0e6813b862e151209cc66d1f960ecc03b8183090e310c03681c31cfa0a742ae82a3056a0c0431b85fd0b120fac0b1820c81b700247e5803f076612b406d843300d201ac39681830f9a121c0b4805301f61aec0ef836121de18a4104801f039a074c18b863b11ed036e0048fcb007e0ecc25683ab00ee035c20e84b70e5a060c3a0848718861a4c03681c31cfa0a8c14e86390c76100415a86730b8a1aa41ef820d03da01fc26b80cc81af060c621806d038606a4151829d08ae18e431d82b50ce617240b340779f96057c84a8d090305002601f84ad001219b4022841d00ee1e7c0be84b70e763c340d1813a80ef00fc2568009008a10cc20e866d0222015c84a8fd1211e310c0d0820904223eac2f584b700fa1cf439f869f0d3601dc3d683b517d614845b64077933605040a2825f13560f4c4d040458cda1cb406d80690ac201dc225845708b212a40c180450f1615740ea819f01ae058c10f40d782d2139404a85fd215d0116035806920823db47b7909d02d2438416082fb040201140ea407781b60ecc06b879f082a419c243807681af0ecc06d8561040a01ac39680d703061e4c09081df0c4a050c09c4205833e0d340ea80670821050e1328edc827315841d983e707d2114419a8207069a104206bc069090e05f48208f6d1ede006484e84e521c2391c13280d681b719b41d980db00da004402b805900b606a43c9855d082e112c18083e507c6040c80c40db8766310c0d08033030608442f38786801300fc2568517040a107421983ab0012124425484030802060c62182f300da016406d821701ca0f6c09c911308d615cc0a187751c562e020a1c4b70e763c1c297873915de050c5064217851e01fc177823b027211ac586400988661cb4242864b0766119c0048fd100da1e7c008801300b60bcc3464009801200e401a87af06c60fac26c8e44840b145c256803f0b920e9c242804b08ae12a40c1820500d2085c3c580db04d6058c2c390e10cba312c3d3426b851e087e02981df1f0d085e25485c9090a04447b6858721c2197462587a717c611ac3b1420585e60ecc24281cb00da015c02c805b082e036c0f682df222507b62a186191e82))) (q (q (ReplayFast.packedGroup 6 0x4e4256866d074e001c235817d014604f424b84b50e7a059c34f8185124606364cd90cf14fd059e39e869f0e763c1c2358f4905ce273c62a8aba827b172409e8167166d04f60c681971d5a37a409e808b15b5065e11b823b15b5063647889170b2225ba0c2c99518aa29e20b3cb1d133a1f74540413d8b6216bc4ea8591158104e62358f01096a1cec7868f07027a04e40b38a17214a2cea0b3c46b05ce29cc2a98c0a827b29b46018663166904e609e81391632311c59d413d85ce16c4605405d80ba2c7a09cca0f0b5a286a086cf111715002e3ba800a820f0b5c2b140fb847a07ea07cc495226103de328824881c30a5c81740db800e0282060c33519f902e60ee8fa8812b13e40c64071884a0f32032c2c9084d0186003890880bb304c1738c1880b310a44ee4045957a30241e189d0808310a4202403f92b224742d7895e807b06bc020803d051d00e67da81d4802707740d44007800e00ec2568009000e004c01c803f03ba165c1058809061a026433689730d7a01140fe822b1d3e23f2022c3b302a212a40cc82c104b2054c8468374807f1f2c1864039800e00242568039008a012c0ee8629007d01164b986b111f900e60048007002600e4054866d008a02ec0be825704a1011687d897311fa0b640b940398cda043c7ee85bf0bbe3cac2d4809521f625cc24b84b5101e1cf44a0869911c1004e003803b095a19cc3258007002600e4004818300b2003201cc1dd02a205f43148673007e192c2cf804480270024003801300720166054896d12e623f4785895a8073043c7ee8f371e720a6c0e68c88802700e400381dd095a054402c8673025a08741888c8917fa184c76983d70026072a02cc4a9007205f40a883b3000e12b4339864b090a119c02c810f0176087c12840599e7215bc36082f48097009c0e182ba8073001c01d800700120184032803900960c4426890d50b8637b2025c061095a060c004800700c2019401c864b03ba053c0068629206a3e142d1820700ba057c35440398dbe197c0ee804b00b213043ce803880cb002435e40618012197c00381dd095a054435e817d043a012c7e5862904aa00fc6fd8198809744a44b68973092e12cc39d873d1e0e1a7c4ad865b125224ec07b88e0808b01c47954039906e23f2008c8dd00422392005c92711fe02d44af4007801219e4003804b0016012c0088433000e02e401c4011808a0024003804b0cda00e40be80c101b644a4008806502ea32e42d5806100d9019600484a9009605f489480c1000e19b401c80db002220a431684ad02f612a40cf8065080e3edc0b340dba25225d4478895f092a12cc39e80199e1e0062060c04b000e002c0048007009600e420e8949017312a41d98561040901e601988fc807300e4004867880cf00844ad4039800e012c01c800b9f9604a4022843309ba405402a800b19720c5c31c819303e101161e88fca80730024003804b02fa25cc0089129095a01e474988290b5218b401c84330ac21e346d2804480730024003804b02fa25cc0089129007205d42d5806700c202e201cc4ad000e012c254817d001244a43368973002201e4414862d00ca00040058151077e173c0f4817b024e101c05c8f7109b6133c2ab825b0c460b040d980250342423c01a8039042217ac03e81e7048e1b6435b8197187e06140e38ed08173423c03681a10f56179c108406589520ecc3c6806508223e2c3c34079800e0024025817d12e6004489484ad083a2524035800b020e0dc43ff862d0f1a0112008c2d30021016647f8965126a1df44a1404b8096001c33684ad030602e402c85e71eea058c65d4059833e060c0ea805900f2030485b8d59049e1f341398f2503be06ea060c19f1f6e075402c800f011e1e3a05cc009000e19b435e404b800e0024005866d02fa012c2f386bd1eea32ec3f18f650211012e0be81510cda012c35e819f00b23edc036810903661d3465d8d1b216e064a019c923016a256a00cd0771e09004616b8918800f00440038033095a01ac02a8f29025a07c2008c3d1000f00cc00384ad01c204343394007800e00cc256806b00d217ec1dd80190f961e4c0058d3b01f23db407d812d0ce6444c37280110836105c1a780da80230ce419a86be800f001c01984ad017214dc00840b9800e00cc00484ad025a02e41d487a712d902e629e87cb0ef1001e01984ad000e3f2c09e87cb030618ec3bc848b025a19cc11a81ef01820b7405c4007806612b400381d3025a1f2c1084007895a001c01940119c8a1f0a003c1d50f56067c03680110f2634ec09c800682cf01b402b90e2827b029c151813d1fa104ee31c8dee817302e431c801f0d521b1205ccdef014e059a025c1d5033e1af2019c0090cf212b40a88033009605f405c8ffd00aa01b400581b303e219cc2e48629041214442c6801f039a074c09d40b9809604a425680b8809700cc254815102fa32e47fe804b041a08242888f2508be000c10181e10b1a19847a341e18b4213842bd404b80aa3412019c4a9001212b40bd8fcb02fa04840939129006604f41d386730b9201b402581090dfe05c446f84191c85012e219804a806712a40bd8127024205f40a884ad057a07840ef81b30ce60e9c1b181a1001201ac01990951292084404b8661043e412c1d986e91c8109fe2d88c3884d7300c59a85bb1871) (ReplayFast.packedGroup 6 0x12cc39d8f07150a1cf434f8f5b036219b417a816683631a7c3258425092e1e8c62a8903120a093c888810f121a19b430e8ab904ea15b47bb410f8e4e1a7c212846b075e03bc1b490e506ce0f2a02ec2e308d6125c21284b30e763c1c5428019008a0174087801913e6125c2ee898c821f11ac24b842509661cec7838a85066e43341248a9c80bb11ac259873d0d3e071c0dd81b111b6083c48a401985c6125c212846b095e1cec7838f5b0e7a0064150805d021e09464f782a313a1043e24b842508d612bc3a086930e7a1a7c39d8f07011217a4155866b0b521204087405d85c6006424b842508d612bc39d8f07150a01745ce82e715ed0176171801904a20a8424b842508d612bc39d8f5b1e0e1cf402e89ef05ce0a8c4ca405d892e109423584af0e7a1a7c044847907420da4072805d0f6e2d8a02ed08b0c3a0172150c46b0542125c212846b095e1cec7ad8f070e7a00ec17887a311d60bd615188e485e324bc151892a854325b4173892284a3145c00cc66d05c6006424b842508d612bc39d8f0704a21cec7838a85136a1cec7838a85066e2e82128ca85127d006673a81510032077431482510b26064c0c881c91e85094612880b880330b8c2358019092e1094257873b1e0e0a844cd4019892e109423584af0e7a006419b83b480330bc44b8801911d90bc6212849711da1e8c49842e3808a028216fcb9f184e1bac53742bd8ca61cea158ca6f03fa2cda151c64906b216b4797876f07260fdc15886f085433d244e8429f85b207fa14dc29b14e50926235829f08621cf434f8c550492083c56e429f8b7a30a214dcb3b185607f616a81fe834316b477741079e1e172a022c1fd0342041c5f48107148e041c0228be312a2031c5e3429993fa0cec164815d14820394146c61d211508e64bd8c67143d07f60838be8838727146338b4e808b041c5f48045034305f424b8007020e254455790cd138901160838be9020e19b424b81a10e763c3400385cf008a084c0fe8a471f7e070c49b41fd8e76041c0228ad7148d070e5bf88730af22a4a0d0c1fd0969041e0e18107034208e414689f5052f022c23590cd18aa111c351871506da15f461c428d8116125c16d90cd0e7a1c4c4f7857d21b2274211cc1a1020e001c56f800715b2263416d873d0d3e1cec78380070bd20aac3b78abc834308e408381a108d60114146846b12e6125c25a873d0d3e3154476428d8c96001c4888917092e12d439d873d1e0e1a7c0d88285120a196c485428582a23f2c09482579fd2089473e42398a2e041e08381c382fa0682083c66d020d06c646d8c671205041e0038107092a125c0d8410788d612d439e869f020e177462a89f2820f041c88b8972820f070c08341b1958227541e18c0c8353170433341a1834208e414241a18362068439e871308d606a412b808b0afa428452a4257800e068450241a98352068453640a7837a3ea411981e5014e18ec2e141b191fa06860d881a9000e01140d0873b1e1a12647df873d0e2611ac12b828d1716091c1ac83b6851b1d043b88693051a022c2be823d019e0a4e2ec80a90b5242ea146c73b1eb63c3456080b120b205bc2d48111037a35dc55042578e821a4c6038adb0162022c06641a18e76011456b873b1e1a12647df81a108d6095a0d8c1a90e7606c44b94259837a42cc14f81110e662e5a0d8cf0d09323efc783804515ae24f484d8938835311ac0d481b10e7a3c3c336800704b106ce24b8a050e4629c20d8c66d03621cf4787800704b6011439d8f0d09fe3c3424c8fbf000e2b5c5c485dd152906c639d8f0d09323efc33680450e7a3c3c39d800703662b5c0d841a9988a12640d4428588d606a60d484b484cb000c009425b9876428c56f425994e2428c5024247848e2a7a12bcba3188e2e1a0bbc49902ed068639d8f0d034109266338c551515091e6238a9484731264622421f892e10d4332421182fa29d20fdc6b518aa2b820f8c17d14dd05de214877c80c3052c0bb90be808b011458681fb008a07c40308be883fb11b45f34061841a01841e98007095a0e9c5e2817d1fe207f2030c20d00c2253c0be81d9047223e436a894a841b11bc4e241f183e201145f441f1808a07ec106846d07a607c2106c46f11c605f44aa88f90042252a103c5750b950816094854883fb03145228a3f11f227f411e80b31c1d07ee02281fb03fa292c0be804503fa25540038bcb156614b44e441fd808a25441e98bc683f7011416a81730c7a02d44a541f18cda2f220f3c17d11fd07860be8a70839705f450240a388522b12022c1cb0146001c02281e1167a2a0437a8b1c83c3249448085dd092a24720e5c0a3008a001c2358497096a1cf47878b39214629fa0ddc4b70e7a1a7c0dd41c7920a1c8c4a041c3931a0cdc56e41bb98aa1c8c47741b392e2428c48241b192ea428c48b4045814601140be800703621254622873b1e1a3c1c3318f490e6223fa0d8c46b14aa06c416a807902e506c6235863d13fe1d1452b4107922625c41e188ec808b001c0518107008a125462280b30e7606c44b94107808a125462281070e7a25cc0d7c69f04c906a624a849714b106867df8b9c833f10b451c41658c3e04140b2418581fa041400a416791d63154488413d847a15f40458854827302fc45c40a588522fca046c0a511e2023448b40a38cda)) (q (ReplayFast.packedGroup 6 0x94200bc46f05ae3a4c2dc85b52072173c317828d12ba005c128428d892e173c8688c0904a3125c23784b30e7a3c3c749864902960b340188657073a0f5206cc46f181603641288429084a10b414b861d014227ac5d540d988de302c16b84ad01b20a342148425085a086c149829785ce2fb2149c46f05ce30143228ba8851b125c2378e9321a200fa06cc46f181612b41288429084a10b406d821b01b22afc13fc6451545094616b846f1d2616bc12840d985ce2b0a00bc2d70c920764164846f0296246c749903900621cec39e87470b6a18d42bf837f0d3e0e7400b80d902b9099e0098b5084bf122430e8ab907660df47ae425b84fe302a0efc1df0f3109462dd8c02849b11b423789a88493197c1798e80847311bc23489dc843b2afc86989d2841f30644fa8a7715bd083656e90d313e5080e0478ba0840327dc2a089d483ff27dc57090d312e907ee21684b683f317d40c584970cd60e342dc8610838f092c1678266838716cc2db85e28377363c36441b38c3a27aa0d8c1e51e8906be1c3838905fe0d7c00a41898b3207ba01ec48d215200f20b8c2b504a60a520b3c18903160dfa09ec2cd07e5030e061831881f70bac21f876c81870f0429d903d0465025e163854a80bb01740098be8811f109424b82d30c6a030c220882880bb01740be80450026023c5ec8425092e025c220846f018626ba04bc01301161cec7838a8516f9023e171805d027a03ec0be8013041a004c5f181510c96022c39d873d1e0e1a7c1748097049e4444047816712a22f3c5578a771389059e009803b1619023e55c861d0ada09d41018f7680bb004c022805d17b2004c2128497011e11040b880c31455023e14f808b057a28aa02ec0fb00ba004c5f18425011e0ba485387a0811f004c58686b10026291a02ec167027a03ec009805d035e0834047829f01161cec39e8f070d3e0ba411c8a0d00760a620d7ca45138611bc14f413d827a06bc87e413d827a06be0be81ae827b011400980fb0c56022c39d8f07150a1cf4787869f027a26bc5bf8b7b0d6a1c843da82e900fe2a4c2b98f2b15dd04f600980fb008a18ac045873d0d3e1cec78381b1138e2f94633813d05d22d4401d8b0e8363004c045873d1e1e1cec78381b105d2172c045873d012e093c557803b174e264a0d8c69f1386319c1078b4c835f004c07d8045035e11b48758be517b6045c77785ad179106be00980fb035e06c414f8a45053e004c045873b1e0e0ba45068a490e7a3c3c2e589fd03ba2a14515814f092e011401d8a1f058e19f42b98809001a06cc16041b1808a01d40d7d0fd00260b8c14f8a4681f719b407d417182362df2061ca850232030a07dc5ff01f5059e022807481f7004c5f480fb0026011403a829f02fa291a07dc0fb0cda43f200bc64905ae40e4379862f0c66005a09ecab1217e254a07dc01305c619b404b80fb1389043e0f1801481f7022c39e873b1e0e2fa45428be7041e2df204bc08b0e7a1a7c0e1408f93920a7c4bd408b8926119202ec04501fd00660fe8922802f09342664013802600640be808f012e11ac022801900ea25cc02e8517002e0b7c539846b084a124c258873d0d9a07fc78882af055603ec54f40178c9611ac212849309621cf439386cd029e093c7f4909f03ae005c5048a6f14be022c2be823d03f206546a5909704e5005e2358425092612c439e86cd0e761cac7868cc503fe045c155810f01f62b1c00b8a80821f045c24982b1182a005e00b8258812f011400c807512e60174047817d012e11ac212849309621cf43668a8f16ce28a409e81fe812f11ac212849309621cf43668adf14e630e411e857d01160b0c78181fe811f0064022807500ba19b42358425092612c439e8f0f04b50176022801900ea023c02e851702ce025a02ec045003201d4047846b0926109461c8b6b0b4a30ec325805c811f11ac047817d08d600ec14d408f8cda124c21284b30e7a3c3c61d8b6b058e19642b9880900bb01745d18f11011b05f4539405d89261094259873b1e1a05f4539829b18de02a40064019808a25cc00c805d13ea0a5c56f405d811a01744f4899109261774047405d80ba19b40fd408f8cda27da02ec69f0e7a10c4615401988d625cc06d8425092612c439e869f003201744fa847901ca05c202ec42504bd0066235897301b6109424984b1035e1cf2009c01902fa043c02e8013008a01d416d873b1e0e2a14235829f1466011403a846b053e0b6c0478a170e821dc42128a6d140a08f4045857d05264312009c10f008a004c03a82db0e763c1c5428f5b0e7a11ac14f8497036228c41518a548363192c03a814f092e06c40ee800d043a06ce12a812f064d06c614f808f142d059e0b18170821f19b4009407181e601c2061c63507f9004e0be846b008a01d414f8425036605f40098516811f0b9c536401380ba011403a846b092e1094259873b1e0e2a1414f80c3146600ec0ee873d1e1e1cec7ad846b14e2289416386590ae63cac404820b011e003400980a91e8616a41008a54818711ac03a842501850176022807508d60a7c0be88fc8033017417180191cea059c08784250cda11ac24b84b30e763d6c78382510e79043e2358497084a12cc39d8f07150a433454d842508d6125c25990cd0e7a043c34f847901ca0e84545828d1589059e2358497084a) (ReplayFast.packedGroup 6 0x12a40b5815104260d2419e806b0662005419480d507761bf4857822508360d5c072862d072a0e64293805103ea3952028c051028e0c4c3838697023a0a0c334820e83eb39847288e5b09ea175489d41d381b601340ba80b782a212a4325825d001641a4093828502fa12b405b81d3047e2ec471084b7054207d47188ed507221c2c77141f5807240f40fa423f8c960ecc7cb861d15720dcc34141f59762388425b8d9d1b423b5439d82a1071e12541c88ee31e723cc420883ad047211220e9d0690912192c2548151209610f41af825f020a063a05bc25d001641a4325828502fa06cc05b823f03ea074403581d3045a3f0c7d5423f895241a4244864b02a2102c18b846706be0d740c785c3017e06946a5823083eb028c191825d001641a40a88753031e3f0c0f190dd045a346c79881cd005b3b9c03e8edf1c82147c01684f703e902de83484890c960544825835f00d6063a026c4ad009a0ea2037c7490b32007a026c35101b605f412e800b0c960a1415e81b3014612dc150832309520abc244836502d6054410982eb068a0ce4035818f00de078c1af879921ba119c03f837b0b520eb4178804d1c5a38644368e04809b0bd424a84b70e7a1a7c39d8f5b1e0e036c1779129009a0e3c05b868f20521b74382823f0626448429588f085e33ac474e8ea30a0639a2177c4b70e7a0bbc17a838f05e20bce25b873d0d3e0bca17acec51db621b473942f38472203c10742f185e208f45ce42f19306439454f42eb8912192c0a881a5031e078c3cc82c106f609b41ef42dfa252159440782ab11c2216449d42bd8c960abc12e800b050a0af2051c65f01460f848678058857b097400580bb1d0a12a412e800b017a12b41d482bd06720b6e2548413082e0ee41dd8db9006e066215ec1431f1a018e0318412855f12b41a783a885431cf434f8bef13a20cec55e420f841e25ca124c22d1e723cdc29d81608443078c3cc420387662a0a005c00b051a005c101421d9462172c4fc4203884a0b6c16a90c711e503fe39d84b6816b080c61d403f9466023c53940338db6088200ec66d0c55004e1b280128017005c07f800b05bd00463228baa80170a3400b803f002e0a34022866d0066087415e846d001625241b8864502060044478400b85aa126423884b3016a0074005421d808a19b400384991ba21aac786869f0e7618f423681fb043a00845e080e703fd087610e8bad01cf040c1b84033851a19b415080e7006502d616a8471016a3c4449c4033851a0b5432f803308e1039e33682a109323744786873b01ce42c201fc517095a060c1798499007e110c23482af049216c41f8424992ae3fc45f9403f807e09241f0847f095500fe16a90b108e202d4005803f102d0ba61b8826f13d50b9e6ea801e83e7011420e8eb303e6067a16fc28d002e0b6e47e8a7305af0f4c52a42cf88de0b9a15ec95d004225d2158c2b117e10a86236846905420ac60108c1a855f2fb40108c14855b11bc23489da8547431c33142a188da11a45f8429b8c62184214cc42505310a361468ae885330a6469b428d802e0a3200ec01d0e750a667b58842851b12b40c1828d0cda285c59c846d053219b459c846d09320a6c57b824f05421cec3c4838d224a35ac58f42a19e2e2cea14dc46d05c90a6653f80db053e2cea14bc46d08d22c82146cb351246285c59d8287818e2c620f9c48305ee0ecc4f5855505fa185c0a484e2802f005c574801700ba07cc146828702fa036c14684b70e7a1c9c59d899b011e11bc57b824f174e2ce418884e90c0e417c58f4287850e248a146c42516510a1e0be84b70e7a1a7c4cd90d314fd07ce0be80071336248c53f90cf1631061e06881f3030d09fe31a8b4284a303e44954223a19e2d4a030c9a9130244c44d24017802e088c498817d00c22dac5b182e708de269a030c17d01b62dac2e784250cda2da403089a68447005c0be893106162a3c4d590cf16ad086e2ad82f8832f11740cb41f9936a277408c8287084107de0d390fe832f120c22783ea831710743ca90f881cf3bec1f040d99396434455a40838a5a2b7a030c2d708de20a4749862f0c6616d40304065884612ba00bc01700ca05f447683d313a101960be89f4802f005c02e846f00ca0c6c4b9406580ca19b41e9852d0106109406d8ade810717242378efb0e763d6c36883d3016614b4244864b092a0544256808301b2001c18884390c2a096c1cc8e2f06ae3ca40bc8efc81b302cc296849515b6065c56385b10eb60ab4155822281070f4c30e8ab9062215cc56d81970b62216a032c05d00ca25cc2dd8f490f421c5c16b846f095a022c749821b12e2197c322894880cb145c2378efb0e7a0f4c2968adf1876165c7824017802e0172030c49708de12cc39e869f21a24084128401781b219b46058365095a005c21280db0436020c030895d085210b44ab8645128901860ec82c905ae125c32485cf08de434c043823700c21a74351869f00ca062c78386cf0e7a19a426a81f70a4a17dc2da84fd09d61d7c2c181f91919020e55f8429085a09fc55a401785ae125c32485cf08de052c7499039096616d42dc873d0d3e3c3c00b80db051a1f044ae890b059a00c437b86b51e32195c2bf808301ce17cc149c4cd0c421bbc1ad8e82851b125c23784b30e7a3c3c34f815721a2087416686570be6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c00384ad003a19b40ba800107de10e40d585cf02a200940158049044a070468d814903a217ba024c25d001608bc15a83ef0926303c4ef84b30e761cac39e84ad08723a9c7608e5f1dc63a34027852900fa07e2015c0bd02a217042f082290456346c01c821b0321009612e800b000200740d58007017a05d4256866d07de19042498c0f13be12cc39e84390b9e0544109839f0bd617b42f280c30072182411281cd038201b41548d1b1baa09ec22d8025003e181c277819d0d723f94122824121a200aa003c17d003a09740058001000e014464a83ef095a303c21c86410b9e0fbc7108ec11cbe3b9c02483f91daa1dac0618e8d064615843b48ede80a30974005800702f6115c225801d03560e7c2f585e521ba08c415a8d330286069474a8810800f000424983ef003a19b412e800b03560144017800707da33fc7e1809d04ee181c60784ad0872277c259873d1e1e1be4476832112e1014600083ef003a0974005839f005e10ba026cdc30649011e0e781bd0d9608ca01ac5590abe007a016c76b049208ca00ec05d003a00b4256825d001600d47248199026a1874339403580020fbc60784ad0872007412e800b02f205f401d8151098a00b412b80a9092619cc3208489096e1cec1508f5b006a346c160821506ae0d741cc85a9045e07040c4801e806b122405e80a902a20ad40f28225006a066480d804707be09dc06f846706ae0dbc1ca8e8d1cbe3b9c1848734808f12243ab861b017e011c071827120c1011e22e8f1507120d141814035834a00d47d5402d82ea007600083ef04ba002c0b584ad007605f400e817b192a19cc3208455005a392430e8ab905ba04d445c818b0b16007c14a851b0382078c1198015013a0e94034843b0752182437c8e8d1c421dcc6f9402d84ba002c00e817b089600041f78c950c8212b4339817d00760d9421c8c0f096e1cf434f8051056a094c11682310ed606fc2d48f370c120a541ef826d04de116c0e8804d008e01fc847846f22420c8c340802d068a0bd476783f91cb9014612e800b02f61164225845500020fbc64a8641095a19cc0a8849f0582078c02881c103de04e42cc816080a30fbc607825d0016325425b873d0d3e12b421c86410ce6084c11985a90b8614c429d80370c120274026865d04ee039408480d5008e11bc0ae805105560b242b2891680a311bc0ad80cb0102021470f80051c11013622b8e7b1e9a0d141d4401d84ba002c00083ef095a00bc003801d0ce618741e38276805f093c33f81bd1f5208cc0f1877f0941007600083ef04ba002c0be803b07da3f0c00382770c0e00041f78c0f04ba002c2568673003a070411984b70b520a84023802f08de12dc39e87270d3e0b7c179905f1719011e1f78c0f05e626d2017c3ef181e433c23784b70e7a1c9c179905f152d00760a8849f017e09da003c2b502650006026801d000e0114254825d001601340a8802f017602f405b80011f2e0d740ba8e49033204140d281351f56187c30b81911efa007a017c045000e120c026825d001612a40a8805100023e5c1af835d031e041417f8f5d0c3e185c0d4801e80573c3c34f815e800f013412e800b008a001c25484ad00c6011c05e8175005e00ac21e81851f1601da015c25d0016001c0be804d008a028c33689df095a018c023802f01fa1254259873b1eb605d405e80bb01520d9425485cf0646158403583310332406c1dd90af01ca02b416d830701823b7c6f9839b1d8e1474015894c815b277c259873d1e1e1a7c39d8f07000e0d2419e8387083615cc31680ad03fe20a415582d302ba26da056c9df0cb20aac165866915bd01f634f90d3174e2b72023c04d04ba002c022817d000e3f2c07e849520d2049c0d484ad00c6028c33689df09520544023843d1f0236746d08e211daa0e3c1c88e831dc60eb42f08411007218fc1138d1a808f19b44ef849509661cf434f9069000e173c10983230ac206cc7538e211dbe011c476811d00fe090c110807d034a063a023ce211d4e125437c80cb015a048482e860709e609ec02381cd1d1906ce33683490ac2277c259873d0d3e001c0a8806b031e078c11090dd045a346c03f85bf0bbe066c0e685190c0e048408e88ec8243277c259873d1e1e1a7c090815f841a44944c64121a1a61ad456e406389520e7c2f685e5087a00046998285007240f40e0806302ea048486e8231002a0ad40d28143855209ca08ec6b52242245207ec0a30cda277c15084b3092e302a017c66d049e0814094828502be18e46c5845108c605240178388809b0b8c02680a0816f10cc1b8820301f901461d990690242049c254815108660ba44f5820305fa127c30b801f036a148a026c51702a212a412e800b01b6013405b80bb017a0474325828502fa028c25b873b05423d6c0288175028606cc7c584170a66018a0d9c175030b02f416d903d0071050e0ba84950952097400580a90912192c0c2814300c60c1c199839b0ae216a41ab849d0dfa0e1405f90f3033106160ba825d001602f405d80a909520b6c183806b0ae200541ab86fc80a30544254825d0016036c02680b7017602f408e84ad00a210f208ec64b030a097a07ec0fd0029014620e825d0016036c02680b70c9612240be81b3096e1cec39e873f05423c1c7ad869f0d3612540e983530646107405e80bb0152) (ReplayFast.packedGroup 6 0x36c48b40338016005c4b9817d006619b44fb838301b60102019c00b12e600cc0be8017008a036c605808313e9011602e84ad09260e0c21289f113aa12dc11d80b30b621cec862885b1eb601fc2b9808080832b848678c0c8067002c00b817d016e00cc77d80a5096d00ce39e825d0d3e1c9200cc17d001700640058a168033002c00c82d7001629ca00cc8fd001739d405a800b1246006416c8b3908da003c58c40199676002e00c80db00ea00cc2158f0d0e761aac7878045016a002c020802103f6019c2368051224a137c5d5406788563c3439d804100423022020cc3b0a82302a019c06712e5006602080b5003210ac03e811b00423c3439d849b0d5a1a1435786d3015e0b5424c842503fa045c220846d07f600cc56e407d83fa11b461d4033846e0764019404187de006421580af1e1a1cec00580ad095a017432185d100fa43e421d8e20803302d400c8970801702d40058041012a0a5c23f8b11051a00a458d4095816a002c02083d3012a0ac423683e1216102562158f0d0e760252020c041051a2cf40148b22808310ac786873b012a306c2a08bf2801702d405d800b017a0a3448f8041124902f60108654817725944ba800b005224d205bc46f08d2278205ac66d015b02b450b80b7016a02b416b40b7815a29ca05ac8fd015b02d459a80ad016e02d414340b7967602d605680b507a63fc460140b5987202b421586af0d0e02bc24c863d088633d460540ad9246019c4b780ad01b6245c1bb895e815b1094151895e813b02a405c405b80b601cc7e2409589320e32048c90304a224ca026c04d15b902160ee8f2b05761e02040cf270b62169a00cc46d003101f61cf90f9096d01de39d8f0d0d422e72032c42503da124c032406f92fe13c44fa4063890606ba02fcc0f0375002e12e800a80b7024c0ef4055894a15e2028c913157a11fc56f404d809a25c2027c8fd219a25fa026d0cf1811012651d8a3d0a9a28da023c95f12de03e44ba404394de172c53a403fa1960572017cac7219e2fca016c5ad043d00ae32d8a54803b141c0b4400f816205ca003c46d08de27ca000c00104ba00ec005400180ba001c007846d00560074212842d00ea000425580e707010006000802d005e040c1b8894908fe2eaa017c65f08fe0f82016c19f073e07ca00ec02b1b86003c236825d001600b424c84b30e761cf4787802f15ae093c0a78adf224a181c00e834303c6160400a402f801e00b4017846d1e222e8a017c46d1e2224fc23f8b86805b0004539825d001600b4127802b1b86053c007846d0002125c259873d1e1e28148928607211600741a181e3002a41f43458e6e805b0004539802d077e003c236825d0002125c259873d1e1e281440c8a3305964494169803114aa3a4c41484f90aee16dc14d402d800229cc007846d000e0d942e78001092e12cc39e87410e7e3c3c386869b14ba281440c8a330596449416980311d2620a42b985770b52149404a8755005a28e401783c900860cba017d0ab028d00b61cf85610bdd003e003866d0056003c2128429003e01d40738c16804b11a460b400f800e003c015802504ba002c25b866d0e762b5c61d40258cda009460b8103016a01d41b8801f06e200b427d8f0d177a1cec0fd402d974a250425e8b88804b11a4214866d1e222e944a0847f1811007e2168bbc801f001c336800114e1001e02e8007095a00040c1825d001619cc66f80911b862ae430e82dd213e003c02a8170800f12b4262801f000e000412e800b03061cb46e180471f0a00ba00fc4ad0ce6131412e800b0002060c3968dc3003e06fc0e0804f128e013400781e5017d007e00380a1181e007c0548001096e1cec7868c6f007d007e0008007014212b412e800b0306370c33986410262303c21c8947005a08b430482b5003e003c13b806902c60ea437c8e5f0d8e24fa00fc25d001608cc0008025022e046400f88f4800f09740058001000e12b4339802b029e0124027c6050456070468d849d00dd0126003802b04ba002c25684c50ce612246e180011f0a053c02a80151fee01b40f181691a360b04307826f03aa14242c58034805f017c0878fe88057000473a400784ba002c053825d001612b40008183128e370c33980070a12003c1a181bf0466410402d8069087a0f3c20b4007895a19cc12e800b0c3618540038231046607040b04007895a19cc30a861b000209740058183098a16a4808802f000e04440158eb31dde12aa017c227037e0c92003c22d000e0ad40b081d50a7609c420b90af051210f2015c6150c3612b412e800b0e5a00040c18111004a03843c24025800216a430d825d0016185400381d504e20a3c03f84b700561cec24a8f0d004a23f4777911a804b1d04349873b1e0e033401280d2805712dc39d8f071e1a2fbc234802b09da0432015ca59101e28b2012c0b1003e29b432d8a72803f2e7411e89f8803b093c7f4800304e9001e119822d0a620582000c05d000e093c00083ef04ba002c5508175005d001e003801d04ba002c00083ef0c821bec00f81751c9206640828165034a06447d5822f03820524173401f8352007c0a48025045a08c42df819b0c3e069c4c54025856a07dc0b0401f8bc208c411982b503ca14dc285801e800f05f4003817504ba002c00083ef02a200941278257053a0d1c2a4402584ba)) (q (ReplayFast.packedGroup 6 0x24163846d00ea022c39e8f0f0cae181c39f869b0e763c1c00b8425006215cc005805d0006006c014800f003a05f424b8001095a0c9c08880471472007e0648aa50e02065a00ec17d14b9003e00480170016000c02e801b001e11b423f85cf0016084c028889700a9003e012800908da0b9449f40098012000c33681e080130024001866d0016017400d8017001e007403a8025005601745d0801f00ae2b72015c2d90cda31fc6044025802e1ac4005401d8cda002c07a86b11741003e001801700120b643368c09004a003a004c0030cda25c2001c017092e0174001865108da00a41638009084a10b403a80db02fa007401584b50e7a3c3c32b860713d601244fd402b8dda44c4500401d8012109406d805d00ea10b400182c708da010400b849708fe00740158035173a2ea4153824b007900d6236913105ca091a015c017000611b4020847f0012109406d802917da11b4172802a803b002421280db00ba01d4001846d0082005c24b800b006a00747aa403584fa11b423f802917da00ae236847f092e44c4021400980060b1c014846d0082005c24b805d001612cc018873b0e7a15cc7838f0f04f2195c306860b005600d40be8013043a01b40044013892e12cc39d8f071e1a1924009814d05b231fc4168ad1214a30f40b380ab022614942b38292806b00ac005805d00060b1c00b80310ae609e424b846d09661cf4787873b1e1a03d4278817d043900ae00182c7002e002c02e80310ae609e40148041092e11b4259873b00ba002c01582d918fe0a7c03a801d17dd00ae0e5913102fa29b2001c01700ca000c212842d00ea036c0be802b006a2e7412582a700ba2b645368045177100f601e84fa806b002c3588a6c80570194001842500ea05f406d8041002e00d4216805d00a6067c5198a05054e092c01582c30f2e0062029c05d018e2e1c55e80571755011627d82c3007b0a0400c403580ca000c02e842500ea0ecc0be80db083a005c000800b0d62067c53889eb0c2606f4638803506ba0d44269400994da0b4c004400382fa000c020801714da0b64004cc7f1805000e0018041096e1cec783801702fa01b425b873b1e1a031c27d8b8680070194001800b00ba005c02084b70e76007400481cb047a002c05380a908e500767838f0d091620b456890a5187a02a408885a90c5a251c1528053086e0072001c06502fa010400b8075037229c40058017096e1cec783805d02fa01d400080030372281411e803d083e0112032c04100ca10a4609817d0852005c75980c717dd01960be806514da019403384b70e763c1c00b806d805628ca033c065002e297425b8497001603cc39f869b0e763c1c193811102810196020801705b231fc25b873b1e1a13ec00586b1170d010e00586b1152901060be8017001623f420c8eef022a1ac449f401986e23f344f54017802e00644b9804101ee05f4005805d003600a460c8a73058e11b402e805118161504058873d0e823c3c34986570cb2181c4f58381030d0106236817d14e60a646054019802e0b1c014846d0ca2017400c804100ca03dc06d817d00da3c0425a873b0e7a3c3478786570c0e27ac033913100862e7c1458c0680cf2aa454f8f1114110196163846d0926022c39e8f0f0cb215cc032913100ee07c2032c00b00ba09e40be80648083006400b846d0ca2250c02084251e22079a00cc017058e00a4236865100ba006403380f701b605f40368f01096a1cf43a08f0f0d26195c32c860713d62b7c8988043180e2eec058842d030d01b660a8ac7063e44c2033c46d0ca2017400583ef0926022c001873d1e1e05f4032913100860a64603406594120a64560404780ca098c0a040198ca225bc020846d00ba002c1f7808b00061cf40838916802f005c3368c3a802f25cc00b8019174a084412582a700ba122c27d81770d563c3460d86e30e7607ec25b8bc1084a0bdc06d807521c22b844f580e50586132a00cc01900ea05f45398499001601741708047071a07ec5df8adf18322e8c02bc9eb06e20b0c153824b09f6181c7e440478e763c3427d8ba28033109425b873b1e1a2e8c27d808c802f145c61c801700ea05f4539800100160174170803d09322b7c605823d0031005e61c808d084a12dc1f7800100160174170803d008e08f400b4047801601741708ade8007053c0ee86291a76026c7958085041214440e48003052a3d0c0a9812f079e42ca022c3ef092e002c19381bd03aa109402b804506a601b2022c327037a3a9c0758fd106a2075200cce6b0cda122c0de81d504b204ec282863b1e82058401a834b06a208bc2b484b8802f1d043b8873b1e1a002c24c81bd03aa09642a38551043100460ee8629032207743148f43039209940c9820a8017011400c80111632002c06d818c8017002c00b801100320e0c4cd40458022248a019c1c3026d0046019804507a6011c336801900ce109431580db085a017405189d100223022033c019001600cc02283d3002e125c4e8838321a2036c55e40478066011400c83d313a20b3c60140458066002c00b8019092e44a425a873b0e7a3c1c34f8f4920fe2392019c00b002e01740198651005225cc00c804501b618ac023806720fe191434f873d03f615045d740678ca208044ea89910e8202cc11b869301a1011e01789e0808b0e0c4fa4041808e) (ReplayFast.packedGroup 6 0x774038c05d1f51016633f81bd00ba0162037c009054e00e201ec07b020100ce0448cf88003000401e803280db01747e5406b800e00e2028c04300a2003a033c02500cb19b402240638d561ab437382911fc619ea030c1b70b0a005202ec1bd00ba0ad412a822f030619fc0cc80370bc23cdc0358f4080bb1ea45504059845a06c4119403d81de00f202bcb190b5a2cea02ac1b71ae60052029c00b02fa00c2028c01f109e009a027c0070059000600089d8809b0004597404980020caa023c0011fdd01160008c32808700045ef404180022e6a01fc001145d00f60008b58807300045b0403580022b4a019c001134500c600089ec805f00045c2402d800225a2015c001161500a60008b14804f00045984025800230b200fc00117fd00760008be080330b2423040119bda004400c8011057607746f6801d0c52064200ec5931f71004605c8073003a053c012801f0a1a0042012c01d030219ca00fc5730b26009c008401da09202e200cc1dd1ece3caa00bc59717f9003e0008c3480170004535400980022e62003c00102a9000e60080018002001c00480170446000c0038a8a8007007400c801f0006001c007800b0cda093406d8267053e023c2cb8a2700262d1200fc01d001e19b4003801916d900760018007001e002c336824d01b626ac02e829f011e165c4bb899f00272024012400f800e007424b800f003e00a400990cd1511004e014800f0026007c0038c91151500a600780190025007e00780130ca2001c49780190121003e00e8497002611b432880070006002c256806101b6017441b8425011e25dc4cf8151001d00760098007000624d44d58b6719222a3c00cc0db084a00e2009c007001600242378013092e00645b28933219a2a3406d8837084a023c5138b4516aa037401640198026125c0048007002e00648668a8a8033004c24b800908de001c001800b095a036c02e80290b3e109413f8f2b096620a403f81ac802f001c4984013800e2daa007c0171e8616a406e821e8013001c00189a6800f0024007841d000e11bc009849700ba109406d862b0062120c1d9804d027a153a009c00709560e04212805d0c56191461d4007883a000c02c89f5084a125c06d805d131a0b0c00389f3085a44c44dd89ef073e274432784e68013003c004866d002611bc00e8497219641fa009c00300b227d421280db00ba279c4c682c3085a26ec4da824b054e00f437080188013192c007841d003e125c00980db00560174244802f00620b7400440318006028a017c967219a3a22015c0130c96003c20e800300b2121402e82dd13ce00261d9800902a204a4254846720760d7431d809e803f003c015801d89560e0401782c5084a017400e849518150076237801d06e2039401f401d92ce43345674013884a003e01984970f4600cc0078035003e007424b804108da12cc39e82c71e1e195c31580db0c16183439f869b0e821a4c01883bf000623b44da898d00260a9c0a281110f22061a00ec035003e00cc020846d092e12cc39d8f0700060072020c00313e5007e3bd801e8073002c06d82bf1235007e01c846d058e003c01a802b092e12cc39e8f0f0cae182c306873b1e0e00c41df8003001623b40098327003e04a4315401f87de00e4236800f0056125c259873d1e1e000c16380310ae61cec7868041131a081c4f7805d0016195c303873f0d363c1c25683270222011c00f89ba8027125c259873b1e1a000c037801312fd010602e80030016036c404802500dd00e6001803513e5005e0ee86290392163c4048016806b00cc24b80350f46000c336803901fe00f616984971e0e19ac4f785ad13a100e600189b4806b00cc24b87a30cda00cc001800913de000c00584b70e763c1c4e880dd1e5d00ce3bd802a805f0e0c06d402b800627d2014c64b0b3e005e0128182801f000c00789df002e125c259873d0d3e41fc00189dd001e000c00b840513e500960a881dd1e560b0404c809304aa06640d18014802f003c00b80030e120e0c06d87a3092a3034014802e802f000c4f0802913ed003e0078497002e00943d180db000600ac2349129136219b416982ad096e1cec783876f01b100ae336800f092e005c3d1800313de125c259873b1e0e000c4da865b13a100961c18003096e1cec783801d950a26d200bc00f092e1e8c00b800f096e1cec78380db092e000c00580a1131a1ac41938129009d005e1c18003047201741f780170cda000c085800f11da0fbc00184ad0872277424b84b30e7a1c9c00183af01e601c41e589ef131a181c176823d0e3d005e001800b095a077418890d51f5240743d490b2801f1d0c0018724801339d4001c17d0002000c512800f00060004004801d002e000c000866d16d10076236847f16a5005e007800900060004512800300022d8c0638b52801f000c00089308013000c0008b6a8007002c02e8003005601d40be801d004a003c00482c7002e11b400d8a33140a23f440c8a5505a60a9c12585410aca1cf43a087ff0dc63c3c349870d0c62006432b8659033e28e43068033030e0e4406b402b804a003c00b80f502fa28ca00ec00f001200a400e4025801e00241638017005211b4005800300ba125c00e817d037a009452a85410e761cf47838f0f064e195c32c812b0246181c2b9850713d6018c2f68038804b))) (q (q (ReplayFast.packedGroup 5 0x7c0238ce50d5a1b9c35786870d56003c058814d0032173c03386470022084c001800700de00e41638009006a092c09f8115012e018c07480f10522076c2d4800500f100060be803100d6003423d8c670d461a4c34e814b0c8e0004001807b000e01bc0048035001e092c159808705a60dfc0f580d28023000c00e400d80ca0062001c0030002060c00c8011001a005c69d83b11f9e073415a829d0e9e39ba006c019000600040c1872d002201446f681dd001a170431482608023000c0008183004a00643218010800700a400c85cf00ce001c0118039058e060c03786471a760ec400d8fcf01ca065401381d70006071c0a6800a8007000c01f4029801200642e78007004600e4125806f03d2002c007801f0086011c18281151f3602c41bc86ad00fa22dc3738fdf0521008e003806f0032173c033864702fa01ac01882c51182052c23d800f00121a7415982d3049606541bf81d71ebe012a00cc023001600040be806b04ba19cc018801900d5008e0b580230305004600880c4804b19bc3368023804a055c029801f018e003a00ac05704d5004e168816c800700bc0108040800305f4000800300ba06f4038866d217632540f18125023e005475f80368007000c00e802c800700040be807680030004016867302fa016402840018ce600a4000848500060f7c012801317fa016c2e481b7009208d401181c50a6601843d38069075100a6016867302fa016400ec00f003e00d463a8026800705f4018802d00d60b140018089003a04b4021401d809a00d2001c04d006a05f4018802d0102056435187150d261a747838573008a0094096802b1f9602e4050801d006600a407d80031b6900ae012802d02fa00c4054805d009e08ec01580330051013e067802c809b00b40be8031010e0b242b9804d0d461b3c2fc80270cfe01740de83cf04650136018808108c100760158f210039000e0598002809342e402a400180920094027817d02160004016804d00be10e471c823b047a00d40398026809b00940be802d00da01342e48e3b0476009a024c06502fa00c402780010ca201246a34081806203b403540598cda016200cc06f01da002412580190102003a00cc2c50d3a1b84290801904d2010c2b5803481030094783865b003d01de01680450061012e025802d138200c40358c67003e1a8c037871500ee15cc019804280c7053408a828b05a2018a03ec00b001e010c00f83590d8500f623e83b320ce00f4233407b859a0b2c4c640798736111c1cb4075842e01e202bc0570b5e096a022c66d00d601d4013804511821a74783801f1e92003a03bc8091c06082a03ac15700e7) (ReplayFast.packedGroup 3 0x5bc009862b02222e8c6fd8aa10172006c12a82b7057200140004011802e007c4e88c0b1fe22c640058aad0021007e010800b003d008600b80c713ea2b7c648800b0021007e00b8c0913a2324455e4019802e003427f80210d562cd434f8aad19362b62008c017181200445384017802e25cc4ad800911fa1ac433a401792e600344b6800911fa005c00c401d801a300a00dcc3b183214046188b6a803306844ad4017927e045447e4011818e30ea007c97f08a629c2000c03d000100363388000801719bc000400982fe0002003c4bf00010016263800080070604000c02d0002000c008800b0d62003a001c0010016)) (q (ReplayFast.packedGroup 2 0x2c00b800d0002295453985ad000e031403a8005142d001e00b800114e629c452a897f0d321e6c348865b146600ec51280ed001e15cc795807f013a0332000c017003e004406380b1094627d4003800b0001001e00b800d018a005459d80058b9208ec7084001802e001c61d86a717d2077434c86ab18de) (ReplayFast.packedGroup 1 0x9001a0004536800313de007461c8019001630da000c003002e00044bf8005140a32440058a70800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28210 : (runProg 6 (evenMask 217) (s28210,get4 s28210 0) p28210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [12] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h40 h60 h64 h68 h72 h76 h80 h84 h96 h103 h124 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4196,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1127,Z5215,Z1127,Z1127⟩,⟨Z2221,(R (R Z5831 u103 103) u127 127),Z2221,Z2221⟩,⟨(R u113 Z2934 113),(R Z7083 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z249,(R Z4586 u127 127),Z249,Z249⟩,⟨Z1364,(R Z5430 u127 127),Z1364,Z1364⟩,⟨(R u109 Z2358 109),Z6120,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3328,(R Z7544 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z503,(R Z4799 u72 72),Z503,Z503⟩,⟨Z1761,Z5545,Z1761,Z1761⟩,⟨(R u49 Z2531 49),Z6376,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3642⟩,⟨⟨(R u96 (R u80 Z819 80) 96),Z5089,(R u96 (R u80 Z819 80) 96),(R u96 (R u80 Z819 80) 96)⟩,⟨Z1969,(R Z5679 u127 127),Z1969,Z1969⟩,⟨Z2754,Z6556,Z2754,Z2754⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4246,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1169,(R Z5239 u103 103),Z1169,Z1169⟩,⟨(R u12 Z2246 12),(R Z5856 u127 127),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z2993 u124 124),(R Z7145 u40 40),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4644 u103 103),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R Z1409 u92 92) u95 95),Z5464,(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u45 Z2396 45),Z6156,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3454,(R (R Z7652 u40 40) u88 88),Z3454,Z3454⟩⟩,⟨⟨Z551,(R Z4820 u72 72),Z551,Z551⟩,⟨(R Z1817 u103 103),Z5570,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),Z6428,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3697⟩,⟨⟨(R u84 Z921 84),(R Z5119 u103 103),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z2073,(R (R Z5705 u60 60) u124 124),Z2073,Z2073⟩,⟨Z2781,(R Z6603 u40 40),Z2781,Z2781⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4360 u60 60) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1223 u20 20) u32 32),Z5278,(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨(R u45 Z2298 45),Z6032,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7265 u40 40),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4708 u127 127),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R Z5487 u103 103) u127 127),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6214,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3498,(R (R Z7705 u40 40) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R u12 (R Z587 u4 4) 12) u16 16),(R Z4847 u72 72),(R (R u12 (R Z587 u4 4) 12) u16 16),(R (R u12 (R Z587 u4 4) 12) u16 16)⟩,⟨Z1855,Z5592,Z1855,Z1855⟩,⟨(R u113 Z2616 113),(R Z6468 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3761⟩,⟨⟨(R u84 Z969 84),Z5160,(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z2145,(R Z5788 u127 127),Z2145,Z2145⟩,⟨Z2820,Z6648,Z2820,Z2820⟩,(R (R Z4017 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4414,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1322,Z5298,Z1322,Z1322⟩,⟨(R u109 Z2324 109),Z6076,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3198 128),(R Z7371 u40 40),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4756 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5508 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2515 113),Z6268,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3563,(R Z7798 u40 40),Z3563,Z3563⟩⟩,⟨⟨Z696,(R Z4885 u72 72),Z696,Z696⟩,⟨(R u109 Z1917 109),(R (R Z5644 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u84 Z2673 84),(R Z6514 u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3811⟩,⟨⟨(R u93 Z1077 93),(R Z5177 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2182,(R Z5810 u127 127),Z2182,Z2182⟩,⟨(R u128 Z2871 128),Z6927,(R u128 Z2871 128),(R u128 Z2871 128)⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5221 u127 127),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2225,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2225,Z2225⟩,⟨Z2952,Z7100,Z2952,Z2952⟩⟩,⟨⟨Z262,Z4608,Z262,Z262⟩,⟨Z1370,Z5439,Z1370,Z1370⟩,⟨(R u109 Z2363 109),Z6130,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z7571 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z507 u76 76),(R Z4804 u72 72),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1770,Z5553,Z1770,Z1770⟩,⟨(R u113 Z2551 113),Z6386,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5096,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1974,(R Z5685 u103 103),Z1974,Z1974⟩,⟨Z2764,(R Z6572 u40 40),Z2764,Z2764⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4314,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1190,(R Z5246 u127 127),Z1190,Z1190⟩,⟨(R u12 Z2255 12),(R (R Z5860 u60 60) u124 124),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2997,(R Z7149 u40 40),Z2997,Z2997⟩⟩,⟨⟨Z300,(R (R Z4662 u60 60) u124 124),Z300,Z300⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R Z5472 u127 127),(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨(R u109 Z2421 109),Z6180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3460,(R (R Z7661 u40 40) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z557,(R Z4826 u72 72),Z557,Z557⟩,⟨Z1826,(R (R Z5574 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z6436,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3710⟩,⟨⟨Z926,Z5125,Z926,Z926⟩,⟨(R (R Z2081 u72 72) u103 103),(R Z5764 u103 103),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2787,(R Z6610 u40 40),Z2787,Z2787⟩,(R Z3982 u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4382,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1254,Z5283,Z1254,Z1254⟩,⟨(R u45 Z2312 45),Z6048,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7312 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z352 u103 103),Z4716,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1508 29),Z5495,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6228,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3505,(R Z7742 u40 40),Z3505,Z3505⟩⟩,⟨⟨Z618,(R (R (R Z4865 u60 60) u72 72) u124 124),Z618,Z618⟩,⟨(R u68 Z1859 68),(R (R Z5614 u60 60) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2649 u60 60),(R Z6476 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3765⟩,⟨⟨Z980,(R Z5164 u127 127),Z980,Z980⟩,⟨Z2156,(R Z5794 u103 103),Z2156,Z2156⟩,⟨(R (R Z2837 u103 103) u127 127),Z6664,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,(R Z4036 u72 72)⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4434,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1330,(R Z5302 u127 127),Z1330,Z1330⟩,⟨(R u45 Z2330 45),Z6084,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3234 u64 64),(R Z7505 u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u12 Z462 12),(R Z4763 u72 72),(R u12 Z462 12),(R u12 Z462 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5518 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2519 113),Z6284,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3581,(R Z7803 u40 40),Z3581,Z3581⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4895 u60 60) u72 72) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1943,(R (R Z5650 u60 60) u124 124),Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z6528 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3823⟩,⟨⟨Z1095,(R Z5182 u127 127),Z1095,Z1095⟩,⟨Z2186,(R (R (R Z5815 u60 60) u124 124) u127 127),Z2186,Z2186⟩,⟨Z2878,(R (R Z6974 u40 40) u88 88),Z2878,Z2878⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4228,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5228,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2236,(R (R Z5844 u60 60) u124 124),Z2236,Z2236⟩,⟨(R Z2970 u60 60),(R Z7114 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z282,(R Z4620 u127 127),Z282,Z282⟩,⟨Z1381,Z5444,Z1381,Z1381⟩,⟨Z2382,(R Z6138 u40 40),Z2382,Z2382⟩,⟨Z3393,(R Z7608 u40 40),Z3393,Z3393⟩⟩,⟨⟨Z512,(R Z4809 u72 72),Z512,Z512⟩,⟨Z1788,(R Z5559 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2555 113),(R Z6402 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3665⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5101 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1996,(R (R Z5695 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2772,Z6580,Z2772,Z2772⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4332,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1198 u88 88) u95 95),Z5254,(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2269,(R Z5865 u127 127),Z2269,Z2269⟩,⟨Z3012,Z7165,Z3012,Z3012⟩⟩,⟨⟨Z309,(R (R Z4683 u60 60) u124 124),Z309,Z309⟩,⟨(R u29 Z1475 29),Z5479,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z6192 u92 92),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3465,(R Z7667 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R Z561 u76 76),(R (R (R Z4835 u60 60) u72 72) u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1845,(R (R Z5578 u60 60) u124 124),Z1845,Z1845⟩,⟨(R u113 Z2602 113),(R (R Z6452 u88 88) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3729⟩,⟨⟨Z936,Z5131,Z936,Z936⟩,⟨Z2107,(R (R Z5771 u60 60) u124 124),Z2107,Z2107⟩,⟨Z2797,(R Z6620 u40 40),Z2797,Z2797⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4390 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1286 93),(R Z5287 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3158,(R Z7324 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z4726 u60 60) u124 124) u127 127),(R (R (R Z378 u4 4) u16 16) u40 40),(R (R (R Z378 u4 4) u16 16) u40 40)⟩,⟨(R u29 Z1565 29),Z5499,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),(R Z6246 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3536,Z7756,Z3536,Z3536⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4873 u60 60) u72 72) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u68 Z1863 68),Z5623,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6484 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,Z3774⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z2166,Z5800,Z2166,Z2166⟩,⟨Z2841,Z6678,Z2841,Z2841⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4466 u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1353,(R (R Z5310 u60 60) u124 124),Z1353,Z1353⟩,⟨(R u45 Z2334 45),Z6093,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u96 Z3310 96) 128),(R Z7531 u40 40),(R u128 (R u96 Z3310 96) 128),(R u128 (R u96 Z3310 96) 128)⟩⟩,⟨⟨(R u12 Z473 12),(R (R Z4767 u72 72) u127 127),(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1735,(R Z5524 u103 103),Z1735,Z1735⟩,⟨(R u49 Z2523 49),(R Z6356 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3595,(R Z7813 u40 40),Z3595,Z3595⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4901 u60 60) u72 72) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1954,(R Z5664 u103 103),Z1954,Z1954⟩,⟨Z2731,(R Z6540 u40 40),Z2731,Z2731⟩,Z3829⟩,⟨⟨Z1108,(R Z5189 u127 127),Z1108,Z1108⟩,⟨Z2197,(R Z5821 u103 103),Z2197,Z2197⟩,⟨Z2893,(R Z7001 u40 40),Z2893,Z2893⟩,Z4176⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4241 u60 60) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1155,Z5233,Z1155,Z1155⟩,⟨Z2240,(R (R (R Z5851 u60 60) u124 124) u127 127),Z2240,Z2240⟩,⟨Z2989,Z7130,Z2989,Z2989⟩⟩,⟨⟨Z292,(R (R (R Z4638 u60 60) u103 103) u124 124),Z292,Z292⟩,⟨Z1402,Z5449,Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z6148,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3433,(R (R Z7641 u88 88) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z522 12),(R Z4814 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1812 u103 103),(R (R (R Z5563 u60 60) u103 103) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2574,Z6416,Z2574,Z2574⟩,Z3680⟩,⟨⟨(R Z905 u20 20),Z5109,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z2001 u40 40),(R (R Z5699 u60 60) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2777,Z6592,Z2777,Z2777⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4340 u103 103),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1205,(R (R Z5274 u60 60) u124 124),Z1205,Z1205⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R (R Z5870 u60 60) u124 124) u127 127),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3041,(R Z7231 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z323,Z4696,Z323,Z323⟩,⟨(R u93 Z1495 93),(R Z5483 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2461 u16 16) u40 40) u64 64),(R Z6202 u40 40),(R (R (R Z2461 u16 16) u40 40) u64 64),(R (R (R Z2461 u16 16) u40 40) u64 64)⟩,⟨Z3491,(R Z7671 u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4841 u72 72) u103 103),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u68 Z1851 68),(R (R Z5584 u60 60) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2612 113),(R Z6460 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3756⟩,⟨⟨(R Z960 u20 20),Z5150,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 Z2121 109),(R (R Z5783 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2805,Z6634,Z2805,Z2805⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4404,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u93 Z1299 93),(R (R Z5291 u103 103) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2320 109),Z6068,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3182 u64 64),(R Z7341 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4732 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1569 29),(R (R Z5503 u60 60) u124 124),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z6260,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3546,(R Z7772 u40 40),Z3546,Z3546⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4879 u72 72) u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u45 Z1873 45),Z5633,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u84 Z2664 84),(R (R Z6502 u40 40) u92 92),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3797⟩,⟨⟨(R u29 Z1044 29),Z5173,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2177,(R (R Z5804 u60 60) u124 124),Z2177,Z2177⟩,⟨(R (R Z2864 u40 40) u64 64),Z6692,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩,Z4122⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4578 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1358 u94 94),(R Z5423 u103 103),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2338 45),Z6108,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z7540 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z491,(R Z4775 u72 72),Z491,Z491⟩,⟨Z1750,Z5530,Z1750,Z1750⟩,⟨(R u49 Z2527 49),Z6366,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3632,Z7846,Z3632,Z3632⟩⟩,⟨⟨(R u80 Z759 80),Z5063,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1962,(R Z5671 u127 127),Z1962,Z1962⟩,⟨Z2748,Z6548,Z2748,Z2748⟩,Z3848⟩,⟨⟨Z1118,Z5210,Z1118,Z1118⟩,⟨Z2209,(R Z5826 u103 103),Z2209,Z2209⟩,⟨(R u113 Z2921 113),(R Z7012 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4198,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1128,Z5216,Z1128,Z1128⟩,⟨Z2222,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2222,Z2222⟩,⟨(R u113 Z2939 113),(R Z7087 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z255,(R Z4588 u127 127),Z255,Z255⟩,⟨Z1366,Z5434,Z1366,Z1366⟩,⟨(R u109 Z2360 109),(R Z6122 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,Z7550,Z3331,Z3331⟩⟩,⟨⟨Z504,(R Z4800 u72 72),Z504,Z504⟩,⟨Z1762,Z5547,Z1762,Z1762⟩,⟨(R u49 Z2532 49),Z6380,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3644⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z5090,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1971,(R Z5681 u103 103),Z1971,Z1971⟩,⟨Z2755,Z6560,Z2755,Z2755⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4247,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1172,Z5241,Z1172,Z1172⟩,⟨Z2247,(R (R Z5857 u60 60) u124 124),Z2247,Z2247⟩,⟨(R Z2994 u124 124),(R Z7146 u40 40),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4648 u103 103) u127 127),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5465 u103 103),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u45 Z2397 45),Z6160,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3455,(R Z7653 u88 88),Z3455,Z3455⟩⟩,⟨⟨Z554,(R (R (R Z4823 u60 60) u72 72) u124 124),Z554,Z554⟩,⟨Z1818,(R Z5571 u127 127),Z1818,Z1818⟩,⟨(R u49 Z2579 49),Z6430,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3703⟩,⟨⟨(R u84 Z922 84),Z5122,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R (R Z5706 u60 60) u124 124) u127 127),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2782,(R Z6604 u40 40),Z2782,Z2782⟩,Z3946⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4364,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1224 u20 20),Z5279,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u45 Z2299 45),Z6034,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7268 u40 40),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4711 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1505 29),Z5490,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u128 Z2478 128),Z6216,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3500,(R Z7725 u92 92),Z3500,Z3500⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z4848 u72 72) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1856,(R (R Z5595 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2617 113),(R Z6470 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3762⟩,⟨⟨(R u84 Z970 84),Z5161,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z2150,(R Z5790 u103 103),Z2150,Z2150⟩,⟨(R (R Z2834 u103 103) u127 127),Z6654,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R (R Z4018 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4416,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1323,Z5299,Z1323,Z1323⟩,⟨(R u109 Z2325 109),Z6078,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3209 u94 94),Z7390,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z455,(R Z4759 u72 72),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5509,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2516 113),Z6272,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3564,(R Z7799 u40 40),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4886 u60 60) u72 72) u124 124),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R Z1920 u103 103),(R (R Z5647 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2675 u124 124),(R Z6516 u92 92),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3813⟩,⟨⟨(R u93 Z1082 93),Z5178,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2183,(R (R Z5811 u60 60) u124 124),Z2183,Z2183⟩,⟨Z2872,(R Z6951 u40 40),Z2872,Z2872⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4222 u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5222,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2230,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z2230,Z2230⟩,⟨Z2953,(R (R Z7107 u88 88) u92 92),Z2953,Z2953⟩⟩,⟨⟨Z263,(R (R Z4611 u60 60) u124 124),Z263,Z263⟩,⟨Z1375,(R (R Z5440 u60 60) u124 124),Z1375,Z1375⟩,⟨(R u109 Z2364 109),Z6132,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3341,(R Z7576 u88 88),Z3341,Z3341⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4805 u72 72) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1784,Z5554,Z1784,Z1784⟩,⟨(R u113 Z2552 113),Z6388,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5097,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1975,(R (R Z5686 u103 103) u127 127),Z1975,Z1975⟩,⟨Z2768,Z6574,Z2768,Z2768⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4316,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,Z5249,Z1193,Z1193⟩,⟨(R u12 Z2257 12),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z2998 u124 124),(R Z7150 u40 40),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z302,(R (R Z4663 u60 60) u124 124),Z302,Z302⟩,⟨(R u29 Z1468 29),Z5474,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z6184,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3462,(R (R Z7662 u40 40) u88 88),Z3462,Z3462⟩⟩,⟨⟨Z558,(R (R Z4830 u72 72) u103 103),Z558,Z558⟩,⟨Z1832,Z5575,Z1832,Z1832⟩,⟨(R u49 Z2589 49),Z6440,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨Z927,(R Z5126 u127 127),Z927,Z927⟩,⟨(R Z2082 u72 72),(R (R (R Z5765 u60 60) u103 103) u124 124),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z2793,(R Z6612 u40 40),Z2793,Z2793⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4384,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1255 29),(R Z5284 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2313 109),Z6050,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7313,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z356,(R (R Z4722 u60 60) u124 124),Z356,Z356⟩,⟨(R u29 Z1509 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2490 49),Z6240,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3506,(R Z7743 u40 40),Z3506,Z3506⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4868 u72 72) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u68 Z1860 68),(R Z5616 u127 127),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6478 u88 88),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3767⟩,⟨⟨Z988,(R Z5165 u103 103),Z988,Z988⟩,⟨Z2158,(R (R Z5795 u103 103) u127 127),Z2158,Z2158⟩,⟨(R (R Z2838 u103 103) u127 127),Z6668,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4442,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1341,(R (R Z5304 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u45 Z2331 45),Z6086,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3235 u64 64),(R Z7508 u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z465,(R Z4764 u72 72),Z465,Z465⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5519,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2520 113),Z6288,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3589,(R Z7804 u40 40),Z3589,Z3589⟩⟩,⟨⟨Z724,(R Z4896 u72 72),Z724,Z724⟩,⟨(R Z1946 u40 40),(R (R (R Z5651 u60 60) u124 124) u127 127),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u113 Z2713 113),Z6534,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3825⟩,⟨⟨Z1096,Z5183,Z1096,Z1096⟩,⟨Z2187,(R Z5816 u127 127),Z2187,Z2187⟩,⟨(R u128 Z2880 128),(R Z6975 u88 88),(R u128 Z2880 128),(R u128 Z2880 128)⟩,(R Z4160 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1148,Z5229,Z1148,Z1148⟩,⟨Z2237,(R (R Z5847 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2978,(R (R Z7120 u40 40) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z283,(R Z4624 u103 103),Z283,Z283⟩,⟨Z1383,Z5445,Z1383,Z1383⟩,⟨(R u45 Z2383 45),(R Z6140 u40 40),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3395,Z7614,Z3395,Z3395⟩⟩,⟨⟨(R u12 Z513 12),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1789,(R Z5560 u103 103),Z1789,Z1789⟩,⟨(R u113 Z2556 113),(R Z6404 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5106,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1998 u40 40),Z5696,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2773,Z6582,Z2773,Z2773⟩,Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4334,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1199 u88 88) u95 95),(R (R Z5255 u60 60) u124 124),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2270,(R (R Z5866 u60 60) u124 124),Z2270,Z2270⟩,⟨Z3016,(R Z7207 u40 40),Z3016,Z3016⟩⟩,⟨⟨Z310,(R (R Z4684 u60 60) u124 124),Z310,Z310⟩,⟨(R u29 Z1483 29),(R Z5480 u127 127),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6196,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3467,(R Z7668 u88 88),Z3467,Z3467⟩⟩,⟨⟨(R Z562 u76 76),(R Z4836 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1847,(R Z5580 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R Z6454 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨(R Z957 u20 20),Z5132,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u109 Z2110 109),(R (R Z5776 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2801,(R Z6624 u40 40),Z2801,Z2801⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4392 u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1287 93),(R Z5288 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2317 109),(R Z6060 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3179 u64 64),(R (R Z7332 u88 88) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z4727 u60 60) u124 124) u127 127),(R (R (R Z379 u4 4) u16 16) u40 40),(R (R (R Z379 u4 4) u16 16) u40 40)⟩,⟨(R u29 Z1566 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),(R Z6248 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3540,Z7761,Z3540,Z3540⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4874 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u68 Z1864 68),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6488 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,Z3793⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R Z5170 u103 103),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2170,(R Z5801 u127 127),Z2170,Z2170⟩,⟨Z2844,Z6680,Z2844,Z2844⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4477,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (R Z5311 u60 60) u124 124) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u45 Z2335 45),Z6096,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R (R Z3311 u124 124) u127 127) 128),Z7532,(R u128 (R (R Z3311 u124 124) u127 127) 128),(R u128 (R (R Z3311 u124 124) u127 127) 128)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4770 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1736,Z5525,Z1736,Z1736⟩,⟨(R u49 Z2524 49),(R Z6360 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3596,Z7825,Z3596,Z3596⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z4902 u60 60) u72 72) u124 124) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1956,Z5665,Z1956,Z1956⟩,⟨Z2734,Z6542,Z2734,Z2734⟩,Z3830⟩,⟨⟨Z1111,(R (R Z5190 u60 60) u124 124),Z1111,Z1111⟩,⟨Z2198,(R (R Z5822 u103 103) u127 127),Z2198,Z2198⟩,⟨(R u49 Z2895 49),(R Z7009 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R (R Z4178 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4242 u60 60) u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1156,(R Z5234 u127 127),Z1156,Z1156⟩,⟨Z2241,(R Z5852 u127 127),Z2241,Z2241⟩,⟨Z2990,Z7133,Z2990,Z2990⟩⟩,⟨⟨Z293,(R (R (R Z4639 u60 60) u103 103) u124 124),Z293,Z293⟩,⟨Z1406,(R (R Z5451 u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2393 45),Z6150,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3434,(R (R Z7644 u40 40) u88 88),Z3434,Z3434⟩⟩,⟨⟨Z531,(R Z4816 u72 72),Z531,Z531⟩,⟨(R Z1813 u103 103),(R Z5564 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,(R Z6418 u40 40),Z2575,Z2575⟩,Z3682⟩,⟨⟨(R Z906 u20 20),(R (R Z5112 u60 60) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z2002 u40 40),(R Z5701 u127 127),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2778,Z6596,Z2778,Z2778⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4344,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1211,Z5275,Z1211,Z1211⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z5872 u60 60) u124 124) u127 127),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3045,(R Z7234 u88 88),Z3045,Z3045⟩⟩,⟨⟨Z340,(R (R Z4698 u60 60) u124 124),Z340,Z340⟩,⟨(R u93 Z1496 93),(R Z5484 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),Z6206,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3493,(R Z7674 u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u12 Z575 12),(R Z4842 u72 72),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1852,(R (R (R Z5585 u60 60) u124 124) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R (R Z6462 u40 40) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3758⟩,⟨⟨Z962,(R (R Z5154 u60 60) u124 124),Z962,Z962⟩,⟨(R u109 Z2122 109),(R Z5785 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2807,Z6636,Z2807,Z2807⟩,(R Z4010 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4408,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1304,Z5294,Z1304,Z1304⟩,⟨(R u109 Z2321 109),(R Z6070 u40 40),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3183,(R Z7354 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z434 65),(R Z4753 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1659,(R Z5505 u127 127),Z1659,Z1659⟩,⟨(R u113 Z2512 113),(R Z6262 u40 40),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3547,Z7777,Z3547,Z3547⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R (R Z4880 u60 60) u72 72) u103 103) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1894,Z5639,Z1894,Z1894⟩,⟨Z2666,(R (R Z6504 u40 40) u92 92),Z2666,Z2666⟩,Z3799⟩,⟨⟨(R u29 Z1050 29),Z5174,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z2178,Z5805,Z2178,Z2178⟩,⟨(R (R Z2866 u40 40) u64 64),Z6704,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩,Z4124⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4579 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5424,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u45 Z2339 45),Z6114,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3325,(R Z7541 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z492,(R (R Z4776 u72 72) u103 103),Z492,Z492⟩,⟨Z1752,(R Z5531 u127 127),Z1752,Z1752⟩,⟨(R u49 Z2528 49),Z6368,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3633⟩,⟨⟨(R Z776 u95 95),Z5064,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1966,Z5676,Z1966,Z1966⟩,⟨Z2749,Z6550,Z2749,Z2749⟩,Z3849⟩,⟨⟨Z1119,Z5212,Z1119,Z1119⟩,⟨Z2211,(R (R Z5827 u103 103) u127 127),Z2211,Z2211⟩,⟨(R u113 Z2927 113),Z7029,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4186 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1131,(R (R Z5219 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2223,(R Z5833 u103 103),Z2223,Z2223⟩,⟨Z2942,Z7088,Z2942,Z2942⟩⟩,⟨⟨Z258,(R Z4592 u103 103),Z258,Z258⟩,⟨Z1368,Z5436,Z1368,Z1368⟩,⟨(R u109 Z2361 109),(R Z6124 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z7559,Z3333,Z3333⟩⟩,⟨⟨Z505,(R Z4801 u72 72),Z505,Z505⟩,⟨Z1763,(R Z5550 u127 127),Z1763,Z1763⟩,⟨(R u113 Z2549 113),Z6382,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3645⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5093,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1972,(R Z5682 u103 103),Z1972,Z1972⟩,⟨Z2757,Z6564,Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨Z1186,(R (R Z5244 u60 60) u124 124),Z1186,Z1186⟩,⟨(R u12 Z2249 12),Z5858,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R Z2995 u124 124),(R Z7147 u40 40),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z298,Z4656,Z298,Z298⟩,⟨(R Z1412 u95 95),Z5466,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u45 Z2398 45),Z6164,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3456,(R Z7656 u88 88),Z3456,Z3456⟩⟩,⟨⟨Z555,(R Z4824 u72 72),Z555,Z555⟩,⟨Z1820,Z5572,Z1820,Z1820⟩,⟨(R u49 Z2586 49),Z6432,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3707⟩,⟨⟨(R u84 Z923 84),Z5123,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5707 u127 127),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2783,(R Z6606 u40 40),Z2783,Z2783⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4368 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1226 u20 20) u32 32),Z5281,(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨(R u45 Z2302 45),Z6038,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R Z3051 u127 127),Z7285,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4712 u60 60) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1506 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u80 Z2479 80),Z6218,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3501,Z7734,Z3501,Z3501⟩⟩,⟨⟨(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R Z4860 u72 72) u103 103),(R (R u12 (R Z590 u4 4) 12) u16 16),(R (R u12 (R Z590 u4 4) 12) u16 16)⟩,⟨(R u68 Z1857 68),Z5596,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2626,(R Z6472 u88 88),Z2626,Z2626⟩,Z3763⟩,⟨⟨(R u84 Z971 84),(R (R Z5162 u60 60) u124 124),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z2151,(R Z5792 u103 103),Z2151,Z2151⟩,⟨(R Z2835 u127 127),Z6656,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R (R Z4020 u72 72) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4418 u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1327,(R (R Z5300 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u109 Z2326 109),Z6080,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7493 u40 40),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z459,(R (R Z4760 u72 72) u103 103),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5513 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2517 113),Z6274,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3566,(R Z7800 u40 40),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4888 u72 72) u127 127),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1924,Z5648,Z1924,Z1924⟩,⟨Z2681,(R Z6520 u92 92),Z2681,Z2681⟩,Z3816⟩,⟨⟨(R u93 Z1083 93),Z5179,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2184,Z5812,Z2184,Z2184⟩,⟨(R u128 Z2874 128),(R Z6960 u92 92),(R u128 Z2874 128),(R u128 Z2874 128)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4223 u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5226,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2233,(R (R Z5837 u103 103) u127 127),Z2233,Z2233⟩,⟨Z2964,(R Z7108 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z267,(R (R Z4612 u60 60) u124 124),Z267,Z267⟩,⟨Z1376,Z5441,Z1376,Z1376⟩,⟨(R u109 Z2365 109),Z6134,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,(R Z7605 u40 40),Z3385,Z3385⟩⟩,⟨⟨(R Z509 u76 76),(R Z4806 u72 72),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1786,(R (R Z5556 u60 60) u124 124),Z1786,Z1786⟩,⟨(R u113 Z2553 113),Z6392,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3656⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5099 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1976,(R Z5692 u127 127),Z1976,Z1976⟩,⟨Z2769,Z6576,Z2769,Z2769⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4318,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z5250 u103 103),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨(R u12 Z2260 12),(R (R Z5863 u60 60) u124 124),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2999,Z7153,Z2999,Z2999⟩⟩,⟨⟨Z307,(R (R Z4664 u60 60) u124 124),Z307,Z307⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2435,(R Z6186 u88 88),Z2435,Z2435⟩,⟨Z3463,(R (R Z7663 u40 40) u88 88),Z3463,Z3463⟩⟩,⟨⟨(R Z559 u76 76),(R Z4831 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5576 u127 127),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨Z929,Z5128,Z929,Z929⟩,⟨Z2083,(R Z5766 u103 103),Z2083,Z2083⟩,⟨Z2795,(R Z6614 u40 40),Z2795,Z2795⟩,(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4386,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1278,(R Z5285 u103 103),Z1278,Z1278⟩,⟨(R u109 Z2314 109),Z6052,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7318,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R (R Z375 u4 4) u16 16) u40 40),(R (R Z4723 u60 60) u124 124),(R (R (R Z375 u4 4) u16 16) u40 40),(R (R (R Z375 u4 4) u16 16) u40 40)⟩,⟨(R u29 Z1510 29),Z5497,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u49 Z2505 49),Z6242,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7744 u40 40),Z3528,Z3528⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4869 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1861,Z5621,Z1861,Z1861⟩,⟨(R Z2651 u20 20),(R Z6480 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3769⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5166 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z2159,Z5798,Z2159,Z2159⟩,⟨(R (R Z2839 u103 103) u127 127),Z6674,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u72 72) u76 76),Z4444,(R (R (R u68 Z189 68) u72 72) u76 76),(R (R (R u68 Z189 68) u72 72) u76 76)⟩,⟨Z1342,(R (R Z5307 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u45 Z2332 45),Z6088,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u96 Z3305 96) 128),(R (R Z7514 u40 40) u92 92),(R u128 (R u96 Z3305 96) 128),(R u128 (R u96 Z3305 96) 128)⟩⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4765 u60 60) u72 72) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1712,Z5522,Z1712,Z1712⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3591,(R Z7808 u40 40),Z3591,Z3591⟩⟩,⟨⟨(R Z745 u16 16),(R (R (R Z4898 u60 60) u72 72) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1948 u40 40),(R Z5652 u127 127),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3826⟩,⟨⟨Z1099,(R (R Z5184 u60 60) u124 124),Z1099,Z1099⟩,⟨Z2188,(R Z5819 u103 103),Z2188,Z2188⟩,⟨(R u128 Z2883 128),(R Z6977 u88 88),(R u128 Z2883 128),(R u128 Z2883 128)⟩,Z4162⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4239,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1153,Z5231,Z1153,Z1153⟩,⟨Z2238,(R Z5849 u127 127),Z2238,Z2238⟩,⟨Z2979,(R Z7124 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z290,(R Z4636 u103 103),Z290,Z290⟩,⟨Z1386,(R Z5446 u103 103),Z1386,Z1386⟩,⟨(R u45 Z2384 45),Z6142,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3399,Z7625,Z3399,Z3399⟩⟩,⟨⟨(R u12 Z518 12),(R Z4811 u72 72),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1791,(R Z5561 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2557 113),(R Z6408 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3675⟩,⟨⟨Z883,(R Z5107 u103 103),Z883,Z883⟩,⟨(R Z1999 u40 40),(R Z5697 u127 127),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2774,Z6584,Z2774,Z2774⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4336,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1200 u95 95),Z5270,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2279,(R (R (R Z5867 u60 60) u124 124) u127 127),Z2279,Z2279⟩,⟨Z3018,Z7212,Z3018,Z3018⟩⟩,⟨⟨Z320,Z4688,Z320,Z320⟩,⟨(R u93 Z1493 93),(R Z5481 u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6198,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3488,(R Z7669 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R Z563 u76 76),(R (R Z4837 u72 72) u127 127),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u68 Z1848 68),(R (R Z5581 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2604 113),(R Z6456 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩,⟨⟨(R Z958 u20 20),(R (R Z5135 u60 60) u124 124),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u109 Z2115 109),Z5777,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2802,Z6630,Z2802,Z2802⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4396,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u93 Z1292 93),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2318 109),Z6062,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3180 u64 64),(R (R Z7335 u40 40) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z406,(R (R (R Z4728 u60 60) u124 124) u127 127),Z406,Z406⟩,⟨(R u29 Z1567 29),Z5501,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z6252 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3542,(R Z7769 u40 40),Z3542,Z3542⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4875 u72 72) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1865,(R Z5630 u103 103),Z1865,Z1865⟩,⟨Z2660,(R Z6496 u92 92),Z2660,Z2660⟩,Z3794⟩,⟨⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R Z5171 u103 103) u127 127),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z2175,Z5802,Z2175,Z2175⟩,⟨Z2847,Z6681,Z2847,Z2847⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4558 u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5312 u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u45 Z2336 45),Z6102,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z7537,Z3318,Z3318⟩⟩,⟨⟨Z476,(R Z4772 u72 72),Z476,Z476⟩,⟨Z1737,Z5526,Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6362,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3613,Z7835,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4903 u72 72) u127 127),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1957,(R (R Z5669 u60 60) u124 124),Z1957,Z1957⟩,⟨Z2736,Z6544,Z2736,Z2736⟩,Z3843⟩,⟨⟨Z1114,(R (R (R Z5191 u60 60) u124 124) u127 127),Z1114,Z1114⟩,⟨Z2199,(R Z5824 u103 103),Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R Z7010 u40 40),(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R (R Z4179 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4243 u60 60) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1158,Z5237,Z1158,Z1158⟩,⟨Z2242,Z5853,Z2242,Z2242⟩,⟨Z2991,(R Z7137 u40 40),Z2991,Z2991⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5452,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3451,(R Z7645 u88 88),Z3451,Z3451⟩⟩,⟨⟨Z538,(R (R Z4818 u72 72) u103 103),Z538,Z538⟩,⟨(R Z1814 u103 103),(R (R Z5565 u103 103) u127 127),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),(R Z6420 u40 40),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3684⟩,⟨⟨(R Z907 u20 20),(R Z5114 u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z2067,(R (R Z5702 u60 60) u124 124),Z2067,Z2067⟩,⟨Z2779,(R Z6601 u40 40),Z2779,Z2779⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4356,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1217,(R Z5276 u127 127),Z1217,Z1217⟩,⟨(R (R Z2294 u76 76) u124 124),Z5935,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7240 u40 40) u92 92),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z343,(R (R Z4699 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1497 93),(R (R (R Z5485 u60 60) u103 103) u124 124),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u128 Z2469 128),Z6208,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3495,(R Z7680 u88 88),Z3495,Z3495⟩⟩,⟨⟨(R u12 Z581 12),(R Z4845 u72 72),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u68 Z1853 68),(R Z5586 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u113 Z2614 113),(R (R Z6464 u40 40) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩,⟨⟨(R u84 Z967 84),Z5158,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z2133,(R (R Z5786 u60 60) u124 124),Z2133,Z2133⟩,⟨Z2810,Z6640,Z2810,Z2810⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4410 u60 60) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1307,(R (R Z5295 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u109 Z2322 109),(R Z6072 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 Z3195 128),Z7355,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4754 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2513 113),(R Z6264 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3550,Z7789,Z3550,Z3550⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4881 u72 72) u103 103),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u109 Z1905 109),(R (R Z5640 u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2667 84),(R Z6508 u92 92),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3800⟩,⟨⟨(R u93 Z1070 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2179,(R Z5806 u127 127),Z2179,Z2179⟩,⟨Z2867,Z6912,Z2867,Z2867⟩,Z4130⟩⟩,⟨⟨⟨Z244,(R (R Z4580 u60 60) u124 124),Z244,Z244⟩,⟨Z1360,Z5425,Z1360,Z1360⟩,⟨(R u109 Z2356 109),Z6116,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3326,(R Z7542 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z495,(R (R (R Z4781 u60 60) u72 72) u124 124),Z495,Z495⟩,⟨Z1755,(R Z5543 u103 103),Z1755,Z1755⟩,⟨(R u49 Z2529 49),(R Z6370 u40 40),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3639⟩,⟨⟨(R u96 (R u80 Z806 80) 96),Z5067,(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1967,(R (R Z5677 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2750,Z6552,Z2750,Z2750⟩,Z3850⟩,⟨⟨Z1120,Z5213,Z1120,Z1120⟩,⟨Z2212,(R Z5828 u103 103),Z2212,Z2212⟩,⟨(R u113 Z2928 113),(R Z7045 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R Z4188 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4214,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1140,Z5220,Z1140,Z1140⟩,⟨Z2224,(R (R Z5834 u103 103) u127 127),Z2224,Z2224⟩,⟨Z2946,(R Z7099 u40 40),Z2946,Z2946⟩⟩,⟨⟨Z261,Z4596,Z261,Z261⟩,⟨Z1369,Z5438,Z1369,Z1369⟩,⟨(R u109 Z2362 109),(R Z6128 u92 92),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R (R Z7567 u88 88) u92 92),Z3335,Z3335⟩⟩,⟨⟨(R Z506 u76 76),(R Z4803 u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1765,Z5552,Z1765,Z1765⟩,⟨(R u113 Z2550 113),Z6384,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3647⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5095,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1973,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1973,Z1973⟩,⟨Z2763,(R Z6570 u40 40),Z2763,Z2763⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4252 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨(R u12 Z2251 12),(R Z5859 u127 127),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R Z2996 u124 124),(R Z7148 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z299 u72 72),Z4660,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u12 Z1416 12),(R (R Z5470 u60 60) u124 124),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2412 109),Z6172,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3458,(R (R Z7660 u40 40) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z556,(R (R Z4825 u72 72) u127 127),Z556,Z556⟩,⟨Z1821,Z5573,Z1821,Z1821⟩,⟨(R u49 Z2587 49),Z6434,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3708⟩,⟨⟨(R u84 Z924 84),(R (R Z5124 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5754,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2785,(R Z6608 u40 40),Z2785,Z2785⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨Z88,Z4370,Z88,Z88⟩,⟨(R (R Z1227 u20 20) u32 32),(R (R Z5282 u60 60) u124 124),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨(R u45 Z2303 45),Z6046,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7311,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4714,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1507 29),(R Z5493 u127 127),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6224,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3503,(R Z7741 u40 40),Z3503,Z3503⟩⟩,⟨⟨(R (R u12 (R Z591 u4 4) 12) u16 16),(R Z4862 u72 72),(R (R u12 (R Z591 u4 4) 12) u16 16),(R (R u12 (R Z591 u4 4) 12) u16 16)⟩,⟨Z1858,Z5611,Z1858,Z1858⟩,⟨Z2628,(R Z6474 u88 88),Z2628,Z2628⟩,Z3764⟩,⟨⟨Z979,Z5163,Z979,Z979⟩,⟨Z2154,(R (R (R Z5793 u60 60) u103 103) u124 124),Z2154,Z2154⟩,⟨(R Z2836 u103 103),Z6660,(R Z2836 u103 103),(R Z2836 u103 103)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4420 u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,Z5301,Z1328,Z1328⟩,⟨(R u109 Z2328 109),Z6082,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3233 u64 64),(R (R Z7504 u40 40) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4761 u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5515,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2518 113),Z6280,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3575,(R Z7801 u40 40),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4891 u60 60) u72 72) u124 124),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1931,(R Z5649 u127 127),Z1931,Z1931⟩,⟨(R u49 Z2682 49),(R Z6524 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3820⟩,⟨⟨Z1091,(R (R Z5180 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2185,(R (R Z5814 u60 60) u124 124),Z2185,Z2185⟩,⟨(R u128 Z2877 128),(R Z6963 u40 40),(R u128 Z2877 128),(R u128 Z2877 128)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4224 u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1146 u94 94),(R Z5227 u103 103),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2235,(R (R Z5840 u60 60) u124 124),Z2235,Z2235⟩,⟨Z2965,(R (R Z7110 u40 40) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z281,Z4616,Z281,Z281⟩,⟨Z1380,(R Z5442 u127 127),Z1380,Z1380⟩,⟨Z2381,Z6136,Z2381,Z2381⟩,⟨Z3388,(R Z7607 u40 40),Z3388,Z3388⟩⟩,⟨⟨(R Z511 u76 76),(R Z4808 u72 72),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1787,Z5557,Z1787,Z1787⟩,⟨(R u113 Z2554 113),Z6396,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3661⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5100,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1990,Z5694,Z1990,Z1990⟩,⟨Z2770,Z6578,Z2770,Z2770⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4320,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5253,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨(R Z2263 u60 60),Z5864,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3011,Z7154,Z3011,Z3011⟩⟩,⟨⟨Z308,Z4668,Z308,Z308⟩,⟨(R u29 Z1474 29),(R (R Z5478 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6188 u88 88),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3464,(R (R Z7664 u40 40) u88 88),Z3464,Z3464⟩⟩,⟨⟨(R Z560 u76 76),(R Z4834 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1844 u4 4) u40 40),Z5577,(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u49 Z2591 49),(R (R Z6450 u88 88) u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨Z934,Z5129,Z934,Z934⟩,⟨(R u45 Z2084 45),(R (R Z5767 u103 103) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2796,(R Z6616 u40 40),Z2796,Z2796⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4388,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1281 93),(R Z5286 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2315 109),(R Z6054 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7320 u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4724 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u29 Z1564 29),(R Z5498 u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6244,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3531,Z7752,Z3531,Z3531⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4872 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u68 Z1862 68),(R (R Z5622 u60 60) u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6482 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3771⟩,⟨⟨(R u84 Z1019 84),(R Z5168 u103 103),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2164,(R (R Z5799 u60 60) u124 124),Z2164,Z2164⟩,⟨Z2840,Z6676,Z2840,Z2840⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z4458 u60 60) u124 124),Z194,Z194⟩,⟨Z1343,(R Z5309 u127 127),Z1343,Z1343⟩,⟨(R u45 Z2333 45),Z6090,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 (R u96 Z3306 96) 128),(R Z7523 u40 40),(R u128 (R u96 Z3306 96) 128),(R u128 (R u96 Z3306 96) 128)⟩⟩,⟨⟨(R u12 Z472 12),(R Z4766 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1733,Z5523,Z1733,Z1733⟩,⟨Z2522,(R Z6354 u88 88),Z2522,Z2522⟩,⟨Z3593,(R Z7810 u40 40),Z3593,Z3593⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4900 u72 72) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1953,Z5663,Z1953,Z1953⟩,⟨(R u113 Z2719 113),(R Z6538 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3827⟩,⟨⟨Z1107,(R (R Z5187 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2189,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2189,Z2189⟩,⟨(R Z2889 u88 88),(R Z6987 u92 92),(R Z2889 u88 88),(R Z2889 u88 88)⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4240,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5232 u60 60) u124 124),Z1154,Z1154⟩,⟨Z2239,(R (R Z5850 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2982,(R Z7129 u40 40),Z2982,Z2982⟩⟩,⟨⟨Z291,(R (R (R Z4637 u60 60) u103 103) u124 124),Z291,Z291⟩,⟨Z1400,Z5447,Z1400,Z1400⟩,⟨(R u45 Z2385 45),Z6144,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3427,(R (R Z7636 u88 88) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4812 u72 72) u127 127),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1799,(R Z5562 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2558 113),Z6412,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3677⟩,⟨⟨(R Z904 u20 20),Z5108,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z2000 u40 40),Z5698,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨Z2776,Z6588,Z2776,Z2776⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4338 u103 103),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1204,Z5273,Z1204,Z1204⟩,⟨(R Z2290 u76 76),(R (R Z5869 u60 60) u124 124),(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R Z3023 u60 60),(R (R Z7230 u40 40) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z321,Z4694,Z321,Z321⟩,⟨(R u93 Z1494 93),(R Z5482 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z6200,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3489,(R Z7670 u88 88),Z3489,Z3489⟩⟩,⟨⟨Z564,(R Z4840 u72 72),Z564,Z564⟩,⟨Z1850,(R Z5583 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6458 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3737⟩,⟨⟨(R Z959 u20 20),Z5136,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u109 Z2116 109),(R Z5778 u127 127),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2804,Z6632,Z2804,Z2804⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4402,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u93 Z1293 93),(R Z5290 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2319 109),Z6066,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3181 u64 64),(R Z7336 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4730 u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1568 29),(R Z5502 u127 127),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z6256,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3545,(R Z7771 u40 40),Z3545,Z3545⟩⟩,⟨⟨Z671,(R (R Z4876 u72 72) u103 103),Z671,Z671⟩,⟨Z1871,(R (R Z5631 u103 103) u127 127),Z1871,Z1871⟩,⟨(R u84 Z2661 84),(R Z6500 u92 92),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3795⟩,⟨⟨Z1042,Z5172,Z1042,Z1042⟩,⟨Z2176,Z5803,Z2176,Z2176⟩,⟨Z2853,Z6683,Z2853,Z2853⟩,(R (R Z4048 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4560 u103 103),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1356 u92 92) u94 94),Z5422,(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u45 Z2337 45),Z6106,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,(R Z7539 u40 40),Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z4774 u72 72),Z478,Z478⟩,⟨Z1749,(R (R Z5529 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u49 Z2526 49),Z6364,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3620,Z7844,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z757 80),Z5060,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1960,Z5670,Z1960,Z1960⟩,⟨Z2743,Z6546,Z2743,Z2743⟩,Z3847⟩,⟨⟨Z1116,(R Z5192 u127 127),Z1116,Z1116⟩,⟨Z2203,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2203,Z2203⟩,⟨(R u49 Z2908 49),(R Z7011 u40 40),(R u49 Z2908 49),(R u49 Z2908 49)⟩,(R (R Z4180 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4244 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1167,Z5238,Z1167,Z1167⟩,⟨Z2243,(R (R Z5854 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2992,Z7138,Z2992,Z2992⟩⟩,⟨⟨(R Z295 u72 72),(R Z4643 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5453 u127 127),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2395 45),Z6154,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3452,(R Z7648 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z550,(R Z4819 u72 72),Z550,Z550⟩,⟨Z1815,(R (R Z5569 u60 60) u124 124),Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z6424,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3688⟩,⟨⟨(R u84 Z920 84),Z5115,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z2068,(R Z5704 u127 127),Z2068,Z2068⟩,⟨Z2780,(R Z6602 u40 40),Z2780,Z2780⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4358 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1222 u20 20) u32 32),(R Z5277 u103 103),(R (R Z1222 u20 20) u32 32),(R (R Z1222 u20 20) u32 32)⟩,⟨(R u45 Z2297 45),Z6030,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7254,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4700 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1498 93),(R Z5486 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6212,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3496,(R Z7683 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R (R Z4846 u60 60) u72 72) u124 124),(R (R u12 (R Z586 u4 4) 12) u16 16),(R (R u12 (R Z586 u4 4) 12) u16 16)⟩,⟨(R u68 Z1854 68),Z5588,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2615 113),(R Z6466 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3760⟩,⟨⟨(R u84 Z968 84),Z5159,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z2136,(R (R (R Z5787 u60 60) u124 124) u127 127),Z2136,Z2136⟩,⟨Z2817,Z6644,Z2817,Z2817⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4412 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1321,(R Z5297 u127 127),Z1321,Z1321⟩,⟨(R u109 Z2323 109),Z6074,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 Z3196 128),(R Z7370 u40 40),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4755 u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2514 113),Z6266,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3559,(R Z7797 u40 40),Z3559,Z3559⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4882 u72 72) u103 103) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u109 Z1906 109),(R Z5642 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u84 Z2670 84),(R Z6512 u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3810⟩,⟨⟨(R u93 Z1076 93),Z5176,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2181,(R (R Z5808 u60 60) u124 124),Z2181,Z2181⟩,⟨(R u128 Z2868 128),(R Z6924 u40 40),(R u128 Z2868 128),(R u128 Z2868 128)⟩,Z4132⟩⟩,⟨⟨⟨Z247,Z4584,Z247,Z247⟩,⟨Z1362,(R (R Z5428 u60 60) u124 124),Z1362,Z1362⟩,⟨(R u109 Z2357 109),Z6118,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3327,(R Z7543 u40 40),Z3327,Z3327⟩⟩,⟨⟨Z502,(R (R Z4783 u72 72) u127 127),Z502,Z502⟩,⟨Z1756,Z5544,Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6372 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3641⟩,⟨⟨(R u96 (R u80 Z813 80) 96),(R (R Z5070 u60 60) u124 124),(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1968,Z5678,Z1968,Z1968⟩,⟨Z2752,Z6554,Z2752,Z2752⟩,Z3854⟩,⟨⟨Z1121,(R Z5214 u103 103),Z1121,Z1121⟩,⟨Z2219,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2933 113),(R Z7060 u40 40),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4194⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28210 ok28210)
