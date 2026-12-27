import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s34554 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 1044943972181000240) (lf 57349)) (node (lf 95119098552453) (lf 8264925050528321617936) (lf 95119098552453) (lf 95119098552453)) (node (lf 1613893) (lf 900818892795478068) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 10067337238) (lf 7852630117) (lf 7852630117))) (node (node (lf 9740205143286557491204) (lf 107212048007184) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884133) (lf 6641602569237720039448) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663115) (lf 1080958476085723180) (lf 1663115) (lf 1663115)) (node (lf 16040943787) (lf 1098987171132375110) (lf 16040943787) (lf 16040943787))) (node (node (lf 3288473613) (lf 900814488306475052) (lf 3288473613) (lf 3288473613)) (node (lf 134702322458773) (lf 123156577386524) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 12080627764) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 7305793435686459179020) (lf 16443662549) (lf 16443662549))) (node (node (lf 1253401) (lf 1335422) (lf 1253401) (lf 1253401)) (node (lf 94905178124558540946620442) (lf 7084324430306089467934) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1663131) (lf 123159530176596) (lf 1663131) (lf 1663131)) (node (lf 3293461) (lf 17180917808) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3277145) (lf 7969885260326791331908) (lf 1597579)) (node (lf 127005338443943) (lf 7379562399781945344016) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027664485213765386246) (lf 963880282695057480) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9003074085041038983332) (lf 15838961772) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261243017) (lf 1080953530968047640) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452267) (lf 8264952076524132401176) (lf 16040452267) (lf 16040452267)) (node (lf 6510190665) (lf 819750794793762862) (lf 6510190665) (lf 6510190665)) (node (lf 69826438324271) (lf 7305586267904576503816) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190509587) (lf 1080959579020197934) (lf 46731190509587) (lf 46731190509587)) (node (lf 65424633159703) (lf 1008901980485435420) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 1008906380545622070) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 135805928128694) (lf 1044916484390125588) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094462601) (lf 711647907975233552) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 7379517371482252951582) (lf 4094074909) (lf 4094074909)) (node (lf 8523604055) (lf 10402988040) (lf 8523604055) (lf 8523604055)) (node (lf 3473695) (lf 140750642741316) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3309929) (lf 8781713156148537688168) (lf 10000343173)) (node (lf 101716168319113) (lf 9664299024) (lf 101716168319113) (lf 101716168319113)) (node (lf 4899528713) (lf 1376382) (lf 4899528713) (lf 4899528713)) (node (lf 16577847527) (lf 91269867372582) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 1597468) (lf 42333143965709) (lf 42333143965709)) (node (lf 1466419) (lf 1080947480969445400) (lf 1466419) (lf 1466419)) (node (lf 16309199059) (lf 8855392014166615818286) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 7305793433487435923464) (lf 7584211049) (lf 7584211049))) (node (node (lf 954862087250813074) (lf 107215269232704) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9076626847213796245654) (lf 105561572507676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12691792317210304249880) (lf 117660629778496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 115457138711704186097745982) (lf 7305658333195195957270) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1302683) (lf 6420178585559972954128) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 954849988058906654) (lf 4228243487) (lf 4228243487)) (node (lf 141302345474265) (lf 9395462156) (lf 141302345474265) (lf 141302345474265)) (node (lf 3391789) (lf 135255500439656) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 900803493189877784) (lf 15772016811) (lf 15772016811)) (node (lf 110514274869385) (lf 7822239236948668891180) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108608430249) (lf 882806692436803640) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745239175) (lf 107213927809068) (lf 11745239175) (lf 11745239175)) (node (lf 64324987297813) (lf 864777994168942620) (lf 64324987297813) (lf 64324987297813)) (node (lf 119311307530437) (lf 900818886621462580) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124990184) (lf 9445399575458545303564) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 131952334995532) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107875993) (lf 1080987063388209180) (lf 101717107875993) (lf 101717107875993)) (node (lf 761939) (lf 13422805064) (lf 761939) (lf 761939)) (node (lf 3318163) (lf 101166210285606) (lf 3318163) (lf 3318163))) (node (node (lf 999903581552459926) (lf 11275468816) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11806492703664705601584) (lf 783720904437121068) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 1876163) (lf 1107970729880502284) (lf 1876163) (lf 1876163)) (node (lf 3391803) (lf 7231952430489609371686) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 1062977062656868400) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7084360451406527102992) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 12080971828) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 891797948437413910) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 1080971122617221136) (lf 92918464454791) (lf 92918464454791)) (node (lf 1062944631225090188) (lf 774702703892070424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7315497029) (lf 954857687458938924) (lf 7315497029) (lf 7315497029)) (node (lf 13429734148749317144652) (lf 1071975468972752984) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9731932296) (lf 1008900885470511148) (lf 9731932296) (lf 9731932296)) (node (lf 9002839869819446395028) (lf 819749693805658140) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 864791192469504054) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 82473304375316) (lf 16443547829) (lf 16443547829))) (node (node (lf 31337759301641) (lf 756688309945827344) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548443) (lf 94568603549726) (lf 1548443) (lf 1548443)) (node (lf 6510321741) (lf 123159664394326) (lf 6510321741) (lf 6510321741)) (node (lf 3375385) (lf 127555697705016) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3318163) (lf 9445624786226239815748) (lf 1089541)) (node (lf 127005875364007) (lf 105562780467216) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 123156577386572) (lf 15503794375) (lf 15503794375)) (node (lf 7047274567) (lf 747687708499165220) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454317793297612932) (lf 107212585287704) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365777) (lf 7896026202248525037592) (lf 26941189365777) (lf 26941189365777)) (node (lf 6510190609) (lf 7379562416274619760686) (lf 6510190609) (lf 6510190609)) (node (lf 13503584177088541573166) (lf 107761266884616) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 46732801155093) (lf 864790095440904244) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015777091751) (lf 1008905279020367900) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798001593970114710) (lf 7822320312737077985344) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985325) (lf 8707836061681529323540) (lf 17248985325) (lf 17248985325))) (node (node (lf 119307280490633) (lf 810727101253779472) (lf 119307280490633) (lf 119307280490633)) (node (lf 1581245) (lf 100066161770526) (lf 1581245) (lf 1581245)) (node (lf 1843423) (lf 828747552714588168) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 130855172161606) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 828755251310133384) (lf 954842294296150032) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 5973286981) (lf 7895990184446622285868) (lf 5973286981) (lf 5973286981)) (node (lf 16577781927) (lf 1044926383417786406) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 107213659291678) (lf 95117487743115) (lf 95117487743115)) (node (lf 12148170899) (lf 116558433779736) (lf 12148170899) (lf 12148170899)) (node (lf 16309182611) (lf 963865986225324078) (lf 16309182611) (lf 16309182611)) (node (lf 7584194665) (lf 9076680864566774104072) (lf 7584194665) (lf 7584194665))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 117653516156956) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709622509769) (lf 1008911878103760960) (lf 123709622509769) (lf 123709622509769)) (node (lf 70927023743041) (lf 91270471270436) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 10478164980977407000588) (lf 711647911062257680) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575599) (lf 86869874933790) (lf 12953575599) (lf 12953575599)) (node (lf 140752589668572) (lf 747682759690207244) (lf 140752589668572) (lf 140752589668572)) (node (lf 3457327) (lf 135255903092846) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3359103) (lf 13355786375) (lf 13355786375)) (node (lf 26941055131661) (lf 1080947480969052184) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107668906181) (lf 7822284272944942678060) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789159081) (lf 1153022670079524920) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1433745) (lf 11275624524) (lf 1433745) (lf 1433745)) (node (lf 93091568025198314593222676) (lf 963857187447488540) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 121510599237829) (lf 1080962874132234292) (lf 121510599237829) (lf 121510599237829)) (node (lf 1990771) (lf 9395634188) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 10939777100) (lf 118208171532435) (lf 118208171532435)) (node (lf 106115288604825) (lf 131949851967516) (lf 106115288604825) (lf 106115288604825)) (node (lf 778267) (lf 116556688949324) (lf 778267) (lf 778267)) (node (lf 3514795) (lf 130853024677926) (lf 3514795) (lf 3514795))) (node (node (lf 417827) (lf 7084324422609508073488) (lf 417827) (lf 417827)) (node (lf 106115624304824) (lf 94569274900524) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892547) (lf 738675560972320788) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 7969876246530466807864) (lf 1335429)) (node (lf 8412490009117514285188) (lf 810727106220032016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907571875973) (lf 12215189558) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 11007123492) (lf 15638241477) (lf 15638241477))) (node (node (lf 92918464454789) (lf 89619862372368) (lf 92918464454789) (lf 92918464454789)) (node (lf 1433647) (lf 94568200896536) (lf 1433647) (lf 1433647)) (node (lf 100344827939107644646129676) (lf 1008900882987483180) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 1099005862830047336) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 94568939765804) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796967) (lf 963864884028997660) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 12214435894) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 107762072190996) (lf 2023543) (lf 2023543))) (node (node (lf 48929945329673) (lf 6715299469142098378768) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 8855220868584682405918) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 131956428636256) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 135252279214136) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 9445705851019532632132) (lf 4630585349)) (node (lf 8486322021408760414342) (lf 8265042144118633463824) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 963886879764824148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 891802896575283236) (lf 7449927719) (lf 7449927719))) (node (node (lf 1155211) (lf 107214061027356) (lf 1155211) (lf 1155211)) (node (lf 62125695688721) (lf 8265006119719660945432) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583899665) (lf 105564793733166) (lf 7583899665) (lf 7583899665)) (node (lf 16175194343) (lf 129751499767816) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108257235091) (lf 12080930868) (lf 117108257235091) (lf 117108257235091)) (node (lf 135802102669479) (lf 1008906378532012060) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106603545) (lf 1008911876090331200) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443613405) (lf 107762206408726) (lf 16443613405) (lf 16443613405))) (node (node (lf 972861642219094152) (lf 79169937702928) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564735) (lf 8265006123018195828766) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 1044920334828765192) (lf 1826975) (lf 1826975)) (node (lf 3162407) (lf 127557845188696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 1044936279962452104) (lf 123154966773776) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 48933166948361) (lf 7379508371979579588652) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282160193960349040712) (lf 1107976778201088038) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 774698310208405636) (lf 107212987531294) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16308920467) (lf 963853891597418520) (lf 16308920467) (lf 16308920467)) (node (lf 64327403610181) (lf 131953073193006) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584161841) (lf 9076689871766028861448) (lf 7584161841) (lf 7584161841))) (node (node (lf 47832447049751) (lf 107215269642304) (lf 47832447049751) (lf 47832447049751)) (node (lf 1405154423445291032) (lf 8456339484) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 123709622493337) (lf 1080973869248512072) (lf 123709622493337) (lf 123709622493337)) (node (lf 17248952513) (lf 108862657576996) (lf 17248952513) (lf 17248952513))) (node (node (lf 1302559) (lf 774711504548495376) (lf 1302559) (lf 1302559)) (node (lf 12819226783) (lf 8855401012569777553438) (lf 12819226783) (lf 12819226783)) (node (lf 876645) (lf 882790748511567884) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 140753998184566) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208417415) (lf 3473791) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 711652309108768792) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044953874296258756) (lf 900814488574951468) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1049465172316979368) (lf 1062957274601717828) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 11745353863) (lf 1376419) (lf 11745353863) (lf 11745353863)) (node (lf 134702322573477) (lf 86869874556956) (lf 134702322573477) (lf 134702322573477)) (node (lf 121510330671253) (lf 116560312827956) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662515) (lf 118756651761676) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 14362894422) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495894168) (lf 819747501761806366) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810643) (lf 123153758814284) (lf 1810643) (lf 1810643)) (node (lf 3227913) (lf 13153894448) (lf 3227913) (lf 3227913))) (node (node (lf 1466531) (lf 8264916043329066860560) (lf 1466531) (lf 1466531)) (node (lf 140750441922744) (lf 11544100908) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925283) (lf 882790749048438804) (lf 1925283) (lf 1925283)) (node (lf 3506497) (lf 1044936275599491120) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335431) (lf 3539285) (lf 9076689898154307928120) (lf 1335431)) (node (lf 10847144912193109418018) (lf 7822239221555506102288) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 8412670170696942895236) (lf 12886278208) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 13154607172) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 783715955561054232) (lf 110512261111941) (lf 110512261111941)) (node (lf 91277957943850287122169894) (lf 783709903146827800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1827015) (lf 98967723868206) (lf 1827015) (lf 1827015)) (node (lf 15906676909) (lf 1153052356893474926) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161436819) (lf 900827139535339566) (lf 14161436819) (lf 14161436819)) (node (lf 65424767508503) (lf 864786790262095900) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804250415255) (lf 8855401025763917086774) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805995245751) (lf 129752305074196) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10330573028832560988180) (lf 7822104113566684741648) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 8855247890182446678046) (lf 4362575925) (lf 4362575925)) (node (lf 1826911) (lf 10402881584) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 127556503011396) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 8560262136579375169606) (lf 2483200005)) (node (lf 128104447402149) (lf 954842291477512208) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259987013) (lf 1080987067146436704) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1071946881670430756) (lf 16040927463) (lf 16040927463))) (node (node (lf 1155085) (lf 116561319460892) (lf 1155085) (lf 1155085)) (node (lf 62126769446929) (lf 109961363914776) (lf 62126769446929) (lf 62126769446929)) (node (lf 12396716473472743178256) (lf 1080959575597350958) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 1974385) (lf 7305658325498614562824) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 1008906383028650038) (lf 117110136316053) (lf 117110136316053)) (node (lf 135801968320663) (lf 954868679756480540) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753327849660) (lf 129752439291926) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 972878684850651272) (lf 9663905808) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 8523358271) (lf 900806791993557022) (lf 8523358271) (lf 8523358271)) (node (lf 8657838173) (lf 1107970729612066824) (lf 8657838173) (lf 8657838173)) (node (lf 3309863) (lf 135254426697816) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3162487) (lf 2617319431) (lf 2617319431)) (node (lf 11745468587) (lf 9664708624) (lf 11745468587) (lf 11745468587)) (node (lf 7047028745) (lf 98967589650476) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551800392) (lf 127553751547952) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10671497355) (lf 13087522846) (lf 10671497355) (lf 10671497355)) (node (lf 31339638579221) (lf 10201579544) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 864790089602433076) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363561) (lf 9445777875628221857800) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 118207768879251) (lf 13423108168) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107974313) (lf 116556688949276) (lf 101717107974313) (lf 101717107974313)) (node (lf 1008925627905638552) (lf 116561655005256) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3162371) (lf 134151425392676) (lf 3162371) (lf 3162371))) (node (node (lf 1288081174635470874) (lf 900812294115098640) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 70922862534705) (lf 123155906297886) (lf 70922862534705) (lf 70922862534705)) (node (lf 106994141370981130044981282) (lf 1044920335097200652) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424567) (lf 8560172045895129923620) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 774708755769425936) (lf 40133852274697) (lf 40133852274697)) (node (lf 90673421238057828838834188) (lf 92369177903128) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1044953874296258696) (lf 900814491930394668) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7449960523) (lf 1153029267149291588) (lf 7449960523) (lf 7449960523))) (node (node (lf 783713206245867654) (lf 878297596391964716) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 134702591025317) (lf 109962437656604) (lf 134702591025317) (lf 134702591025317)) (node (lf 9003002018649834406036) (lf 123157382692916) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1675403390463279156) (lf 135249326424076) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 7896026205551489900690) (lf 16107462768) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1007677) (lf 1008898686111711262) (lf 1007677) (lf 1007677)) (node (lf 1827019) (lf 8855401042256591503444) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 15838576688) (lf 3195149) (lf 3195149))) (node (node (lf 10773348923200854310916) (lf 7084333429808762830864) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1614019) (lf 1008901985317683246) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1044920335634071572) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 972885277557686320) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 1062958370958917680) (lf 90119)) (node (lf 125905692598437) (lf 8855220860888101011472) (lf 125905692598437) (lf 125905692598437)) (node (lf 46734412161093) (lf 98967321411636) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693637) (lf 738675561106538518) (lf 7315693637) (lf 7315693637))) (node (node (lf 9740205143287027277830) (lf 954870333050617872) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739076749) (lf 6715389545532692463640) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167996997) (lf 11543347244) (lf 5167996997) (lf 5167996997)) (node (lf 1071986469458493610) (lf 1107994370387132486) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 3288473609) (lf 900827139401121836) (lf 3288473609) (lf 3288473609)) (node (lf 6936804533563976614036) (lf 1376284) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426915254343) (lf 864791189114060854) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 8560172032700990390284) (lf 16443662517) (lf 16443662517))) (node (node (lf 13745439023113) (lf 1597566) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564861) (lf 7379472335485979164702) (lf 1564861) (lf 1564861)) (node (lf 999920077649821850) (lf 1008922873220038740) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3162391) (lf 107764488110136) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3359067) (lf 8707755023276515573828) (lf 1335443)) (node (lf 100616656707719) (lf 864770298393133072) (lf 100616656707719) (lf 100616656707719)) (node (lf 12027736542807803314182) (lf 1008916278968844360) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1892455) (lf 15973179502) (lf 1892455) (lf 1892455))) (node (node (lf 6198790635083801870468) (lf 10939990040) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040452263) (lf 98966247473176) (lf 16040452263) (lf 16040452263)) (node (lf 7583932489) (lf 8264961095818015064110) (lf 7583932489) (lf 7583932489)) (node (lf 69826438291503) (lf 91268592222216) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 15944596496389) (lf 1080971124630487086) (lf 15944596496389) (lf 15944596496389)) (node (lf 93694038668630720082395158) (lf 11677319196) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798002144061571222) (lf 131953610063926) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1112522164304265398) (lf 1062930883168043028) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280507017) (lf 92368640638992) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094009373) (lf 7822239229252087496734) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 738675560167014408) (lf 6376054815) (lf 6376054815)) (node (lf 3490079) (lf 118760544075846) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3342697) (lf 9445795942803289505896) (lf 11074084997)) (node (lf 128105521160357) (lf 79173293539344) (lf 128105521160357) (lf 128105521160357)) (node (lf 57730333745223) (lf 6715398563727063498796) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040911047) (lf 882796796832153638) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 10939777052) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691421747) (lf 10201169944) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 116559910174766) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 7969876220142187741192) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 1008911880586788928) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651826838) (lf 109956263641116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 963875881829974080) (lf 123709622509781) (lf 123709622509781)) (node (lf 115457101795695841518534718) (lf 7231952421693516349462) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1269907) (lf 6715326490739862650896) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 1008893184392658974) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564942040) (lf 10403020812) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3457325) (lf 140753058660456) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 8633859947400709554314) (lf 83567984214040) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906183) (lf 100067101294636) (lf 128107668906183) (lf 128107668906183)) (node (lf 132506789388489) (lf 891813891691561016) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1187975) (lf 95668787241006) (lf 1187975) (lf 1187975)) (node (lf 93091568025198314593337380) (lf 900806791724777500) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771155) (lf 109963242962996) (lf 134704738771155) (lf 134704738771155)) (node (lf 140753663541484) (lf 82472767504396) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118207768879239) (lf 131954482479180) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 15033171996) (lf 106115288703145) (lf 106115288703145)) (node (lf 761931) (lf 1008922871206674508) (lf 761931) (lf 761931)) (node (lf 3326211) (lf 107763280150566) (lf 3326211) (lf 3326211))) (node (node (lf 303139) (lf 92368641441808) (lf 303139) (lf 303139)) (node (lf 11806492703664705568816) (lf 810742502201393196) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876131) (lf 1153006726154289164) (lf 1876131) (lf 1876131)) (node (lf 3473723) (lf 7305739406784581795878) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1071984262045827120) (lf 1106053)) (node (lf 125906229502117) (lf 7379508356586416799760) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 100066833039414) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1071941933532561430) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001325703) (lf 10939924496) (lf 92919001325703) (lf 92919001325703)) (node (lf 1062952877763674252) (lf 7895981166252251250712) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5167947789) (lf 117659287601196) (lf 5167947789) (lf 5167947789)) (node (lf 13429734148749317144620) (lf 1153040262265569368) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1204243) (lf 1080958479508570156) (lf 1204243) (lf 1204243)) (node (lf 9002857884217955877012) (lf 864785690750451740) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103366625961301253300994070) (lf 7896107283534492270646) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443416757) (lf 90169885884436) (lf 16443416757) (lf 16443416757))) (node (node (lf 48929945346057) (lf 6346364587667236257808) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564851) (lf 7084333437505344225310) (lf 1564851) (lf 1564851)) (node (lf 6510321693) (lf 131955757547606) (lf 6510321693) (lf 6510321693)) (node (lf 3408153) (lf 129754720993336) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3375457) (lf 8560262135479863541828) (lf 872488965)) (node (lf 6715398561535624495238) (lf 864770301748576272) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 13490512007) (lf 131952670539852) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 90170355744804) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399558) (lf 11275624476) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695688749) (lf 100065759117336) (lf 62125695688749) (lf 62125695688749)) (node (lf 7583932433) (lf 864786791067549742) (lf 7583932433) (lf 7583932433)) (node (lf 13503584177088541540398) (lf 108860778528776) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 46732801187861) (lf 878307492533633076) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015777091735) (lf 12080021532) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 109964048269376) (lf 1777753) (lf 1777753)) (node (lf 17248985309) (lf 90170020102166) (lf 17248985309) (lf 17248985309))) (node (node (lf 119309428007061) (lf 819734300642738192) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685058221) (lf 819742002056183838) (lf 12685058221) (lf 12685058221)) (node (lf 15101321375) (lf 882790748243132424) (lf 15101321375) (lf 15101321375)) (node (lf 3260709) (lf 134153707094086) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221601413) (lf 3211631) (lf 13221601413) (lf 13221601413)) (node (lf 1044936279962468516) (lf 8855401004873196158992) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 7047028805) (lf 8264925065921484406828) (lf 7047028805) (lf 7047028805)) (node (lf 15503777959) (lf 1062940781927301158) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 774708756708950046) (lf 95117487743109) (lf 95117487743109)) (node (lf 16308936883) (lf 954846692342661144) (lf 16308936883) (lf 16308936883)) (node (lf 8929188018558074372242) (lf 8855446057362144362542) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 7969885227341442498568) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 30238650343447) (lf 12886237248) (lf 30238650343447) (lf 30238650343447)) (node (lf 31339772813337) (lf 123151745384476) (lf 31339772813337) (lf 31339772813337)) (node (lf 123709622509721) (lf 131954281152576) (lf 123709622509721) (lf 123709622509721)) (node (lf 70927023611969) (lf 11006246948) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 10478164998020038606868) (lf 8855148803294062952464) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 8265096195010743402526) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668568) (lf 85221546786828) (lf 140752589668568) (lf 140752589668568)) (node (lf 3506479) (lf 140753461313646) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1237127) (lf 3383707) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 10200776728) (lf 26941055082509) (lf 26941055082509)) (node (lf 119310502109321) (lf 8265006130714777223212) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080992019110461640) (lf 891820488761327684) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 11745353867) (lf 13087604812) (lf 11745353867) (lf 11745353867)) (node (lf 101716973740197) (lf 1008893184392282140) (lf 101716973740197) (lf 101716973740197)) (node (lf 134704738771141) (lf 12080218164) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986913395) (lf 101164465455116) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 13087260748) (lf 118209782145171) (lf 118209782145171)) (node (lf 864792845495992488) (lf 1032220) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 680011) (lf 14362001484) (lf 680011) (lf 680011)) (node (lf 3547567) (lf 135251071254566) (lf 3547567) (lf 3547567))) (node (node (lf 1351843) (lf 7379472327789397770256) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 963864889532268588) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 747682760227078164) (lf 1892515) (lf 1892515)) (node (lf 3375425) (lf 8781713119864653971494) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 8707746009480191049784) (lf 1597573)) (node (lf 8412526037914533249156) (lf 7084369458605781860368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026937276696404162) (lf 105564391178304) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241445) (lf 11141341222) (lf 15638241445) (lf 15638241445))) (node (node (lf 110510650499205) (lf 79173293465616) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060971) (lf 774702707247513624) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040681671) (lf 131952938975276) (lf 16040681671) (lf 16040681671)) (node (lf 16175177957) (lf 1071986464089030764) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161191059) (lf 810743601377476654) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 1008900880973791260) (lf 65424767508531) (lf 65424767508531)) (node (lf 122610110881991) (lf 100064014467126) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260759) (lf 108861583835156) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 48932092846101) (lf 7084234350616960499728) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 95668115193886) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1080987064327864416) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 140749837434936) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 8707908145663846449220) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 8855337954478412857360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 14228455508) (lf 1646665) (lf 1646665)) (node (lf 7986798663) (lf 972867689868099620) (lf 7986798663) (lf 7986798663))) (node (node (lf 11476770955) (lf 105564055535644) (lf 11476770955) (lf 11476770955)) (node (lf 35737416605713) (lf 8855301930079440338968) (lf 35737416605713) (lf 35737416605713)) (node (lf 7584096273) (lf 864786794422992942) (lf 7584096273) (lf 7584096273)) (node (lf 132507192058031) (lf 130851011411976) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 13087703092) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669463) (lf 12214255644) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348809) (lf 1080969471202000960) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753864851676) (lf 108861718052886) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 972878684850667668) (lf 954842291477118992) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362592311) (lf 8855301933377975222302) (lf 4362592311) (lf 4362592311)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297)) (node (lf 3211559) (lf 129756868477016) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1400875) (lf 1008885489824694288) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 810742496027377708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1621357445551800420) (lf 1153012774474874918) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 94567664820362) (lf 1080953531370700830) (lf 94567664820362) (lf 94567664820362)) (node (lf 8929043885775664726162) (lf 123155503644696) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48933972254741) (lf 11677974574) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969201) (lf 8560262102494514708488) (lf 8657969201) (lf 8657969201))) (node (node (lf 84023517546404981246148614) (lf 109956263641123) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1405158271937331224) (lf 1008922871206674460) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 119311307448473) (lf 13422395464) (lf 119311307448473) (lf 119311307448473)) (node (lf 17248821441) (lf 118758262374436) (lf 17248821441) (lf 17248821441))) (node (node (lf 1288063580369010710) (lf 783718703803252752) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 864796144030826654) (lf 117658348077086) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 942181) (lf 891797947766325260) (lf 942181) (lf 942181)) (node (lf 3391797) (lf 7231952429390097743908) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 90671650296583557193433100) (lf 86871619387416) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 972888033719779464) (lf 7822320301741961707564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1080992019110232232) (lf 1071964473856475204) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1302663) (lf 1597608) (lf 1302663) (lf 1302663)) (node (lf 134702322573461) (lf 95668786282524) (lf 134702322573461) (lf 134702322573461)) (node (lf 134704470204565) (lf 8855401024664405458996) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577880243) (lf 127552744914956) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 117660831432790) (lf 118209782145159) (lf 118209782145159)) (node (lf 864792845361676440) (lf 864783498035593246) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1810635) (lf 16107044940) (lf 1810635) (lf 1810635)) (node (lf 3260681) (lf 13288128560) (lf 3260681) (lf 3260681))) (node (node (lf 1351717) (lf 8855211853688846254096) (lf 1351717) (lf 1351717)) (node (lf 140750441906360) (lf 94569275310124) (lf 140750441906360) (lf 140750441906360)) (node (lf 1990851) (lf 891797948303196180) (lf 1990851) (lf 1990851)) (node (lf 3522881) (lf 1062950674377408560) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 8707908139066776682552) (lf 1597575)) (node (lf 10847144907794593103878) (lf 8855256889685120040976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276495052932) (lf 105564391587904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 13288824902) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 864780748853870616) (lf 92919001391241) (lf 92919001391241)) (node (lf 11142328850567662002218) (lf 7895990173451506008088) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 1958087) (lf 810743598894448686) (lf 1958087) (lf 1958087)) (node (lf 1080994218402152620) (lf 76974940848136) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7748434236364146507923) (lf 95668450983982) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 95662612267036) (lf 30239992635415) (lf 30239992635415)) (node (lf 118211661586583) (lf 117659958689846) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805189939383) (lf 135249863294996) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10330573028832560971784) (lf 8855121781696298680336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362575917) (lf 98966650126366) (lf 4362575917) (lf 4362575917)) (node (lf 6510338135) (lf 698134917183275016) (lf 6510338135) (lf 6510338135)) (node (lf 3359007) (lf 129755526299716) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3211625) (lf 9445705852119044259910) (lf 4630683653)) (node (lf 101716168335497) (lf 963849490866470928) (lf 101716168335497) (lf 101716168335497)) (node (lf 40136939708425) (lf 15033761888) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1098968479434702884) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957888523) (lf 123156241842204) (lf 24740957888523) (lf 24740957888523)) (node (lf 11216124826914795126800) (lf 954846689524023320) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728595) (lf 11677564974) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 972852292208689160) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 12215148598) (lf 117110136283269) (lf 117110136283269)) (node (lf 7010591510958326464662) (lf 1008911876090232860) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48933972287513) (lf 116561118134336) (lf 48933972287513) (lf 48933972287513)) (node (lf 134156258083004) (lf 134150485868566) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1269787) (lf 79173293146128) (lf 1269787) (lf 1269787)) (node (lf 4228309039) (lf 7896107270340352737310) (lf 4228309039) (lf 4228309039)) (node (lf 8657838169) (lf 1153006725885853704) (lf 8657838169) (lf 8657838169)) (node (lf 3326247) (lf 140751984918616) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 11611234443) (lf 92369177509912) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745161) (lf 810742499382820908) (lf 57730333745161) (lf 57730333745161)) (node (lf 1621357445551784008) (lf 129752774836272) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11745239179) (lf 89620801896478) (lf 11745239179) (lf 11745239179)) (node (lf 31339638464533) (lf 92369580179484) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 8265006135112823734324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419347177) (lf 9445795890026731372552) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 87421443301511) (lf 13423370312) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107974297) (lf 1080981565829988380) (lf 101717107974297) (lf 101717107974297)) (node (lf 977398781112287384) (lf 117661166649416) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3187075) (lf 135250937036836) (lf 3187075) (lf 3187075))) (node (node (lf 1288081174635470870) (lf 92368641032208) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 11806208975238779568176) (lf 1008893186406088734) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892581) (lf 1062934733606715404) (lf 1892581) (lf 1892581)) (node (lf 3178809) (lf 8560181053094384680996) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9739988966106397196292) (lf 878296495001272336) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 963862689435271192) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044953874296242312) (lf 954857684640301100) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16040960235) (lf 1044943975603830854) (lf 16040960235) (lf 16040960235))) (node (node (lf 1187857) (lf 810742501865848876) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 11274911772) (lf 134702591025301) (lf 134702591025301)) (node (lf 9002984002601856041108) (lf 1008905281033994292) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1675403390463148084) (lf 140746884644876) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 7896026202252887867526) (lf 16107724912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516147) (lf 11275583518) (lf 516147) (lf 516147)) (node (lf 1826971) (lf 117661971955796) (lf 1826971) (lf 1826971)) (node (lf 3457297) (lf 15972810800) (lf 3457297) (lf 3457297))) (node (node (lf 10773348927598900822020) (lf 7379481334988652527632) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1630403) (lf 1080959579355742254) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1071941933398343700) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 1044942872669356080) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 155655) (lf 3211591) (lf 1071965570347876400) (lf 155655)) (node (lf 99517145063557) (lf 95667175669776) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115943860034904130) (lf 954862088324022324) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315693605) (lf 747682760361295894) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205143287027277828) (lf 1080943082922598416) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 846771849111306380) (lf 7084324427007554584600) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5167996941) (lf 94566456328236) (lf 5167996941) (lf 5167996941)) (node (lf 1941613) (lf 1153030366660919366) (lf 1941613) (lf 1941613))) (node (node (lf 1225005488064790536) (lf 94568939356204) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 9002857885867424759972) (lf 11275321372) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106488855) (lf 8265006136212335362102) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706483601589) (lf 8560181039900245147660) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 31337759301653) (lf 684626310076760080) (lf 31337759301653) (lf 31337759301653)) (node (lf 1548467) (lf 774706002426953758) (lf 1548467) (lf 1548467)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525)) (node (lf 3211543) (lf 108863999754296) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3391835) (lf 9002902928456405270596) (lf 1597587)) (node (lf 127005875314855) (lf 8265006115321614434320) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 13423149128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 16510050422) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1071961176664260774) (lf 810731504266543128) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5167980561) (lf 100067235512366) (lf 5167980561) (lf 5167980561)) (node (lf 13503584177088541573222) (lf 9127198728) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 29139004497941) (lf 11678277678) (lf 29139004497941) (lf 29139004497941)) (node (lf 93696104730989123407855638) (lf 95665967710236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 12214845494) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135805122822326) (lf 7969876226739257507860) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007063) (lf 774698303697944592) (lf 119309428007063) (lf 119309428007063)) (node (lf 12953559221) (lf 8264961087021922041886) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 747682759421771784) (lf 8523603999) (lf 8523603999)) (node (lf 3178789) (lf 127556637229126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221568645) (lf 3195245) (lf 9003083094431732973676) (lf 13221568645)) (node (lf 128104447385737) (lf 8265096187314162008080) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166964745) (lf 7379481350381815316524) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040911015) (lf 891803996086911014) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 13087260700) (lf 42334217805837) (lf 42334217805837)) (node (lf 7717969971) (lf 83571340050456) (lf 7717969971) (lf 7717969971)) (node (lf 16309215443) (lf 954858786970566702) (lf 16309215443) (lf 16309215443)) (node (lf 70926084202545) (lf 8560172030501967134728) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 954862087049461892) (lf 1008911876090257472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 13422362652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441764553) (lf 8855446067257749012544) (lf 119311441764553) (lf 119311441764553)) (node (lf 2105473) (lf 9076770944255903072278) (lf 2105473) (lf 2105473))) (node (node (lf 1269899) (lf 7084261372214724771856) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 1080950779504328734) (lf 8523341855) (lf 8523341855)) (node (lf 123709958095064) (lf 9396248588) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506477) (lf 130857722298476) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 963853888912588824) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 819749698637578284) (lf 119310502125705) (lf 119310502125705)) (node (lf 132506789388457) (lf 972878684984377400) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11745353873) (lf 105564391891008) (lf 11745353873) (lf 11745353873)) (node (lf 93091568025198314593337364) (lf 86866519113756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 954862082686812212) (lf 119311307530389) (lf 119311307530389)) (node (lf 140753663541480) (lf 90169349013516) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782161559) (lf 1335372) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 123153758814236) (lf 106115288703129) (lf 106115288703129)) (node (lf 1007709) (lf 1080980466318344268) (lf 1007709) (lf 1007709)) (node (lf 3350935) (lf 108862791794726) (lf 3350935) (lf 3350935))) (node (node (lf 319523) (lf 6420241635954756255760) (lf 319523) (lf 319523)) (node (lf 11806492703664571351088) (lf 819749701456150572) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1925351) (lf 698140415546802196) (lf 1925351) (lf 1925351)) (node (lf 3506491) (lf 7969876236634862157862) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 1153049056546455600) (lf 1138821)) (node (lf 6641602578041397330052) (lf 7822230214356251344912) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943859833552900) (lf 954863187835650102) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1098963531296833558) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187370119) (lf 13087408144) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 8264916047727113371672) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7315496973) (lf 8855446056262632734764) (lf 7315496973) (lf 7315496973)) (node (lf 16175177963) (lf 1062977065811017832) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 11544059948) (lf 1543675923) (lf 1543675923)) (node (lf 9002857885867424645268) (lf 900814488306286620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038939215151126) (lf 109963377180726) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134705544077493) (lf 9932505108) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 48932092846103) (lf 6420151563962208682000) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564843) (lf 7379481342685233922078) (lf 1564843) (lf 1564843)) (node (lf 6241820749) (lf 1080981566769725526) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 130854232637496) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3408225) (lf 8707836088069808390212) (lf 1409359877)) (node (lf 8486322024707362447522) (lf 900799095412162576) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503909063) (lf 1376332) (lf 15503909063) (lf 15503909063)) (node (lf 7986864231) (lf 828752501791981604) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793767399556) (lf 94568939094044) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622097) (lf 864774696439644184) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096329) (lf 7822284274044454305838) (lf 7584096329) (lf 7584096329)) (node (lf 16175194347) (lf 118756383326216) (lf 16175194347) (lf 16175194347))) (node (node (lf 83418980840614172431630340) (lf 98966985867316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 135802505339063) (lf 864791188308672540) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 900825487046672448) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248919773) (lf 10066722838) (lf 17248919773) (lf 17248919773))) (node (node (lf 119309428007049) (lf 864770297587531792) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548469) (lf 864777994974527518) (lf 1548469) (lf 1548469)) (node (lf 1827031) (lf 891797947497889800) (lf 1827031) (lf 1827031)) (node (lf 3309861) (lf 135253218738246) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 11074183301) (lf 11074183301)) (node (lf 1044928033423917192) (lf 117657408552976) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4899512329) (lf 8855220876281263800364) (lf 4899512329) (lf 4899512329)) (node (lf 9076870068535266164902) (lf 1071947981182058534) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 774698310208405636) (lf 783715955963707422) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388627) (lf 8855401009271242670104) (lf 12282388627) (lf 12282388627)) (node (lf 1744981) (lf 123156980039726) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 8560181037701221892104) (lf 7584194609) (lf 7584194609))) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558553) (lf 131948912148508) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311441666201) (lf 12885934144) (lf 119311441666201) (lf 119311441666201)) (node (lf 70926084087873) (lf 101166076067876) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 10478164998020038606860) (lf 86871082516496) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 116558836432926) (lf 12819292335) (lf 12819292335)) (node (lf 140752589652184) (lf 76974068727820) (lf 140752589652184) (lf 140752589652184)) (node (lf 3178801) (lf 135256305746036) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3408255) (lf 1368199) (lf 1368199)) (node (lf 59926672416805) (lf 83571339657240) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 105564659515436) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992019110461608) (lf 972885282054144068) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1302667) (lf 123156577935456) (lf 1302667) (lf 1302667)) (node (lf 134702591025331) (lf 1080950779503951900) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311307415701) (lf 98964502839348) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 14228414548) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 774711505488019486) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 104576584825608356753915930) (lf 1080987063388209228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3178761) (lf 140748629475366) (lf 3178761) (lf 3178761))) (node (node (lf 1368227) (lf 774698305845559312) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151800) (lf 1008900885806055468) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990891) (lf 85222083657748) (lf 1990891) (lf 1990891)) (node (lf 3408193) (lf 882806686598234160) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 8781532985775163473976) (lf 1138823)) (node (lf 8412526040113556504708) (lf 7379517363785671557136) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 954873085387358340) (lf 1008911880922333248) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443613413) (lf 1269808) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 107212048416784) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060967) (lf 7084333434206809341976) (lf 61026184060967) (lf 61026184060967)) (node (lf 1663175) (lf 11543756844) (lf 1663175) (lf 1663175)) (node (lf 132507057823917) (lf 1099009161364930670) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 819750800632234030) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 11543085084) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 8265096208204882935862) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975031351) (lf 118757188632596) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 48932092846089) (lf 7379382255796850196496) (lf 48932092846089) (lf 48932092846089)) (node (lf 1400987) (lf 783713205037154334) (lf 1400987) (lf 1400987)) (node (lf 1843421) (lf 15033417824) (lf 1843421) (lf 1843421)) (node (lf 3473693) (lf 108864805060676) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 9003056050843736145988) (lf 2483134469)) (node (lf 101716168335525) (lf 109960827043856) (lf 101716168335525) (lf 101716168335525)) (node (lf 4899528773) (lf 1080981569588297814) (lf 4899528773) (lf 4899528773)) (node (lf 7986798631) (lf 1044925283906158628) (lf 7986798631) (lf 7986798631))) (node (node (lf 1400971) (lf 10939367452) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 105563317338136) (lf 62126769446957) (lf 62126769446957)) (node (lf 1513271052548505616) (lf 900815588086579246) (lf 1513271052548505616) (lf 1513271052548505616)) (node (lf 16175194287) (lf 135249057988616) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516071190661) (lf 98966986276916) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642742935) (lf 100064014286876) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348761) (lf 12885524544) (lf 53332287348761) (lf 53332287348761)) (node (lf 140753864851644) (lf 118757322850326) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 7969822186296669536392) (lf 1008885487810871312) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362592303) (lf 105563719991326) (lf 4362592303) (lf 4362592303)) (node (lf 6510338137) (lf 1071941932593037320) (lf 6510338137) (lf 6510338137)) (node (lf 3227943) (lf 130856380121176) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 3277173) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 131951059927056) (lf 3154485291) (lf 3154485291)) (node (lf 7047159881) (lf 8264952087519248678956) (lf 7047159881) (lf 7047159881)) (node (lf 13282160193960349040712) (lf 107762541953072) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 94567463469188) (lf 1080971123556745246) (lf 94567463469188) (lf 94567463469188)) (node (lf 1482805) (lf 131951596797976) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 100067638165556) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 8707836055084459556872) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301523) (lf 109964249628744) (lf 87421443301523) (lf 87421443301523)) (node (lf 1405158271937314840) (lf 1080980466318344220) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 123709622395033) (lf 109959619117128) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303419248833) (lf 129753378816036) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1288081172555055126) (lf 810740301567524880) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1581121) (lf 963857190132301854) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 972862741059141644) (lf 876647) (lf 876647)) (node (lf 3424565) (lf 8707691955289546227748) (lf 3424565) (lf 3424565)))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (node (lf 90673421238059478307651620) (lf 711652312464211992) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044945627757707400) (lf 8855337969871575646252) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1080992018976014504) (lf 1098986071620747332) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1433735) (lf 11275624574) (lf 1433735) (lf 1433735)) (node (lf 103916265447589) (lf 98967321215004) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002018649834406084) (lf 117659824472116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1108019665060905138) (lf 129751768203276) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 6715326495144419672198) (lf 15033720928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 900812295054622750) (lf 516157) (lf 516157)) (node (lf 1810587) (lf 131949851967564) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 14496235568) (lf 3293449) (lf 3293449))) (node (node (lf 10773132750418740527108) (lf 94567664025616) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 864786797241565230) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 972862741596012564) (lf 1990819) (lf 1990819)) (node (lf 3547567) (lf 1071957873766367280) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3490135) (lf 8781695115361749106744) (lf 1204363)) (node (lf 10847144912192639614982) (lf 100065222246416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630279) (lf 109962437689416) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 14496784472) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 878307490654584856) (lf 110511187435657) (lf 110511187435657)) (node (lf 11142328850567594852390) (lf 95667712540696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1958111) (lf 7084369475098456277038) (lf 1958111) (lf 1958111)) (node (lf 1957999) (lf 81372987424776) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 107214061273134) (lf 1220629) (lf 1220629)) (node (lf 65424633258023) (lf 954858784151683100) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 8855446061760190873654) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805928259798) (lf 140747421515796) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84122774184073) (lf 83572547584016) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575901) (lf 810734802801426462) (lf 4362575901) (lf 4362575901)) (node (lf 8523620447) (lf 698139315229851656) (lf 8523620447) (lf 8523620447)) (node (lf 3408159) (lf 134153572876356) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3228009) (lf 8707908146763358076998) (lf 4630814725)) (node (lf 128105521160359) (lf 1008885487811264528) (lf 128105521160359) (lf 128105521160359)) (node (lf 5973286983) (lf 123156577632352) (lf 5973286983) (lf 5973286983)) (node (lf 15638257863) (lf 1107975678689460260) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932939) (lf 131952334995484) (lf 42333143932939) (lf 42333143932939)) (node (lf 11216124835161333678096) (lf 963853888912982040) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5839167571) (lf 95665967956014) (lf 5839167571) (lf 5839167571)) (node (lf 7584211053) (lf 1044909887320358920) (lf 7584211053) (lf 7584211053))) (node (node (lf 810731505810817156) (lf 100066497904694) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 1080969471201902620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 954868682575216704) (lf 53332287234073) (lf 53332287234073)) (node (lf 70927023792239) (lf 135249997512726) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 237595) (lf 756691608480759824) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 109961766567966) (lf 4228309023) (lf 4228309023)) (node (lf 12987084341976450695256) (lf 698139315498287116) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3195179) (lf 129757942218856) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2617434119) (lf 3277175) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 819738698689249304) (lf 15772000427) (lf 15772000427)) (node (lf 119310502125765) (lf 7084369473998944649260) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 130852286480432) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1187979) (lf 107212987940894) (lf 1187979) (lf 1187979)) (node (lf 64325255864357) (lf 783713199668314140) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974708232082422267924) (lf 105565196386356) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1153054011731837160) (lf 81373255860236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 100615985504407) (lf 116559171977292) (lf 100615985504407) (lf 100615985504407)) (node (lf 106115288719529) (lf 14362001436) (lf 106115288719529) (lf 106115288719529)) (node (lf 1008925627905540248) (lf 123158724870216) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3195139) (lf 140748495257636) (lf 3195139) (lf 3195139))) (node (node (lf 12819095703) (lf 954855489643642896) (lf 12819095703) (lf 12819095703)) (node (lf 96718788228421268288241712) (lf 131951999451166) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 1071941932861472780) (lf 1925349) (lf 1925349)) (node (lf 3277113) (lf 8781695104366632828964) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79791760533807327459983364) (lf 864780748316999696) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130303739125925) (lf 1080956279747117080) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 963864884029259820) (lf 1663051) (lf 1663051)) (node (lf 15906726059) (lf 1062958374113345606) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175837705) (lf 864785697394393132) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996881045) (lf 116559507521564) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 131953475846196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 13724904574675183108148) (lf 7231952416195958210572) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551489900678) (lf 131952335110256) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516139) (lf 92369580965918) (lf 516139) (lf 516139)) (node (lf 1728715) (lf 963886876946251860) (lf 1728715) (lf 1728715)) (node (lf 3195157) (lf 16375513136) (lf 3195157) (lf 3195157))) (node (node (lf 88255274414894044026257412) (lf 783705505100316688) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1663171) (lf 11678318638) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1153006726691160084) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 1062957271447273520) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548871) (lf 3293511) (lf 1044953867785797680) (lf 548871)) (node (lf 125905424130181) (lf 783705508455759888) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926090784102505085681668) (lf 1008905283852566580) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564549) (lf 882790749182656534) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 1080953530431176720) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763674276) (lf 7379472332187444281368) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 42336231399437) (lf 116559775957036) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129722466349) (lf 1044953871208480856) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731940489) (lf 107213927055404) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759956) (lf 783720896249823260) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65426915254295) (lf 105565330604086) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443547861) (lf 9445705820233207054348) (lf 16443547861) (lf 16443547861))) (node (node (lf 48929945346069) (lf 5829855753602429288464) (lf 48929945346069) (lf 48929945346069)) (node (lf 1548459) (lf 8264916051025648255006) (lf 1548459) (lf 1548459)) (node (lf 6510321749) (lf 14228111444) (lf 6510321749) (lf 6510321749)) (node (lf 3293463) (lf 118759604551736) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7158066364012550996100) (lf 3440987) (lf 9076689904751377694788) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 8855301925681393827856) (lf 100617059360903) (lf 100617059360903)) (node (lf 14430052551) (lf 116559507521612) (lf 14430052551) (lf 14430052551)) (node (lf 7986815079) (lf 17181139072) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379454313395251101828) (lf 89620399243288) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416622125) (lf 819738700165857304) (lf 35737416622125) (lf 35737416622125)) (node (lf 7584096333) (lf 819750798149206062) (lf 7584096333) (lf 7584096333)) (node (lf 13503521126143666995246) (lf 101164197019656) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 46731190542357) (lf 95668451393582) (lf 46731190542357) (lf 46731190542357)) (node (lf 101717107957927) (lf 98961147199516) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 900825483691229248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1040507) (lf 8560262109091584475156) (lf 1040507) (lf 1040507))) (node (node (lf 101715094446217) (lf 783705503086903312) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953559213) (lf 8855256897381701435422) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 85221278351368) (lf 15101321431) (lf 15101321431)) (node (lf 3195173) (lf 129755660517446) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 128105521160329) (lf 116557896908816) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 7822203208151649861676) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 972868789379727398) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017446539126980612) (lf 92369916772382) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282405043) (lf 8265096191712208519192) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 117659421818926) (lf 14430134419) (lf 14430134419)) (node (lf 7584210993) (lf 8707745983091911983112) (lf 7584210993) (lf 7584210993))) (node (node (lf 954862087250813060) (lf 1080969474624847936) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1515577) (lf 116553870311452) (lf 1515577) (lf 1515577)) (node (lf 119311441764505) (lf 123158187999296) (lf 119311441764505) (lf 119311441764505)) (node (lf 70927023743073) (lf 9445840933719586553878) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 10478020865789331144716) (lf 7379409277394614468624) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575607) (lf 10603823134) (lf 12953575607) (lf 12953575607)) (node (lf 1153045214564942040) (lf 738675560435449868) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3359023) (lf 135255768875116) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 26941055131685) (lf 1008889885857382424) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 864785691555921964) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108474212521) (lf 1071957876786708536) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1302673) (lf 109964250382408) (lf 1302673) (lf 1302673)) (node (lf 93091568025196665124454420) (lf 954849988058529820) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 1008905279020564532) (lf 117112149942421) (lf 117112149942421)) (node (lf 140753663525096) (lf 91268860657676) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100615985488019) (lf 1597516) (lf 100615985488019) (lf 100615985488019)) (node (lf 101716973658265) (lf 16107044892) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007711) (lf 14227767372) (lf 1007711) (lf 1007711)) (node (lf 3449251) (lf 118758396592166) (lf 3449251) (lf 3449251))) (node (node (lf 352291) (lf 6641602564839673528336) (lf 352291) (lf 352291)) (node (lf 141300197744825) (lf 864785697729937452) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990887) (lf 10403086356) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 9076689888258703278118) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1153051255569743920) (lf 1204357)) (node (lf 8412526040113757855906) (lf 98965710602256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111478853765) (lf 963870387090407478) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1107970730551590934) (lf 16443580645) (lf 16443580645))) (node (node (lf 84122371432581) (lf 79173293203472) (lf 84122371432581) (lf 84122371432581)) (node (lf 1062952877763625100) (lf 8855211858086892765208) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928551661581) (lf 123156845821996) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1071984265065775208) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 13087637548) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 94563100622876) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 1008906378532192310) (lf 119311441748167) (lf 119311441748167)) (node (lf 1103514964915290292) (lf 101165002326036) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759285257) (lf 6641512492847125954576) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564827) (lf 8264925058224903012382) (lf 1564827) (lf 1564827)) (node (lf 6241820701) (lf 14362329174) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 134152767569976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483101701) (lf 3440993) (lf 8781623064364780814404) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 7822320286348798918672) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430036103) (lf 11275321420) (lf 14430036103) (lf 14430036103)) (node (lf 7449927751) (lf 882795697320525860) (lf 7449927751) (lf 7449927751))) (node (node (lf 5033517067) (lf 95668450738204) (lf 5033517067) (lf 5033517067)) (node (lf 62126769446959) (lf 7896071238244798824472) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510157841) (lf 8265006131814288850990) (lf 6510157841) (lf 6510157841)) (node (lf 132507192090799) (lf 127552476479496) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516071190675) (lf 1080962877555081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107859607) (lf 100060658843676) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603593) (lf 954868679756578880) (lf 48934106603593) (lf 48934106603593)) (node (lf 17248919741) (lf 101165136543766) (lf 17248919741) (lf 17248919741))) (node (node (lf 828746454143238280) (lf 900799095143366672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548461) (lf 7822284265248361283614) (lf 1548461) (lf 1548461)) (node (lf 14967038111) (lf 972862740790706184) (lf 14967038111) (lf 14967038111)) (node (lf 3326245) (lf 140750776959046) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 13221666949) (lf 13221666949)) (node (lf 1044936279962468488) (lf 963849493550907408) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 57730333745221) (lf 95669054717996) (lf 57730333745221) (lf 57730333745221)) (node (lf 1908841) (lf 1098969578946330662) (lf 1908841) (lf 1908841))) (node (node (lf 79174300680324) (lf 864780749256523806) (lf 79174300680324) (lf 79174300680324)) (node (lf 16308953267) (lf 117657945423896) (lf 16308953267) (lf 16308953267)) (node (lf 48933972369429) (lf 1008901982499110958) (lf 48933972369429) (lf 48933972369429)) (node (lf 8657969257) (lf 8707754990291166740488) (lf 8657969257) (lf 8657969257))) (node (node (lf 47832447000599) (lf 105564056043584) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953542169) (lf 622620) (lf 35737953542169) (lf 35737953542169)) (node (lf 123709622493385) (lf 954873077803089992) (lf 123709622493385) (lf 123709622493385)) (node (lf 17248952545) (lf 107763145932836) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663780156267462668) (lf 711647914417700880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 954849990877544478) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 828747552983023628) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 140753863966836) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3441023) (lf 1630343) (lf 1630343)) (node (lf 59926672416781) (lf 7084261376612771282968) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906121) (lf 864785694911365164) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855486620552901755048) (lf 1044942876092203076) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1433739) (lf 131952670957680) (lf 1433739) (lf 1433739)) (node (lf 99517816152213) (lf 10603446300) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704738771093) (lf 8265096207105371308084) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443662547) (lf 108861046964236) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 14228676692) (lf 118208171532423) (lf 118208171532423)) (node (lf 833265998702641304) (lf 783718704742776862) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1827037) (lf 15033172044) (lf 1827037) (lf 1827037)) (node (lf 3211529) (lf 12348489776) (lf 3211529) (lf 3211529))) (node (node (lf 1400995) (lf 7822194185559232315408) (lf 1400995) (lf 1400995)) (node (lf 140750441922748) (lf 1080958479844114476) (lf 140750441922748) (lf 140750441922748)) (node (lf 1925315) (lf 828747553519894548) (lf 1925315) (lf 1925315)) (node (lf 3473729) (lf 891813885987192880) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 9445615772429915291704) (lf 1204359)) (node (lf 1368103) (lf 819734302119346192) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1080969474960392256) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906676933) (lf 12349300792) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 774708756306296856) (lf 110511187370117) (lf 110511187370117)) (node (lf 11142112670088899674150) (lf 7379481339386699038744) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1958091) (lf 7084360467899201519662) (lf 1958091) (lf 1958091)) (node (lf 16175177901) (lf 1108016360619688046) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508519) (lf 94566456066076) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 116560447045686) (lf 119311441649815) (lf 119311441649815)) (node (lf 13798700558169410289718) (lf 127553281785876) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10330573011789929414664) (lf 684626313297985552) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 855787295240175770) (lf 7084360459103108497438) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810645) (lf 16107159664) (lf 1810645) (lf 1810645)) (node (lf 3490077) (lf 118760409858116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 9076843027138708570180) (lf 4630618117)) (node (lf 92919941079177) (lf 900799098767605776) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964805) (lf 14362673238) (lf 48933166964805) (lf 48933166964805)) (node (lf 6912794663) (lf 1062939682415673380) (lf 6912794663) (lf 6912794663))) (node (node (lf 1663115) (lf 13086851100) (lf 1663115) (lf 1663115)) (node (lf 62125695672337) (lf 864774699795087384) (lf 62125695672337) (lf 62125695672337)) (node (lf 1513271053890682896) (lf 109962840309806) (lf 1513271053890682896) (lf 1513271053890682896)) (node (lf 1080995317913796782) (lf 140746616209416) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 864791194952532022) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802505322647) (lf 105558217064476) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332425) (lf 105561572606016) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753864720572) (lf 127553416003606) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 972878684850667656) (lf 1080943082922541072) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4362592287) (lf 864777998329970718) (lf 4362592287) (lf 4362592287)) (node (lf 8657838175) (lf 1098963530357309448) (lf 8657838175) (lf 8657838175)) (node (lf 3260711) (lf 134154915053656) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3309941) (lf 1543577607) (lf 1543577607)) (node (lf 90068884478223274941366282) (lf 1080943083862753296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5973286921) (lf 8855247897879028072492) (lf 5973286921) (lf 5973286921)) (node (lf 1621353597059760200) (lf 108862053597232) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 94567664820356) (lf 10940039198) (lf 94567664820356) (lf 94567664820356)) (node (lf 31339638579237) (lf 1080947481909264408) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 819754096684089396) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 9076842994153359736840) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 100615582834835) (lf 1080973874818842696) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719541) (lf 14227767324) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 8855392028460266979400) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 141303352131776) (lf 130852890460196) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 10551960982613777399830) (lf 864783497096069136) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 70922862567481) (lf 8855446048566051340318) (lf 70922862567481) (lf 70922862567481)) (node (lf 942183) (lf 972854493581082636) (lf 942183) (lf 942183)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1122313) (lf 878288798419763216) (lf 1122313) (lf 1122313)) (node (lf 90673421238059478307651596) (lf 810740302104395800) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8560262138234951729288) (lf 109962706092076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1107993270875504708) (lf 7449976939) (lf 7449976939))) (node (node (lf 1433759) (lf 783720904101576748) (lf 1433759) (lf 1433759)) (node (lf 101716973625493) (lf 105564391079964) (lf 101716973625493) (lf 101716973625493)) (node (lf 8117540287063797563540) (lf 963869284760207412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007157) (lf 134149814779916) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499755) (lf 954855490583167006) (lf 499755) (lf 499755)) (node (lf 1827027) (lf 1032268) (lf 1827027) (lf 1827027)) (node (lf 3326217) (lf 15570108464) (lf 3326217) (lf 3326217))) (node (node (lf 10773348927599370608674) (lf 774698309201002512) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 581699) (lf 95668786528302) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 972858891627593748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178821) (lf 891820483057057840) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3178841) (lf 8781713129760258621496) (lf 1335435)) (node (lf 100617059377319) (lf 819734305474789392) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027736550504451858498) (lf 954873083440300104) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15369543845) (lf 15570526312) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 89620398833688) (lf 110512261177481) (lf 110512261177481)) (node (lf 11745452199) (lf 7379508360984463310872) (lf 11745452199) (lf 11745452199)) (node (lf 130856783528134) (lf 7379517380278345973806) (lf 130856783528134) (lf 130856783528134)) (node (lf 69826572574767) (lf 6124994647185017716744) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004465171) (lf 1008901984982138926) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633258007) (lf 963865983540641820) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 123157516910646) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 135805928259766) (lf 882786895388868628) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 101715094462613) (lf 684626316653428752) (lf 101715094462613) (lf 101715094462613)) (node (lf 4094074925) (lf 7084369466302363254814) (lf 4094074925) (lf 4094074925)) (node (lf 6510338079) (lf 698140414741495816) (lf 6510338079) (lf 6510338079)) (node (lf 3440927) (lf 135253084520516) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3260777) (lf 9003056051943247773766) (lf 9463472261)) (node (lf 128104447402121) (lf 1080943082922934288) (lf 128104447402121) (lf 128104447402121)) (node (lf 7047028807) (lf 16107503728) (lf 7047028807) (lf 7047028807)) (node (lf 15638257831) (lf 1153011674963247140) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 1335324) (lf 24740957921293) (lf 24740957921293)) (node (lf 11216124835161333661712) (lf 1008889885857775640) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14430150867) (lf 8265096203806836424750) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 1071931485487235080) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954846693886673028) (lf 105564055633984) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651925142) (lf 12885426204) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691760790363645214744) (lf 8855401031261475225664) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 115457138711704186634616894) (lf 140747555733526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 253979) (lf 6346391609265000529936) (lf 253979) (lf 253979)) (node (lf 8523341879) (lf 900806795349000222) (lf 8523341879) (lf 8523341879)) (node (lf 141302345490649) (lf 698140415009931276) (lf 141302345490649) (lf 141302345490649)) (node (lf 3375405) (lf 130857453863016) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 864774695634042904) (lf 11745452171) (lf 11745452171)) (node (lf 128106595147973) (lf 819749695282135084) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 134150821412912) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671497351) (lf 94569275613228) (lf 10671497351) (lf 10671497351)) (node (lf 64325255864341) (lf 819741997224149020) (lf 64325255864341) (lf 64325255864341)) (node (lf 102762974726248130400518164) (lf 864790092957876276) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153054011731837160) (lf 7231790286609372577804) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 118208171548823) (lf 123156241842252) (lf 118208171548823) (lf 118208171548823)) (node (lf 106115288719513) (lf 117656200593436) (lf 106115288719513) (lf 106115288719513)) (node (lf 1008925627771322520) (lf 131954818023496) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3219847) (lf 11140464678) (lf 3219847) (lf 3219847))) (node (node (lf 14966579351) (lf 1080956279210246160) (lf 14966579351) (lf 14966579351)) (node (lf 11806492703664705601592) (lf 10604232734) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990885) (lf 1098963530625744908) (lf 1990885) (lf 1990885)) (node (lf 3359035) (lf 8781713118765142343716) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740205138888510980100) (lf 900827137522073616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130303739125901) (lf 11275534360) (lf 130303739125901) (lf 130303739125901)) (node (lf 1925323) (lf 1008900880974053420) (lf 1925323) (lf 1925323)) (node (lf 16040943819) (lf 1071965573368102982) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140957193) (lf 900814494413422636) (lf 1140957193) (lf 1140957193)) (node (lf 134702859460757) (lf 117659019165724) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834291348) (lf 1080962875072053300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1675403389523623988) (lf 8707691942095406694412) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 7896026205551422750854) (lf 131954482593904) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 417835) (lf 6420241643651337650206) (lf 417835) (lf 417835)) (node (lf 1728667) (lf 8855446078252865290324) (lf 1728667) (lf 1728667)) (node (lf 3277077) (lf 16509747248) (lf 3277077) (lf 3277077))) (node (node (lf 99517413531813) (lf 7822203192758487072784) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 95668786937902) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 10403102742) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 1071964470836232240) (lf 3293509) (lf 3293509)))))))
set_option maxRecDepth 524288 in
private def p34554 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc3c1c8630f05468e18a821ca34315f428f519f87f2012c20b43338a320ccc0bc5183a3060202042c1e50109467617d8140a3371bcc38f515f8c7a0fec231915ea2d30fdc1909169230e45f68be8806a3330fec306804b08be105a8c8c6112321432e1fd863b08c6432a8cbc59521c11bc63788396a16f173c87c423183da08c23ffd0b70ffd21664318858a32b18f422f91938c2219c288ec4f305f61c3a042c6352239020e04180010109464622f866aa31f0cc4118518d87ea00c4205518b817204228c2c3f92309462631b90f8a2071e443ce47f9a2061fe28c2c04f2309461e0f286370439433e31f90cea30b11a420c510d83ca062418a910d0105460e3bb91818fd2202488b517fa1322012293c5270f7545f641487b8a2f7190484491798bda1ada8bbc65721d220e28bac295043545ce1fa860709a2102a293c7e91012108a292c5250aee149a8b8c547097e148a8b7c4d3081545b62af84270ab145ae30d84eb21e541a61fc9068a2d318cc28484248eeb20a43ba51678346019405443438c8e01a4218434186820e2c1a15165807e041c39251638c1e19c286fc1e321bd45860bd8179001e039c052515f8a2e10c28aec00f001605d28adc00b02ed45660f2821b221602028abc24708de02aa186c20502760c261868385061145560df87270b3a0f1439f905903ad454e2d684270a3d45462c985a70b89425e03a9096a29f057c2d7852282fb16a42e4417982fa005c0bc4f099e123c547c381851e693c268a78f0f031a3c228a7c193030e3cba8a6c10f0279452e2c9854f0b8945262ca874f0b911f0e42987c2a28f127c05b80f8a28b18a432b51438c3e08528a0c4e70b0544fe33d86b6a27b03b4013513b8d3a127a89cc3cd067544de0878176a26b176c2ee86b6a0c70a6c3939062a267030c5a548438fd2210a3adc62b00c2195c3ad8838a26302c407c512f8b5a160a392c0b101a11c8639085e70e4944b60f682338c9208ca895c56f0ae6127a894c3f90b26106a2e6c387071a0fba2e5c5cd0ade172a3f3c87507021fd43f3486f864a21bc3ecc8610fb1449e143828f04b6033a892c0b1019d448e0e280cea24307bc12d8026a23f18cc02d842321ea020a87cc05b21f1447618b821ca2370f241f4475b8eb6200c2115119803217da88bc63708470fdc211511587ee018421251138f5621564278854a2230b1c1cb510f83da19142fb510d843a442e833876ca213045c28884caa20f018c86e510580fe1e9e3d3910390ca1dba41ec83d0fa3216c3e851018caa086c87fd067107143f643187cca1f743a440650f987ee108c87bc07f21eb200c431876c902f218440b50f387f211ac0228418a1e318e433650ef876a0f72876c39d07bd10261fa84089dbf00d401e8ede883f0fdc20f50eb8f4a43a6431880283f3078c0fc50e780ca0292872c6390cd5438e1fa85fd08961022870c5a90b89437e16d85ff007207ea3edc5fd089e195a1a8c3510f62218c3ed50dd84b202d407c50db8e161cda06bc10f027d034e069800d01ad05761e7815ca1ab43542de50d9837e0ef40a581d6a1af1c1c38085f6a1ab0f84286c83110661fc20f0c1c103c10fce28687670f3d051e39b87390dda18542fb41418282003c0a343f183d6010c30e82f90482084a056c3f307060fc2055c0ad001602aa3afc04f08291d76004875f0eb9434e434882a8f1b21843c650d18c22104a867c1ed065e08f411850cd8d86189432c47818bfe07e23b0c7610f01432e28a8430a19302d414f80f8a18f183c33650c5859e0e5a861c2c7067943064318838a17f0f945a780c316291f7642787dca17b0fe40f58051004d42ee30b8412a173185c20d50b5a16a195a3bec8650ef921264318848a16f1d8442b50b5a15e20ea859c61f00a2105a858c8290ffd42be43287a6a15b1bb439150ab85aa0db2854c111072d1ebe026830102851d963b287ae9043213c41050a18402009a3cdd0a10f35429e0f68232a14b04540ba50a3821e05d2850c86b105504de0988137004d427e0f6864b046542761d483eea12b2b641b48c408ffb1ff43bfc84f0efd001e00380010c06102484a8688908f216c423509b8b2a0eb439c509990ca1fe284bc64b04614256423885b0ff520763c8882c8f83219c3e0481b906620723b3c7671035424e3ff88290f5942463ea88610f25423e3fc8865107532a61dc83c31951423612c82a4a11718ec33546758bb61c7a339c6730bb619d2844c6410e3d421e1d383e8a10b0da41f4508386ca415a840c1ef03e20e5a83fc259051541f63f6879190ce1e4283dc36d1edd41e60ff83ab05091f4e43387d2a0ef0ff41ff8582a0eb12f4286507385d641b2838c2b907c141be163906d84b20eac1cb506b827206e20aec1c102ba0782834c61b0831419e43187b0906f41441f147f390ea0f743b5c76b0fe517663ad88370bb1418e8318740a0cb0d840458161036d418e43887c990a61f223e3c86b0f8d41860878026a0bf12fc27c505d8fd6416e435879aa0b321cc3d1c8330f4521a64358868a0af0e941f4505587560a1a829c3e120a321a443587eaa09f0ed41ce81bd054e0f8405f87f1039a1da63b4879687cb0f9464180c113e90f9605f80c514810f8e1f2837507c541360de858b073a072a825c1bf0b3e0edc0eb5049814206e2823c47f093d) (ReplayFast.packedGroup 6 0x10f4212526184d627d292fc60b03f2424c205525d8c7e184c92dc231045e084c8378210a4b3187c108481fa3aa141440f525780ca0684051420d8086083285ad0df0bfe42d292ac5ad0a3d494e85781faa4a301a423380a6a49f1dfc3d5524d808a11b40534c0f868e0d0418a8c0ea49700f42ff8655107642bc0fc924984ca4592401c03d081607ec2668802a4770cbc84f923b235d491e2d98756a48b18dc030829510c5485e01d9216a487192c074822ea4832934528923f8a5a291a91ec2a30c8a429a87fc10f21fe44da430c2a310c148ee10f80f702f13f5e7eb8d0aa4731324379811aa3ab017c8ea523786be0fa233ec27f016719f40595235878e0faa8bec0370916203625a880f101a4264874917ca4670b1c18152318a6a2932917c2610bed423e8478658a45b13cc20d522b8da21962914c681016702cc13152279a16122c90c5225a11e1942911d20b22b148861e583eea43f2b5429a8d8aa43b18e430686d50cd9469e0c091a6a1c71224871521ba1c6486632d84b4a42f134c20352158c1a19b2909c4a714a948462ca8732a41f1e44826520d8bf619428d1c05d2345482e41c9209a1d2445a8bbc629084617f48bb4fd98266046a685c0371fb12eee303840a97432e845dd814b1a152e860a7814d1741481e2768418a40b18ec3385203862a4602900c23f00ce029a8ffc63b237d47f6166811aa3f7173c204517f806e18a47ec917f0849196e3f287fa8cb3196c2e78658a0d313cc83451f980d2214a8fbc04522d1478e7188582a373176c20b51b3a132101a8d2c48b081145f68dc84089fb7183436a866e9faf423c8ac486b90d63f6c2258fd6a2df45642fe803b1076426420551698c22105a87dd0fb222d4586315821aa2b317f432a51018c8610c287dd0fb096d3f7636886c71fb93f6624590e290d710fc21a8fd890c7218c88b48678c2e105a432c7550159218e40487bb04352186322822e90bb164c0be485b8c9610c2429c63d0861213e0c391a4906701ac8b0483180b24562414c62b2201209e32091e2904b01848be482380c245a23c0c0612365078e0f18780839706f40e541d3837e074a0ecc1bf03b107de0f181f683fb078c0fe41f583c607d20fdc1e303f507360de81cc839f06f40e741c7837a071a0e4c1bd039110161fa8404880f0fd4203440d87ea10320ebc1bf03ad07560df81d4884b0fdc212421b83ca086a10cc1e504311d0e39387428e7f1c9c39f47418e4e1d023fac44f22dd1e663fa87988fd320cc41847638fd21d8a3bbc7e90eed201e41488068f0f20a43c3480b90a6202a3bdc8530ef51f5643087d48fc3219c3f0475990ce1d623f1c86b0fc51f5e43587d69023213c42e47e590b6204212bc86504ad1de643287788013218c004456d904e15b23f1c8230ad91f86412856c87031f941c047bd8fc60e023acc7e10701095e3de825680131d6400447638ec600228a8c54322a1455e0d69156a30f01848c3434387f60d0a8a1c1eb228544261ff9108a22f018488b4edf80723b7a3afc3f90ebd421e1e49086a1770fe485d50b987f242e2868c3f921a1432603690c88237070c08d426383de098a117c1ed045d08560f58214842707ac109420f83d6083a108c1eb042108ae0f6822a882b0fe420a441b87f2106a218c3fb08610b4e0f882d289970ffc265420d83d6083220bc3f9082d104e1fc84128a3b191c28e50cf80e2433a84fc075213d42ce1fc90b2a3eb0e441c6833ca3e7009c2f4822ea3e3055401350ff81b2009a3edc44f0fb50a3e2e886a6843b18ac0f290ff04390a261448387051d47be35a86e0a2df00ec8b751ed88ca0fec28a8342a183011423847b18c521ec48609144a33f185c8cf506f879a41ba3cbc797070220cc3f2480385aa050a3ddc7e90f751ec60f283f70f62200c10e8425061e14040bd51eb864e0e5a880c1e5052a1b0c88051e9808a11ac8b351e78cf6411a3edc03b0fb6423c8b750ffa1fe195a116c1ed06621924116518f83da463a40ac867102945be1fa85fd22dd479683e83daa3ab0fdc8ea50ad8c920cc485651e3a2f21c728a0c4f12281102e1fa840aa3c317ec32b51df83ca08728d1c1e50c56468a8eec3ad072d08ce03881ed067208ca8edc6290845425e0f69096a3b300b40c88080a3af03bc01351d58a0a10928bac1e522e9425e1979096a3a717f431286c30ca9474607e807ea23b1bb430d911ca31f19248c748438eee210c32a51cf90861dda8e2c1a723894736885807aa2bf01cc8af51cb8932160a28ec3fb00e6147421851c98a6e2b22422c865108943f687e82ba8667069419951c38c6e01840f282952385471e0d491c5808202a28e1c67704361a9c3dd87e910a146163089184a38303a4055518589da46123efc86b0fbe0e028c8c63d232146fe376871ca2fb14148be51bd8c1a19ec36a869aa3770b7c26a812ca373173c21151b78eee1fa4404842187ee10828bec3f722f946d61d68302a2fb18dc8be91b3862a461a8d8c0410149207e4018863103e14fa8c0c0612302461a8d7c1ed212d46b60ce80a889ff13bc2af44fb89f615c427f5181a3021eea8d5c60f0db243c220cc3f9083145f68be8424a35318ec33645798afa15e428f50fda1fa1ec2293c63700c2149a8d3c9e1013a29fa8c9c63f047e11b48c951a58076134c086840b02a6)) (q (ReplayFast.packedGroup 6 0x39c49e393bb1c6d4f1e72583fb1cfa18dc1fc8e71006e178410893c71d1a09146d980fd087643e29e3ce4b07f639f4030863707f239c421c85fd278e201c21153c78c6e210494553c3a1322eea9dfc1c3038a07b401383f907f617849df8ddb1ce239f401b93c31c6e084411b82391b663a3407e8453278b18a487c53c387f239c49ddc26b0916241a481c3f91ce2182c135803707f639f4470823f1b6610ec9dd487b90f60fec73e83f91ce210e40f1890311c21eb404f87751b664f0602d807ea77f4ee41fc826d120e4ef624684891ba14eee02d92eaa77317841fd83f9277209bc2468906a773070c6e88dd31b8e180c1088235046e08e46e78d9b1bb200c4229805b0d9618a432a883b108242643ba840b010213340c0818f027e36f29dbcddd1bb617e41c483950516372c0e1838f038a3724152829511f209b46e381eb217a009c6e883fb1ba6018421c882891f3070c0e288f911ee009a9dac26d1b8d4ece0a681d4a1b7165c1d690da841f0be410753b1818a07329d7c21f06c2093a103c669049a07ac01382070bed4eb629b8a34a75727fc29b89faa75319fc2c153a78b164c420b7c16902de009a9d2c59d0e4e06f42c587e0a747149429484bf0abd4e8625f854509ed4e061809380a73f1a4c34685f6a73b1c0c38485f6a7370f3c2d7817103c14e662cd859d1a854e5e2f385db0e1d4e562c5938aa72716bc0af81e0a723162c9c5881d0b794e3e0ec879b8f3616f29c6d05b078a07628aac4bf0b5a109c2a291530a421c440a49154a7170e8c05f81cca71316742cf8bb6a70f0f2c3ab5385897a14c426d537f87360a9c9bf5383813604229c0c61d042915ae1b082230491120e2b5848309b14dfe12a8276a6fb087c1a0537b843e4de68fa82a4a6ef058c0db46958b2a1a529afc59526bd4dd6263811aa6e70f24842537187521ce29b7c06d04554db615582550d0e031413b536b8b2a05f29b4c69f26cf0f142d28740a6cb04bc09a8026a6c7186410853618792420a9afc7530e7145e62f39178a6bb0cbc03890a2a6b716543a9817ca6b30b0c3f353578ea202b29aac255055609da9a9c5a70b911a563a7817c844f089c89c468f8d2a1a3c2fb5351811e04229a7c3b90e7d48de1e39236a69b0cec19e8165104d4d2e1ae83e8a69307fc1648302a6670ebc999534381964d0a9a3c63f0cd54d1634f8740a6870324013534183fe092299fc2c7060d4cf630b8418a6671654999533b90d21d0299cc6b505494cde261811aa66b1e6440c53338e9e4c72998c74f0b954cbe0ff932b265b1ca4143532b83fe0c12994c3a7260d4c9e25f8520a64b152c870532382720c1a990c55121c14c7e0368026a63b1a5c39c531b8b56057298cc7c905314c26393871505864c2298bc3a9260d4c561e2873f20b20762989c7151b154c4609281caa61f0c2c986c391050d14ee6af853b1b094c2e39e8e78a6131f9c3a1530787920fba982c7150e7d4c0e16187dea6030e7c2c680c525ff04ac0e752fd86d202b240dc81b10e54bee3c8878aa5f313e427a804f10cd3d061e3835720ad0ba684882e89d730524388833e9d430f1c1af83ec9d3f3d04750806100be3a7a750cf411d7201747504f4180ae016402d8f40a1eb01642228637010243d421252858c164a1297bc19d226d4bd630992f3808608428fcc46723f14bc60c792830f4e020a830c06b20c14bbe0818082a5db18dc10d51dd8e1e0b1c8ee52eba50a03f488252e980da48f2973c02f01fa441496552e581fe020a971c62b00b245848ef82c307760a6c3e487bca5c318ac2ff86d10ca94b7e0248108977713545dd486180da218296ec77510824b6e3158656a4cf00b42289266a5b3012410852d788b2196296ac2db03e94aee30f92baa5a71824170807b25a31e9c0fd52a7809a4a9a401c60b10050d561ec835485fb013417e914ca59f013430e83010425292e519842714954b360258414a40f117490352cb8bfe4a12964c61f00a2106a963c07f24d71dd493552c58c52111c01792c38bfe210a340c68104c54b060188080a57f17fc31286c324da4a1295ec235212d4aee02884189087210c03f45138a26143c2c147b78f6e07ea95cc19501054ade276875ea56b182c93352b38c1607e41328724a563014492e5069809e41a2957c26b05754ab63049284a4bb08e492e52918c224a428e5c495239545d63189174a55712d4954c7e50ee14a9e121861325470bdc10946ab85ba4a8a354c60f0cd5175635485d50d554a963058408a54718240fd4c0185b630028d2c60b23494a86317802b01fe43e2927c2c7067d1ede927812c8eff1dfc3db529f8c224a762348670a53701fc885821aa53318f494bc4630ce14a5631f8670a52701c492e529188be105a947c64b045d4a3603380a8a5171b4421f8654a1cf068c873528989163072943d22508114a1601a826b03f14a0e01d82db03f5459e2378043048a459a940c05d062a477a2b6c8170ad949fe30e8212a4a7494c41d527d858e0f3419f483d857620f432c527b875641fa93cc61308ce49de31e8670a4eb04e482f527382b2046a938c2450086019c92e526f8c260842936d0af10761952935c8410cb144be25f912e8aef15dc2e25269807a182c93382db10021d940fd526789a6102a932d2090f49497e9058654889f113c92f52638a0a) (ReplayFast.packedGroup 6 0x4f7295fc02b25ca31ec0c0923da782381a705ce151b42040c3ed93d5247a384470593e29a9f38546d087db040e1ae408193db0056353c86693c5247b193c2c0857b0aea15fc8f192e7257e016402b8e7f1c8a3824430923d27cf0cbc12853e59cd64b1471750cd8056040c32781c3038a42f423a90cd278a39aa866c1eb03860714685848b1fae20044aa8c1d168618a43bb8027040a4b940268ce1024a37ca6a7cda1040e38543ed93db0c9e070c2ba857f038a0fec86693e31c6607ac85e80271cda11ec0268d0b091613dc6fa88011686353c093877725c94f8e95f849b1d1143361038e150fb636849ed8e0b219a3842004c0bb001143361038e151b421f6c9ed849b0d72040c70583fb038607140f590bd004e01349138e731be243349f0c02b1076210484c877525ca31ec0c093dda7824f729efc83b2132342a9eec1c3038a380c85e8d0b1c0d382e96592e7257e1eb402b877525ca06049e0849b1c154f6e08186b91baa22c49e98dc7005e4f643ba88410d7219629ecd2ef00fe060402b93d8a7a722c41fd81c3038a07ac30c90bd004e3744014804d1b7a4f4c9778c7b03024f669e08dbea7a71dbc3ba909910822eec8e991591bbe3774313862b0cf637846e486ed221d22c60e181c51ba64f4c314805b217a374401888b122b14f5601593c4a7a7371c6e992c580b64b12915c07f00b6386a856c5810af6127a70bc0611051383628a90ac8fb738540e181c50fb638346cd8dab217a385c6d14e0d9c3238540e181c5217a38346e385ff005e48ac41d8841215e1dd40fd92ef05aa06040c581911b7e36f4027914c9c1b385c07e81c5038642f470689078056070c0e092e500fe06040ca818b00b238b470189071c51385e96590af27ad1f6e3ed8e14884b016c21247db8fb638363ba884124551f6e3ed93d51c1a42649eb4e0d806217f420087f5081645cc2668e1727b603f4972807f0302383402c8e4f233a37aa706d3db01fa01fc02d92e5031606040e181c503da4f6411a8e0d1be6014c9e94e0d838238329edcdbd1bbe0bec0a08181033e020402b8dbea7b3070407e92e500fe06040c5805b27b238369ae814105f638329eccdf3212e37923edd3d51b3636a43ed86250c4e18ac6da8db91b4a0cc497447db806e17f40e186570fb620ec6ce9099215e102c8b99285099a36dc6d182fb009a05129eac5fd03864f5432b87db1076210484c90af0eea4f446cd8d9d006e4a1420591731b4613346db804d060205129ead3d527af20ec91553d58c5618a40e181c5213242bc3fa86d10cb221043ba93d11b3636b46d28d9d250a07b46d1804d27a70fec01353d1832a4bba9e6c67b221d3a1674287291d0111de1fc83fb08ed4f060e181c10a2e05da9dfc5fd0bfe39540288e2aa77b016c9dcc19501014ede2e185bb12e94ed62dd8d6ea52b134c6134e8d8c1a1b543354e7d83860e3c1c981c102ee05fc0d2833c9ce3184423492948d771aec3294207840e385272dc101091627b2103c2071c4131ee02b818300f521ee1c48393161e31ec5f4812b10f6314c1b3830290f721ec587420787120e5414582071d1a368472d80451c3209bc73e4e5b9b3601140218e5b1ce1486690c84089d1b3a346e14e9388b2126c73d4e8d81fa09bc03b8389072a0a2c246810913d939f62478c829ce34ef46414e4b88121fe403f4e378202366a6edd0af0f9d36ce6d98051008a368a6d9cdab008638ba6d3c32f22b92a262268e72924711346e84919838607040c0818f030638b47018907865e05d2481c59f271d22c68e7807e90f7049c54446bf8c7e08ba103c389072a0a2c0e1838f038a081c43d81eb03e642f49dd8907004e0fec48188b104de4ee46ee8dd11ba637249db82a50d7e0a546ec8923048a19a46cd843b123122c61fd8395071e376c7498e711cfa369c1528e4b052a247406288b09b4f18bc01b8237047236cc74680fd0876016c03f86c3121f473c8ac49039c420e241ca828b038a070c43d93c703d6009c48381f3040e0e3c9dc82a527a24ed243dc20707120e5414581c3071e07146d38e5b10f60a940f6890f004d21ee72d93c7038607140e088f9276a4f447498e37052a00d472581ed01f2009c07d887b12063a329dac8f9038607146ed8ddd052a37240f6802707f24ef272dce5b276a376a72dc26b04de38da6d3c389072a0a2c72d8da71b95081e1c483950516081c72d8dcb120e369e715827127a1241e6e58e5b07120e5414581c3038a07ac85e93bb004e39541fd848f0c0600dc72b8907116e02fc44093bf12aa102404f88011b4e1ddc9e053bf887210ec72c82451b4d4eee0e181c52799081e9dd8389072a0a2c9df820704de4f4624693c6840f070c0e281c10d9a4f446e3826d278e4ef41fc80270bea178c2f585f111be242c20b86b5040e027c07c53d18936374c0e181c5038207ac85e80271ba24ef421a88eb12c6255435a866901f2027c23a53cf813e19a423a53cd842207ac2f08026a7970edc1ef53c7838607144828907004d4eee1c4839505164efc0e181c51bb6392c9dd802703d6178c71b826b11be4f1c73893cb1cfa18dc6ed81eb1c6e09ac46f88ad006a178c4828417018210cc43c90f9013e36ca9e5c4172793118422f824ca78f0e241ca828b03d638dc6ed826b091624129ddc389072a0a2c9df8ddb07f2))) (q (q (ReplayFast.packedGroup 6 0x385408181db047221420edce15023e0e541c4828503b6457c6e183530ba209ac638848b0f6b39840ca8e6c8ba338b40ca8e3286a74bbc3b790af1c324a1470841db98ee370c13581031c7238b47018e2f0d8e062424592ab25dd047e103860d038a070c1fd80bd03da009c70a839507120e4c85e845f009e0a1442d811f020617443e687cf0606076c28e81b50f6a224c1358e33120e38e46f487710d8e24643f28a61018a12d20edc85107120e4c181885b0af615fc291814903b6427c18781650f6a224c1358e33120e37a4716877312321f7454b82a706a5224e5868c51150e0494447cdf5032a37ba3dac38907260c0c6e38dbd1b9e063c16d8a9e83b707040dd80e9043e271c4d789eb141628dc50a83a105861c9c1e285a50f6a076a428d28f109303a44ec47cf8af615fc11e9097240a148a3e6c1c503860fec0f68027009e117c85e864b0f9a08f494e47cd8382192c0dd838907260c0c3b190a701d2271c4d789eb141628dc50a83a105861c9c1e285a503b21ed63ce875904ce09a46e345d19c2a081c05e8389072a07140e190bd050a047c081845f10b614041fd81ed004e013c014864b0ba2371c6de84571baa432c8af8de11b7e015c086818318f64b4c3b68ddf0f06458c0a9823d0632373a2e8c45f10b607140e183fb03da009c02790bd07120e4c22b85d1213e4a3c11e83030ec638cc6fa8e6504d6063c16d8a8102ca06d23b1c38f0726432c8af833e8ba307140e190bd01d217449308e388ba30a4422f81c503860fec0f68027009e42f430680290c961b1c4fa826b1c6637a4865915f1c7a380c02b810d0ba21cf471f85d58db619aa2e8c8930baa26ec447885101761d8a08fc1c503860fec0f68027009e42f420080291b3636d46d981010d8e09ac08f9194851f1cf46dc411f9b3a0e241c9823d1b520c0c96a82db0f52315c3e886db057e0f646dd40bd9c2a0e540e1838f038a1ed405e8d9b1b4a04042e8811f054a36d414a86310d8e31d485e8da3006a09ac15d87cf0f9a42bc424828f03f131d66d28d9b071e0e4c6d58449091636bc865915f1b720d146cf83211941047e2e884330f6a18f41fd811e8ba302f46cd87b50c7a081c30683fb038615d42bf81c50ba219ec36a8c7503d642f40138dab009a047c34d848b1b3a118c1008daf09ee4a5263ac2070f6a174436a867b0c1a0e541c48c45850a1a6a2e8c0bd1b4a366c3da8e15072a070c1c4838f038a0a946da82950d8e174485e845f050a368c1358c448ba3366c6d5848b17ee32d43348cb8817b385408187b5040e18341fd839503860e240e280bd1b92016463c8c75244e01fc3b6906722ea17446ee4c7598f202f46e480591c2a040c0e181c5217a31d48668ddd1ca701fc885917498f302f46e48e1502061ed40e181c5089a115c6e88dd5217a31d48c2915f219a37746de8dbf030619ba547c4eb082502f605e83fb0f6a18f45474c758f6a46441034a8f88660e541c781c50382047c1528a8e920338bc36392ae8d4b1134721466f80b247348ba411f840e18341ca81c30712071433d86d50d3619bc142820103d6009a05ece1502061ed4103860d07f60e540e18389038a02f408f85d18cf61b5434d828503d6009c100921c823f00ac31e83fb0386071408f81eb004e01342e8805900fe1dbc3b687712132419c3f291751ce637ec2458bbb242e3a5474484630d521ae425a45d1823e07140e183fb03d6009c026802b1c9a390c6f586c709164aac0418c7b032238148af8e46823f00ac08f8e431c52079694290932349047e015805900fe1dbc3b690af20ce45d471c92851ce502f670a81030f6a18f41fd8207072a070c1c481c5217a117c1429191017a016402b8e4d1c523814363826b0a3a31d472886db18f21cf472940bd838a070c85e802b0c1a01fc3b6877110921f443f280bd1c9a38a4363826b25d612dc15f8c750ba2173c36d86a50e96394a05ec02b00fe1dc43f2876d20ce1dbc85781c5038642f40f291751c7209ac0fa890111fe2c34013804f1bf619ac08f86b90eba02f425a51918daa46423dac7db1c2a37646d88e490f6a126c74747b580b203f401581c3038a1b1c14a91750f6a1ee43e88775057601fc135844d1c6a42f473753d38386013417b81ab0279489e01580311ba1289e31f92269407386421d8e1a93d3280c9c089e90556289a9c0c2a7055e27ca501c9e514060ad44fc52bf8c5e43e2362c7710fa21dbc857826b250a0aec73986c51cf1489e11e866ca19b00bc0158dc69c1701349c04ac188662b0421d90e51cf52b0621990e51cdd1f6e56087db1c1610fc24d8dac9c1711643ed4ac18fb6070c0e28ac1217a353e22c844b1b552b063ed8e15038a070422c8d9b1b6a368c361826b259604043d487d105760a44547c10901f122c674491d31cd9109687b84248fb738546d087db040e040c5478dd50da222c49e98dc70bfe00bc9ec877510821954312849b1bb92a3e70a8da11c162a3c36890cc951f126c0e281c31c1642f470a8d4f0fb6193c3688a8f1cda11ec2458d50951f38546d081031c161b440e281c303d60fec013804d217a07cc6a78207244e37c473993e10c4a19542fd8e75257e1dbc84c93d5151e2b0408489de9583186410282010d3617b42f2870f0aa6151c2184a8f94fa2b045348201018a2a3a9eac1810306) (ReplayFast.packedGroup 6 0x1f3c04892891c311f3e51689af018a27aa3e6c0990126268c4ed80c513a11ed608081c3038a1ed4013475d8202070c0e28045004e1d743dac7b51c2209ac063809f10f11ed647f877984d638423aec389072610cc21f843d267a38d474384eb09da09ac7488df906160b8447d46c5840e0e241ca81db050a46f225ac4b51b91175690592e0896b070c2bd8575038a12d46e88617008a105c013843308d617c49228dd50d36377436b93b71bc512d631b8435248a37748de8dd90da2488a147c389072a076c1428e15040e0fe42f085ef0d361ae41478dd11b9210d431b92451bba46f49118dd8851f17bc1c4839503b60a1410385e10d3602ec1c79339051d101e1358e2e851f0fe40e281c101f238642458435051d076e0e281c303d602ec021802703b638546e181c5038607ac0218027217a3864080848b086a2204147c955013e23aa0edc3fb1c3504861ca838f038a070407c849b0549031e0e181c511be238401340bd883a42b205dc2071c2a1f6c05e80bb0c1a16041ca81c3071215ec0e281db0242040c147849f0daa46f414290bd1582031c203848b1cd6462472144079ba646246e4428f8386071486690bd244d04860ed8e150fb602f405d82070b020e540e183890af607146cd848b1b5642f4142812083b7081c70a87db017a02ec0e181c503b6366c6d68101051e368c85e8dab006e10d485691bd04ca000c3698dbb0e5236dc30384090fee43a488b8da5018f08e44304003886a00dc25a917d101e000c3bc80c686a70d9c124428f817a16042bd849f07120e540f982851c2a081c3ed80bd237a02ea0f2c60d051d076e1038e150fb602f405d860d03b610cc22081e51cfe0a3e36a90e483cb16042bd913a83b7385408187db017a02ec0ed8dd300b6070c0e281e51b8e42f49138dd100fe1dbc84c90b70811079602d82071c2a0e541c481f3005e0a1403f87710fca0d4c8de8ddc83b738543ed80bd0176081c1ca838900560a3c0f9811f050a076c73591bd254239ca0edc1e51c2a0a3c1c4839503e60a1408180bd278e31c4027840f10f637cc015805b03b50a3e70a87db017a02ec1038581072a0e242bd85750afe101c14291e325420a3a203c1e50056385408182070fb602f405d81c3038a42f42038e6b0baa08e4722805900fe1dbc3b890990fca10243038e850da612d22eac1c5038642f40f58be9183a2bec4758473004e01341048df3180604940958a790aa6309a203c02b1c2a040c02d90f700b607140e190bd0056385408187db017a02ec03f876f2132175411c84068bab02f42c0857b222e108c2e7849f081221847214407a22e108c8fd8e4286a71b1c25a41e59c2a081c3ed80bd03ca02ea147d1bd1c71079613285810af604868de849e8177070c0e28dd91b6239ec015810308820fdc02d81e5051e09ac71a81eb217a11d47378b4312a6255405d8027009a37e4090876f00fd048684c875d0242101a147cdd91b6239ec08181e500b6110401581c3038a0a3c71a81eb217a11d47378b4318e22554013804d041237e46708125025601f43fc8406851f016c220802b03b5079602d84410056070c0e2848b1cde42f471a81dba16e4baa05ec7db017a387a08fc44d03c902f605e8207072a0e24306811f0cf61b5490e82391889047e103860d038a070c1fd80bd03da009c0148e150af615fc08f81db047a425c94c918f0a46214c921828f020610cc2bd857f0a460d4c7398e6d1cee381c36385071496293c36d930a86a715ec2bf852306a637542458a4086a710cc1a98de11d2e383c24586c700ae062c25a92a900f90d4e2198a41091637746df86c70a0e292c52786db0e7a378a147c57b0afe148c6cd8dab1b3e38dc6d78db90916141c51d41db840e183405e864b03b610cc2ea80bd023e076c1a98e1507120e3c1f586c51b6a36ac6d48dbb0892122c1ec8daf1a6e432c14746c58c96040c54485d121961d8c85380e9089a398473c8e7707b21cf451545d188ae113473643539246366a0edc11f038a070c1fd80bd03da009c70a8207071215ec1c7857503b6118c1a985d10d721b6c33483eb0b864a3c14886c51b9e37546f183d90b763052362c7b50d8a39b4745848b07b2304a362c103032a4bbc3b787710d8a42643e882bd07b239e471f848b009a485c6fe47b58aea15ec2e18e611cd2399424593b48ba338541a9810303b6118c2ba811f017a0e242bd838f0ba20fac2e187b50f9a399c7308e691cca122c36385bb1ad91f363e68083032a38723e6c7cd0d8e1b4c74c47cd8ee21f443b790af0f9a0f6473c848b250a30ac11c8e3e8f9b2cf469980c5057d1ed62ba857b0b8637746e78dd51bc61b1c1ec85bb1a8917461a981db08c6047c0e281c307f602f40f680270052385410385d11b9e37446ea93d10ede42648b987291bbd174670a83530206076c231811f038a070c1fd80bd03da009c01482070ba239cc73087b50d8e4bbc3b790af0f9a08e492189de8f9b38bc35587291ce9174670a83950712122c2e88e890d8e30ac11c82851c6609ac64045d1891600a470a8d730d8e399c9e8876f2132469490b8e39009a37ea1a9c11f040e38546cd8db51b561b1c2458d731b520e241c786db1b760fac1ec8d3483b7047c70a820707120e3c0ed8d9b1b6a36ac6d486c70916354436d8dbb07d60f6469341db817a)) (q (ReplayFast.packedGroup 6 0xfdc2118775108228ec32180590375190e3ba88410ede42641fd8e211c82390c54b8deb0da219ec3218bbb22b2393c31386151ca21bb42fb41bb8bfe1dbc85781fb03c60e7c3ba88410eda419c0dd92e111c245846cc86c104aa4b8a51dce2f1c5638a42fe86d10c5619523b8c42307f6241c1fb8009038a0354891826501f61dc40f187ad0eea01fc4efc0591c251dc689180fb1c42071406a828304ca0fec4838e2b1c521b4402c841d093638e21fbc42307f6002471081c5000200a401783f7120e040c36880d504ca0a0c714841d09361dc2211c00900ee3884856867b0846277c0148031005e00b40e280d5050638bc6f48617233e106c276847893bf277c0818a3b0ede48aa51dc1031c4216042bd85750afe071485780d504ca0a0c0f193c523c5277e710867b13be01240058265019628ec85781e31c2128ee51d880523b6386a51dc1c50382016c02c8e45054603e24efc049008e012c0e080d301f6277c3b7807f0106016c02c8057030239ac6f98e311c8a38242fe92f11b4e398a4efce21215e277c6f893e51c5e1ae42ff81fb0d360b8430a8e7493bf42bc84c8e210bfa102c26693c51be638c45dd81fb1d020b54094861501061c3c34d87750dda1ae44208e830c4e4562211ce21038a395c02d862908460fdc03f876f0eea42648578841112603540258047277e39546f6865517761ae472f87291475224e71082650506078c71543f7838a0fda211c05b038a03ec2118029019d108e07d81c5019e03ec31480491c56034c13281e321d6108a442c26501a91dc60e282bb1c710fde014802f1c560aee14180d4801302ec54f806d00122b0415d8dc91c8a4a8472642bb817601b40048a9f15820aec035805503b618ac1fb9227005600b46e58dd31b7e304c6ee8dbd1c2e44342fd8dcf223a377a1fbc62b017601540ed807f0eda419c8b083f7052a43e472b43f78c56076c87c8e7e857702ec02a81db1cb237647248e8f0056394a004c0bb00da2a7c0ed8893001239ec6ec8e4900564622004ca9f161a224c0048e210cf602ec035806d0032006c0ed83890aea0aec31490f90056304c3208b3c85772a7c05d805503b6395c3688be8801302ec035806d00aa0a4407080091cf639146019160801302ec02a81db07ee00246ec8e49005618dc94d4009817601540ed8077180645847208dc91c0a4b9c368802b1c52277c44289b7146601fc12784790eda1dc49e987d11bd60aec0868008980702ec02a81db0f721dd4601807e982737646df8dc91bc2111c4114b0d961a300e0158dc2961b076c05d8055153e01b435c8be9161a11048c48e4897d339ec6e9802b08b24b1a59ecaf9028d2c36314844703b643e257cc67b0dae1ada560c44108b239ea54fc06f01752a5e7248e4d23a6390a530c04914c12a1e0b281b2950306740514a618c320a0c1084a4f820e02ea525c00b007e02ea05ec1c3038a02f251dc3890aea1a6c30a873693cf018c05d498b8ff247623dbc60905c21eda4a9c3950712071406780d300920a1a491c0470199241e0e181c503da01d40134901808e035247fc60b007a23e688281f891c3116431592c291bf16940ec489388823a4a43dc27117d121462fc8654904b29443fbca590e9628a23f7d05d07bd1f9603a928e8fb71fb41ed47cd8f861fba3dac3e513711de69658ddb057512d622092a0883b0a5487e9174880f1114412428f8316141487a41db817638546e180fd00c636820a2c03d0c16101c94240bd8bc2178c01340bb8176076c0f6841d1c2a0e540e18389072607146e18101017a08fc11d8237050a05141fd80270082024404c809506061f3c25a844b051e37c44d2898b024a279a25ace6f1c6a09ac72d4145828a39bc71a8e7b091600dc135860b03f210d4203d093081105162c0857b0aea15fc3688145080e342c7eb88010c521d9496591e2880f39ac7178629040f4b2c2ff926c828b10fc2258e6a817b076c43080bb03b607b420e8e150386081c05e823b046e101c6e38dd91bba37446e7803d0bfe112c8e9883b213242bc20581fb21be133416a8dbd00820512203ce150176076c10380bd046e0e241ca82850b0215ec24f8101046e07b420e81c3038a07041fd8027012202643e780f905221f3472d844b096902f605d81db03da16040e1857b038a02f40218778817b385405d81db040e02f40f6841d072a0e2414287b500520104856928f0522101c08087cd01d2396a3e6ce6f1c5e39cc4808ddb2595101e6ec8dd10896101a3dac581038615ec0e28779804e1b161fd849e817b099405e8043277502f60f6841d051e02f42258dd9096b09ac71a40bd83da107414781c3038a02f43e683fb004e00a40208407020209ac2458e351fba486a203cdc71bb237746de860b0da218948b791d309a620ec6ea90af08ca07ec0958af8840f160405d81db040e15ec306823f0c7e1b1424f428f880e3742001c48b0005076e05d8e15072a0e241c781c50382076c14287b5051e0a9425a80f88d8b119c33844b581f612d43bc8dc2896b12d447c428f851e1b123e6c5810af615d42bf8dd304d6478a3dace15051e1b143aece13052a388a362c49b1c3512d64f2809117c110760e181c507f20114013428f851e10741c4839503b60a1405d8e15040e12d485686c50eba1ed421f84351cdd1ed608087b50f9a) (q (ReplayFast.packedGroup 6 0x169498a4d2787424c42670c3ab265532e601c92d49943017c9314c9f80ea490a12bc0352349079e0f3825698f30e8c5444a3b8b4a28ea501c3bf140531d601e92a495f3190457c4c5780c24bb2622c0732781083e30e820e977700ec5dd4c2b833e4d72613c06525ed304e02792068ee718643b946a58c361a92601c05124b12fa61d4935e967b091497a4b0d88da47da42dc07510b52b060289142952f0f1482d8869152d2a7e1e59392952f169451d81d70e2205242914a898b224ec2527c59123ca4ec22e3c5ab0aa2171a525c59107be41f49d84a3b878a1cfa51bc3ad02721c2c1834a0b843e44e2501c5a12609279e2c7938a93bf169482d886903ae0c6439f47fb8b221fea4eac74b0b3a16f24d4c59b0b1616f21f9c3f303ad24661c6890787060a1a470c5a3029a075a458c7512139224e2de90d30e7d223e2969074910b0e441c281ff050d218e15280b1263d200e1d5930d06092006036912c8ff703040e647dd87660a9c12a83db07020c4414b477380920a0c10a46158c2a4f323b8c05922c11d7684c90af10051a96027922c8c4f119c8fb45d1807a182c20545cf80ca043c0ce817a8b8705340a78ba88aff2ff41568c18857b070c0e282bc87ef01cc28e83f68af7012c06a442b85c207ea1fbc5171cf90cc6190893a843b0c5410e42bb86d2092210dc063149d079689180ba8377182c0dd41db814a029c0d6824a8013002452589e7020e448a0ddc03d043500260048da0824300f430581f8801338840048121086607948568a9f024210cc710919f07f606ec4838e15072a070c1c781c500de126c3528a89004e0a9414a8924824304841fb8e1a8243076c70a81bb001238841fd890723320aec09080fb13be38641fd8907038a070c01381eb066200c403f876d20ce45d424d857e8663390c0e2857b1c510aee0ed80091c4246641fd81bb120e38540e2805508560aec198442b8c7a183436a842b0cd50cc608183310aff071471c8e730af7221447f4331838a1b1c442841d1c5223fc72141db817601bc70a83f70176076c02a8e210012374c015807f0eda419c0368e4522ea0cc473f43f787ee15ec91390cd259200242bd83f7005600b46de9227230a37540ed90cd254e373c0ca80830ee6208405d84cd0a7e14140358dbe8af70fdc0178e111c4206ec0e282ba87ef06ec1fb912300b603ec03f876f215e071487c85cf01aa3884132828303f23842211c01b22310fde710800901760fdc198c67b0daa18e419843f79c2a016c0ed807f0eda419c05d806d1c4645d4709433181ea1ada10dc409212607e20ddce15037642b4004821b0c7e388415183f68437086c0dd800b017601240258e210012390c7148e4500b610ec856863907ee03a408188ff04ca034a10dc059037600a47108009043642b431c83f705220cc42118e830c6a040c94d44238c6e218a198ce210376002410d90ad0c72004430680130cf617dc00580bb008e012c01486ed0206016403f91890ede39ac6f993c31d01086e00580bb0096280a0ddc00b0176012c0048e21072a0e3c31e81bb042e086c865915f08c63a341528331089a3862198c393071e085c1a2875d1c4a37fc1908c9e8437016431e8049008e012c014800b1c421744198821b1bd2040c03f88ff0eda09948339175237a37ea10dc04b0ba2016402480291c42108c3b7876d2132419c8ba81030436499c7198e8911fe09948de421b809238842e7860b043638e414883f68847040c03f43f78cf60d5636a86b6866337c419881030cde126c73941bb82063884004800b017602e402380490376384c1fb804b0052108c31387710322020c3b78773213242bc3ee83551cc24ad47164355801602ec0258047009215fc2ba84f7005238841aa8e2f09a62eec71d8729071215ec1c7857507d6170c71f83d90b7634e21aace2105b61d8c3558e750e520d5473c47719cda38cc73287658c164bc23b1c60b2505190e321898f024e26a2321c12b02522612313c57f0aea002c05d804b008e13dc11e91af248627744d18127025626241ad89d48847002c05d80471bcd0fde005860d07120e4c23183f706061d8c84f80e90206070451b89af138e282c2d283c5074207643ce8791039a071c2c5858f024a28c45178551132906ee22681ba87ef08f494c41bb801602ec023804b1be2390c198810303750cc60c883311cd906ee00580bb0092012c71780471be2002421980290ba2214c280863d2196457c73b8e0700ae31ec08692d30eda39d43c1916302a608f418c8e60801301dc7108009037610cc8cf8d4f1c3d0cc60c0818324790af60f58049004d06ee70f842300120fdc3b8800b0096011c02481bb0c863854368849b11c217f444791d322b238e46fd862725e23a5c7338331225a0a4444987fb10021f443bb8765057a020c0fd83d5030242aa449d1d317761fd474a8e0d1161223e00581c11076210484c90af0eea102c03f808300ae06044498de51b4e4f04447489391262462470c1c11c5e37c42ff8e730c4a195441d8841215e1dd486f808318f639840c08da71c0d224e09481fa8c8703ec0818e550936397431286c122b220ec857889301a506ee3b8800b084606ec07d8120837700243b8804700160fdc21181bb00fe020c02c8057030237ac70293c10322391a0ddc0090ee20124023804b0022) (ReplayFast.packedGroup 6 0x1e4473a431b8ea20fac5b183c701f6034c6e48255055206f41d180bf1dd639d43c787c7052e0c6c5ed8ba50e4e0c443ef431ba0b60c6c46f8d20a3331da4439519185620aa4646518f9c8209ca73bcabf191d37261e083c317b536fe5fc82a917d930e674c8d94957f2d8c6df8697231e47ec73b8dbf0d0a30ec00483ab04b207fc14291990d2e30e48c88abf0f221fb48fb83471b220ae41f18e991b9147de0ff8ce106120b248fb4e779b7e1a5c8c78e7723f71d5c86d4e77a33236fc34b8e2d073a30e48c88c3b157e1e443f68e7719c20b1c90351f7808e04fa6dfc0fb187630e40ff83ab1b7e47dc7474c3998721a5c90d4e7786b2481a61ccc3b03fe0eac6da8c3b233247ec1a383591946489c61c8e76a44f466461d91fb06b2328c1a387090e061c2c07d919103fe0eac7478287224e07bc12e8013007e4e7432f824d221e1b7c3a28b63073a2afc911d07d07bd47ee07d8c3b23f6486e6c884ab1add481e71c8ca307b547ee0ff83ab1d2e3a3c18191f7808e449a1f9c4bd0b460fca8e6d2fb033537ce2c791cc957f0e7455f858f1be547c689891e3801644928edc65d0dc12afe1ce8df303961fec0938abea3af163c1ce91cd824e072a8d2c1031d4d46668c78d46a323463c1f2c3e51a8d089e0b0822685e30e441788286a31f0eac61d836307d20d8c1d5838b071a4cbc0564ddd87563774143857505f21cea88cc3ab05d644628bfc127270945f620d92c900960a128bbc3ab041242728b7c013004a04fa8b0c3cb07d9450e32286b6a277365489d8bd8a27b0eac38486990e6944ee2d283c5058e0cf488e8e658e220524732513981820722347c68f225b1a0c2fb5123897a0fca731c3c50b4a398c9b34eb9878a3ae288ec2c70675446613e8396a1a70eac869510d8cbe17da882d0dd22620a2a87ec42721ef16b424f50eb87220a12872c03f01493a262d68e88a1a7082c3078304a19b018c05390cb801a03e285ec4cb0b0542de2d183c51406054473150ad87823f720aac5b102aa0782855c4cb2751427601f82849d73423434e8eb8a12f082c401507587960fa2118c0670461416682c8d9ca0e709441258067225941b608e830a9fbb1a7c75cc8df20b24d9a741c5a11b3939ce1e8906c9cdb169486c4d6d87660d341ef4d1d87220c2a1f2cd1d1c762d8c68e80fb01a60f947744b13873a0e6c5894d1d9a3a0d9c61d4d1d9cda0ae46ca8e731c5a30e45b08685073a00246b6906f0ff634743c787910fda3a641dc83df13be03dc5eb4e6d9cda0d1c6ca83b91ced39b66ca8e731d3239b409c83b9023a3a0c1f087ed0f223ae2739c0fb1ce630ea7ebd1e5038d3ae65b18d810b1e072a736c3ad1b2a30ec0ff83031d2e39b474cc7491b2139b61dc8e6d16c53a5e34b88849cef2d8c6b7839d1ced3a562d6885a9d2704e41844e918e221a743a14dbd875636f41814e8f83fe0a22746c35b150d05560aa8e5084c309843414e899c1e1482743c7cd26fd3a1621384728637416c18d856703b135c63438d709d070e745b14e819c6e1fea73fc72b20ee4e7273ec0bf1dd139ee10283029cf308141844dc9873a35c46e48e77a3ca1fea73ac9e71b0139b61ce8e6c9ce70eb40ff8697224e221409a83029cdb0f843f687911cd939be1ce87fa9cdb2d8c3fd8d6e9cd7018c03581b09cd306940f04e6784be0e5a732ca3b1cc741640eb4e6194763ae40eb41d38f3a074a72ec7910566397272fc1f3061139763f683e09caf07c470d431b837e416c3e3831b0fbd056e0ad91f09cab018c0534e5382aa4cda728c0f32279393e1e081d89c9b03d48eb4e4983860b248364e478a9a06da078c52b036d03ae07880ea9c8b082409a83089bab0f046ea4e43a6fe39063e187949c7f08248924e3da262002c3924e3b8566323a6dcc6691b7138e668f834d15a538de83e83e09c6b41741f04dd98cd23762719d05d03b138c696482509c5f19ec1434e2d855a0ae46654e2b87220e1c18240eb81d6009a714c12f004d388e16586f49c3f0c14183804d04211a0e23f86829c370b24013431b852e0c6c0e94e19a0b6076270bc6251b51384e1598bec9c1f15f424f4e0da10248bc1cb4e09876e0ecc5d24e07855a0acc6254e0580921c92651c3b51945380e83e83e29bfb0dc40ff824c9bf7106c23d4ca38766328a6fcc0ff1dd137d616583969be72d4c3fd8d628e47177c2ed87229be30e5c840825d0bed1b161fe86c49bbb0eac6ee4defa0ba0f6a6f6c04b083537ae00e817a9bd3019c1154de584b20eac00490730509378e05a82629bc30ae41598c8c9bbf08241444ddd850e376e175839698730eac15682b91872332c0ff8db498730ae461c4dd9843e02841274dd58b4607626e9c3b703b137461e783969b9f07fc44283029b9709743414dc9876a0ecc667906f1a41371e0a885a303ad36fe1d581ff110a0c2a601cc030422010c23d4dbd87220a326ddc6ad0d6217da6dcc0a11b6f07fc1284db584b20a1a357c6af0d6617da6d9c03925a5214621a917c8ac718ac42844838ac6120a6d8c059277136be22293bc889f00f42274dad8c524a2a6d5c239252536a62258fd69b4f10fc8bf4da5887245da6d1c0592219367e30d84129b3b0f0c9a2488f8b36223a215c6090855366e1569380823f00bc08f456b811615aa6ccc5a3276531ee0168c7a9a9f))))) (q (q (q (ReplayFast.packedGroup 6 0x440c69853c398f241f46e842d7876a16943a48727056a0e6412a8d9d10da21d43e093450ed609d416b83dc97b70ee41db8bda951303143438a88a7830f1c1f753bd8b2e435c39b53b987523a82172cc3b19f2365405693b906d20d1c9de83a9277e2b4c16182e51cd94efe0738bd8a77b0d7468f53b9a4362942172c79d0f221f4c5b183a1024a349c17285850dee1cda9dbc2c326891e9e04087a703f1108e98184230bed432e03190cb01490c6e18d93b5803a005c07c44238846008407c53b3893611c29d8c367040a025412446f38de60b4a97fc3a10b1e4bfa9d4c59709e90a860ab82a08fe71fcc501517184aa45c29c0c3c31fba2f628c7c3bf231d237e1e188de96a704945a94abf85862afa9afc5ed0d352a5e2d68a96a6bb04a49c2535586d24d5a9a5c3bd078a34829a2c255073e1d62732c47f0d351e861a582e48d470f3410f83c50b4a282c732833c852f1e743d087590f920b043518296a6730ebc1cb532b8406092a98fc66522192afe1d08abf1b8d4c0e00f801901f10c961a5832487770eec981531587760b0c3cb5311808e04f2986c69715621cd2950cd472542347a985c2cf06793ae610f83cd1d710b8e16182e2a613087c1e6908c8deb132437a53059dd604047b752fb8992046a340c6811a3d4bde1688396a5eb007400780cea5e30f1c9a5518f8b42463a740c39d1d014bb62cb84bf0a8e472c29052e38d2e0a1a5a9c12916a54b8683e8dc6a5b30d3c9118d26a5ab080404a8250a5a707ac0f6824a957f04ac55f52c78282049c78752c3807e033a842c3cb21094ad60a7886ea55f0b3419f52ab87964aa61d383eea54b3a1c3f552a1869233e294ec3b30772348294dc14d03314a5633486e6a5271bb438f528f878e0d741f54a89a6aa3904544528b8dda4e5c38f527f879622c2913c2c30f2e2a22748c3c50b4a0f2410f835d247a489c3d1874510e60fac1c28387067a3a441525227879a087c1ae923d0f4621cc51d93670e221a749bc4d719ae21e4a150c2cd141502d615080b4a2e30eec34f85a126110a6610b829890df0efc38a886f1405448e30c9122a277184c10951238086084a848d10324793a1e82d923c9cf3184c1444e6182ca16b48b84dc78742163c09581ca9b7f0ecc1ef4d31877a371a60ac79103952afe84882e495630a2c1438923809249fa37fc01f0022033a1f2c0470615041607d83e5020a2afc37f835715623a1a082cabf0dfe04141f28f4115620f3416380fb075a39e454680cd1b7e07144914a8d8092011c18146ff820a0f9455f90570dfe0d6460a91228dff04141f286ff0e8a0f3461d821f01ee44ea37fc10520ae0f9455f80fb01a6398437f8359182a3ba237fcabf020a398407d80d31df6415c9138ee907b2351a1f2c10501ee0f92340c7151b110f961f286ff0d022afc7308ee9151a38ec6358bb1167634146a48d311cda39de8818c788dff39dc37f528987920eb41f75057879222c237fc1050df70f2482b43e5a5120f922e9c6ff0ba61bea944d3610209399e0bf81b09247399c4914275873609d2941c5b120ed49b63348250a4c7035c8c85261875a004c9ce8307009a0c12491c9230f8936fe6df80cd038a0e5a92cc5a5078a075a921c3ad0e16165c39d49df878a277a91ec3c511bd48be32e842908e948b68c8922b80860c0a63ac43318e938e671c8d46a44f03ec0698e611dd5384e6fa85f69bc30ecc1ed4ab19bc231ac15b8d44951b2ac41598a8c982b384c60a51f783de07b415251df88fe44ba8c8c3030f7a08428c7c7150e85074e3ac81d2a2671a749b3416d82da059c013431f877e169451d831f03ad39ee0238049061136fe1c8825f019a011c73d4105820a2afc6df91239cf21a0655f86809d0f034c73cce611dd139de1b18c3a8d0303ec06940b5816a1a02730ce61191d36fe6df83630ac939d67438dd09cc302fc8994e5f8cd21b92703c4c70b0537461cd83e09b9b18641824d938f3e35c63c68198928b07ac0f883048f8b1ef496c83028f7f16941e2905b10d239823dec3030c3a0c1a2ecc2c71ba115967038d71195d0b162d18531224509de3d1838084e70c1430c8e1e820b2d8c1d68105157e06f44a28ccd0f7e1d146b88e77074602fc12a82730bb20b046c9873b0d0a09dc3e287c30ed24e2c2b282c5076a1ef26c9c255017e0e8c6b881bd01f6161482780d31b9a0b126b8c2ad055231aa61cc3b907c125160de83ad020a2afc9ab8ccd232239dc1d180bf04aa09cc2ec82c1058e47dc3ef87270aca364c9c587950f8635c49aa47bf999a0eb408290db0e6a1a1473b83a3017e0aa412a8e750ef7390413b46a3842e0cf2350c1351cf10c6e035817484e70e8c3c787bf038e0c6c13945d987460c1418381f3023a463c0e3431b823a397a162c2c1058e1f7c1dd8d04820b04145b1429b81a63ba20f4cc391a8d0416385831b05aa333473b80bf074606f46c089e71b2a0f0c393825505521e3c3ca87910ed21f1c3ef877b0f861fb414d829703d2041413b82730d461a8402c8605005e07ec3d2906723be0b143ee89450bb1481e2448c74a3f701dc0cb50758796415a18dc3a520ea0c6a8fbc3bb078634826e4c5b102b90c6e73b8ccd0e160e9455f8dc906362f645b1825505520e8c05f91f71b26360c4f3878f0f2a1f1c3e1829b0d7a09da8fbc8df0f3a) (ReplayFast.packedGroup 6 0xd9ca1d824f060e508ca0b90c913b6385c1cb83b11106167c9c7890f8b1616242c38b46910727044e248778d0a00241028251049a506c02783ad0e5a1ca485e830a84c32ffc9fb8b7c84570984115890f225621dc1d5869722561cec38187090cba0bc489283ab051649ec1c6839504ba37c4941842285e30eac17842618456243c895826110ef11d41d694490e761c2420d42618456243c36d865d0cc61d4439289db2256106c239852b24de1d141d6873b28a621ec130888b273a225443b8883110216741e2858d271d514e07b887a9bf3363c2968d86845708ac6fc941d8d2e1b82115c90f0022002c0098df908ea012c02780510ea208ac18487290dc108ae1d684790a561d1437089db0e520c2c16382cb06e24e7c2a687210c9a08ac07b89b90b164fae70e859d0b7a20ac4168e870f22513a70ec9cf27ba28aa6fcc90f22561b6c32e8df904c2300a6fcd12b246216c48238c038022004c52dc3ad273a1cea4e8ca5b0a722bf2449c59d1125243e3a8890f2172109c24c8495075a274437086850d2e1a4c39687290012084485e827308360c2c0d5847a93a31b6c231919500de449405d83ad07f627444ed940b1cb649ec88249dba83a37e24e8d12501ee03b40ad82f710f5056e0ad81dd2101243e85c842700de003c09a890f074a0d9491b9083035e0f2c0bf490fa17204d40148181084e126424a87450d720eb470e86e10d0a1a5c349872d0e52002406990bd04e60c2c1ad8c03235e14ac48789d301ee50744ed89d113ae16249f54e1da17204d40078427085201bc24c849507f61b6c23181b903620d6c0bf80f703ba48644e980d3084e38747528ee901fe502a90cc0110412377412e939d261d42f616490bca173126424a8427086616cc8b693c71d5a3dd40818e1d243242e2a24c693083548668ca921900623e5a70ecf751d5a040c1d68e1d0866003c01492190dc211ec3968729009e014485e830aa4331ae436d91951f663e5c886c4890c06486285ec2cb217942e637090b908f51c360a48dda8e0b103ca2446a186ce50ec10286a104a21c34382910ca87707aca1d44b59dd2385c22e84b4a8a342cc184544f93ea268463c89c8a89b28d42508a40a89714f44ce544982760814029544781a63ddc7748ea508b203fc3e7544581a63dd47568ef11f62507422c87cea84f0acc15688f69c2f3ddc7748f7b1c2e3dc29faca8d01a9231e46393dd11c94f8641688350f221dac1f18bad17032e0463c8ae09fb332745bd4e7585923f621bdce7506f62dbc9ee83c117e92dbe9f08b6d16e64fd45b74e759206509c5b68b731cea2dbaa21c35b20d54bce30c92f2a4e70b249394bf79f6a3ecc7b38f97052a12245fb479b8b3e1e6c0ea5441876e0f8225acf7b1d4a12d47b9543f85662fc26add3db0a6a14f46ad5231801a002c07c5007a462267243dc28913a63d2c7bc8ee9091a21ea75dc7f91b6137c61d58df0971b3dd47568f971ece3ed464e844d052a2e325bacc9d27c6401c75d845916e950f60dc81b7025e05fa97dc15725f54f9669a8c6d18f22cfa4b6c5370942359a4acc9590a6e25b29d8cb4509422d3a714c0471c51447e9d8835301a92e869f281791f463e5c7d88f351f723ab421c8ba1223d50ee0f68248a87303540845437a2da04246f68474a80319a4a00847b08f2427c964835904a14c3e1d5930ea343468424f54358226472aa19cfb10c523e8a1f2c3e501a937b630b8deca8630b2418550f99f463e5c756844d21f150be020830a983b3de47b8844909123072a14d4291ee950b60848ded08e550ae7ba8fb51ece49147d150f9806243e2428cf971ece3e8c778806110a14f8e64e93e2a7c34f845b95429a7d23ecc1368f52a84f240c9f1457f8afe27769d689dca84b0ed49e14e5580d2010c0534ddb8b3e1e6c0eb4c5d80863952596c0611b4d0bd617a8dda94273174509939116590bde0d882f7036d508e09a812f1ca1508625784a113b5507e53f853d18494f1e9e38acf0a5a2b229f8c9c127e1507608081031d35506e1b3823b0ab211eaa0cc391070e0c2a487cf5f1ef63ba4752863101fe243a6fccdf91d494fb69f68d408bcf10c42f384caa82f04bc09a8e4c9a3b449c1448287008e3472a0ac5390a7a3562a09c15f0a9a148272dcfb31eea3bc47cb826f1cb55046035806d2239503e9ee89bca81b0acc5b653d993fa0a9c4f649d393a64f6270dd0811c360e5aa05d407084e50269d68a46a80f16cc92053f197022e2c15489c4a7b32fd49f88be693a74f644e9540594e614e45e64c9d993a240aa01cbd30a5a2f321a9c1ff06a532769ee83c1077a32729f1d3e316e5243e02c843308c6117403e8f77121e3dc2a00c669049a4b2423d53ab854e0acc9d549c193822dfc15689be93830a9c15989c0a7ff34ec29b8d2aa7fb4fec48183bd1a07284c2548d02a7f727142548baca7eb0ed41cd82551ba24fd486a53f9956a14e469d53f78782240a9fac7eb0ace15a43ef53f3895230729f8c2a913ad4fbe9d689eea7db14b469d53eba7ba0acc4de53e99d5a3e5c7d98f53089a12240dd53e5a78e4f6a9f1d3dd27c32dbc1538b6ca7bb167c1db938ea7b72b3c2998ab8a78f14d429c8d7a93a74f1c4e953d985660ab45f053d58cd243429e9c4af27a312a46a953cd8a6a35026f5c0151bd54f1e15389d0a78b)) (q (ReplayFast.packedGroup 6 0x307c2968c2093bb14dc2998c308d1f17dc12e868e938f514427e48838bb610c22b9c57d0ae613e243dc3ad0e7515fe99d882a82b70b2c6dd4155875a39fc39d40cf819e1b5c9218751019e055436c815b0dae0eac17b849d0d5a1ac424d86b50afe1c243818e7f0382108a2bfcdb710f6200a17bc1eb1f6905560ad80cf093a1ab4358849b0d6a1b6436b87450d72220c23a890f02aa15fc8f889db05ee26c44e341558b6611dc1c680f303c205540d2855e88ef0eac1438e3f051505560e083ab1bba420473f89dd041209ec4ed8477111a05524eec3ab1a3911de105820903fe09ec92d89db08ed220e1fc83ab25920a1c893838d009e48620adc0cf0dae490c0ad47cf8aa611e224cc47908ea13b427583f9081e395c183415b8ea21264067849b0d6a1b6436b87450f9e0eb405a849b0bb24ba4127815b10f721447b34499819e1b5c921875109312146964847489331264067849b0d6a1b643a287cf9c7a243c4ed93eb0a5611e4441944689331d4406780b509361ad436c86d70e8a1ae42d983ad0bb2034c97489db02b64b2423a87cf13ba0d9c2af8477936221420adc0d3049a21ea067c0cf10fe033c0698b0901ea12640ad874513b602ec2b186fb27d6490c29586db08ed2c263a880cf093238f45dc89db0ac61a140048b0902b61d149f5852b08ed2ee692180ce9613033c36d92428e0b16b4362449982b641d406780f70b6207040ad8745075a490c385859710fe1a3483b86db1c3a378c4ed847709323d9ca1d8704893314ac2b185d901ee151424c888b13a61c161868bb888ef1c2c43f8e1d13b6490c83584770e0a51120adc75102b526c6a258a349347130c73a415b819e056c3a292430e16165c43f86db01a6276c2b193eb0a561c14a2181391cd613e40d884bf098605fa382c52b0d0a0024a2584771469158e2c58589136111de23b89a282b7033c0e085b101ee03b42b1813906ca0d9c1d692430b2e21fc36d907713a6511c0e0855308f606c4207815a8ac7033c43f87510b621b1406780f703820d1c3a283ad24861c2c36d868d01a6378c4ed8b090a5617641b8888b17721c14a238bff0b12158a5dcc0f301da07047288e1b0986077473a45d983821762584c0d313b6268ca23944517fe21dca258b4513ea32a45108a4b8746292a4d1c59708f2472c214842709824e7c80381ed161121fe34b9242896b2204250887e84430ffc2f985e90e3e147a067c75113461a5c11087451772243c25a80cf05ee15fe29589c6819f0eac0778259019e49ea17bc3ab220a48c403582f7224d12d62d98bb913461a5c1d5822101da12d42ab9393071a0a2c067c2870092033a25ac9a30d2e1b842d9822113462ee425a869721a216c407b815d26de2fdc2bf8c1c97ef2fdc7ba42f18756082472282f10605494e38f8528a1930e740e64bb993461a5c5dc4fb583de0a1a5dcc2210b66157c37090d117723dd475681031f692ee69e98a2e937b2dcca0689bc86473ab47d884590645271e5dc89c69f6b3e5c7568fb3089a122451649c7a19212844e393dd1441387673d872493f71a1400449a38b6608844d18e1d096a1d441b38745287627ea585c05b1b4927ee069890f1cb6276c3e7888327d614ac92981b907fa505a441c88310ee0f1448193ff27564fba25ac367287616c43628fb5096a06bc0af855693d7131c9394563961627ac2b188770b3a16f4416879118f22ffa4f5c9ed094227aa2b1c3a30ac61284510942513f5158e521856314452c2e4d884a1135d2c1e9378b0b055a2c1a937c2b305522c62864c9c92192290a5dcc4af09522ee48648d549f6f09842ce85bd105620b482d87911f6e48f40e583a316d9494ea0590f7280d28e62c4858714713ede582923d15b538761108fb71cb61d443a280d313b61f3c4eec90f13a603dc4ee8e1d281e4fec864c3c512053ede4d1835b0ea208843a2890f01a6276c86489dd1f6d4326a2390d10f9d3ede4e980f7281e4ff23e7c0d313b63ba47b88ea5089a1f3a7dac5b10d8a508a707ce0f0a513d9ea1093f313b1396e85984130ebe186c1844e17a7aa42ec3704d038c1e184c18249a38b66268c110855f01a6340c4ed8a2e9a07511406986db27aa396a5ffd3d9144528be9d6944b145d268e3a889a296133dd47568fb51ece3edc7d8805908b217ec4144a2b8c2210624e2cead1f461104a1549a384421d142d9855f283e3dd475689d3020603dc4d189bd13ae08ae2c593dc844308ac334941d0441270638a8d4093230e741cd8b148ac716741dc90d4896b508c0dc4499893216742de882b105a20d443487910ed612d41df8a0327ca374464544b58b3a16f441a876b1a060ee486a8dd1073a2c2224cc499192a334c52c904f16d51266515939916824e4463743239f623ab47d98f671ea617e42b1802f24a508863a8822b0cd2126423c852b08ea0fe437087450d7216cc1d694490e520044102804b009e0944126830b068e0d641b3821705820b2c2ac939f0b5a43f44ed84b5044219242be8529029221dc487859d137216f4415882f0fae1e344c883bf064526464c88a19024e066243bc9f7140e0a9c5154499845619a42d9849906c6094412783a5259211ec8b68f4126e6427a24cc5b3045619a437084950932109c43b83fb0d0a00243a286b9075a5124396872908f61c9485e852b22da) (q (ReplayFast.packedGroup 6 0x19a433292430abe104ca1440b38ea2033c07483d301ba042405986e10d621ab4914862081671d440aa815b06e2033c2d980e907a60eb406e810901f61a1434687290d2602cc00480d51bea420417a8013008e012c8ae85f7049a48bc325864906f616b49d1437b8b66157427d8ba085d7070c97b422f8bba4a64823422185d601249dd839682ab08840aa86d91b6e056c117852b283e307423c422f8442055436c86b51b6e21fc3a8890f0d3a1d142bf8c4082ab08841d5815b10fe1a5c37082f706f6055432f8e9719c207fc381830322de1a3a0aac221019e1a5c370837b02b6042443f80cb08360eac17b80e302aa14ac9e38e8510a1055606782210d2e1b842d9875101c603a435f837b02b6042443f80cb0836243c07383ab05ee1d147ec8bf7045e43b42af85ad21fa44ac32e90470b020552473c3f907f611ca428c52b0ce2356c2f4863d0c7616b47449343022e147a1bdc60f212d088611086d70d5a1ac436c80cf01ba02d41bd81088aff13041dc83c317e913062ce857f0b7901ce28b807284e709cc06a449987720ed41d98ca68443033c110810901ba13041fd86e10c7a0eb406a93f51cf61c2410542218442056c06780dd02121264260c7291cf6035224cc6e1225621ec3079243075a042406e80e301ce03eca168e5b01aa4fd40098047058e082c8528f090c463a249ed90f886033b0c2258ed284f72a4429a8c8a84e7007409f422182b616cc110868500120c042d980cf02b6088413986db04a21b6c1d6872904f621442af427b81ba038c13d93f5021109ce11086850012056c2d98273060312541fd916d075a1ca439691cb225e251426084e10aba48bc9cf42738442033c06e80e302b616cc36d83ad0e5209cc13d94370abd09ee89584990aba16b425f86c5138e04ec72b4221819e039c295815b0e8a16cc370875121da490c895855f0ab221ec334865d0cc616b438186c5208e17dc46385890b0e2572102c3a30399056e06783010dae1b6435a86b10d5a08140ad836506ce0d6c1d6822105ee039c07180dd093612741e984791bba0e5473f88e7021238a413d930e84430c0436b815b0d6a081435686b10db2033c3a280e701c6037424d849d016a0d94921890f08f20d6c1e98367068e2dd44f589590d42088401385750211056e18086d911d636dc1d586d705ee033c102849b08f2037407188e726ca056a4eec3b1072d23ae067820501ba23ac0dc813501a923ae08480ce82b70eb417b86ad0d62056a3e2c79121910dee1d693f501aa0e2c2ba420586021b6406780dd06f60d9c6db8251040a50e21bdc301093a033c06e80e70d5a1ac435a86d706f60d940d5835b02120f4c1d687c505ee37741c8839504f639fc18547c58dae1ad41e986ad0d621b6405a862181aa15d61d680130022012c6018049273a15d43108e1286f70c0406780dd01c6039c35a86d70f8a0eac17b92430a561d14084890f01960dec350854d004e239e47384a111d51f1618080cf01ce1ad436b869d0ea2490c1d6852b0e8a042448789dd0f8a0b045b7859f0b7a20ac41688690f224d9c6178b0518f22fca4eec11d1f6d005600a800b01a915ee0f691f286f744b42de882b20b6098491e8b7a86031d441bd857b06b6510c0dc81b7025e059408e82c7019e038c073810901620eb407d874527ea099434b82f726860fec895887b060224641fd83f913ba4fb46fc940311821efc3c7904c93bb3d4c7d18f971d5a016c21a88fe8af7033c0718109075a27742d686a10d8a15ec34b82f7268515ee4ee875106f6033c08480b10af6243c07480e701721d1406a8047009601240dc834706ce340c36d8e85285225b64b68c249a0711ec90c8b0327fe31041ce83b9193b488c0e649dd8ea20dec0678109016215ec07380e907a6038c3a2943d068e0d9c64e86db1a0603546ee839504f627741d682f710f64c3c2b786c51c51277608480b101ce038c68180d504ca50f41b3860f0e560bec20d81b127d205fc08b91cb285a2772681c00f008e399a64ec6e10d2e27aa2bdc1390e1621fc2bd84fa93d744b448789eb0b7a32749f193e093d74fb46fc9403078a48f482d87eb07be0e7458146a1825e27aa1bdc5b3075a033c08480b101ce03a4071837b121e1a84163835b27ea1a5c17b86e11a06197c334932f19c2155c1ca825d0e5616b40aa4d0386b60eb41638d03045e15340b28e0f0ce108be2d983ad058e340c34b852b0e8a155c231865d225608bc43d870323fe1a3c86183b1225a4e3c46c46a186f61d44067890f01d2039c08480b10a560eb43a283d30d421a1439486971bda02cc00480d51bea42040098e7b273e0d9c91792188d431d4406780e701d20dec071810901621b8488f86a09c1f16b431e863b1c1d486664e93e3177a3a942268f708d43243c350511f8cbe429c88f46a18a561d147ec437b819e03a40738109016202e43a8852b0e8a490c43f86850d1a035400986a106f62bee2c5858915f544b62ce859f0b362f52876d24322d941d630d841a9f6b1534a264e758b3a167c4e74e1d9eee3a942298f709a3b0edc4704ca980e244da618c3b721d9307e63c8a40983b507c43f8427278d2ee62d6852080e701cc2184b098b3e200e70c878e841707c410542cb95b214f46b0420b87220b2c896415ba73a0eac17b8803060e082c0ad49dd93ba) (ReplayFast.packedGroup 6 0x22044bb4a8987462a228e2c59d0b3e2372444c3fb07f24712440c881111212a44b151c588e617a42f083fb07f211c4050866ca0e30fec1fc84749a070edc1ce90709103129c4404b058742340a1f9c15107e522e62c58587117128ce51984a7160946b66f98127239946561ac8ce0a2df14341ef5139878223aa45bc58b0b1222da88fc8a50a6a25c288ac3af0d2e1cd2889c3af2639136e6e3933509b543fe2cb90f98ea21a5c9b850ed8d2e36d285cc75121b542961b180aca0330d5c91a4fe5874a3f92190c3212031425e1d6830687ff0fe41ff903b8e16165c27e503188763aba817c5af282540b604e81b8a0230fe41ff84f78b2e13da442c88519c13fe683e81ca9fcb0b1c1ab83069d870b1c1ab83c70675255e4aa84a712ad220625988809d830f0c2604d718b3a35c2607c3fb07f240c24bfc2450425079600d801303c925464ad83d987b211241fd83f907b210f47ca43d99d820fec1fc902f212e25fc11f82471ff2404481d8fe51d86254460783d92149254635c897f0db21b6c4a891c3205942964a6902f1d820fe484b897f048e02b281dc435212d404621a90109d873b0c81d8fb09d87425c1fc8ec28bf318942fc509787f63e8a817c3fb205e3e8a7fcc4351ff140be21985e90bc219c41fc897e9d8710e47cb497f887e10d481540cf8bd2033a4a8c435205d25264a889490e9625fa4a8c74d12a13b067608ec2a0430fe41ff93a892a31d1c4a84ec387f60fe48108ec3086a3b2a810c3fb07f211042269020a127480c7c846c58b521b1282fc1271e2940ee21985e90bc219aa760c45707f60fe4224843d1d8140c604e8472a0530fec1fc93ce9fb30ee41ef4f9b891a3e6a206c4d508191e9e30287a69f6f342c225922486530ca48f54c058bb6179434d4afd886618348454af58252049457e4a77980a2bd40938a769ea7019c8e24e9980ae3a6247cc05b005e23e2784c5ff0ca93a66017818901013a5e02c8c030ff2123a427c70b109d05162458144891f180c24745059d2e3ec421f8fa28a07140c79985071f59140e28285031e7937f63028dfc9d2f115421e8fa49cff164c2e243e987520fa273dc5ff1b59368e31b84410206368a733c03d081525762ca895c99830a546604e5b895235ca72bc54525912fce31581030da22fca729c1ad01512a060328a808ee30a543b8448f806e123a2b6c4bd0ada4e1240fc18d103d38a602d802d031e020270bc04d2545384e02b81890d75211693580828d1321143444e0f907619623ccc79903912fce32a91cf17e520ce01580ff00fd123e24784088d77114c96045f98bf21aea300c4650a2e068c41944058c021344244840492bb0ea44ae4dfd84da07e26ecc067008608dc0534daf8c3625626b8c74b269d356e2fe8439228935463a589d50a1a36fa681c1271ae237ca64ec14b21b20d2c6c94c1d86e60cfa3d3c26d0f4d248e17c89228dfb019402091ac8baf175c37e435186a2461a607cc0f2052112481d4c0f887a10d48184c03805647425fbc02f00fd2fce02c807e974318dc88a4b8d848a29820fec03d03f92dd671b904c96df4b841ed4a3396de28cc2508a3e96df12bc2548d50960b12b42598a2c949f0e341f549eba12610324e8d1130ba5271e1d48734938b052c1de8dda92bb1d4c39b49598b26150c82f4945a206075a475cd2722062382463c2c3256922ae1d4875307dd218e95283e290a30ad46e8484f858e0d6c991480d874e48da1eec34907b91f9e32f86e08fbb1c9c12a87e71b391f2e1d081ca8f8b01b435f47b18786224a37ac591227118863a58e988b8f0d846ec457f805e36ba150c361054115d60988e528857164c2e343f5807210aa1f2c60f144d0e561d093a685a30b4437a437b872a0024342838905150cb63e587dc80c301843d8432b807a4aca191d1f710c50b2e1d5932e84c310d4406422f8292303a110c06b21fd056e1fa884e82ab0e8c52740cf8bc219c2059c155068e056c06780fb0e8a1d4405981090172032c110835910fe243c16586d90d6a0984073849b08f21054117943321f1098634e852b01ce15fc13042cb819e02cc1d585b30ea20554110869705ee21fc1ac815b0212032c05c83470e8a1b8407380e901c61afc16583230cc642e4a164323921e10541178bf6859715648b6855f0b5a411c895865d0d8a296a110c0b302b61d440aa82210db24ba46fe42218b66033c0ad81550ea202cc11080e901ce042405c83470e8a0dc443f86972802243c3708e17047a2e34117d40527f20edc06393b084430dc443f869703fe157c33486e125d20932059c0cf01ce02ca063c39d193902ce06380cf02b61d4406e810902aa0d1c3a280b3058e0d641f2924327f250142cf83b703b2416c3f583df073a2742059c751018e033c0ad8109017205541b880b30db619a492182cb27f25014487923d27621f143ce40c7819e056c2d9875101ba038c074810902aa1d141bd82c706b20f949218221018e1b6435f832321da157c2ac912b0cba16b406a822f18050c8e4e291952851031e110924306b20b1c2d986b905aa1b8435886ad093612744309229018e0cb419583230abe156423a852907f215c452d88ab0b16231a110c04901a9031e1d683970aea08840048e15018e09b470843e5875a1ca453083e486f716cc3a8815b02aa0dc405986db0486)))) (q (q (ReplayFast.packedGroup 6 0x37a640b879e8ff311343fc4281865e37a213ec27d05020e5a212c02f0206110421248598d561bac3d288590e2d37c604b808d004d36ee01b840a8d7717f402c92dd0d753546058804700252fde22892b895eb0acc701938a8c83190439c867b028d071e092834f1c06071a483c259120e4232546c6391fb51856380861494ef182c2698e6694b7060c46a4a278b0e16f2505c4bd0b36142a4c5c61b0e75260e22092ee8027004c830497f802637c2347c0130d1d25ee0098a5a8417004c10549778026508a4b9c0131c3525c600993bc82db004c0b6496f802636ea4b5c0131c99259e0098e5081d7004c075495b80263832191c0130645185600986148d5f004c357416f802605ba09bc013026d2556009939e92a3004c9ce494d80264d0a110c0130441252600991209283004c88749338026435a0a3c013028d17de00985f6804f004c013492b889a481a48ec04508c2105a2ebc5fb0bae478247cc04d24b9077603881dd066a428a422c6d102062112479c04312fd239e4c5926691b3011420a48d5805e015c04048d1821e0674020875c91930d246df48c1802650ec98f483380ce08fc8e347f984ae1fe441948b980b22fda45bd3450fd922a611d8e52914b110447c489d82064b1244ac04100ca0674052488d8bb61c72444c3b7073a162c58481cc8ef312fc2a184f48e0b049c0e446f580260a2c14380b121411b1612c83cd072e282c004806b0d0a079414345f380260f34163906f1c9207141bd8a8d2822009a2f7c391070e0c0a2f4c26b0ef1108e7978ea703063c3a1ffca7f07fb30241a78c18857b2bd453b41e580260af405d40cf801e456a00dcd770e9634d2009c0cf002614ac4a840138026006c2f4898312e625dc3a588b927b9004e0f280cf0026151c4a843fb87320d246a841e591aa23644b880cf12e625dc2f489830e96256c29988b727b9033e00981e5019e23ca0f2c1e512e625dc2c380131112154c4b741e58bd2260c4b989770e96235400988890a564f7446c402185663742009c021002607948e8897683cb16a42ca89550027004c4b989768027004c460401b91aa2362009c0210bde004c0f2882d00361e444a6850d209a108c08e83fe804b436c43f8756802714ac012801320224084385813c80371b142f78021105a1e4400d889d072a24ac1ff811d0dea250200dc58b003620b43c8839d112a07320f2c58b03ca0fec1fe85f28d8b006c446450d8b16275428685988bdf22942f7812712dd17be2f485ef0b1607941fd83fd209a1e4441685f3915216f22f4c02112991786907882c8abb0e641a783de87b3113421a8eaa8037006c4ad801b12e60f642ae81e50e0916661ce8fd8803725cc00d43f989163e5200dc01b12ee00848e888b7013e07941fe80e721fa47144b385f31191006e010897312ee47441fd83f900363e847d78eb7006207947e5843301f64afa00dc01b12e61664211802112ee02cc3ab4599804225dc8e880fb07f60fe47c18f851d4e3e4c018805b0eae1ae423a86db1f1612241304423804222944a6834f1265006e01081e500360dcc21185990d8a02cc4bb459983ca0ff487e802100360dcc1fc83fb08e6079436290db0ab1108e00d85e90bc241da00dc0e711ce40a42f083fb004a006c1fc88d10b3225dc2a4847502ee108a2ccc43301f600840f283fb07f225247e58fa11f5e166475b48d191ce40a40108025003623440bb85490ead108e5138e9f08452346468823d20e123461fd8e9f20e2108e21980fb03ca0fec1fc824308463d8c7518f651ed2166601892be884707941fd84230b323aac75992451d4916660f283fb005e2fdc3b6906723123ea48ba8f72884707941fd8f4b1eae49147a84021804225ec4b98977094e108c4b989770e8e25aa211c97312ee129c21183fb03ca03a41fe849f0b32480c01088d112d6247482c923ca407039c211457b878e15ea8fbc357218547ce2ce8d9c92af0e9c9b948d583ca0fec1fe85b1093d008601081e50d2e2352440c11d03951f761d18df28af70d5c92744b5878a238224ec3c30fb9033e1fd83f90cd2028423a402192e625dc2bd849d110212d41fe81e507f6127c2d680130042033c4ad83d90aba03549c1449d893a255a46ac7510dc522a62cc849e8bdf229429c896e8af7108c1fd81e507fa127c2d8859921fa44ac2bd852b12e625dc2f785e10026008406a88b711521a6c46888d50be6237604e81088be716f4481882b078a416c2f948d58e8a4dc2468c8d1094e2352454c4230af6220423781088be72374454442387f607941fe849f0b6225cc4bb85ef0bd217842f98422910307943a886e48af70fec4b9897703ca17bc2f485e107fa17cc24f85b10af6108e4409057084515ee0f283fd07f643f41fc8473086625cc4bb80250036004c01080e9013e15ec4b3942a92e7079436248dd91ba36644b949558e8a1722462c74526d507964aa897703ca1d3c4aa936b12ed22564b588c50182225288fc4bd024e120c3f14c0f86be421a4b3c52b181e447a4aad1f312ce12a444644b5896a12a42578954a3e707944b384a112b640a44794def9bde34728f5c365015940661d29018a3a325343a58982837709b40dd51cf8916122477a51cd876e214283bc66d20e1258e1da83e0893b12b4250896283cb12742f485ef0d6e03a40f290770b2a) (ReplayFast.packedGroup 6 0x22d444581ef03e207ac15d829103a605d414280b90bea0cc41578347117a258428e82cb0b22228419e892e8beb251c4678fdd129d0aee1f3888b057603a448b42bb80f60ec41f388b5111607bc0f885e3068e17d415d8175115e246c28e82cb0b22226419e89128beb03a444545e387620e0c45a888b0be2178c0f781eb0bea0e741ef87eb20b619bc05c82850d3609c4465923d122119be1d888b5038e25922fac0e9115d0cc615788bd038e25820bac8e511de0abc471407b87ce22d4445807b1f0223c446680e702ea07b47b685f10bd6004401186b707a63f2c1ac88c3052a04f44898899024a3c720e3c591018d05d645a81ed1eda01ec2f58019004617d41e6871f02ea3f441988f3e80f7071c44588b5030217ac2f181ed03d63db47ae8f8111e2026c1268eb70cd60164017807b086619bc3b68fcb2412126c7d743e79176226c3a9888b07ce233447788ed094e23a2466c5eb0bc64b4ca1d809f0cd522ee46d80f891370ea445a81ef03e2226c71383969137226c45a9317078e17c42f586b703da3db47e588bb052a3e0245dc0190046233448a88e325fa05d477b8898916b25e445a8747130122d64628974906f0abc41b93689117071c44542f78d2e0bda19dc39d076e167c196ce3307c1071e0e3832d1c01071e0e38974865b0cec0e380fb002207ac00f832d0dfe033445a90a11dd2241415984a9127d22d607d8011003e03344a188bb12120acc73e46ff875e43b2196c0fb0dfe2dd4068833b038e428482f88b5065a247c48b88af122a249ca1383b30e964f0a45ac8b512bd0cb66e28dc1065a12a445d432d874631e43c8876909521fb44a1832d1271417e4848905895224125bac1ef03d60ebc34b828c86770cec07c83c911b50cee44d833a92d30e745ba48b5920a24fc4b488b512361d2c2c5904e9deb0e843fd4ebb83e207ac8da4e9b8a9243826e1c2fb06d927761d685d88ec70ee41da8926838f259475d936b0ea61d1407d8e9b0d2a1d8c0e383ad117e27742558946838f1d1407d8763038d27760f781f101823a046e189dc838f22fc451894b126203041ce81c69d773a6c34a859521c203ec2f585e303da004400c81eb0aaa19ac0ed89da8ec707bc0f58ebb0ec60ebc1424ebb83de07ac1d4828501f1226e0e0889a9d3703ec37f4e118d3e2602700c4a9096625824fdc1a506e1230e45788bd0d3e230a49dc39d0b22072a49ac52d1bb524b6451834d127524962c78e4c924312f426d490b93f60bda47ec35920e123de15d80e90ec509be1388ef504de3b941368ee8889f09ac22748f58e96260246bc2a707b5229e1ce922323ad227e2cf8e3307bd221e2ce874090f322d444f839512591d8e453876310f20ad444348a790fa251c15b88fc8577074c47b8917056a24820e9c1d311fa0abc48541d3854e0aac4a340f983a603e41b188f081f323c40e98ebb1d360e0c0f881eb060a0f241e58019003e4d5c70880f883a73a6c0e983cb11ad074e74d83c90796006400f892503a623d415d80f883a73a6c1e489271222095449a839f078e24f416181bf07960ec400c802302ea229c0a58e0103a5249674d905f0792249282fd0a31d360f1c82f893a8577026c15d505f9d360ec449881bf20bd428e74d85a507621e740ec505f8e4e0b0c9a2890c9def052c79f47978f2e4c0276fc255244d3aee1b192d29d3700440f7801903e2007c1d4839701aa02ea70ac5bd103a0812708c5eb0bc619b43548363013e50ea6c9ce1104da3852494c26d1e1523ee06689da857707b40f582ba91b707bc0f883a705ee27ec1cb48b3875e0bda44dc3cb113522b629c905e91370ea4840486f829221ba3b1c2b30572242a28ec09b28750c9638a832486bb0edc1dc88da86a3168c0a68d92867b0e8496c42ff855a2dba068c1f103d60d7417f86f701a20eb418240d192620bfc1ae90a101f600440f5801f01a23b9416e8eea85ff0bfc1e783cd067703ec98142ff91360d7485080fb0bc607b400881ef0bea07c40f5801f061e0cf419d80cd1dca3b9c6e18eeb23ba133417f84ef09d63b747768edf0c161d8c3d287ad20ce42c48c3840b1dde10cc28e42ffa14203ec008801f113603346e181ef0bea178c18788f106ba07c40f6833d06760e5c8ee8eeb1dce07ac7728ef105fe3b7416d81931146059482481b906860d4477742ff899a0bfc279914d1dda067401e860b1d36114475d918c913703ec008801f2142034477b435d81f6004400f90a111e20d641ae836101a20044011813d1dba225c47d88b3115a226a47dc8ad125122ce09288b3115b0acc774489791f6225c09288ac84e309bc7aa826b1ef109be138826f1e95428645f80bf12190c961618324957f0d2455f508d812a080412450778e1649d2838c21f2185418606180c1162d41661de8d2491570f2c45547ef8fde075a814c2c706b60c1a810c5910182031a808c3b5054e4f0a71ac3b7055a38d47274fdb829a14d46ed4fd982921a747314fa9814a3a9a7b4c5350b793d962cd8a269eaf131c0b485229d6714d44d44ea3817241e274fd0510b31399e2c589d49cbb167c7274e53873a02fc72e82049bd31d2c2ae48e1a70a37a44704e038e96380a728c427177139361ce8ff90b31386e82d904a9b270edc6c981d69c1b0eb439b4e038772224a26dc58f0256136a162c14d0589)) (q (ReplayFast.packedGroup 6 0x10cc22d92bb1f7213a427091ca88bf3ad47b580591f82040c03f876d20ce1dc4488432b9d6a0a8c7b580551f823c6c016844712290a8e0f18f5b00aa3f0478d82a31f92218411a8f91031e116442242a380aa3f0436182a30eea210496b42a380aa3f040f18f5b1e3600b422c8103257e31ec0418fad1e7a063c95e8f9083c701547e08f1b007206842ff8f6b03c63ad41518fc7065620ec85792cb07ea437c77c8fcd1f2237b430a88431f910cae7e0832b1cf63eb2195ceb51f82116424d845e85473ad40d08f6b1f8200e40f986cb1bfa1eb48578775107611647848a5b0c4a3cf47e4886127ce4ba20f1cfc103c642bc41d85d51f8e1b2c151832b1f590a8e7e38fc109360a8a2eac5ff0c2e36b448e8fac83c74b2c0f192491df1117e7e486250d863c22195c5ff0c52194a151c5f91f910a3e30f891c842f0b6c7ad40559e36085c035806300de01b479e8eb51f5a3dac0ed8f5b1efe00b4086818300aa002c1478fb908d24aec2668da31f22090c94f913b0c720b547e4812d0efe45d210bc2171eb60a8c7dc846921650a8e10b8f5b05b60a8c7d642db80a24a42151c2171eb62c3475a8e2525623dac78d8191005a01642229182842f3c6c0ed8f6b1efe184419582a31f7211a48c98eb5020639c411e8f91042e2a3c78d8f9105b63ad40f98fcd061236cc4c7805b035e457c7d642a39e36076c7b5832b1efe0a8c22f8eb5047e0114053445f8a5601dc0818457032227644ca823d03710a8e2958f1b06563dfc01c843308da117c75a8fad0206064402d8983257e1e9c3b78fc91f8e42bc43082a30daa08f48248f91131a266c1558cb886573dfc31f81ed007203ec1958fb90baa10cc236845f1d6a04247d6819100b64afc3d38db31f923f1c7e6867b126637b22eac32b1f723dfc2ea8eb5047e03a43e245d581f600e403b845703220424041919f0ede3f1c8578dfc865703ec7bf846923263ad4084804b233e4a447e38fad0c0a09b44524217832a063c7dc91851e35076e7bf81a18baa3eb43ad8eb506563e7c3138fc10da2126c7e48295034203ec08385e91df106861958f9f0eb63ad42ea8fad09363f243138fc1008a118403481f3042e076c0d084551f7118061368fc6865717547d689110eb63ad42ea8fad0c621b1c19581451df200fc083924b1f82119c484432b8d8e0cac2ea8fad0eb63ad4219844b08923f047dc863d00e63cf402e841d04ca09ac8b28ef886571d6c75a80fb02023be401f832b0baa3eb43d2906712221d6c75a85d51f5a18c414a890d22ea0864224805d061e3ee43008f3c8eb71d6c7cf844d12091d6e02c85d51f5a1d6c7e0862b0f6645d448847b3805e1ecc83390af12164b2c6fe8433123f3be48cf8fc68eb71d6c482c5d51f5a126c4828fc88eb717547d6845f0c2218f402c849b1f92040c22b91751f721ee460980730eea3c6c63d8f3c8bab17543ad84411d691d6e2ea875b123710d47cf475b8baa10cc3ad80450c221064266843d1f7245ac8c28fcd1e360fd417089d08bab246c2ea8eb4923700bc48ac10323111d6e7e0875b087e3f02485c02f0bfe1db43d2883900fe07e415b86548eb717fc3ad45d5921617547e04913a41636b2485c06312163be401f9209020e1e941958f9f08da467c9268fc7048e18146fe826d1f2200e40fb8f1b05ba41a47e6490ba48a3f240a28f9f08da499401a86391bfa4ab47e38fcd0daa1aa2103c6d1040d2426485891300ca439c05380a51f72091c0ce89091f21244e7d68913048e455c7dc85250a063082489d0931e79242e10b806924a202941238f9112163cf41a08315142a2434488c49b1f9124369228fad120a3ad403486c70c6203ec0808ef9007e06847cf924b1f82119c92880a5048e3e444858f3d25021ecc857832a9217457c0ce8fb9121349a478d41a180d207cc10b862708c23f0405380a50bfe20a412581a100ba3cf2482c1031172442c45748438d8618940f6810308b24afc42186551f5a015c4208f3d0eea35440418f1b0302064491d85171f7123ce141916491df3c6c468883a91db06440c58f1b1aa23cf2474c46908de3e7c75a84890c0600c402d81031c951d76307860d0e65042e1af8720800b00c408580050eba1dbc04048e5801e002c0bd432780864a3208dc32f064e046a471c1c3129a0dea46dc3b70ab9234e1ce90d4919b0e743f587ed20b61e4482581870395087602e821c9197364c00448c78a5a282a461c54720ed1c162c78704917b0704739440d80761032202c449080922ee02c8c02916b0d2c46348b38e8e47ca457c05922e9228e0208a80914316bc7ab489b878e47da3bcc5930ef120ce2378832909f0eb4427489984763d4a0fec60b03f9218e30988f285af06fc16b471f8b5a4bb2347c39f22e108be10b822e85e304d4178466f92de1a3a2fac393217917c600892608bc700d4975451d878e22c21f3cc3f0e8e310217bc4bf0a8a3942010c3b7004107c68b785bc83df07c41d7890b03dd07c61d782f683df07bc0f8807b26710cc648688b3121a0cc434b807a86631a1400481ef03e24ce215dc931069e228a0e9c3af0d8905d695293ca80f701ec073888a80f70f9c4a5888b00f605d41a380e9119a238a0bac5e300f70a4403d88b5111617c42f586b71ef63844469897d11de218c1a388cc80f701ec1d8838307ce) (q (ReplayFast.packedGroup 6 0x113408f807d1f221d947ad8f7f00da21843e2925d1f92018402492bf02123eb44c484630371047e75a81031efd01f60388eb5219e3cf402b802b1f3e113405b80051e3600ec31f807d0ede42645dd8fcd22c60f9408f8ef912463d6c4958a771f8e3ee490e84631f924afc7d6411f80563e7c12b848f1eb63f1c34b820e816f01c475a80051e36063c0c18f91219e3cf2051c4491f7101c60388ef91c4a49c47ad80670d7e18fc11880051e3621847bf8fc904d600ac7cf803b02021b1c0018fad23f2119c8e0818102ca3cf408691631f9a01d626a87b680e300ac7cf8e2524e23d6c30580670d7e18fc11883cd061e001478d803f10c20a7c083832324a248040518fad086611bc0ab8fb91e7a017c281815a800b07b4002850100e23ad4419804123f23ee4281819d0442228a038ce2500e23d6c03688f880e301c479e805700563e7c22680310ff23be402388611efe3f2408192bf11fe3eb41328c9f0e4900ce0158f9f0062182c01981f880e307b40158f9f1c4a01c447c8f5b1aa23dfc08f8ef8800b00ac7cf8005254e3d6c305803d219e3cf403a8eb5106622640d38fb90866119c7d6805f0842201484c840b22e613348ce8fcc80eb00ac7cf8005254e3d6c30590cf1e7a015c2268f7f0bc6040c47f8ef9006709940588900800b00140198eb50f8a3dfc030c02b1f3e11340818848800b00cc75a8f9103da00ac7cf8e25086601847d6846300ea46bc7dc88f9061e06547ad8f7f028a040c77c8bf71aa2011c3b68f3d036e1e0c02b800502a501860198eb500b63894036886111f23dfc7e48f5b0c5e1092019c1ed00ce010435f8033021e228c06d80268067019c35f863f04620f3471292711eb601040f6802b1f3e0cfc1668027006610cc0588f7f006b051477c4033808207b4033863f04620b3401380dd240100ae0158eb5006a3f0401991931ed500ce7bf80b7006600d47e091851f7200ac75a846d00c21bf428185251e7a06847ad92a7045e3e42030c0351f8200ac75a8055848a067a01ac0551eb600ac75a803508d63ee421980b71f5a18a40198061107243a48ea8f3d03b63dac0f68d511efe081c77c406180aa3d6c2ff8035086602dc8a28fac80ab00cc02a8035086602dc7d6862900563ad42358fb900c23cf48ea880710824834075c6d11efd018630f802b1d6a00cc0278e25021e01940ce80611ed608dc108821305fa252417781dd072d01860158eb5006a00cc087819d01d63f342fd8065086602dc0308fac81d713cc3d740b780563ad43138461006a3f02015c0eb1f8205ec7ad802b05b63eb2015c03301d63f040bd8f5b254e3e44712804f03163cf46d58f6b021e46147dc819503d611140358d5100263be405b802b25ca43d43b6850120ce461c187817f03be4504964418b806603ac7e091851f7205ec7ad92a71f22065403b8149036e062c7d685250a06101c7b5823914f5062e0758fc1042e05ee140803301d63f048c28fb9009e4a447d686a51f9a05ec7c88611082e10cc8678f3d0a06062c02d91b711a905ee304802f0afe0b7496840eb82f63dac07580350c9e01dc019847903c613b49648f5a83c705ec7b580eb1f5a3dfc368889c82f705ec3ba8841006a10cc01986a51f9a17ec96d417b82f6067e0ed8f5a82f700d42198f7f11763be40f58033006a10cc7bf92c909da3ee4476884481d701d47bf803508ba3ee43258433108a07b4019804f032a062c7c88f3d021e30ac19780eb214d01563528fcc806b00cc02790691f9a015401a8eb521663d6c01786ab215e20ec0bd933d1f8e1164364865882f742cc7ad8055006641a47e680351d6a00bc35590af10761eac42a82dd099a13b42eb845b1f7100d60bd8033009e019c01a8f5b0c3e4aec11b8213027202a201ac19f1f72015401990691f9a17ec16e81e3099a00d43d590af10aa20ec22a85d6806b00cc8348fcd05ba1aac0fb80351df2467c3008f7e83c71d7c019419fa56e00ca0bdc033256e3ee422a80550c9e00cc8348f6b1f9a17ec712821d1e7a043c0bd8eb500ca0674030875f1f5a13c427391ca82f70d1c6128077049d015601990691f9a17ec7c880551eb607ac95d81e3099a13b412082351f723dfc75a8f6b08b6016496d8829107e21047e488210eea22ec77c849b1aa223b4281853e80ab3e4401981db1ed64adc147823b1d6a00bc7bf8055006638947dc817b1e7a015c0c592e70f4e247a0bdc1ed009e043c615819f00e20cbc0bd80270b5e1d7c240914080ab0a3c140823b00a90a3e1478eb508b23092147c03311320a060ed8f6a83c7187c70b403380663dfa02ac4591d6900ce1478fad00aa3f04368843f00aa3f04151828122d63f342fd828f1f5a18a432a81e31eb6187c151828121e61334235806300a23c6c41d88390efa0cac10980a9014e47a416a8181020e3cf477c810d006604b2195c2a303c63d6c147845f1f590a060f18f5b259201547e082a306561b441478fad1f72110c31481e31eb6187c0288f1b09c209041f882111f9a09942fd8651107243a46508f3d24ae03ec368883d05220a04274d1171ed513862668fc10da23ee42218f910326196441c883f1042150422f8c2d14fe12a48d3445f846e48247b5432b83c642cc7ad428f8546078c1478f5a8547078c7ad80551f823c6c7128eb5005a0a8c1958fad08be) (ReplayFast.packedGroup 6 0x1c60f7801103d6007c7c08f5d066209ac06a8efa80db07bc036807107660ee449e407181f224dc1df894e80db03e4068806d07720d743b180e5112101b643e894f078a0f0c46780e5122d019e2d5914880c301844a54065a39e3bb2030c8f512e9015e0628e4318f10156008802324860d6409f8eba807b473c7cd403590f2257a019c55521c100ae1018db4800b00147e0802b1f3e112c7bf803d1d6a00ac7cf803100c221043ba883b213201547b581ed006600147e085fd08ea040c685849b00fe020c77c8fc900ae210c79e8f911aa200d2030c0051f821b440028fc100563e7c8e98fc90bfa1954314849b1f5901560158f9f007a3ad401880051f8217f45f9403d80c23f1c7bf803d1ed606847ad80051f8218ac0158f9f0da20152030c0051f8200f47b5862b1efe00ac7cf85fd0d96195441d8839213248247d690e3000220a4488403d9efe00cc0028fc100563e7c7128067007a188c3148fad08ca3ee4368806100ca3f1c24481bb1eb608dc92d861d1f9a423c2024065800a3f047bf86d100563e7c32c883b213242bc6858ef900ca3d6c924812080cb08dc530403d9efe00147e086d1007a00ac7cf80051f8217f494384891b523f1c77c924b22ca0a0c7ad403d80563e7c01b803d1df23d6c11b8a611f8e12240158f9f000a3f042fe8f7f006e3be401e8f5b046e29847e386cb0caa20ec344867710c23f22019c0051f8201b40388fad00ca00ac7cf80331d6a00c40028fc10bfa01cc77c849b1f923dfc5f988431ed501ce0028fc100564f7c7cf407180563e7c0198eb5000a2c2c7e0406580663ad40028fc100563e7c038806516163eb2038c0051f821dd4420806d81d61962032cf9100563e7c0198eb5006200147e085fd1c263cf424d8fc90c4a1b0432b8fb710763be484c80651f72499c6d88f1b1ed607b46a8406580663ad40028fc100563e7c28b807310b617ac7b58d510d7600d60c78f1a806730940028fc1006a3eb431480331ed600ac7cf823704763d6c7c880651ab642d447740659e7a017c0028fc1005636947cf403580663dac03687e5006a3d6c0748dd8806b00d40198f6b00ce01b48e38f1b0fca46bc42d85171efe019477c803f11523e4493e8c0080db00d47bf80331ed600147e0823704763d6c7c886d11c1e00ac7cf803d000a3f042fe9099215e174486f81fb099a3c6c16a81a90281019601581451f3d00d67bf80331ed600ac7cf8065046e3d6c01a8fb900563e7c03280331ed608dc7ad823b1f2249a478d80051f823dfc74a885b00da23449eb406d9f72018403381ed0a46131c058802680cb3dfc7dc806100663dac03387e501d2029a030c0051f8200ac7cf803f0082010c77c8f1b1eb6134c2274059859a4dd2019cf7f00663eb40028fc100563e7c2fe89128067076c7ad80331f8e3dfc0028fc10c5600ac7cf849b1f921b0c02ac8f31b523be2019c1db1eb6010c0f580051f8218ac0158f9f0bfa00cc32a883b10724264833848f1df201547d6805904823e448d18f3d020e35448738f1b0fea3ee202cc1071ca901560158f9f000a3f0431585fd24be00ce00286c91f8100160028f6b033e01540198eb5008601847dc846f00b206b403180a880b300cc75a80611f72459c79e846f00b200147b58f9106820c54686406180663ad402a92791f5a2cf40f58059000a3dac0158f9f0a5601c478d92a7259e01847e685010a4a181c2688ba100ca043c4518805129a4264036407180663ad402a92791f5a01640028f6b00563e7c88b88052132485c244848b1f8e2e3477c406d9b763be2030cf91000a3dac0198eb500aa49e47d68637167a218c1d5805900563e7c9678fcd09a2207c79e85cf184e47d42ec405980aa00ac7cf8059014501560198eb5000a01547b54059886601647ad861300c249dc7d640618056246a02cc0611f2210cc0158f9f00b200ac7cf803d00663ad4034863d22be471c8b18f3d1e363f340c2810d00e901860028f6b033e00cc75a824700563e7c309929900b310d47d6403380563e7c22680331f2200ac7cf80051ed6018403e8f1b01023d6c121806d00b2239c30180708103016430588e680fb00cc7c880051ed64a9c0cf4071a43a3f1a036cfc900c200cc7c880051ed601640368f5b254e3c6c8ec876d20ce01f2030c0051ed6067c0308f3d00663e440028f6b00b200ac7cf8031254e090c78d81831efe02043b7876d2132419c5dd88af1f9a3f24491921d1df23a5c7e3406180663e447dc80051ed6457c7d6806100da3d6c30982431efe22bc7e48639243a19c44748fc680c33ee48af8fad000a149c7b54033800a3dac02c802b1f3e00c401980610f721dd44038db101023ee40c48f3d22be01c2030c0611f5a00147b5849b1f9201f64578f7e80c301b47ad81eb000a3dac02c802b1f3e00c43c08c57230e3cf4148830f00fa20243bb8061010201fc78d818101f601340878967063501f600284e880e3445c7d6406d800a0a02019c02b089a3e7a002c02b1f3e001411f8eb5089a01c43b790af000a3dfc11c8f5b00563e7c9428ef900da3c6c11f80331d6901c60368f1b00563e7c002823f1d6a08f47c88f7f04723d6c0f68e991e7a354401a406d80563e7c002823f1d6a08f47c882391eb6047c226876480c310ec7144005816e01c475a802b1f3e001478d803b1c4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x175c21387251cea15fc2de882d0f22291c2c086588aff16b429585fb139a29643148fd90afd175e10386568b0329044dc8a0f025624ea103c203121e19bc9e987250bae16049c486af0b7a20ac416905b0f22081a2c0c427121e16b42b083b909821a7487e9147225615f42c0806b0bd5175e33793d30e4a080c37e85d68e4b0ebc34b86ff20fe012489245d7a7f22ed429585ad0d5e141c7ec85d68dfb14ac2b0859d0772037c43987a3247a14fa361c52b280a17442cf83b703d5081e10386c315c2237c58c4207972e237c64b42038cde080c32b84270d96057c2a6902f040e15c488946cb8282190c9cd836d032a3c3a32bc657144612845104657a812243c52c865713a9192e2d9864a840719bc36591130ae21bd410193d28deb4e6c1b681951f251b2e33780f7075e1a5c9e986cb0de312a469a46cb884e070448786b90b5a1b2c2b0859d07722754260882b106a1a74434876b225643f406f873b01e615f42a693970bd605c41b68195214e3e2c7c283e323863d82365c52b040e05c40af8499032a15842ce84a901be21d43b583df0b320e6459346c39dea1f2c0958d2e8d77371c5b545078a9a141a357c4a91a6d1aae10386a381da0202344c5970c5e160a19cc4271f5e10cc18791531ca20ce48c08f6c8c5f165c23f848100e201f427c441fa22e107c7b6862f25d23f2a337c61f0a4d124e24985128caf20b43c88657148d19664d68dc71411195e4dc8dc7141d195632a8657087240c232bcfa508a63aaa32acf951f32111c75446538a9a28ca328c1c31c0d193e022804f036118ce5e7904b1a79185e2598bdc8843140420f84210c66017c30b464b8abe05045178f150c87190c4d98999024a2832320c3671b7118de23c84730c22106a318c25d051518a629585072811189e1e089f88c070db47c381958c0606546834507884e141a312c2b9055a3342301c1950c0505ce0b9816b004d187e2598e5a8c2f001428c8f3e8c2b07fc82a460395560d3c66a4601896612a469943fb93aa0c3c1fd8a0f07320ee4415883513be1dac12b45fd945227344ce88db141d17ee5238539133917e61dc8de88bef4a4c18545f3895e12a46aa45eba39617aa146c25d051917ae5dc85290a561c4470145e9a39614a22f1c39911910fee5cd83fb175105660b181588bb312cc67445d7a7fe109c2bf45d58d2e41fa2e8cad90a72361a2aec5bd106a1dac56c855d1a0114860b1852100d206c22e7d3f9120515fe29287111a9d15862548d768a83161c2c48bc08a7f12a45e3415982b2009a293d2131481145e2a6802702da4dda283d14702c63a22281d393071615d405144f389361b82278c3c7255113a6567839519e9139e2f7932d061113860ff907905121ca471544dd8bbe4d7a269cacd0a7235e2268cd8b0e8e363a247d3c71b1111b62368695091d12461a781251fad123e6c58d6b09562932236c34b1b11119e3a58d8e88bf4f1c18f4189873a06221a5c34b14990fc61f88efa88b71a643488060889f36349898d1888870e840e64425874e4212208c5511cfd102e34f8022880f440c9ca44059c0a276a1f8c3f10186030458843f198fa02fc5a443e587720edc5ea435d869a346a1a5c4a91ad50cee679839516b50cc6444810106750a5e1e281bf0e4e237c12a8d4f0e220a5a195c57b1952226a193c685060a07cc13c431f8ab23eea17ec3b9055e414c6ce42efa22a1a5c89e870301a204dc32e86dc85b70f1439381bf20b621a418f87de85770b1c1ac86a2854b0e343df42a38e2205242bd40f9875203e214fc693138d07be0f78794851f12fc54b4281873a05442d187ee84e30edc06341df876a077a135c0950542022c01341e3885e2ee206fc73f0e821c4434e81e281b3037c06c802684af1d2c1ef42398ea6172211ac5071475083e187820e84631c84002422f882a104c005888284430e741a791e51a4d087615c8e80842f165474d4211881e4e82107c7210e2a0012103c42717723a2426284c70db24ecc06884110145080e213902e83f715c472841ef901612420f6d3351be507ae0ec8d4f0f461c44439913303c7109c2bc90fc83bf0ab474041dd8f3a48f20edc5af264d06ee26e856109bd069e101866504a105d61e6821f054a05d41c883470d4506861639096833f07fc839419d879a4dea0cac19506960d3466e419595460d2455a418b80de214a032c5950e7500f601e8064831338dc0e6417b846e0c9a008c01111c505be0088d5082db00446f8415b802219020a3c0110be5051600886f4802700440094137802219ba08fc01112f5043e008897681f300444b840eb802205b2068c01112dd02de008896a814700444b3408380221aba040c01102dd01f6008813680f700444aa407580222542039c011129901c6008893280db00440a34061802217da013c011004d01563788736806b1af4364900a80470f0c831401f820e093200cc1070491004600881ef01f1004645f894b11e201b40398011003207ac19888cb003e0eb4840807b00e2008c5258964804707b40f58347125a092c36d8054803f0aec198839d07be292c3f687910069006603980610023004400f81ef01aa231400c874f00e1006600c80bb03de004401181eb00f6420447b83ad1f023ba409e872f04e2225c786407391e201cc9c1888a80e707bc008801f01a9) (ReplayFast.packedGroup 6 0x192e3c185cd000e4aa41c68163074e1a5c98692950c951e0e00387510b990cbe02180410bde45da116d36f0b5a1f94116832f0a511dde52c874714a91d8e4cd8a1b138a272a351c69f1d8119ee38c930a8c63018422d86308b9b149c0b1c0070d464ca40b1450795b21d1c56a436386c6293c83c436f8d2e4454491905482c7173400386a3074e0fbc1e380ad27a60dbc9e986a3000e0e9c1f785ad0796058c28345cd8d46058c9e98e5f0c3d14865ee874717bd10869ba80a28427056429041638d46001c1d385cd153e48c497e816300c6441c89887a7084247ac1094163800e1a8c2e692fd153e48c424d83a70cf615343c184791d0a4874331841b220a058c17b467b800e1a8c2e692fd153e19ec31c867123e21d8a33dc6a30f5e28ca1aac67b0c720d522e6c6a3000e13c405686a30b9a1ddc1b7c36f05de187a3bbc6a3000e02b43518007074e4f0451985cd0d4616cc34b836f0d62126c2d686e70ce2458c2ef87630c264c3c844816f2745173635180070eee1e8404c85cc8f5f1a5c37347a7a1ba44c414245cd815a0e9c12091250b991e863bb8007074e1a8c91090ca8eef001c35180ad000e0e9c351928f25d2126c3bb87a10c72090c3be86690d6d1e8623c84751cae09323bbc007074e1a8c3d082430f4e1b543bb47a78f4218e489a866a8f43001c1d386a3251e4ba41268a330dce0a0c4ed47838a9a1d7a3c0ca7f18120e54581477f8a72359a3bec25d1c5d17362e682848eef173414347758e721cd42cb93968ee30da4127474184521d023b6c68512a50bd617a82848ecb165c89744f7897e13da3b1c60d1cf11d7e23c84730c2243c23adc63b0af119d62ef86748e831c6c1a0473f8bde41e238fcb93138a329a273c5ad1772148c2168719026d05ae0ff84e680b305ac02c4203849e080c12446a3800e1d4430f46578b5a1a8c0f040a784b2018c05380432139194e0e190a888430a2c30c8284800f16cc0038421104915fe332932a8a4315347284421800e107e254801a86730b0c09287a084671d2c6cb41db9a9a1d1c6a5419f8e96025e3a68d96800f001c51480070de100fe2cb88c2800f00fc11980070cae1ad419c86e50cd22782003c03f000e491c1d585d51c7e1bfa01fc03f012e195c7da4097833e001c04b82ef000e00fc0cf85b321b6157a0cfc007007e025c32b83ab01661a5c0cf854d035a06a439290cd27260e2c62e8302833f1a5c43f80b30a56158c2d9855f14b211bc1dc84c10d3a1b8204bc03f0ca6001c32b803f0b66491c51984330a8a45b47d78421100a42bc4f082d504ca07fc7ae81f7024217fc7d084691f8502368ae80d6807f001c01f841f02723a3404b819f097e023471383ab0b5a14840ed83d31ece141c84490dd1be9067e09c81ff06ce3a4c543819f0c764a4a0edd39b03b5107e04b8711011a3eec01f8657000e5024213871f0afe0d1c0af810f0365025e04b808d21b6001a04bc08d1f7600fc32b9409084e14940af857e811b00fc1198339000e1a840598097011a1a5c4a484768673195ca2642338cae149a01fc007007e21fc01f84bf0cae001c28085b30eae28cc219842722a60ce47288faf083e08cc40288091eda42bc3bb89e105aa09940ff8f5d03fa07dc45c8fa10bfe3adc5868fc2807f195c2b185fb007e1c447018a58807f195c2fd8fbb0e7e00fc00385ad084e454c2bc8571098a1a5c24f887b0e12034201fc007075602cc055869703fe3a3c01f91268e7f195c2fd92471f751aae21380b321821aaa392c3ab1b9d1c7e4dc8a591d3e35c235dd1991ae117de323863b08f1076e25f83ab02721a840af9393229e028c0ed838b0412191c2fb468985720ab45fd46578d12001c32b86bb0bae0cc437f81ff16f51aee2d986570d12175c19880070eae389c83786fd0d7608745ee46fd87720ecc5d546bb89662f12357c33707a51a262eb83310cae0e74344851f17251a2632b85d706621fb43c88e6f178d195e07b85d7073a195c9cd849907c20ab432cc4a91975195e2eb87eb0fda1fc443487910fd239bc9cd84990bae162c2578d770b3a27546a9852b01bd18a66b481271589180e06f85808bfb411c895811e8bd712cc2548b4c8baf12a45a74581968a14dc5ab451f855a258a27fc58b0b0e2ce2238c12b1c990fee68086bb1b0d081e9cb86a88407184c33540078cde001c101854507f6003425f82071ca100362a284bf1ca2109c81781710dea0db40ca86ab148200342078e8508e23e0c96186db239d0fee33780070406151425f8e5107f6081e34b8597075e1cec3838701040d0fee10180070a8a12fc2d684270a3e39443378433099a03dc817817104661bd41b681951ec21aac2548f85222e00a4207880523663e0a003c00727a628a2003d3d30ac613fc00382030cde1a5c2cb83af0e7639d438387010b7a04dc41a876b07f6287438d8e610bf90fee2b183fb14b113fe00382030cde16b429586970b2e0ebc39d87070e0204dc2168207264d09862c58589169d081e09b842d01a216b4392806b228d001e10382030cde1ae42d986970b2e0ebc39d87070e0204dc068842d0b024e6c301836d032a4f4c27f84eb1f0a3e2c7c68f0f1f0619dc21a84890076001c13045818382057c38f42078a56070410184bf0b5a4f4c4d8815f264e10b42178688840719bc4878203040e)) (q (ReplayFast.packedGroup 6 0x1c254877f133e26ec78385451492049c7708141214a278a108cb7f18f22b720b8c7b70cdd05a64db8c7913e5020625f915305ee165c1d481c1079605a40b8876523be12041318081072e103c10886f305e613d23dbc78301ce129c3db87e507860f145c847e58a56167406f88730f4648f45ee47b7894e167407385890b7a20ac9c68bdc8f670f0c5c94783894e365a052c0a5134d1dfe83089bb018a27da108c5970421192ea0a864a8bc3129c254899a830b06142f0453d8a7a354a12bc3b904ad0bf63a482fc8e9b1d2441b4281877a0a0237ec58b119900ee01d91ba86730e8419c46c387564d222eac52d1ec90efe1ea83fe841f140410742bd877e0af2286c74b0a19173e1db86fc8a4b0ebc2ea4511800e11b214fc751053d10361e688fc874f181c20642f5a10e09641e4837b074e0bd2192c3b70fdd0af60a78324846700e43db422183020af20a3c3ab028d0036110801b0b9e0884119800d15862f1c6a9853d04562d3a217c3af0d2e1cea119c00d0442354c25780e71481018e6a984ad1ae50036110801b0b9e08840068bc700c6162c487915516a1018e3df8d76801b173c110823300c6006c07380070f0614949cd800d0a22436c7c9890f06e210bc334877f0d3a1b92031c2210b9e018c2dbc74d1ae5018e11085cf0b66039c00387571f02018c5ff4511869a3442119cac30443173c25385110b6e1b0c11988010e961d142c48bdf15b2334c3d9859721b62dac88982208f67361c5b5880323ad088664a8d01054e0882361c5110952039c3fb45118b1212842e787b30fca14445de8d6103ba1e449ee852b282a0a3c5a287eb209a064c2cc45118fca162425485cf0a2227343df8a588a23173c3f287f910021ecc2c485110f7e334c5b58589067a40446808c9505de310404f80b28a2320045c98aef17be162419e901117362e2443f86c30a222f32400c3b507720edc5ca47f9894e12846af87e5094e173c2c48bdd0f7e365a3f2c4a90fca039ca2647e58b1212a42e780e7000e1fd45028a5913ea16741cd82a70a3643543f287ea8feb0ed41dc8a068f6712843d98ab88fcb14ac3e2c86901bd1ece2c487b30b9e2b6453987bf8772240c8aa86c28f6712a4073899c8f5f129c56a45118a2227523d3c00713d91e86743882a8f2f093c84f84788f070ed41dc8cbc8eff1dfc26047718b160e740f84505869a1412321caad0952264a2e7cd350942173c695422d845a0d122e7c72d0ee212842c485cf27122ad46a68bb5078a38643c78b3f0c86349c66e464385de200c9f245cf9a561d149c485cf1a9a1e0c32183c3078a2e2a3c1d3f922aa2ed2321c4270e8a16b42de84c1112620ac416882f0d3a1c4482d88690f221e3487b80df0afa15140ec8529175e2b843218149024e47ec05945cf952a29bc55b83c322aa173a3b8c76d1a69157e393855e8edb12a40738a288ec70eb403a87368e5b352c2538d348deb16242c38d648db3197437246cb98f231ba355c5891975195e1ce904d030a4f2a325d1c91571190e5708d27172d189e3a58cd28c0316242c38aba8bfb0a9c4fa45cd869a16622afc2550415149637a939b0019146e1da82a71ba1144640e91d68a0b0e746df431b875a1c2439a40a98212038c054420b874606f41618796827f28fc521869f13f9029663c89e480c70ae46cd82b31899003600385ad014a109c0068505063638f409f80b307a6018c1d680bb228e1ac436b86ad016a047c6fa857124a504fe052850506360bdc003890f24624ed409f8e3d084e16b43a285010a22018c8a3917b25d21494295846b08de082c9f889e927ba1802288c9db13d217ec7528f0d1e5a1d8c0c184a7132d141600680a5084e16b492385050db21b6c32e85fc8a0b001c0599165084e1404355852b0a8a11ac487850526de274c7af8f731eee3ba45968f708a0b001c8b280ed084e16b43a285010132028c0408657098e0ec429487111002224c217820b095221da217cc8516a2290c7298d3684173d7c7b98f771e5a3ba47b8805d1b4d00360528007032a0db4006831b1c7a4ed491882f702863c3c9828642801b0db40ca80a50e8a001c10580d3260a0034365420b86da065405285b3000e4e1c0698f6f1dd6195c4f489d3013202ae07e8ea6814b491c05280ab219602ca055c0a50e8a001c0ca836d1ede4fc48658e3d1d4e3bac07e89b117fe162448193dd0c4d029692385ad0a0a10bc05980ab075a03cc0528043008207841c5830b0e521c2438180d104161b82217d247000e06541b6842f0db6034c7b78eeb260a3e2c2468bfe885f03cc28285ad0b6610bc3258801274510be84f842f0c9514160e09247000e16cc0b480a30eda02cc055889522ca011402183ad0a221414105c6d90db6091c32f866504160c0a282d2470b5a146c282880125d24682288c5112076157a282d2470e8a001c27b85050b9a00f436b942b27a626c228dc51b0936472c39686e08edb0db40ca800701a64c14a26464b86da3d9c125824f008602922e6c90f0b66157c2828b431a5628b4638904f1969058e004876d06f502860b180a10cd2427c3e74163814219a43b8400782c6173487f800686df29648aa89cc82c7001c3c1836f23d6058c00383a70f06173434b83ef071a4c3494a944c86df1e0c00385cd074e4aa4056838d0c96429434b836f0515) (q (ReplayFast.packedGroup 6 0x195c08a84a91ce904562c485bd0952045232bc539000e003441687910cae513c82b8b811cde2bba32bc8350ed620b43c8882b20b61dd482586570f422daa3bac5390db220b43c8800727c91b6682b800c8d671acc36c46fd87722f7a0edc3b70b3e3864415418d873a076c37e93cb0f1e063470d41dba09a0e7437e81932795025e2d981db0c42025a040c0810f051d8e5ef874b17691b2e3658b408eb731e463791d7191117461db88a680db20ac416905b0f224364036422d8752174411647439a4e31e462c46f3894e2f72052ce491bba1a146f280e100e502062cf85890b7a029404046ed8d2e3772331c7512031192e415882d20b61e4486c8d2719ad16e61ab86fa85eb02e417a453981d200321cbd1e70d3505c63a38b6680ab1d441d491150d2e0a2c143892304861b9a006c1711976162402a8171001a0dbe668874719a5003602a8171001a49fc3a283a919a62a745918b9306de313c63c878f20b639b4652928f17f90dbe2ce8a9d21fe330c29c836e82e301542dc81711aee0e5c0b88782872f003493f817117be00340b880550e8a0f041cb8b090c962a4c63c8a6c8c9729b42cf90ff222a1a5c32585bb1549192e56585fb9006371a1cbc17116d6167c006817100aa1d141cb85fb203208b6692822d192917ee2cf85fb0c96316c1168cd68c97167c693878f20b6436469245fb875217469478c40872f05c402a8745222a1a5c1cb85bba27a16d638180d10dc515163c883fa872f0f04680859f1006349a1b1cc79018a1dea18ec091049908b673b90d882e305c402a87471ae6003493f83a902e201543a28ac3178e06fc2dd822d063a320c616928f1a2239b43ce829d214a33aa18ecd671586167434b8b4f024e0c746888e6d0f3a1e4464e870519d602e47478c2c863b0154561859d0e8a003480c8ceb07da0e52116c055001a49fc5e381bf15860ea41e1859d0e4e1d1425f90b921fe165c6758c830e721cdc1cf8b4f04aa1a34092839500e232743c78d1120b61f7c1e3928f0e36496416083eb029208b20b8c171063a01542548776863b003418e817100aa1d1c3a285070752039c9478bdd1a4639b43ce87910942357c04f83971b0a2d9c63c8d270e0a324c67e80b906c50e5e25f85970a8a454c39b85f725250c760b880550e8e30fa14ec3c30e4e4eda0b8c4a902e1082e06180c1162905c61e180550b3a1d14006817114d626740738a7304160a742408a90853b2b2488a86970dc61ac435680751546098e1f68dc6841743fc5488199900631e20b8c3c300aa1c9c3a2800d02e2001c4fa89b90752095463c83a3037a1e3c3b4838120b60b040cc89cd03820f2c2d78397289a109c05ac0b5208e378a0ccce6d278228720b8c3c300aa16743938745001a039c0b88aef075206f40cc84a1177a109c1318b8904aa31e41d1878f0ed20e0443487c7041640642da8ba922561a7414e831d0e85082e5c48255179a0ea45778b9b04160a7e5d4928f16f5098e34b929516f506661d485970e721cdc34686930e0201c406886e50cbe2dea0b8c745078616741d4817103322d5c29c84a1168a109c1319019166639b43d188730b6a15c4895869d0d621ab43a180750e220a7c71180608b6b1ce439b868d0d261c0c03a853d81a21b62131cb5707522cac0948c9d16664a3c58141eb871a22c20ccc5970e721cdc342868d0d261c04038800903d615142508b4482e31674131817109420dbc0cc848198f20fb69c6878e83330ea46438c77024e109c9c687890f1e204c693870518b2122c80c81bb18c61bdc0a587370e6a065c0cc912b0daa01dc1a392e9049e2fc21b7d1150d2e1bdc37186b10d5a01d49c6878f1026349c67881270e0a122c0dd41718b3a14e4325938d0f1e0e5463c8cf105de05c2131c3a90786167485c90ff0b2e1ce439b86850d1a1a4c3808071001207ac2a281d90f3a1e442508c791a4e314202ac05504c632ea179d0ad1ae5098e02a82d300aa2b0c1318055000e29046bb83c319062d3c2ce9391271614ac29e87c50f1d098e02a8cbb00aa35dc02a826305a7162c5a7426381ce2f1c56180e727ee029429e4211920602962ce9155014905c65488539190d04564d8836f0bf503e659a89c514d9015600681150ea201541d481710a56192c2cb87390e6e1a1434686930e0203e400481eba25e0344216875b0dc905c6006811500aa128465b8d6124fe1d442c4859d078616f4260882d0d3a1e44371869712062e0c63c8ae282b7038c853411580aa020625084a71abd01b659a8c7918c9015600683a902e21d4402a80810a5616d403680a58a561744a0283c503d501b62cb84bf0e72454c346815b0db201b2040c00d0b1205c402a8081014a16742de882b105a3a1c3c881150786084208ac59d0b7a20b43c884270ea216b4260869d2256411c3728e5f0cba1d8c3c040a599a616249fb8bde81031d4421385ad075243fc87c91150d2e0bbc2b8912b0eea1b9c34e86690cc62ac409b838d0dda0fac294834702921e6c04087b3098102065788a75179e2c145ce4055895205c400680e7000e034c02a852b010217ea02ac0e7000e0f2c0e084a90ea2109c2d683a90b12098c2ce85bd105620b44348791014a0f0c3d884c101be1c4434e854521fa44ac8238de30afa1ce439b8055072e17a434991dd022a0b4c17683ec84c7) (ReplayFast.packedGroup 6 0x2e419d88bd004a331219dcb9506f641ba181c3b516d616f44168791058e0eac1ce904d03e204741a3830303fe31020c9c33b0b12064c2cd85350b7a20b43c8837506fa20ac82d8d1d01ca2bc46938b9c86fb28441ca89ba86eb326c1ca8b24832716245268193199203941f2433b8b120ed40c9859b0a6a15720c9ccf7067a2d7a075c4a901d5063638a8c6281d703ac036833b0326162429a89d5105a1e447018715031a0dd463c8b3286eb16244ea88350ed60df21aec391070e0c1a0c6c5890a6a275441a876b105a1e447018711031a146c63c8b03081a2c8a0c6c3ad0b1214d44ea882d0f222c545f887b3209a0d640c68c8683270cec036800d149a064c2ce835d0fd6416c68d90d901ce2f4a1aecc8b07360d7412b419381d601b400684d303261fac3f688690f2235c41ba8711077d064e3c08cc716ba16640c983bf12761c4435d47818b12380c4ea8711105a1e441ba840d15fe31e45f544d38b12134c3f887e913aa2d74808827a89a7146c64543bf881a30da19dc0eb00da003419d8589077e14d44ea882d1c061c543db84d3094e286a269c5890a6a380c38a89d5105a1e4441588690a72134c652825901ca1e045b8839d1d460732269c5890a6a380c38a89d5105a1edc415886907aa22cc26947b790fe123e59987b31a2d0efe52683bf0b3a123c3f5905b094e346486c80e717a1123e2538d190a0a2d6a1dfc5b310fe0d74247850d16b90cee075806d001a0efc19d8589077e14d44ea882d105621a41ea87b7116614d42d9875721b61564745906f16461ecc66147b78b1214d44ea882d07aa134e2d9875716ce436c3d98d84867721fc2c4853513aa20b43c8833b148e475c4dc433b8d2e21fc2c4853513aa20b4701871106762c0c3d98c32877f29342c483bf0b121edc16384a709a630d438591948f6f0ee44ea84c110561a7443487b7186e4c2466347b79166362a1dfc5b310fe1a5c2478e030e2230dc19dc1ff06b23a3c39289190196035c92740eb895201b4006833b0f6e283c07584a719f903ae2c485351c061c5429c858913aa20d43b58cd5173603ac62c851b01ca3262075cb9b079e275441687911c061c441d7869716560e7428681cd068e0efc05c80ea8f6f33d419dc5890b3a0e641a783b903e214d419e8b5c863f436c18f406d80da0cec2548a28867701b419d84a914b10cee036833a8f6720543c885350b1212f40938705274a121e24384d886770cec25384a914a91c7e38581a0867749fc19d40eb85160a241c8825b040203ac19f464b801a11b21bacc4918f22c7a19dc59d0b12003423685350a7216f44168791067612a4a27433b801a11b419d85890a721bca19dc5890b3a14d42de882b10d2280c41687910a7214743c089c301821c1487f8ba285eb14d494d42118e2a224a0c6c11d0e164cfa036c0e704221624006912d06761ecc29a85bd00da20ac5db80f9a0b63662036d12d0f6e2f7c2c485350b7a20b43c88fdb031a03e4036864b06ea1c7c17a81cc8f6f44b42c485350b7a20b43c884a716d2349c7a08cfe8f67129c6c6433b801a44b41088589067614e43d984a717651ece2c485390a6a16f4415886914061ecc2538ba68f67162429a85bd105a1e4429c84a715da349c7a08b9886770cec2538d3e86770cec3db8bd30b1227142538d18867744b43d9833b0f6f129c90f47b3894e2f4219dc5890b7a20b43c8882b10d2416c92c8a3b02921c442bd84a706751ec64e08d068f071ac437246ed97be170c5d487151e8918ce0208108842308443199057167d18ce07382110b1200348969057279a16f4415882d20b61e4469386ed176e350c3658cdf1fb6053443f83751be618ca376c7910b1235041078539173e2e5c5c083cd04b21bb40a347818a72280c56f4539878a3f6a108c589001a14e42c4800d042249fc9cc93cd0b7a20b43c88d27102a35049f28d4d19ba1a5c9218d3b097a049c24193a4842316243c0912d04221e0c759882b20b621a425a878994062ea23c1c5b31a362f4c6a090d9138a1e742478791217213a23c0c58904221e04759882b105a416c3c884b51a4e2ed47a08b9a8f0335043a883a90db34a3c61b453981ce2c8c5ae818d15dd08465ef8cd31b1e06361e08fda801b02040068ac2830b161c0f8400d81022d3c04082110036020429c818d001a061407b858b000e27245c28e5307722f220c6c2110a72001c040800d1446319c0c682110102006a0c6cb370b164e2c3c8882d01ee1b645d64185873a162c2cf83b7031a16f40f881851bb51dfe6938cd88b6f16dc69a46f587360e7458746d98b3e16f45a7818d1a69084600680f70421178651f938b190108462f08081178e020436c86430a721bd42598a3322aa28e410846f58102190c51991550dea0842321c7471ae508461e282108bc302046bb45cd969e349c67543638d0e0ad41b14081801a03dc040437d962a1734631436387364f0c1be836281030204539808115b2178404085070bc21d2c04086d91569178604086430a7217823bdc4a715ad1dd65488c7914d5190e04085390c8612a44cf464381021b6429c85890942190c25487bf132902062548080822b32543a58c6c8103020429c87f7010214e436c8776810304543ba80810de51dd625487750a7227323bac4a9105614e47438a588caf0f3488841158a72)))) (q (q (ReplayFast.packedGroup 6 0x2e416c828b04a61d640ee42a5876e07440e385cd01721fac152828a86ff06bc28c81b8864f0b041bf83ad064e1cd2346c1f324d9195e03e81b08c432d8c64793bf0a7a365214cc2991add16e607180268533351c14c8c3a8b330ee43f9429981d2365414c8598831316440c445998eae18847c0859901ce2f5a2ccc2af01ce2e3a14cc1d1042e365431085991b22026c14c8ccc8b3318842dc43778e9216941dc8e330b310a961c882a4853316941dc869f055e0bf49b4874d06ee0e741cc8871068e2ca43e48299268116e632b868d191a16e45b0468d96260bf42d28b8715122baa32bcc4b0b722c822bcc013036d056e128815b0491036e10f82a106c2038406d908d004d056e31f815a8a7302742a684270af214e2321c12f026a009a314c1ff06ce1cfa165c38d07160d9c16545f986121ca46de45cda7960f7c1da8b8e8b8733e40958d808b7316e46578363199516e654490111a8916de38a8aaa8473165411c456d884e44ac74d445f88be34c22aec63b0e4619c229ed09118f1085e5698695042d0cee1da8349058622dc19d4217842e2b4a274c2c70615085e9ad8216863f1644864421795aa2ad42748ac3063e2a7456c8a6b073a085c17e85a1159d14e63af90fc839b462c0e644e995aa2b0c07484ab133913461d7873b24862ac2247c6c71f7d10361d786990c1e1cea18fc4a315710b4e1ce85a505f900ae1d786990055067e23d863d08e5064e9408f3e81ff03fc5938129168d03fe092812719c903e624780f9032603fc036800d0b6616dc3ab819f21b6243c206882d0f2234d45a791d71acd067e169840d09a220740cf4193801a01b40c9831f1ad5064e07f806d0c8603e407f806d05a601b46b9840d105621a445984e9032513c65208d671906279c5a744e980da16e465d44d389662722268cd6b081a20d43b585f919d5123e0368d7681ff01b416980ff07aa01b400d806d169e003403680ff073a35ac29a840d105a20d43c8876b209a349c6b6811d091e33b43148d130e1606841ac8c2e891f20b43c8904d023a0e7441a876b1ada475c28683470b9a344438f8d6681ff01b416980fe863f083c68840ff863e03fc036927f00350c7e03680f9032634d400685b30a6a0c7a0cfc77f166d064e206882d0f22173207fc0f903261d1403686b904c22d3c5e3819f21b635dc0a68535096a1e743cf8d670f2220543c68767097a049c38288c70fba065c26c80ff0005067e6bb83c511d633aa0c9c06d05a603e429a800d00da16cc0c9819f063f1d4418f419f9a6e14e45e34193881a20b43c8882b20b62f1c25a8b511a4e33b207cc00d1ad601b603680f9033e123c03680f90e960f543a28589001a16cc5b58d8f0b3614d42508d6109a204540628c790f221fb42698d0121b6361c2ac8127032637dc6eb8273808e09ca269c34f067603dc66944d1a226445417785970dee34044908d86891f003403680f909421d2c1ea87450b122dac6c78bdf1ac20edc68e88eb0f3a34043c890db05de1d6a19dc39b076a235a07cc06d01f208b425480e70eed064e3c781930f2505c60b88b6a85eb31e4649422d80da03e429080f9001a01b425384d11b2e1d1425a879d078a16245b387b311d6361486d8cfc8327205c0de911e81f303e493f876c81f30034036819309a608b43b182f50d9603e43c742f5896a0a7e88193e4845b0034036819309a60a7c896822d16d50af61d484e8845b1d141168bde853f003403685350e8a16cc14f90b92032156419d85c30e421bb47a284b50e2a123c3ce429f87521d14250829f15de2cac5a284b50f3e1e343ec82bd16660f1c1f5834705ea04a45ab84e98b2e4dc439b86930d1a1c0429e8070853f0ea43a285890e861e3c82d87d7096a2e6c15e829e89a735046c783a90e8a322c5e98b5d18f21e3c82d8e6d0db2346a0c9c00d00da064c26987452226165c9e391150dee13a42788b411a7a12f426d8cdf09420bbc69644f18b3616243938b3f1a7606f4093856d270a12143cc881889d301b43a292aa89a71d149558d4083770e34986419380da1d148898597001a16cc9e38559032606ec3b1814d1e6a033c06b8b3f115a34ea0ddc06d0e8a444c2cb800d0b6615649e381bb17be01b43a2800d029a13c40bc8f3483771d1488a86f72226165c34b81bb179a2bbc25e84db0b762e6a0ddd1150dee444c2cb8697096a1e743d188730dc61a748c781bb20321eda0ddc4b50f3a20542c481bb16ae4d7459541bb896a1e741e2858911d61ecc67841938e8a1a5c8898597222a1d142d98559278e1bdc5ae8d7b024e1b8c35686b100ea064c0a087931e52205c24481ba88bf1e8c439918e8247048c8c4440d8b363da21f2c2af14a90efe1ac911c86fb146c58a432380920c8a1bac2b718d90cee1d28179019e0b1c1ab928f24c50c0e2d9845e84bf41bc0708010832713a45ae40eb84be195a036c4a901d62dac075806d001a064c6c785890b3614d42de882d0f2203ac63c8c94832716240c98d8f0b3614d42de882b20b6347419d830313762bc40728b2486070c0c1d984990b9e039450f4303873a16f441a876b06050cee2cd853506760e745b5433b8b7a20d43b583b506070f7c1a68d24832716240c982c71b1e166c29a85bd105620b482d87911a3a0c0c19d8af1117a2c9219dc2c707aa16cc1ce81cd1be6) (ReplayFast.packedGroup 6 0x14d455a46a581ce1a92378d2e90dc11a9631081890d4a1b5a36fc20f14391b5e3788a288d4b0f2c841468b8a5a2d5a33bc7151439197e07c8ab48c43039c07c8391133918564cf84a9158917f66638ca5041e334a2f9cc79151516d604881088b0b167417e457382ce268a0c4c0e7031114662538d7689e703e43bd8ac489e32d9c273c4a7169d135607c8461952240445614189831228140c48658879303e454e431f8a5a330a0c4c189141e0bc62548cea83130f542d9831f104a0c7c1e481890cde001c43f94070d2e11b42cd8563075a0ed44dc839d03e20d1c178912703fe27820c4c3b50bfa06220fac56303ea43541cd89a4831326e43da818914810f2618f80f913390c7e1e4831f0cde1d143a582ef0be50c7e1e4866f0a2221fc15683b50952166c5a7831f1acd0f261e483d5083d0f261df85b11322147c3f68791079212a427843c984c2264415683b5007e1c2c86d8139248611b425983c901661b5c2cd90d50a5614cc254857309f6354c230849e87df321c29b8c7687932d9c8278c92877f03e41c8c4a915850d5607c8ad8863f14b40fa43019b0e2dac4f38c9485db03e453542bf8e2a280c40d888e84bb162c3a583b91ca5092e5248a03143107d62c588d283770edc6f7419182ae4aba0c3c0d706010486007800b02fd035e224845508ae3b12052cfb31d62064478c401f81ce007a046c0cb1bbd007e1f78621003e023412c86fb07920292046c3ef003e146400f80d703761d443a28d1f17b236542738d90803f03a461d8bd9037618841f780d7049644f40ff83af011a1ce439a8e8f050e161438180b904ba0184090865f0dbe250400f4121a696060471c81e91a8e031c5b1408d8376060431083ef01ae092c1e990db227a38e40ff82d504ca1a1434b800903d23e047c98f5d011a0bb46e193391e3a09fc01c8efb03ea1e943d690672162048479f915d08363e846858fc3048e08f41aa8eb71eda22bc7e541218296060c0c38d05166234541ce91ac811b07a40c090db227a38e40ff83af0e6e3f3c2c2808d06163c741c8917d1f4213546a3831f1afd02360c0811d011a3cfc0a58d0502422cc2125c0d70376060471c862107de07fc16a80fb0e8a13cc3ab869710fe1854747825d01720efc0a5824b057e4c3c03a865f003e191437042bf8d2e1ae40c08e3904ca04746e1808d085e3cec79c8f2d1e56161430481f70f52211c3e8868b057e19dc0908e6316c913ce0ff83af17622bac5e18ba51c12141445381c70fda2f2c05c87910e1641e449d839120d90efe6828e0909e5007e31083ef03fe007a125c3af02d6023479740d787de3d0406b4193875e1c2c92183050d0a002413e40d787de18841df913d01ae1a5c2da911481af06ec0c083bf07de18840f480d7187504865ed88a71c9a360a06bce2721b644f416383af04ca07fc1ac8f5d24663e4c18287030d4a3e8409087a520ce035c1c6897f044a47d431d824a81af0ebc143828508b6032c311822501ae064c7b643bf8376060431083ef0eae1cec61d825d071a21fc34b8e8f03fe0d6406587251c56035c03a8225077d1cee1f786210d2e185461d43ef81ce33e46b78bd916c606ec2c88d952122349a152c00b027907ae2c8833c837718840f583af042e0a943a886d925fa06ec1f742a581d20a946a345cd81c62522171c69705c50a9615293be89bf1a5c30a809b06ce137c44244f39662071c68742998d2e165c165842f0e0e0a62172c66909e611d2165c5970e0210ba14cc13701a21f9a0f5c299042e07ac056836505c907ae14c821703d6188484182cb187516e6350807381c601ca097c3af0e523914183812f09a303742dc41eb81d20a640f580b90e8a085c39d873f1b220a640738621075e085c91b8d9516c633e46668bd907421a7c9b485cd10da094c3c884d125fe3602268c59709a11cfe6c88d950532085c0f5809b06d2039c05c874516c635bc67c8ccd17b20e842c8936910da21cc3c887a3039e04740d7814924b11cee31083af246e0a0c61d836902b7026c0ad471f8136448a0f5cd91042e23746b784a31ab901563a880ad03d60152152c2a51add1bb6952851a8db31d448f5467b835e026c9164131859a04c499b4175879a026c1b0821f275e05d433d866501051b2e334847b15820942310c6211add1aee8488dc68d5b4e343f54693813a154c0dc4681980a48522e6c72717b2347c0df9367078a4d622e1c29d10d916ee1d1936c8ad736543908681000914be1d492368a33429461d44e79cda1e8c43993691999067e0cf807084eb095428d87cd04e90c7e6c1874d197d096e2b5825b0c850a9631082a516c6085c67c8d95212224ec18f811d017218a461d44df9b6e097438188c085c716ec88a42db813a391a152c62105320a9416d8b63222a1bdc88985971a3e2afc6c042db85aa0a94950862105324efc3a28ca307320ebc34b81d116c6071c2e680b90fd61fb4144828b0f221f4c0f982531b8e0b8c16d8d1e85c734846c182e30b2e1bdc21742a58532188410b8b63054a444c2b7815d17b2444c2cb91150dee15c434b8d95187616941db859105aa026c1b09295034e170c6c08d5d1276100c3c7879320b6205c0eb84df029214ac29784e71b110a9610b82990c422d8c9df8745075e1a5c6ca8c3b0e4e0edc0de839906c20a94848831f1276)) (q (ReplayFast.packedGroup 6 0x204295830304f600fc09c92430e1606bc184812126c50c0e18180810b660f341638227075a213c075864303421c0c0d781650aae10cc84182c70102089c0758643232200a43de9233079a0a440c085b303ca256c31182290eae3adc4188f6c860714ac07b8303029202cc86d890f0f362dea181c08101ee14ac0d7813904f7243c5bd859f0b7a20b43c8827b17e1008601089b881d70714075427b96064e544f0403b821a0e9c3fe803a84bf11b42d98df927da1a2c29683b90b1649047298c86810309ec16a816906de097c2dc827b01f20c0c2d9800d010221fc2ac93c707910dbe16a816904f60dbc0b1906e86df09ec28880f906dd09ee13d874501f20034181822d21b6145c7a08ab48a2f2b3c2d98559278e29cc390817906ae1a94555427b801a145c13d80f9060629cc5618ad90a7a29aa2f6caa714ba31e45414517801a0c0c89680f90a2e16f4416879106550f260bc872106de3cd40028ad115520c641e445eb8b162cfa2f0d05d2399020600680810b733d0407c800d06de2b3a2dbc00d0af217cc53245358a6a0dba28bc58b0b12298a286cc1510591356220903888a7114c7cb446785662fba227c043285d0f26532850d155d0dbe2808721000a0d5e2db8ad886571dd4561431f8746162c0e540618cc2199c030430186022962181c2d501ee05a20c9c649237d05a603683f3031205a407c81930e8a140428390b9278e29cc1e0901915922aac1e48ad885eb14b455d419381f205a403683f303120bd43318357058e0e9428083030e16490c7f283050c320cac0c9869b180a17b438e419386ae0b1c1e381928607140453993c70c4d0bd60c4806d01f229cc55590b715b102360468bdc82d303e432f8169045b1d2c56c41698cbe03e40b4806d07e60624539822d10fe1354535422d8a024f1c564858727b905a60368501010316cc04b8757010104fe0a88aaa80db04fc03686d90046145a09fc18900da008c09f83a5246e1c840028539089d04fe1ea8579045a2b3a097c3a30b16167c0df869f11661274731886d058205243c888810cf5020686d8302804701b4011812f0db20202097c06d004604bc18f8080825f0fcc1b7806d004602041b283a5027e001c84180ad07160e3409785b9051504fe040803f07820d940b484a716ce0bd42cf85890f1e1e4482d882d03ae16f40a484a10a5606dc04e813f1aad05a625484a702d2424452b436f804606243794023801a01b4011831f8e8a47aa011c06d001a1b64036800d07e6008c6b9803f121e119c1b2852b0c520c7c04e836e88cf1a8c6bb413f8a6e357a011c00d08ce0fcc011803f121d008e003859f0bc228fc09f87a71486095415580228bc3167c72784b30f3a17ac3c885e08c4f0f042cf81d912061e8c2c5858710e62d649b48b5488cf06245e3432d82de06da046c6a317bd01b6046846d065a0fcc313866d00da119c35584df186d1aae645901116b901b60368ace8cdb02346a04627811a35aa2bcc0f91579023619683f30af2189c046801b0e961d145b582e30782167c2e6c199022902362bc862707e60034196808d0d420eb433685cd0a2119b601f866d0a561aac2c0901107dd1aae1e0859f1c9e416c3d187eb10e6146c06f8c948cdb16249fb41f58782167c2de81f510563a1c43b408d8af2189c1f9808d065918a66b385371aa5023600686a10c520234006803f121e19b49ee85f70dda320a336c3c10b3e00342a68e4f20b61e8c3f588730a36037c64246298b3e001c37a8e350f4e1bb452146278af20cb400686a11a6a0eb42548d4d145207743c885cd27c90bbe05982ee8af306242bc86270e962f7a313c18907e60cb42bc800d0c4e1a842ec808d8d2e023426845cd8d2e16e404685cd0515189e00385d88bef361c29b8d608b0b02c401344d3894e134a196c097065a362c1968539894e35aa196c58507e619bc396832d0c4e14ac5b3800d007e35cc6c290110a6e324c6af8427013a11e423986110836012c02786290a7217dc3364627801a00fc48793dc865b0fcc1e0859f055e139c1ce832c8b0b06241f9857917ba2bbc5ef839d0b0917665c48aef20222f1a2bcc1891769145e07c8ace87e70a8c64c43c98e2a0fca1b7c13501ba15e218fc54d20590a8e1e48189063e2e4c15186d906de331c2fe852d109e330a1b7ccd10bb214ac1b286a1007e330c29b8cb7205a04d406e851685471b641b78627198e2c8c66990b70b160f144498ca50546376a313c36f007e1d0c2cf85bd10563a1c669431f8792062439d86ab1726189c356874521b60c7c66346ad998e14b4661884f19a642dc65246279962189c01f859f0a56330c6698537196e1ab404e8b230e9a32941ad8165036a04741f6904c8e9b2c8c04e8801061e1d6c3f5874c8eb7167c70c474d98620d1c5fe86690f2d1ab62cf86ad0e991aae0c48b930d56189c65846ab99621aac9ee474d800e28140108c4e8e87162c2c38b1c8e7733442538cba830b0e6c0c246a582a23d12310c80107c117662598a048313039c3528d010d4a06242888621000e372439080050e2a33520c4c1890d4a283a0c4c6a50bb21cfc0c486a524fe33722ecc6a50bb21cec352875101a61d0c59545d9895217623a1cefb018202fc629473f9a021d1c67e473b8d4a062466e416ba1b604e41d5836702d51c9641685d48df7) (q (ReplayFast.packedGroup 6 0x1f7c05782930d4e212c42681e71022099c38b86eb05cd09a61ce8a1d04ba147c621425f8312371c3c887ed02560e7412f851f19a5097e1ea87f510ee25a2115cdc71422279c62d417f9b9208ac0bf8a9f167d05fe2c380e716d616740bf85bd105621a42368a03166508ae2d8815d01ee062411585670ad2167458b8b3506762c92115c0f70312097c1cc83d501ce09d458383e10fda1e443f5886904d211b42c3822b0a56180c180427584be09a42368587137626ac2ce85e304561fac295853710d2037c4d742698b0e166c296822a84bf0ed41dc8b2484570e641ea90d503e22c1c1a489aa844f0d849be41f5940641442f141f3854e07961a4859883b74c043c787930fc6205c24141b5826a2daa0c9cdc9149228642e1824a826b1c54599412f81ee0622046cb6b1666054415f403f9d8615ec0c98e1e805b00fc04682d5005a062415185d9178e2ed425390b917b9023616a802d05460f0401f806d01021c2c921884f0d0a023409781350a360a9c13a87eb03e6416c7498d31068e2ccc5258d10826b02044278d07053e34c2097c2d5005a01b4040803f109e318c85b8c94811b020401f8365146e0e2c1f4403f85aa00b40c4808d007e2bba046c90f05aa00b40368501007e05fc04682a30b3616f441a876b025e146c59f412f807e2c52046c02d007e020436c82d500da0a8c280817f0c4d00fe16a802d00da14040c4803f280626a441a876b054604d428d8bb505aa00b40368501031200fca01858b0546020436c808c807f0b5401682a300da14040da81db0a5a00fc9f690111acd00fe16a802d00da076c2968081044e0d6c0da83ad007e140415186d91b0a04bc6fc41db85aa00b40ed82a2816f101c6ea403f85aa00b4036859b0a02062405b9403007e2e2205bc58b05aa00b40368501054602dc115825f03ea28a205bc2d5005a0a8c036858b04d202dc040835b03c909a616a802d00da14040c48227280626a44168791289e4e545c4422b8b160c949fb422785aa00b4151806d0312162c280836f27ed07961e383a30a0216cc0ed8df924820aa414b41db8b164fda0dac2d5005a0a8c2c580b700d904d616a802d03122e2205bc501026a4fda01fd391139900b6074803f0e1602040168367061a28dc16480b6830b06e40d7852b0e1903ae68483bd216e054449a8d3c81671e842de403f81ee00fc5c4803f01d602041f7818526c20c0c4fa809d17e21ad40594185807e05b66498139894e320a075c03f162a167c2c585bd03b600fc0b68c6c807f00fc0c280f7007e04e40da852b01ee04e4a0180eb0b9e2f1c5ef8c790b3a1e3c43484a101be2ef20dac0f7036903ae04083ad06b603ac8148703058e1ef49198227079a05943a081e512b506d65ef8e67105a06663c88c79178d061607b8aee82eb27241b189ca827305b45da403f807e03a4096c5d7137102ce0598e5e807f04b46c3803f1a2e0aec619403f833204b401f8d86825b066409c827b045614ac296803f025a346c15d8c36825b0cc40c283a3075a0204134835b02ca05d4075812d036909a62cf84811a21061601682bb143900fe39383b70746162c0df80f7061e06143c787eb040a4f2c01f82691a9e48f4189827684f70cc41db83a3010209ec29585f714b2027444f8347188219a4718847a84f7162c2cf85bd105a1e4463c8d768333066404093610b3e0fb49f2419981024d846a64185876e1d6a09cc13909e105b69b08080827304e41db859f02da06646b9416d876e167c7198850827302049b0872c807f173c1f0402d810200b41d6803f0272490c38592f306120c2c0d682c909f6011405b403f805a02042d9803f030a50240b69240830b00fc040802d075a04b407b8563139a061450e403f81020eb413d803e82ff1a2c5ae413582fe322a01fc081050200fc19286a1005a0e9c09a93fe874f02040168281007e0c943508331026a1602192d3ed08da0cc4345403f875a03dc040803f04f62ed2140c08126c20a042cf832527222c0a192c28106072c541988c6c850303dc5bd412d858e0d6c096427b86ca446a0bfc52d190d05b6350813581de05b2096c0eb245900fe5778b8904ba2f7a016c081026a0d940bf8a29025a020409a836506b600b401f817f04f6341c1de93ff0a56167c0ec87a3095221cc06f8d7684f7020409a8365005a00fc0bf84ff025a0d6c2cf8a13030b0ef4481417f825a167c040802d026a0d1c1db817f0a5606144fa839b07be0c943f681490f2206c408e904d1371061609683310bad05fe2cf83b7010200fc48781f107362fc2096c081005a00fc09a8365068e03dc2a0827a805b020409a835b06ca0d1c07b846d005a14ac096818502721c2c2cb81b109f2130c735817e830b14b434593ed0502345a096caef0b1609ea016c08106ca11b42cd835b068e0614016812d14260ef40a885eb1bb504b62cd83b70ee22ccc2cd815113220c92016c70b027213341b2835b03020b544de8f7d1eea3c3475289fb005a3cb4086812d0ec2215c2e9427b95de27345da8af5171106162cd81851832166c57d83b71bb607c40a8827a830b2dcc5bb8b6d16e20ecc0c2427b87362f9209ac081060606e483581b7075a03ac040813501ee09ec5bd83a701de05621d3cdf9186e14b485b8c0c86df37e4a01852d216e345a075c2c7044e03ac321430381ee) (ReplayFast.packedGroup 6 0x2d3c9d8802109e2027408480cb019201cc10980e901ce16245b58aef16ba0a5459f880d011a02845814295a7ba353c3458131026909ee2a9865684ef0d9c32186c284d30d6c0a34213898e084a039c07311b905660ac852284bb0abc06f4205879a4de20f4c5010f6107561cc8268839b00342bc41b98b1e45fa0ccc09703d106161db819882db180410b40238a02008a0b4c2d502d101b616a806c82b70b5415140f9830203e2078c39d113d02ce2d685e8815f03940c44021804202cc05780f10752165c3a89057246e3e0439b92fd0e021c1c9b780d11eda3f2c14a8be081e305b4057c0af004202cc078866f0ea20af2057c0b301e2154c01080af013a04240d9835f039903c6078815b27a228d20adc18502b612bc07889e0830b03c425784ad14a9056e9aa802081e309ec2cf8021030a162c0ad8369013603c49c1415b82b600b4604827b004206049ab835f037e415c84a8c1117fa0a740ee418582b600849aa8b0281e302e4102878f0f22416c41681d50b7a0524078415b857e026c010836904f602cc01683a90b2e0fa4978911b0762056c56081b904ba162c1d182e7030a14ac08e829684bb2d9c13b825c8373151c25f81b91c1613d213bc1bf094e09da15fcc3f095a309213dc02104f602bc3a892fd16f504e62548c82816704e405980210ea24bf45f841398166324c059813882eb0e8415f40b380420b243a880b301a605d2164c61f0166295405984a714810afe2c3812b052d06ce04e832d205902ce01081b3016614ac05783a90ea248dc97e896d039b027408480b101aa011c02581b11d0a04820d9c2c903660afc05982db06060c2404e839f0b163a1c3c781cc86130b246c343039b0a129c31442e78b16167c0c281b7023a05244a2831e85b72d5c164c0b30a6e06cc16482bf00420c0418182db06d230fc253830885b70b9c16d430986d230b2173cdc70f1e416c0a4816505ce496482c4303857e0b240d980b30a6e0c045b38b6b00420ea42cf81bf06060da45814303873e446c16d8b2302ca12741618b328603357c2538d5285cf167c4a28dc6836702bc5e68021075206cc0de82c9057e02cc057853717ba2ef41808bdf0b3a0b9a180c36916f50b9e1cf911b05b62e4c0b2849d05862ea2164c0b3059236146bd84a704e90b2629685391b150b06574852d15cd0afe01682bb99fa129c67542978b3e14342de40b3804202bc01683a90166415c3a888b1246e4bf41d882bb052e30b41498b02852f0a5c5e342bb99d62e6c1498b2a816709ec01682bb01662d9a15dc27b005a02cc273427b815e1bcc13d429f97be1e245e9429795de2f345ef8b930abe2ea2149c59f0b12031470a40b38b3e243c2de882d0f2202cc1fd408d96ae02345ae4277969a2cbc5a88b490d1e2c6a075c0eb1a8507c62ce81f084eb14b46b3426987660f72115c52d27b907c61dc81f082eb04bc77d4021845605d40108d4d247a1e743c88d3518f231b2115c02104d106661e283c1196505d659f8021804206640ba859f076e0cc40ec879d0f22307c0108175066206644fa4175815e06640ba8b85095226fa0bac0af004206641ce858b02ea09d43c887ed04564fc43104275a716513a115c275045505d6057829702e909d61dc89cf16fa173c25785c7177d08ae2c58e5313990666010839d0b1606f401681990b3e0edc9ee81d90a561e7482d87a30f221fac439904d18620f841a380e9045609d413b82d9189e3254393936705261d6213bcc53094231445f1809d0d9509d62cf83b703b21e7482d87eb02da08ae3c88c790a3632ea0ccc277015e0084074827503321fb2098c1570261008611581b30b3e0edc0ec905b0fd6008458a422b8366167c1db81d920b61fac074822a852f0cc430b428189522b92059c59f0b1602ca13dc0af178d09de0578b8884eb146c5c94269815e2ed211ac78f20b621a411a925884cf4c0472085ba84bf0edc2cf85fa84bb129c593422b86fa2c8a0d9c0af15dd04be85f87b4815f039c09780af153e11b2057c0af025e039c2368547097e057c0f1802d01da01f49cd81b10366140c04a836a83cf12fc2a3862f0ec9064e161834910dd04be073812f03ce064c2548dc9041e317a0f3c9f709523212097c1e7045604bc9ca84a90f1e21a45018dc91a2108ae2b080e714b1079e2eb80e7137107960fa8b328327039c4fa412f81ce296409780e71372064c0de80e7140621b414e80f71409064e6e48a1c82ff14cc51a40df87320792057c0af02fe162c0c98a9f01ee06241d081e70456167412e8c69195a4e549c883c30f1e12bc295886901be34a212ec59d0b160ee412e8c470a3e0ab43f590d510d212bc29580df18e508ae1158d3c832705fc05780e70326097c1a58dc904ce083c6304267a72a1e3c4348a031a2d097e6be8c890b3637e49c8419381ee06240bf81bd015e039c4ff8a4d032627ba115cc89209e33120f3c0af01ce291a0bfcb57015f039c0bf80af03ce16740978dc70f1e1e44434882d0baa289c29580f706962a7c11580df078632c2115ca9f27fd079e016822b0f2220b42ea846d153e3532057c17f037a161c073839d01ee06246e3812b0f1e1e4c3c888690faa1fb441685e30baa11b40af825f0e4e16741dc8e4d1ae227544b48887068e1c44316852b0d8e453c25d87e30cf209a41e7833f0582))))) (q (q (q (ReplayFast.packedGroup 6 0x45404b8824826f09541dd409781f20ea402a8745012e2a7c8b08ea1149a042c002867714b1045602a85b3104a01542b18115026204dc28881bf01f2025c1d480c714b21c9c4dc8a1d025e27d41d0844304aa4c5209bc0f9012e0ea402a87451d421b7c52c413180aa273208ac0551409031e3a28ea0812f01544ce40578732378202ac745012e015497e805701f2031a02ac055012e015c3a28c09251201b2063c00d159d01561f380c7001a031c04b874527722a7c82b805511620ec45fe8b7b037e2c0c1d08c41185a1c9c6088edf17e1031e02b8c36812f025c3a585b303321d1400d8b6b0262031c073859717be444c1db85cc818f025c3a58057026204540638d008263167c0738bde822b025c3a58b6b1b0e371c3c7905b01ce374c5ef409780ae025c66e80c781d201b204bc5b303321d146a680e7176a025c2cb911321224f9204bc0e7176a35340638b3e80af1d142d98057012e4c5c0cc409780ae025c0b481710a0e1cfc2c581310e8e0454669413180ae05c404b850702d21cfc2c58cd1022b44e40738520812f04543a38745012e4bf462041158e8a025c9dc80571a46083c6cb409780ae025a064c52d124101c61ad82c7075a0c6c3848dcc80af015c02a80f900ae1d141d4807127724a3c53f407180ae49fc0388aab14e64f14195407180ae49fc3a292fd16f6140439080051882304439e845e80af03e402b822d1569015e3a2807121b6243c28080c90e962dac6c38df9097a04543a290db0e96361c00d83ad0942358404e81310e6a1a14074805702b503263a2807121b6243c2808d3b27da2cfc25e80c9022b0b8c08a40c9837a1d1486d8d3b00360e8c25080c518f234ac3ca8769013a1f0c09880c90e4e03a40ad83c304aa0e0460c8367064d04c663c8793102e1bdc381870909ae0344200922f00f61b8a064c09d075a1cd434280e902b6095460d827906ce1a32038c13101921d2c5b5801b0e8a165c88981150e9612846b081370e0201c4342807b00ae1acc66940718e0e1c0406885970e721b741c3865d0d0601c209bc7330d0a03a402b8cd2826303243a58b6b0b16340428087451b0e37e41fd84bd124204ac3ca87930dee1f0c40b911509b204543a587450036128406284891ac24dfc66986b51cbe3102064c65f019204c43a285972226154c04e8c190cd2397c23d87cf0d6a2b049e4909f06c20942098cd2b0942006a078c1e91a990326280874527da34ec25e8b3f0192045488a86f709b63372064cb3f037a34ec25e850127da006c27f859b1a9a1c9c66e812b03b502be0408aa30b6615649e38141159204ac78a408d811a018c07c8ac2811b023407c80630f5d028607c8ac315b229ac54881310ee90236031800d01f22b3c05780a10ea20234031800d01f207440bc83570e4204fc7a340af80c602843a883a9251e03e453f40a181d2018c07c80c909e602bc03180f90142018c07c808d0b3e0e7454e82fd15a9032603180f915b2018c00680f901e22a6c5578a65039a40440648a8a81e3018c04680f9019203c45568a5f150a31e4098c235052503c603180c901f22a742308a6a81930234031808101f22ad45358aa304be2b2414c8a7e811b018c073808c815f2ab42538ab28143298c2538a68811b03e4539406381d2018a039c01d04ed018e031808d0b1602842cf8073078202bc06488dd0172240c0ec852b0f3a06cc3c8836508860aea064c0af0e5a02bc2d98757019202341ce80af00e602842cf80f11aee0bf46b940f18b16129c67e806d21b608ac6c240c9815e16cc3ab808d073a01cc050859f01920bf428c40c980420ebc0468063013a028403983c101e20d2405780dd0b16348c9ee825f0a563614098859701c6009c39c8737081e1a440cf40af804201540108063013a02bc06482ef19b90326057802100c602840468d4d0192031e35d8d3a815f02bc031809d018e00841778cea818f0084031808d014202742c582ef0192340467893dd212243248268485099e4e940ee40af80c60084064808d00c60274050802100e60f0407883470b164f7412f852b186619a40d392d51bf501ce39d802101ba018c0578cb1101a01cc09b85fc815f00841f9806301ba0234050809d076e03c41a3834917fa3294334824f25aa088c12f80270262330a050c06300420374073807301c6028413b8b7a8143018c01080dd014201cc007821311ba02e407380e3101a02342c580af17520b0c1d08bd3013a2f7c14f886d0f224bfc0e78bcd023a1a4c13d834710dd028607380a1018e06165ee84a7178d031e0108063013a0bba050c0af01ce2e4c0738bb5076a2f7c2ce81850042018c07380dd011a162c03980e311ba003c05c8213018e0284a014185811a018c04e858b0b7a20b43c8918b088504de007821281931a5c2cb82cb085e1c1c09b80d123b502be0578b9a80c7018c064830080c7032425080628193008402a80c91ac203240738021011a2ef46958c252122137c14c904d19c604ac6ac40c981d2008402a80e701920a54046825303090a562508d3484a7162c9ee84a10a6601b4675418580422e6c26f8b7a819303242508d768193039c064818503ba1c9c04683a100421a5c1d7858b037a1e4422187cb01720a2c144825321661d6416c8295007a34d214ac0f1011903262508bc6814301f41a38692811b) (ReplayFast.packedGroup 6 0x1c2b540c9800e30ea063c0071a3d02de0038c8e81074c2410f83610afe020a057d113243502860038bd8812f001c0828a50811b001c67c408189ba132a038c0071999018e0038bf880ab1bbc265403f804600b6003921a804b001c6c04023800e2942010c0071879006e0038d94801b351c003c03f01ee00840068081022a001c012801b0046056a00dc58b001a020408a801b00c600b401f9361078a42dc1348d07066202ba012c185003600340408021022a42dc0118d23001a020408a801b216e018c25984a7142d001e010801b001a00b40408063000e045401f9361004a0154570826910fe0ee42a0809680ab006c0068081022a42dc016803f00c6058c8378b32804b0034040801b00c6009414089a0804b003400d80810042045485b8023165e129c6914023801a020400d802d04d200fa010c00d0102006c0318021179212a44e7402196d600fc006801b005a0204134858b26c216cc0318007004a01c4075400d8046008400682f08043283c006c01b011a00340a8803e801b008c00680a1018e008405b8399032a095c3f687910a6a015205bc115003607d405b4021818e197c00d8021022a001c0788230818f008c07c80c701420034064864b0b16006c1dc833d0a020e4480340c98df6032207cc00d022a006c01083af007e03e42cb866f085e0b2c09c8707010503e691f84a904e9031e011812c8143008c050803f01ee2f7a050cb6b00363534038c33114b1003600d808d001901b62ac8f14801b006c036859d001a0284063858b0b7a20ac41688690f220e544ce9391095201c454840c785da028600d8115014226a44158869140602de0a48a1c8143006c01080070e42045409a800480e3006c2888a03154d0036036859d00360034038858b0b7a20b43c88395016e167400d858b0b7a20ac01f8e8701ee028205bc59d003616f44158e8702d2261a038c2ed001b01b4006803f003600842c58115135220b43c88443017214944158071007e3a1c07b861680e3006c01f8115135220ac74380f71399003601f801b0042303c4dc801b004201b40068597167e0ee41d7803f0036098425984c102e22d9a036cb6b06aa006c08a89a9105a1e440638a58805700ac98482cb01050036487801b01f200fc05b859d0b7a20ac416883510d21e443b58055140600341cc83b91c0607c42608711068e1a740368071026200842f641318a4a02e422181e480e30d1c07c803f033a01c453c84a9131101b600d83b907320f8402a8a030262348c15c824b00da26aa098c0f9007e0674038816d131101c61028229079a006c0108191075e09640b190c508b60a2c1918286801b243c00d80b70b3a16f44168791001a015607c81150a2216da006c0b700aa003409f405580aa04c400680f900e104c600d803f181e008202ac00d007e03dc02a40b7921e006c07c80b7022a166c09885bc82e31a7409c416d896629f20b4c0f7007d056e1078ba882a3415c33741398d2e10bc12c93091561045600d802100c6144201fc0f9007e0e4409c403f8036008401f8139022a372407d8511041e05262548d10827f083c3908005026a01b468b4139807e039c4ce803f01ce045400d80211b921b7c288406d803601b2098c545105904562b0801b011a2962036c06d1b8d031e1d087fb1aed02de00d808d0c2900fe011803e814303e42548a70812f006c160821115bd00fe04b803f0a7d025e4e6803f812e02dc06380a10a220454502803f1961028600d813121fe0282098c01b140a2c8c1988cb0818f031c064411580361d4400680d307e22932064c00d08d9031e00d80c70143008405040c7812e167c05b801b21fe21fc06386d71c6a0cc41cc8b2a818f0a644f0409781f200340648169012e045425480c70399045607c84a91531025e4cc8a4d131e025c4c240c98036008428880c9022a0fcc59180971985045600d80210a22243c254827527ed032600d80210a2203241f989ff012e269a064c01b0042144448783c1003648fc48140c7803603e40b684a905ea4fda05bc0b717ba134c05bc5270cb2006c25482f3095212cc6ba40af803600b42888081143a05446ed817f0c82278204bc01b0a5a05d2038c0af14d501b63c8872480ab006c59f8bb51a764fb40ba400d803600340038020807f006c5c983311645008e046801b807e12a4011801a807f008c02a87f68047008c02a861f0eed008e011803f012e04e40c4853f026100fe01180971736415c0c44023827e04e40b48365012e0fcc03683a900aa1d14011803f016d008e09f813902d20d941d480550e8a008c01fc69707d60e3423b4023827e04e40b480c9018e025c1f983c1004601b42cf80550e8a045463c878f20b634c40eb8149143a0d941d48071058e4a3c01f413f827e025c178413f812e01545074139874a1d14983412f8c7e0d0204bc12f012e187a097c09700aa1dda04bc055012e107c3fb4097a0ae025a08ac05513e9032602a89b8818f015452040578692015a04bc097083e025c32c80c7012e4d541df40c7812e1d1406390ff222a1bdc02a851109522d3c0648d66818f03e453f80970752031c02a80d3022a2dec54f8721000a04bc0da8b5c825f12a42c58c83074206f412a938b017e1e3c6e283bb181504562eb8e5d0f3a1e4402a858b025e110a05bc5d7016e04e204bc0550b66)) (q (ReplayFast.packedGroup 6 0xe0c1c6803f01a2043c064813902fe052497180830262034c02990bb0e6a1d14180800c8293020c0d5804f029105fe54f80e701da152c2a3854d2726032409c838b0106057c0519375035610540a4cf83089a3a9a09cd393071603b40af809503521082087c0e701da152c01140d181da15342a38d9f038203b4068850f0936472c398872b0dc50346073810f27260e341c18a9f01da152c041854d01ee057c2d785290afa1314263849f01461ac4068807b0c1e187414381310046034c4ed81ad012a052409c410fa7260e0c9cd80ed0a9a151c2a580e70cea4a2c28a9293021e18ec14a8413035a1954082817e81db03b42d7827481db2a7c00680f7027e03b40c4807081db03b409f4189873a0c0c54f80e70106084c1da8189104a0ab427b81cb87b61fb43c8808d1b8e00920c4c303153e039c041821300460ed41ce83df0fda1e440ef84f701e7072c2c7825281db2a7c0738303023a03b4079807d031207d604180f7073a07d41dc8071011a0bfc01241f5873a061c0fa8231055a0ed45b742558b1e0bd20c4c083031220940df892504a90c0e07380968427057c327821286030f8c3f68791027e08a6737826083970e7473781cb045204ac129421382be03b405184c704262ee4216939b1142466c45085750cea106217ac39d1ff2147a16fd0db0e160b7a179caf715e60b4c56d42df8bf20b7c1b842d396060b4c62042f185de10fc76942ef85da115421e8ecc85db116422b84d485cf1d245b542e38ae215da16fc3ab09d105d60a0817485b72f1c69a8b4f0ba2359a16bcf3905ae3ac216ccc4502b90b5e0c18f18859f0b3c7ac86071e9d0b3e30586091f390b2e798848b1dc50b269b5801e8587434c8d442bf857e3062160d01309163bfa15fc34d18210af62ca93248577186c032420f988230dc1078c10851b0ebc348828c855f0e7424842a799fa04a45aa42a38b2a383214fd00f0d924032078c7b101e2350a13ac5950b89074e2d5914a831f14c41a7812906a1053e0a6814f174d05766f38da1030637fa057cf8b1d62063c78c40838106025c13a4083853e07c4006801b004604fc0648083016e02fc159829a810700b41a380af00e2020c16781d2815f0e7405780a111be1e743c887fb04c102be0ae82a30ade1d1405742a3855a0ed47408260853f00341a7829d811a0a660828297803e008a14ac6a127260dfc051838b245501ce071807309a10a4e36686c70da24102140c38521d50216226910c80030c5c37588590e2e000442f87bb010909ee0c092c6800f001c5a9401f800e007a10bc007042d09e60038bda84ef001c94e4275800e4a82082c0070209099e0038ca284c7001c87d4261800e35ba12fc0071479097600384b884b7001c25b4257800e341212ac0071489094e0038d628497001c5634235800e34e2118c0071b0508b60038bb08457001c62a4229800e339a110c007154108460038cee840b001c66d41f5800e33ea0f9c00714cd07c60038ad283d3001c63f41e5800e31aa0eec007180d076e0038bec83b3001c5bc41d5800e2cea0e8c007169507360038b28837f001c4da41b5800e2c020d9c0071851069e0038b20833f001c6574199800e36420c8c0071a9106260038a52830f001c6674185800e32420bfc007146105d61b983ff04423c3a0b8c0b1020e4b0a0b6c2030ce505a60ff83ab20f2096c91940ab9ede02ac775416380d210c20a8c00725fa1d144ab842526aa36440038ccd000e4e0400d41499fe23fb421c8fee827f001c5b140e590b6036e24a851280cf001c00f80db00ce2d746c786951b16037e3a483631ad5019e06d813f26360394033814901be34046698d251b2e0a9c0a881d50e8a10ac6c382671aed05466698d970fda1f042dd8d7681bf06f403380e52636054446285a101ca0e6c0b181f301be0ad4668416381ca4c6c6918ca51b3a21b43e085bb1a2105462d084990736326467e8cd5054e09543a4869f1b3a12742cc887106224c620a4c39b16d62cac5998b2316ce1d240f9413f81d2036c09f8bdf1726168415382550d2a2f743a4840a827f036c0a4839b0b461a540a881631b2e16a49b584110e8a04fc1fd41638b5210440b886bb1b0905466808c9905fa33f20a4cb6b16562bbc0a480e91645052634a8b6705ae1a1c5a7413fa0fa473206dc13f0292036c68080db165633d467e839d0b420bf40748c9881b7001c00f859501b64c846c780e717be0edc2d1880307f5036e003801f0b2a039c990839902c62f4c6c58b5d1af616943a4815105fa0d246638c3701b6346a0b1c007003e16540b1874900664384295816d01d21d242d0839902d205c45918b57169e4da415784bd0b1a100c4368875102a1dac26c84d705be43ba0b8c5a107320bf41318cc282db2f345778bc7177a04ac25e858f0806136440988691d0603a45c9416985fa32da0b1c5a1077236145ee85fb16cd05462c7847082933164003813f003e05240a88c9482b7001c8cb801e82a3039498d81511916324c631825d189d052664a8007003e16549908149171105463a48c92829316946438263162904fe0038695003d03e607c83751a9504e60038c2281af061c06b8453089a40aa09ac0071c7504c609880070ac904c60038a2513e20a9c500412d800e357208ac0071c5902be00380ae81f30ae41598c9281d7) (q (ReplayFast.packedGroup 6 0x5c403281ef0b524ccc9928411040e01cc9cb84310d5207d2103c0e3037e007c99285a90822438400883af00ca4ccc33981f5239610c42649109272e06bc1ad820e838f112c7b841ab9f323ddc36684891ae505be15f8d728167007c0df83af02e201940f780dd2666038c26881070022044c87091cb09de07d405980330c86081a059c0b3003e06fc1d7817100ca07bc08380e30022134408991cb03ea47fc2d4858308fe4384277816f035605042ad870305f601841a0820e8357007c1d7817100ca07bc2d49333037e038c26881070022044c8708583239613bc23f81f5081a497431f81ab00ea0502059c1bf003e4c940b881ef0b52038c268816f020e0044089865122a2472c059847f028207d431d811e82e305c40e341c9891e3dda0e3c2c90e52007c14e828303920bac342800904fe07bc9ad80dd037e0ebc15380e70e8a085c05c85a901c6452c013814101d20444329830507620f4c1a3835905e60b6c0e38c18854f04ac26881132396092e1ec824a853b007c0df817d05060ebc394829d2862134214ec1bf03de1ca4131828303920bac268801f26b61ca413f86910b5206fc1d782ed054e116c14e801f042e4d6c21482ef03ea01840ba42ef842e027c0ba42ed842e01641b681951d3604ac78784a301fd098e13184d085d71a14004869903de007c9ad80dd266606fc1d78033264a06ac9b580e30e52009ca1880670256128c69a41c98506007c9ad80dd266606fc1d781c905d64c949b5872901c6009ca1880671a950bae17584d0857f0afc67e42eb842e072400f93331ae60a0c0f7935b037e0ebc16487450e5250c467e8263057f08445b385911a960d3c7268d96854f0b441759239066e1c8214ec55b0b89098e26184fc8393007c0df933303de1a641418685001206ac6b9827f01724d6c1d7936b01ce1ca45b38171023a00242d480fb04ca03a426881130222194c2c191cb07a611f40e483d90256096c8a5880f028242bc16a830503fa0ca47a882631e9106ae01990e1035606a4109867309a250d40fa41ef803e16a41d7829d054e1a648a5841a839316440f781c885771b047fa42a7875e007c14e85a900ca452c83a429d90ce0aec20b42918016003c0738176851706fc2ca809683b70adc0ed425981920ea43a8928e84af0414046424b9d5211047ca418d831a32520bfc17f086a10fc81a422b857e29fa110c1391339086623c82570255082e16084891df907d623a81f38caa04aa0eec4030255076648084fc839b3e1421f8f8882934bd4988412da6b6007a095cd61025634ac0a48a35039a2ef42d2812d18ee0e6c0ec8d5f05fa03a465b412d9ac207345de85a5025634ac0968b45073a077465b82fd2666357a0eec14901d228d20e6c14901ce28d2095d35b025903b61c283831839001e00381f3044204ac1254007800e03b40e641499aa605240ecc695025906d636890428367105c6d7841482a302dc010c1f502a2008414c81b5003e008c0ec81dd1d0e1e3c77a81b283eb1094064406381ee018a0f4ca031499064e0c98a4c83ab164440a87911be6049c29884bd06f2121c3f04155861e1ae414884330cd2087c7798ee70c56086483388391e1245647728ac11dd9034e3859418809b013406981f0826b04d4102839d039904d61cc83a103a9034e02b80c8818700fc236405780ae0a5c07d81990186034c09a80f503d2149497a8144826b066414b80570186034c07d81e901860a5c0cc8697026a0a5c07d805723e1034e07d80d302aa478c97a81f5028b1a5c1d78259028907d607d91f102ab1a5c09ac2890482276a069c369026a0032061c057052e06649ab80c2818f01c415480b6818703ec04180c3075e1a5c06380ab220e0a2a063c0fb0106030c8f880fb0dfe14941009124818703ec06980c31dd5015e14b8199054e04fc14e8057020a03ec0fa4057853a09dc063810501f6165c8898057041608ac041815504c1031e07d87450106408413040578b2e0a748898261018e39bc07d87910fda015c07b8130854f003414ec3a92109082e10282b30455013614e80eb009a02820f4c0d31dd2030e10580c303d10a7600f80230036025c2d280c721b21e743c88261011a3bd409f4295818227aa137c3a925e1099e79086c91e45097e123867284af0bbc17682f11d95094e6cb93131a45090e04892de846300f41378c82842709449a3824883a3177c44641bf8b2a007a062c0430211030e061825f018a06fa061c0c3017e07420c3ca55030e28a2108ccfd024a0a9a0f2c12705e9069e20990bb1315062635e8f7a8207040c78641878e922962000c635000105fe81f844b2049057e895817c829312ac6af413994520d3450e4137826e067c1e18190826f0ee41da8186809b0134130410f817e02da076c1270421013602680d1805a0a5a026c29d009a04fc068939b01ee0a5c07d80d307421fec3c780c1037a49fc12b819f03ca371409b40d1a73601340068297007e04fc10b83a10ff61e4c3ea8751222a1bdc19c80c6809b00fc10b829705320f541a780f72736099c02681a7055a41ea026c0c1055e0ab4038403f81da152c2a6812d153e03dc07380ed0a96153401f9393071a0e0c2a3815f019204e406892bb021e04c40bf804d035e090c70e410f84021a5c892828a81a32a7c07b80e701da152c2a3854d2726) (ReplayFast.packedGroup 6 0x22c07d8227068204c408a8237075e1a5c4a4828680af003415c805681d706b40d48f0f03463cbc08680ef01f606042368233000a142412e885b068203aa119c557099a0d0c7c281ab1f1209147a6823323fe3e3a12ec0ef01f606b40418f8481df152c12e869501de09ac141425d8d2a0a320cfd1ed04b9031e0cf8299018e4c6c2d580f70a9639a41e580f0833f067c063931b01ee0a743aa8292853b172c0634299818e067c432931b01ee0a4e01f80f18e4217f400282ad01e1067e07d803f033e11b2146c62519620ac46a5419f833e031c98d8501050508ae07d86890455067e45580c6822b04540cc82b1033d031e07b80c700420a1603882ad0019031e07b80c685071c8400280f10572094a140c281056e0ae45f3428188ce305a13fc00504c7304438a8c40831b03ec2368721000a03c4159818c83933bbc0e48ef284bb216c1a0425b819206b48cb40af83de02bc7cb424b9f6204ec7cc423b808a06ca0fdc1fb21c108ae60b89d705622fd2112c3db0fda1e44114407f886601fa107c43304b9082621984088257114409541ff894a04aa0fec4b1025507de226812a83df112c09541cd88ae04aa0e4c4470255071e222812a837f110409541ab887e04aa0d3c43d0255066e21d812a832b10dc095417f886a04aa0b4c459025502be22a812a80cf019c057411386ce05a2042c469022500c60188084823f0a2c08f417ba662007a0bac2a3053105c6145887a81bf362c6a08b5d1b1e037c6454017802e0a9209dc449025504ce95d81f482473fcc3648ff082371ae40264113842e1544868407980f204aa088c0fb2249035e0fa849b0dc9034e31e80cb81b610c2062c0910112009a057d01d0d8e3fc2029c6cd0d8e407a027c7530159000e00180cb0b6a013a028c13b01a5013e0628053068e007c00180cb26a24d6c1d780af00a2013c14285ef07fd0316029801f0006032c9a8935b07fe000c00583af01d21afc0298347003e032c9a8935b26660824142828104560b0c8fa40af8006032c0628053068e007c9a8800b01764d6c0df81f507fe08240578281051a10a42f840c580a60d1c001801f01964d449ad832f07fd01568e580db09c6015203bcbb50e922f7a029c003019618cc00180cb00a601140844053803e0ebc00180cb26664d6c9a880c505120a040df8053012601dc1b9844f0e5205f2062c0cb018901de095867300ed02be1d780af009e0b7c0d340af8256002c007805303ea035c09d91cb01b6179a03bcf8308963e22039c4a30255019e36882ba802736140938b668007134400f807306f607bc2d4935b01ba4ccc0df90e126d604242958077015e1ca4033811d0026044c08881a90b06472c10b84970236000c1a3819b0f161e4408c812303921b043688f7a823311bc12f40038212039c07d826502323bac7c18f6f1f0a3e343638002823343840d4821701c6046409991c719c205be67e834f1a9504ce04f8c3e823303a487081a90232027c670812b026606540e48afd068104ce36881c68237007c039837b037e134403381132396042487081a926d602bc394869901c607bc9ad83af04ca20cc08d854f026604ac8e3889902f607340bf886b059e0b740ca81f7044a1eac31888550dd21be208dc0730212007c0df90e100ce06a410b811d26d601dc3a2852b01d2039c9ad93330282046c1a3823b03361e2c3c8812305b60bcc49d8c18824735cc5b3893b1a95046e039801f26d603a4073935b2666138461f811996f62ff41698c1880cf007c9b580af0e521a440398109037e438426880e901c6039c1bd81ef0b524d6c06e9333075e098c0338217023201642ad809f08ca048c8a1849f0afa47f408d833502dd048e00f81bf21c201cc084936b09a202bc03385a903de1ca413183af01ba4d6c07380e301d2046402c855b08ca027c10b837b02462be424f857d23fa0ccc357816f82de05d2091c01f037e4384039810926d613440578067266616a40f786990e52098c1d780dd26b6039c07180e9023201642ad846508de10cc10b86910e8a0dec168845b0c9a125c2c19109093e209c4a0800506820d1c16d82cb0246208c773848b1ec5048e1fc8eee82330dec1e9811906e20db488c941920f1046610b816f032a3bac7c18f0f091603fa033c01f26d61ca408481bf21c203a41bd935b075e4c9404d81a3035a019c091820e80cf06b40d1803323da472c072800502320d04078830700cd05be1ae89728247007c2d49333075e40a416691fd0e3e4bec2be828508b6127c1c68645269902be00f8073021206fc87081ef26660a2405780750167091433940af821211bc03ac03d1ae601d47bc86d11f7901d636481aa80e707bc00f85a9266606fc1d7817100ca1ce405980e9020e01cc21980332296092c0fa840d00ea18e48d591790d6e1c3c0ff877c80eb07d410b801f037e0ebc39c874500ca16a49ad933301f60994823827f1ae62d9c0b780750c7e048c16a825b101e42bc24481fd015e0be47aa41239e223e5475481231ec509fe0c486c70d9a3f120c4c1891ef1092e0df801f0066085c2d4914b21c20ebc39c874526b64ccc2148463092a126c6e5811f02de00d614980351ef101ce00f81bf21c2038c0088107075e05c403281ef00e6081c8e580db09c6156a103c24b025501ce00f81bf020e134407180b3075e)))) (q (q (ReplayFast.packedGroup 6 0x20c787804d008e0104055404d801a041407d801b010607c40528f0f002e4534797804d00b2013c2364059805a03ec17b8006809b03ec03c8fa8803700b435c801a801b04140064039823600b200dc01b009900360068039027e03ec09a8083044a09e400d8276809f0534050403780e6017452a401f857a007a011c6db015d007e00f80370046022c0384023803e008c027805901063dba038c02303fa066201bc52f00e2151c01b407182ca01c425f8e6103c61c6c0f381b1038a01f2038c071036d018e33983610032018a038c35f006f007c01b406d8ce248140974063809604bc335405986c2096a025c6730032422a01bc023000e00b2015c3b70bc2075a010c04b0211006e00d82590056007c0118021027e043c011819903b60a6a010c02b003e025c00d80230042085c052851d033200dc02c8ee902923c3202cc2b100c500de00f802300da04fa015c26f0037006c00f8023005a00dc064800d00b20acc15680b7005601c202cc01f00b2008c04b808d001a04fc1dc82af00db030413040599b9207c201bc0d101e203ec00383cf11610096298858f024e12f42d081bd029a0f1425a88eb058a23843ce879f0e261e4440a878d0ece1c1426c81970a1607543038037033608243ff86f8800f025c046805903e2009408d8059012e001c0948141273611b4298806c80b3003404b8023009e04d402c8083026e04fc1ed87ed0f2239bc079405981ee001e04b8135027e02f423680230106001c027800d04f2072a003c6b9009a04d409f800702820164787837301a6028413c82290f1e1e443f683db055a01c4743807b01ea0512069c205046a08b435d8190817b003409a813f004609e4041808d004a02840c78dc703e21e4402787da814b03ac09f4075820e126c3708074811302240f7817f2079022681981ab204501760fe81ff1ae5015e02b812b038e3e5201ec28d14520f9450240198c22183430786650cce176c0b6818d033235cc0ff8a55003204ec24481f702fe38847d3803d048e3b5476d85c101c6034a01ec199091205fc7d381dd007a47e43bc8d84807b38840fb813b1daa3b6c10185c101c90066333861100ba006412381948033199c308805d003208fc0ca4019831a19943338d7303fe184c00c86110c1a00f200cc01914a901760c686650cce35cc0ff8a55033205b430986110c1a183c052809b01220224123823f23f22b5405e87790a763e748fc8f970a02457c28a805d1e9e3d8c000800480bb404c7f690171fc23f4c7a185c104da0174249841d202902960c686650cce029456a819d031502960c086670cca183c308818d1d5206640c58779035e029487041af8cce06343328d7303fe2954084915f0cca06340cc86110cce062c6b981ff14aa038c0b681af01b617047d041af817a011c0ae419d857a06620cacea9037e3e520c2c6cd0d7a06120c6c66703fa183c0c6819512ba008a0cac01f031a183c4ae418d8cce07f414b866700e607f4520866700e606340ca800318ce0aac0748caa832b0ad40018c82831b199c30686110c1e165403290e107123de47b886bd03ee05fc7bd8ea51ee6124c8fc415382a61b3435e8fff03ee3afa0c2cfff02fe40120b6c66501a2183430787452421054e0a9817f037e3b1a0a9d02303ee3b3a0a8c09f24d904c60988ea903de3aba098c169026104ce1b18aee826307dc7cc41218e524be208ac263186d044e6f588e501a90446160848d041503fe22e92b7036610c2052c28b0282085c0e6811301fe045485d92cd0222029208ac1f71f2d044e0b481f71e4e43447924111891a3bc2086d2cd11b20422057c0af049503f607e8f99021705fc7d240fd83de06ac7ca40f181ce008a075c12504ad031e03780d2812b1b340da408b8ea24ee203dc1910566061202bceab032a3aa2027c04f0072066415b8150809f046c0278057007201c40648e910035015e06380a0809f0aa40a88039850a0034064805705720664159803920ca0a840a280b6807300e42aa804f050a003415c81990192171c02b404f80721554010807b0a3a046a01cc039009e008403d80390a3a013c08d407b83320adc05b404f8072013c2a5803906d20d7c03d810b04fd01ee07d846c80bf3b240bf8ed0807303ac04a807b0a96017c01c808b018e276c08680f102420442078c0fb0316276c0c686b502be449436d8201008e241c11e81ae811703ac04a807b0a96154402f803901160d9c07e885b049a03c44ed877323dd03f60f992bb049a03bc07e81c9233e1bc2077ceaf03563aaa075c07b0a96154402f803906c2022c03d803900be025407580c701de043607d91f113b503be3328361043e09240779333042903be02489da81d70d8407d80c701d603bc10f8405049103be07d8e3d13b503ae07d835304d2044c1119130814f1c8c84540958072017c03d854b051a0a0c1b0821f275e05b431d86390339022e127825110b604ca03dc02d01f6017c01c86b9010646941b0804c80bf032460c82b9287e4ccc61f403980be00e407d807b04564ccc4e9407b80be00e403d8695050101ee07d83af014d017e064803981f603bc01c808301d500e607d80830a0206b40d181a903023cbc7878057021a0c3c02c808b0e36145438c8f85005a017c03d81531f161e143c390af0f72461c7b082371e9a00e46fe408b812a) (ReplayFast.packedGroup 6 0x440437080351ae603a40b2848903ba3fa46609040806302440f7817f014a0274011803100e6122c0ee804f010e026c6c280530096041c7824053a3f24404372404f8122008c200809d009e062c037843101ae019a027c401012207d407f80910802008c0fa86d5025500c6048802303de07dc0bf8401013a013c018818b1d55013e0488023013a013c02981630f06019a029c1ef0215013e0488023013602740c5804b951a04aa018cebd01ae3b643698d72805f07dc7554001800200bc01a849b03ea0074086402f803a000435c8065005a18f400b8152800300c40178e21003a0004044803500d2440402580590d9e013a025c07b09250006018802f0d72007412f804b00ca00b433980b3047e3f1c31e93970136156c2808001200605fc7fe40018d8e014c8228fdf00023faa027d0090da60162017c02f0063007446c402f8d7200740178065005a18f40c2402f8d9200d400e802f00f21b3472c8ffb02fe124c800402f8d7200742ad8087013619cc01a910101f900760488111003a027c237802f01a60dcc1ff86cd024500be00e846f00620284048801d013e0514069837307fe361413d8b66803b00bc00e8c3f005e024408880d306e60ffc3668f6e805f0284048814102220074017804f0122085c05082111d39013e3668ea4805f00bc121804e805f024400e82170222028405c8f4b02ce00bc1088f0c805f181401780fb0312126c7b9805b00fe1dbc84c90af03f21a1c104805708d23dc20a1cf2d03063c3205cc143021202e4048801d042e0444050816d0d9a33f4069800316ce36140b7858f0742324c0e7826d05d1050e048801d042e04440508141028605440b6c6cd0421054636680031252324a0a1c01d02223d2c0a18cfd05c23c320a1c02f01f6062424d8f7300b601fc3b79099215e0fd4133892b08d23c7a00ec01d08d200c604786e6803b007435c8111012203ec172803102864d5c1ff8f828287034c1b9401d81a60424050809102a2011c00e814282a305ec084809102da01240a883ff1d4d05b60bd814502fa108c0b683fc82fb0424058806b003a009a0bdc09106e605b604792948223044404c8091028a059c16b82910222013e08480b1009d059e04880a10281051604882168223024407d809f08de11ac069800306e60ffc10690131fe6406c7ea86d1028a041c088412d801a45a2076c217014a027411740eb88d62362003c069008a001a057c0b701e5017e02f81f7037e409a038c09700e203ac0864071815e01c40bd80db8c7a00b2032c63900590076007801d009f000c06a4015800601e408480b101b6005495b84e509de076200ac0db0156029408480b1000601e406a8015001e003402680490862126c0a4885b0bb61794323831d01e2015409682910d36013c0b8803500ca03b412940db821202c40018079021a07d4037816701aa003c02480db013a10c442d85e70c8e0c748e5804f07260e3c1fb83450229036e2ad814901b5059e05880031201059624481ef2011036e03c80da800f46e4003415f9f7a06ac7d3414985b2085a065c0cb085a472c261855a81b3059c06c41219ff606ac7fb4023811e008c0aa80368047008c01b814901f9008e0118067006d008e011807b0d0a0024065c06f0195008e090802302be00b431e807082bf0484057415980f20102011c023024342ec04a812702410556006886682931b6c07fc067005901c603880fe828b083c32d8c74827f0a24118402988e600a209ec39d2881007e04b801e81ff3e5c0bf8fa2800f03fc003413ba136001a09bc23b000d04d60fd8006810b0214003412f8366001a095c15f000d04a69a98006824f0b8c003411b83a6001a087c275000d04164628006820715b400341018472001a019c033000d0196032800681eb3a6c00340f390ba001a078c695000d03ae73f800681cb256400340d397d2001a068d151000d033689480068193452400340bfa296001a05ec5a7000d02de2df80068157150c00340a58aa2001a050c54f000d02762a580068133152400340978b52001a04ac593000d02462aa8006811f1d3c003408d8b56001a045c753000d020e2e4800680fb1714003407b8b82001a03cc595000d007e003801f013a01e47d18411021a05fc7cb4079803e02740038411021a01c60d3813b1f29007e003809d011e026c03891f90c7a007c17186710cea03740ac4071800e0274208810d015d019e0018c0480bb0ffc1b9806680b3025414f40579ef21b247bb404f809e07dc0f78ed6809f40dc0b48ec8809b00340fa4041a1c2001a01cc17d000d00de02e8037148100b633980190cd500a602b8ead1f46066c7cb402181624fd200dc6e70dca042424d80d7043237b42a9919e800f001c14b4017945600360228020801702440104007805a001c28e8038800f005c0068105000e00b40f8801b01f602940268373001604f400e836d276a1ad498488fa802f00340828007005a07c400d80fb014a01341b9800b027a007400b836d027e46c49da86b52612033405b80bf02a9002e07d8f0d0202449476e4007801a0414026837303e2029402080070132040c74e4007805a03ec00384cd001a07c409f8105009a0dcc02080290016029403c8e9d0482091c87280451e163c5c7868edd1e2217fc14a92848083010402389da809b00340f880a501f6)) (q (ReplayFast.packedGroup 6 0x3450e800f042e22d4068846c801f03c4001800d143a0d241cc800507aa061c52c800f07a200f42cc80c2801f03c404b8003000a003450e83d5030e29649c9819303c100360788003000a29641dc83d5030e29046e4821703d626e2002c0f100060f540c38a59148229544e685a513720e741b1837705fa27d45028005141e0d244f08eb914390016078800314b229541ea89cd0b4a26e41ce82fd140a29040c3836313ea003475c8004801b03c400183d5139a29040c38a5513720d8c4fa8a5906ee002c523822102d62782005c00314b203c40018a55001627d43a48a4106c626e2005c0f1000629543a489b9073a0ebc1dc83d51482007c10b91d703d6229c3c88a0f068e001409c87ed058e30e4362803c8003025c000807c801302ac14740078002156a002c9e10007025c0648003000a02642138103026a049c005925501ba03a4049817322f5000e164800d01d20374084808b000601e404b810f0086085c00280bf001209cc06a800f0522014c0ae800702e20b5c3818055009a02d436680210d06018461f40078086001404b80bf0212000c139821701ba0354148815d001e01e43948011092a001c306804c8013000c04b8005003a1a14602872f0ee644fc33e8009002a005c3068463072d005e0218251049a0ca41b6401580861a0402e8c3e801b022c0018005013e30fc021821701ce2fc40068c18802302042c1400d800a004403c80f51ad600345e34011800a1ae4132807901ea0f54008800d01bd004635c83d500b204ca006c2b50736010c2d181bb00360534015400b801608640148611002200340664011802203d4002401180d608640148611000a004402180cf02ee44dc0668637022e47fc27c40118052001408d800d0c6d002e0939254800f000c7328170800b010c0388007000a002c01c807b01ba03140e180ca8017005400280710016031c03d8038801700140c5806f00e202ac0848043002209cc0a44005802e002c0168067000e00140118245020e04fa00bc00501fa008c0838023000e091401c86db000a04fa003c017020e001c339801700721b6c02180050031005e00b8023800a081a00bc071000e19cc00b8023008618f494b806f0936183406e84950dc601ec32880c7004e02ec10d80470291002e00280fc800f01c400a803900f6005c00280fd0a1e086c8e540058016001c03892b7001a04bc20b81d10009002e0788071256e04b40068155025e105c01a85db0bba1adc07b80e10862002a003c12d000e005600a8070800f03c403892b7025a011409b800704a600c4005402380e2010c05e80af009d006e3a280f301e2085c011874500f2000c02b81750dee006c1a38745015a016406f803b07ae00bc5b38d97004a3612017c74905ce00bc6c3405780460d1c03c82170e8a02b402b8d3b1a82353400d8059004a2cfa02bc3470e8a02b40b7834f0e923402011c745004500ee6a68b3f1a7631b41d190911be500be0f681b8801700dc07e8017001600042ad821709da219c0af805716ce00bc01d8cfd024a3c5c0d58f12807713b42758359034100be0bc803b005d015e366805680b301dc5ee4031811a00c2009c01315a9014e0a18ea4802f000400b40438002016c038401f812e043c000c181014a02440218091000203c4029400182b2024402c8001003d016e03c8032807301e401c405981e200da029c20701b604c2021c08501d603b40214041812a0294020404f8ab601c2010c0f1000646f403c8639005a0084027805302b6024404c80a1003a085c0b8811f02760bec1ac8703016e042405880d50226003c0ae90aa80a718e487885dd01d21ada027c0d30232091c00f90c702e20dca010c639005a01e407a8639005a000c8de804f02e2047c09d870b218e19fc04f8159075a000c03c80b7021217d4010404f800646f431c802d003a056a025c0a1008101261db86fc808703bc0df81691f4900ee0a78d1902962f42018c3cf01b20782017cf3303563cda011c0790251005e2ad80f3011e028400b80368037023404140198152010c09f40178142005c00c800d22d2041c00a4019802e041c05080ab0032062c10340198142005200bc0a1014a02a40068109008603cc011813e8003024404e80010032005c04d855d022a001200bc091013a005c00cc0a50122043400d8087013a024400c802f220200c4029402f812203f200cc01b005e02740488019020e00ec09080890d9a35cc2468f0303563c0201dc091013a006c03a801980ce058c07e40018076000400c80910092068c04d806d00f2023c3ae40498122027400bc18b014a005c017819480330004048803b0ce6018c00c809b02c2055c10981090092161201dc0a501220434000809d0122006c0d1819f01f9006e0488014800302440d681a50036000403180148003006c04881ad000219cc00a4001812206b41b3801500360294048810d035a02740c580a7005a017c033800104a5006e0528091021a06b4017809d0036062c0ca401b83ea006c24d803180461b82017c091013a0294018804b03de05fc7d2804f012205fc018809d014a012c01781a31e6606b40d4818100b2183c7898fab00763e1202cc091035a026c0d18671240a01b431f8d1100b20c6418a8fe680b30c847f1404f812202740528031009605fc2448fa6809707bc0c5885b01c6) (q (ReplayFast.packedGroup 3 0x11b46b380091aed001e0788003000e012c01b400781ee003c00a8007007e085c005801300210056002800f01ee00cc10b800b09560042009c4ab000900460028d671a6a32ec2c781e4800f025c003400f800a03c45a7800d89562d9a005c0f1000a36140098b671a9609546684007800e01f2002c0970202000c51480030016291c0028041042d00160788003000a002c523800d141e26e492181c107aa061c5208a5506c627d40078a1d079e2774163857304fa0144051400f81e2000c0058a47001a283c4dc8a410b221c2c1ea818714b20d342828e4d0fd6047443480e503d10036078800314b20f540c3800b148e) (ReplayFast.packedGroup 2 0x20a01e404b810101e20014001800d01e200140038001042e000c00484ab1a9500260788005018216440ef8e6f0f221fb40048bdd00920872004c0f1000a14141388d03027a0d1c0b78cd11a46051c07c400381e200140018001042e001c6b98b4f178e34d468187eb0fda416c3c88d1d23ae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34554 : (runProg 6 (evenMask 217) (s34554,get4 s34554 0) p34554).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h71 h78 h80 h88 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s34554 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R Z7654 u88 88),(R u1 Z3 1)⟩,⟨Z921,Z4821,Z921,Z921⟩,⟨Z1712,(R Z5342 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2527 49),(R (R Z6235 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4016 u102 102),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1139,Z4953,Z1139,Z1139⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5477 u102 102),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2720 113),Z6590,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u40 Z369 40),Z4331,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨Z1353,(R (R Z5083 u20 20) u78 78),Z1353,Z1353⟩,⟨Z2189,(R (R (R Z5651 u60 60) u124 124) u127 127),Z2189,Z2189⟩,⟨(R u126 Z2978 126),Z6992,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z565,(R (R (R Z4726 u60 60) u124 124) u127 127),Z565,Z565⟩,⟨(R u29 Z1483 29),Z5211,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2326 109),(R (R Z5844 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3418,(R (R (R Z7433 u16 16) u80 80) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7734,(R u65 Z30 65)⟩,⟨Z969,Z4849,Z969,Z969⟩,⟨(R Z1787 u39 39),(R Z5376 u20 20),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2574,(R (R Z6330 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z187,Z4106,Z187,Z187⟩,⟨(R u71 Z1190 71),Z4986,(R u71 Z1190 71),(R u71 Z1190 71)⟩,⟨(R u40 Z2041 40),(R Z5523 u102 102),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2802,Z6770,Z2802,Z2802⟩⟩,⟨⟨Z466,Z4406,Z466,Z466⟩,⟨Z1380,(R Z5110 u78 78),Z1380,Z1380⟩,⟨Z2237,(R Z5701 u127 127),Z2237,Z2237⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7232 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z599,(R Z4751 u78 78),Z599,Z599⟩,⟨(R u29 Z1506 29),Z5248,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2394 45),(R (R Z5970 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3464,(R (R Z7452 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,Z7833,(R u65 Z63 65)⟩,⟨Z1029,(R (R (R Z4873 u60 60) u102 102) u124 124),Z1029,Z1029⟩,⟨(R u40 Z1825 40),(R (R (R (R Z5416 u20 20) u60 60) u124 124) u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2612 113),(R Z6402 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,(R (R (R Z4180 u60 60) u78 78) u124 124),Z262,Z262⟩,⟨Z1254,(R Z5025 u102 102),Z1254,Z1254⟩,⟨(R u109 Z2115 109),Z5568,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u40 Z2846 40),Z6839,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4520 u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1410,(R (R Z5147 u78 78) u127 127),Z1410,Z1410⟩,⟨(R Z2268 u60 60),(R (R Z5740 u60 60) u124 124),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3235,Z7323,Z3235,Z3235⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4770,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5278 u102 102),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2473,(R (R Z6041 u16 16) u80 80),Z2473,Z2473⟩,⟨Z3528,(R (R Z7477 u16 16) u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R Z4911 u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1848,Z5447,Z1848,Z1848⟩,⟨Z2664,Z6494,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z332 71),(R Z4256 u20 20),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1327,(R Z5062 u78 78),Z1327,Z1327⟩,⟨Z2164,(R Z5608 u102 102),Z2164,Z2164⟩,⟨(R (R Z2889 u88 88) u104 104),Z6916,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z546,(R Z4606 u102 102),Z546,Z546⟩,⟨Z1447,(R Z5183 u78 78),Z1447,Z1447⟩,⟨(R u45 Z2298 45),(R (R (R Z5787 u60 60) u124 124) u127 127),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3326,(R (R Z7412 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4796 u20 20) u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1630 u16 16),(R Z5313 u20 20),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u113 Z2509 113),Z6094,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3591,Z7578,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R Z7673 u88 88),(R u1 Z18 1)⟩,⟨Z926,Z4827,Z926,Z926⟩,⟨Z1735,(R (R (R Z5349 u20 20) u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2531 49),Z6258,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,Z4036,Z173,Z173⟩,⟨(R Z1144 u88 88),(R Z4957 u102 102),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z1936 40),(R Z5493 u127 127),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R Z2755 u62 62),Z6638,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4350,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1357,(R Z5090 u78 78),Z1357,Z1357⟩,⟨Z2209,(R Z5662 u127 127),Z2209,Z2209⟩,⟨(R u126 Z2990 126),(R (R Z7173 u16 16) u80 80),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z573,(R Z4735 u20 20),Z573,Z573⟩,⟨(R u93 Z1487 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2331 45),(R (R Z5854 u60 60) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3432,(R (R Z7438 u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3756,Z7740,Z35⟩,⟨Z980,(R (R Z4856 u60 60) u124 124),Z980,Z980⟩,⟨(R u103 Z1797 103),(R (R Z5385 u20 20) u102 102),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2578 49),Z6350,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z191,(R Z4120 u127 127),Z191,Z191⟩,⟨Z1204,Z4996,Z1204,Z1204⟩,⟨(R u40 Z2045 40),Z5532,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨(R Z2811 u39 39),(R (R Z6783 u16 16) u80 80),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z475,Z4426,Z475,Z475⟩,⟨Z1391,(R Z5122 u78 78),Z1391,Z1391⟩,⟨Z2241,Z5710,Z2241,Z2241⟩,⟨(R u126 Z3195 126),Z7273,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z606,(R Z4755 u78 78),Z606,Z606⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5255 u60 60) u124 124),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5986,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3491,(R (R Z7457 u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1036 u88 88),(R Z4888 u127 127),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u40 Z1829 40),Z5425,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2616 113),Z6426,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,(R Z4192 u20 20),Z276,Z276⟩,⟨(R u93 Z1286 93),(R (R Z5039 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2128 109),(R Z5576 u127 127),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2852 40),Z6846,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨Z512,Z4540,Z512,Z512⟩,⟨Z1414,(R (R Z5159 u78 78) u102 102),Z1414,Z1414⟩,⟨Z2273,(R Z5746 u127 127),Z2273,Z2273⟩,⟨Z3273,(R (R Z7398 u16 16) u80 80),Z3273,Z3273⟩⟩,⟨⟨(R Z693 u16 16),(R Z4775 u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5284 u102 102) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6050,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3540,(R (R Z7484 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3880,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1098,(R Z4917 u78 78),Z1098,Z1098⟩,⟨Z1858,Z5457,Z1858,Z1858⟩,⟨Z2673,Z6530,Z2673,Z2673⟩⟩,⟨⟨(R u103 (R u71 Z336 71) 103),(R (R Z4278 u20 20) u102 102),(R u103 (R u71 Z336 71) 103),(R u103 (R u71 Z336 71) 103)⟩,⟨Z1333,(R Z5067 u78 78),Z1333,Z1333⟩,⟨Z2173,(R Z5621 u102 102),Z2173,Z2173⟩,⟨Z2893,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2893,Z2893⟩⟩,⟨⟨Z551,(R (R Z4618 u102 102) u127 127),Z551,Z551⟩,⟨Z1456,(R (R Z5189 u78 78) u127 127),Z1456,Z1456⟩,⟨(R u45 Z2305 45),(R (R Z5801 u102 102) u127 127),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3337,(R (R Z7419 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4802,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5318 u20 20) u102 102),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6178,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3613,Z7618,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,Z7690,(R u65 Z22 65)⟩,⟨Z932,(R Z4837 u127 127),Z932,Z932⟩,⟨Z1754,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1754,Z1754⟩,⟨(R u113 Z2551 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z179,(R Z4046 u127 127),Z179,Z179⟩,⟨Z1148,(R (R Z4963 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1949,(R Z5502 u127 127),Z1949,Z1949⟩,⟨(R u126 Z2769 126),Z6662,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4366 u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1362,(R Z5096 u78 78),Z1362,Z1362⟩,⟨Z2219,(R (R (R Z5677 u60 60) u102 102) u124 124),Z2219,Z2219⟩,⟨Z2999,(R (R Z7192 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z580,Z4739,Z580,Z580⟩,⟨(R u93 Z1493 93),Z5231,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),(R (R Z5863 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z7442 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7753,(R u1 Z39 1)⟩,⟨Z986,Z4863,Z986,Z986⟩,⟨Z1815,(R Z5397 u20 20),Z1815,Z1815⟩,⟨(R u49 Z2588 49),Z6366,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4136 u78 78),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1211,Z5007,Z1211,Z1211⟩,⟨(R u40 Z2049 40),(R (R Z5539 u60 60) u124 124),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u103 Z2819 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z489,(R (R Z4458 u60 60) u124 124),Z489,Z489⟩,⟨Z1395,(R Z5133 u78 78),Z1395,Z1395⟩,⟨Z2246,(R Z5720 u102 102),Z2246,Z2246⟩,⟨(R u126 Z3201 126),(R (R Z7297 u16 16) u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4759 u78 78) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1553,Z5263,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6006,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3498,(R (R Z7468 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1041 u88 88),(R (R Z4895 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1833,Z5433,Z1833,Z1833⟩,⟨(R Z2649 u60 60),Z6442,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4220 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1299 93),(R Z5046 u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2150,(R (R Z5581 u60 60) u124 124),Z2150,Z2150⟩,⟨(R u40 Z2859 40),Z6854,(R u40 Z2859 40),(R u40 Z2859 40)⟩⟩,⟨⟨Z531,(R Z4552 u127 127),Z531,Z531⟩,⟨(R (R Z1437 u20 20) u60 60),(R (R (R Z5164 u78 78) u102 102) u127 127),(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2281,(R Z5757 u102 102),Z2281,Z2281⟩,⟨(R u126 Z3305 126),(R (R Z7402 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z724,(R Z4784 u20 20),Z724,Z724⟩,⟨(R u93 Z1593 93),Z5299,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2491 49),Z6062,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,(R (R Z7488 u16 16) u80 80),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3884,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z4928 u102 102),Z1114,Z1114⟩,⟨(R Z1865 u104 104),(R Z5464 u102 102),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2678 u124 124),Z6550,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u71 Z343 71),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1342,(R (R Z5072 u78 78) u127 127),Z1342,Z1342⟩,⟨Z2180,(R (R Z5635 u60 60) u124 124),Z2180,Z2180⟩,⟨(R u113 Z2928 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,(R (R Z4684 u60 60) u124 124),Z557,Z557⟩,⟨(R Z1464 u124 124),(R Z5196 u20 20),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z5810 u102 102) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3353,(R (R (R Z7424 u16 16) u80 80) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4808,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R (R Z5324 u20 20) u60 60) u124 124),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2517 113),Z6194,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3618,(R Z7637 u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3715,Z7703,(R u65 Z26 65)⟩,⟨(R Z958 u20 20),Z4842,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1762,(R (R (R Z5370 u20 20) u60 60) u124 124),Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z4066,Z183,Z183⟩,⟨Z1170,(R Z4970 u102 102),Z1170,Z1170⟩,⟨(R u103 (R u71 Z2021 71) 103),(R (R Z5518 u60 60) u124 124),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z2778 126),Z6698,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z452 65),Z4384,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5104 u78 78),Z1370,Z1370⟩,⟨Z2225,Z5694,Z2225,Z2225⟩,⟨Z3041,(R (R Z7197 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨(R Z588 u16 16),Z4744,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z5243,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2382,(R Z5907 u88 88),Z2382,Z2382⟩,⟨Z3458,(R (R Z7447 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,Z7776,(R u1 Z43 1)⟩,⟨Z1019,(R Z4869 u102 102),Z1019,Z1019⟩,⟨Z1821,(R Z5408 u20 20),Z1821,Z1821⟩,⟨(R u113 Z2602 113),Z6386,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z247,(R Z4164 u78 78),Z247,Z247⟩,⟨Z1221,(R (R Z5018 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u40 Z2056 40),(R Z5555 u102 102),(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2840,Z6809,Z2840,Z2840⟩⟩,⟨⟨Z501,Z4494,Z501,Z501⟩,⟨Z1406,(R Z5141 u78 78),Z1406,Z1406⟩,⟨Z2255,Z5733,Z2255,Z2255⟩,⟨(R u126 (R Z3208 u125 125) 126),(R (R Z7302 u16 16) u80 80),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z617 u80 80),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5268 u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u40 Z2449 40),Z6022,(R u40 Z2449 40),(R u40 Z2449 40)⟩,⟨Z3505,(R (R Z7472 u16 16) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3850,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4902 u60 60) u124 124) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1837 40),(R (R Z5440 u60 60) u124 124),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2653 u20 20) u60 60),(R Z6470 u88 88),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4244 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1310,(R (R (R Z5055 u60 60) u124 124) u127 127),Z1310,Z1310⟩,⟨Z2158,(R Z5599 u102 102),Z2158,Z2158⟩,⟨Z2871,Z6873,Z2871,Z2871⟩⟩,⟨⟨Z542,(R (R Z4578 u60 60) u124 124),Z542,Z542⟩,⟨Z1441,(R (R Z5177 u78 78) u127 127),Z1441,Z1441⟩,⟨(R Z2291 u124 124),(R (R Z5771 u60 60) u124 124),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3317,(R (R Z7408 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R Z4789 u20 20),(R (R Z748 u7 7) u16 16),(R (R Z748 u7 7) u16 16)⟩,⟨Z1624,(R (R Z5304 u60 60) u124 124),Z1624,Z1624⟩,⟨(R u49 Z2505 49),Z6078,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3575,Z7525,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3990,Z159,Z159⟩,⟨Z1120,(R (R Z4943 u20 20) u102 102),Z1120,Z1120⟩,⟨(R Z1869 u104 104),(R Z5472 u127 127),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u49 Z2693 49),Z6566,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u71 Z347 71),Z4316,(R u71 Z347 71),(R u71 Z347 71)⟩,⟨Z1348,(R (R Z5078 u20 20) u78 78),Z1348,Z1348⟩,⟨Z2185,(R (R Z5644 u60 60) u124 124),Z2185,Z2185⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z6944 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z561,(R (R Z4710 u60 60) u124 124),Z561,Z561⟩,⟨(R u29 Z1472 29),(R Z5203 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2319 109),Z5839,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z906 u20 20),Z4815,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5335 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2523 49),Z6210,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z7645 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,(R Z7655 u88 88),(R u1 Z8 1)⟩,⟨Z922,Z4822,Z922,Z922⟩,⟨Z1723,(R (R Z5343 u20 20) u102 102),Z1723,Z1723⟩,⟨(R u49 Z2528 49),Z6238,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z166 u20 20),Z4024,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,Z4954,Z1140,Z1140⟩,⟨(R u40 Z1925 40),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2731 u125 125),Z6594,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u40 Z372 40),Z4332,(R u40 Z372 40),(R u40 Z372 40)⟩,⟨Z1354,(R (R (R (R Z5085 u20 20) u60 60) u78 78) u124 124),Z1354,Z1354⟩,⟨Z2197,(R Z5654 u102 102),Z2197,Z2197⟩,⟨(R u126 Z2979 126),Z6995,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z567,(R (R (R Z4728 u60 60) u124 124) u127 127),Z567,Z567⟩,⟨(R u93 Z1484 93),Z5212,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5846 u127 127),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3422,(R (R Z7434 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7736,(R u65 Z31 65)⟩,⟨Z970,(R Z4850 u102 102),Z970,Z970⟩,⟨(R Z1788 u39 39),(R Z5377 u20 20),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2575,(R (R Z6334 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z188,(R (R Z4110 u60 60) u124 124),Z188,Z188⟩,⟨(R u71 Z1193 71),(R (R Z4988 u60 60) u124 124),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u40 Z2042 40),Z5527,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2805,(R (R Z6780 u16 16) u80 80),Z2805,Z2805⟩⟩,⟨⟨Z470,Z4408,Z470,Z470⟩,⟨Z1381,(R (R (R Z5112 u60 60) u78 78) u124 124),Z1381,Z1381⟩,⟨Z2238,(R (R Z5702 u60 60) u124 124),Z2238,Z2238⟩,⟨(R Z3049 u124 124),(R Z7233 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z600,(R (R Z4752 u20 20) u78 78),Z600,Z600⟩,⟨(R u29 Z1508 29),Z5251,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),Z5974,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3465,(R (R Z7454 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,Z7836,(R u65 Z64 65)⟩,⟨Z1030,(R (R Z4875 u102 102) u127 127),Z1030,Z1030⟩,⟨Z1826,Z5419,Z1826,Z1826⟩,⟨(R u113 Z2613 113),Z6410,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,(R (R Z4186 u78 78) u127 127),Z263,Z263⟩,⟨(R u29 Z1255 29),(R (R (R Z5026 u60 60) u102 102) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2116 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,Z6841,Z2847,Z2847⟩⟩,⟨⟨Z509,Z4534,Z509,Z509⟩,⟨Z1411,(R (R Z5148 u78 78) u102 102),Z1411,Z1411⟩,⟨Z2269,(R Z5742 u127 127),Z2269,Z2269⟩,⟨Z3237,Z7343,Z3237,Z3237⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4772,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),(R Z5280 u102 102),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2482 u104 104),(R (R Z6042 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3531,(R (R Z7478 u16 16) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1091,(R (R Z4912 u78 78) u102 102),Z1091,Z1091⟩,⟨Z1852,(R (R Z5451 u60 60) u124 124),Z1852,Z1852⟩,⟨Z2666,Z6498,Z2666,Z2666⟩⟩,⟨⟨(R u103 (R u71 Z333 71) 103),(R Z4258 u20 20),(R u103 (R u71 Z333 71) 103),(R u103 (R u71 Z333 71) 103)⟩,⟨Z1329,(R Z5063 u78 78),Z1329,Z1329⟩,⟨Z2165,(R (R Z5614 u60 60) u124 124),Z2165,Z2165⟩,⟨(R (R Z2890 u88 88) u104 104),(R (R Z6917 u16 16) u80 80),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z547,(R Z4608 u102 102),Z547,Z547⟩,⟨Z1450,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1450,Z1450⟩,⟨(R u45 Z2299 45),(R Z5797 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3327,(R (R Z7413 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4798 u20 20) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1631 u16 16),(R Z5314 u20 20),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u113 Z2510 113),Z6098,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3594,Z7579,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R Z7674 u88 88),(R u65 Z19 65)⟩,⟨Z927,Z4828,Z927,Z927⟩,⟨Z1736,(R (R Z5354 u20 20) u102 102),Z1736,Z1736⟩,⟨(R u49 Z2532 49),Z6278,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z175,(R (R Z4038 u60 60) u124 124),Z175,Z175⟩,⟨(R Z1145 u88 88),Z4960,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z1937 40),(R (R Z5496 u60 60) u124 124),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z2756 u62 62),Z6650,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z406,Z4354,Z406,Z406⟩,⟨Z1358,(R Z5091 u78 78),Z1358,Z1358⟩,⟨Z2211,Z5666,Z2211,Z2211⟩,⟨(R u126 Z2991 126),(R (R Z7188 u16 16) u80 80),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z574,Z4736,Z574,Z574⟩,⟨(R u93 Z1489 93),Z5224,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2333 45),(R (R Z5857 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3433,(R (R Z7439 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3758,Z7748,(R u1 Z36 1)⟩,⟨Z983,(R Z4858 u127 127),Z983,Z983⟩,⟨(R u103 Z1798 103),(R (R Z5386 u20 20) u102 102),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2579 49),(R Z6354 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z192,(R (R Z4126 u20 20) u78 78),Z192,Z192⟩,⟨Z1205,(R (R Z4999 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u40 Z2046 40),(R Z5533 u102 102),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨(R Z2812 u39 39),(R (R Z6784 u16 16) u80 80),(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z478,Z4428,Z478,Z478⟩,⟨Z1392,(R (R (R Z5124 u60 60) u78 78) u124 124),Z1392,Z1392⟩,⟨Z2242,(R (R Z5714 u60 60) u124 124),Z2242,Z2242⟩,⟨(R u126 Z3196 126),(R (R Z7293 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z607,(R Z4756 u78 78),Z607,Z607⟩,⟨(R u93 Z1531 93),(R Z5257 u127 127),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2412 109),Z5990,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3493,(R (R Z7458 u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3820,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1037 u88 88),Z4890,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u40 Z1830 40),Z5426,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2617 113),Z6430,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z4194,Z285,Z285⟩,⟨(R u93 Z1287 93),(R Z5041 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2133,Z5577,Z2133,Z2133⟩,⟨Z2853,Z6849,Z2853,Z2853⟩⟩,⟨⟨Z518,(R (R Z4542 u60 60) u124 124),Z518,Z518⟩,⟨Z1416,(R (R Z5160 u78 78) u102 102),Z1416,Z1416⟩,⟨Z2275,(R (R Z5747 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3274,(R (R (R Z7399 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z694 u16 16),Z4780,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1582 93),Z5293,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6054 u88 88),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3542,(R (R Z7485 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3881,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1107,(R (R (R Z4918 u60 60) u78 78) u124 124),Z1107,Z1107⟩,⟨Z1859,Z5459,Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6534,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u71 Z340 71),(R (R Z4280 u20 20) u102 102),(R u71 Z340 71),(R u71 Z340 71)⟩,⟨Z1335,(R Z5068 u78 78),Z1335,Z1335⟩,⟨Z2176,(R (R (R Z5622 u60 60) u102 102) u124 124),Z2176,Z2176⟩,⟨(R u49 Z2895 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R (R Z4620 u102 102) u127 127),Z554,Z554⟩,⟨(R Z1461 u124 124),(R (R (R (R Z5191 u60 60) u78 78) u124 124) u127 127),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2306 45),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3339,(R (R Z7421 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4803,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1654 u88 88),(R Z5321 u20 20),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),Z6182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3614,Z7623,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,Z7692,(R u65 Z23 65)⟩,⟨Z933,Z4838,Z933,Z933⟩,⟨(R Z1759 u102 102),(R (R Z5364 u20 20) u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2552 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z180,(R Z4047 u127 127),Z180,Z180⟩,⟨Z1152,(R Z4965 u127 127),Z1152,Z1152⟩,⟨(R u103 Z2015 103),(R (R Z5503 u60 60) u124 124),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u126 Z2771 126),Z6674,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4370,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1364,(R Z5097 u78 78),Z1364,Z1364⟩,⟨Z2220,(R (R Z5679 u102 102) u127 127),Z2220,Z2220⟩,⟨Z3011,(R (R Z7193 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z581,Z4740,Z581,Z581⟩,⟨(R u93 Z1494 93),(R (R Z5232 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),(R Z5865 u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3454,(R (R Z7443 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,Z7754,(R u1 Z40 1)⟩,⟨Z988,Z4864,Z988,Z988⟩,⟨Z1818,(R (R (R Z5400 u20 20) u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2589 49),Z6374,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4146 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1215,Z5008,Z1215,Z1215⟩,⟨(R u40 Z2050 40),(R Z5541 u127 127),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2820,(R (R Z6789 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z495,(R (R Z4460 u60 60) u124 124),Z495,Z495⟩,⟨Z1396,(R (R (R Z5135 u60 60) u78 78) u124 124),Z1396,Z1396⟩,⟨Z2247,(R Z5721 u102 102),Z2247,Z2247⟩,⟨(R u126 (R Z3205 u125 125) 126),(R (R Z7298 u16 16) u80 80),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4761 u78 78),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1554 29),Z5264,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3500,(R (R Z7469 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z87,Z3830,Z87,Z87⟩,⟨Z1042,(R Z4897 u127 127),Z1042,Z1042⟩,⟨Z1834,(R Z5434 u102 102),Z1834,Z1834⟩,⟨(R (R Z2650 u20 20) u60 60),Z6446,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4238,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1304,(R (R Z5048 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2151,(R (R (R Z5585 u60 60) u124 124) u127 127),Z2151,Z2151⟩,⟨(R u40 Z2860 40),Z6863,(R u40 Z2860 40),(R u40 Z2860 40)⟩⟩,⟨⟨Z536,(R Z4553 u102 102),Z536,Z536⟩,⟨(R (R Z1438 u20 20) u60 60),(R Z5173 u78 78),(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨Z2283,(R (R (R Z5758 u60 60) u102 102) u124 124),Z2283,Z2283⟩,⟨(R u126 Z3306 126),(R (R Z7404 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),(R Z4785 u20 20),(R (R Z745 u7 7) u16 16),(R (R Z745 u7 7) u16 16)⟩,⟨(R Z1604 u127 127),(R (R Z5300 u60 60) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2492 49),Z6066,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3564,Z7512,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1116,(R (R Z4934 u60 60) u124 124),Z1116,Z1116⟩,⟨(R Z1866 u104 104),Z5466,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2679 u124 124),Z6554,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u103 (R u71 Z344 71) 103),(R (R (R Z4304 u20 20) u60 60) u124 124),(R u103 (R u71 Z344 71) 103),(R u103 (R u71 Z344 71) 103)⟩,⟨Z1343,(R (R Z5074 u20 20) u78 78),Z1343,Z1343⟩,⟨Z2182,Z5639,Z2182,Z2182⟩,⟨(R u113 Z2934 113),(R (R Z6940 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,(R Z4692 u127 127),Z558,Z558⟩,⟨(R Z1465 u124 124),(R Z5197 u20 20),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2315 109),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3355,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3355,Z3355⟩⟩,⟨⟨Z883,Z4809,Z883,Z883⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5326 u20 20) u127 127),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2518 113),Z6198,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3619,(R Z7638 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,Z7718,(R u65 Z27 65)⟩,⟨(R Z959 u20 20),Z4845,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1763 u102 102),(R (R Z5372 u20 20) u127 127),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2556 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z4078,Z184,Z184⟩,⟨(R Z1172 u7 7),Z4973,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5520 u127 127),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R Z2783 u102 102),(R (R Z6716 u16 16) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z455,(R Z4386 u102 102),Z455,Z455⟩,⟨Z1374,(R (R Z5106 u78 78) u102 102),Z1374,Z1374⟩,⟨Z2230,(R (R Z5695 u60 60) u124 124),Z2230,Z2230⟩,⟨Z3045,(R (R Z7200 u16 16) u80 80),Z3045,Z3045⟩⟩,⟨⟨(R Z591 u16 16),Z4747,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1502 29),(R (R Z5244 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2383 45),Z5954,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3460,(R (R Z7448 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,Z7781,(R u1 Z44 1)⟩,⟨Z1023,(R Z4870 u102 102),Z1023,Z1023⟩,⟨Z1822,(R (R (R Z5409 u20 20) u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2603 113),Z6390,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z255,(R Z4170 u78 78),Z255,Z255⟩,⟨(R Z1224 u20 20),(R Z5022 u102 102),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2083,(R (R (R Z5556 u60 60) u102 102) u124 124),Z2083,Z2083⟩,⟨Z2841,(R Z6822 u88 88),Z2841,Z2841⟩⟩,⟨⟨Z505,(R (R Z4502 u60 60) u124 124),Z505,Z505⟩,⟨Z1407,(R Z5143 u78 78),Z1407,Z1407⟩,⟨Z2257,(R (R Z5735 u60 60) u124 124),Z2257,Z2257⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7304 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨Z618,(R (R Z4767 u78 78) u127 127),Z618,Z618⟩,⟨(R u29 Z1564 29),Z5271,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u40 Z2452 40),Z6026,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3506,(R (R Z7473 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1076 93),(R (R Z4905 u20 20) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1838,(R Z5442 u127 127),Z1838,Z1838⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z6474 u88 88),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4250 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1321,(R (R Z5057 u20 20) u78 78),Z1321,Z1321⟩,⟨Z2159,Z5603,Z2159,Z2159⟩,⟨Z2877,Z6877,Z2877,Z2877⟩⟩,⟨⟨Z543,(R (R Z4580 u60 60) u124 124),Z543,Z543⟩,⟨Z1442,(R Z5179 u78 78),Z1442,Z1442⟩,⟨(R Z2292 u124 124),(R (R Z5776 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3318,(R (R Z7409 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R (R Z4790 u20 20) u102 102),(R (R Z749 u7 7) u16 16),(R (R Z749 u7 7) u16 16)⟩,⟨(R Z1627 u16 16),(R Z5306 u127 127),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2506 113),Z6082,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3581,Z7533,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3992,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1127,(R Z4946 u20 20),Z1127,Z1127⟩,⟨(R Z1870 u104 104),(R Z5474 u102 102),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2708 113),Z6578,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z353,Z4318,Z353,Z353⟩,⟨Z1349,(R (R (R Z5079 u20 20) u78 78) u102 102),Z1349,Z1349⟩,⟨Z2186,(R Z5646 u127 127),Z2186,Z2186⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z6945 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z562,(R (R Z4712 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1473 29),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2321 109),(R (R Z5840 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3395,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z907 u20 20),Z4816,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5336 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2524 49),Z6218,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R Z7646 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R Z7656 u88 88),(R u1 Z9 1)⟩,⟨Z923,(R (R Z4823 u60 60) u124 124),Z923,Z923⟩,⟨Z1733,(R Z5345 u20 20),Z1733,Z1733⟩,⟨(R u49 Z2529 49),Z6242,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z167 u20 20),Z4033,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1142 u88 88),Z4955,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z1928 40),(R (R Z5480 u102 102) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2734,Z6598,Z2734,Z2734⟩⟩,⟨⟨(R (R Z374 u7 7) u16 16),(R Z4334 u102 102),(R (R Z374 u7 7) u16 16),(R (R Z374 u7 7) u16 16)⟩,⟨Z1355,(R (R (R Z5087 u20 20) u78 78) u127 127),Z1355,Z1355⟩,⟨Z2198,Z5658,Z2198,Z2198⟩,⟨Z2982,Z7003,Z2982,Z2982⟩⟩,⟨⟨Z568,(R Z4733 u78 78),Z568,Z568⟩,⟨(R u93 Z1485 93),(R Z5213 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2329,(R (R Z5847 u60 60) u124 124),Z2329,Z2329⟩,⟨Z3424,(R (R Z7435 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,Z7738,(R u65 Z32 65)⟩,⟨Z971,Z4854,Z971,Z971⟩,⟨Z1789,(R (R (R Z5379 u20 20) u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2576 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R (R Z4112 u60 60) u124 124),Z189,Z189⟩,⟨(R Z1196 u88 88),(R Z4990 u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2043 40),(R (R Z5529 u60 60) u124 124),(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R Z2808 u39 39),(R (R (R Z6781 u16 16) u80 80) u88 88),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z471,(R (R Z4410 u60 60) u124 124),Z471,Z471⟩,⟨Z1383,(R (R Z5114 u78 78) u127 127),Z1383,Z1383⟩,⟨Z2239,(R (R (R Z5706 u60 60) u124 124) u127 127),Z2239,Z2239⟩,⟨(R (R Z3050 u124 124) u127 127),Z7250,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z601,(R Z4753 u78 78),Z601,Z601⟩,⟨(R u93 Z1527 93),Z5253,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z5978,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3488,(R (R Z7455 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,Z7843,(R u65 Z65 65)⟩,⟨Z1031,Z4884,Z1031,Z1031⟩,⟨Z1827,Z5421,Z1827,Z1827⟩,⟨(R u113 Z2614 113),Z6414,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,(R (R Z4188 u78 78) u127 127),Z267,Z267⟩,⟨(R u29 Z1267 29),(R (R Z5028 u102 102) u127 127),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u109 Z2121 109),(R Z5571 u127 127),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2849,Z6842,Z2849,Z2849⟩⟩,⟨⟨(R Z510 u78 78),Z4535,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1412,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1412,Z1412⟩,⟨Z2270,Z5743,Z2270,Z2270⟩,⟨Z3264,Z7381,Z3264,Z3264⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4773,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),(R Z5281 u102 102),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z6043 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3533,(R (R Z7479 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R Z4915 u78 78),Z1095,Z1095⟩,⟨Z1853,(R Z5453 u127 127),Z1853,Z1853⟩,⟨Z2667,Z6506,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z334 71),(R Z4270 u20 20),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1330,(R (R Z5064 u78 78) u102 102),Z1330,Z1330⟩,⟨Z2166,(R Z5618 u102 102),Z2166,Z2166⟩,⟨(R (R Z2891 u88 88) u104 104),(R (R Z6932 u16 16) u80 80),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z548,(R (R (R Z4610 u60 60) u102 102) u124 124),Z548,Z548⟩,⟨Z1451,(R (R Z5186 u78 78) u127 127),Z1451,Z1451⟩,⟨(R u45 Z2300 45),(R Z5798 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3328,(R (R Z7414 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4799,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1632 u16 16),(R Z5315 u20 20),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u113 Z2511 113),Z6170,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3595,Z7590,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,(R Z7677 u88 88),(R u65 Z20 65)⟩,⟨Z930,Z4831,Z930,Z930⟩,⟨Z1737,(R Z5356 u20 20),Z1737,Z1737⟩,⟨(R u113 Z2549 113),Z6282,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z176,(R (R Z4040 u60 60) u124 124),Z176,Z176⟩,⟨Z1146,Z4961,Z1146,Z1146⟩,⟨(R u40 Z1940 40),Z5499,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u126 Z2762 126),Z6654,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4358 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1359,(R Z5092 u78 78),Z1359,Z1359⟩,⟨Z2212,(R (R Z5669 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2992,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2992,Z2992⟩⟩,⟨⟨Z575,Z4737,Z575,Z575⟩,⟨(R u93 Z1490 93),Z5225,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2334 45),(R Z5859 u127 127),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3434,(R (R Z7440 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3759,Z7749,(R u1 Z37 1)⟩,⟨Z984,(R Z4859 u102 102),Z984,Z984⟩,⟨(R u103 Z1808 103),(R (R (R (R Z5387 u20 20) u60 60) u102 102) u124 124),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2586 49),Z6358,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z193,(R Z4130 u78 78),Z193,Z193⟩,⟨Z1209,(R Z5003 u102 102),Z1209,Z1209⟩,⟨(R u40 Z2047 40),Z5535,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u103 Z2816 103),(R (R Z6786 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z483,(R Z4434 u102 102),Z483,Z483⟩,⟨Z1393,(R Z5127 u78 78),Z1393,Z1393⟩,⟨Z2243,(R Z5716 u127 127),Z2243,Z2243⟩,⟨(R u126 Z3198 126),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z611,(R Z4757 u78 78),Z611,Z611⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5259 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5994,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3495,(R (R Z7459 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1038 u88 88),(R (R Z4891 u60 60) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u40 Z1831 40),Z5427,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2626,Z6434,Z2626,Z2626⟩⟩,⟨⟨(R Z294 u78 78),Z4198,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u93 Z1292 93),Z5043,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2136,(R (R Z5578 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u40 Z2856 40),Z6850,(R u40 Z2856 40),(R u40 Z2856 40)⟩⟩,⟨⟨Z519,(R (R Z4544 u60 60) u124 124),Z519,Z519⟩,⟨Z1419,(R (R Z5161 u78 78) u102 102),Z1419,Z1419⟩,⟨Z2277,(R (R (R Z5751 u60 60) u124 124) u127 127),Z2277,Z2277⟩,⟨Z3284,(R (R Z7400 u16 16) u80 80),Z3284,Z3284⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4781 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z6055 u88 88),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3545,(R (R Z7486 u16 16) u80 80),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3882,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,(R (R Z4920 u78 78) u127 127),Z1108,Z1108⟩,⟨Z1860,(R (R Z5461 u60 60) u124 124),Z1860,Z1860⟩,⟨(R Z2676 u124 124),Z6542,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 (R u71 Z341 71) 103),(R Z4294 u20 20),(R u103 (R u71 Z341 71) 103),(R u103 (R u71 Z341 71) 103)⟩,⟨Z1337,(R Z5069 u78 78),Z1337,Z1337⟩,⟨Z2177,(R (R Z5624 u102 102) u127 127),Z2177,Z2177⟩,⟨(R u113 Z2921 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,(R (R Z4662 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1462 u124 124),(R Z5193 u20 20),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2312 45),(R Z5807 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3351,(R (R Z7422 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4804 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1655 u80 80),(R Z5322 u20 20),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2515 113),(R Z6186 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3615,(R Z7633 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,Z7693,(R u65 Z24 65)⟩,⟨Z934,Z4839,Z934,Z934⟩,⟨(R Z1760 u102 102),(R Z5368 u20 20),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,(R Z4048 u127 127),Z181,Z181⟩,⟨Z1155,Z4968,Z1155,Z1155⟩,⟨(R u103 (R u71 Z2016 71) 103),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z2773,Z6690,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1368,(R (R (R Z5099 u60 60) u78 78) u124 124),Z1368,Z1368⟩,⟨Z2223,Z5688,Z2223,Z2223⟩,⟨Z3018,(R (R Z7195 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z585,Z4741,Z585,Z585⟩,⟨(R u93 Z1496 93),(R Z5234 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R (R Z5867 u60 60) u124 124) u127 127),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3455,(R (R Z7444 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z7756,(R u1 Z41 1)⟩,⟨Z1017,(R (R Z4865 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u40 Z1819 40),(R Z5404 u20 20),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2590 49),Z6378,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4154 u78 78) u102 102),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1216,(R (R Z5009 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u40 (R Z2053 u39 39) 40),(R Z5542 u102 102),(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,⟨(R u103 Z2823 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z499,(R Z4466 u127 127),Z499,Z499⟩,⟨Z1403,(R (R Z5137 u78 78) u127 127),Z1403,Z1403⟩,⟨Z2249,(R (R (R Z5722 u60 60) u102 102) u124 124),Z2249,Z2249⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z7300 u16 16) u80 80),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z615,(R Z4763 u78 78),Z615,Z615⟩,⟨(R u29 Z1555 29),(R (R Z5265 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u40 Z2440 40),Z6014,(R u40 Z2440 40),(R u40 Z2440 40)⟩,⟨Z3501,(R (R Z7470 u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z3847,Z88,Z88⟩,⟨(R u29 Z1044 29),(R (R Z4898 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1835 40),Z5438,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R Z2651 u20 20),(R Z6454 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4240,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1307,(R (R Z5051 u60 60) u124 124),Z1307,Z1307⟩,⟨Z2156,(R (R Z5595 u60 60) u124 124),Z2156,Z2156⟩,⟨Z2867,Z6864,Z2867,Z2867⟩⟩,⟨⟨Z539,(R Z4556 u102 102),Z539,Z539⟩,⟨(R (R Z1439 u20 20) u60 60),(R Z5174 u78 78),(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨Z2286,(R (R Z5760 u102 102) u127 127),Z2286,Z2286⟩,⟨Z3310,(R (R Z7406 u16 16) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),(R Z4786 u20 20),(R (R Z746 u7 7) u16 16),(R (R Z746 u7 7) u16 16)⟩,⟨Z1606,(R Z5302 u127 127),Z1606,Z1606⟩,⟨(R u49 Z2495 49),Z6074,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3566,Z7517,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1117,(R Z4936 u127 127),Z1117,Z1117⟩,⟨(R Z1867 u104 104),Z5469,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2680 u124 124),Z6558,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u103 (R u71 Z345 71) 103),(R (R Z4310 u20 20) u127 127),(R u103 (R u71 Z345 71) 103),(R u103 (R u71 Z345 71) 103)⟩,⟨Z1344,(R (R Z5075 u20 20) u78 78),Z1344,Z1344⟩,⟨Z2183,(R (R Z5640 u60 60) u124 124),Z2183,Z2183⟩,⟨(R Z2942 u125 125),(R (R Z6941 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z559,(R (R Z4698 u60 60) u124 124),Z559,Z559⟩,⟨(R u29 Z1468 29),(R Z5198 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2317 109),(R (R Z5813 u102 102) u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R (R (R Z7427 u16 16) u80 80) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4810 u60 60) u124 124),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5329 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),Z6206,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3620,(R Z7639 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3722,Z7719,(R u65 Z28 65)⟩,⟨(R Z960 u20 20),(R (R Z4846 u60 60) u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1765,(R (R Z5373 u20 20) u102 102),Z1765,Z1765⟩,⟨(R u113 Z2557 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z4080,Z185,Z185⟩,⟨(R Z1174 u7 7),(R (R Z4976 u60 60) u124 124),(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5521,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z2787,(R (R Z6749 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z459,(R Z4388 u102 102),Z459,Z459⟩,⟨Z1375,(R Z5108 u78 78),Z1375,Z1375⟩,⟨Z2235,Z5698,Z2235,Z2235⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7201 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z593,(R (R Z4748 u60 60) u124 124),Z593,Z593⟩,⟨(R u29 Z1503 29),(R Z5246 u127 127),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2385 45),Z5962,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3462,(R (R Z7450 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,Z7782,(R u1 Z45 1)⟩,⟨Z1024,(R Z4871 u102 102),Z1024,Z1024⟩,⟨(R u40 Z1823 40),(R (R Z5411 u20 20) u127 127),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2604 113),Z6394,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z256,(R Z4174 u78 78),Z256,Z256⟩,⟨(R Z1226 u20 20),(R Z5023 u102 102),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u45 Z2084 45),(R (R Z5558 u102 102) u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u40 Z2843 40),(R Z6823 u88 88),(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4510 u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1408,(R Z5144 u78 78),Z1408,Z1408⟩,⟨Z2260,(R Z5737 u127 127),Z2260,Z2260⟩,⟨Z3216,(R (R Z7305 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4768 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2458 u16 16),Z6034,(R Z2458 u16 16),(R Z2458 u16 16)⟩,⟨Z3519,(R (R Z7474 u16 16) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R Z4909 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1846,Z5443,Z1846,Z1846⟩,⟨Z2660,(R Z6478 u88 88),Z2660,Z2660⟩⟩,⟨⟨(R u103 (R u71 Z330 71) 103),(R Z4252 u127 127),(R u103 (R u71 Z330 71) 103),(R u103 (R u71 Z330 71) 103)⟩,⟨Z1322,(R Z5059 u78 78),Z1322,Z1322⟩,⟨Z2160,(R (R Z5605 u60 60) u124 124),Z2160,Z2160⟩,⟨(R Z2887 u104 104),(R (R Z6902 u16 16) u80 80),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z544,(R Z4594 u102 102),Z544,Z544⟩,⟨Z1444,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1444,Z1444⟩,⟨(R Z2293 u124 124),(R (R Z5780 u60 60) u124 124),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3319,(R (R Z7410 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z767 71),(R Z4792 u20 20),(R u71 Z767 71),(R u71 Z767 71)⟩,⟨Z1628,(R (R Z5307 u60 60) u124 124),Z1628,Z1628⟩,⟨(R u113 Z2507 113),Z6086,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3585,Z7553,Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z163,Z4006,Z163,Z163⟩,⟨Z1128,(R Z4948 u20 20),Z1128,Z1128⟩,⟨Z1871,(R Z5475 u102 102),Z1871,Z1871⟩,⟨(R u113 Z2714 113),Z6582,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z365,Z4326,Z365,Z365⟩,⟨Z1350,(R (R Z5081 u20 20) u78 78),Z1350,Z1350⟩,⟨Z2187,(R (R Z5647 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2970 u60 60),Z6982,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z563,(R Z4718 u127 127),Z563,Z563⟩,⟨(R u29 Z1474 29),(R (R Z5207 u20 20) u127 127),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2322 109),(R Z5842 u127 127),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3413,(R (R (R Z7431 u16 16) u80 80) u88 88),Z3413,Z3413⟩⟩,⟨⟨Z908,(R Z4817 u102 102),Z908,Z908⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2525 49),Z6230,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R Z7647 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7667 u88 88),(R u1 Z11 1)⟩,⟨Z925,(R Z4825 u127 127),Z925,Z925⟩,⟨Z1734,(R Z5347 u20 20),Z1734,Z1734⟩,⟨(R u49 Z2530 49),Z6254,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z4034,Z172,Z172⟩,⟨(R Z1143 u88 88),Z4956,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1931,(R (R Z5491 u60 60) u124 124),Z1931,Z1931⟩,⟨Z2750,Z6630,Z2750,Z2750⟩⟩,⟨⟨(R u71 Z380 71),(R Z4336 u102 102),(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1356,(R Z5088 u78 78),Z1356,Z1356⟩,⟨Z2199,(R (R Z5660 u60 60) u124 124),Z2199,Z2199⟩,⟨(R u126 Z2989 126),Z7021,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z569,Z4734,Z569,Z569⟩,⟨(R u93 Z1486 93),Z5217,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2330 45),(R (R (R Z5851 u60 60) u124 124) u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3428,(R (R Z7437 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3737,Z7739,(R u65 Z34 65)⟩,⟨Z979,Z4855,Z979,Z979⟩,⟨(R u103 Z1796 103),(R (R Z5383 u20 20) u102 102),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2577 49),(R (R Z6346 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z190,(R Z4118 u127 127),Z190,Z190⟩,⟨Z1203,(R Z4993 u102 102),Z1203,Z1203⟩,⟨(R u40 Z2044 40),(R Z5531 u127 127),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R Z2810 u39 39),(R (R Z6782 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z472,(R Z4418 u127 127),Z472,Z472⟩,⟨Z1388,(R (R Z5118 u78 78) u102 102),Z1388,Z1388⟩,⟨Z2240,(R Z5708 u102 102),Z2240,Z2240⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7272,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z605,(R Z4754 u78 78),Z605,Z605⟩,⟨(R u93 Z1528 93),Z5254,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),(R Z5982 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3489,(R (R Z7456 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1035,(R (R Z4886 u60 60) u124 124),Z1035,Z1035⟩,⟨Z1828,Z5424,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6422,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z270,(R Z4190 u20 20),Z270,Z270⟩,⟨(R u93 Z1281 93),Z5037,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u40 Z2850 40),Z6843,(R u40 Z2850 40),(R u40 Z2850 40)⟩⟩,⟨⟨(R Z511 u78 78),Z4538,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1413,(R (R Z5158 u78 78) u102 102),Z1413,Z1413⟩,⟨Z2272,(R (R Z5744 u60 60) u124 124),Z2272,Z2272⟩,⟨Z3272,Z7397,Z3272,Z3272⟩⟩,⟨⟨(R Z692 u16 16),Z4774,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1580 93),(R (R (R Z5282 u60 60) u102 102) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2484 u80 80),Z6046,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3536,(R (R Z7481 u16 16) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1096,(R Z4916 u78 78),Z1096,Z1096⟩,⟨Z1854,(R Z5455 u102 102),Z1854,Z1854⟩,⟨Z2670,Z6518,Z2670,Z2670⟩⟩,⟨⟨(R u103 (R u71 Z335 71) 103),(R Z4276 u20 20),(R u103 (R u71 Z335 71) 103),(R u103 (R u71 Z335 71) 103)⟩,⟨Z1332,(R Z5066 u78 78),Z1332,Z1332⟩,⟨Z2171,(R Z5620 u102 102),Z2171,Z2171⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z6933 u16 16) u80 80),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z550,(R (R (R Z4612 u60 60) u102 102) u124 124),Z550,Z550⟩,⟨Z1453,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1453,Z1453⟩,⟨(R u45 Z2304 45),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3333,(R (R Z7416 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4800,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1639,(R Z5316 u20 20),Z1639,Z1639⟩,⟨(R u113 Z2512 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,Z7603,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7681 u88 88),(R u65 Z21 65)⟩,⟨Z931,(R (R Z4835 u60 60) u124 124),Z931,Z931⟩,⟨Z1753,(R Z5357 u20 20),Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6286,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z178,(R Z4045 u127 127),Z178,Z178⟩,⟨(R Z1147 u88 88),Z4962,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1943,(R (R Z5500 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2764,Z6658,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4360 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,(R (R Z5093 u78 78) u102 102),Z1360,Z1360⟩,⟨Z2217,(R Z5675 u102 102),Z2217,Z2217⟩,⟨(R Z2996 u124 124),(R (R Z7191 u16 16) u80 80),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z579,Z4738,Z579,Z579⟩,⟨(R u93 Z1491 93),Z5230,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2336 45),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3451,(R (R Z7441 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3760,Z7750,(R u1 Z38 1)⟩,⟨Z985,Z4861,Z985,Z985⟩,⟨(R u103 Z1809 103),(R (R (R Z5389 u20 20) u102 102) u127 127),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2587 49),Z6362,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4134 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1210,Z5006,Z1210,Z1210⟩,⟨(R u40 Z2048 40),Z5537,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨Z2817,(R (R Z6787 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z488,Z4454,Z488,Z488⟩,⟨Z1394,(R (R Z5129 u78 78) u102 102),Z1394,Z1394⟩,⟨Z2244,(R Z5718 u102 102),Z2244,Z2244⟩,⟨(R u126 Z3199 126),(R (R Z7296 u16 16) u80 80),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4758 u78 78),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5261,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u109 Z2421 109),Z6002,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3496,(R (R Z7460 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1040 u88 88),(R Z4893 u127 127),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1832,(R (R Z5428 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2628,Z6438,Z2628,Z2628⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4210,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),(R (R Z5044 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2140,(R Z5580 u127 127),Z2140,Z2140⟩,⟨(R u40 Z2857 40),Z6851,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z522,(R Z4550 u127 127),Z522,Z522⟩,⟨Z1425,(R (R (R (R Z5162 u60 60) u78 78) u102 102) u124 124),Z1425,Z1425⟩,⟨Z2279,(R Z5754 u102 102),Z2279,Z2279⟩,⟨(R u126 Z3304 126),(R (R Z7401 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z696,(R Z4783 u127 127),Z696,Z696⟩,⟨(R u93 Z1591 93),(R Z5297 u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6058,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,(R (R Z7487 u16 16) u80 80),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3883,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1111,Z4926,Z1111,Z1111⟩,⟨Z1864,(R Z5463 u127 127),Z1864,Z1864⟩,⟨Z2677,Z6546,Z2677,Z2677⟩⟩,⟨⟨(R u103 (R u71 Z342 71) 103),(R Z4298 u20 20),(R u103 (R u71 Z342 71) 103),(R u103 (R u71 Z342 71) 103)⟩,⟨Z1341,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1341,Z1341⟩,⟨Z2178,Z5633,Z2178,Z2178⟩,⟨(R u113 Z2927 113),(R (R Z6937 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,(R (R Z4664 u60 60) u124 124),Z556,Z556⟩,⟨(R Z1463 u124 124),(R Z5194 u20 20),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2313 109),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3352,(R (R (R Z7423 u16 16) u80 80) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4806,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5323 u20 20),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2516 113),Z6190,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3617,(R Z7634 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,Z7696,(R u65 Z25 65)⟩,⟨Z936,(R Z4840 u102 102),Z936,Z936⟩,⟨(R Z1761 u102 102),(R Z5369 u20 20),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2554 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z4062,Z182,Z182⟩,⟨(R Z1169 u7 7),Z4969,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5510,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u126 Z2775 126),Z6694,(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4378,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,(R (R Z5101 u78 78) u127 127),Z1369,Z1369⟩,⟨Z2224,(R (R Z5690 u60 60) u124 124),Z2224,Z2224⟩,⟨(R Z3023 u60 60),(R (R Z7196 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4742 u102 102),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5236,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z5870 u60 60) u124 124) u127 127),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3456,(R (R Z7446 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7757,(R u1 Z42 1)⟩,⟨Z1018,(R Z4867 u127 127),Z1018,Z1018⟩,⟨Z1820,(R (R (R Z5405 u20 20) u60 60) u124 124),Z1820,Z1820⟩,⟨(R u49 Z2591 49),Z6382,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4156 u78 78) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1217,(R Z5011 u127 127),Z1217,Z1217⟩,⟨(R u40 (R Z2055 u39 39) 40),(R (R Z5548 u60 60) u124 124),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,⟨(R Z2835 u127 127),(R (R Z6792 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z500,Z4470,Z500,Z500⟩,⟨Z1405,(R (R Z5139 u78 78) u102 102),Z1405,Z1405⟩,⟨Z2253,(R (R Z5724 u102 102) u127 127),Z2253,Z2253⟩,⟨(R u126 (R Z3207 u125 125) 126),(R (R Z7301 u16 16) u80 80),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4764 u78 78),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5267 u127 127),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u40 Z2443 40),Z6018,(R u40 Z2443 40),(R u40 Z2443 40)⟩,⟨Z3503,(R (R Z7471 u16 16) u80 80),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3848,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1065,(R Z4900 u127 127),Z1065,Z1065⟩,⟨(R u40 Z1836 40),Z5439,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6458 u88 88),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4242 u60 60) u124 124),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨Z1309,(R Z5053 u127 127),Z1309,Z1309⟩,⟨Z2157,(R Z5597 u127 127),Z2157,Z2157⟩,⟨Z2868,Z6872,Z2868,Z2868⟩⟩,⟨⟨Z541,Z4576,Z541,Z541⟩,⟨Z1440,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1440,Z1440⟩,⟨(R Z2289 u124 124),Z5770,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7407 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4788 u20 20),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1619,Z5303,Z1619,Z1619⟩,⟨(R u49 Z2496 49),Z6075,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,⟨Z1119,(R Z4939 u20 20),Z1119,Z1119⟩,⟨Z1868,(R (R Z5470 u60 60) u124 124),Z1868,Z1868⟩,⟨(R u49 Z2682 49),Z6562,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u103 (R u71 Z346 71) 103),Z4314,(R u103 (R u71 Z346 71) 103),(R u103 (R u71 Z346 71) 103)⟩,⟨Z1347,(R (R Z5077 u20 20) u78 78),Z1347,Z1347⟩,⟨Z2184,(R Z5642 u127 127),Z2184,Z2184⟩,⟨Z2946,(R (R Z6943 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z560,(R (R Z4700 u60 60) u124 124),Z560,Z560⟩,⟨(R u29 Z1470 29),(R Z5201 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2318 109),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3359,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R Z905 u20 20),(R Z4812 u127 127),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5331 u20 20) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),Z6207,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3632,(R Z7643 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3725,Z7723,(R u65 Z29 65)⟩,⟨Z967,(R Z4848 u127 127),Z967,Z967⟩,⟨(R Z1786 u39 39),(R Z5375 u20 20),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2558 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,(R Z4086 u102 102),Z186,Z186⟩,⟨(R u71 Z1186 71),Z4981,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5522,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2796,Z6766,Z2796,Z2796⟩⟩,⟨⟨Z465,Z4402,Z465,Z465⟩,⟨Z1376,(R Z5109 u78 78),Z1376,Z1376⟩,⟨Z2236,(R (R Z5699 u60 60) u124 124),Z2236,Z2236⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7228 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z594,(R Z4750 u127 127),Z594,Z594⟩,⟨(R u29 Z1505 29),Z5247,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2386 45),Z5966,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3463,(R (R Z7451 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3797,Z7784,(R u65 Z62 65)⟩,⟨Z1025,(R Z4872 u102 102),Z1025,Z1025⟩,⟨(R u40 Z1824 40),(R (R (R Z5412 u20 20) u60 60) u124 124),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2605 113),Z6398,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,(R (R (R Z4178 u60 60) u78 78) u124 124),Z261,Z261⟩,⟨(R Z1227 u20 20),(R Z5024 u102 102),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u109 Z2110 109),Z5567,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2844,(R Z6825 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R Z507 u78 78),(R Z4518 u102 102),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1409,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1409,Z1409⟩,⟨(R Z2266 u60 60),Z5739,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3234,(R (R Z7306 u16 16) u80 80),Z3234,Z3234⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4769,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1566 29),(R Z5276 u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2467,Z6038,Z2467,Z2467⟩,⟨Z3527,(R (R Z7475 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R Z4910 u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1847,(R Z5445 u102 102),Z1847,Z1847⟩,⟨Z2661,(R Z6482 u88 88),Z2661,Z2661⟩⟩,⟨⟨(R u71 Z331 71),(R Z4254 u20 20),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1323,(R Z5061 u78 78),Z1323,Z1323⟩,⟨Z2162,(R Z5607 u127 127),Z2162,Z2162⟩,⟨(R Z2888 u88 88),Z6907,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z545,(R Z4602 u102 102),Z545,Z545⟩,⟨Z1445,(R (R Z5182 u78 78) u127 127),Z1445,Z1445⟩,⟨(R Z2294 u124 124),(R (R Z5783 u60 60) u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3320,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z768 71),(R Z4795 u20 20),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1629 u16 16),(R (R (R Z5311 u60 60) u124 124) u127 127),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u113 Z2508 113),Z6090,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3589,Z7557,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4012,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1131,(R (R (R Z4949 u20 20) u60 60) u124 124),Z1131,Z1131⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5476 u102 102),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2719 113),Z6586,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4330,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1352,(R (R Z5082 u20 20) u78 78),Z1352,Z1352⟩,⟨Z2188,(R Z5649 u127 127),Z2188,Z2188⟩,⟨(R (R Z2972 u60 60) u62 62),Z6987,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z564,(R Z4720 u127 127),Z564,Z564⟩,⟨(R u29 Z1477 29),Z5208,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2324 109),Z5843,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3417,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3417,Z3417⟩⟩,⟨⟨Z920,Z4819,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5339 u20 20) u127 127),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2526 49),(R (R Z6234 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R Z7648 u88 88),Z3639,Z3639⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34554 ok34554)
