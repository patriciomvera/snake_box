import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29819 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309943) (lf 9445840952411284226104) (lf 57349)) (node (lf 8633859947400709554314) (lf 109961766567966) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 9371864833728054919240) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307497500845) (lf 1098953083654275080) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 109960357789828) (lf 1335336) (lf 109960357789828) (lf 109960357789828)) (node (lf 31339638464533) (lf 954873077803057192) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415315) (lf 1130480481410842632) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936101522781798452) (lf 9002749776382260445198) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 14161207443) (lf 1080980466318344259) (lf 14161207443) (lf 14161207443)) (node (lf 417835) (lf 123156845821996) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055)) (node (lf 70927023611969) (lf 8781388851895389683734) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552427150) (lf 1080969473349779520) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1663171) (lf 12080234548) (lf 1663171) (lf 1663171)) (node (lf 7047274535) (lf 1108015258960576620) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 8560181053094384680996) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3211649) (lf 1153051255569743940) (lf 1597587)) (node (lf 1062952877763674276) (lf 123155906297886) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7583948877) (lf 13690847308) (lf 7583948877) (lf 7583948877)) (node (lf 110620845065368920025317422) (lf 9076842994153359736840) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940491) (lf 11677491246) (lf 9731940491) (lf 9731940491)) (node (lf 134702322458773) (lf 639016) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288983) (lf 1130484879725854732) (lf 6510288983) (lf 6510288983)) (node (lf 135805995245751) (lf 9445624756539425865742) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118208171532435) (lf 16913031292) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107757) (lf 7379562416274619760686) (lf 8389107757) (lf 8389107757)) (node (lf 141302345474265) (lf 1130512369261789222) (lf 141302345474265) (lf 141302345474265)) (node (lf 1157564759124345056) (lf 891795194289618966) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 99517413499013) (lf 139647641436238) (lf 99517413499013) (lf 99517413499013)) (node (lf 127007083520135) (lf 918834384776822838) (lf 127007083520135) (lf 127007083520135)) (node (lf 15503777959) (lf 7305577260705321746440) (lf 15503777959) (lf 15503777959)) (node (lf 3391821) (lf 9076861023945032040484) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074117765) (lf 131954482741360) (lf 9445804950002544263272) (lf 11074117765)) (node (lf 131404458746023) (lf 11543085096) (lf 131404458746023) (lf 131404458746023)) (node (lf 16309215443) (lf 138552156323916) (lf 16309215443) (lf 16309215443)) (node (lf 7584211053) (lf 9445480640251838119948) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171471) (lf 12885450816) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 6715398563727063498796) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827037) (lf 738668412469018638) (lf 1827037) (lf 1827037)) (node (lf 2072701) (lf 8781325800401094754324) (lf 2072701) (lf 2072701))) (node (node (lf 466967) (lf 100065222246440) (lf 466967) (lf 466967)) (node (lf 4228243487) (lf 9371846805035894243374) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 108856349327387) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 9445777883324803252246) (lf 3162383) (lf 3162383))) (node (node (lf 819750800901554310) (lf 6420241643651337650206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 8855355995265201438784) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957033582792) (lf 6125057697579801018376) (lf 131957033582792) (lf 131957033582792)) (node (lf 3490139) (lf 9076770953051996094502) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13355786375) (lf 107212987547678) (lf 13355786375) (lf 13355786375)) (node (lf 7583834157) (lf 864791188308672552) (lf 7583834157) (lf 7583834157)) (node (lf 121510599237781) (lf 131955623329876) (lf 121510599237781) (lf 121510599237781)) (node (lf 141303419363561) (lf 6051198666989325418510) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 783705509597364358) (lf 1080976073842098252) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9076653868811560468630) (lf 900814488709169196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389369941) (lf 1130522263658627092) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186097745982) (lf 1153002877057794068) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 253979) (lf 954858788178526254) (lf 253979) (lf 253979)) (node (lf 8657575993) (lf 123156980039726) (lf 8657575993) (lf 8657575993)) (node (lf 7315693637) (lf 1130537660177088582) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 9002758795676143108132) (lf 3162407) (lf 3162407))) (node (node (lf 2751766537) (lf 98966650126366) (lf 2751766537) (lf 2751766537)) (node (lf 127557845983430) (lf 9371909865326282195008) (lf 127557845983430) (lf 127557845983430)) (node (lf 62129722466349) (lf 9002758780282980319240) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195245) (lf 8781541992974418231352) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 548871) (lf 3375485) (lf 1071965570347876420) (lf 548871)) (node (lf 7315234853) (lf 8265060166213724373022) (lf 7315234853) (lf 7315234853)) (node (lf 129756131049612) (lf 1144024264971239496) (lf 129756131049612) (lf 129756131049612)) (node (lf 9298240007368015970476) (lf 8560181037701221892104) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1006739467) (lf 878307491996762156) (lf 1006739467) (lf 1006739467)) (node (lf 93089501971846011145191444) (lf 1135017065582231592) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 1130504670667014152) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135041812513980628) (lf 7969741115451901263886) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12147925139) (lf 14362001475) (lf 12147925139) (lf 12147925139)) (node (lf 1548459) (lf 138550008840236) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130504672546062372) (lf 8523603999) (lf 8523603999)) (node (lf 70926084087873) (lf 7305658333195195957270) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 794689) (lf 1008916277358231624) (lf 794689) (lf 794689)) (node (lf 97926681079912863791333380) (lf 131953475846196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7986798663) (lf 1130538762373087342) (lf 7986798663) (lf 7986798663)) (node (lf 3547567) (lf 9076689887159191650340) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409359877) (lf 107213927612460) (lf 9076770970644182138950) (lf 1409359877)) (node (lf 1062952877763625100) (lf 138549069316126) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510190665) (lf 8855392030659290234956) (lf 6510190665) (lf 6510190665)) (node (lf 132507192058031) (lf 9076861008551869251592) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 13758472331) (lf 13087703092) (lf 13758472331) (lf 13758472331)) (node (lf 9002839869819446395028) (lf 14362001448) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 1130504670935449612) (lf 6510288969) (lf 6510288969)) (node (lf 1144050111280365782) (lf 8781695092272004923406) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 118209782210711) (lf 86871082598430) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 7896071250339426730030) (lf 16980123837) (lf 16980123837)) (node (lf 140752589668572) (lf 1130534359494672422) (lf 140752589668572) (lf 140752589668572)) (node (lf 3187075) (lf 1153003976569421846) (lf 3187075) (lf 3187075))) (node (node (lf 1026915284114751620) (lf 16107307120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035937878814244998) (lf 963870381587415094) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282160193960349040712) (lf 8781316786604770230280) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3244369) (lf 8707691956389057855526) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1543577607) (lf 138548129792067) (lf 9076897092324469669996) (lf 1543577607)) (node (lf 1071961176664260774) (lf 918829986595848232) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1744981) (lf 1008923970718318670) (lf 1744981) (lf 1744981)) (node (lf 925807) (lf 9002839847275296391180) (lf 925807) (lf 925807))) (node (node (lf 9961593105863866925062) (lf 1144019866924638272) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 135802505339063) (lf 9297942734051098345516) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827027) (lf 1130512367651176462) (lf 1827027) (lf 1827027)) (node (lf 114852675792889672658419772) (lf 6789140490831622602772) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5973155863) (lf 131951059927080) (lf 5973155863) (lf 5973155863)) (node (lf 12953575599) (lf 8855355985369596788782) (lf 12953575599) (lf 12953575599)) (node (lf 1892547) (lf 138003205521476) (lf 1892547) (lf 1892547)) (node (lf 3326223) (lf 9445795897723312766998) (lf 3326223) (lf 3326223))) (node (node (lf 8486322024707295297670) (lf 8855211861385427648542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4899512329) (lf 963875879145553984) (lf 4899512329) (lf 4899512329)) (node (lf 16040960235) (lf 7969732104954111623176) (lf 16040960235) (lf 16040960235)) (node (lf 3162467) (lf 9445777892120896274470) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208417415) (lf 1008893184392585246) (lf 11208417415) (lf 11208417415)) (node (lf 1369155863667114024) (lf 12214255656) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 1098997070630109332) (lf 138552827412566) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 140753663541484) (lf 6789077437138304417806) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 79724190736521) (lf 1135019269370642508) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655849) (lf 918828887218683948) (lf 3825655849) (lf 3825655849)) (node (lf 16980386013) (lf 1130537656821645332) (lf 16980386013) (lf 16980386013)) (node (lf 140204310388959) (lf 9445705824631253565460) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 14765162636) (lf 918833289694380084) (lf 14765162636) (lf 14765162636)) (node (lf 106115624304824) (lf 138550143057966) (lf 106115624304824) (lf 106115624304824)) (node (lf 6778560549) (lf 1130533263338471512) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 7305739405685070168100) (lf 3326247) (lf 3326247))) (node (node (lf 57727112224777) (lf 8264961087021922041886) (lf 57727112224777) (lf 57727112224777)) (node (lf 127557845983368) (lf 9371954901322555981888) (lf 127557845983368) (lf 127557845983368)) (node (lf 139104396091627) (lf 7969822176946659196936) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162479) (lf 8560262128882793775160) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1044953867785797700) (lf 1204357)) (node (lf 95119232770189) (lf 963857187447881758) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 123158724870216) (lf 5302214727) (lf 5302214727)) (node (lf 69826572574823) (lf 9076689871766028861448) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 11476787339) (lf 1080958476085649452) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740181) (lf 1008918473160097832) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 1130522262853320712) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298262528114529304756) (lf 7305739393590442262542) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670933) (lf 15033983072) (lf 14295670933) (lf 14295670933)) (node (lf 2056383) (lf 98967723868206) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 1130531060825522212) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 828744799372115990) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1368227) (lf 954875280852942924) (lf 1368227) (lf 1368227)) (node (lf 47834058006599) (lf 7527136373262611120182) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577798375) (lf 6051171642093026263048) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 8781623046772594769956) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630618117) (lf 107215269789760) (lf 9076861042636729712710) (lf 4630618117)) (node (lf 3154436111) (lf 819749693805658152) (lf 3154436111) (lf 3154436111)) (node (lf 1513262256589733960) (lf 8855401037858544992332) (lf 1513262256589733960) (lf 1513262256589733960)) (node (lf 1144046262788374758) (lf 9445399575458545303564) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11611021453) (lf 918839882200670272) (lf 11611021453) (lf 11611021453)) (node (lf 31339772698647) (lf 1144037459110920232) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622493385) (lf 1130531059214909452) (lf 123709622493385) (lf 123709622493385)) (node (lf 1144050110474928310) (lf 9076861011850404134926) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 963870386419851410) (lf 86871082909726) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548461) (lf 9371810776238875213870) (lf 1548461) (lf 1548461)) (node (lf 876645) (lf 138001057873976) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 9076689879462610255894) (lf 3178761) (lf 3178761))) (node (node (lf 30239724216359) (lf 783713199668396062) (lf 30239724216359) (lf 30239724216359)) (node (lf 4899528773) (lf 123157516910646) (lf 4899528773) (lf 4899528773)) (node (lf 13282160193960348811304) (lf 7305586267904576503816) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3424597) (lf 1044926379994939430) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617368583) (lf 774706001822973982) (lf 2617368583) (lf 2617368583)) (node (lf 3154485289) (lf 1080959575597105192) (lf 3154485289) (lf 3154485289)) (node (lf 51132995510293) (lf 15033172046) (lf 51132995510293) (lf 51132995510293)) (node (lf 8657969261) (lf 9445624755439914237964) (lf 8657969261) (lf 8657969261))) (node (node (lf 96216999387275) (lf 954873077803057219) (lf 96216999387275) (lf 96216999387275)) (node (lf 100617327796375) (lf 98967589650476) (lf 100617327796375) (lf 100617327796375)) (node (lf 2056403) (lf 1130534357884059662) (lf 2056403) (lf 2056403)) (node (lf 141304224653501) (lf 747678906567671828) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825377289) (lf 864785696119324716) (lf 3825377289) (lf 3825377289)) (node (lf 12819292319) (lf 963865983540903982) (lf 12819292319) (lf 12819292319)) (node (lf 1990851) (lf 134148203773979) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 9445840933719586553878) (lf 3440927) (lf 3440927))) (node (node (lf 57727112241189) (lf 7527055295275178770462) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047159881) (lf 1135012667535769664) (lf 7047159881) (lf 7047159881)) (node (lf 16040943787) (lf 9076536749378697986056) (lf 16040943787) (lf 16040943787)) (node (lf 3342691) (lf 1062950674377506872) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2751537159) (lf 1135014319085289502) (lf 2751537159) (lf 2751537159)) (node (lf 12148170899) (lf 954868679756480552) (lf 12148170899) (lf 12148170899)) (node (lf 48934106587207) (lf 9372026976508780085344) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577896691) (lf 6125057700878335901710) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731948684) (lf 117653516173379) (lf 9731948684) (lf 9731948684)) (node (lf 4362543145) (lf 112161729380396) (lf 4362543145) (lf 4362543145)) (node (lf 16980353229) (lf 1130504671606538262) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 9076861015148939018260) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1302559) (lf 864791193677463606) (lf 1302559) (lf 1302559)) (node (lf 140750441922744) (lf 8265006135112823734324) (lf 140750441922744) (lf 140750441922744)) (node (lf 16443613413) (lf 1130533264412213352) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 8781478931584518651940) (lf 3244337) (lf 3244337))) (node (node (lf 57728185999369) (lf 864777995108745246) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 138551351017536) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 9002839845076273135624) (lf 130307900154029) (lf 130307900154029)) (node (lf 3342703) (lf 8707908139066776682552) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1062977062656868420) (lf 1335431)) (node (lf 130304812884133) (lf 1144001175227056158) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449731087) (lf 139651399532616) (lf 7449731087) (lf 7449731087)) (node (lf 69826438324303) (lf 9445705818034183798792) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 1135014320024813612) (lf 1155085) (lf 1155085)) (node (lf 101716973625493) (lf 1144026463994478632) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1130537656016338952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65428660084791) (lf 8781478919489890746382) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 5838725143) (lf 16107724912) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065187498) (lf 819750794927980590) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8657838169) (lf 1130538757407031332) (lf 8657838169) (lf 8657838169)) (node (lf 141304224686305) (lf 8707691947592964833302) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88255274414894044227608610) (lf 117657408553038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 98531217821732469624815622) (lf 9371810780636921724982) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 9445372551661757775880) (lf 16040911047) (lf 16040911047)) (node (lf 3211591) (lf 8707908128071660404772) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9463472261) (lf 13087408206) (lf 8781713156148537688168) (lf 9463472261)) (node (lf 96218744414351) (lf 94563234840616) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271053890715720) (lf 123158993305676) (lf 1513271053890715720) (lf 1513271053890715720)) (node (lf 1144046262788341934) (lf 7305649320498383061004) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 13758472325) (lf 954868679756505152) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 16912449576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 1130538755796418572) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072827) (lf 6789077440436839301140) (lf 2072827) (lf 2072827))) (node (node (lf 1543675913) (lf 1144001176435408926) (lf 1543675913) (lf 1543675913)) (node (lf 8523358271) (lf 7896107279136445759534) (lf 8523358271) (lf 8523358271)) (node (lf 106994141370981130044981282) (lf 1130533261190987832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 9445705825730765193238) (lf 3326217) (lf 3326217))) (node (node (lf 88859811120685952352403462) (lf 86866653413406) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5973286983) (lf 109964048269376) (lf 5973286983) (lf 5973286983)) (node (lf 1080992019110461640) (lf 8781325793804024987656) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3490135) (lf 8781541983078813581350) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4765048839) (lf 878307491057238046) (lf 4765048839) (lf 4765048839)) (node (lf 7583686697) (lf 98961281417256) (lf 7583686697) (lf 7583686697)) (node (lf 102762974726248130400632852) (lf 17046683726) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 925801) (lf 9003074034455920082956) (lf 925801) (lf 925801))) (node (node (lf 96217938911371) (lf 1135017070347386952) (lf 96217938911371) (lf 96217938911371)) (node (lf 9076653869361651925158) (lf 8265006130714777223212) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 1130494775867523092) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 9002839851673342902292) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 729097) (lf 810743600102408238) (lf 729097) (lf 729097)) (node (lf 17114325151) (lf 8265096203806836424750) (lf 17114325151) (lf 17114325151)) (node (lf 7852597349) (lf 1130522267014070342) (lf 7852597349) (lf 7852597349)) (node (lf 3195173) (lf 7969741127546529169444) (lf 3195173) (lf 3195173))) (node (node (lf 31338833174537) (lf 9371729702649489375262) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 9371900858127027437632) (lf 128107668906183) (lf 128107668906183)) (node (lf 68726792478797) (lf 7305658325498614562824) (lf 68726792478797) (lf 68726792478797)) (node (lf 3260777) (lf 1153022668267094072) (lf 3260777) (lf 3260777)))) (node (node (node (lf 110510650499205) (lf 112163272884264) (lf 110510650499205) (lf 110510650499205)) (node (lf 16308920467) (lf 1135012667535654952) (lf 16308920467) (lf 16308920467)) (node (lf 65426780905495) (lf 138554572243056) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007157) (lf 7969732108252646506510) (lf 2007157) (lf 2007157))) (node (node (lf 10134659219) (lf 1597518) (lf 10134659219) (lf 10134659219)) (node (lf 12416630964) (lf 8265096202707324796972) (lf 12416630964) (lf 12416630964)) (node (lf 6510338135) (lf 1130522263792844822) (lf 6510338135) (lf 6510338135)) (node (lf 70927023841377) (lf 7305649325995941199894) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 104464276177038) (lf 1144014370574942262) (lf 104464276177038) (lf 104464276177038)) (node (lf 581699) (lf 8855355988668131672116) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1153059508886437992) (lf 1892455) (lf 1892455)) (node (lf 3408183) (lf 972867685371641892) (lf 3408183) (lf 3408183))) (node (node (lf 11611234443) (lf 8855301933377975222302) (lf 11611234443) (lf 11611234443)) (node (lf 5167947789) (lf 7822338331533634011208) (lf 5167947789) (lf 5167947789)) (node (lf 139104396091597) (lf 972852292208853000) (lf 139104396091597) (lf 139104396091597)) (node (lf 3309941) (lf 9076861034940148318264) (lf 3309941) (lf 3309941)))))) (node (node (node (node (node (lf 90117) (lf 3449251) (lf 972886377069330500) (lf 90117)) (node (lf 1417261) (lf 9298059819944828796958) (lf 1417261) (lf 1417261)) (node (lf 130306960629901) (lf 963880277192065096) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298240007368016167116) (lf 1107960283043233800) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 109960827576454) (lf 1597480) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864357) (lf 963880277192015912) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 1130481580922486792) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724904574675183108148) (lf 9076536752677232869390) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 945853788350218387) (lf 14227767363) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 94905178124558540946620442) (lf 9298167914032467279916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (node (lf 70926889525345) (lf 9002749780780306956310) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 532511) (lf 12886081600) (lf 532511) (lf 532511)) (node (lf 1728707) (lf 116560312827956) (lf 1728707) (lf 1728707)) (node (lf 7986864231) (lf 1130538762238869612) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 8707755005684329529380) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3244417) (lf 1153052355081388100) (lf 7158066364012550996100)) (node (lf 1062944631225090188) (lf 131951999451166) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510207049) (lf 1135019264605536332) (lf 6510207049) (lf 6510207049)) (node (lf 110621361578709332567638062) (lf 9445777875628221857800) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 95117487743115) (lf 864790088998453300) (lf 95117487743115) (lf 95117487743115)) (node (lf 6936804533563976614036) (lf 1008922871206674472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973401673) (lf 1130485979237498892) (lf 5973401673) (lf 5973401673)) (node (lf 140204310323415) (lf 8781623034677966864398) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145171) (lf 17046683715) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 7527136368864564609070) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564942040) (lf 1130522264866586662) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564759124345024) (lf 1044917583901917206) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 125906229502117) (lf 14228258900) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044231) (lf 7896125297933001785398) (lf 127008023044231) (lf 127008023044231)) (node (lf 9076870068535266164902) (lf 7969660047360073564168) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3457357) (lf 9003083054849314373668) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11074183301) (lf 1335440) (lf 9445840978799563292776) (lf 11074183301)) (node (lf 131403384938639) (lf 1135001672419213352) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 139651667968076) (lf 14430134419) (lf 14430134419)) (node (lf 7584211053) (lf 828739301813977100) (lf 7584211053) (lf 7584211053))) (node (node (lf 43433863667727) (lf 13087801408) (lf 43433863667727) (lf 43433863667727)) (node (lf 135802102669491) (lf 7895990184446622285868) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810643) (lf 1130494775464869902) (lf 1810643) (lf 1810643)) (node (lf 70926889558125) (lf 9002686729286012026900) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 729111) (lf 105562780467240) (lf 729111) (lf 729111)) (node (lf 8523341871) (lf 918829986730311726) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 138001997414468) (lf 1876131) (lf 1876131)) (node (lf 3211535) (lf 8781713111068560949270) (lf 3211535) (lf 3211535))) (node (node (lf 1035927981531652258) (lf 7084324430306089467934) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 131957033566408) (lf 6789140484234552836104) (lf 131957033566408) (lf 131957033566408)) (node (lf 3539291) (lf 9445705834526858215462) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134610055) (lf 954849988058832926) (lf 10134610055) (lf 10134610055)) (node (lf 7583834153) (lf 900819985864507432) (lf 7583834153) (lf 7583834153)) (node (lf 134704738771093) (lf 8855446079352376918102) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419347177) (lf 9445399576558056931342) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 783713206245908618) (lf 13690830915) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1515577) (lf 7822320301741961707564) (lf 1515577) (lf 1515577)) (node (lf 8389369933) (lf 1130531059751780372) (lf 8389369933) (lf 8389369933)) (node (lf 115457101795695841518534718) (lf 8560181044298291658772) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684796045) (lf 11678122030) (lf 12684796045) (lf 12684796045)) (node (lf 1056833) (lf 9298167915131978907694) (lf 1056833) (lf 1056833)) (node (lf 7315693605) (lf 1130538759688732742) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 9076545771971115532324) (lf 3211559) (lf 3211559))) (node (node (lf 7046766629) (lf 7379517371482252951582) (lf 7046766629) (lf 7046766629)) (node (lf 118760746303624) (lf 8855446067257749012544) (lf 118760746303624) (lf 118760746303624)) (node (lf 68726792233005) (lf 9445480638052814864392) (lf 68726792233005) (lf 68726792233005)) (node (lf 3244397) (lf 9002902921859335503928) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 1098987168514752580) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 8855355976573503766558) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472097464460) (lf 7896161336625625464904) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298226494919463764140) (lf 8707754990291166740488) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9597722763) (lf 900827139401121836) (lf 9597722763) (lf 9597722763)) (node (lf 93091568025198314593337364) (lf 1144024264971190312) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 74771354312712) (lf 119311441649815) (lf 119311441649815)) (node (lf 1135041812513980596) (lf 8560036925811680657422) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14295408787) (lf 14362894422) (lf 14295408787) (lf 14295408787)) (node (lf 2056381) (lf 139649520484396) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 137999715696676) (lf 15101321431) (lf 15101321431)) (node (lf 14167680482238421401696) (lf 8560036930209727168534) (lf 14167680482238421401696) (lf 14167680482238421401696))) (node (node (lf 303139) (lf 1080973871396290632) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 9298239976024551850036) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 1153059509289091182) (lf 7986798631) (lf 7986798631)) (node (lf 3178821) (lf 9445624768634053771300) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2483101701) (lf 107214061830190) (lf 8707908146763358076998) (lf 2483101701)) (node (lf 1433647) (lf 139648580960286) (lf 1433647) (lf 1433647)) (node (lf 7583932489) (lf 116561923440716) (lf 7583932489) (lf 7583932489)) (node (lf 140203907735727) (lf 9445795890026731372552) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 9731940485) (lf 918834384642531382) (lf 9731940485) (lf 9731940485)) (node (lf 9002857884217955877012) (lf 1080987063388209192) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509781) (lf 137998105083916) (lf 123709622509781) (lf 123709622509781)) (node (lf 1144050111280365750) (lf 9076842997451894620174) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 118209782145159) (lf 819742003264143390) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 8265006131814288850990) (lf 12685058221) (lf 12685058221)) (node (lf 140752589668568) (lf 1130537658029604902) (lf 140752589668568) (lf 140752589668568)) (node (lf 3318163) (lf 7969885235038023893014) (lf 3318163) (lf 3318163))) (node (node (lf 1026919682161262724) (lf 16912613500) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 12214452278) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960349040680) (lf 9002677715489687502856) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3342673) (lf 9002839861568947552294) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2617319431) (lf 138551552508028) (lf 2617319431) (lf 2617319431)) (node (lf 1071952929991475342) (lf 95662746484776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 46734814781461) (lf 1080981565829988430) (lf 46734814781461) (lf 46734814781461)) (node (lf 7584194665) (lf 9445561705045130936332) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961593105864873598986) (lf 1144021520621748288) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 101717107859607) (lf 7527082324569524437036) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1130522263255973902) (lf 1827019) (lf 1827019)) (node (lf 114852675792889672658288700) (lf 7305649324896429572116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 172041) (lf 1179688) (lf 172041) (lf 172041)) (node (lf 12953575583) (lf 112161863598126) (lf 12953575583) (lf 12953575583)) (node (lf 1892515) (lf 138004279394372) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 9003083047152732979222) (lf 3375385) (lf 3375385))) (node (node (lf 2751782949) (lf 94568603549726) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745221) (lf 1008911876090347584) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726091) (lf 8560027915313891016712) (lf 15906726091) (lf 15906726091)) (node (lf 3195235) (lf 9076861025044543668262) (lf 3195235) (lf 3195235)))) (node (node (node (lf 13355901063) (lf 10603749406) (lf 13355901063) (lf 13355901063)) (node (lf 3691421747) (lf 900825483422728232) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364884) (lf 139652339056726) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140753663541480) (lf 8781325797102559870990) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 79724123619464) (lf 1144026463994478659) (lf 79724123619464) (lf 79724123619464)) (node (lf 35737953542185) (lf 7896125292435443646508) (lf 35737953542185) (lf 35737953542185)) (node (lf 1843421) (lf 1153059503249293332) (lf 1843421) (lf 1843421)) (node (lf 9445881521099734106334) (lf 8707908119275567382548) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14765490324) (lf 98965710815284) (lf 14765490324) (lf 14765490324)) (node (lf 1153027620231151800) (lf 139649654702126) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906709733) (lf 1130534362850115672) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 7969822192339821985828) (lf 3457325) (lf 3457325))) (node (node (lf 3825541129) (lf 8855256897381701435422) (lf 3825541129) (lf 3825541129)) (node (lf 5302231115) (lf 131954281152576) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873101) (lf 8560117987306438590472) (lf 132507057873101) (lf 132507057873101)) (node (lf 3244399) (lf 8781623057767711047736) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1597573) (lf 3506557) (lf 1062968266563715140) (lf 1597573)) (node (lf 130303739125925) (lf 1008893184392675358) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989319) (lf 131954818023496) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574799) (lf 9445624753240890982408) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624270987) (lf 1080971124496269356) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 1080976068271767592) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061571270) (lf 1130531058946473992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041811574325428) (lf 7969822180245194080270) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 954862087049461892) (lf 1135030259721961539) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1466539) (lf 7084369475098456277038) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 1130533259848810532) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904033) (lf 7305739397988488773654) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1400995) (lf 1080976070419546188) (lf 1400995) (lf 1400995)) (node (lf 98531217821735768226848834) (lf 864791189248278582) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15638257863) (lf 6124958618387998687240) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 9002983975657512042532) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483200005) (lf 109960827043907) (lf 9445840960107865620550) (lf 2483200005)) (node (lf 7449468967) (lf 864785690750451752) (lf 7449468967) (lf 7449468967)) (node (lf 1513271052682756168) (lf 117661435084876) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 9372026984762366017710) (lf 9445408582657800060940) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 13758505101) (lf 918841539252813888) (lf 13758505101) (lf 13758505101)) (node (lf 65424767508519) (lf 16107044904) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008925627905638600) (lf 1130533258238197772) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 9372058511608756486326) (lf 9445795893325266255886) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 963870385950048390) (lf 1008893187614048286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 7527172397661583638574) (lf 16980091053) (lf 16980091053)) (node (lf 876647) (lf 1130512370469748792) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 9445624760937472376854) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120685952419553314) (lf 819741997224230942) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 48933166964805) (lf 9371954895824997842998) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960214593576) (lf 7969669054559328321544) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3473749) (lf 1153012772662444070) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764852231) (lf 878296495940796446) (lf 4764852231) (lf 4764852231)) (node (lf 4362461229) (lf 819754091852234792) (lf 4362461229) (lf 4362461229)) (node (lf 64327135043605) (lf 16107044942) (lf 64327135043605) (lf 64327135043605)) (node (lf 925805) (lf 8707836057283482812428) (lf 925805) (lf 925805))) (node (node (lf 87420906365063) (lf 13422362691) (lf 87420906365063) (lf 87420906365063)) (node (lf 105015642742935) (lf 9297969755648862617644) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056395) (lf 1130537656418992142) (lf 2056395) (lf 2056395)) (node (lf 9445872513900345131228) (lf 828743699860488212) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972860937) (lf 1008900884195442732) (lf 5972860937) (lf 5972860937)) (node (lf 17114325175) (lf 1080959575597367342) (lf 17114325175) (lf 17114325175)) (node (lf 8929278100447367282850) (lf 138005084799044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490079) (lf 6789149506826970382372) (lf 3490079) (lf 3490079))) (node (node (lf 3825541159) (lf 783713201815928862) (lf 3825541159) (lf 3825541159)) (node (lf 5973286921) (lf 1144019866924728384) (lf 5973286921) (lf 5973286921)) (node (lf 15772246187) (lf 9445471630853560107016) (lf 15772246187) (lf 15772246187)) (node (lf 3178857) (lf 1071957873766465592) (lf 3178857) (lf 3178857)))) (node (node (node (lf 4899282953) (lf 1144021518340046878) (lf 4899282953) (lf 4899282953)) (node (lf 16308936883) (lf 1008911876090232872) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254343) (lf 138553498501216) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577880275) (lf 6789140487533087719438) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948680) (lf 131954482479182) (lf 9731948680) (lf 9731948680)) (node (lf 106115288719541) (lf 963864884029276204) (lf 106115288719541) (lf 106115288719541)) (node (lf 1810637) (lf 137998776172566) (lf 1810637) (lf 1810637)) (node (lf 9408965512754617893054) (lf 6125057705276382412822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2080563215) (lf 918834389206007862) (lf 2080563215) (lf 2080563215)) (node (lf 140750441906360) (lf 105565196386356) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 1130534363923857512) (lf 15906676901) (lf 15906676901)) (node (lf 3375413) (lf 9002839860469435924516) (lf 3375413) (lf 3375413))) (node (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 139650862661696) (lf 1679437) (lf 1679437)) (node (lf 139104396091621) (lf 9076626821371245559816) (lf 139104396091621) (lf 139104396091621)) (node (lf 3482023) (lf 8781695115361749106744) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1153049056546455620) (lf 1597575)) (node (lf 130303739076749) (lf 116558836432926) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197523471) (lf 963882476215320652) (lf 61028197523471) (lf 61028197523471)) (node (lf 61030076637231) (lf 8707908112678497615880) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 9887797121270128132100) (lf 810743594935025710) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702591025317) (lf 117653516173352) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1130538755527983112) (lf 1777753) (lf 1777753)) (node (lf 69826975031351) (lf 9002839848374808018958) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5838921751) (lf 1135039055815114819) (lf 5838921751) (lf 5838921751)) (node (lf 8389140541) (lf 7896026214343152943150) (lf 8389140541) (lf 8389140541)) (node (lf 794713) (lf 1153059504323035172) (lf 794713) (lf 794713)) (node (lf 141304224686273) (lf 8781478923887937257494) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 88255274378863047984037892) (lf 123154966773838) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 900819986267308086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 5534689829625983565832) (lf 16040911015) (lf 16040911015)) (node (lf 3227975) (lf 8781695104366632828964) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10000343173) (lf 116557896908867) (lf 9003074085033454960744) (lf 10000343173)) (node (lf 131403384971431) (lf 963864884028997672) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 9298167931624653324364) (lf 5839167571) (lf 5839167571)) (node (lf 1144045712696983726) (lf 7969732107153134878732) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 112711552835717) (lf 963877535526600768) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 17046683688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159866671304) (lf 1153059502712422412) (lf 123159866671304) (lf 123159866671304)) (node (lf 2089211) (lf 675621312529612820) (lf 2089211) (lf 2089211))) (node (node (lf 3825393685) (lf 94567664025640) (lf 3825393685) (lf 3825393685)) (node (lf 4228309039) (lf 8855337970971087274030) (lf 4228309039) (lf 4228309039)) (node (lf 1892581) (lf 1130534360702631992) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 8707908120375079010326) (lf 3178765) (lf 3178765))) (node (node (lf 100617059360903) (lf 1008893184392364062) (lf 100617059360903) (lf 100617059360903)) (node (lf 7047028807) (lf 918839882334961728) (lf 7047028807) (lf 7047028807)) (node (lf 131957033582820) (lf 9002686722688942260232) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359067) (lf 9445624769733565399078) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9597689991) (lf 918821190502998046) (lf 9597689991) (lf 9597689991)) (node (lf 7583834159) (lf 954862082686615592) (lf 7583834159) (lf 7583834159)) (node (lf 102762974708232082422267924) (lf 117661971955796) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1056881) (lf 9076861010750892507148) (lf 1056881) (lf 1056881))) (node (node (lf 96217938911367) (lf 112163272900684) (lf 96217938911367) (lf 96217938911367)) (node (lf 9076653869361651925142) (lf 8855301941074556616748) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 891794094777991188) (lf 2089087) (lf 2089087))) (node (node (lf 729145) (lf 819750799357165614) (lf 729145) (lf 729145)) (node (lf 9371810785588483047582) (lf 116559910174766) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047258181) (lf 1130531063107223622) (lf 7047258181) (lf 7047258181)) (node (lf 3227941) (lf 8560036937906308562980) (lf 3227941) (lf 3227941))) (node (node (lf 57728185999399) (lf 7084360459103108497438) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502125705) (lf 8265105220901695832128) (lf 119310502125705) (lf 119310502125705)) (node (lf 68726792478765) (lf 7969741112153366380552) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309929) (lf 7969885253729721565240) (lf 3309929) (lf 3309929)))) (node (node (node (lf 79174032212100) (lf 5234819107) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 1144019866924613672) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 139654083887216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727329415253) (lf 8560027918612425900046) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 12013707411) (lf 138551552344142) (lf 12013707411) (lf 12013707411)) (node (lf 12886417590) (lf 116559775957036) (lf 12886417590) (lf 12886417590)) (node (lf 6510338127) (lf 1130531059885998102) (lf 6510338127) (lf 6510338127)) (node (lf 70927023841345) (lf 7969732112650693017622) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122056462221454) (lf 918839886764146752) (lf 122056462221454) (lf 122056462221454)) (node (lf 614467) (lf 112162266251316) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 1130534364192292972) (lf 7449944167) (lf 7449944167)) (node (lf 3424567) (lf 1044925280483311652) (lf 3424567) (lf 3424567))) (node (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 7315496973) (lf 8855355999663247949896) (lf 7315496973) (lf 7315496973)) (node (lf 139104396091565) (lf 1044909887320522760) (lf 139104396091565) (lf 139104396091565)) (node (lf 3162487) (lf 9003083065844430651448) (lf 3162487) (lf 3162487)))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 1044943972181000260) (lf 286725)) (node (lf 3020251173) (lf 7822338308443889827870) (lf 3020251173) (lf 3020251173)) (node (lf 129757137707210) (lf 1080973869248528456) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007368016167084) (lf 1152996279988027400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 109960827576452) (lf 138551552344104) (lf 109960827576452) (lf 109960827576452)) (node (lf 64325255864341) (lf 1080973869248479272) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 1130493675550572552) (lf 122610110881991) (lf 122610110881991)) (node (lf 139104664576181) (lf 9445471634152094990350) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 14228676692) (lf 1220629) (lf 1220629)) (node (lf 1564861) (lf 9371954890327439704108) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1153059503383511062) (lf 8523604047) (lf 8523604047)) (node (lf 70926889525313) (lf 9076536757075279380502) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 794655) (lf 1135012668878323776) (lf 794655) (lf 794655)) (node (lf 46734412128261) (lf 117659824472116) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449927751) (lf 1153059509154873452) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 8781541981979301953572) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 86871082819614) (lf 8560262136579375169606) (lf 1089541)) (node (lf 1062952877763674252) (lf 9298239963929923944478) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7583948873) (lf 7896161338824648720460) (lf 7583948873) (lf 7583948873)) (node (lf 110621361578709332299202606) (lf 8781713103371979554824) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 112709673787531) (lf 98961281540148) (lf 112709673787531) (lf 112709673787531)) (node (lf 9002857885867424759972) (lf 1080980466318344232) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1130493675819008012) (lf 6510288981) (lf 6510288981)) (node (lf 140204310192311) (lf 9002983963562884136974) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488007) (lf 17047249022) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 864786791201767470) (lf 12953559213) (lf 12953559213)) (node (lf 123709958095064) (lf 1130531060959739942) (lf 123709958095064) (lf 123709958095064)) (node (lf 1157564759124213952) (lf 1062931982679834646) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 810742502000967812) (lf 14362476630) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1035945575462789314) (lf 8855355989767643299894) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1908841) (lf 8559955857719852957704) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 828753595465138214) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1105927) (lf 1179715) (lf 9003083094431732973676) (lf 1105927)) (node (lf 131404458745999) (lf 819750793317302312) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309182611) (lf 1080980466318344270) (lf 16309182611) (lf 16309182611)) (node (lf 7584211049) (lf 8560117989505461846028) (lf 7584211049) (lf 7584211049))) (node (node (lf 9961448981879698046982) (lf 1135012667535679552) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 105015777091751) (lf 8264925065921484406828) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 1130504671069667342) (lf 1810635) (lf 1810635)) (node (lf 70926889558109) (lf 9445408587055846572052) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 3825393673) (lf 9664315432) (lf 3825393673) (lf 3825393673)) (node (lf 8523341855) (lf 7822338317239982850094) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 118753161936923) (lf 1925351) (lf 1925351)) (node (lf 3244303) (lf 9003074039953478221846) (lf 3244303) (lf 3244303))) (node (node (lf 1035923583015338118) (lf 7527046288075924013086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 9298077853035035983936) (lf 5973286981) (lf 5973286981)) (node (lf 7449976939) (lf 738665110243147784) (lf 7449976939) (lf 7449976939)) (node (lf 3318163) (lf 8707908129171172032550) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 963857187447791646) (lf 11208351879) (lf 11208351879)) (node (lf 1369155862459154472) (lf 963870381587218472) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 1098999269854716114) (lf 123159664394326) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1153054011731837160) (lf 6051207674188580175886) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 783713206245908614) (lf 13691805772) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3825655861) (lf 8855337969871575646252) (lf 3825655861) (lf 3825655861)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953199) (lf 9445624759837960749076) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832279693) (lf 1144009972528431150) (lf 14832279693) (lf 14832279693)) (node (lf 141300197744825) (lf 9371954891426951331886) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 1153059506604736582) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 9445480653445977653284) (lf 3227943) (lf 3227943))) (node (node (lf 31338833158153) (lf 7527091324072197799966) (lf 31338833158153) (lf 31338833158153)) (node (lf 127556839325832) (lf 123158187999296) (lf 127556839325832) (lf 127556839325832)) (node (lf 110016824881924623630630988) (lf 828737102790721544) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3309933) (lf 9076689898154307928120) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1107994367903711300) (lf 1106053)) (node (lf 59926403915789) (lf 112160789856286) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 116561655005256) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9298240007367613317292) (lf 8781541966586139164680) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 11476770955) (lf 918828892922937388) (lf 11476770955) (lf 11476770955)) (node (lf 93091568025198314593222676) (lf 112155421147176) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804250415255) (lf 137997836648456) (lf 135804250415255) (lf 135804250415255)) (node (lf 1135041812513849524) (lf 8781397854696597929998) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12147925125) (lf 15033720928) (lf 12147925125) (lf 12147925125)) (node (lf 1564851) (lf 7379508373079091216430) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 1130512369127571492) (lf 17114603743) (lf 17114603743)) (node (lf 14167680481138104336448) (lf 8781397859094644441110) (lf 14167680481138104336448) (lf 14167680481138104336448))) (node (node (lf 319523) (lf 13422952520) (lf 319523) (lf 319523)) (node (lf 97926681115943859833552900) (lf 138550545711156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 1153059509691744372) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 8560262117887677497380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 98965710725172) (lf 9445777909713082318918) (lf 4630585349)) (node (lf 3154468903) (lf 783720896249823272) (lf 3154468903) (lf 3154468903)) (node (lf 7584096333) (lf 9298113888429124780108) (lf 7584096333) (lf 7584096333)) (node (lf 140203773485231) (lf 9076870015751124008968) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 95117487743109) (lf 13087719478) (lf 95117487743109) (lf 95117487743109)) (node (lf 9002857885867424645268) (lf 15033172008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441764553) (lf 1130512367516958732) (lf 119311441764553) (lf 119311441764553)) (node (lf 1144050111280234678) (lf 9445777878926756741134) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 819742003734659206) (lf 864777999537930270) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548469) (lf 8855301942174068244526) (lf 1548469) (lf 1548469)) (node (lf 140752589652184) (lf 1130538757541249062) (lf 140752589652184) (lf 140752589652184)) (node (lf 3350935) (lf 8560181045397803286550) (lf 3350935) (lf 3350935))) (node (node (lf 8412526040113556504708) (lf 17046831230) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 8855401025763917086774) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807456308923179341512744) (lf 6789077433839769534472) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375445) (lf 891803990382641190) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4764803079) (lf 139647641436227) (lf 4764803079) (lf 4764803079)) (node (lf 1071961176664260750) (lf 963865983540641832) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327403610181) (lf 14362001486) (lf 64327403610181) (lf 64327403610181)) (node (lf 7584194665) (lf 972854491232108556) (lf 7584194665) (lf 7584194665))) (node (node (lf 9961593105864873598982) (lf 918844288233209928) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 135802102669479) (lf 8264952087519248678956) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1130531059349127182) (lf 2056415) (lf 2056415)) (node (lf 114852675792889672121417788) (lf 7969732111551181389844) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 466965) (lf 139647641436200) (lf 466965) (lf 466965)) (node (lf 17114341567) (lf 9298077843139431333934) (lf 17114341567) (lf 17114341567)) (node (lf 1990891) (lf 138004547862596) (lf 1990891) (lf 1990891)) (node (lf 3359007) (lf 9076870023447705403414) (lf 3359007) (lf 3359007))) (node (node (lf 31338833174565) (lf 9297933719155262193694) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166948361) (lf 1080969471202017344) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906726059) (lf 8707601867903835865096) (lf 15906726059) (lf 15906726059)) (node (lf 3228003) (lf 891813885987291192) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13356032135) (lf 13087522846) (lf 13356032135) (lf 13356032135)) (node (lf 7717969971) (lf 918839882200645672) (lf 7717969971) (lf 7717969971)) (node (lf 1098999269854716052) (lf 131956428636256) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 140753663525096) (lf 9076473702282449567758) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 79724123619464) (lf 116553870327875) (lf 79724123619464) (lf 79724123619464)) (node (lf 4362543157) (lf 8265060173910305767468) (lf 4362543157) (lf 4362543157)) (node (lf 14832804045) (lf 1130493676490096662) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 9445777882225291624468) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14765490316) (lf 1080962876280012852) (lf 14765490316) (lf 14765490316)) (node (lf 1153027620231151800) (lf 100067638165556) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1130537661385048152) (lf 16443580645) (lf 16443580645)) (node (lf 3178801) (lf 8560118002699601379364) (lf 3178801) (lf 3178801))) (node (node (lf 7046897705) (lf 100066161770526) (lf 7046897705) (lf 7046897705)) (node (lf 15772262603) (lf 9298239982621621616704) (lf 15772262603) (lf 15772262603)) (node (lf 132507057873069) (lf 8707691939896383438856) (lf 132507057873069) (lf 132507057873069)) (node (lf 3285391) (lf 9002983986652628320312) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1108004263508508740) (lf 1138823)) (node (lf 130303739125901) (lf 1080950779504345118) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 9372026963314640552008) (lf 7449731143) (lf 7449731143)) (node (lf 69826572574767) (lf 8560262102494514708488) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 13624500363) (lf 11544059948) (lf 13624500363) (lf 13624500363)) (node (lf 103916265447589) (lf 13690830888) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1130533257969762312) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023543) (lf 8560117990604973473806) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 1144037459110920259) (lf 1237015) (lf 1237015)) (node (lf 2056371) (lf 7379517380278345973806) (lf 2056371) (lf 2056371)) (node (lf 17114587295) (lf 1130534359360454692) (lf 17114587295) (lf 17114587295)) (node (lf 141304358904001) (lf 7969822184643240591382) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 1466531) (lf 13691387980) (lf 1466531) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 8265006136212335362102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257831) (lf 8559928836122088685576) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 9076770951952484466724) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630683653) (lf 112159850332227) (lf 9076861052532334362712) (lf 4630683653)) (node (lf 7449468943) (lf 900814488306286632) (lf 7449468943) (lf 7449468943)) (node (lf 1513271053890732108) (lf 9298122895628379537484) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 1080995317913796782) (lf 6789140486433576091660) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 112711552868493) (lf 105558351306816) (lf 112711552868493) (lf 112711552868493)) (node (lf 65424767508503) (lf 1135039055815114792) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687700) (lf 1130534357749841932) (lf 123159866687700) (lf 123159866687700)) (node (lf 1024123) (lf 9445804900524521013262) (lf 1024123) (lf 1024123))) (node (node (lf 963870386419851398) (lf 1080950781652107294) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2072765) (lf 900815588220796974) (lf 2072765) (lf 2072765)) (node (lf 942183) (lf 1130522266074546232) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 8781623039076013375510) (lf 3227913) (lf 3227913))) (node (node (lf 88859811084653856798556166) (lf 864777994169024542) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259987013) (lf 131953610063926) (lf 57729259987013) (lf 57729259987013)) (node (lf 132506789404873) (lf 8559964864919107715080) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408215) (lf 7969885243834116915238) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617434119) (lf 878301993499017246) (lf 2617434119) (lf 2617434119)) (node (lf 7583686701) (lf 864790088797028392) (lf 7583686701) (lf 7583686701)) (node (lf 102762974726248130400632900) (lf 1135039055815114830) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8657969257) (lf 8707908114877520871436) (lf 8657969257) (lf 8657969257))) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 135801968320663) (lf 7527136367765052981292) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126021967398977738) (lf 1130538755930636302) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 9445872513900345000124) (lf 7969822183543728963604) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 5973155861) (lf 1080958478233501740) (lf 5973155861) (lf 5973155861)) (node (lf 12819226783) (lf 11677581358) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 138005219033156) (lf 1876069) (lf 1876069)) (node (lf 3522847) (lf 747687702660694052) (lf 3522847) (lf 3522847))) (node (node (lf 2751782921) (lf 8855220868584682405918) (lf 2751782921) (lf 2751782921)) (node (lf 7047028745) (lf 8265096213702441074752) (lf 7047028745) (lf 7047028745)) (node (lf 9224444023324234301610) (lf 6789149491433807593480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211625) (lf 1098979471933341752) (lf 3211625) (lf 3211625)))) (node (node (node (lf 9740205152082650513412) (lf 107213926793256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12282388627) (lf 1080969471201902632) (lf 12282388627) (lf 12282388627)) (node (lf 48934106488855) (lf 139653010145376) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577880243) (lf 738668408778031118) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731932296) (lf 1335374) (lf 9731932296) (lf 9731932296)) (node (lf 105565532897460) (lf 1008900880974069804) (lf 105565532897460) (lf 105565532897460)) (node (lf 2072797) (lf 891795194289283094) (lf 2072797) (lf 2072797)) (node (lf 2105473) (lf 6789140491931134230550) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572064459407374) (lf 1080963975791640630) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1597507) (lf 109963242962996) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 1130537662458789992) (lf 16443547813) (lf 16443547813)) (node (lf 3391797) (lf 9076626836764408348708) (lf 3391797) (lf 3391797))) (node (node (lf 3154485291) (lf 7896071241543333707806) (lf 3154485291) (lf 3154485291)) (node (lf 6241755205) (lf 9372081002112122585152) (lf 6241755205) (lf 6241755205)) (node (lf 132507057823949) (lf 9445561702846107680776) (lf 132507057823949) (lf 132507057823949)) (node (lf 3195253) (lf 9003056044246666379320) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204363) (lf 3506559) (lf 1099008059235991620) (lf 1204363)) (node (lf 130304812884109) (lf 8855401012569777553438) (lf 130304812884109) (lf 130304812884109)) (node (lf 5302231113) (lf 1008918473160114252) (lf 5302231113) (lf 5302231113)) (node (lf 69826438094895) (lf 8781695088973470040072) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006484530044938) (lf 107214061289518) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 134702591025301) (lf 123151745400872) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348821) (lf 1153059502443986952) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798700558169410289718) (lf 9445561706144642564110) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 47832447049751) (lf 1135039060579942512) (lf 47832447049751) (lf 47832447049751)) (node (lf 4094074925) (lf 8264961095818015064110) (lf 4094074925) (lf 4094074925)) (node (lf 1056865) (lf 1130504672680280102) (lf 1056865) (lf 1056865)) (node (lf 141304224555201) (lf 9002839852772854530070) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 88255274414891845003001860) (lf 131951059927118) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023060679) (lf 7896107283534492270646) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781959) (lf 6789068426640514777096) (lf 16577781959) (lf 16577781959)) (node (lf 3293511) (lf 9076843009546522525732) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11074084997) (lf 123154966773827) (lf 9076861061328427384936) (lf 11074084997)) (node (lf 131403384971407) (lf 1008900880973791272) (lf 131403384971407) (lf 131403384971407)) (node (lf 14430150867) (lf 131955086458956) (lf 14430150867) (lf 14430150867)) (node (lf 1974385) (lf 9002749775282748817420) (lf 1974385) (lf 1974385))) (node (node (lf 13758734477) (lf 1008911876090257472) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 1144052852273938472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761939) (lf 1130485979371716622) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 7969669061156398088212) (lf 2056435) (lf 2056435))) (node (node (lf 5972877333) (lf 95667175669800) (lf 5972877333) (lf 5972877333)) (node (lf 4228309023) (lf 109962840309806) (lf 4228309023) (lf 4228309023)) (node (lf 1925349) (lf 1130537659237564472) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 9003056025554968707094) (lf 3195149) (lf 3195149))) (node (node (lf 127005875364007) (lf 1080950779504033822) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528713) (lf 7896125303430559924288) (lf 4899528713) (lf 4899528713)) (node (lf 1080992019110461640) (lf 9076473698983914684424) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3391835) (lf 8560262118987189125158) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134560903) (lf 918841536971112478) (lf 10134560903) (lf 10134560903)) (node (lf 4362444841) (lf 1008905279020367912) (lf 4362444841) (lf 4362444841)) (node (lf 102762974726248130400518164) (lf 8855446078252865290324) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507192107241) (lf 9445795892225754628108) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6420178585566483398790) (lf 954875276826345539) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9076626847213796245654) (lf 105564659515436) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389402717) (lf 137998641954836) (lf 8389402717) (lf 8389402717)) (node (lf 70927023792239) (lf 1044916484390289428) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 5973155849) (lf 864786795630952494) (lf 5973155849) (lf 5973155849)) (node (lf 1581121) (lf 117659421818926) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1130533262130511942) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8707610890496253411364) (lf 3309861) (lf 3309861))) (node (node (lf 57727112241161) (lf 7527082316872943042590) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147913) (lf 117660629778496) (lf 128106595147913) (lf 128106595147913)) (node (lf 68727060930637) (lf 8560036922513145774088) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342697) (lf 8560181064089500958776) (lf 3342697) (lf 3342697)))) (node (node (node (lf 900799099506311300) (lf 116561319460904) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1482805) (lf 918844280247222312) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 9372081028500401651824) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329169461) (lf 8707601871202370748430) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 139646433083459) (lf 14161191059) (lf 14161191059)) (node (lf 12886417588) (lf 117659287601196) (lf 12886417588) (lf 12886417588)) (node (lf 8523620447) (lf 1130533258909286422) (lf 8523620447) (lf 8523620447)) (node (lf 70927023743073) (lf 8560027923010472411158) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 122058542669974) (lf 954868683783176256) (lf 122058542669974) (lf 122058542669974)) (node (lf 680003) (lf 9298077846437966217268) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 1130537662727225452) (lf 7986815079) (lf 7986815079)) (node (lf 3506487) (lf 1153011673150816292) (lf 3506487) (lf 3506487))) (node (node (lf 11745452171) (lf 9298023791147809767454) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 112163608428616) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 1062924286098440200) (lf 132507057627309) (lf 132507057627309)) (node (lf 3252619) (lf 9076870042139403075640) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 1062958370958917700) (lf 90119)) (node (lf 3020201997) (lf 7896125284738862252062) (lf 3020201997) (lf 3020201997)) (node (lf 120960038027404) (lf 13422411848) (lf 120960038027404) (lf 120960038027404)) (node (lf 8855504637150434525356) (lf 7969885227341442498568) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1138699) (lf 864785690951942188) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 13422362664) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 1130494775062216712) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664461493) (lf 7305658328797149446158) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 1135023662652096579) (lf 5704687637) (lf 5704687637)) (node (lf 1548467) (lf 131952938975276) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1130494776941264932) (lf 6375989279) (lf 6375989279)) (node (lf 70926889394241) (lf 9445471638550141501462) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6510092319) (lf 1144019868133081152) (lf 6510092319) (lf 6510092319)) (node (lf 97926681115943860034904130) (lf 123157382692916) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449927719) (lf 1130537662861443182) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 9002902910864219226148) (lf 3350935) (lf 3350935)))) (node (node (node (lf 872488965) (lf 107212988088350) (lf 8707836089169320017990) (lf 872488965)) (node (lf 8707709974640019669132) (lf 9372026940224896368670) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7584096335) (lf 8265096220299510841420) (lf 7584096335) (lf 7584096335)) (node (lf 132507192090799) (lf 9003074032256896827400) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 11610988683) (lf 12080144436) (lf 11610988683) (lf 11610988683)) (node (lf 9002857885867424759956) (lf 14227767336) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 1130494775330652172) (lf 5973385289) (lf 5973385289)) (node (lf 135805189939383) (lf 8707908115977032499214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532423) (lf 1144052856904466556) (lf 118208171532423) (lf 118208171532423)) (node (lf 1581245) (lf 7822284274044454305838) (lf 1581245) (lf 1581245)) (node (lf 1153045214564942040) (lf 1130533259983028262) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 1107967979624628246) (lf 3162371) (lf 3162371))) (node (node (lf 1026919682631049378) (lf 15033565280) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 963880284776317062) (lf 112162400469046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129453998121) (lf 8707529810309797806088) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211601) (lf 8560118003799113007142) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1006706695) (lf 1597584) (lf 9076870070726705397868) (lf 1006706695)) (node (lf 855780147877691534) (lf 900815587817930792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 14227767374) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7584211049) (lf 8707691942095406694412) (lf 7584211049) (lf 7584211049))) (node (node (lf 9961593097067773902854) (lf 1135014321366990912) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 105015777091735) (lf 95669054717996) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 137998239301646) (lf 2056413) (lf 2056413)) (node (lf 70926889558077) (lf 6125057704176870785044) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 5972877321) (lf 116557896908840) (lf 5972877321) (lf 5972877321)) (node (lf 12953575607) (lf 7896125293534955274286) (lf 12953575607) (lf 12953575607)) (node (lf 1990887) (lf 118755510911044) (lf 1990887) (lf 1990887)) (node (lf 3293455) (lf 9076861016248450646038) (lf 3293455) (lf 3293455))) (node (node (lf 1035927981061849222) (lf 8264916051025648255006) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7047028805) (lf 9371864829330008408128) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133265261412394) (lf 7305649318299359805448) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3514795) (lf 9076843010646034153510) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355835527) (lf 963877533244899358) (lf 13355835527) (lf 13355835527)) (node (lf 1369155863667130408) (lf 1008906378532012072) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 990910679573217428) (lf 131955757547606) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132507124990184) (lf 6124994650483552600078) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 783713206178758790) (lf 1135019264605519939) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362543159) (lf 109962706092076) (lf 4362543159) (lf 4362543159)) (node (lf 15101305037) (lf 1130534358286712852) (lf 15101305037) (lf 15101305037)) (node (lf 141304358887615) (lf 9002983966861419020308) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12617678988) (lf 864790094165835828) (lf 12617678988) (lf 12617678988)) (node (lf 141300197728441) (lf 131953073193006) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564517) (lf 1130531064315183192) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 828752495953510436) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999397) (lf 819741998834958366) (lf 57728185999397) (lf 57728185999397)) (node (lf 1044953874296258696) (lf 9298167925027583557696) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 110016382146554406048989228) (lf 7305739390291907379208) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3342701) (lf 9445624779629170049080) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1153030364848504900) (lf 1138821)) (node (lf 90673421238057828838834188) (lf 9298077834343338311710) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 129757137707148) (lf 117661166649416) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 9002902895471056437256) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 918841537910636588) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 954875276826345512) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1130512367248523272) (lf 118211661586583) (lf 118211661586583)) (node (lf 1103514964915290292) (lf 9445480641351349747726) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (node (lf 1564843) (lf 8264952088618760306734) (lf 1564843) (lf 1564843)) (node (lf 15101321375) (lf 1130522264732368932) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002337) (lf 9445480645749396258838) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1351843) (lf 1135017066924834888) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 139650057355316) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1153059509825962102) (lf 16040927463) (lf 16040927463)) (node (lf 3227973) (lf 8707836070477622345764) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2483134469) (lf 105562780491840) (lf 9003074066341757288518) (lf 2483134469)) (node (lf 4228243495) (lf 810742494416699432) (lf 4228243495) (lf 4228243495)) (node (lf 7584096329) (lf 9371900864724097204300) (lf 7584096329) (lf 7584096329)) (node (lf 140203773452463) (lf 9445804897225986129928) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112709673787525) (lf 900827140743299136) (lf 112709673787525) (lf 112709673787525)) (node (lf 1499191) (lf 1135030259721961512) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 1130522263121756172) (lf 123709622509769) (lf 123709622509769)) (node (lf 1112522164304265398) (lf 9003074035555431710734) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 963857191810515078) (lf 918821195066474526) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 105564793733166) (lf 16980091061) (lf 16980091061)) (node (lf 843877) (lf 1153059504457252902) (lf 843877) (lf 843877)) (node (lf 3449251) (lf 8781541974282720559126) (lf 3449251) (lf 3449251))) (node (node (lf 1368103) (lf 774706000279437342) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 13282128667113555558440) (lf 675614715459846152) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391829) (lf 972868784883269670) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543626759) (lf 139651064135806) (lf 1543626759) (lf 1543626759)) (node (lf 1071961176664227982) (lf 1008901980485435432) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 48933972254741) (lf 1135024762163740750) (lf 48933972254741) (lf 48933972254741)) (node (lf 8657969261) (lf 1152998479011282956) (lf 8657969261) (lf 8657969261))) (node (node (lf 87420906365067) (lf 109964249645128) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802102669463) (lf 8855247897879028072492) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 8560027921910960783380) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 729109) (lf 783720902826508332) (lf 729109) (lf 729109)) (node (lf 12819292335) (lf 9371864819434403758126) (lf 12819292335) (lf 12819292335)) (node (lf 1925315) (lf 138004682096708) (lf 1925315) (lf 1925315)) (node (lf 3408159) (lf 9445804904922567524374) (lf 3408159) (lf 3408159))) (node (node (lf 22542605918217) (lf 7084333437505344225310) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 12885540928) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 9002749773083725561864) (lf 16040943819) (lf 16040943819)) (node (lf 3309923) (lf 1044936275599589432) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1122313) (lf 1134993975838007326) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 105558351282216) (lf 12282405043) (lf 12282405043)) (node (lf 1761367) (lf 9298240000213807661152) (lf 1761367) (lf 1761367)) (node (lf 7986913395) (lf 9445408583757311688718) (lf 7986913395) (lf 7986913395))) (node (node (lf 79724123619464) (lf 116561319460942) (lf 79724123619464) (lf 79724123619464)) (node (lf 3825639465) (lf 8855355984270085161004) (lf 3825639465) (lf 3825639465)) (node (lf 1810645) (lf 1130494776001740822) (lf 1810645) (lf 1810645)) (node (lf 9445881521099733975230) (lf 9003074038853966594068) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 120958896734348) (lf 12080775220) (lf 120958896734348) (lf 120958896734348)) (node (lf 140750441922748) (lf 7527136372163099492404) (lf 140750441922748) (lf 140750441922748)) (node (lf 15638241445) (lf 1153059507812696152) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 8707691955289546227748) (lf 3211569) (lf 3211569))) (node (node (lf 7046766601) (lf 7527136360068471586846) (lf 7046766601) (lf 7046766601)) (node (lf 13758980235) (lf 9372026958916594040896) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 8781478916191355863048) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309935) (lf 9076770962947600744504) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1153040260453302340) (lf 1204359)) (node (lf 103915460010125) (lf 10603839518) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302181903) (lf 138551887888456) (lf 5302181903) (lf 5302181903)) (node (lf 62129856700463) (lf 8781623031379431981064) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 909820592747806859) (lf 11543273516) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103916265447573) (lf 1135019264605519912) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1130534357481406472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 69826975260759) (lf 8707691943194918322190) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3691241495) (lf 16107044931) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 7527091332868290822190) (lf 2056363) (lf 2056363)) (node (lf 1843297) (lf 1130537657895387172) (lf 1843297) (lf 1843297)) (node (lf 141304358772929) (lf 8560117995003019984918) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 29140078370853) (lf 1135019265948090444) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 105565330604086) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 8707502788712033533960) (lf 16577847527) (lf 16577847527)) (node (lf 3162439) (lf 9445705833427346587684) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4630814725) (lf 9664315459) (lf 9076870059731589120088) (lf 4630814725)) (node (lf 61026049777679) (lf 918828887084204072) (lf 61026049777679) (lf 61026049777679)) (node (lf 1513271053890732104) (lf 8855446073854818779212) (lf 1513271053890732104) (lf 1513271053890732104)) (node (lf 1144046262788374702) (lf 738667309266403340) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11610988677) (lf 107215269249088) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 1144046255204073512) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647496) (lf 1130537656284774412) (lf 119311374647496) (lf 119311374647496)) (node (lf 1040507) (lf 9445840929321540042766) (lf 1040507) (lf 1040507))) (node (node (lf 188437) (lf 10604380190) (lf 188437) (lf 188437)) (node (lf 1564735) (lf 7822320302841473335342) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1130531062167699512) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 9002983967960930648086) (lf 3293449) (lf 3293449))) (node (node (lf 88859811120682653817520134) (lf 918821190502776862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 138550679928886) (lf 40136939708425) (lf 40136939708425)) (node (lf 132506789388489) (lf 8707538817509052563464) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424599) (lf 8560181054193896308774) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4764917767) (lf 864777994370547742) (lf 4764917767) (lf 4764917767)) (node (lf 4362461225) (lf 900818886352863272) (lf 4362461225) (lf 4362461225)) (node (lf 102762089264516544363790356) (lf 16912449614) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8657969257) (lf 9445777877827245113356) (lf 8657969257) (lf 8657969257))) (node (node (lf 96217938927759) (lf 1135017065582231619) (lf 96217938927759) (lf 96217938927759)) (node (lf 7010591510958326464662) (lf 7822284272944942678060) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810525) (lf 1130493676355878932) (lf 1810525) (lf 1810525)) (node (lf 9445872513899808129212) (lf 8707691946493453205524) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 466953) (lf 11543904300) (lf 466953) (lf 466953)) (node (lf 17114325167) (lf 1135002771931119662) (lf 17114325167) (lf 17114325167)) (node (lf 7315726437) (lf 140754333728836) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 7305658340891777351716) (lf 3178789) (lf 3178789))) (node (node (lf 7046766631) (lf 95668115193886) (lf 7046766631) (lf 7046766631)) (node (lf 57730333745161) (lf 116561118134336) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941613) (lf 747672309497905160) (lf 1941613) (lf 1941613)) (node (lf 3228009) (lf 1107986671322300472) (lf 3228009) (lf 3228009)))) (node (node (node (lf 110510650499207) (lf 109964249595944) (lf 110510650499207) (lf 110510650499207)) (node (lf 16308953267) (lf 12885426216) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254295) (lf 9372081019704308629600) (lf 65426915254295) (lf 65426915254295)) (node (lf 9224480056519836713138) (lf 7305649321597894688782) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1543675923) (lf 639043) (lf 1543675923) (lf 1543675923)) (node (lf 105565532897460) (lf 11543363628) (lf 105565532897460) (lf 105565532897460)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 70927023841393) (lf 738672806824542230) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 105014031999119) (lf 12214992950) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 8265060178308352278580) (lf 565315) (lf 565315)) (node (lf 1099008067021611172) (lf 1130538761970434152) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3424565) (lf 891802890871013412) (lf 3424565) (lf 3424565))) (node (node (lf 11745468587) (lf 8265006123018195828766) (lf 11745468587) (lf 11745468587)) (node (lf 7315497029) (lf 918844280381472840) (lf 7315497029) (lf 7315497029)) (node (lf 132507057823917) (lf 891787497708224520) (lf 132507057823917) (lf 132507057823917)) (node (lf 3277173) (lf 9445777902016500924472) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597579) (lf 3539327) (lf 1108015258624950340) (lf 1597579)) (node (lf 846771849111306380) (lf 117658348077086) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510207053) (lf 1080976068271784012) (lf 6510207053) (lf 6510207053)) (node (lf 110621361578709332567834702) (lf 9003056017858387312648) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1207006484530044932) (lf 11678277678) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 103915996881045) (lf 131948912164904) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 1130481581190922252) (lf 5973401685) (lf 5973401685)) (node (lf 140204310421719) (lf 1152999578522910734) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488019) (lf 16912449603) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 100067235512366) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490649) (lf 137999849914406) (lf 141302345490649) (lf 141302345490649)) (node (lf 141303419248833) (lf 9076626829067826954262) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 88255274414894044026257412) (lf 1179726) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 118210990497927) (lf 109963377180726) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577781927) (lf 666607516205088776) (lf 16577781927) (lf 16577781927)) (node (lf 3342663) (lf 9445777891021384646692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10000375941) (lf 131951059927107) (lf 9445795942803289505896) (lf 10000375941)) (node (lf 105015105872015) (lf 1080958476085461032) (lf 105015105872015) (lf 105015105872015)) (node (lf 14295916691) (lf 9298239989218691383372) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 747674508521160716) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7527046280383705464964) (lf 12886237248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101717107957927) (lf 6641611587432091074604) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 738668406630473742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2056427) (lf 8707538824106122330132) (lf 2056427) (lf 2056427))) (node (node (lf 188425) (lf 98965710602280) (lf 188425) (lf 188425)) (node (lf 8523341879) (lf 9298059828740921819182) (lf 8523341879) (lf 8523341879)) (node (lf 1990885) (lf 1153059505665212472) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 9076843001849941131286) (lf 3244301) (lf 3244301))) (node (node (lf 127005338427527) (lf 10603528222) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 8265060184905422045248) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108541542600) (lf 9445408580458776805384) (lf 128108541542600) (lf 128108541542600)) (node (lf 3440987) (lf 8781623047872106397734) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208302727) (lf 86866653634590) (lf 11208302727) (lf 11208302727)) (node (lf 7583670313) (lf 12080021544) (lf 7583670313) (lf 7583670313)) (node (lf 119311307530389) (lf 123159530176596) (lf 119311307530389) (lf 119311307530389)) (node (lf 141303419363565) (lf 9445804899425009385484) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 711647915559436422) (lf 1008918473160097859) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9076653869361651826838) (lf 7527172396562072010796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820749) (lf 1130512368053829652) (lf 6241820749) (lf 6241820749)) (node (lf 115457138711704186634616894) (lf 1098959680724041748) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10330573028832359645192) (lf 95667175931950) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 532537) (lf 8855446057362144362542) (lf 532537) (lf 532537)) (node (lf 7852630117) (lf 1130534361642156102) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 8781397866791225835556) (lf 3326245) (lf 3326245))) (node (node (lf 3825541157) (lf 8264952079822667284510) (lf 3825541157) (lf 3825541157)) (node (lf 128107668906121) (lf 9298122889031309770816) (lf 128107668906121) (lf 128107668906121)) (node (lf 68727060930605) (lf 8707610875103090622472) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506539) (lf 8707755016679445807160) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 131948911853603) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412517) (lf 109956397858856) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441748167) (lf 139654889193596) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798484) (lf 8781388847497343172622) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013723795) (lf 139651063988302) (lf 12013723795) (lf 12013723795)) (node (lf 516147) (lf 8855446056262632734764) (lf 516147) (lf 516147)) (node (lf 6376054863) (lf 1130534358420930582) (lf 6376054863) (lf 6376054863)) (node (lf 70927023743041) (lf 8707601875600417259542) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 122058542669966) (lf 1008911879311720512) (lf 122058542669966) (lf 122058542669966)) (node (lf 1630403) (lf 1080962874132250676) (lf 1630403) (lf 1630403)) (node (lf 7047274567) (lf 1108015258624950299) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 7969885242734605287460) (lf 3359035) (lf 3359035))) (node (node (lf 15772016811) (lf 900806792127774750) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939107644646129676) (lf 9298077857433082495048) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127590605) (lf 1071931485487398920) (lf 139104127590605) (lf 139104127590605)) (node (lf 3277175) (lf 9445831945212029468728) (lf 3277175) (lf 3277175)))))))
set_option maxRecDepth 524288 in
private def p29819 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x475e1bf859307ba0ea28eac1912111474e2348c0c88db00ec03d446988d2130c23651d1864a087a8e7c7450f3547362778168a39714f431a51c98b2216ea8e3c313048d471601c8080a38706d41339101a2021d828e0c309048d46fe1a382d7060e0da28dec2b1036d46ee24682cf026146e614e84630d1d0a4614b8291063146de2e285e6a2bf164c1bf83d922bd46d611580e0a31346243ce51b3809a46523e5c8070f9614e23c9c61718f51cae39587928ff720143fd5123831a012c2c59122a36308cc31051af859a071a8d6c377005a0e2a8d5c5c90c6946a632e858f0c69469e8bc8602a34b07fc18c510ba2161e328d1c02d22ed46860c6858b056e06da8cfc18d0b1a06da8cec5952195466e0c881c6a33308c40da5197810e008a8cac3790b1211cc1cc519386b2464628a817ca31f1f6c2d7516ba2d61da28c6c463053a044a8c5c6ad0d5e165c86a51898f8a1d9a8bfc79d22fe16a28c3c4cb080946162cb86b32307153431d4487890e120c26a5181a2fa16ba8bfc7c50fb545f687387d2a2f708cc0da51798a9a1a228bbc3770aca11341c55175a212099a8b9c06d215145c621e8496a2df113c1c5516d856e45628b5c7870fba16aa8b4c58908f20e6239bc7c50e6d459e02e808085bf167403083aa85bb0b7418682dea2cb00e4074909ca2c715b42df4033831600ca8acc18d22b145863b287458ffa1d128afc48b07554576008800d0259456e006812ea2b3160402a81b6874b0dfc1d2515787be020a156c06707510aa615683070551455627291538a161492844c06d2111454624483a4826b04d43838701157904d655786fb156104c609a80170261453e175914aa29b063c02081a4a2970bc45b9469389ca12c4292468d8d2614fc346460d803a02a431c46098c1a14f4304514989d21c64294476b8fe61daa8a3c5250a1a1c8c29551458afe16ba8a1c3052283143c0bf513f85920b0c18c513d869e0b5a89dc0f9025d44e629d853d0c6544de35d80e4a26b1e1c3ee513381f2044a897c08b01c1427604580be8d631aec35c87248d5b1ab42a386b0a0cf419c26a481f821644ba296c349213914ae29684c10a551e1640f83030f121e12898c2b910361dee401877aa25f13bc0b5512d8d561aa416a8494a257143c29247f5900e1fd2894c08b01bd449e3728630a24b064c0fc8022a1fb013487e5123856606da890c34906d1006600c8552a23f163488ec379072d446e1bc805907311fde3f687f6a23309bc18c51178322166c2a951158c6e1cc2889c1010906111a888c0f10105443e2cd805f0389443603a87598eb2442e4038732a2131f5c3b8c7fd0ee1441e2d69105836a440e31b87d2a20320143b650ffa1ce1e9287ec379072e01d43cb88050e6143ee1ea83bb191d43e60fb8246928b109c4a250f79a7a0a0467450f588aa43ce40787b190061ec2878c5530d7a19cc26a50ef8b1e16ea876c18b2106067a875c377071143a61bc8392a1cf20143cb50e58566298a0cdc18b0335438e02e807c9d73052c09f81571d7124a60b98928a1c3126425b46c98d6a0c7c36450df86ee156c1e3838880670a042ae8033033943762ad83cb0b5d436e28a83590de1436635d85110d4a1bba86bc3210bc61b3236bc6bb069a143438b86ef0b2e0ca427486d70b920dca86ac50d0d761c5c63bc34d0de131c66388be917c61bdc5f34c7198ee31c437d8c6e98ef1bfc3828c76a1a713c436b43738d721b5436b86710ae2154a1b8c18f007a15d414d81aa810b0dcc1828370810702140068082a1a3017404150cf8b9e0fc21d6c06b06fe12442ce83aca19b15bc2de50cb83220b2c0e350c98c8e15ec2d850c78aba066a862c463096942ce2b685ba8013002400090b2a18709dc18c50c184de0b6285fc01d025d42f640287d28ff303e409946f38d761bca3f4c8050fd11cae39587f8a1771f143c950b9900e1d6285bc6710d5d42d62c990ae8ebf03ec18c472d8e5a1d7a859c55b0b5e42041c550b18126037a1d3c37f074d42be1bf83a8a15b16642d08248a1530dfc85450ab8b9218c20e4c6bb0392166c2cf86f2a15316841d450a78b3e071a852c1910391428e275904ea143043c0858022a13f1534345509d83ee093284dc59d21330dfc1d6509786fe16841d65095864e0dba849c78f0e7f1ff439f509186520dba3f1c7fd0fc5423e273840690471ff4411508d8d721b5a845c8070f1942262d081c68f731f1c3dc472f8e5e1eda3bec7b90f8e1df2843c4f3210b0c9c0b650838f261f143ae505189e6414283fc4f520fd1bb635d86eca1031e3440387d4a0ff0cd40b6507d8b92181283dc7771006203a2e1c1f7049117062e0853b0b8541e629d853d0c6141de2cb86aaa0eb20544045073864a0da2838c0b902d941be0c98195063141b60fb8224a0d70fbc26a506981b605fa833c10102f91dd64068774a0cb0e041c184d4a0c710ec23e506184de1f260fb832b063118e60b68169065a044a2dcc56d0b7118de402876081cb18dc2a2863881c7038c00a80e48e531ca43e48538a0bf0d5c1a48722a0bb03e4011480b901a202a82dc05b01bd1d3640b874ca0b320743a9c7c70ea5205640b8814a0af0c8c1b4505586560882829c5390fa620143e45051817a413e198816ca09b0fb42024c21984230f4825c41f18a53086213842d1841) (ReplayFast.packedGroup 6 0x498e20b8efb1de6146c9319232a2fb15fc32c911d22fa16ca925d24b1de5205e93a8816a497014477c8efd03ae492a951c35102f14a86138810296a32d4408e8b18a53f16448ef529d8322166c8cd8023253709d40815105a20a3db40eb8f52a53313cc0b44bf988a62fe277bcef907623bda94bc4e7080e4a562658524a4df1ea43c750c7a18e0184402926f1ef20f1c7c652938fa616ce2d9852f0b614a46287817aa51f146c7bf528d8832105c7c2528b80c20e9a944c06110094a1e28a8180a50b0fbc04b52839a1a1352940c1731df949fe0b98ef2a4fb459c888c039222149ee1fc90eaa4f343ac297911ca4ef39dc1d88e74a487490c7b452759f02075c7ab5273a1024982938d10324c149369268f81078e3dda937c3d1078a3dea931c5c10f3618f4931526da4c2156c01a87d52116483a40bcf811cee3d5c40b858124ca18dc3e992611eed49ae15787f8a4d3495c88f52678afe4472932c051046216040da52638f5210da930c55b0b59497e2cc83aaa4bb39ec1e38e74a4b715fc32c9259a23a495e87f8436a2c3014411881b522c2033292ac6590c923e6a929d189233d494620b8231011216348a7524f87f2437a926c3bb07623dea925c58d046244b6896911ea49315642d950718afe196483852478cb2194c7cc52458cc21702921c1ed1f0149068b48e7708323e1291fc0a1004548f60a68ecea47748cc2c68231225948e611891c2a46f1c7c042522581f244ec09991ef86a245028ccc4eb065a05b28b7c4eb02d145a620b84151cfd453e0649161036944b63cf8769036944160f681d31eb5435e2cd81c4a18f431c7bf83b11ef1431e1e283b91eed41c688e879b0f5210dc834c5170971205e32c8f80901b0abc09848078b420eaa402c5930755200e2cf912c8fff01a491247fd80b642ba225c58108951fce2ab91048f1b16043c641c9832207223f6c64323dd1f7e02591988fa30de48b447cf86ba453a3e6c18b218d1f1e35a90d68daf1b5c86a47c589e641c2367c6b50d9d06660c58198833f062c0cf419d831606721c3c377070d0e361bb838c82eb05840ba41b9831a06e21ccc379073106d60c681b4836706340d9478986aa41a2371c6b70dc51b7e35b86de8d971ad4365439586f20e521cdc37907351b3635a86cc8dc31adc3704787879645ba3aac7890ea91e0e3e387828e931e1c3a4479d8f8a1e723a3c7c50e8d1e8e3f987a28eef200c3bb4781901a1e02393c80d0e4d1e8640687a08f77205c3dd47c38fda1ffa3d4c7fd0f511cf6403873c8017201400545c78fbe171a29cc7d10a711f063e785388f7f1f3429c44bf8f8612fa3dec7bf097d1eee3dd84be8f071f0425f47818f7a12fa181c78306051c9e3c0830280171c9c00552358a9a1812919c58d00b248c620b911ca45f16641d251db80a6476a916c4eb225545562559154a33f01648cf51b3878246ca156c37f0559443e0c8910ea2270e0c889511f80b2447a867c381219d434e35c90d28067079c0195073869241ca63bc6bb18ed43362ca90cc8cef1af433b420183260802375c6bb0dd51bbe35d86ee8de31aec37841c5832207120e1c19103850fc61c083f0835b063c0d641ab831e06aa0d3c18f034d06a60c781a8838306440e045d58d7e175236ac6b90da91b4e35c86d287570dfc1d5427b832a09ea223c383088d06960c781a48db31ae436c50a780d2429a8fbc59d23ed4676034919ca1b30d4c86c50db8d76436a915c05300b239c2914c313061e0b62913c2f906460bea912c1910262035c0e043938afe0de48c08392a43b033c011438b87960e2a114c4ef022506de2c0818d243a06da111c223061208a2911c0612131488631f85a8a2df00d48b7444b83ae112a90fc0612413166485742df87b60dfc24482dea17b172430147618afe1d8485e9144a0c30d3c83041c780be0644887859b047609040e351f98b36197c31851bd84fa044a883c05f235d1da63c38768a20b07b48fc479783b646f23b0c18d06f21d843cb81b707320abc2378132838f071c3dbc2bf06311e360eb818d219208cc88244518b2e4822225c18d0466191c8834397a20616b21c5c03521ba42048b74389806a0de43ea87d3100e20143c6879707120e2c1cc839708a2112c27f83eb097e1edc23e521da20616ba853c19105aa429a90dc1ed150d48668be85aca42f0b3417d460d89e618328d7c191235d45462ce91508f5f20343d7516f86ee156c8b7521588e6303a903c379240d484e0359096a42301b484b520f86ee0e2a906c5590b5d482e0c681b6a37b06342c091bca4131b94354508983224222903c475073145ee0c6917aa40b12fc3dbc7b710061efa844c2cb2111480e04784d4a403019c84c51ff8ab615ec32385aca3fb15648a251af8b3e46ba893c5c9224d44d684091448e731ce489a85aca3f744d439c51f98c9a16b28afc06b22bd117e22f84d4a3ef0dfc0358491075547d62c983a986fe01841d451f386fe01b41d447e1900e1f828f8c56508a61a0a3a0c8050e811fae3fe87eaa3df082c2b083fd236d47b68808264a3d708ac13251c3831a470a8f4c03b01011fc631087690f0e1fc28f3c71323cb143429451e386be099a3bfc8170efe0c0a8f0c34d0e2a0dba8ccc18d03aa46628efc6710d5147762b585c90cba181a8edc585083644728ecc54d0c69)) (q (ReplayFast.packedGroup 6 0x441c77d81c51f2a08ac2be826d0e9216a2298c65900be0ebc0f6835f0b661f5c3b8826704560712209c0870826031c7c089ff233a4602209c435010e1964063805f075e27fc8838f890afa104c946859b23360b2c8c0441389364a3c21b91810f4a1ea416587e90fae466c0e085a90b3608ac29886211f0909b6027927c845b08b47c083df1efd08b61ed83dd1f1906ce84085a8818f021c02f9096810f021c7388435018e39dc91581b31cf2031c73b83af07be39ec32c8e750b1a075c93087d321ce447c31b920b07321f5484587d70f52156c2258e7f045a10e41fb8e7d055e2acc556865f02363a147328363026229dc8a1822f86960dba116c55b0a2e107c1c38449096906ce21a83af010e39c40638e7703661634915851b24d2104420a9169082608b473d8e75255639f41fb856108721e9c3d2908b21ce0e1c24f8398845b075c2c6818d0b621f543e987d70c6e439c411920b036a08ac116822f04d906ce32c86530c9239ec73e92ab1cfd031e1d783db07ba018473c8e7b1cea16040eb865924c21f543e9908b0c6e1e1c73090990b3a16647418e7f22da08cc732926b0365021e0438053082e10d41d787650f3e3d6c1ef8f591eaa146c40684370f4e1e94845874121ce44741ca91950a5e3d8c23a8ef300ba266403c8f5900a624340b880c70006483c22787431d8d2436098913b059e205a406c6530c923d749558f5e8f3f014c20b83af0afe196488e87990f36422c3a287a9086e145c28d8f591eaa156c25a8449241e000c01a80c71d8e05c454d927e8ecb021c0298417086a0ebc2c692330f361e7c3a28769101a0f7c11880cd0eca24340b98efa921b014c919879f0ed2163411884170f361d143b280cd0f52444447ac6530c9223d40b992ab1dfd23d60b98f00901b10d41d7808724661e7c3b4879b0e8a1634029841704621464066876503ae4a023b2c80d01991d0e89d80f902e223e447a90b68d8b158404480310416026c84990ea818b08c4028808900620fe406487430e82422c39e87a521d6026c219852f04be453a043c435075e021c7ab92630a360f740308a031eb63d542ad8659086e1ea43eb90710b51021e21a86c507be0f747bf9181086a1b141ef83dd1d9e08c47bf928f00a201740a78ecb0076489489d80f90ff205c415782cf1f12162c0dc87650e8a03140438911121a008a767cf7f13ff056c7b4470ba0f243ba362c4350d8a0ebc95183db24e91b1621a83af24ea1b144ff81d70e1527fe834870a8d8b017421a83af0d8a3b3c0eb89fe9d9f10d41d7805d0d8a146c7c881d71d9d20360b8880d03711b1683489ff0d8a3b3e0a78ecea557163c2b5865d0b7549f60b980cca4eb49d493e52a39f1a075c834527da0d23e0293bc4490a2e12d2938c3f721bd498e7ab83db1eb13de67bc83db1eed497688f90ff0861493e2b585baa49b10b44d4499980ba2662925c4e70a4548ee1a98318a32f284408b8ba8a30b155c325917ea303126c9558ef8a16f465c0634f91a44a3142660c30902d932fe2ab864b0b512a6e02e913a85830b04099499b883242642cc8f90933301ec008812f02660d440bf89990a1e12844cd470b82863bf2363c59921311b169128a9d09422a6a2e3c4e508cd1466028923a88e3499432c927084db0abc1cc8e7f06f232fc660919508e23a0c2cb9185216e1b6c3728e811d0a156428c870b0d861b1c36287830606171c13687caa223146c21b5069a4ca196483450718af24262834c63725253e2e2bf911d0ab6460277bc3590a2a05fa766c55b0b5d2e6e27384049407106484c85991ebd27fe20c90990b323e6a40bc8171d9a056c7644817829a053c7b544359dee10d23eec031249d10d621a927d0fba4a2440b8e7713fe45a4738858d1cca0154501839902861e6c73c87a920d239d42e0863d0cba10e41fb8e7c9407163c23c84751d0639e4956853f097212dc354845109ca1ba429449ff902e1f749448e771ce249f47328435223e1e6c3d48143140639e240bc43524fa27fc20b8b9b102e3bca5cdc9ff24fa10d43ee8b9b082e205a7c1c565241d2e6e919879b0f52105c9318a038b8212e431e911093ff49f421a87dd251227fc946858f1df205cc8b181431f0e3dfc2e084b9096e198432e929109ca3e2c7c186d30d86280a4ffc7dd251249f421a88171df1278e08d811913c5205e601811b02322e6c95189fe8fbb1f747388e7b03ae19642c0927d1cca015421a928b1cee39d493087d30c6e439c8ac811b07311f7693e843525161f740278817082e05cc0a1924b1eb641c47ac524b882e013c919879b0e8a08c406651118a2e10da3eecef9082e492a3a4c7490fb9431e11881b4886b10d492e928924ed10d621a8ef780be444404047ab860a0b8221ad28b24fa10d41d88ef71eaa16340298747882e05cc11880cd0e8a1e6c3b2839b023606e221ad0c7249a12e425b84e524fa4a442e0928b1df23d5c0b98231086a107494692450b1e19747c5852922c63e0c2658f870da610143618a0e886b05cc02785c10c7a12e428b8435019a1d1c3f78f7707ee3e0c2b5865d0cc64ab43d58f851f163e2436e8624a563132c294524da51649328a7c231229d4abe02f8080a55b16442df47ab8af216fa21ac0cd086a1d243d552ab82863dfa954c17906a20d540e052a7864e05aa952c34b02f1) (ReplayFast.packedGroup 6 0xc48bb878b21ce031c8b38f469f233e148368225206a40c42de903d077e15fc77d8e7f1f4200f49578fcb03ae41c443b8eb100b6449432c8f910b6541c60eb8231148d16f68189035077239fc7d0803d1df616f4758906980b602022decd831cfe3e847cd8fcb0ade3bec8189035082e146c934863d0c9216f42c790469f3700f402f8e849f2b15bc0d44f859df640c473f8fa1007a40d40d281a90ade15d480f9049076611347c2829923a53e1681e921b1ff13bee73f8fa1007a40d41f0856f03563e1473f8fa1206a0a6477d4f918fa6439c0638f4701f23bea7c4d0b90faa16b27bad0b90faa45127abc41724b539fe7ab8e7e9ed713242924f57a03e3b1c81a8f5f1eae3dac72d80e91d623dd47c2c15b1ff13dfe01b85691ef20a043ca872d03393dd680f9035078a01747ba8fcb211246741f080809eeb11c428c903d20620f740404f6b9ebe00dc2b4820703361d7485d927b078a40d27abd03500763bee0a78ef09d8f40d473f8f5720623dac7ba8fa11df6009401d8039203e3bc472d83b3089e081c7634f79889e483a7bac03d1df53dae7af8fa1007a39f27afc1e30396077c81e8fcb233a3fe27abce7f00ba40d477d8025007a00ec01c901f1f423bc472d844f040e3d5c1038f5503c60f2c7634f57875e0f7476381e320793d5685a903c9df739f473f4ef38c8e39da767c2170349280e1d7805b07ba407c81e81d714053b2e01e82229d8f15a40cd9083241d04f609e8f469d0b16542b78e83a33607140d59061035139fe7a38143206904f609e8ef09cfb017403d4e79807a069273bd209208d39d68fa90309ce742e40ce4e6180c2475a71cc2e305ba0ac45324a11806e15742d687d5211642e4875819b07e6080c8b24a038b0228445018c4981d201ea508c0391407396c32c843493ff407c0eb84711d61266e01b920f033a11248de44718b0211c24ccc03101120fe43ee90930135103e3bc82b888131024262840e921b163402c8233082a44b247ac58d00b2208e31b91b503691d0e2ad91350fb91736121859b2149118607c921d2275117e12190d6886b49cc3ee441388c2117a10ec55b03661f72063c057240d021e10e84131cca021c0a18e78810f10d4043821d018e39dc2098e6500ae0ebc1ef8e7b1cea15fc2ad85cd1ce6441c74187d121ce1f4c3a145cd843a104c0a08e64882708740638e77010e017c21a83af214e3a0c2c485cd1cf20f7c73d8e750ab6104c2cd81c5233608ac16586591ce607b41af91750b51104e10e8435010e031c73b85cd1cf20f7c73d8e75214e3a0c1d78e7f22d219142ad85890b521f543e987d72116439c3d4911d086e000420945cd875e173473d919d104517368538e8308e6146c2c4805f0b9a166c8cd82cb1047056c73945cd9cfe45a4322925721d1085610a85cd0119205e01883f90fb310cc3d387a52116439c93c47c38b521a743e187d8901b12844d2476584760c620ffc1ff0aa5033684085b28197033400380ca8e931f542d44413a4ee483a116c17308f2284210ec087043a441c209822d00a6105c02f8435075e1d241ef8595233a3e540e28efb0456205a3a4c087043a441c1168053082e017c21a83af0e921d94406859b221e466c11582cb24b63e7477e881784da473c3e8480d80a6105c40b92550afe49623b2c435043a08b40298417010e0ebc28e87651f3e3df42bf855b0cb21e7e8bf911c8ecb145c02f84b5030a062450b8bcf25520d9c27782cb0ff205aa3a4c38f07c10876209822d082e021c02f8435075e08741ef85951ed607148cd834f0e920d7c3b2879f0a5602145e5479f8b2a071411d919b069e08ac6878053082e19843cf8f950b1244743cd87450f5209b421b84311df6194c1f982d11f1e0c642b585c90da2180a3a4c08700be08742ca81c50456104c21a83df1ed608b40298417075e20343cd87450e9120360298417223a16247ca879fa14e050477d4765849a0c241b48bce8a6300e403d421d845a014c20b808700be10d41d785311a223db43b2880d00f603c440b859b038a466c1a7823b0f3e429c1688f9d0632162488e879b0f5210dc218863d248e196c1f9821d1f3e1b443044817882e3e6c92a925723b5203601d923c8ecb08b40298417010e017c21a83af0eca44742bc858923363e7416a879f82823bf23b2c053082e021c02f879b0e8a1d942cd81c504561d223b2c053082e3e6c11a8749830a0332298c22d00a6105c21a83af0afe447487387d30a62156c3a1c6590b5114c61d7841700a63d9c0f6917d1ef5104e043822d071e10d424d83e108264674883805f082e16540e2822b00a60ebc28d81431e0a46543cd87450f52033447a84368827021c02f822d082e146c0a18413214e14c2209c413028614c60ad8ef48827104c0ad8f748827126c2398817244a3122169c5450c0508b621a84131ef208b42988d0d0cb2156c043805f075e0b4c8838f890afa16a43ea87d321161d043f487dd1c721d0c2cd81c723360b2c77c813702c63b2a3a1d28d1f0a08d4312826d1df20b2c626869b17550b4e68686590b4a017c1d792431ed216cc1af87d50fae422c3b887dd04ce09a471c822b046a080c7c2859b214a05040a68ef91d960b4c1688163063216c62e8808d811a0802298c08700be10d41ed899b0b420f6c32c855b00be0ebc2988f6b2112))) (q (q (ReplayFast.packedGroup 6 0x11c8969047226a1cd43d483af07b240d432491108c47188c2998624a26b1064823512d801638a403a815d028a40d47a3915f222b40c41db901ea21301ac85a50d78ad243aa2b3c567033942de2b4927aa153105487e45d587da175284bc26f05b5424e2c982aca0e33f2c2c381b49f37056481a4f858016055c714473ba22a06d2065c73b01953dd62b785be8e771cec81e800b1c5207540f581e11f963fe47d0919d008603160628f469ebf164c77dc3d90b7d3bce0058e290272054c7a3915f20693b3e0058e29233a457c4ffcff902ba40d2411c06d21691d1e09f8f468e8b002c714814502723fe414c8ef08e77002c0f78e288a3316840e240cb801638a406581e11f410e2600583bd1c5104f6005813f1c51032e0058e29027a3fe406581d51f9504f600581eb1c51032e0058e2903de40f42b7919d03563d1c14c80c582723bc2005cd83027a0e247fc800b0072031428c83df207a078c0eb8fa11f9617340e380ca8b9b0a5476740cb827a14641ed9031075e002c01c80c507be40f40eb8fcb00be01ec0748eb100a615fc20b911d0f361d147ab9047046a06140654519801600e40409167008a018402f805b1e8e40c47e58eb10b1a1d1a062c13d001603148188061007203de1ed8080818b002c01c813d018a15fc2c6903d1f960f7c95740c5801600e409e80c5207a0f7c8ab80e90102459c758805f1e8e105c0b991611f9503163b280c500be016c7e58eb124ca18dc3e9804e818b002c01c80810eca002c1d7901f009e208c3e98fcb0c6e016428c81b51d6208ac074912e809f19641dd85ac8017396c09e800b009e031404083af07b60f7c818901f0e8640f2062c00b1cb600f480f8fa104463bca027c04500c2017c02d90311f964944758400b9cb617347a3901f06ee00c41fc89ff1df63ac4044804f0016018402f90311f960ec420b80c4801717347a38e5b23d20204778803d01ee3e840c5820700161cec04d4efb8b9a3d1c02d91e9026e3bc24ffc13d075e0f6c1ef9031207a015c32c81d70fb227fc7e545cd9cb60e247fc813d00ba407c77d83af07b60f7c818903d0afe0fe43ee86590f1e10d43d481d708663f2c20a84170596411c2e68eb09df7396c80f9167007a3e841118f5f1de7081c1fc8409146d39fe90c911c9ceb43ac84085ac91eb016c074808b11e9208e1e38659086a396c01c92610fa6439c02f89ff223a014c6248eb08ec7016c234c0e900f90e2609e84691f960e2481e83df0ec6163473a476390461d8a017c02f040e066a411c8231cef3e842b4901e90470e2481e84691f96074c171813d1ce63d1c16e82b114d11d8e3b181411e8d1d8e1c4903d08d23f2c0e9813d22be40c402c88231d62431c3b190b9203e39cc7d08e77006e3bc40ce803b01f209f4141811308c6412273bc03505020672739c3df007a459a411c389207a04f48af903107be11a47e581d31ce6016402e807d001e009401e80391f42396c103819b10461d5a739d01f027a0f7c0748e5b08120fe41d88bfc8b7b0154158920a871311a47e581d3027a16041c4903100c20f6c77987650b561f4c31b85bd00aa3d1c245928a8ecb156c80f45bd8b0206d41198e768713407c2348fcb00b216040e9813d093635fc6c0855b076a45140db82b11e8e0e2402e876101f23bc2234c13d00be16f481e81ed08d20ebc1ed9031203e1d0c2ad8e5b0eca14c24ffc05f082a105c823845f1d611ef63d887bc88d316f481e81ed08d2017c8f48ef114be0a1414090491f4200f44ccc575035516f6234805f027a360c1ef8f9b0b2a47a47d091631de2077c824828714bd11a609e85bd08d240f41ef859522c511a609e901f04fa017c17181ed0ab626647d0803d08d240c4040876500f526662ad805f140627fc73945bd80be0b8c82485bd1f420aa40ef8567133139ce8549030940700dc1da8f75033927fe09e83af07b640c480f9145006e39cc3ea4999827a00ec8f4807b07b60f7c818903d0ecb15fc1d79145203e1f4c3a190e71cb603a47588053246116f66c18f9b207a07b402f85bd0eca466a2dec13d05c611a481890491b063e6c81e855903da017c2de81c50ecb166c82386470cce2aca2dec26f03da00f4171822b069e0b6c8b383af228a1f5c32c877123c511a601e805f07b616848ea9167038a085e137834f05b504f66c190351cfe3e8401e85bd00c23e1481e901f0cb227fc7e591d5042e16840e2826f069e41840d485752092113409e8ff903da2a9c55984690cce0a7c3b2413d8b7a40d473f8fa1042e27fc7e58299211204f210bc9ff1f963e1481e85bd0cb2407c77d80611cfe3e8401e8d83034a06ac101853b038a08ac501866708be3ac476381ed1ff2071c10b89991cb53b1e13291090b65280e7c2903d13fe3f2c32c8ec71ff207b455949ff8b7a41c47c2903d1df6280c4ff4ec78b7a018473f8fa1007a06ac29d9099203e40d42ba9049089a3b1c0d28f551f0a40f432c8d83211247540e282bf058a07dc18c82171cb60fe4614843d08ca130424b50718b7a018473f8fa11f2300f40404f859cc216f27aac0b508113bee2de8061075e3d541e890348b7b3bec81a90310b7a40f41df8ec701d23ac4029851b1ead3bee7c28e7f1f4200f472d8efb03560cac7c84efba06a40c42de903d077e15fc77d8e7f1f4200f42ba901f2092) (ReplayFast.packedGroup 6 0xcc4818898ca06b016c7c850319822407e27587609ff30a743464fcb993204fc68047858d6e1a6c13587849f430ca471449ff86aa27fa7cdc5970d513e162ce83a49f0718743704f478d36319a778d07b051539de1a6871706dd396e088816a8f0b1e143714e2986920dba6c1c3490499360627592a69aff1a6c36f4a51899211923efc50b0fbd27fe06b914090471c5c1a690948fbf12ac29347b98f7220723cbc3f109a91d86058816c8e8f087c3a2c1fb0c051cce1a3873185e6415a312c4630d19159e02181a489ff15bc0d3445f89d64212208c0c314a10fd6275816c860701ac1d3402f8ad200ba14fc56f04f700f40d4416587ba4a2209ec0370ace420c8bb40cb80c64172013c58d0369009607d827a801742a40058e29004a009c0148fcb0096032c09e8fa1005601d439b87db02ca054c14f903d07b23e6a14fc5810aba19642d64165a0620594012802700523f2c2c690a9001638a409e8fa10056012c0658d7f1b0243f403a87330e62422c85c863721ce066c0ce919f036a0e6418e826b067607d427f8303203e1044875920f07ea10ec3c14165827a39da0a9c067241104f6012800b1c52117c09e83af2412445209ec45f001638a4012802700523f2c02580cb027a40c42cc92092132054c77882a120920a7c81e85590c4a122c80f8f4702ca1e2c31b91590f2e0abc7fc874505f105960058e29005a00946c187dd21d6396c1f9904702ca1842312c1531de20a84824800b1c52009401380291f9604f4818845f24120a7c81e85590b02032c81a85af0faa422c8d1901e853f010c0058e2907b218944ff415388be04f481880250b3242640058e2902a640d4245829e827b04f4411452f88a63e0a09ec13d207a010c3128f84827b002c714813d02ae3fe209ec00b1c5204f414c814b1de104f609e8f471046117c0058e29004a009c0148fcb0096032c02180f9035615543b0445f801638a401380630e8d00a6032845e804f002c71480271f9600a429781cf0fbe010c7d04eb18b0216ba297c0271f96002c7148eb1008e42a480f802d00ea1cc431b90c71f0a42a40058e291d62011c80f802d00ea1ccc85c908b0052009c7e5852f0b0243ac81e83f305a23e840cd8203005e396c01f8151003a03cc05f4f859f0a3fe2865c54d0d1d42de1938368a153407c0058e29076e40c41e69035079e433481e47df8052009c7e5800b1c52073c0ec81dd1f423fe4312903c8ecf151c8ec40299de21f7c81e80271f96002c71481dd00523ac402392650ece1cdc779c3d500e91f7e0058e290052009c7e58eb1008e1f7c7d081cf1de640c42c690c70ece1cdc1de80748fbf15bc012858f001638a401480271f963ac402381d51de640c42c687df0b7e39fe3b383af13371cdc03a42d180861892013c027207a3e147fc919d215105462b4899a818b144c0bf4027801638a4012859b004e3bc4062824102a23fe2062c00b1c52009c062429f82723d1a120c0692195009e73f800b1c5207bc75880250b36011c6c190a900d203e40e2919b048208ec1688319053e3e84015855d004e01d4399908b2172266c80f429f80860a7c19881a49cff00942cd800b1cfe38a2013c00b1c5207bc01f8e5b203e41c41e7875d0e6e009a150c0430aea0a840d550a9827a3d1a838c55d005d411e04790ce8e7315fc1e1802b0aba1ce2767c20106313a162e882009cff0ebc1e191f320611d962a6853d0d1d009e013804700e90e2607c8299022500963b283891cb6411c012903d0af6032c3228435203d1ce639c80748ecb002c714802507aa40f2308c48508fe13521c4c025207a002c71483d5004a40f43b28fa10aba411c2bd80cb0712184439b918e87130e24818800b1c5201240258f471f96056481a848b2425184630880cb001601d471447658eca208e778800b029638a23b2c041031e18441c4903106fe411c012903d0af6032c0058e2910463ac40458067004603e47a380490ec9208e308800b1c52011c8238025207a15ec06587658c8e01d439b87db24c2407a308c00b0c2238a21c4c00b1c5201348238025207a032c3b2826d8af6191420a8e7e804b00948188389203e411c01290310b0a002c71480cb005a42a2012c00b1c520094024804b1e8e3b3c7e54025804a3bcc7784025801638a48968611208e0094033837f0196002c71480750e661cc439a908b0c6e1dc42dc8fcb0322208c72d808b007e09b401180f91e8d208e41180431f4242dc80f48239b06407c85b8e851f4109b608a9047019616e47e5802500ce164c13681c48b73161c8bd426da08e009432480cb1b0608ac133835d06be3fe4136823f20e109b60b1803f0116019c1bf906f004603ec084831904720b8417b4025a08e002c7148eb1046a16e47fc80250c6e1d044118fcb233a3d1c20c826c804b16e47fc8025001638a402380cb0e6201d4896d01f071240c40058e29079a40d4866d15f0e8d00960058e29004a00ac0148fa11de218962b78623853206aa2dcc00b1c5216e4308c02d203d16e60058e29208e08d402380cb225a1ccc39890b90c6e439c3f488231f96165489d9031226a189430886230c7a43347d085b90ace412289dc38923b5208e2c387de8acf0a0c2b34611a08e032c11a800b1c52011c89687310e6a1dc48f186250c6e184486388231f951896065800b1c52)) (q (ReplayFast.packedGroup 6 0x4cb60be817f00c60382995c01d02654ca685c8198a4470fa491183e0a64f017c0e0532581220802991c28f06314c863828c6ca63f14541ac86f28c5f18bc2a9530989de4c222eac1fb0ba94c761a88318a6370cb415382a5021a2e7a98cc32d1cb54c5e2678404a45717749155315835200f41f453138cf61f2a988c32d02d5189e31386290aa5205e1d88816857b0ed415e41b387ae06ca2dec58d0b791a5e1dd8696a5cb1604972426d877609b2501c56914051d0e1dd8742809f15fc0274435878e10d2238c3c708e13e2e1da8f8a8c1b003c306518f8686463a910c57b24414c3e2ac85ae88b30c7c22c473983d21ce27bcc0351ef10b0607f82c0a18f014486353078a124c1a6bfc33f1afd435e01b90d6804f0164013503189c240c2607c329181d468e1e691a28a5f00d42975219864248623b0c3310ec1396e2778e5aa2eb13a48ba45cd80821732932c1d724c945461bf91508fa3015c3e8530d86964502985c41b0c86161411a85c50c41086e2b9821a97ff0ca45ff527389ea49ca403c06d100d4c260b5816d01164282983c3450dbd35fe2808d7ea60b32bc26a5303861e0c1411050918e364242980c50f25ff1c7c29452fd8a2a0d6437752cb82fe17ea824c249049a022c824528789e605b217fc359250d086e020821b03590af62bf855b228a00b43ea87d32116439c907849f25950aee15e82ff057506ce2ad81b32345054684590b902a148862ab9220a5f701743fc45bd818e46242de52f9a5f207bc0ea8e8aa5f3364c0eb8d94a5ef046408d89eca5eb166431851a78ae2469a979c27d0d191a5e02c826c872f1a5c3e541b5872e06d20dbc2b1036d4bc603180e6a5df156c1e5844aa3e300dc2b4819a8033006c00c50fd882a43f28d4c04b08952d460208b508fef15ac8d446838fee1a0a498c41912611cae39591f096a315cc10d81a8846f08dc20d8b5113a54bb62cb8634a5d715a401b910da21a066a974c00d01cd4b9e93790eaa5cb155c0ee85aca5c7019407352e180ce039a28cc06d0a314b7e8d784969eaf0eec7ab52dda0e24aee95d8264a3db08cc8f685b8a107082c3268264926305cc498402f806e15a4841802ea5b7113448252d987f200c4103856903360ec4841d08321d5001e1fc8006a353198c2dd4459820e116239ec5c92351026e1418a2e800f0ec40188433102e1e9c003873d01354b5e324841508654b5610f8608a5a716542dd509fa13e181287ec58521f94b462c78630a59f153430552cd83de16ca39cc04d0e71449e32f8597224d41c60f19070a59701341cc52c98b92445a2d7c57d0b5d296e229828714b5300636e8c00a58f151430552c5809201d2961c56b0b7d4b065c686fb171d294e1598a528113022404d52bfa21601d2362c3fd0d894af63f290bb21d54aee85c876ea5731dc41af8268a56f16540e251018466161c0258265220206d27c4c1e31f121f3295ac5eb0bea154a959c57108c94aa635f85cf09a94a8e277809301161354185816ca51f41fc01f9250a51b04840938022a51310f425684668d0f0e0420246858d0a1a1c2a9412986a2144c094817ca503151c29d868ea4ff0fa41f18593213149f61a8812502f149ee05c816ea4f3151c2a4854b0d1e207c011527787620f246f350f38a76151430586668bf728040c185fa88b3138433e86cf21e6116293ac5cb07e149ce19a86d488b310ec24f84588bf717ec5dc521389ea484a928c4f524a1093e2a686908497093c187824aa4d717e420252698e26496e315925aa4c711346065229a452092292dc3570de14966059907ea4ab13a4286870f0a51494619a816aa48f02cc0b44bff89d22ffa921c3290e3a0dba8ecc509068a1a6c8ec523d80ca0702918cf3b02e63a9a8e7d1cf101d432e1a285090dc1303e1a6871106d92e7e2b981a8931f1c7436a908d0ae2432c30345fb940217ec5cf8327030a30444c68ae709d6117c90d882302d6263c5fe8c19181e305c19084e30dee1b344048815236a301a5ffc71d2119263e27583270bbe17844c7871d17fd48ae27186cc8ceb06ec17c46738ce6111a102c2050511009633a8024a3b30474371905902e92e7e2fd8a0124560c9c275816b173e303e38e91d90da92e7e609832709d605ac38f8e2906de14ac8f38529066e0d1c27b850b096e044460c8ae702c2305c59e8b9f180e303c5ba832103ea18743c2522b830a30424c7c5d70bbe1784846898f01662ffa912c0690381069e2b981a68fbf13943ef521d834e15d42b986d8a43702cc84352198bc6138c3675213866a42323e3c4e30f8d481e33e9168a3e7041422b51e3896e476e2858528a3b314a4295850b23af118c25b51d38a1a1bca8e7c7b108b146f62fb85ed0aa544b6282912ca0630c7c33e86ca8bf740c4500447d8f7211f2199c3330bf546062738524815b02b48c051b58a0e0d14896518f8c2a1b828c0c0a30045204e265840a8f071e0c409517d816a03d28bdc7130a5545d6286870f0a4d45b61359169863e3bc436545fb89d217ea8b0c59b0385455e275816aa03f0cc480f514f902a1b8289dc43f020517ee38c85faa26b1c64295512d8c261b8288ac507018605d2867c573035543361a683250e220dba854c43d092941ee058907ea0bb02c40b35057a52a102a824c065004540f602d80e68bf717ec8465031830a) (ReplayFast.packedGroup 6 0x50ee27a86d8a873024418c538ba71607ac0f78d36a86f4d540b551c38466470aa19d43320220edc8125435876a381aa19c3c3079e400aa18c5730c1550be2d092b4a2f315c48bc860aa85b15b42b782a4a387161c8e153ad865e4eb2a15c32f0d0a1b629cec2b314d14e0e9ce938303ae07b46ea5383a73a37740e98deaa59f13c4202427384e209ca6edc53f259d09ce18a827327050a9e1968195054e0a940c793549b9350ac6ed81cb1b9150ae0f081d51eb150a62798404a8470a64a115427815e008aa12c57304f54b1e29d92c6a8470a6c2355421a63e0d648fb817ca7670d4c379532380760aaa438c9af10e148ee1fe8ade852b018401e807e83e30a5499141e58d7609bc91d41db83ca076ca1081d103d24eca0edc1e503e2076c9d954219b8607747a941e5a842508c0e681e52765508e7d381cf1bd550867b68f5b03b2372aa0fd41f284207440f48ddaa84337240ee8f58a83f3e3470a81cf1f7950762bd85aca83712440be5341a8362f72998c4a5095230324a8c06300ca4e5a49dc93b12a14c96196906f26820c62943c06101e525464ae8951283a28ca7dfc23504623efa4e7c5470a761a224dac0b3250d21c64da89cf04a2270a42ec32d0a9a4c94998485390ba214c3e38870a83b09444a1541b893a2f5a4d8c185031224b24d7d41b1362094c4d7541b84ae09744e0541985e20b9c4a05357a77e4d5a49ec4a1094a316a49dc93b129e097449e532b802a4caa49dc25304ae24ea4a8c25112a1505e2778760823b140c08e81748d1f15442a0868ea82b089402190ce834f069c8a68408a82741d43665411a29a159c0b3540f8aea1a2aa06c4ef02d94e1e02d938700f9502e2ba8690835b15cc0d640dd81ba4eea86dc3590d760cd483790daa813003c00680dea80f4f8c9be5405807a01ea06ec01d002e0372a01c5710d214d462899350a8034ea403d42eb85d62f92371c33f0dc53bc6021821e8d9f3bc436753fb88821352878c59d21e14d36265934ca6e307d418e8726a68709ac17293708d9f0c7c367507d8a8e460a637c00f003a044a61dd251251e044a61bd07d0b924fea117c327045d2bfe57f8c3b160617846374aff95fe17749a14aff986e2bfa9ffc5730c054ff600e801701c10ae617282b88d93203c3644445888a19da8b4c67d09c2041c8b446e38a021b8a915c31f24554fee29d8632a263046c89853f984ea0b6a9fbc34b27eb0c941b7536b86a64daa9f9c5930aa53a161a59090847b08f47425131867e1a6c8988d7ea13f15c484f53f18ae64faa9f7c04127db15bc0d553eb807a06aa9f4c56d0b76151c34553e78a761a2a9f2c56d0d154f8e008801700f526660208998a7c3010401f82a2a7bb0cbc9d7836c98cb2ec463a869b18c918be1a490908c5b18b43175379a7ba4de405f5129a252019c02d83e4a7bf0a9c02182a4a7bb005400680bea0031ab480053db86aa4f6a949c637075e4a4a9edd38f01b601740bc53d9875e435a890c323224130de2f18c36a7af0e741f353d588321b82942c1fd01524a129e9c54d0a8a1aba9e8c06904954f3e0c9819104914f3628886f28dc71a6c37151a58d7e469289ec23922794f2e2b585bb279315143024125824a047c01153318d7a4cc29e3c59b23354c869908be4a78b0c8c8f053afa75e49ca742c0911d094d969e28c72a1b713d490993650b92436a93dc4f3065a49ea9e2cc750df62f929e1c44309a94cfe98c832d09e61f14306933f26214f06280869b1afe127c21d811b08f94efe1518575054d4c76137931ca77b207437153bb80c604b29dcc05b00f54ede1a5817ea76b167435553b39baa37040f38ddca76313442638466a75f0a7492853ad89ea494414e86d8a75716d433353a18fc61f5a9a9d353274229ca9d4c05b00be091a9b2c6b925fa436c28a859726c94da69b48be4a74f165c24c539586560a3c9ca53a58a92153c31853a386960db29d0c2e917614e7e2cd8632a70316449c086aaa73b07ac0f781d51f4d4e6e120933502f14e666f181d71c454e5e13782d6a72b084c18c539382fa018c0bf53918656043405b8166a71f01ec298803b02cd4e3640488151afd44be8978178a71732240f68c92a1df43bc2dd85910de54e262c886aaa70f003c06e5385823239ba9c1c44709a94e0629f85baa6ff06c41748dd4a6fb0174099537b8ef60aea9bcc01102654dde02f919aa6eb416486553738532087a3e4c3550f91418e24f9062a6e3045c15c44a79822129c62f536f82361a6c15d536d824e05ea990d32118e54dae35286f2a6d30bc455653678dfe31b29b2d06506e5434e2fc90d29f0714147c14195832a4d029b1c62b21b54d860de85c290271304409535f84e21f229a5c0db269549ee086927aa6bb19bc395532d82fe022c996535b98ca127c62f535981224cb29abc689054d4d56084810d00454d4e1738bb089db13b4202526d88a649b29a8d28d02f94d3e2e48220a69b0fbc99651cb8a76472a0ffc313061207fa9a5c0d900454d260be906702651cae395852ea68f0a941539345808606a29a1c5df15d94d0613880229cb713cc1968e5b0f8a05ac3c4860d267f0424011533d84924cd4126533b87da0fbc100533382d64ccc0b641ffa0de07fc18c533980823e5299bc065235d4cd6032919aa66700fc05f533184e60c62997c37f07c1)))) (q (q (q (ReplayFast.packedGroup 6 0x320402694611337266c3ed54a796a234e40ab8c94a94b08dc26683111947515ca2d41b7995232c40db8ca292530fdc1fc93ed071e0f9449494a6836f015c0db826d2952329c0148cb492530fe41fb8043099a0c44a52807b008a016c02e818129522d44667892919f952a66588c9f082e3e2aa52c2a10086131ca5285410ec206a2a53c043098e159c089876127c54fb6150838f046e1ae431182990ae6159c6be8cb328460f9405893eca94b0c2c2638077054e02840b64a8d9b0e105454654a3a93a52864998a94a93b0fdc1fc931399ca2d44650526388ca34769318d74954b07bc64a4a7b83ae07b468e487f83ae347a30cc6190c2621fc9898aa4826b04d453d548ba1ce18dc35f86bd0d7621dc54585530b3e165c68f8d4f223e187401354898d7a1aec2cf82cd0d55508e5448a810cfa295a9f6c03d05324f8c089467f8ab619bc2d487d521161fd4a44920f070e19fca458c94a3db1334188945aa2471f5491047698aea1da253dca7b14e61be453c41d985b20764872479f999e3534029855b0f3d188e0218622a1c3076489147698d7a1ae41508768982b438430b861d18294386604861518092c6e1198a468ed34ec43444237846e1da458cc3bd076232323b4c2370ed225fe64783c91a85190e025864303aa47b2499c4d3098e101c5a88404856b26c44bf8183126508de3b4803d046e4fb415a94731ab50ad611b803d27da1da4a39949c846f528402d876900ba017c00d83af0d7e0c5c35e8311062a063c1239473046e33246908cf71ab608c42b792ad0aa60b846b1858f056e2c646af4237a9421da4a39949900ba017c02d801b075e1afc35e84cd098e13440c7949d0ade154c15a9423046d0ad629d92ad21c108de29d947306220c5c12384cd03020ebc18a84d105ae0ec46a58cf3255a163c24c823719863314a518cd4846f08dc68e8d2d1a5211e415a8235163508de11b8d3b1b12528e0e984791c71528601e83af0101527e6ad949d8762352aa4dc2b106be2982a4cd499078a0ec46ac54999a860ee46a45497862e0c2c0d281ab0ae608923b4c3af0ed23e44a4b47698ed252541ea8d4a8d0719bc341463f8b8a18fc2f35497991a1da61e394968c8f191c0eb805123d914e60c6866f056e14e43b481b8a92f52541e48c93075e3e460308f90a92b063c2b78b40a8fb1af435d859d28f94ae695c87d6a927420429754918c9616b43ea908b291e337409c8cf2a4db34dc6988d3d19b6192c936548f805a49c2a23c6bf0d7a0dfca2351a39a72002c6be85b30faa422c8d181451ad233bc67e44919a62352c6a1857d1aaa0514679849105a917963f093130bc9522e2ec80050f9533be2468ceea8175184962d08129110b5635e86bb0b3e0b543594cef8d7a1aec2cf86a88713010c1c440cd879e00b40668d23281e34ac8788d2d261e1f543ed908b0e6e5224297844919b2010c14c811301f24b1467750f18d7a1aeca4540cd86fe0f3c35f84d3099a131c0c7940b1a5a43c42b985751a4e34ac32680cd2345502e1e7855b005a1af435c857d0b5e0e2c3ea8cd921160a64a4491770892502c69553b58d7a1aec9da548d87a23242a45c59d09121aa2a44c55b079e46b2a36c6bf0d7651b2a07c6bd0d72503aa43c5ad23f6446aa07c29b281d52161f4848b027e33eaa41c5991ab5520632191eca4a71af435d86a90d5611bc15792530fd94fce24686a896831afc35e837f27e52cee5a08613167551fe35d93a4a8fb1224359520589be4812159c2b3056e33c2a3dc30b06221ae435d83690e450edea3d8c911ab20edc6a4547ba8f632341e08d42a8f70ecc1e68c8ea7131af435d9388a8f30f441e38d48a8ef118c344547589160c0aa39c3bb078e350aa38c5750d112c6620c8b18a8df1494358546d8b3218ea97ac53b0d5149262af844d07ee0e1a864c22b0c753b3635f86bb1d9a3474698858123fe498469d863d25e93b361bf86bf0d7a063c92485530af2166476690c91a9d49262b9857528da16046938d2b0c9a4922a36c7f3241a35f2a35c57f0b023482a34cd5b1a960edc64945598ab615646a952e787ee15849738438a89f0ca4a27407f80be01faa33c1d700b206d2a32c209033545ae8b59264a8c701440eb8231036938ee1048e3aa8c3156c1da9144a8bf0c9c0b3545d87620fdc2b0911d000243aa0dac58103694ef630e87532779516e0be85faa8b3143c1a5817ca1db15a48764999853626622dec1cd0b79515e02e91e8a57b02cc204511b8096075403a47ed8b1a446a1fec3fd00624af43f654559bd2050c6d65453864e5032876d0ed0719514602f81c4948702d411145278bc2290a264c4c90a4d4d461a59350a89f1c7436a513184d644c2a26c3290e36434aa24c3570dd94f3e2c983a4a39f40c433e91cea747019495b5367868a05d27c1c70126cd3d5e0298f5688e3075c238411d867a0472222c32727450d0e1a18f8284f309e422252798a7649e24c7c4e9131d41269e790488f0b0cfc3c247d987621f6271cc1151c7111860318460a85f0cb49aa819505553efe24594489d470dfc0c8942e9c2b37e41e38e149d133efc74482331d451b2e19086caa89707b40f581df1b95512603583aaa88f16842a95445a14e124aa21cde5076a379aa20cfcf076e3f72a1fc48b097150d6a198df9286a3852a1ec32f0db1) (ReplayFast.packedGroup 6 0x3a4298461f82760fe449983951966002426384d103da34e4311899908d652746be845318890e5635f86b927fd001e499813b071e06dc20a8009046e1afc35e84c70d7213440c7863d072a2d442b9860b0406001c30f91bd119e236c1f283f903da32a4311837108d6527465b845311dd187e09d841516a224cc35f86b90ae6182c1018007001208dc2a4861f07f207b40f781d719523204653862306e200f42cf949d196e06ac65c827d26b9187e09d841516a224cc35f86b90ae6182c10180070ab6002411b8bf70d3243ac845861e800f001c65846998ae62d4401a803119421d0c31181ed1951187e20a82370f4e10ca1cac9330276199c0dbc4150d7e1af40c7856f072a15bc20a86bf0d7216540db86030bb20e5e18b831104920e5a2ecc3f70c82307a1cbcd270c9208cc5a941b7846e16d4603413b926608dc35f86bd0d721aec0c7813b1a9615bc0db8d4d0c0619743318d4f1aae105447c85530b2216d46aa86dd181106de09d8d4b0d7e1aec0db863d0c824b446a741b78c3e353c20a861f1a9e16140db813b1a9615bc49982370d7e1af40c782db072e0fec3f78cab0f3a4474022804d0bb1187e0db85d70276352c2b786bf062e1af4185818f0b1e154c00981a9044a04ec6a5856f0d7a1afc2c780291a3e006400481d50bb332342acc0e928090e5e09d8d4b0ade063c1cb85790b1e16546a78d1f0b8a46c21cbc6bf0d7a0e5647c855285b7307c5fb88db0b6a154a0dbc13b1a9615bc11b818f198e105c16d81b70f350b6e02986bd0d7644741ca85790b1211bc3548d54836f105c35f86bd0d721aec3d487eb086e4c2c6a7858f0c62154c33088fb11fe1be46ab413b801208dc2bf813b198e0d843ce87db046e07b40f786591a6232341b885590b5104ee09d857f001208dc0f681ef03ae19646988c8d1a3e00f402d8371235e15646aa85a90fa6439c87487d108de33cc73e82cb0ffd04ee0048415082e353c663802910fd002649982370d7e1aec004813b19ba0a840db8d4b0afe156416d8cab16a2353432585ad0fa61f5c87387710726188c14c853b0ace080c132822b072e105431d8d4e872f447c9338d1f008a07121c9c30b06221ae45378d3086c3014c20b926685b702640db8009027633741508043046e525c14c83610406082c5cf8d4c836f002449982370d7e1ae40c7856f05b635340db860286c334c46a98d4b0afe196495c920c8277002418584c7020a04ec6a68b5102dd04ee0828009126608dc35f86bd0d721aec0c785d705b6352c2bf85570c9616b43e9813b10ee2a2453e8a850bc628d433383612916445c6aa83971a3d0d8611b84c70d7213442ba81a308d6508c6a9413b80120b6c6a5857f046e0e3c1f083e506c214ec2ba83931aaa04ec9298d1e827704148838cef24da04ec6794393801215d46a9853b05b6352c2ab857f046e192c2d687d321ce0414499830b0d721aec18a87d1072e0e4c6798d1f0052090466393bf24da105c1428a5886c30b6c0048d4b0aae15fc11b864b0b5a1f4c49986bf0d7a1ae435d83611aaa0e4c1cb8d1f1106445a1cbd0e70c6e0de40c6919f0fda1a6434d8729157a176454c43938aae15fc32585ad0fa61fa43ea83791a9e10542e2861f072621ec1cb436180120b6c6a585570d7e1af40c788830aa6167c2cb8d1f0d2e353a16dc009046e063c2b782db0d7e1af443b85530b1e353c20a8a7e85b715bc00482370d7e1af40c781b705b619046a7858f28fe154a16dd0531565002649992c5001106de35f86bd20a62a1a004c1b70ed20022136cd6916a24c12004c009020a06dc9d8838f046e09b42d283e11502113c2298d6c84db002408281b7276224cc1c7823706c2278c2298a8110fa0f8c1f08743121906de0048933046e06dc13682db06c2278c2b28453150221f43a18d71121a4afa3a1c6bf0d7a1ae40c78b510ae632c42a985b50c050d861fc8a8f08a635f454692ab1ae90b6e00481b704da08dc3a194612926278a136c6bd0d7251c20dbc933152a08dc0db841f154106de54384b115590026499800907f22a52004d4a305421344263836108ca24cc96282a105b624a422482370d7e1aec0048623053214ec2b985671ae2080c32c804f0faa1f5c8458771241e00041368d7b23d618ea004c2a113c60b6c4948449008608dc0c78a63294a12b42588a8316a206dc658805d0afe01ec441800908c252a2541cd710afe2a540048aad083e3e2a531ca63192a502c6b84a63846e2d4464091fd1961278e6be8b51196d24a62ad85651ae90b6e22482a1071e4b1416d8929257e2d442b28d7c85b70b442b78237099a0c4435d831509a20f7c7398a8b23d24ab424c805b05b62a0c0c08a6313c61a6c68152bf846e24a45a88c95009a00b495f91aca58b0fdc54a51fda58a47f2829c5b527d929e62ec905294df0da41af8a7914da178c1344385822602c49f14361a9460a8449986bf06160c4435c94a107ee0fe41c2856f05a2529c4868b510c0632a432e8663196a0dac65d841506c229ba486c56f046e1afc35e818f1afa52ac2a985950b1e349c4868d7aa95721dc43e83df089a35a2a53c56f046e1afc35e818f12522d4464a802d21fa35ec2c793ed9106154a494c56f046e1afc35c8c81196600b4301865d21fa32d21c2c3f907ee08dc9f6892915020e14a5294a71962)) (q (ReplayFast.packedGroup 6 0x44421c9c4c709a24ec41508464870b00f411b84cd06220f6c8b3945a81ef00141bf8933046e1afc18b86bd0622131c268818f1ae2352c6498b510ae632c4a23855307f234942cc8d73049208cc5998a4907b60e740e98d67168e34dc24f940f08ca2d12002c37f126608dc35f86bd098e13440c78397000a03dc6a58d7307ee16642a985751aea0e146b38465089a359c26684c70a4a146c6134385899a0c441c940f7846e133418880f71a9e0e141c9c3db02a64b2a1c2c64b0aae00f411b83851a3e16042d487d70ee2192c2ab806128c6075c663946d189208ac8418caa870b063c35e86bf06fe16642a985751a92354c325855700c208dc8ea82af070a42248d78cf31aaa15f433784770f850e163258933046e34c40f685b3036b1f5c3b8839281ef00f40da806101ed06d60c781b5288e15d41fb83851b0e00a40c794470aea334c6b68933099a0c44263852502fe146c5488a0903da05cc69e90891a010e160c781b5288e15d426884c708ca0fdc32585d712660e1433387691ad50e1601e823709a6133426384d1005230ac229844d19c2332c36293050a6e0a641c2914c8a6f0c2c18885371a6a17961b4835f14d914de0f68d3489131334268908925bd06d61fb864b0bae0dfc49982370d7e1af426384d1031e12242cc85530aea06d469585370f36348a29bcd2b00c2131c26883db23d233642358bf8836b075c2c085990c96155c35f86bb0b5a1f548459271000243240da44899a52199c0eb8a92800b0e5c1bf8933046e1afc35e818f1926325c64685570c9616641bb83f70aa615d464c863f197e1f543e9908b0ff649c49248387000a000464885e50a6e122464381d7036a08aca3644898b32475403682af213211bc244869d193518fe64985810afa321c64d806d235e4e2c54a43978c7e32341fb8377192615ec2ab86410c1e175c1bf8933046e0c5c18886b9062a134439d83fd0cce2d246408a93187e0e5c12480412716019c84491af2092503c0818c9b19320a6433f867d16f118fe320860f0bae24cc11b803d00c21ca42ab86670f3e0fdc1fe8bfb07b60e5c624863f195e15d43a18cb6872f2a4c30783170622093428c8b49046a0e5a3cfc55700c21904307831706221e7c624824d198e1464a318d1e8f3f175c18b830b044a32ac1fd820b15dd1d0e3a192488c7f00f40d482030aae08dc3cf8cab07f648849d0863e8f3f00f40d482030af6155c11b83f70c7e1f843ea8cbe8e5319042eb8d4b07ee1ca23cdc465089a30aa394cd4b0c1e24cc11b84c709a2199c5fd83db1ace1ca42ba8d7508ca1da62268c288e5308dc4998bfb0c1e0c440c79447262a34942e18233169106362bc858f0b2216546af8d631a421714337818d0e5107666998311062a16442ca8d6303b234823a4c1dd009606d23a1d08b22451d0614c85668e7708ac1198519190d1cae53f860f0c3a45cc1248a468a6b0d7c538452fa216446a219c1d500961cec88d438fa1e2002a09dd17721024372064c6bf0d7250c200cc5dd0bbe2bc2004c55b0a5e1cac84585350e91001e09d800912661afc35e818f000e03242b7858f0032154c0098f95043a0c5c1858225071e0fdc472438f871e00a469381d50d3232521c7cccf082e23e210ec6bf0d72197430140c9827603241fb83f9043a35c45a88cb0843b001c09d80c907ee0fe410e80090d7e1af435c86bb0fd20e3c5a885730cbe1e6c64f911719763d5c20b88fb0df223fa1c7c007027603241fc87e90afe0fdc10e863d001208dc3f784170f3d087649983951ae21fa41b840c9800e04ec499838f046e03241ca84331ae20dc43298bfb07ca016ca0280e9043a32c2219c93301920e540038009071e08dc18b830b0d760dc43f48099044a10cc01e9079035110ce55283e50c962fea1b8c6bf062e0c4435d863101ca166c12340c9800e04ec11b863d06e203245a88cb10ed21fa464f40c986e218f4003813b001208dc3a18d711962032466680291a4a075430f8c9281931584029841708661f643d387a500061f8484590e70e825174064853304a2179a3a1c00706e218f409d8009046e15fc2ad87e90e861fbe2bf8237199e0e5c2cd81ef03da320c66291070482335465e91850fa11fa600480290f361fa40f7861f190d1fa60eb80088f37075c65347698ab615fc3a1d17f06c11b762cd863a86e30dc409d863d126608dc10ec099062e0c2c112821d1ae2082c5784371827618f436e8031000e08dc2b9865f043a35e41b88ccd005234921b8c13b001224cc11b84c70d721aec26881d503a6324c69b83710c4624a46ba846b19c643ac229878f185e30b43d486f908711b760298417102d0e5e66681d71985001e09d8933046e1afc35c818f000e0e5c31e86dd1af62d442b9860b196a0fe43a18d73043b15fc10e47438d7a23948de85b517f91b76003813b001208dc2b083f70dba325c01690eb21161f543a181eb03aa34ec69482d1233a339c09c8cfe8e8735cc2bf8cbe8dbb04ec1fb85d7072e001c49986670c7a08dc35f83170d7a0c2c0c7856f053e0b6c20b8cd1044a187e02d8558872f001c09d8933072a35ec0dbc3f70ca630f2003c13b126610540db80070bb20e546b88645183e24cc09d838f036e105400382370bb20e546b88645180a0f941fc8cb30c3e14ec18b8311072e017c0e2824d0d33) (ReplayFast.packedGroup 6 0x105c746464b89d612e2322d0510c09155e2ab85410a9216ea2d9c5b311c2178c44945b38bba177c44745578b66155a31fc1e303963ef224ac50b092903161a580c48bb30d2487c45b38bb216cc1e2863e8c83158ca32463f86fe0ee41e890048c3f143c26a45358b0a14d230cc8bb0306219a2ecc3af0a9215041bf85d90c3216fc812461986fe17641e390028bb30ebc2a485410b7e17622f3c32523c117961038e528bb30eec1d890108b670ebc2a485410b7d0f06a1983c107ae0f3480243bf87660efc6fd45a9806e43b21cdd189073515d61aa817e8ab3139c3434557a65e235229ac05904661fc42dc45338a42147c832452f86b21c54191836e8a37146c46d842d11e5146e20f842711c113fe472841f11f112e635d850d20c9124601c83e8858b0b143db44898a761514303444ba18e14cc2f3443380be47a2023c0471de50ff6026802b22190e5e2ae85ac872b0c9c71443938642177c26e86cc871f0c9c984402f87f200ba1c2c66704462b9214dc29b137d0b6e216842717ed0a6e2d38a2284db13942924267810a0da41948720846f15740f1804e843b00dc90741b589d2513a0d9c0c719e103366ae84151af50226165923c80df1a6c55d4009882e10546684007899a131ca3740058e3e12e2000c005011201b42d09495000201bc0039173290a4262003c009000208dc003948f21161f5432592cc800f0024325818f000a0224a238555292a00044998007046e07bc0668491036a16b2066c00103de0024325818f000a0224a2385550a3208ac8ea823721120b346aa857d1d8e52441018740811300240029495000208dc044864b0aae033468f804b0e92112c115946d1a9d0336004823700020014a4a80890c96523c84587d525ca07bc0668ecc8113352c692802d0ac20fdc29790ea80130014a4a8001046e02246a68d71005a156c0048d27019307742c08659290d0026044818f0d7a1afc002837f019235ec2cc85530aea35f40008d4d005a52546b882370a3200a41158009199e196402380750e6a1cdc3b887db04ce4c3c1ae800b242e468a064c0891a9a0014a4a8d710ab60ddc00082370d721aec0c7860f0c8a15ec0648d27288e15d46be81b31ad200243339261150a2adc55a87d524222a7c2568618819302246a68005292a35c42ad8001046e46a2044c089000a52541bf8001126608dc35e818f16a215cc1ca80c9237a511c2cc821d07f232c465a8ca70ab646a210ec18f000a15cca239495000208dc6a5826d1a3e012c3c64089800a24cc18b8311031e02246a6826d0ae6183ca2380090492347c1198a4881130014a4a837f000224cc11b86bd031e00b40448d710ae60e5406491bd288e15e42cc8d251ae608cc2194089800200b40378005292a02241f48933046e156c86f908b0faa002410e83950a3618f4a0e421d8ab6002411b821d1d62349a10ec009000a08dc0c794470aea35f4987838e811324cc11b8a7d00130014a4a837f000224cc35e818f03de07546b88d25072a03242d091bc800b00040378933000e08dc6a180051ab60f940448d5d16a232b41fc80088113001c6a180051ab6000403783e5126608dc1fb800983de29f2002c001000e350c0168933046e063c2b780091aba15841fb90eb0f1e1f8c0028203031a02246af418d8c8246da002c0071a8600246ae83f7000200b411b856121d61e2c31b856f06ee1afc35e818f09fe3e5400985530b2216540c68d631a423584870829b1a6500064998007046e1afc18b86bd0616063c000856f292a350c647829f000a00246ae822507ee02246af82db0c3e03da044c6bf0d7a163c47285528013001ca4a8d430ade24cc11b86bf0d7a1aec0c78b51072a087465686631abe0fe46b288e50aa616442da8c011ac500160038001292a24cc31e8653072a3572000c0070002323c0038d431ab600246ae803d046e001465680891a4211c4664805b1891022600382371a86356c0048d5d000a32b4499805f0112357c33385590bb203de20c8cc88113001c6a18d5b001235741fb893306160c44014859b011234cc0f685e48113001c6a180091aba0fdc49984cd06221344883824119ee12640c08a0d023230ca002c64b0ab60ff436280051abe00a46644009800e350c2ad8933046e2d441ca80c9195a18f4101803107f21f743c7908b0e7e1f540448cc9000a00a46af857b0b510016690946b072d0006499818f000a03dc0008c95191a2d442b983950a363204a23863d0af60e5c643400186fe08dc35f86bd031e00f4030800104da0e141c9851b1ad235ec2cc85530aea35f422685b319663124667865908e2349c28c822b001206941018ec703da34e4244922324bd002611b827d0012339414c8d39224207b429a45b3800209b41c2851b1ad2063c35e86bf06fe35ec2cc85530aea35f42268393126614de1fc8c2a8a370dfc49986bf0d7a063c5a88573072a511c2a9863d0af2166465a8d29072f075c21a426d86fe1afc35e818f1a9a353c2b985990aa500064998237031e19140008d4d0ae60324a2382031a3e075c1198ec6800315ec32282370ab60e142d487d521161f7413687870002278c150931284db134c26684c709a209b2000c2370af619142ad85a90faa422c3ee87d70f52018401e818f22ee00041cb8b510ae6511c9778ca6872f32cc6248ccf0832))) (q (q (ReplayFast.packedGroup 6 0x30ec07980e7042e0c6c41c869d1fca38440a28f308d3b10547fe8e2d028a3d32009c55709620e0c0098645909613fc287869d1185156626384cd0a51004e2a085510d12155c01080130a4214cc18a830b00020a94089816a870713fc1bf82fd10820f941f187c10cc61e7c38c85590a660c2c32288f9017e0dfc06683830fde214c20a81e1191d214e0f08c96907313fc42988b68f3f13fc488879f275a1c923e0c4ff05fa0bec420837f07c620e43e08911017e153c2a0901f0ed24ebc19c48538306218241cc1291072213e287884b89d614a2420c5490a820dfc2dd83e490734c6425a468389fe1a0c48848318a2a1f0a39ac3470e6920ae17990c0904f13f48c748178692170a3e8c0b1043d1f0e3888c768f231be43e3473585e6425a394c349216d1bb616083188d6744140ef81e303963e9a327c34d0dd913fe423921b09fd146e84590d689ff146c27f89108c971c841b7444d8002343c685844d1a2d16ce466888b0bc623621c1c001099a131c05f837f07020e0c68a84152505146e05f854f0a820dfc2ab851b0e3e1c74290851f0c9618142ac85b320ca35746bd84150c9223ca325c3250aae146c28f85210e3a1c7c2a785410c964144301464ba0ca191618b87d08a3713ac28d40f787760f546fb4009801202fc1bf80f71abd186658c897e8a37153c2a0832702d6146c30c864b0c8a180a325c5570a8215440da91b9010918661938e290c32192c28d8841017e4354427801b003e038498686b31072193c394882a8c9f02fc3278eb48e53030c41346b38c2a184c44e464b8a36486c80f854f0a82181c5ff85b30c3302fc86a85490aa24254188834720ca142c359831b0015146e05f854f0a821e64423901f0ed20ce63058668863722b4492869b121502fe2a785490a360c6c488864b017e1c7c3e140bf863624442758339017e1bd429440bf863624443258735119613ac19c906500020c5c18586190a36183c394865f017e08842ac8859111222cc86590750f8d1ca639a831b122213ac19c90650c321b042ab854106fe15441ba8d571aca0ec439488ae8e6b0c6c48884eb0672419430c86c10d3a1cd437d80bf0f220dd205fc31b122213ac185816d0c96205c00083170a36004c00f865f0442156405f47358636244434e864b102e213a394c4b10d111a760c1886c86730c6c488864b0a1e18643608729118613dc30781830d3a21cc4048339229d1a7618d89110a1e18643608183104e407c3b488528d1f138421d8107239d1866490831b122213ac32585570a36153c2a485410042006c2a8861f0bb60cd438c850b02d61b5431d812f0d5246e4231868f042e230c2a485510d5218640c188730d3a21521bac3750e691ca64188729119520c637d88c2905307840e581e31bb9205e18d89110a9e15244ff863a9003419418583170fff000410f47fb9ea607546e147f187f239523f7c879110a178c43a44298cc20dba211c42311b610a44674423883e108c466431b863613fa3f4d47705451f667cf81d71ec91f0e1ca863a8f4b156c01b81e31ce90c6e1c0831b28511b1606b857486371da418d851b0d8a1e9437c884a8f4b146c3cf884e86370c6c28d85fd0bae1b143cf8769109e212c3d2881910161374366832110511e9630790cb104d1b86a0990ca86371da428d865f0d8a1e7c117831b0dc2249c38388ca8dc31c0437c88c68637146c36285d70bfa197c11786e11096137418d86cc8dc3146c32f822f0f3e202440a884f0c1e13f4370833910610c6e18d832111111cee18482cb048d146e9d2864b274a153c2a089110f86146c39d87a48a3724441c092cf0a351f0e488854f0a821f6430287c30c051f661c094290a3516ce2d9891d1132178447447d7a4e6118c92846878d0e24823e8c00104411f2e87d94688f870e0427980bd080d1f060c2886c8f6f035c77b47a58f3e210421388388f3f0624461879d869a1c5484a479b85f202121b6c2f306d91e6638d9091010a0d1c9d782f88f2315042a8868b26321a223c6c0011d051e1e05880f08d8b13c436243cf879e51046f54769870213cc3a0c0b3080d1cee83d92590c0d1a76010801b055e0b9c34d811b02663c7a33dc4f3248d0f3ea2183c3079e3f3230dcf6103aa373a2edc6b909ea41921bad0650e76186c22483750a5212d21bac46f0616000418a861b089200840098d5708a633ac08982a50e821cec2b2837f1aca1ae42a4801b07061d241d784af1222248433d87690932363c2c4869d06ea1e643f6919b1a5d0dd66ab80011a3600dc0c586b90a9e15041ba908b21721f2c86b819f0bb60fcc101860b1b091a762c482af05961a7469788010f3a1fb23b4c6bb0a92154435582f30d070624461461b8e7624146ab80011a36159435d85490aa2186c13e8749075e12b410e86a90f221a0c6c7461b9152000468d818b1aae15941bf8d650d76153c2a483750042006c2a882831a7e1d241d784ad043a1aa43c590bb1b1e18dc87385890cde1f443e08d0502660b2c1578d2f00b206e488f822b0c3618ec6c5474991aa0dfc3a1cd650762355a3a0c0011a360084009827d050e044c675473b9aae0e0c23292db1add1cd61c083831b1a1352394c9250df62482362c38124d5155e275912b10da14ac2ab871f0306230a343c7051185187e27486b907020e0c30f467f882a) (ReplayFast.packedGroup 6 0x349c68f85518412153e1fb8af082ab072c2a7815500aa0adc0058d89041252020aac1cb19fe055467e454f948a28c411983c28a93000468f8d4d191a342c6a782090c8504ee00f8001062e0c2c18881af0b82198433182490442114c2a4854f1a3e353c09d82331495153e2a8854f1a4e0ec420a820915c115461e183b11469153e11983b1148d15260e58d291a4e10541048af688a7000418b831104923454683841504662d521e6c1cb03c2321a1d9cc1516762cd2113c4d1099a124c000831706160c442e086610cc6092411082271a4634b469483b9082a11cc6014227844e0ecc1e18233148e292c1c88a4c8787000468a82091af50ece00081cb04a2343c68c847307722ce2113c001044e072c6878d151a3211cc1198ac2844f28e451a8391147506be69080011a1a0c5c18583110b82198433181cb0492357c1108d5d02ab08cc1048a2c827710546a7401f8002346c09d8d65035e35e41e6822719d6355c2b484531ade0ecc7bc878b21ce007c69780590fda465423783c31b1d007e0aa813b1aca06bc6bc83cd08a635bc1138ceb0002346c6ab856907663de43c590e70a92327422784d1098e119c8ce82d5220e341400f8c0a8a93000468d81cf236634bca448d8e88a706bc6bc8155079a089c09d80011a36131c26881cb1a5e165416a916308d612da1e6ca8702761d0a1e1c6bd0d76164435442d5899a13448ce94890931083601b908b2172087433e819c835f083464e81af027635941e180011a3615748a283c30002346c026802b1335083609d8d65035e15fc10685491aad083609d83bb1ac906be00081e31a3504ee0008d1b027608346bc81d1035d083609d822719d6000468d830b098e0c54268859322c6363415582871aae11ac2298b828277083464e83cd0002346c6ab813b1ade0b546bc915f1a0a012497582091b0a04ec6b7856b1ebd0b561068c9d079a000468d8d570ad200dc09d8d6f05aa363c2be80c90cb2498469787db100e1cdc245807500923412106c3cd1aae0b546c7820d1af215f42a4c0011a3613341888659005e32ec2a0ca1125950f366ab83cd078e35e21e6cd57041a0f2464e420d8b26355c0008d1b0616131c18a84d100c247a48b18ceb055636342358a5a82770b546c784cd06220c54268849b1aae04ec682849708ee201c69782e1056e2e741e583cd1af2059464e413b85aa363c09d91091af104ee0008d1b1aae15a401b81550d7a1ae42be83cb02760e2c86e8d8d19d61f5414e80f92116054410e803f0892500c10642d58b3a0b541d48c9c85ab47dc68290f1028e35ba0d7d1731a5d05560aa8c9d02ae34fa0aacd3f035e0b540aa436b8d7a0c4435d831505b20b5c2c893f285bf000435e830b0d720c5416f42d58002346c35e86b904fa0a0c9f28d8c82ab06bc0aa80011a3634fc0ef830b0d7a1ae418a82d505bf15b43f493e485ab00041858315054a297a0d7cd3f02aa06bc0008d1b0d7209f414182811b1a189467541af9af205540d782df1aca15fc0008d1b0aba34fc0ef86b905aa355c01b83b5033a1d7485c90bb0faa087487585ad0fe611241f9863d234e361216acd7902aa06bc16f8d6500020c2c18a82a507762dd20d7cd8f0002346c69f81df06220c540d7836b1a5d06be8b98d651af2000468d8d3f03be0eec543415582aa34bc8b986bd099a1aec26881af1006124a0d7cd6f1aca06bc8f682d5242a363a0d7c3b31aad05566b780011a3634fc0aa8d05035e35941dc85bc835f0c4418a81af05ae4ed468281af1ade000468d8d3f03be13342688d8f092e11dc71c4155835e000468d8d3f03be0c4418a815523ee363c1b5c2d92739055669f8d6f035e0c2c188836b062e35940aa85411b16092411983b906be2c820aac1af1ade34fc2668311062a134416c849325f6055467545418002346c0ef85970772494a206c311062a1a5416c90e4844f000468d81e1039632742198d2e841b355c6c280011a360c5c269830b098e32ec113840d041a48ea299c0fd20ce0c140b544ff80124a3c94644b98dd21aa2211c1e3040e4b721c1c6b90d761c8a1c0c009014a509a1bfc009015648fa1baceb91b3a04dc6d6433994be0bb453b4021a682008218dc0090ae64b2210bc01122b503366218701178502fe05f83fb07ee393205fce5307f2404a010cbd5093e2f6a004c009108d007e23c8d8e8037144c36240138a1a1baa004c01311aa008448885570026002435c8533003d002600484ff00361a1c48c401b8012004c2a080211222006c2ab8551017e12dc344850b0199006e2ab84ff0a42006a066c4eb06e902fe01089110026002427f84e509721c8c05f850f107210943b4841d11c102fe272874920c9002600489110043004c3b484228013004c01087190aae147c05f901f0ed214cc188830b07ea033410b80e902fe0022066c54f0a82182c05f837f119e16cc066421786fe1862010c0bf0aae004c2a7854109d6407c3b485290a1612dc3eb8338803f155c27485290a1649448eb92728027007c00986830aae0f7c05f866b017e155c299831100424504004c0091071008638c85570a3e14841ef80bf0a9e15041c080e90cce2004847860a803f1a0c322855709fe148428f85db003712e439140138d0615242a88557095e004c92a86a90042006c30f812f06fe02fc2588383003e)) (q (ReplayFast.packedGroup 6 0x224126865f0091022618b831102a609242d087fc805f001400080471a221334188802f039607846928c93010617ec965945b0d8a0222017c005008e352c0008d110ad200dc0cc801f0d7e1af426386b909a200bc6b380a30c160fcc86b87950e5a067413e868b24c5028e0028d67098e13442b892b31a3900be35f86b90d7600bc31e86490c0a41e46b9402f86221334a2d92cb0bf60004688802f196200dc35c86bb04d235cc051813b07e6146c3d342698cbe30dc362898a8277028c1f9843925ae145ca1f8d5a81471ae496391651f7e324c87e8d5a809304ec000831709a60c2c26386b904d1011e0cc801f00020c5c269830b098e1ae405180470092197c09d8269880e4b5209dc13b06e2083601c84688277016c1b84049878e00040248d1503c604ec1064049878e000418b84d30616133418884c70d72012413481d71a0e04ec203821f0bf6516c96382cb273509a62bd83c70cb2000421a8ca5027700e426683110ec64b2a024c57b078e196435f84cd06221ae40f1802f0f4a0e5c1f987d5217247c4101860b0ae215042ad86b9027632da023c01f0332028c1e3855b0cb2000418b84d30616131c35c8047080e087c304865f009200b40f780c9041a15ec87e8435195a45cc653420d800234540178cb48093012464b4047803e066405183c70cb21afc35d820d008e01248fc8c968093000464281e30ab61afc35c857b23fe1e943ea83f3217247c4101860b0ae204ec64c4047803e0664051820d03220f1c2ad86590002134c26684c709a200b40f7804704d2197c68a91ff21fa1f543ed928321161cdc2d09447235a01d42b8844d00923efc6764269878e000435f84cd0d76262c2fd86c5273e0ecc68a4047803e08341e386590d7e1aec39c8047131609a49cf824301e509a635d9173180a357c20c83b31992035c2fd40478012196439c81ef005a06441e3855b0cbe09a48ff87d50fb6422c85c8737043a06740238075020e01248b98cc919ee337c045803f019509a68b98d5e841b0f1c32c8001062e0c4435d820d1a0e321c0f18a8515161ce432f8d210e5634a2106c3c70ab6196400083170622075c542865f0492291c1198d15192e00dc06440a38cb20004685855d0146081c655820d1a3e09a464683d500560322134cd1f0002342c2ae803904d2518c3b18cc684d300e468f85810002342c2ae81e328e6018403e80e922d6331a106c0011a16028c1038cab041a0e1c646420d8002342c32c873908c9028e0008d0b0aba19640518c8d07aa00ac064873908ca347a051c31706160004106821f1a1615740f186590072028c6a7807f1a3e1a5c6a1806100fa03a43238cc680ff002401c831509a20644219805f00fe459c08180ac8147002418b830b0002087c01c84d10cbe44dc134859b048210cc02f807f01464a72134cd1f0002342c2ae8317062208ac12381531a8651cca33420d8002342c0f18659041a323451a947304d2197c51f4269a2e6353c0008d0b062e0c4468f82490466191c4a78423198e03a4655420d8002342c1ea802b15ca1f3432f90b91a9e1f542bd83968333001400f8001062e0c2c110820d1a1635341048ae7033214ec6a583d528e60ea464641999a96000468581e31a9a08242b18659098e134c20283170616088435e86b90d760f0c1ea947328f20a746468d5300c21a24345827d03321d6c3b8826906ba1ac439184ab24be199a1e1cd4b0002342c0f18d4d04120c5c185822114690a760008d0b0ac6062c35c947328f243c46aa857d0cde16ac44b8b0914f22bc2106c4c709a610140028001041a0a742bb83c307ee0f1c5fe43c38012000418b830b04421afc35e8d1104120fdc3298adf15de22341d886672906154a14ec005041a131c269840500020c5c185822107860a742be8581078e0fdc56f82091a32522468343c380020c5c1858221000a1544688429d898e134c2028001062e0c2c11083c70c9a158400083c307ee2b7c1058ca5053a07bc0eb8c851a0e0e1e02f91c4853b000435c85ad1cea1f5401a908b19ae0e1c14e83cd88921a321e1c64d0ac200dc1048f88841b000435c8d131ae2196401b856903c60f1c10683c324c21f5484590b9043a067422492f2878715f42c0800b2912349a106c0091ae2000435f86bd0aee35f410685790b02154c0c88d26841b000468985690d7249843ea813b841a305a002c01f00020c5c18584cd062204ec2ca919d0fee0884002945b098e134c20283cd1a9a14e48b283c307f632aa29ccb1908cb45cc6a143cd898e134c20283b107920f3464a87fd1ab90f361fb83c322e6323a1e1c00122ca2bc410482d584163292002c13b0b2a007c2e083170cc20c4412692b700be45cc16a800106161fdc11083c301e6001449d43c386221334a4c92ca8277007c35f831706221aec09d83c30b26054c33082470c650f0e2c985390fee458c8fa831706220924000830b044215241e183cd078a0f2464843cd8aae119410483cd1636349a232c4d1098e11940008d07089a08cc59b455789a2131c2328a3515c60f3422643c380020c5c18582211a2a214c64b8d6b07860f4c51a4539a1e20c54188915f05c2164c000831706161fdc8b185bf267a08842aa81551a2a341c6898d1919da342c68b82330b0e171402a83770a71055626384d3080a0c5418882e102aa) (q (ReplayFast.packedGroup 6 0x22c01f800886c305fc18ac30502d90b7e274850f066a05ac1fa928f228205f404580088067165c84685c900650b5e03383a685ab10ec27c847a8197139c294408f8b96023c1f840098012032a15ec009071d0ace004935085630024a1b42a780120a9a152c009285d0a8e004942a832b00240ca429d80124c92143c00926a904960048124850b0024316428380124cfa134c0091cb508de004934a83ff00240ff422780124c22110c0092591087600491bc841b002431341e780124a320ecc009256906ce0048684833b002485040ad801202b20aac00908c1031e00491248137002436b403380120dca017c0090aa5008e0048022803f0eec92b8360800f1c643eb9134800b00140038033003e00bca39947528e60c4418a82d728fa026c1e38d548137026c1598311062a0b5c53d8a6881370f1c68f402f800a001c0ec801f8136031c04d801f000e1334188802f28b504f60aa8236805f04f401741558faa42e4838402f80be07148b38039062e0c2c000821f0b4a134c26386b9080e4b1c01786590709054609484b68137026c003413d8d7e1aec36e401f800e45cc00f90fb003e031e00385a5000a4e2c543401f803e0014003830b0622026c1b486b1010627fc2fd409ba2e651ca044c43b09c2473a024c815068500ce0448049000e00140198d4922e600046878d3503ce157435e86b91ab2280c8a2827d01361f5484590b9043a47c422486910ae208246b44033801202240248191000e00142668311041a08842ae813d1a62350c0f3857f228a1f543e990b921ce00cc063815d19ba33cc646803b00d203e401190711956022c965413d827a34cc0f1857f0aba0af48a2838b19121f543e98cdb02a2439c0d9413d8aba1af426686bb09a2079c09e8155044e0af46b08269006e157435e86b9211642e410e91f1033a112413e86910ae208246ae42278aba1ae46478c991406451413e87d521160f3410e415583ce157435e84cd0d7613440aa822704d31f542d788031ac5089e7bf822719bd05560f38f7f027a157426386b909a2280c8a2827d0faa089c0aa8ce8844f1334188945b02a303e401d8150844300040ad8d08841b45cc0244089800e01241e8917307763562024c00700920224003800503b329ec54341afa0ea4c1a024c005000e0764024945706220c2c1b48a7b035e0d7c11041af80020c5418582a3035e2952024c31106160da453d84cd062a0b5c0be820d009208861e88d348093012415883d119f1083626684c714c226cc0c3852514cd07661888005000e29ec2668ca3000a000418583150546295c0d7c20d098e1ae4268815588ce1a3204dcd35050635b203fc07f01362b2c2ee8ace8137178c2ef8b7880ff2df456985e11715001e03f8005003e000418b84d30d7a0c2c26386b9000e05549f2947b0cc608840d7809b03b210141138a87079234c41418d52844f00046858d1307920fdc53e41d980020c5c185822114ae28bc1e48d4d0412342a04dc1af000232246428047013632620d7c001035e32240ef8c84835f00040f081eb1a11055600480010d7e1af41858315054a50b416f81551682154c2ca8591076e089c0ec8c8e82ab152c2df400780fe001400f800106160c4418a836902aa0a9416f800682ab007c002807f04d20c44185836900020c5c0aa83830cc608848b380390509055600f8311000a0c2c1b4838323ea06bc2c8859502a906be00f800504d20c4418583690706198c26384d3080a19848fa8001062e088418a81af05ae017c95b824d22ca0a160178ad0835f4e249bb81558cc20c5c188824900020c2c3318221035e0554229426986220c2c1b48001062e1af426686b90d76134413e93e5041a09a421983830e4a0dac3308663271209241108281050a018402d849902aa021a142d1e904190a0601d805d01f204cc8aa811284d30c441858369000d0836000820d1a12345c1428cd6841b43dc141828719b506662b58198833716549bb41998cc6181203fc005033600046888d3703be1334188807f0332295c1408ca319c5066603f819b00020c2c2668311062a328c151407f80fe066c0008d111a6e077c1858311062a08340cc828119c6515c67d917306d2349416b949a841b0184000830b062a47a415141998002344469b81df0d7a0c4435d831522e606646928d3706220c546bb82d914a5066e0008c931a2234dc0ef8269041a45cc692819b081a35da134c0011a2234dc0ef830b06221f2c1b4835f14d508361e48d4a83371af418886bb062a06668fb859d05ae1aaa09dc00103c6075c68340a38002078c0f78c8481130f54a46407fa8e6527a03ec1e303963492024c3d11a45011e0008c8504123252017c001005e0b54689402f8412081c6594005800a00040238d111a9615a401782030092324c1e481e125d60ff40258d5b22e63492024c3170616000410f82031a2215a401b807f1a4a072c0cd87570c6e01f40248d5a80fb439c1d8923311ea3332024c0011a22072c01c84cd0622018403e80e9199a4b2c86383c50b16359c8788d76805f00140238d4b0332007c18584cd0622131c35c86bb005e0ec41e483c51ab6324c6b3806100920224051813b1f7e05f49c380e902d904ee26984c70d724b1c1068406814735cc18586b9199a106411a90af12be26d496340898cbe30da024c3170622) (ReplayFast.packedGroup 6 0x2114286869324aa064422a83591dee4e4c06787ef0fee126c48f890312121c1434784eb0562229a3fbc19123021fce47b842111c51fbe257922c8323245c37588f7108a1fcc0c8850f0d8a1a4c22a809b06ee0df448f89231142240c37d834309c220643d7880b2062229c3f7832d093613ac8f9816a8fe706440c989168fdf48b443547c38f861ed423d445588aa23023f6c8110f460ffa3f4c7b50f5e115a3c0c71f27e9115604d83b310d50646435809b8322026c422925911c5026e04d852b03221c6447b8421122d06460c8809b0a55114e281816106fa0dec24f84530fdd064648f87ed03221fb449187f301361c7c1ae86b50dea058447b8455122e46d43c088190fd2238a3f9c18311811fbe3da87cc8fdb143404d872a8fd3138c3e14781a0a24604265931909da427c13644558dea05841be837b1206230447b871f0e2e141c48b892308a620648da41918a0e142447e409b895e126c3f487af12121fbc3f987811246026c0c1837706fa064433c845509be1fda3c0c50303061ebc0b0837706fa0dec35b878109be1fdc0da86790fda116a3fbc8b124b220ba3f9c4b112051fbe25784b10fd2242424d850303061fbc481816106fa0dec22984df118a239c90d88488fdf140c0c187af02c20ddc1be87c30d6a241c46284570fdb04146c047e9895e1fa4283850311e11fa63da849b0f9a24221c5c35307151f361be8379023211ea25ec51321511176191911888b7116c25e845c8c7f4d9431f87070e0231fa31fd3650f9a2fc22a9c63f0aa51f6e10881f08fa319e436547cf8b2a00ba3e6c6f917e51f2e3e783388f870dec1be87808bdf17bc01747c185ca0b9c5b947a580ce20123cfc4e90db11e561bf8cc1012d1e2e5c38c5f0cfa31ca3c2c50f0ee304940be45338a6613523b4c1d503c23d8a3b1c64d22cd1d7698f8353279a085a239c47708e63c4a3adc0230226029ca06475784d6481a3a4d07b24b2122490947439e263c7c2398f1480fb15c42e5802e806701f401945b380fa16ca202c07d08090dae03e836a876f01f41db440d80fa10321c7c07d071d0e2e03e838a87fb01f41fe43b380fa0eca27fc07d09fd0dfe03e837e870301f41c0400980fa002215ec07d05790ace03e82b2856301f415842a580fa0a92151c07d05450a1e03e8286824b01f4092428580fa0a12141c07d050509a603e8268846f01f411b422780fa089a10ec07d0439083603e820c83cf01f40f341d980fa07620d9c07d0365067603e819c815b01f4056415580fa055204dc07d013500be03e802e804701f40114739843206a202ac05523411cde260817c8e5713ac29246f3a75e0bf22d5c1e11bc5063e0ea8dd280fb16ac03e818f0162210a0e9c1d303be3702375c4eb23cd16ae44085ab04ba22fa374c413096d1b7627284b68327143c8a4418f8326063c8e8807c8daf0f7c29546d3865a26d2114c22902cd1ac67e18f97039e3862355d11309a91a8e061899e8d3b4754a2246978cd617243364691895e454a0bbc1a10329037603180dd01c205dca1c46878c82082495d44bf89c60fac25f4685866a50ea341c56d0ad61b4a18ac17b02f2130418a464d802200340994647807a4aba322c2cb057e040a217cabb15721bec53b42d5893a0b5210cc00104310b6e21782da8c870b9489846338dfa209a1b8c04b06e111a601d8e7c879b144c1e642df88d20b7a232c35708c90f0e00883c28c5b0d1c415462787be10ca312c50926cd07fe18781fe811f100404745f18ade4faa2eac5f10ba9187e0008d1087271c0c1c9461ba7264d2230cc329131d181699593788bb714043c242b1865a0ac22dec001272916e628a942083e300040f84317867a4d0a0ffc31703fd16ce28883b70ddd16be1a3909080671444194834d006509de13b867680671c4401987c285430a841114405a322101477b438b8e1e0e2a2d5c8950326063c2cd88428b4b0d5c18c459b86621f422c8c1cb03c63f222c5c7fb039607846ea4587869e0b822bec71325f9007e20b801e8a97139c89545438a1a49a2233c4af0a5509b613684e514a110a6135916883231c3c939407d80fa0d2444f889504a2220209dc61d0186476203ec07d0a96150c2dd84671102225418581910326094444f8429049101f623388810322063c09d807d1a2115ee28785288aaf082c1048e3c8aa3154430d45539eb2075c7c642079ede081c723455183c2072c6f045498a92053c0ac815b1b3915262a48de9029a368a2a4c15702963b522a0c5410a9204fc0a58ebc8a9315046d181371b6515060a781590286366a29cc157027e3c5228dc30b02d51346273905685731a6c15c4497892e0ef41e48eda892f36841d88d9e88d31ae419a906e88cf0c9c83742b984d60ae2232c62b0de50f062c99200844309341108246877f0f04a1a83c5077e37da230c34b2485114e35a84e10f01113628780ca886b0d548a0442386aa035c0bc440d86aa0e3a019c0330ddd1016067800887670c9c27583f5076605aa1fec17f2726089a1e6c4430242125a1e1c01d002e0a9a1dbc6a30d3e00ba1d9d45906d64c3218dc1f7048e41b418d821e8753143438b834d0ddd0e5e2878788871f143c8a0800902f90e2e28684e90dde00cc3784385a33a42241f0438385964c9a10cc21304320c621b9c50d01c90dc60ea85b886d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d6c41387bc8eb70d2c9c9833101c24cb4007875b28bd209e289834b02fa04849c99391018e4cb4842945f098e0a42412c189130510a617284289027256412b893e8b5716ac7b24801868e4fd23fec017001a044a3fdc01d01f63b3a3fbc20d0cd1161e0de85868fe712c41f142df86aa0b7a3f7c27505c11fb605b80228fd74dec40d47e98a7e48d23f1c34318991f5e27084e318491f3637a83948f7f1efc5c247a18f4246da3e1c72121291efe33e8c5a8f7b0d2c85b47b58bba177c57546218106076a019c6210fd600ca3d9c6bd21851ec65d78117143d1eb627587f68f431f8c01947918df631aa019c0330f7d192e17d937e8adb4d7c83081328a07421c3e2881f0152049436c44fb864e0d2432544df89d60fd40b5803f09b70d443c2808b22811366928836b20fd12f638d93af010912a638a822e894b1c7c1ca42ff8b3a0bfa250c6f506dd115e2db866c85ff42641d6806705fd11560fe8124887b1e540bf409b8d4a1192019c09b0066243a202c34b0a261ed406241818a26079c0c0437786ee16ea1bec0a90172008a1bbc56d0ad61a12093c4ef024e067494440338066136c1be84ef09364a9c25484a111a624241bb845686fb1294481437b86b210121bbc513087a042c08781912546079c011839f09790646289843d09de05ec0bf836103ce0c449014049a10e0dac9534033832200cc22a804906f90ace198905c830f144c3ca817b0f620d82024c90909b61be40c28049104a144c1a5939305aa20ec26f882d05061e8441a404989ba0ddc1bd921b0092517c04c80b10156061a024d21b09ba0ddc1bd8049013200fc058818781420acc42d88510bc61fb43c84049820a486c37c9085098213bc0c3885b11ba0d2c062801b00924e4c0678286830f421428184ef0982041437c834b018a006c9c980cf050e1ecc024c4df030e229444d80490f590df60c8890908aa0df448f87bb08af0614435437d89b611520c3c37706fa138422b403388aa064426c84fb123e248c019845310d500ce27a8033030e23023ddc513018a0d2c83f92510f6b0dac0be47b18142079a27dc19112111366484892308aa13640c3884511821e7490d8917085a238a26cc45510d6211436086b506ee464c09381211dee0dfc06787950966240c47b84fb0f62041408684d9114e1a3433e8d508f631374a2f816711820cb438387f3114d1e8e221812102124a823d0c41f106d0c5618a879581a6033c01146d986aa08dc0bc44df89c21fca26cc37706fa0dec26c87bc87ff0de41a884ef02f205fc08f84cb06fe1e54259437981a649f20c8c3ff08aa06441bc84db831223021bcc11909b6486c3d18115254a0de415e890289b7045408c84db254a209226dc379057a20ea1bcc06700b604fc1bb83791bed11ee37a822e87ff0ffc28e845487ff064422a818506f20df427c847b0f6a202c3d081890f622304415837906fa13e423d872f10360ffc46e885b106a41fc92880a1033a114c069927d09bd0ffe83f809924a20cd427a837906fa13e423d87b50f4211bc04d837706f6136c1ff85d70db243146a38d450f851ec61bb837b0f62218c4378857104a13bc26e921b282e421442d88510132178c1ff47b18f6222e4462882f26321374a0b88a3110e0c7c3e386cd1162175c4da80b308b60c14409817e8f631ec441d921b11ba1ece20f88ec8f6313bc84292a7064e0d2c40f846f108a0dfc069817924fa1ebe97d80f289bf23ac6bf88aa896706748e6445b81a61ff216ac32706960ff20c8c45503221124237809b06ee0de422d8d451a8212cc1ed8c8b09b20ddc1be8379027e052c3f482d488b7136428086b706ee0df43d887c30f5a137a0c8c1910136116c4348189104a215c90d87a390b6026c4348503883e217a22dc4550312116c42688c9243623ac20f88fc89bf04dc22b445b89b20624224846f06ee0df41bc91931dee045416a87b50f5e115c082814b08b6026c1bb945f096a018c34c8df888b722d420f882f0cf622c222ac09b121d0aee0d882ba88a7464c83f925106d63bda0c8c1830a061f3422987b50f5e064404d8377030a245445e891324a21c4408292730cf2116a0c8c4530232058404d8455030a137c489883d24b2237a04dc19110021c7c400809b11a6245c21587d6832314ac3d1844903221fea3d8c37d06f61adc28087ba8f471fbc46087a31206248c38b84e523c91e8e0c8890910021ec43d1890301361ecc35b88d3094621ac0b081190f86138c3ebc82b11c51ece04d83770f66247c38e87d7202e128c2fd47b3923e1bd43eb852a8f630ecc40047a38322140428483b310c9115635b85010f85064640088450322486c47141919002142c04d819108aa13ac97f883e8323200441384ab0936142c04d84eb08be4a9c80f85290132041437a871d0e3e0644468842b120106461bb837d06f6137c22b87b30f621e8c40783ff106617740c8483392361f1c448482ba4362112413c50b0e55200e285918090031fbc46047c386fa0de43e145b99dee054c2dc47fd819e067433d47fb813612da3fbc3312146029c0b580b708191fce1bb837d206219f487a47ef830621ac42289ff203e228412988968f7b1ef422b4455885620ca0c8c09b0856235a04dc09b10d61fbc0c8863d108a11541ae87f3089a496439147f38fe606423f7c09b10d6) (ReplayFast.packedGroup 6 0x276c4fa89f30d1e27f206ec18509f21aec3508517069a179c0fd80dd26324e44866893d096a070c49b851523264e4c995856d053a0724143945f0422501c0f8cdc91295070e19281f1115202c485b945f05321d1c3a2853b0386154c4df40dd8bce0c941a681850d760e2416785151dee464c9c9813301fe169406e4389a19a22a445141fb8e6613e42f3818503f64932167c42d105507ee27c90cd0bce0c941a686a1110e02c485b941728be228c8c9837b059e0e243ae81fb0a761d1a451ca1f282e228a457d1931dee19340aa8166915b4f4c98f48ab885a312a444c0b10662464ca0b864d11112286092919290774e443b08167098204243ca88a08fff02c41989391209e059c1bc84c70212031c98e47c9865607dc3ff87c889f3062427c445588aa4c7239ad13327f2044a27cc4f9107511f634d847c8c5b1cd43168069025d1f8e26087e291530d2c058876128be13049c987f902f913e627c842d2095229e06b887c8f870d1c83d87c2914b1ccc588489da0fe4a3c44e80a1024a108a27cc4f910ed22860bd80eba5f603aa43ec35102fe05e426088a089f31a8427c887d1137035c3628423098222843f1c7af254d13e60c287e310fa3a1444d88a509f2107c62c44f99d0a13e420f8c5689f3226c453931909f222a408d8d7f0d36206440d880b0e5e1f1c8318afa9153107c5d548a786960be485b48a58e660de440f88a516d22c241288ab8914b107c5c0868f188d228e5148a1b0d1e27823f1ca1f1d0a226c63587e31032202c20f8af30f8e313a450c37907fe047c1bf863901d600ec0b4489fa51e44cc928489da0fe0284928833509ea0d441bc837f033a0ac43fd85e90f81226e1a580b10ec2517c26093b702fa033c0048899807603d23f1c7e316b921ee37e8c3c8d431a8443d88990036265244cc18510f628322f0c5e117d921ee41d887b10f9225e9e18c3a912b27242f18a2491070d3c88c47b38c52220a0dfc1bf049508961a7833103ee02c483682250f6608741069360821f043c085889181a203540114847971a1f1c56847098a2e211c7c1870918f50ce619c82ef2295221e39981f70b3521d60fb81f10b35207e1939453103e0dfa0f8c0b103e11d6e98c82f88d431d6c4ca88750d421e643adc8750eb6221c0948c210e2a2242445c18513ad221e43a875b0f7706143ce842d14451d6e3ad89950f7621ee35088748f771d6c3ccc18514191d6e43a875b0f3211ec20f87bb085a26723ddc41f0a260b5409487bb062a10b443d445da4a21ae4193834708ba1d7c61d4799885a1d6c0c28a228eb71d6c4b188750d4206144eb875b90ea1e643ad482d810a4ebc445475b90ea1d6c44a822e8eb706145158185105a1d6c443489590ea225441d86a1864e1a8244ac1850eb628ac0c286f5110f28a40c289cb0f8e221c404489386ce0c620fcc1f901cd1d6e3ad8875064a21f4350c3150d4121f60c2887c91230d34447c36f244e0212187d09501620c3c042937328bd22363fe91e88b370c9c058859b282a517a15dc2e90575222e84a83470f352226899816685230a4485b4887902a0d0c50b45d38ba60fc2442c5dd0bc22732441c5b50cd5174e2e983189103274c30989d8897f1ad425f47398ae61ce23e5c35d0f9511761a3845c8f0b0d443c2468f893e1a3a15cc33f057112e62cb84b88e0f1c1c9904849909231c234cc05b0d3107c683981f706920c940f842b982360ae2064c3d5019121fe1de90fc90fb107c50b487b976a31545bf8429188921d60c4887490f3061436ac9ef083e27c20d9c32f03661b5243bc41f179d21d65e7841f178521ce4398bc1083e2f32439c427085a2eea437c5170c7d13be0f3817c832313bc289819101560d8218ac5130f460c5405580a10f2a079c0bd43158a261e8c435831503ce1e543cb486d830a27ea435c32d021a059a434c08f0f81219e0c289ee90cb18545e6479782fe0c3c3cb8360895b12b48b8486392ca24e406189a090c324dc351c6a312c507ee0fd863490bf07bc0ea8fc88ccb070c8b085950cc9216e6298b670c3a31ea42cd0770b2e460a0fdc1fb269d215e5b4870316cd07c60f8821e90ab13048c348538a224daa350c34b02520be41b4427788821a8413b48518df230fa169c53b05a51d1e3a38222909b19ac34b863a8147028c6494225844a15cc10f484b978a1be45e3470790961c243838c789093212438487010e0e31f2425cbeb0e062fc2424c8490df21bf45f6484997de1c0c5fa484797e61bf45f548458a22496a421c4c3262d13c612b896482ef05dc10f42a389e20a8a04dc511013520ce4198a28891b12348c94841981a40c45ba40bb817610222d2c6bb03ee16923e0c7650d09173e2e7809307e117b62f687c1172d17b63e085ec8bef04ac09180228bdb0bb45b645b396e62fc433e8bd6876f0d642f685f7076e16cc32f931e907f0d0c4cf483d8fda413a41dc41f133d20e64d189ab0cfa25ba41bc26f05c11e5e26280968cef110433b4443803a110c3cb47ed814e1fb241ac51306aa05fc0be8121046d1d6e3ad88249067286c33e89e0905f28a43818a22905b28ac37c8a289057061449a4827830a24ba412c185126d1ef692689948eb7144c198875b06aa07dc0bf817d01b2079c05b8ef102cd1d1610f82230ad61d123adc8250a260d2c0be8121018a)) (q (ReplayFast.packedGroup 6 0x496415347938f263162207d0db01990b3e2e287a085831aec16082cf06310cee135833b26e2103a3d5c6f526c618fa3ccc0b301e11e5e1a091148eeb0c9ca0847738a7a47223b8c1dd1ce1064622d81908ebb0d443b847498e4e3852183c3070f551d166f6814b1dad1c9e1e283d107a637ea38dc063217e4bc237ec9c70dfa277a371c00f25d1182e03c80770045093e2b8824f0c151b8620f87b90dc51abe2cb802e8bb7176c3578b5f04ae2aaa2edcb2b17c60964539428ba0f60a2a25ec0af01e9107e280841e85170a2c3a284bd0dc107d618e81f50bb50cde1c990ae85172c0439386e10e8a1c6c742879d212a13d4953839524e6021419b81050cf20b8c63a8b87063a09ac145877316c21adc0fa877f02c22882393c7491761081618e8775040a1c9a3a2cb010e92494494787450eba20d406b87af08451d763aa875c8e8b1d145f2475d9656094453947498dc216bc3a48be48eab09741298a4e8e932c0412e8aac8e8f0e04204474583062882398c73102ae05046dc47319bde04fc78d4701887608ba37ec19713750bae1758b868dc30cd44da86e084770c6411d82e08dc31b8461c42a38bfe0a8a370c6e118d91be68e382e08de30cd427a921c8ddf071417046ed81ae03ca2edc61d0bb51b862108c5085d70bac55646af84c6096c527464f8c261b82319c53d0b7d179e274871d0a51138e27186e08b4b022c073457d815a3b2c07a448d8afa12348bd456da71a1f1a27ec6f10dde1d9c2cb92ed0d5e120495444ef8a2613ba27dd2c7258512fe3aa84be89f30c240fe933287c70f8c1d244a9865a4c44084837f02d90ff618a83fc88fb42bc1569286885b0bf444182fa87c70b5c1c9c59922e6092a16dcfd907f2392a153c02501ba2652012c0dd03122f0c0c282d5004a033406e86a1069a283428a832923261b149c9932b0c9a065414382a6859f0b3c10042d587260b5406680dd08a6209a16ac0dd07260b540c4897a85ab1a841c989a5019a0374216851505aa0b6a1c9c025019a1a8421683590a2a22248c986c527264cac326813306f603fc0c480cd01ba1a845e182a786b21aec193945f063208042d888ac8123046c08c89e4804b033435d80dd004a062477b8393065a09bc98e82bb012225ec45082f3054d0e4e066802508a6062428a80dd0d420e4c4d2896912f6265c34782d513210e4e01280cd0d42037422983ff18660b6e62084f916f50aee8c983791dee047c1bf886b0f290a9e9f0886a804b0374012818910cd0096066802506a61cc2012c0cd01ba1a840c48185104e281c4ee89ef004a1e744db8a0f14161a3c502941704be2712066c4a9019a0a9c0c48872854f0a9c06680dd0d4210b41c98c3309fa0374350887b0b4a18cc06e907f014213d4350851705764c6415884b501a64a9402e806b07c60b6a1c9c42d054e03744ca84f520fe41ec1ff8379114e028422e8215011a0ac43e042a7819a062443980dd019a11f427e86a109f60a9c2d283930c6615b42f3463392e635fc321811b0d36206c4b4872f2632418c4c8456d915215b46bf842717410e4e4d28c35174622a419f8c1b15d644b483a83928b4b30c45d28d7f0c86046c34d881b16f21cbc98c906318510a9e06e82a70b4a179e2138c228b4b0a9c06e80cd09f6265428b87c3114e15b43198427168515b640c880b0726109c57442a78d42037406684fb08fa145c6188c3f132613741ff87c306f2229c60f8c2915de2d24347834316f22064179826f054e202c3e844fb830a0374066847d09fa1a844138a0709f627946bf864302361a6c40d89dd0e5e4c648318a0489f7283c50585170f8627141c98809102a18cc27d89d088fb1bf442842bb96f6190c5d3422f9afe046c23e40cd89520aec06e87010df2061411780cd085908be37a884b045e283a066ce8501990aee06e8c43057603740c481850ada169425e89ee8adb1a8406e8189030a15b43278e8512f62dbc2f386431721193e0c2818901ba27bc4ee864321220d1c4f2456d8ada281a2f3c6b920f622722d2ce85178515b67428bbc8577062406e82bb188512a606e8c42857712a406e86a118662f0c35080dd09fa10b44ca87332632226c5d38d7f02361a6c40d877b0e5e418c5a282bb151d12a606e84a916f6061406e8643141a26545d380dd07fe310427cc68f185512a63508c3286db0c8c1b6442d81ba1e620e1d3f703850f0e10b913282df0a1c0b742a7865a4f7c1e182a706fe1e540b684c10f2d107e08d869b20c50ffe1bc83ff019e089c259819d060e02ac1bf81252275037628e80dc87fb0cc405887ff10750e264ea826113810ca619880b1115d03760c480dc853b14541ac93591ded037619480dd10ee13e4350838909521ef428a81c306b24e4c77b86bb0f6e033c1fe828728be02ac450829d059e02321fec51505aa12a420f842d188a2dfc3478c54871313e435084a9083e22aa194c8790f7613e2167c23d115907ee08d8119125500963ce8327069a1aec388921324a241fc7d08c0f0e9246ac10a864f063244fc01241c38a2a0d649c991931dee1aec1948831181e08f437640dd81ba070c4c184f9030a4e4419580b102ce0dec4fd41c381ba061427c86a10662070c4d28967125a0d6428a845307fa2614347897c83870cc427c86a10162505c83d81670386072644c837a8387) (ReplayFast.packedGroup 6 0x844b78025019a13cc9538105030a1b6428e82a7080a269404482c10c861e644bb40dd804a033404e85e510d902760248025013a064436c80cd054e0d2c06e829d269a0c7c22e89630db2137428e883f1032202c36685d709d911760c882c18db21c02153c6d910490646024851d10da03744c182a7032217a41ff8bd708520b04589812916510b068188429101220541a182c0832314744c182a710da037402480250e0e2f840c8812917b210a43d544278f761d5a024c049084e1e24213851d130a0a9c2f489b50166181433d8bdf060a0644306889909dd109e28e87af289a0a9a024c7a100921e240248bed084e2f42024c51d00921ebc3e18405134a11743e480210a0625b432189748a0714744bb8643084e25aa22ec049080a0cd4947907f004a147428b880d0f92008437887d927b603340548503024a117425a92a5047237244a289488fb31f2402489630fb2252412889548fb309544ab47c98a3a414415347c3809220923dcc9a90c2a258a3d7c04913051eae0128b990db225e23d0c0250e02012436c8bf482ef07dc19581770f9112b635c8896824f144c09384ac8f3703649424799926e140c4d147898db226aa2f2c5e51305140e19385028eaf2cb43098b248e2342d433343ff83220ffa383c0250a3a17a40c48986853b0d2c2798327210e4a9c3e2829c8e0300944d641c981fa044a024c51d0f410096012851d054e06240c289fb0392260a012c51d004a209428e82a71dee13cc02491928db31474012445b82c2116a0f9c1f31b051ac63d789ac8d170174097462f8dea1e6a2b3d14d0ace05a218ed28122c50a3618e819705de0a32315c3a70606019c0bc45e98bd218ac15381850312486c36989da8c570a9c2f485e501b917a62f4868f054e11bc0c28189243627ec1539051243617941ff8ad7164e094453843ff936a0c1433d80b307fd18160c2818913f917a6153921b03121e845f845e581ae1e6222ac0b30f32016c07a440f881e11544ea45e18f761ee20f8c69b03e116761a7922889eb1eac383422f8a0208ba253c4e10ead10161938404869b24f49ad41c3a662129a04fc1c3161d027613e834c8007027c001809c893b453473c80f488ab103c4404445888a082c71d44458bca3e3a1c4c5710d150db62f185e0854719f4620421184220e2214dc29b140106fe2ce9200811312740444021837e0a8c153931904fa0d344d8851704d21c440c084f70a2a036c93e89a5031200844c389710e0225f2151c6d3054d03b6057807901d90a1e42a817c837f09f41a684f5037e006c44d41f18fd635fa0dfc27d069a13d419181bf0a2a3bdc8c9878901b21014134828702ce1ccc30241bf89ea09f41a683490646145c98c840527b626940f8862f224224f425a836d054e0a0c279927b002e036c0df92a70db24e6c14c87c11b92183c4a689410dc2251a0f8c4f50646101413e834d27b64c6428b893d096a07c439084451c320a9c0a5813f05063ba479c806905321ac44a541f1a6320c8c2028517096a24f413e834d27b61ae4928928f20fe042436c84550266181403482a3268a07c227ac02510490db61a482f30f860db20d9c4f5242617a40d9453d8a221194422862b0cce16dc29e47c3a2421c923e0c06327a11b56a1685be8d3f097c4ab41fd84c2097c4a141bb869e06ec41b40d1837a20da04bc1fd01a20fbc05280968a7b0d5c372869f0da90a8e29d853d05451ef682686308f47046449b471189e6183415845918b221f62381d0ad24011b560ff933c8d43410c81684791e8118a601e93228c2f217c9cc452fa85a4d1a22bc7b303b2115c3fb41bf8c5206fa25fc05f00f5079603581e483030d543d1927b046e4a140c0434d81ba0d3222dc4bf0f2d0d361a6852f01990d3622d832323c2116c1a681850c2e1bd49ee882e8c2f0a9c297c45b2436209222dc189030a26c436986d4804b486c012440f881e187430b8a26881f286430a8a1485ab03d483480f0857718ec2c7866c842703c481e80f48423084412d8253139108464fc82551385070e06e888a832b084c108840881bb06540c482bb05aa2c4436980dd0d4203340e18857054d037606e8b228577065420782bb0a5e2c42207c19505aa103c58842d5832a258a15dc19503122cba0cac45b032a1f043e187bd0d420b5415d81c38e22070a16ac7ff0e060b523ffc0dd16f11ef63e0921b0f791f462a393e68f87116c3ce87c088f7211c5bd445b8f7a11ec3e043ff87fe116c085817926fa03b23e0c19503122dca3dec19512dd114e1908ad0853b44cc3fe912e85231acc73c938283cb0bfc363931e832b0a440f283fd062a114c77b80cf06b214549c9819483cb0a4428a83591dee464c9c9829d065a0a0c9fe81e50d4204ca3ddc61d10c90a46207829088f7486c066440f8da60332148c189052211ec0c48291081e062443782908f73185c5e942918522260a202c4050d410a46191834b0a2e0a9c4d6931920a20a0c27992a702da101449e84b52726269426687b90d5a267c30e82910f5e40da148c5b105211ee61a582f312a249f23d7c69b12ed101627992a7080a05b2160cb9302522f220e4c0b3039219ea15dc0dd16f902b605680f4832b0aec143851506b24e4c8c9864d032a3bdc196931910ba0b049ab470981a61d1a207c6f50e120cbc869840e8f43))) (q (q (ReplayFast.packedGroup 6 0x3daa1bac2fd06e90b9e1738a7686eb0ce41ba42ab855609bc17d447388e63f9207bc6ed078e03da390cd9f078e369230ec61d07f60fdc721470f85e20ba45cb41cd87f60fdc71f8e37039a390a30ecfd107f2391a283c091022e281a173c2f105ce29a21a0c3410a0e030c0ba861d26e91c165aa861316d51bb637683c907623822376cdfb077a4012362d151245e004a2f0c4270bc22cc230ac7952521131626292b089fb131494a44ef93de2f1c5918bbd177604ec5c8437b83062faa12cc25904cf060c511425993521f0c4ff8b67203e094c583404380860dea0bcc28b009103ae075863d02f2006c21182590c9a459c376817884b3108c06b834b05161c84133873b06dd05e631e828b0e4203ac9fb825909f903ae25680eb0c2a414427740eb81ae0d54256801b10fa05e4277867b016603aa30ac6151136096c41d461584aa09843ec44ff86fe03d227ec89b04be20ba12cc25904aa20aa277c4250856222a26ec6150f2512b60048bb90a06096c0b44461902a0d0c60341e58d8a13043b0416993fe05a426e84ad16a905a60b4844d13fe07920b4c9ff02d207963f1870e82d327fc5aa84e702d21c5c4ff8b6b03ca2d7434884ac83cb05a44ff846103ca1bd437b844d16ae10845a641e583ca10ec24f822f02d211844ff8b69163e1a3c45244ad884a2cf20b4c16909ba27fc2568b3c89bb143c34944ad93fe10945aa416982d207964ff8b5a82d31d140f2816909ba04a422489ff0c7a407c18a84ad080a13bc1308ac089df13bc2148261157d13be1308ac8895b0c54275850f0d72496461d84ad20fe21a422144dd93fe407c1308ac282d307943de874503ca211c224863d09fe1c1428789ff06b204a427e8ef7019e13bc8c981210b724e4c275831506fe17b417b8169020a00ec26e85c1079d13fe4ff8ef7019e464c27f8b68908f1ef43fcc4eb0d211ef64ff8b5c83cb0794387c9ff16a907960f284210e1d07968c98ef70a1e0d649c9846f089227fc31e84250f7a1f8c0f287f90cf51f8e2108b4a8f7b27fc3de842116651ef625b854a8e1f1ef438791408f7b27fc18283510f7a26d45a747bd8c261b844da8b168e1f033c4ff8b6b13fe18f430986e1169627fc2268b1f0e464a3c3c244fd89d21c3c27e91748e8b27fc5974737908e0a2c42546ef8a161c7c06546cf80120a722d8c5af244513b627684cb0d2516be29d93c8898f42ac3de43b3910a27142ef8a0e857b225450542158232046c4f541578b5e0be2062c2e504d619f4367400980120d2c289817d02424e4c06281570f2a0dfc10080f4813f225c4438429013d080601d803928bd05b614c8566801300240abc3b3019903fe3a28157029a369a004c4c701fe002495240ff80121f8c9db4009801222a406b80ab01421e5407f85b10402034c15e83b3096a0d349e9931f042900261a5832702ce05b426093b702fa033c3268008898f0d2c19384c702ce05b426093b702fa22640aa44c786f2229c1a580ab06fe02c40508125114203fc13a82010a9a151435486ee842b0d2c1d98327030a1ab426380ab06fe028407f8215040216c40058545206e429484c90151f8240a41fb83b1082a2272263c16702da1fe439b40ff86960c9c45c93b702fa03fc0048319098e4a9a45cc34b064e1304266875f254d22de4e79162916b1f640d888829167194c3248659207122c67ad81d51b951a9e7ba86668bb70f2445840d1869e1a9c06840218042176a3aac0210ea90a2e010828a8f1700843c5401f8042007a458c02125cd22be0108afe915b00849a948ab80424da2451c0211ead2276010925c91370084562489780422d8a218c0210861222e0108c1c9113008461c4439804210e221bc021086d1c36010870c910f008458e488380422e52440c021176521ee0108c2690f300845ea487780422d62439c02117b521be0108c6290db00844f4486b8042277a433c02113ed21960108be690bf00845df485780422dda428c02116e1212e0108952908f0084581484580422bd241fc02115d920ee0108ad89063008452e482f8042293a415c0211479209e01089ba904b0084533480d804229ca401c021155d1ffe0108ab08fef008455147ed80422a423f5c02115391f660108b2a8f93008462e47c3804231b23ddc02114251ebe0108c508f5700845f447a180422d923ccc02116091e2601089888453003400b8229209d01ae035805d07c91d5e0f181e119251d264c18183126d1c9e3918d810e411b76286852b0dba14a2384c4af1005079606781e506b2047c305870907ca15ac8774707841a09360ff824c8d7f15ac85e46bd8d7a1afc0174701a8320ba44b843ab84b2095c4c0420b80c20eaa103c2070412082c71a40c9805a156c06446fd89d64c4236cc0670d8d1b362108b808c0b00845668b0320622be22f4cf3702e63a922f2c7490e4e0f541e490108a3b0084346878b1ffd145e01086fc85d70084175450380423042063c331018e1fb410f44dd966e2c3458a84a7167d11760108bb0880b101422e87050df631ea22ecbeb0dee2fca202cc7918fe1bfc5f842c180422ab2153c02116010a760108a20832300845c3418980422d820c2c02118c903762ef85dd15a9033601089a6813b00845f2408980422f2a024c02118e5009663a802183120124012851d013a037436c80cd20a2) (ReplayFast.packedGroup 6 0x305c4ff8b3d028e407c57387c708c220220a3c5030db61bd40a384e90af617ea1dfc4c309910e1639083c907aa3b721c1c119022e2992165ce691e26228c78b40698336092a00dc2cb00d2006c8cd412d8cb240fa00dc01b07ce4674165806927ae16842cf83bf025a144c24984c30242144c29284ff0f1104b609681010926142c281401b87ce0b2c00d869d0a2645741c2916680370b2c03483e70706040409683850036020a1f3d211233a12ec1f3847b0a0648b42fd44e380d24f1c853944924490d5e1ab91d28977467416583e10ec511ee8ce82cb075e1d8c1df445b80f6020c03083e0851b1ad41f58783243109864068183104d043e1a187ea8187030c087878b0dd64b042d98b8101861bd45c18b8d0f1613ac00483950a52476c4198b1109ee1efc21d847b0232116c5bd40c3821e2e343c582610e3e0a344198d8108be13ac1ca87fd18de00fc8ed8b811622039c89987bf01864e12146c00904c325bc3c585b30e7627fc588901f04a62b42087c96f04c200244198b89171a1e2c411901f24362e3c08786f7051909862d98b8909762dec828826115a112ee3668b8888f7486c41c4459971231e433e8c60863306c4211404981da012204ac0950631114e28985748847107c3be936e81a7144c069936c8837024c2094367862644f2127c0470692093c184875b06d10c0663d8f4717690afe329800a849f207c1a480d5048e4c6433a90b6822b045455c4239a15a42ba107c1190236279a048c50701222e8a0f9c349111e011e1a482cd008d048e75f813f1b4d011e0918823008d06be29f92f481331f448ef40478246117c04c8d81020a0d2485b82e310ea486c25292430e66011c0f98c78808f21d41a481232486486c18089ff008e1a5415f820f047206bc127430182460d2492189ff008e1a5439987cd06022e244f0921b10ea208c23d81af04710c062528122859b1bd484a4123824605e402386950692486c84a8875004a1b3c37a93071032202c44482278f8e0a9a091c395008e1a940bc828b0e661c543728729059a0d9c40b824b01aa486c0918227115e2e2443784590f91011e180828b008e0122180c3492486011c18084a518f10c06023834924860afe55c887504be2c22144cb89137a065c4e4427f89d20a2a0c7c5ab0396063a08acaa70cfa297a023c115072a1c7c37a83a913fe1b042ff82e30e6621d422f921b0e4e0264082810f03e6083c0238238849f48ac54a825f15e108e655d825f1615083e4df825f139507ce0878b89187a2acc58385e30f8e177440788110eee1dac1448301041d043e18f8452808f0d1428485ff069e1ccc08a83a9072a1bd438f921b08be02ac36088750c121c9c1b3828d03e60304087889122ca0dac12780fb10120b843a68815047205d48da82c5027e011c57b41f38e6617fc08a83a9072a1bd438f845f015613ac360872710ea1dd490d836701e607cc40f805d0c1d07ce146810507520d3c3fe9133022647a428e80fb0d2206f48d280870c6207cc13f428d8d822e0403f8b7b0c26138a13fc34502c21ad41278809101e20543bf8777236a09fc550828d15ed093e91590311855080610b808082571f448b14115872a0454091c875054e097c16041158f861bd4360873302460454307812b10ea1dd440f878b0d1a0a9c0c882c1032e3a0409f81371b9e0a3434c87770aae1b22095c5ff022a030428e82bf037a183c2118733069e21d43ba881f0f161a3410086770e0e093c0a1812a849f030425d85b701e60f6c2bb865f02e6145c3dd8f8708363e8a100c68d0f160d3425a812b82e6145c7c941238bfe1b043998009049e0304091812b0c1e207c3c5868d069a12d479b412b90ea1ccc3ba82cb04961984079805d1536207c3c5868d069a12d42a98ee71062041c3fb412381820804095812306fe03c2100c5ff10ea1ccc3ba80c106ce1b041a7860f0a3a207c0de82bf0f161a346808f030cee08ec3838f4b040210643f5420183c2078c6dd8f3d040216dc040424f8bfe0d9c8f087330c0a183c360887524361dd440f80250f16093a307c5ff0e6619d406a851c849f1b0430782a7049e215c0cb87ec8c1f399478180d5044e1a32127c6c10bc64864404874d0c4a145c77f8e651e060354113824e8c0b0d9c8f0802510ea1bd439986cf24361b04312874f0ea6202c40e90cb0c1e1f0440f878b0c0a1b2c3e384e110f517fe1a790b68bbb2e240cb8b068a4f17fc2ee8527152d17762ef85dd146d17fe61e8a3f0bc62ad22f7c5ef03be07b47cc45ef9fe2078c7b7451d869e1be20f2c3f90fba49bc21c415d8b924b1c31d41498b2643ca0a3cc170df630620a2c1471e563f6c0a28e06828f052478981471bcd05260a4815d1b61070e428886510f210a444141258976070c7f6409f813e21da076c28b019903ae31f87250a3902262ff85ee8043002431e80890041010e02182b28113022406bc1e5054d0226004828b0c7a1edc42480d70036108c07582610f56022443987931106108442f809701da04923c9c179001215b4321885f0da621423b8c1710d9d1d1680f809c88230bc45f541e988222a7a0e8c1d11b2a3a2c0e78e7a83a307a46c981d11b2107a60f48770882310444de473b9066060c2d945e187b64a2a213c5e1084e2fba0adc73b02b6050479a473b9fd6050c78d46ed8986)) (q (ReplayFast.packedGroup 6 0xecc7e7451794da060c4db451587923c8a289c13f1e75142627584a8875b12c494b42d9875a484416c45079dfa36d40e78f0a89ff13fc281c3b1077a381227fce130792403a27cc3c91c350db61b68bf088f7178c5194095812a13521eac3d520160ef470043d5879211ea1b6cbc30bc62b72037c06f155109fe1ea827f177503765f880dd06da2b6a091c123029604dc6db436d8bbe0db461e44e989d21c648f182e889ef13dc80b83c91c3113de13283d11c090ae615c8bc281a3034407344f58b2611f2215c0e908550d0e82c8342876b0ed46f34429885221b2276c71b01e504b6329812c89bb19ec22a819c89930c148e044bb882a105c74c44ad8ca60cea251c585082a19241f54497869e07dc9d4449383960452246ce030762384223dc3b11c1d11d691780f680df01bc53443eb87ae43fc1f5447380ea47ec212441fa1fe107a237d28b05ae03ca235c46b046a08c4786446b9cce08cc73544658e8611947ed84791fdd119623a847288b70f4c4ca440b88b60a1a046d33b011a102a230cb9b16a2423a229c79906862112225c183053910fe33886ae8757250c1d5895c887306bc956443786fe4732218cfb703963e021d7cfb103963dea03ac3af00e910961d785ac883f0ebc218441d875e10e21f5c3af086d0f9e1d790ea87330ebc1cc43d7875e44720a3c5a7028d0f2e1e5814687ab10940a343d3883a051a1e4c3c9028d0f1e1e3814687a30f4c0a343cd8946051a1dec3bd028d0eee1dd814687730ee40a343b5876a051a1d8c3b1028d0f161eb814687670f540a3439b87a2051a1a0c65907990606856818084530cc4114433d83ee13e215ac9b5056908461ae821080b3163402c41e5878e079219dc02d0bb50c6632e86be862f45241454007800e0a2a174d13505150b961f380ec82d305a4010419383260a2a11dc185287906e61a7823a80b301641cd81b880271c4c00942b998861bec620426b89d645bc01d863884cb0f140a342058eaa226c12b882a823b08242b1823104ca1dbc3b687e10c6e112a088c5d309a9006600c811d134900662758d810ec2006437a81f32436142435b833d022e058408282b906820ba45a58ac716aa0fac102811116b6107c21d9204840b0cf40b08b1104d60c5c17282050ef10ba635b811702c204ec57b82e917020b9419d42e98222311c55082e906310d062848b5d189a4ef43cb42b98d362bf45ae82511551006641182af0d5a00240988117003207cc7a8869b16ba0d046264019a43613ac3b0871d0e3e0ae438f871d243613ac3b0882306ba006215ccc79160e30f42b68c6680330abc35680190d362bf412f8aa880331824005801904be149a08ec46f1b0204746bf864310361cbc20f83b2823b1f34351811d104626b208ec9a5023a1d44397877b0572107c6c083b392de04444d142bd87660af2036c5a100da142c84c442b86d61522208c0f702a619aa201d2f71b590fa60a3833905fa020c230420180ba08021f2c05d26fa47bc097414387ca05640a18db887cb3cd409f8e1687c7004400b8080879b19247f943b7812603c2133c26717d50e7e42d84dd0e090e462308146870b170407b4369803a005c07342ff85161c7404242b185161c7429542878bca0fa40a3428393f61bfc515427f8856051a13cc411156509a65c482ed17d508de21f846a8323051c1c28805092d061613f84e90199006600c8add0e3a2c220c0d2112402091a0bfc391028d05c676c814b1be1049e904871081d71c7c0f940db893e2f5a06cc0d701b2143c06640d981b203ac200840306aa05fc0be861b06d6146a06cc0eb0802100c06c81470a26036c2da839d0309036e2fa80db03b103ae004812701d6064406c8147072e09a2093c19101d608dc17d827881d703640a3819105060e7c06b81710a620a1c15882ff0d9e012436080d9028e0bec173879b0302049c07542ff895e0fa2158c28701b2051c0c8839f07b20f341be42878322144c1aa941a85070e7429e427981da0a1a134c6c72756426211bc51505fe11920c8c19101b2051c1aa82830562150c28784e7228213b48a486ad02fa08dc34c836b06aa03640a3826902d61a3418582790c360fb407b85b50b6e00ba158c0d701990a1e1f183b6850706441aa864d050d064605c8834830b03640a383e5007220d206dc6bd27f5036606c80db09ce4c0417d40db81b2061406d877105060bda06cc369030a036406d819109ce4c0415885ec832322ac890845d05ca06421b4c369075e035c04143cf935626b437d898286d3061406d83af08c2054c85a85b90cd6036c1d78355079e054c31582390cce144c18485f902fa0da4a3a91810e490f8e02486c109e906161aa914101ae114c23d89a5075e0f8c02486c109ea3bdc36081850d5a1c9481983910f5d11ee06b930d01990b9e38782e688c349dc6f283bd1f990f9e197871921a501ce039814681af00244ff80d6876f1c9445681852001035e160809d04ba035a07bc3e501ee051a0b7c32d02dd0ca62fe866c808702c419483b70086088a0a3c3e7183211840a38bb888c300242fd43e78bf6140c1f38713182612b44c643e7931a17ec28184ad1826123436e4147828e140c2fd898d13fe2cf41f38bfd180e0d0c40c880b0a0626342fd84ad1826064c60b86d307fe21021f3c503131a17ec2568c130326) (q (ReplayFast.packedGroup 6 0x41e012850b0b3e168424c40c7818e2692076d1570049033603086c6818f1ac40fd8f1e813b041ca2a4025813a033490d87af004a1f0c21088888153162c0f581d280931acc9f89382804b009437a80cd013a01240548323061d02a616080a9054d03065a893390cd902a601286f5013a09441ca8188813737340ea8f5c8093026c04e862f004b02a4010829d0136012404e8025018e117408b80cd243622243e382a710ea1e1c0c480c10f5e0d0c31240c781361174012833f013a2024367811702b21eba058c2bb0cd1026e04e8347059a02a404e80cd008e062404d921b0162202440a80c704a2114a063c10f0ffd02c60588227107e09443f640b181da200c128873681531e7404e409b819a02a4a0b809a815305d419580a9019a0084076873311561c9431f82b5044a02c43c3939110be084c1b48167002a031c14c82da82eb033404e8047019a008405887870b3608a40fc415b8166411a0acc5050e9a20549ea8174824b4c9c3d9937682431a6410f4111801e003401c84b2821b0e7c0ad410980ce42c2083c1590a71036620f83d68127024c045908e819f255c0fe89a8818b0f441328dc50396375a05fc445017e2bc205cc42f000902de1e883b904ca37da04dc09d278a01243ce809b00421b043c5868d096a0d34225886710f221cc4288119020e3cdc1e18ee68157096c079409b8092026c04ec09d01530084225409ba78a1e7401086c10a2202a492d809b0dea070c0c18a1b085221aa054c0210d821e2c34688ab01520bdc0558e9b031208c411a8fab22c23fea055c6e306d2044c9dd8ed9026e3c72054c0210d821e2c34688ab0c7a4364429866101520bf401482611fea075c7d540a98d1a1e2c17e8ff5024a3a6c00f8fe30a3213a47d54095812a0442053c4211351010e0c189828043010c01084f3014e002482880ab02d61f141fa80a9081a24ea053c0210156029c2878009060a0c248a18335065a4e4c0be80b701720df40b184db27fa048417a818101ee036417385c127d21fcc41c8170816f0cb40109299060a143c0be80f927260cd48a183090156029c82884f3001244ac42780c5025202da055c0b3136a0ffc33d80f5060a183401d838e8043010c05586fd0212043401083150f2a18541f280f2804302ac37e810d065a0fd400480211276427421a40ab8086143c275817901560fd48b78361060a033c44c838e815705e402184eb0156136c0d8869922864a44140816a8363010c0bc80ab0142079c00484db05ea035c01084eb0ace143c19c80f30f2a06c4299808f038106c691e83390b1606c20f3c4eb06220c2c1c7816a838303fc6f6836b027e3c620d8ca41067206c41048dc283630ce409f814b1482082477a836b1d91066630e8af082f3008402180a709d6143c004893b05be0e5c1aa833d02f208e41f4417989d6159c17e86930d1a0ce441c8f731be207844a541359bca052c769413385fa146a062c409080e0fb40cc934d0e0603da05bc1330d22122c1f440a7814e0174234853122dd029e287929102fa016c04fc305271d010e0108043019a035c1024021814e0084066404380120272010c009282e0acc1458761004202c408284c109ae1f0c1fe82eb18de02dc0bc809f106220943fb84a7008604d205bc8990eb9027e01087c307fa035c058828b0566505c004817900861ff40e082f505d6041404f80b7036221e442888b50cfa0c7c0628fab0bae0a820d8c6fb04ae1e8205bc8830df6220204fc1c304ae027a053d01f12960cc426f80092146029c05b84eb02d60e3c1ac87ad203e079c0d8897104ae256a0f3c4f1130d06c680f83310012428c05380b709d605ac1c783590f5a06c41b183ab06660f3a0d8d01f0662137c00487010f5a079c4d2811b03e206c42b6895c83cf407c19884df0012428c28784eb02d6154c05380b70f5a079c948923d0aae095c4b145578e0225742ab864a8adb190c9e08813263225822abc4eb027e01cc0ea869103e226922a9c69908d205ea2a6c54d04ca0ee4803454da0260ec481344e9a4ca075c94944858fe240621b8c1d5009639fc1b840758056078403a432186420f1c1d8902a864340641dd900685ff4c3477b91430f3e1c8a12ac4850749094e12983b1077a37f2129d0070792382a127c3af076210c20b4c4eb0ec205a4129863d0aa606e4004825505fe093c98c873318d631a419087b50dee1f5c50f80190aad0bfe579842115d5095627592a70ec21c745ff81b505fe15c4303854d237214aa127c253049e09545ae424f89d61d84129855309d206e495381050012093c39481f3008e0b8c37a8c6906422e143da87d70f7e45b450f85578c9e2ea20dcc1b917b9154e0dc921b17b913a60b48c6a84a7319c0b484eb03722f74635871f26020c9c1b78a1f068e00645d7423f81d23a6a0dcc55709d61d8457e80d704a62d72003d2510e3249cc83f80a1000e13a4174928f066a064c35c86f3047e01dc30583df1536142493c80fb0cd6477c0dc884c847f41fc0509273251e4944003819301e6055412d929f0b6a0b740d992e3047e1cd212dc66b0db203da0b4c55302d2208c2ab8bdc82d3208c5ee825b02d1155e0c18a1e8aa71bac633447b88f62fc2155c2ab05f9150e0c18a1687f70fec810451b8a360f241e38dea8a7f41fc304453d94ea060c4de451b9bca) (ReplayFast.packedGroup 6 0xa1c0498061043e005409340bf889a50a411c84530cc2398416b80bf206a03c216bc2d7053f0c5414f42d781d200e42a6808122ce017c24a824b1d12021c10482d703963ebc1d88fb485af0c545164101890604041f24201862a13920bfc4270306103a09dc33d02d20cf411c82b505ae04ec50b813b067a08e41c282b5088a046462c81f50d5a2eac34d833d04720ad416b8385040211bc7988239056a0ec419e8239056a0b5c1c282011e4d04ee19e8239056a0e14222817f07a607cc09d81f5868e425209dd21b1696310c09d8ba682ff08e415a817f067a0b5c1c2820103e611142379319212a0d1c51589d703fa278497b89ed19ea07d21c2c33d04720ad41c382d7070a0f4c153845d0e822f0a1c4c3b11e510e1e16b82a708ba060c50b83d30e8228321c2c543179d08060f9871b040203ca16bc281047208d415384b6846f0f1c27c4133867204ca10dc4630eca1a3463786b9030a484c160928f07e2043a102c0110af9005637a800509ce089c160801502d6081410d81fb04ca3efc07b83a509aa121c0808306843700542739475040a0054871816b0709081616b816b002a139ca3a838482d7005427382270dea0014331816b040a121c07b83a521c6003c93a420582d60a84331801509ce0b041138205046e086a183c3e50f2a1a2a11bd319096d086e07b821b043b2a6c97d803b023d086e07b805d096e0c5421b8ddb071208da08fc351023e10f2102c0150cc605ac86880f682d70054a3a84e6802b005432f866304fe139c16082270dea08140b5821b1786081400a827f0dea139c11382c10cc6197c0b5821b07a62f3a10dc21b01ee0aec002821d060e0e0e00e80a104d508760c180f700b6017c069824b074a135424084410b460874438430781ee00141d293c300460b5e01d803905e9086e00283a50c2105ae10280150cc605ac0bdc46f01ed05ae37a800509ce0b0400a84b7044e09fc331829d0542197c102816b01d2016c0bd420b9e420eec791417b85ea106c259416b896e0014078817b062a376c96386a90416023c2098387049605ac22583070bda086c17e86b305960e0c4384205802a198c273827f0cbe020c07b8205096e201c98c82d7074e0edc0a08132876f36bc1e38db4874f092c09f846b12c5081600a866309ce1bd400282270582020c07b82bb040a1842108ce1f078e3802102c5cb24ea023c221800f0c71061e0a581371b7500562e08187002a020c07b4187802a139c16082270dea00140fd826501ee0e941d393c305a600ec0878187062a101c262860901d2017c0ac82612156092c102818304210e9e27383a505821bd400286e905a50e9604783b724e90b4e18a92510c11005627382c1044e1bd40028489074a0e9c2a282d3002a0fc436884e9082605aa244c6f5000a139c1138489002a49d4308448989ce0b0411386f5000a42bc2a28489088620f2274c4b709cf139c2e084e909d7020c14344e789d2020c27344e989d2198c150809308fa0c5496344e983f6099423e809289cf198c1434407862a14fa1dcc76910523742132c6630b81024e13280928453087c20484070cc6132c11440b7816e0ee46fc83b11c0d05960b287a501e5139615e818301b90ee61de83c920050e6e1cf8ea8817f088c05f426587360ee4132900489bf107493793d889b707840e582090a9e375a04dc09b03c2072c6ef40c5818a372226bc21f20d513467d981d51c0911ee23d8a6c8127024c80183bb2021024e1d883c7204900960498024898f1b5c01242ff85fe00921d6c3ad004906e60dc802482d305a401244c58a120092260d1990049001e003802488c311840124495892a009225ac5c7004901b6036802489631c2401240eb81d6009200cc019004912be377802484d709ac01243e587ca0092009c01300490efe1df802489571b1401244a7a3b60092252c72b004911a630a802488cf4a5c012445f88ce009222ec4c50049114e3768024889b13f4012444b8dfa0092222c6dd004910d62a580248853179c01244219046009220fc78100491036252802487ff213c01243fd8f0a00921c5c38b00490fd6375802487d3460401243d78d2200921e8c4d1004909b6136802487530ea4012437386e600921e7c40d00490f0e22680248197032c01243ab886a00921cbc55900490e3e6c0802486fb516401241b5836a00921b0d24300490d66986802486af492c012434d97fe00921a1d1e700490cfe22f8024867b1f7c0124333a2ea0092198d14700490cae30c8024863f39dc0124315a03e0092187d29100490c2e91b802485eb45bc01242eba316009216fc69300490b6e86a8024859b142c01242c18a3e009215dc4ab00490ad62588024856712bc01242a789ca0092150c71900490a7638980248517143401242818a1e009213fc71f0049098638e802484a31c5c01242398a56009211ac529004908c629280248453148c01242278a420092112c4eb0049087e2738024840b09fc61e83d3179907f6012901f139507ee244907b05a507e62c88617007a433c137873883e317840f5c6d901e5079e19c82fd0681074e1ab80248393192471741c3882a161406c41b1a11e00920c4c02509ce163c2634179804a03d41ef929682eb3cc44518e6c82cf31fc34d8bb682b3495401240f9804a0dac07c87f907c9043e26a84130391))))) (q (q (q (ReplayFast.packedGroup 6 0x3741d883c71fb904ae153874107de137202ec7cb06ba0bf42e0863d006617c402e82a7057604ec1a181650cc64914150843903160ec409581708317004c7eb41719f9a3f947f08f691fc63f7c2c1818b0ad219bc1fb8209059d01761ae82fd0f9600cc02e84b6826b3d9c7ea84931f49017602e805f00b61ff4069831501da13240c189ae80bb0f8c0408059807209aa019c39102ca164c15d85bf0ad600ca009c695096e059409d9245002601641ae931905f9016625b813b248a1704331863d06be05941c883e300b2189c02f843680b33f4c7e885c502ca3f3420a839107c60b742ce8fa500ba0c1c73982330a6a1d1c01c81cd1685004e2e0869506ba0bec173839103360f8c9be801300de0d7c7888fcd1fa63e9412b82b708f2016206ecfcf07763f3205bc18505421a0a01bc1cb238500ce0198003082612da019c00301e6424c00180f3248a08dc06e803707620ef46ff85c5082a161405b8dc50316158c2e0831d054209fc1ea81150b66077c0e582571bca375c01993370cde0e1a05bd3ef01e900de07980f5248a08dc01b90091bee02dc9f78f76816f00ac0f082090d0e440411593a31f5900de07a9245046e15841e483f71c1a1704150868d07aa02dc35383851b8e063401b87e50fce42ec396838d033e19f41518f55161102de2ca8dd927de02dc08a40dd80060374329823681bb194c00180dd0642487c45940dd8c7a000c2e040c3896e000e001865301ba0f7c1ed82b3056a04d433686f5054209fc34682fd067205c406181af9faa3fd47f181e5114608fc724417182d205c45eb81830042286a0b8c68f17e2060c0108a28826b2e2409a82ef156504d615a82b301fe0d3422c868d000604d417c8347212a126c37a8251045d02360238347043e10247aa9429209a21541c080cb011a134c13a8892826b3f5408783f71ee630f47aa849c81ff008413340dd81fe000c15980f501e604d406e803f02c605541128169062a02cc2b38653056a008410d943b08b2149c15e811903c23c0a06ec0ff000603743298002826b03fc00181350ca6037209ac0f301ea03fc00182b3056a00fc0b1815502d20c5405980210ca6086ca1d8459057a04646dd40dd871e494418a867b04b2037203ac02b0c821d6403a40ff81e603d407f863d00060acc15a833b02e20c2c19c813f026a3c4401f815482e303cc07a82fd05f20d3413f83470cd20dbc014816302961a3476f8ed103aa045207fc0ff04fe0c2c0fa82f8821f0fdc26f40ff81e603d415982b505fa03fc01f815502d205c43468339004236b46f88119106503fe17e80f501e60ad40b8868d01fe16cc08781830cce20cc9f780d7022a4e8c054410f85fa043a0b8c2a12425043e07982b30db20ad434680ff0b66043c1b18df50cc203da087c2ed018503fe0b8814d1b55000e0f6800305660ad407f87fd18de089407a80f3007e05540e0810f046a0ffc073828b03e61014715813f1e91043e07f81c1056a1ff400180f506fe03ec07e8163016608940f682c1021e1c8c35d81af05ee0d4c04a41af856a03fc00180f5016603cc16087fd06fe03f411281c103da043c39186bb09aa173c159803f02aa06bc398864904d1070615a87fd000603d41bf816301e631bc10e827f0381087618a83970cd20ffc073823d048a1d7a07fc38f00060bf407f41ed869a000c0e0c2fd067206be07a81c101e5000e1ed83df00060d3483d82fd067239e47ef8fd11fe23dbc32c88a309be3a5c074861c80070ad41ef800307b61a34129807700f20acc10e902b1d4e014c20b81af0c7a196c0f6812c835f045422c83eb0cda15e42c4858d053a09fc0058fc505fa06bc3c685ee843b1a34129811503c6021c18a849c83db0b04113821c800703a434682ff022a07b480c84851caa00c42b283e70f1e1cfc3d4841d04be000a0f6c11503da075c1f2865908b10f96333866d005209fc17e8fa885ff40ec80e8e5904c719640f2421d843a094c346826105fa0ce47f88fdf11463a5a129d02f2076228c757421d8cf20bfc129821d0d0a0c542b381151066021c0f1923084a7494433c82ff08b220cc12981310cb248c2129c4591166045413185b304a2011c88791390356021c0f181cb1f89043e1a682b50d1a0acc07a80f304a6002421e84591066043c07f83e5083607bc08a410f81e603d411382c1007e44cc0b480b3023233f408786490b9e3d0a21ec14b027e3bbc7a2803f22650f961ec82b504a60d34346825107ca1c2c8179045084f0134251441b8a260dac0a58eea87cb03cc07a82b5069a4fbc08a82f9008e4e8c04d4253869a1a34713845904a219643248e1b0e163892117cc6718c231e463d843b0d1e08bc5c48733176908de129841b046e0f9220dc3e50b264424156841b084e491418780f3079236dc4988e24884f0f246cb441ba79e104e166840f844a08d2203c6690b810fc6079899487cb0fc480c910907c90fc61d98dfc87cb3c9409f8dfc879b0f341dd83c71db50f3677183b11db90e9e160813a874b024c0414387891a0f241de900c870b382c1048dc685af0bf441b82fa80b3105402c416b84fe08e2093cbdd0f2231a205bc1cb1b8d024e05b85c1012608941c240bf824e48240b5866a816f0b5c11c8663044a12941c282cd016e05a41e680be85af024c16b838584620b3423742d78472) (ReplayFast.packedGroup 6 0x42606280b722e60a549c180c5052a02dc084815f050d042616680c500020bec17e8109091e135c93d85f68213031414a80b7050e0bec14a917322a20b5c0c6835101c6218497c40c5816e45cc062821b22a251d408481d10106188417d82d7031a0d4410b41d188fe51d48a882cd22e61acc17d82fd05ae04a418884d7022300cc068c2ad00ce0342084d21b043651d41be9151075202dc0629173043e020c088861102120744430834903fe0e4c0ec821c843702dc10c41ffa2e60e4c125824720f207fa10cc09309d5085e071821a831b0d3c16b40c5a2e64a2c7c2830302be024c4d2818d283e085c23b83cb078a380a05bc5930b7e15bc27a90b50b26442473093cf22e603140098efb22c645442e0856b0aa202dc41c84af01520bec16b81bb260624ea105c95704ba260a0f7c8290cb222c20e4c38f054a0bf2051c757014607bc30f41b3a89606cc6e181ef1ed906ce0f081e31bd502c605881df043102c632d81c88123122c0984009844602c4105800901562652004c223001202c410583f504461bd44ca816b01d603cc15993a301ea425418a819f068e4ce438d86ad01222a540d987691b79082e1058994842b05d479f420b844602c41fa86f502d603ac1ef822f0cda0c540ae40bf844602fc074833e82e31ab4400824e817f016c236838f044502c60b883f504461bd40588083017e08249e740bf84120852058c16b027602c425b847d074602fa0b8c3f504461bd4105816b01d604ec25b84a7059a130c058884d045e01649d340b181620c6418a8170816303ac0bd80b10b1e18ca111c2b90dea08f210cc6ad060236f210bd41f0a0e11dc7108fc7039e3e72107ca770dfe2aea0d9cba70d36310a0c8c20f232d063e0c88bcf06160b8c0c78209064e10841ca8c4d06de31645aa8347133e2eac09d8c47084608cc3704191831e060c1ff8a16831f09fc5e781830042285a013c57f03ae10943e98637004e467c11582af10b105a616684a481370f7c1f440758366081c2db820d07be13b400b858f0366081c1fa86a901860c6433083df0b6e083434481670c5a011401785d104fa1af404d8623052e415403a82c50015026e7628ebf1d760fdc15c4075808a00341ef83f50cc2030c18c8f9500ea00a4079407580ea10bc2a8866f06c6064404d4075831e3d246df80751e0d059e022800d040e0fd43328131062a3e540b492f7001601bc0b3818e8017002c6de416780de059c2a886c30135002e0058f050ed201d2103c4b7012506ce330813a8333088c0cc40c3840e198409d821720f6477410386610b1e06cc06182e8842f06141038661094d081e2c7907b23ba081c859823a840f41ec8ee85c100060ccc3854199840e0662055c27f08be02aa0d6c2b30006085c10c81ac84af20a46e541af8d1a10bc08a8ffe813341fc1298257004206e419c80f101ea01e417e83f50c7a036c15a81af01321f44900846504b3055417a41af856a09b206dc68d01b60f6c39d83df035d036e346825901b616cc7f642598d1a060c50d8833093e3fb212bc0210e91094e11283d6849f4b1c6ed86a8848b1064748423fa5ee1ec211ec28b081d0636a0f818d078a141a117c27f0cd5087613f866c843721840e8421588ea19aa105c45b133d0826112827f094d029e4ca80a7133d01568818054840b38141d9901a83db050428d41df842a2eb408b8a1c839b0f1c7a0419f82d226920bec19f0415047e1a8811f02f907061c48f32833f0f1c1d88f2c832f0d2c09841918d86157c328870d0d021fd441040b9817218420c6cdb31b5e0f2c6da41658ad605920a5cdb902963b020c5c1371b5105ee13f866882cb07ec2dd40df80ca037a0afc013096d01660bd801300b102e635c80b880b30f8c02c916682a3062c12783c707763dda095c01302a20bea088c11119260f1c646411187660f246a5407f876e0ecc28a4019815201ba009c2b50026020c08880f700320aec15a807f04a212aa03fc2b500260444041807e8223006415a82a70686170203fd3190265006608882b50026020c15d807f00324c6417e83391be610e46f5915102c90066095802100fe0aec00989a50a02044424d894b126e04641a2931900320e3c193896f12ee0414177834702be1d2c40a84a10dbd01fe00982b500fd05eea3a80f682cb0ed46f2412b802626b2088c2b500260aec03f89a50d62252c4d6931900420aec00989a5093624dc4b7818302320bbc4c1838f064e0d1c082846302be06d43a589ab102a04440098021126e26a437b91b5133d044613f836e80ff01cc4a5405d850208d2009c12b002500ce07980f100c24712009c2b5057611bc15a813b002609fc2e080f7022200e4040805f01d20054190834d05760a9c98c83150ace01fc2938087032e093c0a38b068027044415a813b05760a9c009803307c603a48b3808108d2017c0b285c1248a0d0c125843926320bf402e8bcf05ba0f4c27741658102018498c803f85fa0ce406e4033856a0aec23780f726320ad417e83390065004e08882b5027600541d382bb054e11240068205007200fc0208191046e05ec2e0816506860c5c21c83870296053409b839105fa09f40c680131b5e371423d919d09b5063611b83b107ee0e142d48dc682f70ad415d817a82230ad407a811105a9062e0f1824e82e319ac27d866881bb)) (q (ReplayFast.packedGroup 6 0x8e415980ad07b201f47998071094602be9558f4e815b36fc7a080f70192004203ec3d91e6621fc7a780c30631012e6df802d079226541fb8f4904720acc053818f0c7a01f47a080f70ab64844787858103ba012c239407d87b2197479984151e9d00469088f0e80131bd409d86f5015e02dc00482e3010a0fd400382e6801302dc057820707ea0b8c37a8085024e10bc173833905e209bc5eb8bf117e61b4c00480bb0b6a02f44fd80d700fa0de40e2801100f202a405680c101e902f628084e1087602140b0874515ba0cb40c7852f0cf20a3205dc0850da609bc336874522f24c6a05bc2e3016e1bd4042823d080902de83d82e30dea0214173833904f20cbc1c5820f05e2097c56e40af8dea104a052c2cd05660d5a051c67105d5027e1418a228137090c97140978276081a046c1fd02d627ec12e89be811302247b481e11bcd022620a8f7103c237ba03ec281023d01ee03d83bd079207547d6407b80f6371c0e58dd880f710541d88dfe80e70a2c9d9400b857e077c005406da0be170a035c0b30706084a02fce931fd2007c7ed4049893e3182020c00311661ccc18081df0262085201fc1e701fd00be0af83a4804b49040e5867f1d0e10647dc400fa5ee3c4a000c001001e1a6419f400f807e0004007806d004a0d240fb852d064a4ea4298831a804b1a7c4d4400f84fe115a000c06d007e000401783e10566087c0078855081200e434c8531075612fc125806b004a14742288234804b0bec17389a50f460b2a007c06d007e00bc007804900be1a6402d802500820d540bb807306120924067865f08ad01ce000802f007e0f84007806d00be016ca0286b30d320094024804102ee11b400982ab0ae21a2417280ce80bf00bc007804900da1324125805f05f60d3c137824703ee01cc03d86290ae208340674073807e000401783e10566003c02f82fb0496012410f806b0376114425c823480bf003c12584c900da00fc000802f07c20acc359942516a215cca02849706360a1403582e70d5a0d54063404985fa0122007c06d00be003c04f8073061208842fa8601019d01ce036805f271d003e03684bf001e008406f406d805e00fc03680b3136a1b4c90d9259257a0c54078922701320a442d7933480db00fc04b860b00f20d3c13a806d0e724af2036c047005e01b435986d305f901b605981bd008e025c01f802f043e10240d881d90112132c03e806d00e6074c391823480e7090c078406d808e01dc03c82a5081e03fc89381e6807f0004017808307c6024c02c815f059a01b4323805f070247a420481b1099e1264083910700fa4ddc1548047007d01b60418001005e0f8c0a8803d112213244da402f805e01b4039808d0496066c2ca834f0499023610f8699081206c4265809b04ca08d2036c21f0ad62154204869900da017c125808d248a08d2046c56b10aa0f7c2db835700ee062412880ce80db00e404d8080805f00bc0fb806d0ad602ec5219303280101b601780730baa1f3c0364073841a0a140c4406d83ee170c1258305024100be01e856f018a00bc2c7859504961a649dc805b02f20202020c02520b50006039806d011a028c00081b1014a11342d083db01ea0102052c07300da02340518001014a119c1ed82b3240203bc02040a589624842051c593249e1022046c06d00e602341ec8228811b01cc081806d0002087c0d8840907de076475183a1011a076c0b782fc811b06c41ed844c80db000403983f3016e03b431e808d07b61a641f484b1010e01b426f81e3075d0236051808d017a082a051c0b7050e01cc076808d016e00040d982fb05fa09bc00982b3014602bc052821f01e607c41fe8067240206fc12d80e70cce161c16084010d5503b605b800100e603b408482b3242202cc020410980e602dc14380ed87b600e4059840a811b02dc05e80730206023403083db0a620ac41f484b10b622152046c073016e040c05e800101da0acc90881db0212094413081ef008203cc0339201037e16bc1dc808d0601042615992110082029407983c303e64b82081c3f5045e09fc2cc8457109903b614380b780e6164c10f80b7005e41342f585ba816f0f642b5885507d101060f789a8800301cc08480b7000214ec1ce83a10c4601045a881b1099e0fbc0768287007a01ec13d860b27e210d413881030b7a0b1c09840ed8a760e741d0804116a206c41f786230b42166410f83db01da05bc0d340ed96a206c41f784cf01da0bf417d81a10b7a0b1c94d802281db45f440b80e125f20d6443040418c461024a14884300820fbc0d581a900460a3c3ed8103016b0b1c0cb82fa800301cc0628109016e000410f802f0ae6102442a85cd04620acc90080b5242203b40ca85d9085903b62b984090b9a03b205ac109016e031401785730812173405a80ed834e0a6407640b58ae6102406280b503460bf40c68635116626a2062c21f0189042610f85930ade00bc062c3ed209a2d440d840b780e602dc1ed82b324224e0a05bc44d08c101ce8b980b7018a3e449c18109018a3e4405b8111008203d40069209045e01cca04837d28ea0862039d20905b645cc1ac833725f2218c4d48073028e1ee470e4111a0a204420c6c27f065104460628109034a0a641c74109818a3e4400080b722e60424049805902be0b3423f84d7270604cc17d81290221) (ReplayFast.packedGroup 6 0x3dc0a98041027e07b409b804b0852013c6d28e1d1ff2192410884590e660a648ea82571565013e049805900960df4018842900fe04dc0f6813f00260a6c08b83c70cb2367c5da8ff905e61164108404b8126016403f81ed02be03dc07a80f3011604cc17d812901a1010607b80f302a603d4049815f0822199c1178227002a2d4420081d1017100c604982cd074e081a017c27f0275007620481988013063c25d82451fc1001e0028413005d0016002801d000e002432b8ab2801300740028655000e08e400480ff05b60c7c0188323000500260048007009603a411c83db003a0acc1ef8005080a07cc1ac80e5009e2d4400180410e661ab2027c1e3010d0026003804b01d208e41ed801d056600140c2815900ba195407f8361036a0d1c051813103be0c040ba4007809e20b403b84c500a2013c0c9823907be19b42f986970cd60fd415a82b3000a002417e9273000e227c21f806f047e3c7a028c2390566012c07483df0cda2d4404381e30039013e11c82b3009603a41ef866d16a2021c00e81e3009e007411c82b3009603a41ef866d16a2021c2ae866b07ea18f4002842f010a07cc0ae884d04064fd42bc8347084a0be43ea827d2651013e059804b8096001422e80f1036241fc05f404b80ee131400e80050cae0fcc11c82b5009641ec027808502ae0caa025c01d000a195c025804f813203fa025c23900960fcc1ef808503e60be4027834707ea19ac20f815c809f0bf417c834706de0d841928608809708e403b8027898a000a00ec01d00ee007c013833e806b05648554027800a196c01340318b9207cc1b991cb019610a4301402781d208e41ef8031004e07cc01a842101ca0e6a01ac02703e608e41ef80e900620acc1fa866b0cda21348878b510b2e3a2c73d8eab039607d4037403181d208e400e82b307be009c0f983590062014c20b818f07d6312c50a85790b1a162408c94511f8e46ec785403181d2009c1ac81f304720f6c22e83df200a00c40f4803516a250a40db902a806b3e0421884df021e51441f981fb205500c611c83db07be07cc1ae83f50cd619b4426910f16a215e47db843100a248e2013c01d00ee007e26282fc803b08e41ed83df000a002432d80851fba007407483631d2a105c0c78bcc803b08e41ef800500123f3c042865b00f239141fc803109be10747b687a7211611741f381b10aaa088c83d81a8800b08e4013804b000a0f7c02780e901f2015400e88a31d3d0076025800507be009c02780e901f201542bf801d003e398c32c803500f90076002807907be0ad40258027009e03a407c82b3060e007402a807707e60fdc4518e631d6605345a88e9d24a20c548bc81c880ab3ab47768053082e05340c78ff700aa007c1f583f305a604b202ac5790b1a09047e4404f800a009c159807904b203c2013c04b000a0f7c0088057004e03a422e81b100b6025c2bf80a51c9e156c25181370282397c0418e4b005201547208591009e1f4c31b90e700e2482a052c09708ba06c402d8263026e05040418fd900aa04f47be409788ba06c402d80572036395c2518137028241047768ff7005201542c892d91f3d016e336812d187a025c1fc805b2035025e72783f71cb9020e7708eed04c638c202ac5730c45009e008804b000a0acc1ef830f0106009c04b8ead1d1e3adc74f857f0cb2075c2ad80550849025e20b818f045a05cc50a86592085009e04b8057014a3ab47478e9f0cb2128c0eb855b1d6a013c01387d307ea18dc0ef82af22b1029620b818f03220b240b989b9142a07e40964083800a0f7c159804b00220c3c1ed8097220e020a04bc097082e05cc50b409782823a72041c011033e1a8423c88a31d6d012e00283db07be3594807902d04c6196472880e91d4211c47dd804b00220c3c09b814102e63b947f38a230cd6058c0e3404b800a0f6c1ef902d201e098c72880e91d4211c47dd8659056601e407c8101060e429c7729033029a3f9c32284e3024a0c02002c13b009612dc22e8005044a121a038c11b0731016e2048c3d03ca0fea025c04b0826025a025c08300960ecc1e38e048097012c711805b0b2613fa02dc04b0a06384c156804b1c461704038865d1c5e016c6cc4071809601c42818e131c0a08dc1fb80a502a60fc2052c04b080e388a038c4ff09ee087c038404b8022012c27f85c10c7a164c1e480a507a645cc85a93cf055a3ecc19e8e9f0832408c32e823709a204e408e8ee11efa1ff4168832d05261b52052c18f0b8101c612a823480b710640c7404b87920812008c0111e51007e02980ac802301c400f84c71b7e12b47a480af003e012c03884c71b7e00b4052805b06e200447994071803e0f240e08e611b7d016e026804b07e6070a025c04b003e01c405d80b700b60f7c1df8f3908da14c476284b51c66113c29b40bb80e2020c02540b79cde0f747998417031e029a00fc0bb016e007a05dcf4104c638ca05bc6591e8102b620b80d8803f07347a080ad016e01c400f83ff225102de0568f410ab607341f9841d0f4e422c1f380351d8a3d0405b801f9cde007c79983db047102de01c80e900b6022c89483cf01c102b60e68f411b7e012c01683f300fb437c937841c80e308e40258071039a39840e0407187b60f7c7998f411146196473781e501d238ca025cdbf079200b402584ad1e92))) (q (q (ReplayFast.packedGroup 6 0x20b47fc8f9b00721cf41a381668013002407980f50116008400780e700ce03dc00480f30042003c07a808b25e24b8c073800d0016004416d80190286004c15982b505a2067c3fe87330d5a4bdc00a40198032004416d800f073d00660088021062a0b6c006835d001203cc07a808b001e039c033804525e24b8c31e818f04fe05ec22f80c108aa4254416819f02e20d1c97b8015082a3c2401b8ef8802b3c046dc8f0d1e9a073c0374013829604fc0c54011801a004c00480f500160c5499c82fb055e0bf42da818f07ea03cc0458021001e039c03392f125c608941eb81b900320b24008801d003e3c046dc8f0d0056072c00a401f827e11e4716401d80363cba008c00901e603d40458021001e039c03392f125c6003420a801b1e423c240088db080370464438401990ba1aa441b4013862a0064005800901e603d40458021001e4bc41b4800d003608941eb801302fe1aec145815906a601cc16f82310402182416186730246000c14b80948027002407980f501160084007801b00164bc41b4800d0286004c15a8c3b00824eb200dc009016603d200cc2fb0015004e00480f301ea022c010800f25e208043048e25027e3d0a008c02d06e1002e00480f301ea022c010800f01ce011497892e3001a0044042825104fe09848df831527024f2c99c82530032002a008c01b001203cc07a808b0042003c9788731002205fc1a980128023002407980f50116008400792f125c61cc400d830d060a0044a1680e700ce00341fa818f06b6105416e814505664a7c18a93468037002407980f50116008400780e700ce4bc497190b700224e5c398801b031e0b9c20a803e8037002407980f50116008400792f125c642dc008939700270b9c00e4011801203cc07a808b0042003c97880e7001a0ce41ba801b056a1ff2007c031001e0d3c00f800d0566004400480f301aa0084097827505b2008c262800f069e004400680310566002407980d5004204bc13a81ad00260ce400182b5003e0f642b58027015202240c792d2804f010426c83f50cc606ba008c00d00620acc00f800f069e004c00480f301aa0d9c00887310492008c0de8027031e105401d8339007f3c4c09f8de68077002407980d50989009e006924f004d00c600480f301aa131400f801300120ce400d401f8026002407980d5003d008e00480f680230d3c84c909b03020c4c2c3400f801e0044009800901e60354011803f0039008e26285ec803b0024010800d00360acc1ec81310e62007409f84271e2500766d6864903bd006e00e809c801f0044009800901e60084006818f05f60b9c11283d7037204c41e08731082a003a008c013001203cc06a80110cce19ac150800d01e603d40458031056a124400d802302161502018c0f701ea023c0798021001a0a1c01d82b30582089c04881b92402151c4e78fcb030e135497b844701fa3b0a008c00d04a6008409880130012011c01880b1027e004432d837b013d011e00480f303a606fc07b40318026002407980d50e4600c401fc4c505ed00c683d81850026002407980d5004212a437885ed03660d0429e401383e6098413f800901e60354006822507ae00c493f4009807e004c19f80e90012011c0344009801a00fc1ef84a5099a008411283d700260e3c54d8077067e0dfc19384a9062a00240028251256e043407d836505f21fec3b982e08027002401f8013008300340b280b302f1004e004800d007e0f7c03c8077000a1294145872300260dda004c00d007e0f74002807704fe1314004403f801a01dc002803f0092426402082a104fe089418a84a9029202cc04c4041807e003403b804921320104025925903f5012e020803f001a01dc024909900f2004a020c041007e00341ed8225066101060208049801a00fc1ed8168807f003401f82b307c100fe01f8041801a0014130822f00ee00841128315103e0cfc254819f0eea486c1c780310d1a03a43048a9b010e22cc144804908b217a201fc00d00ee0894254803f00130024006403f844a003403b84a9007d002604c833905fa03a40044031801a0c54254921b006100f606681ea8073008407985a501e900ce1a787ee803703cc07a808b00424bc41b5800d047200cc25883d70a92061400d82870cc60c640368608806703cc031927f001900c63048002804b003403c84bc803b03cc21580f4802b01340068e7f233d004e0c284a920fe0cd434280a124f1003600a800d053e00542e08033001a004c07480310da6001c0c78039255e007413f866107a6009428b4031800e09fc33082fd06720022009c093001a0f8c009826a803b024c00a85c1001a001c13f866302be04a4069812b05ce020401e80390039003600a80310b820034330840e801b00c42078093002a17040098031062e00cc45b83d501e603d40c7866304fe08dc02080b30076003406a8065062a3e5403d8871030611ea020c093002a170413f815f025204ac17383908077131439d403389ea0056019801501e603dc0a982db0095005600a80928067024c020801580b20054019817c802b0054019c03300c203a48f482f4802b04dc0a08093000e089c1f1805902be004c1e680dd00764634219888d08d21b4c18a816d002a054419093ad0aee149c13f866705f629dc13b8183041a26ba020c09300b2004c018807f01e6) (ReplayFast.packedGroup 3 0x44c73c8005005201ac00591270fd2500c019800105f60b9c08a81351c92098c7fa400b801a000c1e84007801a002c00380b30da60262003c00b001a18f411283d7033e002401e83150042001c32f82a10cc2003c03b84a901320bf419c8003014203a406d808d00be06740c1814f06da3b5a007c009001a08941eb803d01ed001e004800d044a0f5c01e800701ee002400380f3004203d4045809b0472002c00683f5044a0f5c0cf83150cba000c262844b01aa018c082907d1f36003c16e801b00e9003e17d82e725ee3c6420184ad1e21002e00683f5044a0f5c004802101d60c2c13f802f071e41f400380ab212a)) (q (ReplayFast.packedGroup 2 0x3411283d7000e00040028003098a130498c832d002e01dc0ad80f301aa1d9c1b980e5088e103c13986bb0dce0252002c001000e0c54004860903f600d2001c009000e003400184a5051608941eb803d0e160f82000c0070012003411283d7062a0084012921b016619ec92c86d301ea03c40bc83ad02aa) (q (ReplayFast.packedGroup 1 0xe002840d0042000a002c02107ea0004001827f010a038c1048327033e0dbc1a380b50d5a4bdc43086b11cd9000e0018001126d000e02180018012) (ReplayFast.packedGroup 0 0x400189a9014e41444ab825f1295)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29819 : (runProg 6 (evenMask 217) (s29819,get4 s29819 0) p29819).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [12] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h16 h24 h40 h60 h76 h78 h80 h84 h88 h98 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u40 (R u24 (R u16 Z373 16) 24) 40)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s29819 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3856,Z7732,(R u1 Z3 1)⟩,⟨Z1091,(R (R Z5274 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1960,Z5760,Z1960,Z1960⟩,⟨Z2779,(R Z6845 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4302 u60 60) u84 84) u124 124),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1321,(R Z5375 u84 84),Z1321,Z1321⟩,⟨Z2218,Z5956,Z2218,Z2218⟩,⟨(R Z2968 u60 60),Z7092,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4659,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1477 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3274,Z7316,Z3274,Z3274⟩⟩,⟨⟨(R Z776 u77 77),(R Z4855 u8 8),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2579 49),Z6683,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z7533,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3888,(R Z7762 u98 98),(R u65 Z32 65)⟩,⟨(R Z1143 u88 88),(R (R Z5304 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u40 Z2033 40),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2810,Z6872,Z2810,Z2810⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z4411 u60 60) u124 124),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1353,(R (R (R (R Z5394 u60 60) u84 84) u103 103) u124 124),Z1353,Z1353⟩,⟨(R u12 Z2249 12),Z6036,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3041,Z7144,Z3041,Z3041⟩⟩,⟨⟨Z551,(R (R Z4724 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1509 29),Z5532,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2473,Z6416,Z2473,Z2473⟩,⟨(R Z3311 u124 124),(R Z7353 u98 98),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z926,(R (R Z4882 u8 8) u103 103),Z926,Z926⟩,⟨Z1801,(R Z5672 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2617 113),Z6755,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3672,Z7559,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4036 u8 8),Z7839,(R u65 Z67 65)⟩,⟨Z1192,(R (R (R Z5324 u60 60) u84 84) u124 124),Z1192,Z1192⟩,⟨(R u109 Z2121 109),(R (R Z5814 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u40 Z2843 40),Z6970,(R u40 Z2843 40),(R u40 Z2843 40)⟩⟩,⟨⟨Z300,(R (R Z4543 u60 60) u124 124),Z300,Z300⟩,⟨Z1389,Z5419,Z1389,Z1389⟩,⟨(R u109 Z2313 109),Z6115,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3158,Z7184,Z3158,Z3158⟩⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(R (R Z4787 u8 8) u84 84),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,⟨(R u29 Z1567 29),Z5550,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),(R Z6533 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z7387,Z3382,Z3382⟩⟩,⟨⟨(R Z983 u84 84),Z5208,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z5721,Z1827,Z1827⟩,⟨(R (R Z2679 u84 84) u124 124),Z6793,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3739,Z7616,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4224 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1216 24),(R Z5352 u84 84),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2175,(R (R Z5847 u60 60) u124 124),Z2175,Z2175⟩,⟨Z2871,Z7039,Z2871,Z2871⟩⟩,⟨⟨(R Z349 u103 103),Z4608,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1412,(R Z5465 u103 103),Z1412,Z1412⟩,⟨(R u45 Z2335 45),Z6208,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3235,(R Z7256 u98 98),Z3235,Z3235⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4819 u8 8),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u24 Z1624 24),(R (R Z5578 u60 60) u124 124),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u49 Z2528 49),Z6592,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,Z7498,Z3498,Z3498⟩⟩,⟨⟨(R u24 Z1001 24),(R (R Z5244 u60 60) u124 124),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1865 u98 98) u104 104),Z5742,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2750,Z6815,Z2750,Z2750⟩,⟨Z3811,Z7701,Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R Z7737 u98 98),(R u1 Z11 1)⟩,⟨(R u24 Z1108 24),Z5280,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5767 u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2784,Z6850,Z2784,Z2784⟩⟩,⟨⟨(R u1 Z195 1),Z4328,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1328,(R Z5380 u84 84),Z1328,Z1328⟩,⟨Z2223,Z5988,Z2223,Z2223⟩,⟨(R Z2993 u124 124),Z7100,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u78 Z491 78),(R (R Z4683 u60 60) u124 124),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1486 93),(R (R Z5506 u60 60) u124 124),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6360,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3284,Z7323,Z3284,Z3284⟩⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(R Z4863 u8 8),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,⟨Z1735,(R (R Z5647 u60 60) u124 124),Z1735,Z1735⟩,⟨(R u49 Z2589 49),Z6696,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3620,Z7537,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3992 u8 8),Z7780,(R u1 Z37 1)⟩,⟨(R Z1147 u88 88),(R (R Z5310 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u40 Z2041 40),Z5798,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z2820,Z6876,Z2820,Z2820⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4460 u60 60) u124 124),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1357,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1357,Z1357⟩,⟨(R u12 Z2260 12),Z6060,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3046 u124 124),Z7159,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z557,(R (R Z4768 u8 8) u84 84),Z557,Z557⟩,⟨(R u93 Z1530 93),Z5536,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6436,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3318,(R Z7361 u98 98),Z3318,Z3318⟩⟩,⟨⟨(R Z932 u84 84),(R (R (R Z4898 u8 8) u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1814 u103 103),(R Z5681 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2649 u60 60),Z6760,(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3691,Z7583,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4043 u8 8),Z7846,(R u1 Z90 1)⟩,⟨(R Z1196 u88 88),(R Z5331 u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2136,(R Z5823 u103 103),Z2136,Z2136⟩,⟨(R u40 (R u24 Z2850 24) 40),Z6989,(R u40 (R u24 Z2850 24) 40),(R u40 (R u24 Z2850 24) 40)⟩⟩,⟨⟨(R Z323 u8 8),Z4551,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1393,Z5429,Z1393,Z1393⟩,⟨(R u109 Z2318 109),Z6136,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3180,Z7204,Z3180,Z3180⟩⟩,⟨⟨(R u12 Z575 12),(R (R Z4795 u8 8) u84 84),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1581 93),Z5555,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2513 113),(R Z6544 u98 98),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3390,Z7391,Z3390,Z3390⟩⟩,⟨⟨Z988,Z5218,Z988,Z988⟩,⟨(R u40 Z1831 40),(R Z5726 u103 103),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2708 113),Z6799,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3765,Z7622,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4235,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R (R Z5360 u60 60) u84 84) u124 124),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R Z2186 u98 98),(R (R Z5860 u60 60) u124 124),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R (R Z2890 u88 88) u104 104),Z7057,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z380,Z4616,Z380,Z380⟩,⟨(R u12 Z1421 12),(R Z5473 u103 103),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u109 Z2358 109),Z6224,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3254,Z7277,Z3254,Z3254⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4829 u8 8),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5584 u60 60) u124 124),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2532 49),Z6636,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,Z7513,Z3506,Z3506⟩⟩,⟨⟨Z1005,Z5253,Z1005,Z1005⟩,⟨(R (R Z1870 u98 98) u104 104),Z5746,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2762,Z6832,Z2762,Z2762⟩,⟨Z3818,Z7712,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R Z7748 u98 98),(R u65 Z21 65)⟩,⟨Z1127,(R Z5286 u103 103),Z1127,Z1127⟩,⟨(R u40 Z1978 40),(R (R Z5780 u60 60) u124 124),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2792,Z6854,Z2792,Z2792⟩⟩,⟨⟨(R u65 Z232 65),Z4355,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1336,(R Z5385 u84 84),Z1336,Z1336⟩,⟨Z2235,Z6004,Z2235,Z2235⟩,⟨Z2997,Z7119,Z2997,Z2997⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4700 u60 60) u124 124),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u93 Z1492 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6380,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,(R Z7343 u98 98),Z3294,Z3294⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4869 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,Z5654,Z1770,Z1770⟩,⟨(R u113 Z2603 113),Z6734,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,Z7548,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4008 u8 8),Z7789,(R u1 Z42 1)⟩,⟨(R u24 Z1154 24),(R Z5315 u84 84),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u40 (R Z2052 u8 8) 40),Z5803,(R u40 (R Z2052 u8 8) 40),(R u40 (R Z2052 u8 8) 40)⟩,⟨(R Z2834 u103 103),Z6916,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨(R u78 Z287 78),Z4519,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1368,(R Z5411 u84 84),Z1368,Z1368⟩,⟨Z2279,Z6080,Z2279,Z2279⟩,⟨(R Z3050 u124 124),Z7165,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4776 u8 8) u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5541,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u49 Z2491 49),(R Z6496 u98 98),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3351,Z7368,Z3351,Z3351⟩⟩,⟨⟨Z941,(R Z5194 u84 84),Z941,Z941⟩,⟨(R u40 Z1819 40),(R (R Z5699 u60 60) u124 124),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2653 u60 60),Z6770,(R Z2653 u60 60),(R Z2653 u60 60)⟩,⟨Z3710,(R Z7591 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4195,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1202 24),(R Z5336 u84 84),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2154,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2154,Z2154⟩,⟨(R u24 Z2855 24),Z7008,(R u24 Z2855 24),(R u24 Z2855 24)⟩⟩,⟨⟨Z329,Z4563,Z329,Z329⟩,⟨Z1400,(R (R Z5440 u60 60) u124 124),Z1400,Z1400⟩,⟨(R u109 Z2323 109),Z6156,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3199,(R Z7217 u98 98),Z3199,Z3199⟩⟩,⟨⟨(R u12 Z579 12),(R Z4802 u8 8),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1591 93),(R Z5560 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2518 113),(R Z6557 u98 98),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z7397,Z3463,Z3463⟩⟩,⟨⟨Z993,Z5226,Z993,Z993⟩,⟨(R u40 Z1835 40),(R Z5730 u103 103),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u113 Z2720 113),Z6804,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3774,(R Z7692 u98 98),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4248,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u93 Z1286 93),(R Z5366 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2191,Z5865,Z2191,Z2191⟩,⟨(R u113 Z2921 113),Z7082,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z4627 u103 103),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨(R u12 Z1430 12),(R (R Z5478 u60 60) u124 124),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2363 109),Z6252,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3261,Z7285,Z3261,Z3261⟩⟩,⟨⟨Z724,(R Z4838 u8 8),Z724,Z724⟩,⟨(R (R Z1657 u80 80) u88 88),Z5603,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),Z6656,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,Z7518,Z3547,Z3547⟩⟩,⟨⟨Z1009,(R Z5260 u103 103),Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R (R Z5750 u60 60) u124 124),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z6836,Z2770,Z2770⟩,⟨Z3825,Z7718,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R Z7754 u98 98),(R u65 Z26 65)⟩,⟨Z1139,(R Z5291 u103 103),Z1139,Z1139⟩,⟨(R u40 Z1987 40),(R (R Z5787 u60 60) u124 124),(R u40 Z1987 40),(R u40 Z1987 40)⟩,⟨Z2801,Z6868,Z2801,Z2801⟩⟩,⟨⟨Z247,Z4364,Z247,Z247⟩,⟨Z1347,(R Z5389 u84 84),Z1347,Z1347⟩,⟨Z2241,Z6020,Z2241,Z2241⟩,⟨Z3015,Z7124,Z3015,Z3015⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z4712 u60 60) u124 124),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5524 u103 103),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u40 Z2452 40),Z6396,(R u40 Z2452 40),(R u40 Z2452 40)⟩,⟨Z3304,Z7348,Z3304,Z3304⟩⟩,⟨⟨Z905,(R (R Z4877 u8 8) u103 103),Z905,Z905⟩,⟨Z1789,Z5662,Z1789,Z1789⟩,⟨(R u113 Z2613 113),Z6747,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4020 u8 8) u103 103),Z7833,(R u65 Z62 65)⟩,⟨Z1186,(R (R Z5319 u84 84) u103 103),Z1186,Z1186⟩,⟨(R u40 (R Z2056 u8 8) 40),(R (R Z5808 u60 60) u124 124),(R u40 (R Z2056 u8 8) 40),(R u40 (R Z2056 u8 8) 40)⟩,⟨(R Z2838 u103 103),Z6950,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z291 78),Z4527,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1383,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1383,Z1383⟩,⟨(R (R Z2293 u76 76) u124 124),Z6096,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7177,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4783 u8 8),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1557 29),Z5545,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2505 49),Z6516,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3359,Z7382,Z3359,Z3359⟩⟩,⟨⟨Z962,(R (R Z5200 u84 84) u103 103),Z962,Z962⟩,⟨(R u40 Z1823 40),(R (R Z5714 u60 60) u124 124),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2675 u124 124),Z6775,(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3722,Z7601,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4212,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1208 24),(R (R Z5344 u84 84) u103 103),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z2159,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2159,Z2159⟩,⟨(R u40 (R u24 Z2859 24) 40),Z7028,(R u40 (R u24 Z2859 24) 40),(R u40 (R u24 Z2859 24) 40)⟩⟩,⟨⟨Z340,Z4584,Z340,Z340⟩,⟨Z1408,Z5459,Z1408,Z1408⟩,⟨(R u45 Z2330 45),Z6184,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,Z7245,Z3209,Z3209⟩⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(R Z4813 u8 8),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,⟨(R u93 Z1595 93),Z5567,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2524 49),Z6576,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3489,Z7494,Z3489,Z3489⟩⟩,⟨⟨Z997,Z5234,Z997,Z997⟩,⟨Z1852,Z5737,Z1852,Z1852⟩,⟨Z2742,Z6809,Z2742,Z2742⟩,⟨Z3797,(R Z7696 u98 98),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z180,(R Z4280 u84 84),Z180,Z180⟩,⟨(R u93 Z1299 93),(R Z5371 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2209,(R (R Z5869 u60 60) u124 124),Z2209,Z2209⟩,⟨Z2946,Z7088,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4640 u60 60) u103 103) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5489,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2383 45),Z6268,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3267,Z7311,Z3267,Z3267⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),(R Z4848 u8 8),(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5621,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,Z6672,Z2575,Z2575⟩,⟨Z3574,(R Z7524 u98 98),Z3574,Z3574⟩⟩,⟨⟨(R u93 Z1076 93),Z5264,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u40 Z1937 40),Z5754,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2774,(R Z6841 u98 98),Z2774,Z2774⟩,⟨Z3848,Z7725,Z3848,Z3848⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R Z7734 u98 98),(R u1 Z4 1)⟩,⟨Z1095,Z5275,Z1095,Z1095⟩,⟨Z1970,(R Z5762 u103 103),Z1970,Z1970⟩,⟨Z2781,(R Z6846 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z4304 u60 60) u84 84) u124 124),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1322,(R Z5376 u84 84),Z1322,Z1322⟩,⟨Z2219,Z5960,Z2219,Z2219⟩,⟨(R Z2970 u60 60),Z7093,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4663 u60 60) u124 124),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1483 29),Z5501,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3278,Z7317,Z3278,Z3278⟩⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5635 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2586 49),Z6684,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,Z7534,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3889,(R Z7765 u98 98),(R u65 Z34 65)⟩,⟨(R Z1144 u88 88),(R (R Z5307 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u40 Z2035 40),(R Z5794 u103 103),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2811,Z6873,Z2811,Z2811⟩⟩,⟨⟨Z276,Z4427,Z276,Z276⟩,⟨Z1354,(R Z5398 u84 84),Z1354,Z1354⟩,⟨(R u12 Z2251 12),Z6040,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3042,Z7154,Z3042,Z3042⟩⟩,⟨⟨Z554,(R (R Z4727 u60 60) u124 124),Z554,Z554⟩,⟨(R u93 Z1527 93),Z5533,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2482 u104 104),Z6424,(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3312 u124 124),(R Z7356 u98 98),(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z927,(R (R (R Z4886 u8 8) u60 60) u124 124),Z927,Z927⟩,⟨Z1811,Z5674,Z1811,Z1811⟩,⟨Z2626,Z6757,Z2626,Z2626⟩,⟨Z3675,Z7561,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4038 u8 8) u60 60) u124 124),Z7842,(R u65 Z69 65)⟩,⟨Z1193,(R Z5325 u84 84),Z1193,Z1193⟩,⟨(R u109 Z2122 109),(R (R Z5815 u60 60) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2844 24),(R Z6982 u98 98),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z320,(R (R Z4544 u60 60) u124 124),Z320,Z320⟩,⟨Z1390,Z5425,Z1390,Z1390⟩,⟨(R u109 Z2314 109),Z6120,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3169,Z7185,Z3169,Z3169⟩⟩,⟨⟨(R u16 (R u12 Z572 12) 16),(R (R Z4788 u8 8) u84 84),(R u16 (R u12 Z572 12) 16),(R u16 (R u12 Z572 12) 16)⟩,⟨(R u29 Z1568 29),(R Z5551 u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),(R Z6536 u98 98),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3384,Z7388,Z3384,Z3384⟩⟩,⟨⟨(R Z984 u84 84),Z5211,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,(R (R Z5722 u60 60) u124 124),Z1828,Z1828⟩,⟨(R (R Z2680 u84 84) u124 124),Z6795,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3741,Z7617,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4227,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1219 24),(R Z5353 u84 84),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2178,Z5853,Z2178,Z2178⟩,⟨Z2877,Z7052,Z2877,Z2877⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4611 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1413,Z5466,Z1413,Z1413⟩,⟨(R u45 Z2337 45),Z6212,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3237,Z7259,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z714 78),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u24 (R u16 Z1626 16) 24),Z5579,(R u24 (R u16 Z1626 16) 24),(R u24 (R u16 Z1626 16) 24)⟩,⟨(R u49 Z2529 49),Z6596,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,Z7499,Z3500,Z3500⟩⟩,⟨⟨(R u24 Z1002 24),Z5248,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5743,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2754,Z6817,Z2754,Z2754⟩,⟨Z3813,Z7702,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7738 u98 98),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z5281,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R Z1974 u104 104),Z5768,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2785,Z6851,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z221 65),Z4332,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1330,(R Z5381 u84 84),Z1330,Z1330⟩,⟨Z2224,(R Z5989 u98 98),Z2224,Z2224⟩,⟨(R Z2994 u124 124),Z7101,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4684 u60 60) u124 124),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1488 93),(R (R Z5507 u60 60) u124 124),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6364 u98 98),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R Z3285 u60 60),Z7326,(R Z3285 u60 60),(R Z3285 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4864 u8 8),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,Z5648,Z1736,Z1736⟩,⟨(R u49 Z2590 49),Z6700,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3632,Z7538,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3996 u8 8),Z7782,(R u1 Z38 1)⟩,⟨Z1148,(R (R Z5311 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u40 Z2042 40),(R (R Z5799 u60 60) u124 124),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2822,Z6877,Z2822,Z2822⟩⟩,⟨⟨(R u78 Z284 78),Z4479,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1358,(R Z5408 u84 84),Z1358,Z1358⟩,⟨Z2269,(R Z6064 u98 98),Z2269,Z2269⟩,⟨(R Z3047 u124 124),Z7161,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z558,(R Z4772 u8 8),Z558,Z558⟩,⟨(R u93 Z1531 93),Z5537,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2486 u80 80) u104 104),Z6440,(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3326,Z7363,Z3326,Z3326⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z4901 u8 8) u60 60) u124 124),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1815,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1815,Z1815⟩,⟨(R Z2650 u60 60),Z6761,(R Z2650 u60 60),(R Z2650 u60 60)⟩,⟨Z3696,Z7585,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4044 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1197 u88 88),(R (R Z5332 u84 84) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2145,(R Z5824 u103 103),Z2145,Z2145⟩,⟨(R u40 Z2852 40),Z6991,(R u40 Z2852 40),(R u40 Z2852 40)⟩⟩,⟨⟨(R Z324 u8 8),Z4552,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1394,Z5434,Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z6144,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3181,Z7206,Z3181,Z3181⟩⟩,⟨⟨(R u16 (R u12 Z576 12) 16),(R (R (R (R Z4796 u8 8) u60 60) u84 84) u124 124),(R u16 (R u12 Z576 12) 16),(R u16 (R u12 Z576 12) 16)⟩,⟨(R u93 Z1582 93),(R (R Z5556 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2514 113),(R Z6548 u98 98),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3432,Z7392,Z3432,Z3432⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z5219 u60 60) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1832,(R Z5727 u103 103),Z1832,Z1832⟩,⟨(R u113 Z2713 113),Z6800,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3767,Z7625,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4243 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1255 29),(R Z5363 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2187 u98 98),(R (R Z5861 u60 60) u124 124),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R (R Z2891 u88 88) u104 104),Z7064,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4619,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1424,Z5475,Z1424,Z1424⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6232,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3258,Z7278,Z3258,Z3258⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R Z4830 u8 8) u103 103),(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R Z1654 u88 88),(R (R Z5585 u60 60) u124 124),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2549 113),Z6640,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,Z7515,Z3531,Z3531⟩⟩,⟨⟨(R u24 Z1006 24),Z5254,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u45 Z1873 45),(R (R Z5747 u60 60) u124 124),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2763,Z6833,Z2763,Z2763⟩,⟨Z3821,Z7714,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3878,(R Z7749 u98 98),(R u65 Z23 65)⟩,⟨Z1128,(R Z5287 u103 103),Z1128,Z1128⟩,⟨(R u40 Z1982 40),(R (R Z5783 u60 60) u124 124),(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨Z2795,Z6855,Z2795,Z2795⟩⟩,⟨⟨(R u65 Z233 65),Z4356,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z5386 u84 84),Z1341,Z1341⟩,⟨Z2236,Z6008,Z2236,Z2236⟩,⟨(R Z2998 u124 124),Z7121,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4703,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1493 93),Z5521,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),Z6384,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3298,Z7344,Z3298,Z3298⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4872 u8 8),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1786,(R Z5655 u103 103),Z1786,Z1786⟩,⟨(R u113 Z2604 113),Z6735,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,Z7549,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4011 u8 8),Z7796,(R u1 Z43 1)⟩,⟨(R u24 Z1155 24),(R Z5316 u84 84),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u40 (R Z2053 u8 8) 40),(R (R Z5804 u60 60) u124 124),(R u40 (R Z2053 u8 8) 40),(R u40 (R Z2053 u8 8) 40)⟩,⟨Z2835,Z6931,Z2835,Z2835⟩⟩,⟨⟨(R u78 Z288 78),Z4520,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1369,(R (R (R Z5412 u60 60) u84 84) u124 124),Z1369,Z1369⟩,⟨(R Z2290 u76 76),Z6084,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3051,Z7166,Z3051,Z3051⟩⟩,⟨⟨(R Z562 u76 76),(R Z4779 u8 8),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),Z5542,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2495 49),Z6500,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3352,Z7369,Z3352,Z3352⟩⟩,⟨⟨Z958,(R Z5196 u84 84),Z958,Z958⟩,⟨Z1820,Z5701,Z1820,Z1820⟩,⟨(R Z2654 u60 60),Z6772,(R Z2654 u60 60),(R Z2654 u60 60)⟩,⟨Z3712,(R Z7596 u98 98),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4196,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1203 24),(R Z5340 u84 84),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2156,(R (R (R Z5832 u60 60) u103 103) u124 124),Z2156,Z2156⟩,⟨(R u40 (R u24 Z2856 24) 40),Z7017,(R u40 (R u24 Z2856 24) 40),(R u40 (R u24 Z2856 24) 40)⟩⟩,⟨⟨Z331,(R (R Z4579 u60 60) u124 124),Z331,Z331⟩,⟨Z1403,Z5441,Z1403,Z1403⟩,⟨(R u109 Z2325 109),Z6160,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3205,(R Z7238 u98 98),Z3205,Z3205⟩⟩,⟨⟨(R u12 Z580 12),(R Z4808 u8 8),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1592 93),(R Z5562 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2521 113),(R Z6560 u98 98),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3465,Z7490,Z3465,Z3465⟩⟩,⟨⟨(R u24 Z994 24),(R Z5227 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u40 Z1836 40),(R Z5731 u103 103),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u113 Z2726 113),Z6805,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3793,(R Z7693 u98 98),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4252,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1287 93),(R Z5368 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2197,(R (R Z5866 u60 60) u124 124),Z2197,Z2197⟩,⟨(R u113 Z2933 113),Z7084,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z4636 u103 103),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1440,(R Z5482 u103 103),Z1440,Z1440⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6256 u98 98),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3263,Z7307,Z3263,Z3263⟩⟩,⟨⟨(R u16 Z729 16),(R Z4840 u8 8),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z5605 u60 60) u124 124),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),Z6660,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3563,Z7519,Z3563,Z3563⟩⟩,⟨⟨Z1042,Z5261,Z1042,Z1042⟩,⟨Z1924,(R (R Z5751 u60 60) u124 124),Z1924,Z1924⟩,⟨Z2771,Z6837,Z2771,Z2771⟩,⟨Z3830,Z7719,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R Z7758 u98 98),(R u65 Z27 65)⟩,⟨Z1140,(R (R Z5295 u60 60) u124 124),Z1140,Z1140⟩,⟨Z1996,(R Z5790 u103 103),Z1996,Z1996⟩,⟨Z2803,Z6869,Z2803,Z2803⟩⟩,⟨⟨(R Z270 u8 8),Z4371,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1348,(R (R Z5391 u84 84) u103 103),Z1348,Z1348⟩,⟨Z2242,Z6024,Z2242,Z2242⟩,⟨Z3018,Z7125,Z3018,Z3018⟩⟩,⟨⟨(R u12 Z522 12),Z4715,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1504 29),Z5526,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u40 (R u16 Z2453 16) 40),Z6400,(R u40 (R u16 Z2453 16) 40),(R u40 (R u16 Z2453 16) 40)⟩,⟨Z3305,Z7349,Z3305,Z3305⟩⟩,⟨⟨Z906,(R (R Z4878 u8 8) u103 103),Z906,Z906⟩,⟨Z1791,(R Z5664 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2614 113),Z6748,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3645,Z7553,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u8 8),Z7834,(R u65 Z63 65)⟩,⟨Z1187,(R Z5321 u84 84),Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z5809,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z2839 u103 103),Z6952,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z292,Z4532,Z292,Z292⟩,⟨Z1384,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1384,Z1384⟩,⟨(R (R Z2294 u76 76) u124 124),Z6100,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7178 u98 98),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4784 u8 8) u84 84),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1564 29),Z5547,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2506 113),Z6520,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3372,Z7383,Z3372,Z3372⟩⟩,⟨⟨Z979,(R Z5203 u84 84),Z979,Z979⟩,⟨(R u40 Z1824 40),(R Z5717 u103 103),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R (R Z2676 u84 84) u124 124),Z6776,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3733,Z7604,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4219,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1210 24),(R Z5345 u84 84),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2160,(R (R Z5840 u60 60) u124 124),Z2160,Z2160⟩,⟨(R u40 (R u24 Z2860 24) 40),Z7029,(R u40 (R u24 Z2860 24) 40),(R u40 (R u24 Z2860 24) 40)⟩⟩,⟨⟨Z343,(R Z4592 u103 103),Z343,Z343⟩,⟨Z1409,Z5460,Z1409,Z1409⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7248 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(R Z4814 u8 8),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,⟨Z1604,(R (R Z5569 u60 60) u124 124),Z1604,Z1604⟩,⟨(R u49 Z2525 49),Z6580,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3491,Z7495,Z3491,Z3491⟩⟩,⟨⟨Z998,Z5236,Z998,Z998⟩,⟨Z1853,Z5738,Z1853,Z1853⟩,⟨Z2743,Z6811,Z2743,Z2743⟩,⟨Z3799,Z7698,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4281 u84 84) u103 103),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1304,(R Z5372 u84 84),Z1304,Z1304⟩,⟨Z2211,(R (R Z5870 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2952,Z7089,Z2952,Z2952⟩⟩,⟨⟨(R u65 Z440 65),(R Z4644 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5491 u60 60) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2384 45),Z6272,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3268,Z7313,Z3268,Z3268⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),(R Z4850 u8 8),(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5622 u60 60) u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),Z6676,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3575,(R Z7525 u98 98),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u40 Z1940 40),Z5757,(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2775,(R Z6842 u98 98),Z2775,Z2775⟩,⟨Z3850,Z7727,Z3850,Z3850⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R Z7735 u98 98),(R u1 Z6 1)⟩,⟨(R u24 Z1096 24),Z5278,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5764 u103 103),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2782,(R Z6847 u98 98),Z2782,Z2782⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4308 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1323,(R Z5378 u84 84),Z1323,Z1323⟩,⟨Z2220,Z5976,Z2220,Z2220⟩,⟨Z2979,Z7094,Z2979,Z2979⟩⟩,⟨⟨Z459,(R (R Z4664 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1484 93),Z5502,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6292,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3279,Z7318,Z3279,Z3279⟩⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(R Z4857 u8 8),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,⟨Z1730,(R (R Z5640 u60 60) u124 124),Z1730,Z1730⟩,⟨(R u49 Z2587 49),Z6688,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,Z7535,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,(R Z3983 u8 8),Z7776,Z35⟩,⟨(R Z1145 u88 88),Z5308,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u40 Z2036 40),Z5796,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2812,Z6874,Z2812,Z2812⟩⟩,⟨⟨Z277,(R Z4439 u103 103),Z277,Z277⟩,⟨Z1355,(R Z5399 u84 84),Z1355,Z1355⟩,⟨(R u12 Z2255 12),Z6048,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3044,Z7155,Z3044,Z3044⟩⟩,⟨⟨Z555,(R (R Z4728 u60 60) u124 124),Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z5534 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z6428,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨(R Z3313 u124 124),(R Z7357 u98 98),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R (R Z4891 u8 8) u60 60) u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1812 u103 103),Z5676,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2628,Z6758,Z2628,Z2628⟩,⟨Z3689,(R Z7578 u98 98),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4039 u8 8) u60 60) u124 124),Z7843,Z88⟩,⟨Z1194,(R Z5328 u84 84),Z1194,Z1194⟩,⟨(R u109 Z2128 109),(R Z5819 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u40 Z2846 40),Z6986,(R u40 Z2846 40),(R u40 Z2846 40)⟩⟩,⟨⟨(R Z321 u8 8),Z4547,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1391,Z5426,Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z6128,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3170,Z7187,Z3170,Z3170⟩⟩,⟨⟨(R u12 Z573 12),(R (R (R Z4791 u8 8) u84 84) u103 103),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1569 29),Z5552,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),(R Z6541 u98 98),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3385,Z7389,Z3385,Z3385⟩⟩,⟨⟨(R Z985 u84 84),Z5213,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u40 Z1829 40),Z5723,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2682 49),(R Z6796 u98 98),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3756,Z7618,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4231,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),(R Z5357 u84 84),(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2183 u98 98),(R (R Z5854 u60 60) u124 124),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2888 u88 88),Z7054,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4612 u60 60) u124 124),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u12 Z1416 12),Z5469,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3242,Z7264,Z3242,Z3242⟩⟩,⟨⟨(R u78 Z715 78),(R Z4825 u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1639,Z5580,Z1639,Z1639⟩,⟨(R u49 Z2530 49),Z6600,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z7500,Z3501,Z3501⟩⟩,⟨⟨Z1003,Z5249,Z1003,Z1003⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5744 u60 60) u124 124),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2755,(R Z6829 u98 98),Z2755,Z2755⟩,⟨Z3816,Z7703,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R Z7739 u98 98),(R u65 Z19 65)⟩,⟨Z1114,(R (R Z5282 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1975 u98 98),(R (R Z5771 u60 60) u124 124),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2786,Z6852,Z2786,Z2786⟩⟩,⟨⟨(R u65 Z226 65),Z4334,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1333,(R (R Z5382 u84 84) u103 103),Z1333,Z1333⟩,⟨Z2225,(R Z5992 u98 98),Z2225,Z2225⟩,⟨(R Z2995 u124 124),Z7103,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u78 Z502 78),(R (R Z4698 u60 60) u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u93 Z1489 93),Z5511,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6368,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R Z3290 u60 60),Z7328,(R Z3290 u60 60),(R Z3290 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R (R Z5650 u60 60) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2591 49),Z6708,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,Z7546,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3999 u8 8),Z7786,(R u1 Z39 1)⟩,⟨(R u24 Z1149 24),(R Z5313 u84 84),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u40 Z2044 40),Z5800,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2828,Z6879,Z2828,Z2828⟩⟩,⟨⟨Z285,(R (R Z4504 u60 60) u124 124),Z285,Z285⟩,⟨Z1359,(R (R (R Z5409 u60 60) u84 84) u124 124),Z1359,Z1359⟩,⟨Z2270,Z6068,Z2270,Z2270⟩,⟨(R Z3048 u124 124),Z7162,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4773 u8 8),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5538,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6444,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3328,Z7364,Z3328,Z3328⟩⟩,⟨⟨Z934,(R (R (R Z4902 u8 8) u60 60) u124 124),Z934,Z934⟩,⟨(R Z1817 u103 103),Z5694,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2651,Z6768,Z2651,Z2651⟩,⟨Z3707,(R Z7588 u98 98),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4047 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1198 u88 88),(R Z5334 u84 84),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2150,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2150,Z2150⟩,⟨(R u24 Z2853 24),(R Z6994 u98 98),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R Z325 u8 8),Z4556,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1395,Z5438,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6148,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3182,Z7208,Z3182,Z3182⟩⟩,⟨⟨(R u16 (R u12 Z577 12) 16),(R (R Z4798 u8 8) u84 84),(R u16 (R u12 Z577 12) 16),(R u16 (R u12 Z577 12) 16)⟩,⟨(R u93 Z1583 93),Z5557,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2515 113),(R Z6552 u98 98),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3460,Z7393,Z3460,Z3460⟩⟩,⟨⟨Z991,Z5220,Z991,Z991⟩,⟨Z1833,(R Z5728 u103 103),Z1833,Z1833⟩,⟨(R u113 Z2714 113),Z6801,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3769,(R Z7688 u98 98),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4244 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),(R Z5364 u84 84),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2188 u98 98),(R (R Z5863 u60 60) u124 124),(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R (R Z2892 u88 88) u104 104),Z7066,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4623 u103 103),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u12 Z1425 12),Z5476,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2360 109),Z6240,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z7282,Z3259,Z3259⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),(R Z4834 u8 8),(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R Z1655 u80 80),(R (R Z5595 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2550 113),Z6644,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3545,Z7516,Z3545,Z3545⟩⟩,⟨⟨(R u24 Z1007 24),(R (R Z5255 u60 60) u124 124),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1905 109),Z5748,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2764,Z6834,Z2764,Z2764⟩,⟨Z3823,Z7715,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R Z7752 u98 98),(R u65 Z24 65)⟩,⟨Z1131,(R Z5288 u103 103),Z1131,Z1131⟩,⟨(R u40 Z1983 40),Z5785,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2796,Z6863,Z2796,Z2796⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4358 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1344,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1344,Z1344⟩,⟨Z2237,Z6012,Z2237,Z2237⟩,⟨Z2999,Z7122,Z2999,Z2999⟩⟩,⟨⟨Z512,Z4707,Z512,Z512⟩,⟨(R u93 Z1495 93),Z5522,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2424 109),Z6388,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3299,Z7346,Z3299,Z3299⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1787,Z5658,Z1787,Z1787⟩,⟨(R u113 Z2605 113),Z6742,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,Z7550,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4015 u8 8),Z7825,(R u1 Z44 1)⟩,⟨(R u24 Z1158 24),(R Z5317 u84 84),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z5805,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R Z2836 u103 103),Z6948,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z289,(R Z4523 u103 103),Z289,Z289⟩,⟨Z1370,(R Z5413 u84 84),Z1370,Z1370⟩,⟨(R (R Z2291 u76 76) u124 124),Z6088,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7169,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4780 u8 8),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5543 u103 103),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2496 49),Z6508,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3353,Z7379,Z3353,Z3353⟩⟩,⟨⟨Z959,(R Z5197 u84 84),Z959,Z959⟩,⟨Z1821,(R (R Z5702 u60 60) u124 124),Z1821,Z1821⟩,⟨Z2660,Z6773,Z2660,Z2660⟩,⟨Z3718,Z7598,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4208,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1205 24),(R Z5341 u84 84),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2157,(R Z5833 u103 103),Z2157,Z2157⟩,⟨(R u40 Z2857 40),Z7022,(R u40 Z2857 40),(R u40 Z2857 40)⟩⟩,⟨⟨Z332,(R (R Z4580 u60 60) u124 124),Z332,Z332⟩,⟨Z1406,Z5455,Z1406,Z1406⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6164,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3207,Z7241,Z3207,Z3207⟩⟩,⟨⟨(R u12 Z581 12),(R Z4809 u8 8),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1593 93),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2522,(R Z6564 u98 98),Z2522,Z2522⟩,⟨Z3467,(R Z7491 u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u24 Z995 24),Z5231,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u40 Z1837 40),Z5733,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2731,Z6807,Z2731,Z2731⟩,⟨Z3794,(R Z7694 u98 98),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4256 u84 84),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1292 93),(R Z5369 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2198,(R (R Z5867 u60 60) u124 124),Z2198,Z2198⟩,⟨(R u113 Z2934 113),(R Z7085 u98 98),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z4638 u60 60) u103 103) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z5483 u103 103),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6257,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3264,Z7309,Z3264,Z3264⟩⟩,⟨⟨Z750,(R Z4845 u8 8),Z750,Z750⟩,⟨Z1659,(R (R Z5614 u60 60) u124 124),Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z6664,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3564,Z7520,Z3564,Z3564⟩⟩,⟨⟨(R u29 Z1044 29),Z5262,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1935 40),Z5752,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2772,Z6838,Z2772,Z2772⟩,⟨Z3843,Z7720,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3885,(R Z7760 u98 98),(R u65 Z28 65)⟩,⟨Z1141,Z5299,Z1141,Z1141⟩,⟨(R u40 Z2031 40),(R Z5791 u103 103),(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2807,Z6870,Z2807,Z2807⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R Z4392 u103 103),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1349,(R (R Z5392 u84 84) u103 103),Z1349,Z1349⟩,⟨Z2243,Z6028,Z2243,Z2243⟩,⟨(R Z3023 u60 60),Z7127,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z531,Z4716,Z531,Z531⟩,⟨(R u29 Z1505 29),Z5527,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u40 (R u16 Z2455 16) 40),Z6408,(R u40 (R u16 Z2455 16) 40),(R u40 (R u16 Z2455 16) 40)⟩,⟨Z3306,Z7350,Z3306,Z3306⟩⟩,⟨⟨Z907,(R (R Z4879 u8 8) u103 103),Z907,Z907⟩,⟨Z1799,Z5666,Z1799,Z1799⟩,⟨(R u113 Z2615 113),Z6753,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3649,Z7555,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4031 u8 8),Z7835,(R u65 Z64 65)⟩,⟨Z1190,(R Z5322 u84 84),Z1190,Z1190⟩,⟨(R u109 Z2110 109),(R (R Z5811 u60 60) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2840,Z6956,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z293 78),Z4535,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1385,(R Z5417 u84 84),Z1385,Z1385⟩,⟨(R u45 Z2298 45),Z6108,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7181,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4785 u8 8) u84 84),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1565 29),(R (R Z5548 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2507 113),Z6524,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,Z7385,Z3373,Z3373⟩⟩,⟨⟨Z980,(R Z5204 u84 84),Z980,Z980⟩,⟨(R u40 Z1825 40),Z5719,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R Z2677 u84 84),Z6777,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3735,Z7612,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4220,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1212 24),(R Z5347 u84 84),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2162,Z5843,Z2162,Z2162⟩,⟨Z2867,Z7030,Z2867,Z2867⟩⟩,⟨⟨Z347,Z4595,Z347,Z347⟩,⟨Z1410,(R (R Z5461 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2332 45),(R Z6196 u98 98),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3216,(R Z7251 u98 98),Z3216,Z3216⟩⟩,⟨⟨(R u12 Z585 12),(R Z4815 u8 8),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1606,(R (R Z5574 u60 60) u124 124),Z1606,Z1606⟩,⟨(R u49 Z2526 49),Z6584,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z7496,Z3495,Z3495⟩⟩,⟨⟨Z999,Z5238,Z999,Z999⟩,⟨Z1854,(R (R Z5740 u60 60) u124 124),Z1854,Z1854⟩,⟨Z2748,Z6812,Z2748,Z2748⟩,⟨Z3800,Z7699,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4288 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1307,(R Z5373 u84 84),Z1307,Z1307⟩,⟨Z2212,Z5871,Z2212,Z2212⟩,⟨Z2965,Z7090,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4647 u103 103),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5496 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u45 Z2385 45),Z6276,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3272,Z7314,Z3272,Z3272⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4852 u8 8),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5623,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z6680,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3578,(R Z7530 u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u93 Z1082 93),Z5266,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z5758 u60 60) u124 124),Z1943,Z1943⟩,⟨Z2776,(R Z6843 u98 98),Z2776,Z2776⟩,⟨Z3854,Z7728,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7736 u98 98),(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),Z5279,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5765 u60 60) u103 103) u124 124),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2783,Z6849,Z2783,Z2783⟩⟩,⟨⟨Z194,Z4327,Z194,Z194⟩,⟨Z1327,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1327,Z1327⟩,⟨Z2222,Z5980,Z2222,Z2222⟩,⟨Z2990,Z7098,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4667,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u93 Z1485 93),(R (R Z5503 u60 60) u124 124),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6352,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3280,Z7319,Z3280,Z3280⟩⟩,⟨⟨(R u16 Z787 16),(R Z4858 u8 8),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1733,(R (R Z5644 u60 60) u124 124),Z1733,Z1733⟩,⟨(R u49 Z2588 49),Z6692,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3613,Z7536,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3984 u8 8),Z7777,(R u1 Z36 1)⟩,⟨Z1146,Z5309,Z1146,Z1146⟩,⟨(R u40 Z2038 40),Z5797,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2817,Z6875,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4459 u60 60) u124 124),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1356,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1356,Z1356⟩,⟨(R u12 Z2257 12),Z6052,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3045,Z7158,Z3045,Z3045⟩⟩,⟨⟨Z556,Z4732,Z556,Z556⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5535,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R Z2484 u80 80),Z6432,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3317,(R Z7360 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R Z931 u84 84),(R (R (R Z4895 u8 8) u60 60) u124 124),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1813 u103 103),(R (R Z5677 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2647,Z6759,Z2647,Z2647⟩,⟨Z3690,Z7582,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4040 u8 8) u60 60) u124 124),Z7844,(R u1 Z89 1)⟩,⟨(R Z1195 u88 88),(R Z5330 u84 84),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2133,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2133,Z2133⟩,⟨(R u24 Z2847 24),Z6987,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R Z322 u8 8),Z4548,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1392,(R (R Z5428 u60 60) u124 124),Z1392,Z1392⟩,⟨(R u109 Z2316 109),(R Z6132 u98 98),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3171,Z7202,Z3171,Z3171⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4792 u8 8) u84 84),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1580 93),Z5553,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2512 113),(R Z6543 u98 98),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3388,Z7390,Z3388,Z3388⟩⟩,⟨⟨(R Z986 u84 84),Z5217,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u40 Z1830 40),Z5724,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2705,Z6797,Z2705,Z2705⟩,⟨Z3763,Z7621,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4232,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R Z1226 u8 8) 24),(R Z5358 u84 84),(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2184 u98 98),(R (R Z5857 u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R (R Z2889 u88 88) u104 104),Z7055,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R Z352 u103 103),Z4615,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u12 Z1419 12),(R (R Z5470 u60 60) u124 124),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2357 109),Z6220,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3246,Z7275,Z3246,Z3246⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R Z4827 u8 8),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨Z1645,(R (R Z5581 u60 60) u124 124),Z1645,Z1645⟩,⟨(R u49 Z2531 49),Z6632,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,(R Z7512 u98 98),Z3505,Z3505⟩⟩,⟨⟨Z1004,(R Z5250 u103 103),Z1004,Z1004⟩,⟨(R Z1869 u104 104),Z5745,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2757,Z6830,Z2757,Z2757⟩,⟨Z3817,Z7704,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R Z7740 u98 98),(R u65 Z20 65)⟩,⟨Z1120,Z5283,Z1120,Z1120⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5776 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2787,Z6853,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4336,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,(R Z5383 u84 84),Z1335,Z1335⟩,⟨Z2230,Z5996,Z2230,Z2230⟩,⟨(R Z2996 u124 124),Z7106,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4699 u60 60) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u93 Z1490 93),Z5516,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2412 109),Z6376,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3293,Z7331,Z3293,Z3293⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4866 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,(R (R Z5651 u60 60) u124 124),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6712,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3635,Z7547,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4007 u8 8),Z7788,(R u1 Z41 1)⟩,⟨(R u24 Z1153 24),(R Z5314 u84 84),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨(R u40 Z2047 40),Z5801,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨Z2831,Z6880,Z2831,Z2831⟩⟩,⟨⟨Z286,Z4516,Z286,Z286⟩,⟨Z1360,(R Z5410 u84 84),Z1360,Z1360⟩,⟨Z2273,Z6076,Z2273,Z2273⟩,⟨(R Z3049 u124 124),Z7164,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z4775 u8 8),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2490 49),Z6448,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3333,Z7366,Z3333,Z3333⟩⟩,⟨⟨Z936,(R Z5193 u84 84),Z936,Z936⟩,⟨Z1818,(R (R Z5695 u60 60) u124 124),Z1818,Z1818⟩,⟨(R Z2652 u60 60),(R Z6769 u98 98),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3708,(R Z7590 u98 98),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4048 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1199 u88 88),(R Z5335 u84 84),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2151,(R Z5826 u103 103),Z2151,Z2151⟩,⟨(R u40 Z2854 40),(R Z7000 u98 98),(R u40 Z2854 40),(R u40 Z2854 40)⟩⟩,⟨⟨Z328,(R Z4560 u103 103),Z328,Z328⟩,⟨Z1396,Z5439,Z1396,Z1396⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,Z7209,Z3183,Z3183⟩⟩,⟨⟨(R u16 (R u12 Z578 12) 16),(R Z4799 u8 8),(R u16 (R u12 Z578 12) 16),(R u16 (R u12 Z578 12) 16)⟩,⟨(R u93 Z1590 93),Z5558,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2516 113),(R Z6556 u98 98),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3462,Z7394,Z3462,Z3462⟩⟩,⟨⟨Z992,Z5224,Z992,Z992⟩,⟨Z1834,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2719 113),Z6803,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3773,(R Z7691 u98 98),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z141,Z4247,Z141,Z141⟩,⟨(R u93 Z1281 93),(R (R Z5365 u84 84) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2189,Z5864,Z2189,Z2189⟩,⟨(R u49 Z2895 49),Z7067,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4624 u103 103),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u12 Z1427 12),Z5477,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6244,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3260,Z7284,Z3260,Z3260⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R (R Z1656 u80 80) u88 88),Z5599,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2552 113),Z6652,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,Z7517,Z3546,Z3546⟩⟩,⟨⟨(R u24 Z1008 24),Z5259,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 Z1906 109),Z5749,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6835,Z2768,Z2768⟩,⟨Z3824,Z7716,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R Z7753 u98 98),(R u65 Z25 65)⟩,⟨Z1138,(R (R (R Z5289 u60 60) u103 103) u124 124),Z1138,Z1138⟩,⟨(R u40 Z1984 40),(R (R Z5786 u60 60) u124 124),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2797,Z6865,Z2797,Z2797⟩⟩,⟨⟨(R Z244 u77 77),(R (R Z4359 u60 60) u124 124),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1345,(R Z5388 u84 84),Z1345,Z1345⟩,⟨Z2238,Z6016,Z2238,Z2238⟩,⟨Z3011,Z7123,Z3011,Z3011⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4711 u60 60) u124 124),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),Z5523,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2435,Z6392,Z2435,Z2435⟩,⟨Z3300,Z7347,Z3300,Z3300⟩⟩,⟨⟨Z894,(R Z4874 u8 8),Z894,Z894⟩,⟨Z1788,(R (R Z5660 u60 60) u124 124),Z1788,Z1788⟩,⟨(R u113 Z2612 113),Z6743,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3642,Z7551,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4019 u8 8) u103 103),Z7828,(R u1 Z45 1)⟩,⟨Z1167,(R Z5318 u84 84),Z1167,Z1167⟩,⟨(R u40 (R Z2055 u8 8) 40),Z5807,(R u40 (R Z2055 u8 8) 40),(R u40 (R Z2055 u8 8) 40)⟩,⟨(R Z2837 u103 103),(R Z6949 u98 98),(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4524 u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,(R Z5414 u84 84),Z1380,Z1380⟩,⟨(R (R Z2292 u76 76) u124 124),Z6092,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7172,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u16 (R u12 Z566 12) 16),(R (R (R Z4781 u8 8) u60 60) u124 124),(R u16 (R u12 Z566 12) 16),(R u16 (R u12 Z566 12) 16)⟩,⟨Z1553,Z5544,Z1553,Z1553⟩,⟨(R u49 Z2499 49),Z6512,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3357,Z7380,Z3357,Z3357⟩⟩,⟨⟨Z960,(R Z5199 u84 84),Z960,Z960⟩,⟨Z1822,(R (R Z5705 u60 60) u124 124),Z1822,Z1822⟩,⟨Z2666,Z6774,Z2666,Z2666⟩,⟨Z3719,Z7599,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4211,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1206 24),(R Z5342 u84 84),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2158,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2158,Z2158⟩,⟨(R u24 Z2858 24),Z7026,(R u24 Z2858 24),(R u24 Z2858 24)⟩⟩,⟨⟨Z334,Z4583,Z334,Z334⟩,⟨Z1407,Z5457,Z1407,Z1407⟩,⟨Z2329,Z6180,Z2329,Z2329⟩,⟨Z3208,Z7243,Z3208,Z3208⟩⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,⟨(R u93 Z1594 93),(R Z5564 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2523 49),(R Z6568 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩,⟨⟨(R u24 Z996 24),(R (R Z5232 u60 60) u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1838,(R (R Z5735 u60 60) u124 124),Z1838,Z1838⟩,⟨Z2734,(R Z6808 u98 98),Z2734,Z2734⟩,⟨Z3795,(R Z7695 u98 98),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z174,(R Z4276 u84 84),Z174,Z174⟩,⟨(R u93 Z1293 93),(R (R (R Z5370 u60 60) u84 84) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2199,Z5868,Z2199,Z2199⟩,⟨Z2942,Z7086,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R (R Z5485 u60 60) u103 103) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨Z2382,Z6260,Z2382,Z2382⟩,⟨Z3266,(R Z7310 u98 98),Z3266,Z3266⟩⟩,⟨⟨Z767,(R (R (R Z4846 u8 8) u60 60) u124 124),Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5620,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2574 u98 98),Z6668,(R Z2574 u98 98),(R Z2574 u98 98)⟩,⟨Z3566,(R Z7522 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u93 Z1070 93),Z5263,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u40 Z1936 40),(R Z5753 u103 103),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2773,(R Z6839 u98 98),Z2773,Z2773⟩,⟨Z3847,Z7722,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3886,(R Z7761 u98 98),(R u65 Z30 65)⟩,⟨(R Z1142 u88 88),(R (R Z5300 u60 60) u124 124),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u40 Z2032 40),(R Z5792 u103 103),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨Z2808,Z6871,Z2808,Z2808⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4410 u60 60) u124 124),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1350,(R (R Z5393 u84 84) u103 103),Z1350,Z1350⟩,⟨(R u12 Z2246 12),Z6032,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3037,(R Z7136 u98 98),Z3037,Z3037⟩⟩,⟨⟨Z550,(R (R Z4723 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z5529 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2467,(R Z6412 u98 98),Z2467,Z2467⟩,⟨Z3310,Z7351,Z3310,Z3310⟩⟩,⟨⟨Z908,(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),Z908,Z908⟩,⟨Z1800,(R (R Z5669 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2616 113),(R Z6754 u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3651,Z7556,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4035 u8 8),Z7836,(R u65 Z66 65)⟩,⟨Z1191,(R Z5323 u84 84),Z1191,Z1191⟩,⟨(R u109 Z2116 109),Z5812,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z6961 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z296,(R (R Z4542 u60 60) u124 124),Z296,Z296⟩,⟨Z1388,Z5418,Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z6113,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7183,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u16 (R u12 Z570 12) 16),(R (R Z4786 u8 8) u84 84),(R u16 (R u12 Z570 12) 16),(R u16 (R u12 Z570 12) 16)⟩,⟨(R u29 Z1566 29),Z5549,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2508 113),Z6532,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7386,Z3375,Z3375⟩⟩,⟨⟨Z981,(R (R (R Z5205 u60 60) u84 84) u124 124),Z981,Z981⟩,⟨Z1826,Z5720,Z1826,Z1826⟩,⟨(R (R Z2678 u84 84) u124 124),Z6778,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3737,Z7614,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4223 u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1214 24),(R (R (R Z5349 u60 60) u84 84) u124 124),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2166,(R (R Z5844 u60 60) u124 124),Z2166,Z2166⟩,⟨Z2868,Z7033,Z2868,Z2868⟩⟩,⟨⟨(R Z348 u103 103),Z4603,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1411,Z5464,Z1411,Z1411⟩,⟨(R u45 Z2334 45),Z6200,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3234,(R Z7254 u98 98),Z3234,Z3234⟩⟩,⟨⟨(R u12 Z589 12),(R (R Z4818 u8 8) u103 103),(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u24 (R u16 Z1623 16) 24),Z5577,(R u24 (R u16 Z1623 16) 24),(R u24 (R u16 Z1623 16) 24)⟩,⟨(R u49 Z2527 49),Z6588,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,Z7497,Z3496,Z3496⟩⟩,⟨⟨(R u24 Z1000 24),Z5242,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1864,Z5741,Z1864,Z1864⟩,⟨Z2749,Z6813,Z2749,Z2749⟩,⟨Z3808,Z7700,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4297 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1316,(R (R Z5374 u84 84) u103 103),Z1316,Z1316⟩,⟨Z2217,(R (R Z5872 u60 60) u124 124),Z2217,Z2217⟩,⟨(R Z2967 u60 60),Z7091,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4648 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1473 29),Z5499,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2393 45),Z6280,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3273,Z7315,Z3273,Z3273⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),(R Z4854 u8 8),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5628 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2578 49),Z6681,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z7532,Z3589,Z3589⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5269 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1949,Z5759,Z1949,Z1949⟩,⟨Z2777,(R Z6844 u98 98),Z2777,Z2777⟩,⟨Z3855,Z7731,Z3855,Z3855⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29819 ok29819)
