import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26523 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (node (lf 34636696838159) (lf 8265096191712208519192) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819226783) (lf 1071941932995690510) (lf 12819226783) (lf 12819226783)) (node (lf 6510288977) (lf 9076626824669780443150) (lf 6510288977) (lf 6510288977))) (node (node (lf 40133852274697) (lf 9664225296) (lf 40133852274697) (lf 40133852274697)) (node (lf 15772016811) (lf 8855220876281263800364) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745161) (lf 1107975678689460260) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8560181045397803286550) (lf 1908841) (lf 1908841))) (node (node (lf 783713206245908614) (lf 109956397858883) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308920467) (lf 138550545711156) (lf 16308920467) (lf 16308920467)) (node (lf 14430134419) (lf 1108013062084804712) (lf 14430134419) (lf 14430134419)) (node (lf 7584161873) (lf 135255768875116) (lf 7584161873) (lf 7584161873))) (node (node (lf 118208171548823) (lf 7895990169053459496976) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362543129) (lf 14362329174) (lf 4362543129) (lf 4362543129)) (node (lf 123709622509769) (lf 972852292208951304) (lf 123709622509769) (lf 123709622509769)) (node (lf 8389533793) (lf 1062957271447371844) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 8855301932278463594524) (lf 1400995) (lf 1400995)) (node (lf 1728707) (lf 738675561106538518) (lf 1728707) (lf 1728707)) (node (lf 1876163) (lf 101165002326036) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609028) (lf 954870333855924252) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1062952877763674252) (lf 131952938975276) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1044953874296242312) (lf 1107976778201088038) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930605) (lf 127554355527716) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 79724123619464) (lf 14228414548) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704738771141) (lf 6789077433839769534472) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724904574675183108148) (lf 7305793448880598712356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7896026205551422750854) (lf 900799095546380304) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548467) (lf 738675560167014408) (lf 1548467) (lf 1548467)) (node (lf 1810643) (lf 101164465455116) (lf 1810643) (lf 1810643)) (node (lf 3326223) (lf 9076897071433748742214) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3178857) (lf 13221568645) (lf 13221568645)) (node (lf 819750800901554310) (lf 94568603549726) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98530627489893313900199942) (lf 1107970730551590934) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7852630117) (lf 9002839851673342902292) (lf 7852630117) (lf 7852630117))) (node (node (lf 11610988683) (lf 86869874860062) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176664260774) (lf 900815588220796974) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 44535523139655) (lf 972885282054144068) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484269) (lf 12348686392) (lf 16980484269) (lf 16980484269))) (node (node (lf 83418980732527781374738436) (lf 16912769148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65424767508519) (lf 12885934144) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 6125057697579801018376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 8781478932684030279718) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 101715094462613) (lf 131951059927056) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362575917) (lf 1130533257969762312) (lf 4362575917) (lf 4362575917)) (node (lf 8389402717) (lf 7305586271203111387150) (lf 8389402717) (lf 8389402717)) (lf 3473695))) (node (node (node (lf 4764917767) (lf 3187075) (lf 4764917767) (lf 4764917767)) (node (lf 303113) (lf 109961766567966) (lf 303113) (lf 303113)) (node (lf 40136939708425) (lf 16846225512) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944167) (lf 6789140491931134230550) (lf 7449944167) (lf 7449944167))) (node (node (lf 25840603750411) (lf 1135002771931029550) (lf 25840603750411) (lf 25840603750411)) (node (lf 368657) (lf 138550143057966) (lf 368657) (lf 368657)) (node (lf 62127843434513) (lf 138003205521488) (lf 62127843434513) (lf 62127843434513)) (node (lf 131407344877742) (lf 130855172161606) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 7822230220957885309074) (lf 83572547584016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 135801968320663) (lf 123153758814286) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 7231952413996934955016) (lf 1777753) (lf 1777753)) (node (lf 8389566525) (lf 9076689898154307928120) (lf 8389566525) (lf 8389566525))) (node (node (lf 1302683) (lf 6715398552731947221016) (lf 1302683) (lf 1302683)) (node (lf 16980091037) (lf 1130485979371716622) (lf 16980091037) (lf 16980091037)) (node (lf 6510338135) (lf 135249460641806) (lf 6510338135) (lf 6510338135)) (lf 3440955)))) (node (node (node (node (lf 155659) (lf 3457359) (lf 155659) (lf 155659)) (node (lf 10551960982613777399822) (lf 131951596797976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115624304824) (lf 10403086356) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 8560181040999756775438) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 84122371432583) (lf 702645109250031640) (lf 84122371432583) (lf 84122371432583)) (node (lf 3020201997) (lf 8855301941074556616748) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 891803996086911014) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789388489) (lf 8560262110191096102934) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1140973581) (lf 1135017065582231619) (lf 1140973581) (lf 1140973581)) (node (lf 64325255864341) (lf 8855337975369133785142) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610181) (lf 76974940848136) (lf 64327403610181) (lf 64327403610181)) (node (lf 16175186156) (lf 7305658340891777351716) (lf 16175186156) (lf 16175186156))) (node (node (lf 100615985488019) (lf 9297942718657935556624) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 1135030259856408672) (lf 106115288703129) (lf 106115288703129)) (node (lf 123709622493337) (lf 1107960283043332104) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 9076843027138708570180) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3277145) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517413499013) (lf 1080949679992717340) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868501719538221060) (lf 882790749182656534) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1892547) (lf 118757188632596) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 13087506460) (lf 9597722763) (lf 9597722763)) (node (lf 3154468879) (lf 11543756844) (lf 3154468879) (lf 3154468879)) (node (lf 13624713357) (lf 1130512370469748792) (lf 13624713357) (lf 13624713357)) (node (lf 132507057873069) (lf 135250937036836) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731932296) (lf 14362632278) (lf 9731932296) (lf 9731932296)) (node (lf 103915996881045) (lf 12885540928) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834406084) (lf 90169080578056) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 7969885242734605287460) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 31337759301641) (lf 1008885487811280912) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564851) (lf 828747552714588168) (lf 1564851) (lf 1564851)) (node (lf 1827027) (lf 129751768203276) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 1071984262045827152) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3309933) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023060679) (lf 11141341222) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906709733) (lf 9003074038853966594068) (lf 15906709733) (lf 15906709733))) (node (node (lf 95118293082253) (lf 1080958479508570156) (lf 95118293082253) (lf 95118293082253)) (node (lf 8781505959233624260750) (lf 1008901980485697582) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 108862053679174) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826572574767) (lf 108864805060676) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108257235091) (lf 1032259) (lf 117108257235091) (lf 117108257235091)) (node (lf 93696104730989123407855654) (lf 116561655005256) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441748119) (lf 8707601867903835865096) (lf 119311441748119) (lf 119311441748119)) (node (lf 135805928259766) (lf 8560262118987189125158) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 119309428007063) (lf 9664708624) (lf 119309428007063) (lf 119309428007063)) (node (lf 8389107765) (lf 1107970729612066824) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 9076473702282449567758) (lf 8389369885) (lf 8389369885)) (lf 3227943))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 7046733833) (lf 86869874950174) (lf 7046733833) (lf 7046733833)) (node (lf 57730333745223) (lf 16510050422) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 9002749780780306956310) (lf 7986798663) (lf 7986798663))) (node (node (lf 81605370723245044590043142) (lf 12080930868) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 7583670289) (lf 7822284277342989189172) (lf 7583670289) (lf 7583670289)) (node (lf 12396716473473078771784) (lf 138004682096720) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584211049) (lf 15570108496) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 7084261372214724771856) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1032270) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 8707691939896383438856) (lf 53332287348809) (lf 53332287348809)) (node (lf 1139548161054703804) (lf 1071957873766563896) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10478020865789331144716) (lf 7084360455804573614104) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8523358271) (lf 747682759824424974) (lf 8523358271) (lf 8523358271)) (node (lf 6376054863) (lf 8560027918612425900046) (lf 6376054863) (lf 6376054863)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 94568469331996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953551032) (lf 891797948303196180) (lf 12953551032) (lf 12953551032)) (node (lf 843877) (lf 8560262105793049591822) (lf 843877) (lf 843877))) (node (node (lf 110510650499205) (lf 900803493190197272) (lf 110510650499205) (lf 110510650499205)) (node (lf 95119232770189) (lf 109962706092076) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107668906181) (lf 972868789379727398) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108541542600) (lf 9076870023447705403414) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5435957263) (lf 123156241842254) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025198314593337364) (lf 12214452278) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 102762974726248130400632900) (lf 6124958618387998687240) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 8781397866791225835556) (lf 16577896691) (lf 16577896691))) (node (node (lf 118208171532423) (lf 7822239221555506102288) (lf 118208171532423) (lf 118208171532423)) (node (lf 101717040857240) (lf 698134917183275016) (lf 101717040857240) (lf 101717040857240)) (node (lf 977398781112287384) (lf 8781695088973470040072) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3482023) (lf 1071965570347958342) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 4630585349) (lf 4630585349)) (node (lf 1026915284114751620) (lf 116558702215196) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15369576645) (lf 137998776270870) (lf 15369576645) (lf 15369576645)) (node (lf 1925283) (lf 134150351650836) (lf 1925283) (lf 1925283))) (node (node (lf 1155085) (lf 810734798842003486) (lf 1155085) (lf 1155085)) (node (lf 61026049777679) (lf 819750794927980590) (lf 61026049777679) (lf 61026049777679)) (node (lf 15906414733) (lf 1044936279022436408) (lf 15906414733) (lf 15906414733)) (node (lf 16175177957) (lf 118758396592166) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 1135024766928781398) (lf 14161207443) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 9298113881832055013440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 108860778528776) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 8560262117887677497380) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 48929945329673) (lf 79173293555728) (lf 48929945329673) (lf 48929945329673)) (node (lf 1466539) (lf 891797947497889800) (lf 1466539) (lf 1466539)) (node (lf 1728715) (lf 9002749775282748817420) (lf 1728715) (lf 1728715)) (node (lf 3375389) (lf 1108016358136594512) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3309935) (lf 1006706695) (lf 1006706695)) (node (lf 7046750245) (lf 8855256897381701435422) (lf 7046750245) (lf 7046750245)) (node (lf 963880284776317062) (lf 13154607172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443613413) (lf 108861718052886) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537246853) (lf 900815593925050414) (lf 10537246853) (lf 10537246853)) (node (lf 7583686701) (lf 8855392014166615818286) (lf 7583686701) (lf 7583686701)) (node (lf 61028197523471) (lf 1044943975603830854) (lf 61028197523471) (lf 61028197523471)) (node (lf 110621361578709332299202606) (lf 129755526299716) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 99516339658901) (lf 5756068777307456864272) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015777091751) (lf 138551887888456) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 6789149491433807593480) (lf 118211661586583) (lf 118211661586583)) (node (lf 1112522164304265398) (lf 9076897053841562697766) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119309428007049) (lf 85772107743256) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 747682759690207244) (lf 12953559213) (lf 12953559213)) (node (lf 15101304989) (lf 107761669537806) (lf 15101304989) (lf 15101304989)) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3383707) (lf 13355835527) (lf 13355835527)) (node (lf 7046897673) (lf 123155906297886) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874309) (lf 828752501791981604) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 8560036930209727168534) (lf 15638257863) (lf 15638257863))) (node (node (lf 96216999387271) (lf 900819985864613942) (lf 96216999387271) (lf 96216999387271)) (node (lf 7583834129) (lf 12080234548) (lf 7583834129) (lf 7583834129)) (node (lf 12396716473473078722576) (lf 1130531064315183192) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 7584211025) (lf 16509747280) (lf 7584211025) (lf 7584211025))) (node (node (lf 47832447000599) (lf 7084324422609508073488) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558581) (lf 131955623329876) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332287332377) (lf 7969876220142187741192) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800687) (lf 9002983986652628320312) (lf 8523800687) (lf 8523800687))) (node (node (lf 85837127663780156267462668) (lf 7822284261949826400280) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 891797947900542990) (lf 4228243487) (lf 4228243487)) (node (lf 6375989279) (lf 747675608838094862) (lf 6375989279) (lf 6375989279)) (lf 3293509)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 319523) (lf 98966515908636) (lf 319523) (lf 319523)) (node (lf 680003) (lf 1130531059751780372) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 9076897040647423164430) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 83571339976728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130303739076749) (lf 116559775957036) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258756) (lf 1130533259983028262) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040960235) (lf 107763145932836) (lf 16040960235) (lf 16040960235))) (node (node (lf 5435957257) (lf 639043) (lf 5435957257) (lf 5435957257)) (node (lf 99517816152213) (lf 963870384271835190) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726246480931749908) (lf 9076437670186895654920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9224480056519836713138) (lf 7305739405685070168100) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7895918115861830975622) (lf 8265006115321614434320) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1007679) (lf 698140414741495816) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 9076897037348888281096) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 8707908146763358076998) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 131951865233436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670170696942895236) (lf 1130531059885998102) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8929278100447367282850) (lf 7969732111551181389844) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 95117487743115) (lf 1008895937332641822) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 8265006131814288850990) (lf 105015105872015) (lf 105015105872015)) (node (lf 129755929673868) (lf 891820488761327684) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177901) (lf 134151559610406) (lf 16175177901) (lf 16175177901))) (node (node (lf 46731190542357) (lf 15033983072) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 123158187999296) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426915254343) (lf 129751499767816) (lf 65426915254343) (lf 65426915254343)) (node (lf 1135041811574325428) (lf 9003056033251550101540) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 10330573028832560988180) (lf 117657408552976) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056363) (lf 972862740790706184) (lf 2056363) (lf 2056363)) (node (lf 1663131) (lf 9002677718788222386190) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 9003074085033454960744) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3309941) (lf 1543626759) (lf 1543626759)) (node (lf 3825524745) (lf 105563719991326) (lf 3825524745) (lf 3825524745)) (node (lf 1646665) (lf 1269840) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 129752439291926) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 1080959579020197934) (lf 1171471) (lf 1171471)) (node (lf 4362461201) (lf 963865986225324078) (lf 4362461201) (lf 4362461201)) (node (lf 62127843434569) (lf 1130534361642156102) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080995317913796782) (lf 13288210502) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136316053) (lf 6715299469142098378768) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 1080981565829988430) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 8707610875103090622472) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 9002893914660080746552) (lf 2056435) (lf 2056435))) (node (node (lf 972878684850651272) (lf 86871619387416) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058205) (lf 1044920335097200652) (lf 12685058205) (lf 12685058205)) (node (lf 2072797) (lf 127552879132686) (lf 2072797) (lf 2072797)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 900799095143686160) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 10604232734) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 972867689868099620) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 8560117995003019984918) (lf 16040911015) (lf 16040911015))) (node (node (lf 6420178585566483398790) (lf 100064014393398) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148170899) (lf 117659824472116) (lf 12148170899) (lf 12148170899)) (node (lf 14430150867) (lf 1071984265065775208) (lf 14430150867) (lf 14430150867)) (node (lf 925805) (lf 129757942218856) (lf 925805) (lf 925805))) (node (node (lf 100615582834835) (lf 7084333429808762830864) (lf 100615582834835) (lf 100615582834835)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (node (lf 12691792317210304249880) (lf 891787498379329544) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523849793) (lf 8560181070686570725444) (lf 8523849793) (lf 8523849793))) (node (node (lf 990895282651873428) (lf 109961363914776) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575599) (lf 972862741193359374) (lf 12953575599) (lf 12953575599)) (node (lf 14967038111) (lf 7305739393590442262542) (lf 14967038111) (lf 14967038111)) (lf 3227975))))) (node (node (node (node (node (lf 90117) (lf 3457353) (lf 90117) (lf 90117)) (node (lf 10551816850382935736334) (lf 116558433779736) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1581121) (lf 1130534357884059662) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 882783597659455502) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 4899086345) (lf 13087408144) (lf 4899086345) (lf 4899086345)) (node (lf 1417261) (lf 783720901618548780) (lf 1417261) (lf 1417261)) (node (lf 99135164195684672269221896) (lf 1130504672680280102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7584161865) (lf 9076689879462610255894) (lf 7584161865) (lf 7584161865))) (node (node (lf 783713206178758790) (lf 1080973869248479299) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 12080627764) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 1130538761970434152) (lf 16309182611) (lf 16309182611)) (node (lf 925777) (lf 135255903092846) (lf 925777) (lf 925777))) (node (node (lf 100615582834823) (lf 8264925050528321617936) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719541) (lf 131956428636256) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 1044909887320621064) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389533761) (lf 1107993268392165444) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 1597579) (lf 3539287) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 105563585773596) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 107762072190996) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 963856087936163868) (lf 1138699) (lf 1138699)) (node (lf 1062952877763625100) (lf 9298239971626505338924) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 1130538757541249062) (lf 1925323) (lf 1925323)) (node (lf 13429734148749317144620) (lf 129753378816036) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 79724123619464) (lf 14227767363) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973625493) (lf 12214845494) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 675614716265152520) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664576213) (lf 7969876235535350530084) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1253401) (lf 8855337954478412857360) (lf 1253401) (lf 1253401)) (node (lf 1548459) (lf 1130493675550572552) (lf 1548459) (lf 1548459)) (node (lf 1810635) (lf 108861046964236) (lf 1810635) (lf 1810635)) (node (lf 3457297) (lf 1044953867785797712) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981531652258) (lf 7379481342685233922078) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 98531217785703672605851654) (lf 11006148635) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 9002893894868871446548) (lf 7315693637) (lf 7315693637))) (node (node (lf 86321394720901) (lf 783720904101576748) (lf 86321394720901) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 109962840309806) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806795) (lf 1130522266879852612) (lf 61028331806795) (lf 61028331806795)) (node (lf 9298240007368016167084) (lf 127555697705016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 83418980840614172431630340) (lf 16912449603) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508503) (lf 963880277192065096) (lf 65424767508503) (lf 65424767508503)) (node (lf 103366625961301253300994070) (lf 6789140484234552836104) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 135805995245751) (lf 8560172046994641551398) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 119307280507029) (lf 9298239956233342550032) (lf 119307280507029) (lf 119307280507029)) (node (lf 4362575901) (lf 1071941932593037320) (lf 4362575901) (lf 4362575901)) (node (lf 6510321693) (lf 675618014800035854) (lf 6510321693) (lf 6510321693)) (lf 3490079))) (node (node (node (lf 4765048839) (lf 3219847) (lf 4765048839) (lf 4765048839)) (node (lf 860197) (lf 1080950779504345118) (lf 860197) (lf 860197)) (node (lf 48933703852103) (lf 15838961772) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274567) (lf 7231862349700968775702) (lf 7047274567) (lf 7047274567))) (node (node (lf 25840603750407) (lf 95668451393582) (lf 25840603750407) (lf 25840603750407)) (node (lf 925741) (lf 11677974574) (lf 925741) (lf 925741)) (node (lf 62128917192777) (lf 127553751547984) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 134153707094086) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 6641530507245635469328) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 7010591510958326464662) (lf 16107044942) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 7305739390291907379208) (lf 53332287348821) (lf 53332287348821)) (node (lf 114852565098911132447113276) (lf 972878680488017976) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1269907) (lf 783709903281045528) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 10403037198) (lf 1564735) (lf 1564735)) (node (lf 6510338127) (lf 6125057700878335901710) (lf 6510338127) (lf 6510338127)) (lf 3473723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178833) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 138548666662936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624304824) (lf 738675560972320788) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101313244) (lf 9076689875064563744782) (lf 15101313244) (lf 15101313244))) (node (node (lf 110510650499207) (lf 711652308504789016) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315234853) (lf 105564659515436) (lf 7315234853) (lf 7315234853)) (node (lf 128107668906183) (lf 1130512369261789222) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080992019110461640) (lf 9076770944255903072278) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898509) (lf 1135017070347386952) (lf 44531361898509) (lf 44531361898509)) (node (lf 64324987297813) (lf 109963377180726) (lf 64324987297813) (lf 64324987297813)) (node (lf 48933972254741) (lf 5534662808028219293704) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175186152) (lf 7969741127546529169444) (lf 16175186152) (lf 16175186152))) (node (node (lf 118208171532435) (lf 783705508455759888) (lf 118208171532435) (lf 118208171532435)) (node (lf 864792845495992472) (lf 138554572243056) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 119311307448473) (lf 8560262102494514708488) (lf 119311307448473) (lf 119311307448473)) (node (lf 3293443) (lf 972886377069412422) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3342681) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 10469621788) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940559313576148996) (lf 891797948437413910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892515) (lf 127553281785876) (lf 1892515) (lf 1892515))) (node (node (lf 11476770955) (lf 1134996726765027356) (lf 11476770955) (lf 11476770955)) (node (lf 3154436111) (lf 1135001672554086444) (lf 3154436111) (lf 3154436111)) (node (lf 15906463885) (lf 101165472284728) (lf 15906463885) (lf 15906463885)) (node (lf 16980484331) (lf 101166210285606) (lf 16980484331) (lf 16980484331))) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (node (lf 134702859460773) (lf 105561572622400) (lf 134702859460773) (lf 134702859460773)) (node (lf 8117540287063797563540) (lf 91268592222216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 8560181053094384680996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 48929945346057) (lf 1080943082922950672) (lf 48929945346057) (lf 48929945346057)) (node (lf 1564843) (lf 1130504670667014152) (lf 1564843) (lf 1564843)) (node (lf 1827019) (lf 134149814779916) (lf 1827019) (lf 1827019)) (node (lf 3326231) (lf 1108013059601662032) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 13221666949) (lf 13221666949)) (node (lf 319525) (lf 783713205037154334) (lf 319525) (lf 319525)) (node (lf 118210990497927) (lf 11141079078) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443580645) (lf 90170020102166) (lf 16443580645) (lf 16443580645))) (node (node (lf 10537279629) (lf 11544059948) (lf 10537279629) (lf 10537279629)) (node (lf 385069) (lf 1080959575597367342) (lf 385069) (lf 385069)) (node (lf 61028331806735) (lf 138001997496390) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 13153992772) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 99516339626131) (lf 1597566) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 117661166649416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 8781388844198808289288) (lf 135804250415303) (lf 135804250415303)) (node (lf 135805928128694) (lf 8707908129171172032550) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 101715094446217) (lf 1134986279391297552) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094009373) (lf 1130538755527983112) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 90169483231246) (lf 15101305045) (lf 15101305045)) (lf 3326247))) (node (node (node (lf 13355786375) (lf 3441021) (lf 13355786375) (lf 13355786375)) (node (lf 466953) (lf 116558836432926) (lf 466953) (lf 466953)) (node (lf 48933166964745) (lf 16846340214) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 9076536757075279380502) (lf 6912794663) (lf 6912794663))) (node (node (lf 87420906365067) (lf 12080144436) (lf 87420906365067) (lf 87420906365067)) (node (lf 532497) (lf 105565196386356) (lf 532497) (lf 532497)) (node (lf 12396716465226540187664) (lf 135250333057104) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584211049) (lf 15838576720) (lf 7584211049) (lf 7584211049))) (node (node (lf 17044108140563) (lf 8264852992934283558928) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653869361651826838) (lf 8855401042256591503444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287348761) (lf 8781478916191355863048) (lf 53332287348761) (lf 53332287348761)) (node (lf 1139548161054572732) (lf 1098979471933440056) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 10478164980977407000588) (lf 8264952076524132401176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228309039) (lf 1130494775464869902) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 8781388847497343172622) (lf 8523604055) (lf 8523604055)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 999903581552459926) (lf 95667980976156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 565315) (lf 1130512368053829652) (lf 565315) (lf 565315)) (node (lf 876645) (lf 9076770939857856561166) (lf 876645) (lf 876645))) (node (node (lf 110511187370117) (lf 10939990040) (lf 110511187370117) (lf 110511187370117)) (node (lf 130303739125925) (lf 963864884029276204) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 1130522264866586662) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033582792) (lf 9076897045045469675542) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 1140957193) (lf 131948912164899) (lf 1140957193) (lf 1140957193)) (node (lf 93091568025198314593222676) (lf 116560447045686) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 102762089264516544363790356) (lf 6789041405042750504968) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 9002758795676143108132) (lf 16443662547) (lf 16443662547))) (node (node (lf 118209782210711) (lf 8264961079325340647440) (lf 118209782210711) (lf 118209782210711)) (node (lf 105565532897432) (lf 1130480481410842632) (lf 105565532897432) (lf 105565532897432)) (node (lf 1008925627905540248) (lf 9003056017858387312648) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3178761) (lf 1107994367903793222) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682161262724) (lf 8855401011470265925660) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490495621) (lf 972862741730230294) (lf 13490495621) (lf 13490495621)) (node (lf 1990851) (lf 135249863294996) (lf 1990851) (lf 1990851))) (node (node (lf 24740957921293) (lf 819741998096760862) (lf 24740957921293) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 7896026214343152943150) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 15906611341) (lf 1130531062167699512) (lf 15906611341) (lf 15906611341)) (node (lf 132507057823917) (lf 127554489745446) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 117656200593475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 8855401031261475225664) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9003002018649834291348) (lf 9127460872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1135041812513980596) (lf 9002983975657512042532) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48932092846101) (lf 116557896908816) (lf 48932092846101) (lf 48932092846101)) (node (lf 1466523) (lf 1130512367248523272) (lf 1466523) (lf 1466523)) (node (lf 2056403) (lf 9076626823570268815372) (lf 2056403) (lf 2056403)) (node (lf 3391773) (lf 1108019656671526992) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3342703) (lf 1543577607) (lf 1543577607)) (node (lf 466983) (lf 100066161770526) (lf 466983) (lf 466983)) (node (lf 1035937878814244998) (lf 16845930564) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676933) (lf 10066984982) (lf 15906676933) (lf 15906676933))) (node (node (lf 11610988677) (lf 95668451000366) (lf 11610988677) (lf 11610988677)) (node (lf 532527) (lf 116559910174766) (lf 532527) (lf 532527)) (node (lf 100949364644900102929465414) (lf 1130531063107223622) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192090799) (lf 130855037943876) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525703317) (lf 5829855753602429288464) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015777091735) (lf 13422805064) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 747672310303211528) (lf 135804116066455) (lf 135804116066455)) (node (lf 1024123) (lf 7305793459875714990136) (lf 1024123) (lf 1024123))) (node (node (lf 828746454143238280) (lf 6346391613663047041048) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559197) (lf 882790748511567884) (lf 12953559197) (lf 12953559197)) (node (lf 1810645) (lf 108861181181966) (lf 1810645) (lf 1810645)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3441023) (lf 11208417415) (lf 11208417415)) (node (lf 10920940896786177097736) (lf 131951999451166) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 44535120437257) (lf 882795697320525860) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 7305739397988488773654) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938927759) (lf 12215148598) (lf 96217938927759) (lf 96217938927759)) (node (lf 3691421747) (lf 8265096207105371308084) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 1130533263338471512) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 127557845188696) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832447049751) (lf 8264916043329066860560) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (node (lf 48933972287513) (lf 8560172030501967134728) (lf 48933972287513) (lf 48933972287513)) (node (lf 115457101795695841518534718) (lf 9076770962947600744504) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 103914386137229) (lf 8855301930079440338968) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341871) (lf 1130512367651176462) (lf 8523341871) (lf 8523341871)) (node (lf 8523603999) (lf 7969741115451901263886) (lf 8523603999) (lf 8523603999)) (lf 3342661)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 9297969746852769595420) (lf 417827) (lf 417827)) (node (lf 1614019) (lf 1130533258775068692) (lf 1614019) (lf 1614019)) (node (lf 1892581) (lf 82473304375316) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 878300893853155356) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 8855401020266358947884) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 972888033719779464) (lf 1071947981182058534) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15906726091) (lf 108862657576996) (lf 15906726091) (lf 15906726091))) (node (node (lf 10035389073414974177288) (lf 1597518) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573477) (lf 123157516910646) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400518164) (lf 81372987424776) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007157) (lf 8560118002699601379364) (lf 2007157) (lf 2007157))) (node (node (lf 7896026205551489900690) (lf 8855301925681393827856) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 417835) (lf 1130485978969063432) (lf 417835) (lf 417835)) (node (lf 1007699) (lf 78074720927756) (lf 1007699) (lf 1007699)) (node (lf 3244301) (lf 9076843028238220197958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 100617059360903) (lf 138548935098396) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 1071941933532561430) (lf 1630279) (lf 1630279)) (node (lf 7315726437) (lf 8560027921910960783380) (lf 7315726437) (lf 7315726437))) (node (node (lf 9731940491) (lf 1080950779504255006) (lf 9731940491) (lf 9731940491)) (node (lf 131404458746023) (lf 8855301942174068244526) (lf 131404458746023) (lf 131404458746023)) (node (lf 129757137682572) (lf 1130512371275055172) (lf 129757137682572) (lf 129757137682572)) (node (lf 16980484325) (lf 135251071254566) (lf 16980484325) (lf 16980484325))) (node (node (lf 46730922074117) (lf 16107462768) (lf 46730922074117) (lf 46730922074117)) (node (lf 9002857885867424645268) (lf 131954281152576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106488855) (lf 130851011411976) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 9076897052742051069988) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988168) (lf 123154966773776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 2056347) (lf 1130522262853320712) (lf 2056347) (lf 2056347)) (node (lf 9224371956932425629850) (lf 82472901722126) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 9076870068527682142312) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3252619) (lf 2617368583) (lf 2617368583)) (node (lf 7046897703) (lf 864777998329970718) (lf 7046897703) (lf 7046897703)) (node (lf 44535120453701) (lf 2056272) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 130851950936086) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603766799) (lf 11678277678) (lf 25840603766799) (lf 25840603766799)) (node (lf 7583834159) (lf 123156980039726) (lf 7583834159) (lf 7583834159)) (node (lf 44535523123217) (lf 1130537660177088582) (lf 44535523123217) (lf 44535523123217)) (node (lf 1080995317913796782) (lf 118760544075846) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117110136348821) (lf 684626313432203280) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 14362001486) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076770979996205891734) (lf 8781397851398063046664) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 891813886658396216) (lf 2056427) (lf 2056427))) (node (node (lf 237595) (lf 6715389545532692463640) (lf 237595) (lf 237595)) (node (lf 16980091061) (lf 1071941932861472780) (lf 16980091061) (lf 16980091061)) (node (lf 1810589) (lf 129751902421006) (lf 1810589) (lf 1810589)) (lf 3424567))) (node (node (node (lf 1122313) (lf 79170072240144) (lf 1122313) (lf 1122313)) (node (lf 11611234443) (lf 7084333445201925619756) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 1044925283906158628) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 9076626829067826954262) (lf 16577781959) (lf 16577781959))) (node (node (lf 711647915559436422) (lf 12886237248) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16308936883) (lf 123157382692916) (lf 16308936883) (lf 16308936883)) (node (lf 16309199059) (lf 1130534363923857512) (lf 16309199059) (lf 16309199059)) (node (lf 7584194641) (lf 130857453863016) (lf 7584194641) (lf 7584194641))) (node (node (lf 118207768879251) (lf 7379481334988652527632) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 9298239994716249522262) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509781) (lf 7969885227341442498568) (lf 123709622509781) (lf 123709622509781)) (node (lf 8523751521) (lf 8707755023276515573828) (lf 8523751521) (lf 8523751521))) (node (node (lf 990895282651873420) (lf 10201186328) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575583) (lf 1130522263255973902) (lf 12953575583) (lf 12953575583)) (node (lf 123160269340830) (lf 828740402130911246) (lf 123160269340830) (lf 123160269340830)) (lf 3260743))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 10551960965571011592206) (lf 117657945423896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 532541) (lf 1107970730014720014) (lf 532541) (lf 532541)) (node (lf 123709958095064) (lf 891790796914212878) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 4899151881) (lf 1134986279256612880) (lf 4899151881) (lf 4899151881)) (node (lf 3020251149) (lf 98967589650476) (lf 3020251149) (lf 3020251149)) (node (lf 119310502125765) (lf 882796796832153638) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 972859988790345750) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 105565330604086) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 1130537662727225452) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107241) (lf 135256305746036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879239) (lf 8855220860888101011472) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107974297) (lf 138553498501216) (lf 101717107974297) (lf 101717107974297)) (node (lf 119311441666201) (lf 1062924286098538504) (lf 119311441666201) (lf 119311441666201)) (node (lf 8389402689) (lf 8560262135479863541828) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 1335443) (lf 3178841) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 9298023790048298139676) (lf 1351717) (lf 1351717)) (node (lf 46734143692805) (lf 1130494776001740822) (lf 46734143692805) (lf 46734143692805)) (node (lf 1925351) (lf 108861583835156) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 1080949679992627228) (lf 1006739467) (lf 1006739467)) (node (lf 1433647) (lf 1080958477025542188) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1130511270958104632) (lf 1663115) (lf 1663115)) (node (lf 139104396091627) (lf 130852890460196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 9731948684) (lf 14228676692) (lf 9731948684) (lf 9731948684)) (node (lf 134702591025317) (lf 109964048269376) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704738771093) (lf 8707538817509052563464) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664576181) (lf 8560172045895129923620) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13745439023113) (lf 109960827043856) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548443) (lf 747682759421771784) (lf 1548443) (lf 1548443)) (node (lf 2056413) (lf 9395896332) (lf 2056413) (lf 2056413)) (node (lf 3195157) (lf 1108004263508508752) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3228009) (lf 11074117765) (lf 11074117765)) (node (lf 1035923583015338118) (lf 783713201815928862) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821732469624815622) (lf 11007123492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7852564549) (lf 1098959680724140052) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743109) (lf 810742501865848876) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 954858784151945262) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523139599) (lf 1044942876092203076) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 130854232637496) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 16913031292) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424633159703) (lf 13422411848) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038939215151126) (lf 7305649318299359805448) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 135805189939383) (lf 1044926379995037734) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 101715094462601) (lf 1080943083862753296) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 1130534357481406472) (lf 4094074925) (lf 4094074925)) (node (lf 8389369941) (lf 7969669057857863204878) (lf 8389369941) (lf 8389369941)) (lf 3522847))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 3825508361) (lf 10603839518) (lf 3825508361) (lf 3825508361)) (node (lf 57729796874311) (lf 15973179502) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 7305649325995941199894) (lf 7047274535) (lf 7047274535))) (node (node (lf 43433863667727) (lf 900818886352986164) (lf 43433863667727) (lf 43433863667727)) (node (lf 4362444817) (lf 819754093462863924) (lf 4362444817) (lf 4362444817)) (node (lf 53331750363153) (lf 138004279394384) (lf 53331750363153) (lf 53331750363153)) (node (lf 62129856946257) (lf 135253218738246) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230220957683957892) (lf 7822122127965194256400) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 131949851967566) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 828737103596027912) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104664527037) (lf 1044936275599687736) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269899) (lf 95667712540696) (lf 1269899) (lf 1269899)) (node (lf 4362592303) (lf 16845488142) (lf 4362592303) (lf 4362592303)) (node (lf 8523620447) (lf 7231862345302922264590) (lf 8523620447) (lf 8523620447)) (lf 3350935)))) (node (node (node (node (lf 1106053) (lf 3211601) (lf 1106053) (lf 1106053)) (node (lf 105014031999119) (lf 10201579544) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953567420) (lf 747682760227078164) (lf 12953567420) (lf 12953567420)) (node (lf 15101313240) (lf 972855590743834638) (lf 15101313240) (lf 15101313240))) (node (node (lf 110511187370119) (lf 810731500307120152) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315234829) (lf 9298023798844391161900) (lf 7315234829) (lf 7315234829)) (node (lf 119310502125705) (lf 91269867634726) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033582820) (lf 8781695096670051434518) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1140973577) (lf 109959619084355) (lf 1140973577) (lf 1140973577)) (node (lf 93089501971846011145191444) (lf 963870381587415094) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610133) (lf 78074452492296) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175169768) (lf 8560036937906308562980) (lf 16175169768) (lf 16175169768))) (node (node (lf 118209782145171) (lf 7822230214356251344912) (lf 118209782145171) (lf 118209782145171)) (node (lf 105565532897460) (lf 16107159664) (lf 105565532897460) (lf 105565532897460)) (node (lf 123709622395033) (lf 8707836055084459556872) (lf 123709622395033) (lf 123709622395033)) (node (lf 3318163) (lf 1044943972181082182) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 1409359877) (lf 1409359877)) (node (lf 810742502000967812) (lf 8265096193911231774748) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1130512368188047382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 129752305074196) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 1134992876326379548) (lf 13624270987) (lf 13624270987)) (node (lf 7449468967) (lf 98967723868206) (lf 7449468967) (lf 7449468967)) (node (lf 15906611397) (lf 138001057972280) (lf 15906611397) (lf 15906611397)) (node (lf 15906726061) (lf 107763280150566) (lf 15906726061) (lf 15906726061))) (node (node (lf 10134659219) (lf 14362894422) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460757) (lf 8855392024062220468288) (lf 134702859460757) (lf 134702859460757)) (node (lf 9003002018649834406036) (lf 101164197019656) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 8707755005684329529380) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 48932092846103) (lf 9664315408) (lf 48932092846103) (lf 48932092846103)) (node (lf 1564827) (lf 882790748243132424) (lf 1564827) (lf 1564827)) (node (lf 2056415) (lf 135249326424076) (lf 2056415) (lf 2056415)) (node (lf 3408153) (lf 1071986461069115472) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 3825524773) (lf 98966650126366) (lf 3825524773) (lf 3825524773)) (node (lf 127007083520135) (lf 16845684774) (lf 127007083520135) (lf 127007083520135)) (node (lf 15638241477) (lf 91269531746326) (lf 15638241477) (lf 15638241477))) (node (node (lf 11611021453) (lf 13087637548) (lf 11611021453) (lf 11611021453)) (node (lf 4362461229) (lf 11677581358) (lf 4362461229) (lf 4362461229)) (node (lf 43435743043599) (lf 972886381565771846) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438094895) (lf 118760409858116) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 117110136283283) (lf 138546921832515) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441649815) (lf 9002749773083725561864) (lf 119311441649815) (lf 119311441649815)) (node (lf 1112522164304265398) (lf 9003056034351061729318) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 119307280490633) (lf 7084252369413516525592) (lf 119307280490633) (lf 119307280490633)) (node (lf 8389107741) (lf 10403020812) (lf 8389107741) (lf 8389107741)) (node (lf 1843421) (lf 91268994875406) (lf 1843421) (lf 1843421)) (lf 3424553))) (node (node (node (lf 10134610055) (lf 3539325) (lf 10134610055) (lf 10134610055)) (node (lf 860217) (lf 8855401012569777553438) (lf 860217) (lf 860217)) (node (lf 57729259986953) (lf 747687708499165220) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 7305658333195195957270) (lf 16040927463) (lf 16040927463))) (node (node (lf 96216999387275) (lf 13087703092) (lf 96216999387275) (lf 96216999387275)) (node (lf 925761) (lf 900818886755680308) (lf 925761) (lf 925761)) (node (lf 12396716473473078771728) (lf 138005219033168) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211025) (lf 15972810832) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650343447) (lf 86871082516496) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653868811560468630) (lf 117661971955796) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106505241) (lf 9076626821371245559816) (lf 48934106505241) (lf 48934106505241)) (node (lf 1139548160517701820) (lf 1107986671322398776) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10478164998020038606868) (lf 98966247473176) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309023) (lf 1130504671069667342) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 9076536752677232869390) (lf 6376054815) (lf 6376054815)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 999903581552459918) (lf 7084360458003596869660) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 581699) (lf 85222083919892) (lf 581699) (lf 581699)) (node (lf 942181) (lf 9003074035555431710734) (lf 942181) (lf 942181))) (node (node (lf 110511187435657) (lf 10201096216) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 11543363628) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595131529) (lf 1044926383417786406) (lf 128106595131529) (lf 128106595131529)) (node (lf 131957033566408) (lf 91270471270436) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 44531361882121) (lf 131948912164931) (lf 44531361882121) (lf 44531361882121)) (node (lf 101716973740197) (lf 8855401025763917086774) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400632852) (lf 8559928836122088685576) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 9076545771971115532324) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 100065222246416) (lf 118209782145159) (lf 118209782145159)) (node (lf 105565532881048) (lf 698136016694919176) (lf 105565532881048) (lf 105565532881048)) (node (lf 1008925627771322520) (lf 9076842994153359736840) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3211529) (lf 8560262136579375169606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113556504708) (lf 117658213859356) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369674949) (lf 972859991139221526) (lf 15369674949) (lf 15369674949)) (node (lf 1990819) (lf 6789140490831622602772) (lf 1990819) (lf 1990819))) (node (node (lf 9887652990688889487364) (lf 900806791725080606) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 100067235512366) (lf 96218744414351) (lf 96218744414351)) (node (lf 129757137682628) (lf 1130533261190987832) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 129753513033766) (lf 16980517101) (lf 16980517101))) (node (node (lf 1220629) (lf 15033720928) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 117660629778496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 118756383326216) (lf 1761367) (lf 1761367)) (node (lf 1135041812513849524) (lf 8707908128071660404772) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10330428896601853558792) (lf 954842294296150032) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056371) (lf 85221278613512) (lf 2056371) (lf 2056371)) (node (lf 1728667) (lf 8707754992490189996044) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 9076843038133824847960) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 319497) (lf 9297978755151535980574) (lf 319497) (lf 319497)) (node (lf 8486466154191170060422) (lf 13288824902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676901) (lf 118757322850326) (lf 15906676901) (lf 15906676901))) (node (node (lf 11611119757) (lf 963865983540813870) (lf 11611119757) (lf 11611119757)) (node (lf 385041) (lf 8855401021365870575662) (lf 385041) (lf 385041)) (node (lf 100948774286038799349235726) (lf 1130533262130511942) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 134153572876356) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 99516071190661) (lf 6420151563962208682000) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802505339063) (lf 1080980466318344270) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798002144061571270) (lf 7969741112153366380552) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1040507) (lf 882806687403638840) (lf 1040507) (lf 1040507))) (node (node (lf 972861642219094152) (lf 6420178589958019465240) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980123837) (lf 891797947766325260) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 9530114062) (lf 16980353237) (lf 16980353237)) (lf 3326259))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (node (lf 1400875) (lf 1080950780444147742) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 891802896575283236) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 828744800177422358) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 12214362166) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031301390908245950482) (lf 116560312827956) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 5839167571) (lf 1130534362850115672) (lf 5839167571) (lf 5839167571)) (node (lf 7584194665) (lf 129756868477016) (lf 7584194665) (lf 7584194665))) (node (node (lf 84023517546404981246148614) (lf 8855211853688846254096) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 31339772813337) (lf 14228111444) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287234073) (lf 8707745983091911983112) (lf 53332287234073) (lf 53332287234073)) (node (lf 8523849841) (lf 8707908139066776682552) (lf 8523849841) (lf 8523849841))) (node (node (lf 846763051944411276) (lf 105563317338136) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341855) (lf 85221681266702) (lf 8523341855) (lf 8523341855)) (node (lf 15101321431) (lf 8560036925811680657422) (lf 15101321431) (lf 15101321431)) (lf 3162439)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 100066027552796) (lf 1351843) (lf 1351843)) (node (lf 1630403) (lf 10403102742) (lf 1630403) (lf 1630403)) (node (lf 1925349) (lf 6051207677487115059220) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 900805692213452828) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062952877763674276) (lf 117659287601196) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044945627757707400) (lf 1130534359494672422) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943819) (lf 11006509092) (lf 16040943819) (lf 16040943819))) (node (node (lf 79724190736521) (lf 138546787237955) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702322573461) (lf 1008906380545622070) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530437) (lf 9002677715489687502856) (lf 119311307530437) (lf 119311307530437)) (node (lf 68727329169461) (lf 8707691955289546227748) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026202252887867526) (lf 105562780467216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 94905178124558540946620442) (lf 10402988040) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 104576584825608356753915930) (lf 82472767504396) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3211535) (lf 9003074066341757288518) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3195235) (lf 10000343173) (lf 10000343173)) (node (lf 127005875364007) (lf 10470015004) (lf 127005875364007) (lf 127005875364007)) (node (lf 47834058006599) (lf 1130534358420930582) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852597349) (lf 9002749779680795328532) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293049483) (lf 10940039198) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970471896088716) (lf 107762542051396) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139104127590573) (lf 107764488110136) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 46732801155093) (lf 16107044931) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 9298239982621621616704) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 134149546344456) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260759) (lf 7305739406784581795878) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10330573028832560971784) (lf 9298167898639304491024) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9224227824150015983770) (lf 1044920334828765192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810525) (lf 6051207674188580175886) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 9076897090125446414440) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3277175) (lf 4764852231) (lf 4764852231)) (node (lf 7046750217) (lf 900806792127774750) (lf 7046750217) (lf 7046750217)) (node (lf 48933166964805) (lf 14496784472) (lf 48933166964805) (lf 48933166964805)) (node (lf 9003074085041038983332) (lf 135249997512726) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789811215) (lf 13087653934) (lf 43432789811215) (lf 43432789811215)) (node (lf 7583686673) (lf 131953073193006) (lf 7583686673) (lf 7583686673)) (node (lf 62128917192783) (lf 1107994370387132486) (lf 62128917192783) (lf 62128917192783)) (node (lf 131957436268718) (lf 127556637229126) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 6641530511650192507012) (lf 7822104113566684741648) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 100617327796375) (lf 117656200593486) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798002144061472918) (lf 9002758780282980319240) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2072701) (lf 7969885253729721565240) (lf 2072701) (lf 2072701))) (node (node (lf 253979) (lf 7084324427007554584600) (lf 253979) (lf 253979)) (node (lf 12684992669) (lf 1130538755796418572) (lf 12684992669) (lf 12684992669)) (node (lf 16980353181) (lf 130851414065166) (lf 16980353181) (lf 16980353181)) (lf 3359035))) (node (node (node (lf 1677795335) (lf 1080953530431176720) (lf 1677795335) (lf 1677795335)) (node (lf 15772000427) (lf 783720898397323308) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 1130531060825522212) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 9076680872263355498518) (lf 16577781927) (lf 16577781927))) (node (node (lf 783705509597364358) (lf 12885450816) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388627) (lf 131953475846196) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 1099005862830047336) (lf 14295916691) (lf 14295916691)) (node (lf 7584161873) (lf 135255500439656) (lf 7584161873) (lf 7584161873))) (node (node (lf 87421443301511) (lf 783705505234534416) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953542169) (lf 1080981566769725526) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311441764553) (lf 8560181037701221892104) (lf 119311441764553) (lf 119311441764553)) (node (lf 8523751489) (lf 972885277557784644) (lf 8523751489) (lf 8523751489))) (node (node (lf 8117414155484147122316) (lf 83571340066840) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 1044920335231418382) (lf 12819292335) (lf 12819292335)) (node (lf 1843297) (lf 7969822180245194080270) (lf 1843297) (lf 1843297)) (lf 3293511))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 155655) (lf 155655)) (node (lf 10551960982613777399830) (lf 123155503644696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 532537) (lf 698140415546802196) (lf 532537) (lf 532537)) (node (lf 123709958095064) (lf 7969885230639977381902) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 79791760533807327459983364) (lf 79173293465616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7315234859) (lf 8265006130714777223212) (lf 7315234859) (lf 7315234859)) (node (lf 128106595147973) (lf 1130511269750145062) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 1107967979624726550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9346855575561) (lf 13423370312) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864357) (lf 900819986267308086) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 1130538762373087342) (lf 1744981) (lf 1744981)) (node (lf 132507124990184) (lf 6789149506826970382372) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118209782161559) (lf 95667175669776) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288719513) (lf 15033417824) (lf 106115288719513) (lf 106115288719513)) (node (lf 123709622493385) (lf 1071931485487497224) (lf 123709622493385) (lf 123709622493385)) (node (lf 7584096321) (lf 8707908145663846449220) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1597587) (lf 3211609) (lf 1597587) (lf 1597587)) (node (lf 3557138469) (lf 109961632350236) (lf 3557138469) (lf 3557138469)) (node (lf 11953940565910847266882) (lf 1130504671606538262) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1990887) (lf 9932767252) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 10469531676) (lf 5033287691) (lf 5033287691)) (node (lf 3154468903) (lf 138550008840236) (lf 3154468903) (lf 3154468903)) (node (lf 15906463941) (lf 891813891691561016) (lf 15906463941) (lf 15906463941)) (node (lf 16175177963) (lf 134151425392676) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731948680) (lf 1135023667417153620) (lf 9731948680) (lf 9731948680)) (node (lf 134702591025301) (lf 1080969471202017344) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704470204565) (lf 9076473698983914684424) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 9002893903664964468772) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945346069) (lf 954842291477528592) (lf 48929945346069) (lf 48929945346069)) (node (lf 2056381) (lf 1130494775062216712) (lf 2056381) (lf 2056381)) (node (lf 1810587) (lf 127552744914956) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 1062977062656868432) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3309929) (lf 13221601413) (lf 13221601413)) (node (lf 1035927981061849222) (lf 8855220868584682405918) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 11006861348) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 9002983966861419020308) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940485) (lf 963877534184423468) (lf 9731940485) (lf 9731940485)) (node (lf 1071961176664227982) (lf 963865983540903982) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806791) (lf 1130531062973005892) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574799) (lf 135252279214136) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 99516071190675) (lf 1335422) (lf 99516071190675) (lf 99516071190675)) (node (lf 93694038668630720082395158) (lf 7896161336625625464904) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038389123694614) (lf 8560027915313891016712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 135805928259798) (lf 1071947978161913894) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 119307280507017) (lf 138548129792016) (lf 119307280507017) (lf 119307280507017)) (node (lf 4094074909) (lf 1130537656016338952) (lf 4094074909) (lf 4094074909)) (node (lf 6241820701) (lf 8559964868217642598414) (lf 6241820701) (lf 6241820701)) (lf 3162407))) (node (node (node (lf 10134560903) (lf 3391869) (lf 10134560903) (lf 10134560903)) (node (lf 7046897701) (lf 1134993975838097438) (lf 7046897701) (lf 7046897701)) (node (lf 44535120453641) (lf 16846274670) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 8781388851895389683734) (lf 7449927751) (lf 7449927751))) (node (node (lf 81605370723237347941498886) (lf 1080962877555081268) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7583834157) (lf 100067638165556) (lf 7583834157) (lf 7583834157)) (node (lf 62127843385361) (lf 130852286480464) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584211053) (lf 14496235600) (lf 7584211053) (lf 7584211053))) (node (node (lf 7822230220957885309060) (lf 6715326490739862650896) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651925142) (lf 16912449614) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106603545) (lf 8560117987306438590472) (lf 48934106603545) (lf 48934106603545)) (node (lf 1139548161054703836) (lf 1062950674377605176) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 783709906502271000) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (node (lf 6510338079) (lf 7305649321597894688782) (lf 6510338079) (lf 6510338079)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3244369) (lf 1138821) (lf 1138821)) (node (lf 855771350710796430) (lf 86871887822876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567416) (lf 1130494775867523092) (lf 12953567416) (lf 12953567416)) (node (lf 15101296856) (lf 1044913185855504398) (lf 15101296856) (lf 15101296856))) (node (node (lf 84122371432581) (lf 819738699561877528) (lf 84122371432581) (lf 84122371432581)) (node (lf 90673421238057828838834188) (lf 864785694911365164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595147913) (lf 137999850012710) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 9076843001849941131286) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 44531361898505) (lf 117653516173379) (lf 44531361898505) (lf 44531361898505)) (node (lf 93091568025198314593337380) (lf 1080963973643878454) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327135043605) (lf 6051171642093026263048) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986913395) (lf 8707610890496253411364) (lf 7986913395) (lf 7986913395))) (node (node (lf 100615985488007) (lf 98965710602256) (lf 100615985488007) (lf 100615985488007)) (node (lf 864792845495992472) (lf 16912466044) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627905638552) (lf 8707908112678497615880) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3449251) (lf 1062958370958999622) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 2483101701) (lf 2483101701)) (node (lf 1026919682631049378) (lf 8855392004271011168284) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14295834821) (lf 85222218137622) (lf 14295834821) (lf 14295834821)) (node (lf 1925315) (lf 130851816718356) (lf 1925315) (lf 1925315))) (node (node (lf 7453250302387237781643) (lf 85770363232284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468943) (lf 7084369475098456277038) (lf 7449468943) (lf 7449468943)) (node (lf 14832672909) (lf 1130522266074546232) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091621) (lf 11140726822) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12013707411) (lf 1135024762163740739) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 116561118134336) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 107761266884616) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 8781541981979301953572) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 31337759285257) (lf 1134986279256702992) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056383) (lf 1130511267736879112) (lf 2056383) (lf 2056383)) (node (lf 1826971) (lf 7305649320498383061004) (lf 1826971) (lf 1826971)) (node (lf 3424537) (lf 1099008059235991632) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3285391) (lf 1105927) (lf 1105927)) (node (lf 2617548809) (lf 7084369466302363254814) (lf 2617548809) (lf 2617548809)) (node (lf 1035945575462789314) (lf 12349300792) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638241445) (lf 101165136543766) (lf 15638241445) (lf 15638241445))) (node (node (lf 95118293049477) (lf 1135001672419401772) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154485265) (lf 1135002771931119662) (lf 3154485265) (lf 3154485265)) (node (lf 61028197556239) (lf 1130522267014070342) (lf 61028197556239) (lf 61028197556239)) (node (lf 110620845065368920025317422) (lf 127556503011396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 138551552360572) (lf 86321931657349) (lf 86321931657349)) (node (lf 135802102669491) (lf 131954818023496) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804250415255) (lf 9076536749378697986056) (lf 135804250415255) (lf 135804250415255)) (node (lf 135805122822326) (lf 9076843010646034153510) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 119309428007061) (lf 8264843990133075312664) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 738675560435449868) (lf 12953559221) (lf 12953559221)) (node (lf 16980386013) (lf 101164599672846) (lf 16980386013) (lf 16980386013)) (lf 3457325))) (node (node (node (lf 11208351879) (lf 3359103) (lf 11208351879) (lf 11208351879)) (node (lf 860169) (lf 117658348077086) (lf 860169) (lf 860169)) (node (lf 48933703852101) (lf 1130494776941264932) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 747680006884605974) (lf 16577798375) (lf 16577798375))) (node (node (lf 87420906365063) (lf 1135006073083625524) (lf 87420906365063) (lf 87420906365063)) (node (lf 925713) (lf 109963242962996) (lf 925713) (lf 925713)) (node (lf 101553901350691461298454544) (lf 1044953871208480856) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925807) (lf 16375513168) (lf 925807) (lf 925807))) (node (node (lf 47830836387863) (lf 6420241635954756255760) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515577) (lf 123159530176596) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 882780299124572168) (lf 53332287332425) (lf 53332287332425)) (node (lf 9335178535360133824700) (lf 8560262128882793775160) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10478164998020038606860) (lf 100065759117336) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341879) (lf 882790748645785614) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 7305658328797149446158) (lf 8523604047) (lf 8523604047)) (lf 3260741)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 8191210140077751713934) (lf 8264952078723155656732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 614467) (lf 1044920335634071572) (lf 614467) (lf 614467)) (node (lf 942183) (lf 9076870019049658892302) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 13087473688) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812884133) (lf 1135001672419491884) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107668906121) (lf 1130531060959739942) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449976939) (lf 101166076067876) (lf 7449976939) (lf 7449976939))) (node (node (lf 5435957261) (lf 1335374) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 117659958689846) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974708232082422267924) (lf 8707502788712033533960) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577880243) (lf 7231952429390097743908) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 864770298527350800) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516147) (lf 1130481580922486792) (lf 516147) (lf 516147)) (node (lf 761939) (lf 8781713103371979554824) (lf 761939) (lf 761939)) (node (lf 3326217) (lf 9076770970644182138950) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 4630683653) (lf 4630683653)) (node (lf 3691372583) (lf 123155772080156) (lf 3691372583) (lf 3691372583)) (node (lf 14295801989) (lf 1044920335768289302) (lf 14295801989) (lf 14295801989)) (node (lf 1597603) (lf 7305649324896429572116) (lf 1597603) (lf 1597603))) (node (node (lf 86321394720907) (lf 963857187447791646) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 864786791201767470) (lf 131403384971431) (lf 131403384971431)) (node (lf 120959836651660) (lf 1130534360702631992) (lf 120959836651660) (lf 120959836651660)) (node (lf 139104396091565) (lf 130853024677926) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 29139004497941) (lf 15033172035) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002839869819446395028) (lf 963875881829974080) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106587159) (lf 127552476479496) (lf 48934106587159) (lf 48934106587159)) (node (lf 1103514964915290292) (lf 8781695104366632828964) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10330573011789929414664) (lf 8265105194513416765456) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1400987) (lf 137997836746760) (lf 1400987) (lf 1400987)) (node (lf 2056395) (lf 81373390077966) (lf 2056395) (lf 2056395)) (node (lf 3473693) (lf 8781713156148537688168) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3195253) (lf 4764803079) (lf 4764803079)) (node (lf 860199) (lf 8855301933377975222302) (lf 860199) (lf 860199)) (node (lf 1035945575395639430) (lf 16845946950) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547845) (lf 127553416003606) (lf 16443547845) (lf 16443547845))) (node (node (lf 6346382602072256233604) (lf 1008901984982138926) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 925743) (lf 117659421818926) (lf 925743) (lf 925743)) (node (lf 53331750412361) (lf 1071965573368102982) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957436268774) (lf 135253084520516) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 117108257235077) (lf 6641512492847125954576) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 14227767374) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 8560036922513145774088) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072827) (lf 8707746009480191049784) (lf 2072827) (lf 2072827))) (node (node (lf 972878684850667656) (lf 711652309242986520) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 85221547048972) (lf 12685058221) (lf 12685058221)) (node (lf 14832803997) (lf 118756785979406) (lf 14832803997) (lf 14832803997)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 711647910458277904) (lf 13356032135) (lf 13356032135)) (node (lf 3154485291) (lf 138549069316126) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 1130512369127571492) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 7969822184643240591382) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911367) (lf 13087719478) (lf 96217938911367) (lf 96217938911367)) (node (lf 12282405043) (lf 9298113875234985246772) (lf 12282405043) (lf 12282405043)) (node (lf 7718215763) (lf 1130533264412213352) (lf 7718215763) (lf 7718215763)) (node (lf 7584194641) (lf 135254426697816) (lf 7584194641) (lf 7584194641))) (node (node (lf 87421443301523) (lf 94567664025616) (lf 87421443301523) (lf 87421443301523)) (node (lf 4362543159) (lf 123159664394326) (lf 4362543159) (lf 4362543159)) (node (lf 12691760790363645214744) (lf 9076680864566774104072) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523849825) (lf 8781695115361749106744) (lf 8523849825) (lf 8523849825))) (node (node (lf 990878240020267148) (lf 900803493592891416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575607) (lf 137998239399950) (lf 12953575607) (lf 12953575607)) (node (lf 15101321375) (lf 8781397854696597929998) (lf 15101321375) (lf 15101321375)) (lf 3211591)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 7822284264148849655836) (lf 1368227) (lf 1368227)) (node (lf 1663171) (lf 16845553686) (lf 1663171) (lf 1663171)) (node (lf 1990885) (lf 90169885884436) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609030) (lf 85767142006812) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062944631225090188) (lf 123156845821996) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1044953874296258696) (lf 1130537658029604902) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1941613) (lf 118758262374436) (lf 1941613) (lf 1941613))) (node (node (lf 79724123619464) (lf 8456355907) (lf 79724123619464) (lf 79724123619464)) (node (lf 103916265447589) (lf 131953610063926) (lf 103916265447589) (lf 103916265447589)) (node (lf 134704470319301) (lf 82472499068936) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724936101522781798452) (lf 8781478931584518651940) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026205551489900678) (lf 864770301748576272) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1564861) (lf 16845438984) (lf 1564861) (lf 1564861)) (node (lf 1827037) (lf 90169349013516) (lf 1827037) (lf 1827037)) (node (lf 3244303) (lf 9076870049835984470086) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 11074084997) (lf 11074084997)) (node (lf 127005338427527) (lf 8855211861385427648542) (lf 127005338427527) (lf 127005338427527)) (node (lf 98531217821735768226848834) (lf 1098963531296833558) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 828743700665794580) (lf 7047258181) (lf 7047258181))) (node (node (lf 10537246859) (lf 10603749406) (lf 10537246859) (lf 10537246859)) (node (lf 855780147877691534) (lf 864786794422992942) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 129757137633420) (lf 138001863278660) (lf 129757137633420) (lf 129757137633420)) (node (lf 15906676909) (lf 108863999754296) (lf 15906676909) (lf 15906676909))) (node (node (lf 46732801187861) (lf 16107724912) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 138551351017536) (lf 31339772698647) (lf 31339772698647)) (node (lf 65426780905495) (lf 135249057988616) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 8560118003799113007142) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122774184073) (lf 1008885489824694288) (lf 84122774184073) (lf 84122774184073)) (node (lf 1548349) (lf 1130531058946473992) (lf 1548349) (lf 1548349)) (node (lf 6510321749) (lf 6789077437138304417806) (lf 6510321749) (lf 6510321749)) (lf 3440927))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 466981) (lf 8855337962174994251806) (lf 466981) (lf 466981)) (node (lf 57729259987013) (lf 15570526312) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 6125057705276382412822) (lf 1892455) (lf 1892455))) (node (node (lf 43433863553039) (lf 1135002774548742190) (lf 43433863553039) (lf 43433863553039)) (node (lf 532525) (lf 1080959576537169966) (lf 532525) (lf 532525)) (node (lf 53331750412305) (lf 1130538759688732742) (lf 53331750412305) (lf 53331750412305)) (node (lf 131957436235950) (lf 129755660517446) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7822122132367603810436) (lf 7895891089861657165840) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 105015642742935) (lf 15033172046) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798001593970114710) (lf 9076545756577952743432) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566573) (lf 8560181064089500958776) (lf 8389566573) (lf 8389566573))) (node (node (lf 1286299) (lf 94568200896536) (lf 1286299) (lf 1286299)) (node (lf 16980091053) (lf 698140415144149006) (lf 16980091053) (lf 16980091053)) (node (lf 1826911) (lf 134149948997646) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 1677860873) (lf 1080943082922860560) (lf 1677860873) (lf 1677860873)) (node (lf 11745452171) (lf 8264925065921484406828) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 1071946881670430756) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 891795194960723990) (lf 15503777959) (lf 15503777959))) (node (node (lf 783713206245908618) (lf 13087801408) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308953267) (lf 1080962875072053300) (lf 16308953267) (lf 16308953267)) (node (lf 16309215443) (lf 1130537662458789992) (lf 16309215443) (lf 16309215443)) (node (lf 925801) (lf 130857722298476) (lf 925801) (lf 925801))) (node (node (lf 100615985504407) (lf 7822203192758487072784) (lf 100615985504407) (lf 100615985504407)) (node (lf 3825639449) (lf 138552827412566) (lf 3825639449) (lf 3825639449)) (node (lf 119311441764505) (lf 9076689871766028861448) (lf 119311441764505) (lf 119311441764505)) (node (lf 8523620417) (lf 1044942872669454404) (lf 8523620417) (lf 8523620417))) (node (node (lf 1302559) (lf 7896161310237346398232) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 1130531059349127182) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018385) (lf 8781478919489890746382) (lf 53332690018385) (lf 53332690018385)) (lf 3342663))))))
set_option maxRecDepth 524288 in
private def p26523 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2132351c28d0c861a8a2a7c1c90a9d442e00f8102a2130734883c03d0139441629085908fbb21c43ee839ca20704ac0d381438a1600dc0a151018e221d1a412c66709a2110a3fac7f510c220942bb5051883a19c42478452a02b087c80a482b837e02723d5c21f20a114ce01e80968a5f14bc2d0853282eb04ac28581750aee1eac3f2882aa08319bc8204439883610e287fc44321fb039c3cf87f8a1f7175c0fb50f98cde1a3287bc3b1057d43d61d182bea1e719cc878c49521c91ea601b850b025610b40ba87e910c21ea22a7c54f06b6066a877c3270a4a1cda190c321062e0ef2351c6970d4543b6314862b005143ae25784a90b7520f6431883d0c3143a63658b8c8fe3087c123478d8f1a1fc2873c671090e4396326869090a31ff4367883510a1438e1ac8246a1c31c1433686daa1bf1c1481a50dd816204a286dc7050db543663d987bca1af19cc82950d5882a19a429c8444a1a7003400e86570a4210e2868c52302bd433e3f587f6a19b003400c90cb8a4a0c9c0b150c98b5612d2863c62d0dc141ce20986450a1210b22aec41d091241ca2adc55b0b521572819c07720654316285842ca187195c29090748dbf106c36f50c18cd214fc22250bf838e42f6033809c86d719ec035845486d30da41d4836aa177192c348479f90b61e7a85cc011001a065a85bc00d0331113e20e844ea16b125c04f433b80e2114a19bc33b07420cda859c5cb216317d4303501580ee40520cfc54b089d066e0cf801903350dee1bd90aaa15f42bc8588ea104ca3b0a858c26904e23a5a857cd371a5a099c69450ad843a011411650ab93da0e0457550a9825a057239cc5cb0b0e181a39ac7390c3e1cd27e8c01f017e3f42853c5cf0c151f3e42a87cea14b196c11a50a38152035a850c7110cae1cca124c3ff0802092284fc3fd06c5427609681988db3186c30e86d8a137194c7ff474f825a058a07cc0a901f11d2e3a586270e9d42661748a9e9fbb07847ee85ba8c1f0fe4814460d8c1e167c306487390e61f6e42f87da83f7077c0fd50978bee181a84ac4fb0e31215e4318856a12702a407d427b844209ec014509187f21022847c01b0c7142363358443882a110a845c41500c61112844c2f70779421e025815ea10b087c33c86388a9304c42a485048d1712543455083824a027a840c67900d2091283fd06f101541f63fa88610f2541ee00c801f01f541e623f8465176541de13c82be902b217c40a50758836124c839c04108711c5631c87590e2a16ea838c66d0d1910ae209842a887f105421f506f90c21fd2836d06d1d66092c750506d84c6095c74a506b8b4e16e425b409980ce02624afc95f12b205cc4a950698cda1a2a832c75920c9419e209863f08e210aa832c7130b75418e831811702123752831cd9b02223692830c72d0ed5417e096815e9f9f0ffc7e7505d8ba610bc25b505b83ba0fb40b68206a0b307741f880e50411415e39487230c71084e0f082128a8b151482ac78f0f7d1db65c184118eea2e1a0b3c5d90ed905860b0801102cd103e10e803f0cb20c9411940a188220e7c207409f8142003404f445780ea115a3d7c85f0f5d115e20e85530cf6115a829c21f06ae091a828c673048d413e325868ca09b0bfc1de504b8ba612ea824c2f706c9411e00f8198a08b106c10e804d00512166243903e8f4b09e414d4007800e00043d2484b90c2212a3c6c78d10b130066018c010b75410e41a87f08f4b050c3d28576a0831c443a6503f8ce240f2097c12f077902be0f280ae9053213c4144865815a03ea3ddc8650f75114620e8450a07b1074229503b8cee19fc1605033883a40ca551c77b0eee2a8a81cc3a3058920de41b87baa06f13543c887c0a06b1a6436b50338cfe114a818c67d048d40be10f8248a05b04b40cb4fc38ba23f0a815c3dd03f120de438883682af05240ab8028a05309e416241f98bae07e2813c5d30a55409633d9023883a115a810c41d0cfe115a809c1df2025407e1e9840ca03b1fb43cdc85b0f35406e1ea840ca023077c808480590e220123d3c84f0f4d40362e684b68f4b40343d250198b9e0f6c80bc7570ed91fae43187eaa02b19fc123481b90e2206a404c7b310711e463c8880890cb21c4432478f8f1e207a801c1df2005404e2ed901187a607ea807c3d11fcd403643188269f8b176c7e2500b8fae217c3da50098302075a801c5dd2005401e3f58863108540160f081e501f5400e1f081faa0033fdc7ffc6990d8521ae3eb885f10d53ff633a86d69ff709e416046958c361d22349c6930c361a527fcc6270c5a1b5a7fbc61b0c3a1b5a7fac6750e913fce1e884089fe30e247e44fef86da3fb61d882c89fd703440fd4fe98442088c1de4fe784f20a827f2c3a305813f8e3ab83df0d821dba7f0c0650136003c07d4fdf80da03ea3d9c8690f65085607b82149fbb04c41094fdb89ea15127ecc2f71faf09e41eb83bc9fab076c2e481ec9fa70f640a88fc09fa307ec0fb83d902c53f3e0f0817f04251f1e325868a8dbf195c21c46dd90c21f1a080c6dd0c4a1b7a07fc0ff002e04023e8c8550fa13f3609680289f97078410a486790d2219a43ac06501f520ee43887ba8f8721d441d87c290df21c44374fc9879e10227e3c3d705393f160ef80d51f870f740fd41f983be054c0fc4fc183be07e27dfc4a30969) (q (ReplayFast.packedGroup 6 0x173425a405f80be01a418487a0829b05340994447806a419a02fcdcb09da0c2442d805f1c963a74264844713ed10b6322842c89db41b48348e9a888f2d0c0b8816f160e453452e405f86123a74368805f1bc601a44278e5f1bc9017e42d86d11b7a41841848e9d00be37a48348de71bca19ac326809f020a2bb42c9869321e237b42fe86e30cda14fc430844720fe13b26f4cde9225e01ac72fc04101391b4618486d100d21e8604e803b21051b761cf836c8da30c2404f81051fd64204830885b1d3a164c2fe90c10da23a5404f81251d3a04148a590f1096219b475187a11d491b4602e84c90d261b8c7318e5f0c9a43c43358aed0cda39ac73384ed0562202c36e906f109608e4223873f0da143068408e9a9cd316ac3054aed8cde1a42572c66d0d210c266e58e6903a207348408ae51d3a456474d84c9218219cc85d83371c3e3a9c57683091d2d43068608e96a2b33a6c02e8e9d09923a8433181110e0244fa8abc3d31f8145561fd820e9cd3372c8408ae510b639a474e514d87fe083a8a2d1451d352b9674e914d15ca372a8a9cac702e62ac28a8c06901353ca633791009c3b264c0b989b695cb3a748408ae5039a3ca2572d08110b63a7483081d121860cdc7f590f31c3a3a6c70f8e971d2a3a9c264833f06122b941b4866f21e1387619b8e651c3a13245785061a102418242fc85f1e36095c783514f8bb607da8a6d08122973a6c22d8e989cc7399422d8e62a29316c425b51478b56181a734ce4b1d363a7c264853b1685398640787ec9c3b387473083091cd1451674f853b1c95431629386dea10301ac228506980d620fa830cf291d393fae74e906900d63faa7f7c4a5015d31de63a8c770b7526861fe8fee90b7431401d885b2105184621586110885216e42d806720c220fc86289a11d39216e0339061107e431402080111d3a216c0e38199033a0ffc8408fca9e133c241298f189bcb379c22d8de4a0c3418403390c5002206740cc83ff008200ec7e5859f228316ac25b4f239e463c6289ecf2b04ae3c22830d13d1d3a431402090611343023c8a089a11b96450e2648e9aa28304446e5506180ce418289ec06708a141862288f21a0c23cac2388f20a18b019c862913d013944fe22187f9101e13aa89ec1c51d2d41a68348e9ca277198c2214de99bd211946f3512f9bd211c46f250cb8cc61c04221907f09dd3cde38086f11e6d431685f8e9d00ce114474f8dcb1e523a6c2648b430a723aa41b090c184a63a52834c4511fd54186232845b1e493fe619685289fd73a842328e9a9e533a7c2318e9a9e4709b47954deb816e00a2438cff720d121a67fc911a90c717dc7e548618992131c6f5485f84da094c786485d8cf2091242dc85b1e52116c791485b88de118c7904855867a066a427c67f08a920fe33884548f53069c3d44175834e05d241ac073225d1e8602d87a09067073c86546a38dce1a8a418c41521810dee201837a905f1d5c83041ed83b607b2101c1dd040508260ee82088fcf176c7f547638ea61d8a0f7c1db03dd07c60ed81f083d3076c0f441eb83b607aa213c413084d10a6209842884170774105420783ba081a102c1dd040908e610c8238888b10542224215880208523b9c7550ee5110620a8440888f105422347e588ea43123e2c7e70f891ee63f387b88f131f943c447978fca1e5a3c5c8350f151ff641a87fc9007215440147a390aa1e8a3ebc85f0fad1f3642f87cc8fbf21a43ef47d390d21f4a3f0c8710fc120b6427885c901f216c407479990c61e62005c8610015186641f86188b3b20c42ce47e3906616723f0c82d0b391f7e417859c873b1f841ce47d58fc60e723e9c7df07390bd63e982f48f131f5417a400b8f12002a3c5c78b001544e633580630992110a87dc1df21f544de33b844e904b017441250cd839e4332859c57b216544d60e890b48677107419d4249843e0922852c21d214942563ac90948a9310842a4508d80c642320b3c75702cd41662f89058a2670fe47f94fc383be3f0a099c1e302651c663ac8718848b087c1224243843e090a0fac1df03e907de0ef81f683fb077c0fe4235843a08d2119c21d046508be10e822e846308741184241843e09023b5c7570ed51da63ab87688ecf1d5c3b34455883a1152282c4210a0908b610e822c84230784108421783c2085a107c1e1041d1dbe3ab876e86c301cc1b050d780e6435a7f1c5d91fc544c61d883ab06c944be10f819b01e60902896c177005144ae0758028863b184c36742a3863a0ef214fc29f07460a8a894c4892079449e0359022a18b00dc862512580d6448e33b903c86d7123420e854b06d542062fb85929fb30ff47ec424780d2087c8408679056e0aec123512180d2438a3e5c7e50f95447e25284ba848f091c88ec34d0779446e33a8746a233010424990bea063025c00780fc86c3087c1b09030a22f0d641c95115843e0d6433e82429fa3176c7e850e3843e438a0cfc67b033d204e4348812a18b104c31f90c4a21f1054887511380ee4082216c413085944461ed83bca21f14ec222481f8b3a207c42f8830a20f01c481150e38cfa438a429c1cb220d21362e9852c88a719c420e806b08a51f262b78a028f430aac3358219082a1344887884d10a6216c3f287f90f921e84223823902e603a2887c4d10d2e1b9c367510d90b6) (ReplayFast.packedGroup 6 0x12628fbc5b10b5615628fac3cb016607ba52dc5e50bce296a8f9c45b08e6358a8f8c523096d47be1f0876aa3cb13d42b38514a39317748e44f358bba4792163cd491e6a097478742c3858e0eac16150fb82a643ea8f6c6b5096947ae27a87e0a3d344c41604fd38ba23f4a8f3c0cb200547961f08fc0a3c7032c0fb51e18b9e405a8efc501026547761e9882ca3b70f5441651d987aa405a3e1c5f307ea1cfc3e151d780de0902187c7d7061d475632a82309c2f1cfc70b51d387f23fc28e8c23b0721473e1e7917e8f8705cc3b987c30415473632a822e8fb31f4c3ec834690d721ac18751cb8196404a8e4c3e1202d471e1f081f8a38b17d430551c38476427a354c6b30d5218e28e0c08f025146b61ef91aca37f173430340b9818a02e28deca5d06d102e605c8028a3770bdc19a5199819a1b048cc51b98b5612ea8dbc653087146d62d884baa367033409451b18fb61efa8d7c5830c1946b62e79192a35719e412151a980de0b1241ec83d0fed469e27e8132a34b08ec07882be90331ee440c51a38536468632a8232a33f0f448bf519d89f2155a1a4c2370691466e2fa85830c1146668a384baa32f01bc014519580ca040a8c9c6b7202d464635c80cd05413f3e2fb8fcea31f0f548bf5179880245e28c6c67b089d462e2f88173087a40dc105510b8e7e2de270bc6cd01ca3a448858e16a31304dc0f65187867246161d8829ca30710241d5829ca303056c7e0517f87f210328bec3f9058945ee2e89156a2f303cc43151778ce6090a0dac7ad036945d632c822e8f5b1ecc3d64fc987ee0e0c7e4500ba0160c4a8b9c049045945c63c884d4a0231744808516f95ba03945b1516d8ba207ea8b5c07508a120b61fb882c9cdb014c02a80571cd945a60df909ca2cf256c4aa80e512a545963279163807e08c2834c48f20d136f609681c3008636f27e6c06d1f99444639b873105ee44425a1c06f1685442e036910b034145860389122885b143c2164a5d80de29728afc3d3081145765048a0b0eea28328adc045046144f632d913ca25f012489751598c9e41c28a6c00d0465452e32d804d1cd5414e039905286530124194822d07ba42a2197c0490cb20cbc1195145903a15028a1c3f71fe144fe316861d0e6d44f602684389d4b013475250c580964312897c64f22570c8c119512180ee2162887c6470855440e17b8366a1fb19c419d50df8c9a124434850cf8c9e1a42865c67109161a42860c6730d21209633f824480a30144412907da0fa021a14ac31f0529420e034809c8133071c04c5073892e00fc85f50678cb208ca830c2f707fa0d9a820c61b207940861eb8fe6a03b033425c500780ce071404e4feb807e01a47524f318c9e08c2791c4c921953c262d48606852b0a5411644458a76118c2224ea58ce6193c735c7f1048a08cc7ec82309ccf196c1194e638cb608c272fc85b0a761fd26f6c067038a025a6f4c03f0459379e035848f0135379603590509b97010424a809a9b7b14940b1415182a2367e1ec84bf8bb63f0225cc4b90b4612fa623c6b90e0d310e3318465227d2d0e15e8679205d2c1e096912b2139297615e885c8da318fc368844690b70184887400b8016372a416c38708111fee1fb840a8fab00d4308479f851e1f3c3ea461189d6203440587eb20de18423a0c05d104a0abc87e461385ee0cc22bcc67d04890d8617f9094835b0a0431c405f8c2613aa005c57900ba3a74264800b00be06b41b0912108b23a7c7548497092619a47508e99088618fc83788410e021a1230ad0cf10490d860d6805f1d2e3a7c24b826d1d4106b62bc8e9d0876002c034805f08b2158442d8423093219cc12287f1054a0cf41b081ad22421854754436182223a720d6c05f001615e421d8e9d0ac2216c21184991d2e01a433987f1067a091415285610876116430a8ea906c2451472589b9035a0254502461580ba132433490d50a721fdc3fc87fb0fd61e7c41680e70e82000c30a842a90b7216c02f8e99092a3a8242dc5791d3a1324422800b22423aa429c8b5a908b09b474b46138cc2202c407884b108a1b3c30986848f431cfc58845798af23a6a368d0070d0915e60058069204103a61fd840c8017372c74a8e9d022215e4005805f08b241b424b84951d323a7c02e91390ffe1f2c33582ab04720cf426487f90f3e03a407380030fee1fac8398e4b068a1e82074c6d101d1215632180a5006a0a3405a901d085515e602f857920d920a67fb90708da307fc42a8238825719b486f400b9d2a002c74e805f08b244e43fd882910b607440e281cb0256125474f84591d32392c29d86d11c3d04ae0e8843b025627da42dc2531d2d002e02f8e950016125c24681d11e45002e02f885b001615e62478e9a801727dc89e800b0af127de12b8f3090b7217c2478f088fcb176c8ab47a19d52410475346d18a16069c2bb45ff8c921a3229bc5cf0ecd04ae74e81c5228604aa0a0c63d0d0904ae2b0914516b5029e31d86f30d09016e19385288017017c0e281cb1d42016c10c81a30826116474e85370162392c6238c431c3e00dc3f2850b02561fa43f7800b0f4e20a405381408a6f11647258d9f0a6e387a2bcc05f09123a6229bc037014a1b420a0d103028215e42bb83c70b8607bc2ff85370fc21ec2368c4130256142c00587e9085113b633b90228613))) (q (q (ReplayFast.packedGroup 6 0x148439b4b918076026a549c1e303ca087c03b802894fb16e40ef85a703ca035c02384b480ab078c0f28054937f0c8c29649b78b1a160c22749a98be608224cbc00d0205181e303920e93273984215498180de040a4b5c0710205234e4dd88c593921dfc4ce46078c0e2314469496984aa326a469c3b7075a00bc03782c100ca0784461c12901fd20c626584c919ad209603b88248c0f23141db83ad005e1ffc162860700d2048c41888c312f20b7c35c896e918716e42d785a70b6a07841698969133e03943668c00906325f416989968c0f0edc46283ad058a1ffc3038b9d0246095490c8be9193620c46464607876e23141d682c50ffe00bc2d785a7076616d40f0806700d6234c04481d1011a181c2ab88c30c922bb41b6896b243225ec4be898109ae10f4664496b92d6260c4d48993136e26fc70e8e1691a7049401785b90b4e027c4618495096d23465fe825717d1231e2328f22918b1c1401788c3173a09bc62f48c380d2218662f8257189121660f181df21a1212e12a826f19291e663cc92229063132c4be468f8c921a3a405c4d1158d1ffe0178bcd0212044c5f1806517391e5e3ff879708be11d466647ff997233142348cc08f2f334422e8cee863b00fc90a402f863a00bc2dc85a7043e1a2c25b4005898e0012275cc4504be313a18ec4eb076e48cc90783ad057e0c7490c86310f2e098c5fe82ab19291e5e63682ab17cd18c634c90e0863b18c41d683b7057e0c741d29233053600bc3cb862b11860a2463a912920d51e5e017906b0d17078c0f2841b008200a2318d2330c610c76919831d0c632f441258bce863b0edc27585b9063a0e94919829b18b200bc90785a7096e0eb41db82bf0d16078c0f2804121da00a431887972432436c9084797a4262342345c1e303ca116c345804121da00a4318879721b6486446188d305122182345cc7317de321414484c9055629f2275d23309d61a2c9084797874a0ecc22c846508c646dc63d8cef0a42148c1448cfd182e0ce418588c48d17483c0178649244e1c14345906a89d70edc1d69216863b16e42d3841b096d015610e803f005100be1db83ad03ca078442c8055176a33245eb831d19ce00bc1608c8d02060ab40918bf509a225f2017c055176a2164664802f17ae48d4921805703c60794130826b1d3a32ac822912f21ae438c65e8c15185e33ac230907c863b01545da920f246a490c324870504aa48f4646402f83c607940179045247d0156907923510b2490c0f181e500aa2e443cb8ba1208a2eb4095831c800b116c01a84eb0faa20340029042863b2ec422d8035022e07940f08bc30de2131c333922f18222e54406880b02061fac42582a5063a10aa3cbc055172221645d892352486483c1db83a50b5e16d411282890536097c5d28ba921ae438c5cc855f179214fc0958a93098e2f0a02ac8590b72078c2d785a70b6a079402a846708e632e4822826118ed01565eb920f246a2164921864903c6079402a8bd500ae09541308bd1179e411491e923f17a61b8c3828611098e2f6a02ac26100aa00ac5eb923510b2490c2dc83b703c60e942d785a70b6a0794919829b18ee015c1358ba5247220c410f90d721c61ffc610855f19021e5c29f8087118e487c0148c0b20d5304637884c709d5015691a8859248616e40f185a703ca0a2402a879320de09ac91888318b7216bc2d385b518ee31c402b8ba521ae438c61088311901015691a88592486304402b805500a6322461590d704d6329a608c28900562f5c91a88592486021c12a826b243a322463a8ca721ae44bc61581a518214876171828917ae48d4921920f03c6079490e84eb101641bc221866720d641140958c7ea43b095414481e303ca131c264906b208a31b463f921d057a2f9a921cbbd0b72078c2d381e504c248c463d4859a46a317c2dc85a710b212da920caed0ab132c61358cb0a42f0b0490b523f805600c45e9523d8ce61a3291dc50b0fe925d691d82db12e20b444cd42db859a0b6c4ba523b92de26141738978a47309841358c70805f00bc0158bcea46f040c08f523584de2e72919c5b903c6169c0f29231a08a12da5ebc11902262f5a917c0a502121d062688740a1ff017487f522d8cee40d2915c04b215148a634c908480b7078c0ef85a70b6a057c02d815ca0fb20c40d2907ca1db078c0f290eca44f0edc1d681e503c219b433982c10205489658087791605488e05281090169488637a8c5ea0871e6405a4849a086212290fc1e303c2068c0d781a518e230841ab81969817012c605521d97422e9413782450ce631ea90dc6730489486690c82af0556326a90cc5b90b5e169c2da8be9055a300290bc1e503c2040a90ac1e303ca08c410e86210051484e9088495174b484c12582611749484e636825517414846908826304ae31b2908cc7b04963252907c5b90b4e12ea821d043085508160b78204905f17541ed882e8feb14e43fa90d4a41b19fc03b914aa4170c9411752098d4e1ac431c52078b864622902d00300863cd2901c18b032200a28fcc6b50bb213e42be842f23f214a47df90568d5f106c20f84b48d4b1abc35286388e571c943958638a4030ffc2fc8193042547fe313861b0e6d2086250849b0ce2408a0bfc3ff02fe083a3c8c4d50f2220828fec5f90302084a8fdc3ff031e083a8fcc6870892) (ReplayFast.packedGroup 6 0xe8c1db81ac98c70ec41d1833298bf03d40144c59828e00a262ac2131fba067261fc281187d314617c8028989f0f5c7eb8fe905f618e2624c5d3085e2f8c294496380d2258a5e1c5db07b22f0c3f38fc1042a2154620c14b005130fe1608c2b058930ee2d385b914fa12ea61bc047094106b67f481ad077930ce0228f30985701bc3f84c2985aa2ae2611c2fb0779308606d8208982f05cc101474d8c3e186c3a64bf987ae2fe260ac2131f9601b407e4c0d803e0672605c4a1224e1262603c0690481301621784b4980303742f8820897fb10bc2c5852e97f30a745fac3150779056e0ad81fc97e317b410440d587ba03541504bef82da080a5f4c3d917852f9e0b985ed040d2f8e2d884b497bf17248fa465d886219725edc3d91f812f661eb822b04f20a725ebc6d30daa18e25eac3ed23151f5622d87d492a30fe44a848c78222231a5e9c5cf233121560078fd085b70b6416d42058bda0812084c10910a92f461e39188888b018422240338066443a17ac21b05e91e2610d878890970f344254bcf8072443a5e6c659241510b601b842c9793019c8b44bc38bae46025dcc64f04650a560228294833f10740cf4bb587f6218a367c4d10dce199c15786970d9d1f9e0ef87e6842b078410a4bb187a607e2549c41d15252eb60268e6297430f548f04b998bba47ba427c077109d2c6602690a4961b0fec8fe46098bee16243044ac58b8a04e41e681ec92d3171c8fa496380ca0b0a2a2c545040d255e2f6816f040d25467f2840a918717dc305486185820b14054919690b30f5c8c28332909717240f7483187560e7c3ffc6b905411e7629c8dc48f33176c0fd47978d82059a256c73f1695129e25384ad0b75092612482128f2317a427a87910a851dc632a82970461114e24a84528d1f1a3c13782551be91a3e68882571a291a2e688824b1a1d181e0b7817114a5039e0f181e501cd143e036810289d7007484743b380f604a218ec31d12ae04e44b1431d827e04f44a840e7843a011401440a598c600ae08f80a51096039c02d802f00ee047c05280e700b600bc0ba884b00de01cc1db85af075a16d41378cd1186e2ff41d9802b063a0b1467c855f1a020abc5e743b399a2132467140e784de098463d40a580aa2e72015c699023e0ecc2da884b02ea09bc1308cd117fa31ec02b810d0caa016c0178bd9003a003401580a5210a08cc118832505061c6488a82a501ce1e643ce417584de32c208fc4eb00aa05d402d8b9d005e01cc03a806d025625a4287811f04aa3222287c25517d1047e017806d075a01cc1db82bf0ffe134490c811f12f913ae0ba805b005e01541db83ad03c213ac33886730cda01e416088c289d705d402d802f001a3cc432486b90d19016e022805a82eb192402a85af0b6a2e942878ba104be2ea486b8b9902562f0c18e8bb517921dc40ba90cb1762157c275417597922e642d785b50ab205d45dc450f80aa2e94130923921ae308432485af0b6a04ac18e8c7f19021dc428790cb0ab205d463c450f99023a7463f8c210b7216bc2d385b50abe31dc275c53f098e2d7218ec3b7075a44548d490e282eb14f43b88b808243012c42c409380860482046c1bf012d016e32a82990461015602d8c4900d20154017831d09d5016e02a8253189d01562d785b500b6068c0e581d1038a023402a821f21c61a2c2ac850f0126213c3cb8c1d18aa31746048c5118d2018491d4093843e1a2c0e281d10396078c0f28459012643b401487f1083a0cf460e8c55181201846288c5d0a7605d2287c3b7075a078432486730fe209141c3868d02561a44303809521260b1202ac05b038a07442d785b50a1e0154324848f248241a202ac08d0a1e107402a92108a1f02342879005023a00ba287c08d00b621842878095012643b432481df03ca2f44017450f8c9207142d785b503a2155c1db83ad07662bb41b68831011e43b43478705057e143a418c8310135023602d81c503a20234032806900d621842d785b50aae0edc1d683b30c9204ac57682c906da143e2878c49158a2fc466e8cd7199a0ac41a2853d15652b1663281e113fe2fe4602853b068a2acc58686cd163127fe15884d11017454c522450f8b5e0edc1d682c90b6a155c6198bdf184630ac61d8c410a720ac4405405b876e0eb42d385b500b627fc032806900d6019c15f8c2317be30ac12b824b055630dc610812b22ca44bc2078c3b179a301c61f853109a230a42878ac493ff016c0f181e1005e00ec04e90ed063a2eb460e8199032e0d6c4ff4bada422414c6108263186d0c7614c831c93ff16bc2da848f092e155202dc05b001a20c601d802e80b72eb40b483a5075a0ecc41889ff00ca01a403592110c92016c24b8aed06da10341c9405b82d216bc2da805a97a31a3435c80d693ff20c45d681690b5e16d404e8097005e04745e89211091e125c02dc55700b627fc125800a97a343b40b483b703c616bc1d685b503ca087c871824500520b1420e855f0016098c0958c5e90632eb4418809d0d16087c90948318ca605a41db85af075a16d4032806900d60afc909921102562bb42af800b049648646468be9191232844188bcf8a7e2b1a5d6c65504620a640178069175a21845e6c4950d721a4a5d6c29920d527fe2da85a70a5616bc0b48557192232246428c0d0a76142c0d389fe972b)) (q (ReplayFast.packedGroup 6 0x4822957cee904e234ca639c50318e54ab6325864f06654aae12a826f1e914aa63268438966317042df8b30a54f1cfc59a431b87ae0c6a952cb810ac62dd2951c3db0e561dba950c5d909694a7e0af915aa53b031c014414d85f205328c3c65522c53c6e08681111a6531660218c589b4b3e2c7d1846d1b0134261eb9186822b0ea41cf8338821f00f419c410b873e0cc2083c115021636940838d328217042c0878d089e0f01ac6cdc03f0135350641b8206822b37546cd81151a192fd601f8c78863f0c7c5fa426583aa0c8c0eb424d849a3c1c132825104d23502783c24d04e2096c6a042659a860974783424d9e364a7412682651a814a7679f824f1acd3c6e78d8f0d04b2351a945d28b140a158c501529ba53636940898d32a537045c08c8d08a5330ec41d183388aa7154c1095031a0622cd294ac2f925294a5e2b8857516914a560a38132a52701b40378e1692df25bc4b85291855e0aac75b497192e229ec170897892df0bac4b7528f8c4e186c398479981961e62946c9f50ae22cba818c563165d31ce8188c72a51715ac2b88b6c92df0b4c16f896e981b005c606497185aa0b2c4b85289a46a43645f35287975a473485684b8861b04fc1869234a50b0dbc050528382de41ac4ab527385e649ca8b9d0ad22e607d2940c6491ffd49fe0368198a14b019485280faa24f419c11986550ed121ce007800d01f50fbe01f809686970fb41a5434987de1cfc8938873069107de1fb840c829f176c0a781f6a4fb0e1c05051b185e60dcc2f983f30e7e05cc1a491b1041549ee1288d8298430fcc6104a2d826e28b28f0d17323c149e68ba91cd0ed107de06881f68e931d243889232a4ef13fc2dd42a7854e0d1a38ac67b0e2949d693987bc963b0fb41fa8b1ca4e709dc1e287d281ab1ae406a527187921d8a84cc627218d1db63b6879721322e0a188c375062117ee2fd85baa4df0f4c074526d87be0ef2935c6570e6d428681390a10a5949a61e38137061a2f42933c3df0d82487c3b4439d96720e7458d52658a061c62931cda1022e3b02930d1fd0e95485690a8b1a8edb1db45c251278bd6449a92fc69f0e361d8a3cbc3df0f2d28b609e8a2ca4bb058409c8e20a4b70bf41b3525987f6495e1e8840ca4ab1ad43b3439d86e22bea187c30f0739494e06e82048e931c443a452518ce218e2927c71123fe1d22926c3fb203506e60dc87b4a497010c85152498caa48ea923c23b057d491617e83bca48709e47f39241853a48fe0228bb8a47700fc11941b580fe04dc0da52398ce630aa91ac3c70b8e04fc0f64be787da2f9a919c61b0e6548c60268e66861b1ed43eb830c869705cc2f6834b2362081a913c0110032025a6e2c5c9079a3714425521f85420a7490ec04520cd486602280430661485e58d8b87242b1cfc5bb5211801a057a907c2c5058201bc849520b8046005406b51ef8be60fd4103472d87b61cb42ea876e93530fd44d451e18ba612f42d88530a31711645e745d78bae281a5decbbd231546e6313868ca1230f3c84851a98892127a8ccc27f017e3fba8cbc64f0c960cda8c5c2e1153d15f62be84f9231310bc813518580e60b0a8c0c221043e0b028b4d1b1068d456e19890310461454e0329092a25b195436151278e7e1dca88ac4f90afa174c2178528a21f192434690ed8c4a1b0a0c7c18f031200a2871d0db00e60afa611c759184543860218045066d436e16282bf21a319e43f850b99a6e34ac1288d28a14b003c04b4327864e2e62847cd0f0076005c06b507d8a0216ea835c7bf03731ebc0dc4c4197d20f640ef85db02a21f9c42a8c4117b5410e818915b066140c6198865906692ea62f685671751401601e815e9fcb17643b54fdd87b6059a7edc065012d3f5602390a29fa33f4459c40f981f200348514dc58f7237126a0cd511a82099c6ab4cf999f234b4755825d1d853f466558b86864f0c9c79a454589ea17b42a247ad8f5a06f2731c5c71cc53cc634387069e47171c1e18e63827207b268ac06500d20afa677c18323850c6e1d8831b053930a61758c28994f0f5c18a8d14977b329c5de4cd78c5218bc36b4c7f99de2c6a0c8c5f90322085a5decc7f19ae2ef41fc8b389beb37d43df4e1d879a3f525dec2d515b52ea627a854482eb05d45de826d1751385e17b83629beb1ebc0dd4cd798fe335c59c4dc590da1d8a68ac29307793446109806d1f95343e01d809697572eac1368bbe9a0342e4033809699fb33f413282591d2933f6695824d1a5133e667c825b04b234da67cceb304e234aa0dac3cd036a3f52677c379140d33ae032903099cf31fc59c4ce380ce067266ec03b0535335e1eb840c90b308ac42c4cd187f61022666c0690af1332616282bf0cf2331603487f0998300f419b4cbd86460a6a65cc4011fad2f663598bd89963159c7ed45d7969a15cc5b7415b8bae056a0f4c135016207a2655c77d1705329e1ed87968ea319d43a84ca18d720a7a63fcc7f1709059e35a81669937019403681d4992b07241094c918b4216c425e4c8985ca2a7a628c22318a1321635c829c9903167c8dc4c218be6308263fc779170d31ee0be912c98f3019404d47bb8f761d8a63bc3f1041131d60f182f91fad317e07b8c5e8cbb1ac432e4c159f9602a460a4c738e620cd2602c5d3180931c621784b898db02c44254c658762) (ReplayFast.packedGroup 6 0x2ee410c92fd0e2908e611c80650432019c034801d08b21d6c1dc8759075e0ed410e82bf06864bf41dd8ccb17e6322c6168cd30556193c576863906da337c3368345156233621ddc239077608641a192fd003a1d6c3ac821d0e2a4594327854b0c710eee10c834325fa19941d783b90472019403482bf00ce007422c875b0eb2087404f8c6103a2193c31c866d081631345f28baf183d0d0e11c80690846116410c8bad0cb64bd42a5809f077626fc89e806500ce2acc1a149bf991e118c64981d1137d0d0e22c809f075e0ee415f85ad042e0ed45f08bf708c611945fd8c6103a22bb42bf866d06c60d0a559c3bb08b2086411c8bad0cb64bd42a5809f08460ebc1dc806500d20afc1558bcb156e1344674866d18c2096c5594ab792fa0bac1298ab7071232b25e5c4c9022225f21ddc459043208e45d6865b25ea152c04f83af0772019403482bf19962fcc64583bb0556334c088897d0cda132c66c454b875e0ee40328069057e019c1d38089232204042a58ccb17e6322c66c84cb1795152e1d783b9057e040422c854b101630946188be1187a13245e5c6f105562b2a405c3af07720afc080880b191e2fac64e84c90de20abc565480b8b5a04041d7821710162fdc60186f1055a131c565480b820216b41d783b50b660aac5dd8cfb19d219bc264836d0abe202a5ddc2ab0b5a16cc2688a4513c62b2c0b786f1158e3394576855e8a9711942a54baf875e16b410b875b0eb20ed42d9821d18c2193c31c866f0cda0db42af89ff18cd0eee11c821900d2322c12d8ca903a20eea4dfc3a7076a324c64381cd137d2ace1d383b5077607440e68ca5137f430c19a43bb843211642d285b325f24c0c89e840f137d0d0e1a18beb04a62fb21a1c3bb1906328c64e853f06860abc55943bb93fe094c65b4239807e086422c809d0776106c3108629046611641d383b50cca4bf411c90bb19a61c56663845b19c90eee22c803f013a0e9c1da83bb0e2a2eec91843bb88b200fc04d83bb003e027410c83a7076a0874332910903a22ebc05c904304592ebe2db85a5096d0eee01f8459076a16cc10e802907761c5622c803f013608641dc83a70cca2eb48c886930e2a2ebc665846919c92ebe23d846319a51c5666792fb19e119963328715199e116c670471588de11746654665997632fc2318cc2877742fc8848132843308646298459175e1994983803f00d6027420e875b0b6e0eec1d385ad0b4a0ed42d9821d0cb648c497a855d1e361c5433b8159177614b42078ced08f62f1e12b8c929777430c11c4baf843249441378cc71737494410e865b1e361f2e12a8c968ccb087410c8baf0cb6186678d8ba724a2095c5df4219a60e086423886188cb3095c5d34619843a3c6c2a5c257191d08e688481d106690866983847508f2116432c86550c3618fc209833b2082013c03a807700d62e6c5d38bbb17822f1c5cb8665260a2f1434b82b10432152c5e5421984321c3c1a286190f9608e2983cc6124a3087432792509e371d6c3ac841d1e3544b633e87468a971d642a54bdd8e022eda2a5c67b0a961d1a14cc75b0eae3c045ee829922594c163ad83b9075e19dc8b082bf0dc149463ad8759083a4942557c5210e61102e1d383af08160ed41b18aaf19514c0e657846919512abe1dc83af0582322c6168cd9067e0ab42038aaea60315348b552ff95422b741668b3a99db0ee41d782c1076a0d946768c8f195a33a41a082ad15694bf697e846508e232ea97ecccb08be32fa97dc46519c14be697c845f08d2330a97ccccf08ea32ea558c4cb15614bde30d8746a5eb1d6c3ac821d0836196c31c52f38c82142421352f184ae31324c9c643132613c2977c3d50ed5366e0348d9a84930d5c12441f587a607d2976c45b0c86110c000842aa43b19c434851498ba645242984e5fa17209a412e8e94812700f40494857827206e473148278d721c22390c5f707f6084a30bc325243915de72f853b0c2e15dc3908857104d20ae033803d10554bae06584b8a117128c25d48498cd6422a351c03510921a8a71fce9d1ed60c2e1858e3ea5d33a5c755824f1a592e469628b90a5cf01a4122521180324842972c8090c0538ae70f8e291c56098434984971a354b8e70e92e1a1b2081a96fcbd121b2255a96ec3d110594b6e1ea8166a5b319c422752d7878e07b296ac06f2435082e1fa820aa29b090c120861b229932ae3bf8caa918f0174463485583be2152546c3c31519305e1f68c1699a30f4c66846098b961822932c64b2479481e1e3920686030c0493252d3876e029434f83a5054121868c088608c23116c3084b0780da2c1a3d4c4130f513d16131824b1e8921663258858a563107410f92b09ae335c42388d8a8f9315d43e450c58666431419852d1803e057a967c3cb03dd4b3619a92cb873e0d9a546c3cb151912b62568b0aa56f193495b52c987ce255a63bc0db18ed4b1e03a8454a58b005c00680d69e3719fc31c4d0d9e36343408c8dd4a55709a41278f449aab4aac6c582571aa94b0e1e581ec951f0b3c5474a8385b20b9454152c187520e7c19952bf849609846a952b5843a4ad295ec5dd0edd4aee24e841b086218e2546c3cd1519056e1ec815a829b13f40a652b984c23a727bec4791ef92eae5d5826b04de32ca95bc04708714ad6110829ca56744f425c52b18cfe)))) (q (q (ReplayFast.packedGroup 6 0x152e1e7840c8a1700ec61b450986a24472205c06910a50eee1e9917e8367190c0d943af9bae18046ea43438686394429e8ee4868714ec29c8e5c86830d0471185091c610d06286850b1da90b26131825f1d850a6648888b901ca235a10cc5cf25dd017e026800715264832003cc5b081648c45d6804d074e0ed430c805f000e124c8618523066a074404e809f00ca03340924007800e102c97a8341043219f41dd42198532017c205800706824bd410c85ad0b660eec33f8555085e2d2a14cc3430a6a0b2414c4343800e1ffc1a0c05f0c32102c32d85a50b66103c4bd42c98c32102c24490808533315c29c8c6a80bf16b4205865b0c32157483a85b325ea0d0433e8555000e1d6c20d8759210a1c045d68681188e013402f8b790b5a16cc2aa826d0532131c2658ca9199e337c5f9853d185a0d5c6f681c51069017e2d6840b0cb618642ae90750b664bd41a0867d0aaa2eb400386810eb6106c3ac9085188e1c045ac805f05333364683853919e9017e003840b0cb618642ae907525ea0d0433e875b08361d6484285ad0b6615543808bad0d02311c5ac8b65059248c410c8343054a08f4587873f0532045c02f4343980e2b2c1698fc9164d0d062058bad000e1a041a08c470e02196c30c855d20ea095c1dd8c8b192632742078239098e327c55b8c0e8683102c32d861920ea001c5e3840b0cb6001c1a08343075e08e41dd43418b5a102c32d86190aba41d42d992f50cea155400382c90cbe2eb410c87590eae1cc41a043438816196c00387590eae14343988342875f095c607434384ae327a1a0c3431a0a1ae41a043438c7a1c041a086850d72210466a8c991e0241bc03190d486831c045b582570686322a003c6190816001c24a8c60800f186498382c908164bd4918865b175a013410c83af076a44f4320800719aa334c65486b90cda19bc3398cd919be0d9464586f106822c22003c3b9074e001c0ac882b013a027c03280692322202c6128253184d001e2838303074e16b41da85b3066a430c32c866f0d26155435c854b196a306c0038cf28cb332cc60c8cf104a6325c33e80071a051906205913d0c324c1c32d8bad009a0ee41d385ad075e16cc2078239109a44640e8809d013e01940349191057e085c38a8693192e334c61c8bff177633ea30cc40b0c82186432c8b9b08164bd46698673137d196613786198816190432d821d0c322eca320c40b0c824bd43398c6104de1d6c205841b0eb2196c320908505922f045e2805b098e2e4c08b81291359190620592f50c8219645ee86f1177e19b45e246598c821c043788a4308161bcc97a46418432102c97a86410cb21a5c379c66d0f951a5e08c805708164bd432f821904aa327426384430ff2203c608465987720ebc5d38bbf0cda0b045e284c7055a2b043438aca8c8309bc32c42c98816196c10e86410d2e0b2438786f317651c3e5df8f1b0cb11bce320869705922efc32c86970c820b245df86f308161a7c32d841b0eb61d648428707178a131c5b142c988160b245d6869f07720e9c150869715621c3438a42c988162eb434f83b9074e0a8434b83af0e1e1c1c1648ab1058a21445658b9705aa26aa5cbc40b156703345d64ab1881648c4026841b076a16cc10e8ab08593102c5d6869f07720e9c1508ab305923362559c40b175a12240668f0685931a5c34f87070e1e102c5d683b9074e0a8432d85a50b660b24244849319a6333c559826d1952103c11c8cdb182614b455bc50d16a92ace20582c9091248c4026841b076a16cc10e84cb17e62ac6032811d0152424c04b904518f6316409942c988162eb40668f0705911a5e205869f0c824bd432f821924a219b433986fb0d2e1254384869290a313242638c028d2f2ecc5e28ba70d2e131c15688512119190634f864108164bd455892510cee1c1a558c40b25ea0864386866d0ce61a1c5a28a43098e26fe12a8c8a8c83190403d869f08164bd41378b9b0df62ac424f89be956319b43378673148609542d685b30aaa322c64984c706862d62521c255193926fe205865b0b6e16942d9913d09762eac30b89a3847221324bdc2390a5920f62d685a50c15190620592f50c8219e44d1849112f51c3e37986e519f5190620589a3090a124403d869f25ea197c5d6821907720e9c15087070df609bc12a8c970cfa2eac30b8cd319fe33ec681841500ae190426386970e1e110c489883c9347102c2db869f175a169425d80cd25ea08644df8a430ce61c1c08c86fb1345290e12a8c4c937f102c97a866d0cf225ee630825d18991ffe1368cae8feb074404e40a7a5e61fac42180a6811b019c04642c9807e1b1410c83b90b5a0ebc6cd8c790136322c5f982c900ce0ac4560897b042e037452147158eb60ee41d786d7020219e415f46d18cc61b42332c3571069152e67b8f291e0106ce01a842a800f06cc29c80070fe90eee12b826d19050d0e29c8ca2847301248954219868608e410c845907720e9c2d683af0a962eb497a86730cda1a4c1dd91910582305407f8c5707720ebc1608665176e2f145d38b97055a2f2a332c46718b5152e11c821918ae2e7c2308c52881716dc2d284b700b612d21ddc5b70b4a0eec5d684b687770ee41d387fe8687318410c823920f22edc2368cca8473086401f8239177248c41a192fd19a50d0e11c9231007e) (q (ReplayFast.packedGroup 6 0xfec1ea8fe898b709841258d5c98b303ec083490b87a21ae495a46af92161aba62bce5f21723acc1278ea098a71ae425d434b8e7e0d2a628c5ed02de304a627c1df0eae0f847f44b618bce17cc2f88b60989b245c363893a98873a5c1258eaa988319c48834c3d858a252c15f4c3987da2c8a61bc2c52302290a618c2f7238514ae2e5842f201a161c2d8852a8423005c0068210985b1d4c2e287de984f17dc5c94c258802218a60fc40101e6083a00ac401002908462fb8ac701de084260dc3d30ba245b460c8fc08a0314040c585588133338c008809898331c845f68bb497e747945f98956903f09e440f4c1584f240a440fc2bf1fce207c14d45298a5a48ac29442158bee085200ac5f710c600541094c1387ce2ffe835820697ef0f6c3b548198b8e04fc40c4ba982de2ea25f9c8150f7d1a161ab8c06852f0a4c14b83bc8c7f198c31f845f0d092fb6054804300292f5e2e785f707c23f048b6920510c6084c0548014978701c42284ba789ea17842a14b938b9a182a5bec1790306217a5aec5e71a82180a00ac0151f992c1e00a92a295b30054628418f802a063a563c01518f52abe00a8c40952700545e14a43802a317a4ffc015189d06b600a81ac929f00546324861802a2182073c01501cd252e00a92288d5300543544945802a2f5a49fc0152405055e00a81568d4b00543524939802a47e2498c01524111cae00a872a8173005405c492d802a2c1a13dc01504f5249e00a9084924b005482b4639802a18e2014c0150051246e2398bce922301ac894420d80e608341af902c9217242c698845d1a5d242e23b846b1d9115e62bc83670481241e034910891ff19cc66248f7800e098c1378ba291db1d643ab8657155d237602e84c918852336131824b192d22e61258261174d22a645488b915aa1b1c56c48b98d9a1b2c5be48a996ba2b1c3648b58914319bc3a341eb827207aa44dc01507fa09e417b8fd918ea0794969921900524a4c923489787620e8c198486d809a2eb48108e6690bf005405d929c818700540618dea816f393c69681a51c41024e00a8093005202dc0ae481f802a195491447cb802a039c01747b9802242da3b1c6fd1a6e095475946fd84de095c69546e9870a4182317c53f1db5005600a894b129e1df431746a38b1218320bfc0f302fd18de2c6860c8c670e94015901683e33bb40f88ed88c5f244449f43bf905e163a0d0cec1035e389a00ac8ff034200541df893888430fdc210462987064122261c3f91ff512de1e58e6288430e0c881441f883e3c741358d48883f097c1308d68883b0fd44ab441b90be097c131824b1e7d0efe49f877b129508d61e78bff148507c62688dd48343005449c92db17d9009e12f8e9c8047190c35140158b9a005200ec01d0dfa1ba47d8401d9f561bb47dd40158c1617d400a87cb003a0fdc80d401d8c5218cc3a38637231e009c00e81a10c5240bc0118103046a107472e8ee51e0637844ff8eba802b246c30585f50bbe18bc30685610c5218cc00a85890b1a1d1c454927d0c6e252c3aa81db046a10741df89271262242c2e381f0877f1d540ed8235083a17244928907125a07c621e84f51f263e7c2a084c3103d005600a88cd046a107476c8dd309963b8200ac2351172230c3178027003a005420f841b0046040c8bf8709077e0f3c34f84b702ba10840588897115224942e381f10f7221b44a285c70ec61c744764897912e2374450813d113523765498924919b08d446684c9098e3772466cdd5046a13447764883819a12da320c1cf014118be5c983bb0c5d18de47b894b0e7e24b2317c88305aa2372310d2bf1d3908d63178629046a2fdc3104235846a188666b8911129e23fa11ac63719ae2fcc49c86410d72005431086290c5e1b848bf83cf046a1c1400e927d0fe241b231bcbf31272335c48886410d72106c20f85cd096e482c314862f0dc245fc1e78027002a05742108621046a182c2fa87050c1a18dc20e86330b224aec08e88cd0015108631086330e661082608c2610496098c6ab4c0f800e0a6a368c45b0da1300e1c3913297ff0ea47f84bfb879e03a25fbc3bb0dc12fce66b891117db252c3bb894497d71ad49504be59732149479a4be1a44202925eec3cb051a07ba5e5c00707720e9c14e48098b8620225e3c3c310ad2f160b78e5297834b9491a4bbb85ee456a2a2c1730a892ede73181390f5923364768227119920263018809240d2ece41b86028843106c21085d30a612ebe1f892de9757001c7354b9f87c2059a3b4c3df0d6e1da25cdc3df232524462ec8910903348d440c8514972f02140de4b93883e106c2ed80cb096d07f61f081fc8ff70e0c3fd4ab1879e2ac2587c5db23c52c262308d3695833c4c12a8d4c956f0e240504ab185ee0e0c19a4a938272225a521c339039e0cca4dfc7eb179d25ee67e92e891370f4c1e7889a929f252c3bc89449223107c20d91ec8f97173c3ab841f08421f2a46bc8d709a2131c6f848d79e8e13246fb48b9927e235c45c894e91af1dd44a247cb83c21f2a45cc775129521461a18e54906b098c1258f4890570f448c1480b87f241da3ffc4071d791f2e2fb85ba8e1f10048fe46f38b3e3f02357cecd1db6118469a469788023f2a32cc6c71dd919062e686ae8c33173484b45b381ba26a22d2c401042515763da88150a25) (ReplayFast.packedGroup 6 0x3bf400190f31d75000e001804b1dfa092c75480a3a25e2f82025c7930006012c1978f048097056422c84531dca198c2bb8d3f09263bdc0258e5d10b61ff44238ef10e020502025c65b0aee34fc0ac8ef108b2114c77286630006012c6348c6b025a019c0df90450146096c75d8097046208cc19488cb020a09ec18c8679077a3c0c1af820d098e301c6f082a521fd096e001825b04e23b1a229c5771a7e114c4884577800609bc77e82611d5244bc3a0444584963aa221fc24b1d75056600181591d8e09c4754826904a234fc2058eba84e3196c11c41598006012c138826704b634fc7548ebb172a196c89e8159046501368198eba8007000c77e86cf1bc21fe47548c4f18aa3b9433184450a6a013477b84691de21c0412b8ebb14ba3c0c263863d087d01363678de1189e01943fc8ea9009a000c2bb8efc888b000c77e87f91d52013462786cf1bc2019422285778926147e1368c14888b315462787f91d5201343678de10006147c7788efd0e023b9477b84690cc615dc72e84450c7b1ff442381411e0a103c62d45779dfa15dc6f68c5a8aef316c04a86651085147e0018efd189e1fe4754865b227a147c4d18c5a8a3f1fe4754913d0a0e315477280031dfa3bdc23486cf1bc2313c032865b009a147c782863d18ba401c119809d1cba0c0c0d1857698bb3bf462dc26d1d8d3156627800312233bf4488867f1085313e001802d1a7d245e52e8f028ff3000c1318efc8d9f000c77e86cf0f27098c75446cf8cb6013406c80031dfa31a43c98d3f122e01a402f8bab1dca19e402e8f0309a2313c22c913b245e1fe46d6910d00b61b3c7804c4f989a366a48bc0031dfa210e12b8eba8f27000c016c26f1df9000e0018ee508a634fc8908c4480073bc44218de100ba193471981110992000c336802d0d211d061358ec6805b10ec6348459092a124469f8ef7005a09540d88ebb010e1e4c8378441068601cc86b891700a33b1c12f8ea88007210c6f081111c663c0c6278459092a12443a08d3f1dee000c0d88050989f210c6f081110992313c32690c0989f378478182af1d760b0c125897d1d52313655981249087210c032806f188a34fa60ac7f51d8d210e4218ea9182a34fc6348917188b095475d4c1598d2245c75d804d22ca12544738c79227a0f5c5f09007029a1a4c13d919097c3094c763484384963aec87982611a7d210676b845b1de118fe263863f108621043f5906f25d907a62d585a920ba07a48c44bd787c24af25d3c64b0c921d9a5d2c3870e952e8e1929066833b0044006819c972b00fc8414a9386ae0d3409949a3881e268a05cc1e301724b4a4a7c29f128f48c425c494187fa09e415f823b0eae0f7c4a080b903c649124a0c3df0eae0ff413c92d3209a305249dc6b525d524a62b18ba6852f001c14b41eb8b8e07aa490c1e11971245e0038ea4920f1c14940408d807a0232280c5f90a0123ce6278bd68c530fdc31448ef892e241a105c5f304150ee61d583b891d3001c7f548e78c9e48ea471c00718dd237e0038ba291b7001c63e48d99a2231520a8c15115252346327923c919b001c65348cba5ea452a42cc64910b10c7e003831e87730ee44a748bd85fe1c6206ac27901a91f1e1ef87c69127033465046338eae49b2110c8df11b21dd4471421d84420874066829a8b4f163484b42ada5220ab2015c93b00561dec4a3402b805624d431988fb0b4e22f2319c633112623262fa8b9291571bfc77d46338b9e18ca449c02b0eae23ec4a3891712520f548c78c4d1fd2236c1fb80e50f8623ca3e3c6b725690ab66e682ad1bb91cb61ed8b948c570ff41b645a783c21d5c62f402b928e1df449d401b87a2087c26183f9256a00ac095801a8aaf13d440c4299928e1de44a042238b0218320fec77f128d065e2f1860282bb17740fe401380260fe446d82cb1195009636680e50f8500862f38c768027004c1d3840c8037087c10e92f1119a31f2009c21f0026088400d822300420f541de80a5005e318434f8ba125b6057439685a70c56102408e8383057e00941c4809c804b006c017811d014a1a7c2dc85af0b6a078410f8025254202542448493032e155c62e928b05322342315c21f043a2e922d3c62b0c461a320aec0210442088c1ea83bd25b6169c052869f0ede16e431586230c6a1cdc0ae87c7085e4a820aec0210442088c1ea83bd25b605745f088c882bb248405240218c4618d46338c5b0142232c62283cf07a600843998c6502ba1a7c44988e911561a8449d870d0c56188c34890f1092e14ba010cc5b014231141e983cf02ba232c633862b0c46087c31a821d03a21ccc01088e90a5e43c483640218c4618d4399869f0c56004c10e80211906035c04a86910e1a23bc3508c7b11cd23be4778c7b844e31ea622c8cb18ce088411183bd124308741458c4482bb004c01281cb02b922ae10e88ef124222aa641c28d051636c262dcc67081a0f3c62d8c82924304dc4904c838c46087c31a821d0e662b0262dc75f128124861458e1e91d3250449088e89583316c5604c67814a319c7f449f793ee3c2a63dc21f043a3ce412b8f1298cf0f3c474862b0c46087410f906d0d1a088446582271d461c1416582c111b5319610f821d1d72092c75349218e3a2482630c013003600840ef80d7005d00ae110822307a24ad401583bc98bf))) (q (q (ReplayFast.packedGroup 6 0x2f62b68894802b0f747e180bd1f82033c00a468b81ba1a2a3a0c40f22891cb620984150102120a2f7c5ef121d1bce19e86f28e571d2c00146618b12248a311c5ed0c464154964463d8c7a198445f46a98e56229a330c6190cc215842c3858d0d521cae4918895082610642e381390aba3c8a354c6a91292160431e8943117e24ac45388f307fe23d4379c74b0e7e000a354c9490ef2198234dc7b318d91a66207881d0a85198634d88fd12861aa434c85f70de646fc2c0858d129217240f381db125622542f586608de71a642fb873912451b3e4608247115d1aa631e88bf0d4b091c453469b91fa493434cc63d117d1a2e20a84170be240dc10446659f7e029a31ec63d0c19198e20c84150e7e151a330c7530832105c3f087b1158a229a323c415082e134c26a80dd10fe1b1c443463fa2e21f8a31ec58d112a16042b0892b129218e62f686358c46208c3e2841c8c47106420a816f0a85185638d82188aef17e48ce451f80fe0dfc0de451b879e422228bc5170b2e146a229c45301be036c531445395960374523442d99ce10b4222c7850efe2e3a216cce7085a2cfa220c83513ed10fe148831e842f06fc10b443b857e25ba216c777168110a613c83a105fa0a747f380450051103e20b84190fbd102e355808c86bf01c441f435d95f62dbc38e8b84831f17dc0c7821286831ae4807433f84aa098478a432f8a7a14e4739432987523fb218cce731cf614e473b42c78b4246d2152c11d1a1d0a66328869b0119004e00989408173004c05c429780262fb2108c013042109c60098b7c802b004c00a425b80263062123c01318350886009889a8187004c061421f8026217a10ec013160d063e009818e841b004c56341fd80262aba0a8c01302a106fe0098a428367004c35441af802625120acc013127d055e00981568287004c3524141802624e2084c013126102d6009872a814f004c492408d802618e2014c013005100ae14b82308037167c1094013802600ac00d40518bb24952009c01b011a006c3e3801300a10136345825504c2378a00dc04d00260f4400d890b043a088416a82d710f9028e0e8860c813317dc2e8860a812717448cd408d8b9e188c31a90a70c1a1ad40b385ab0ece1cb425a40878bee429a02cc2c700b23d2c1278d8e80b309a41288d5880a70f643cc405191f607f449a404d853223ea025c0e5135901262008632806f2eb4024852e80671c2c34c870c80471604858400584522b62001c0051dfa000c76b802308e23bc2016c6f30425008e01680231a7d00b6002802c8047001477e879300463c0401b8ebb00d200cc78180051dfa31a4635805b0caa00fc8c38dad04662eac3b8829304da19fc7638ee5119a14249178c0705723782019c0051dfa31a4635826f04ae098c1368d3f1d763aa4763803f0ee2091a011c0051dfa000c76b826f04ae098c13686f51a7e3aec7548ec7006636b40848023122e3782019c40f1e0a012c0028efd00063b5c6348c6b052a091c7818661009a3b9424680331de1013677880051dfa1984001863f1dad012e0028efd009609bc69f404b800a3bf43c9804b006e3aec03480051dfa000c01f826d0a3e3b1c77b840f200e102c1a1852f0682156c5a3404b806e013201ec2fd23bd00de00282571df900ce0538ef68013071c04c4005800a3aec2228033007a34fc0018ed70c9e00fc6f28ee500123bdc24b80371c66012c0e8840f013a1a4478280650cda10b46f086151e05012e01e8d3f00123bdc8398e5d092e00cc0028ebb1d8e0da419f8b0a806f00140518eba801300f469f8de51dca239c1819165050600fc01980051d76000c76b8ef1009644bc2078e331e0a00dc21687e90fda1fbc837879b101e1e9c4249139068637846f6811d020a36b405a8009028615ac38184f080973b1c00282531d7500ce22c80331d52193c025921d1dc9012e0018840807b00146224033887e00160028d3f1de200f40198740807b3bc408c8d3e8067001469f90d71cba014c0018ed708e6012c01e8e33006e021c3ca87eb085a3c1493280331b5a185c48d8ea88067000c76b8033036610a47548f010a0e0c945e686b70e69012e0028d3f007a38cc0d781a51d8e435c72e400580063b5c01e8e33006e31a44748ea9009600146f08dad1de2000c76b8289244604943cd825f0fda3b1c019913508de3bda002c04b1b5a31a44748ea900d229747818ef10512000c76b81170de2001402c404b80063b5c63488e91d52191c034921b0ce633141fe833d007a38cc01d804b14ba0ad408e88611bce454404b8ee508b2125c0bc8ef71cba0184046404b9bc200ec0348ef10096014402cd0511dc9014672e805900063b5c63488e91d52191c3398cc5067a01a401e8e330876116c0468ef7092e1fd4028408d86861ea2025cc6911d23aa486b804a807b19cc10f800318d231ac0a08535041a34fc4778069198a00f48348ef724360ff41a1812d037e02345e4835d005224b47e5827f0b52167c2d583bd015e07cc0498ff920bd050677880031dae05048978ea921ae39741068d3f00d200f420581cb08b2123c04b8ee500c2096c6f084c902b2110212dc10500063b5c52e811d1e0636b437884c70fa908360a0912f04c23aa20acc9bf0fed0506763805104d634fa028cc6911d20142025c25f1d8d000e2bb8d3f0096) (ReplayFast.packedGroup 6 0xc744b2895d026e26323fcc06d205906560ca818d00511fde5758b3f0e3a2cba3f7c9b3138e1c744c746bf85ee0db2356c6bf0d5a023213dc27b005113ae3a2874309d5085e200821684f709ec7f747e1830a1f823f6ca0d0ae22dd2319c2fd0c65062e2fc84011f96084c0c581be868f08dc1a347e983662f2a3f1ca6b0e3a29323f0c17b00511f564e48777138d1f1e53c877714ed1f163e289cb0f0227123e2c7770ef6270a3d4c3f724ad1e9e3cb84d28c83190430645fb895617ea0b1c019001a058a3cdcb790ef62e023cac7950f33134c96d85bc8f2b3f143c8c74113711e2e0d787088b7b134c2de872d0f16173c8d686b5173e1d9c4dc860d0c1616ac64084b5258a430c8498d0c8f17134c04385bc8c5708f4315472d96f22cd43be8b808d3310bc2c3849a8b7b2ddc2de8b3489a72dfc4dc84d30d32467c39689b88ee303fc6ef474185de0b8454d472d85aa2b5a016c177028a00b2367c3c703dd1a962c691be8d33167459a45198e361462345caf90e3a2db2331c7810ed9093604f824c8237020426d811a8c8f1d6482640158ba2005205ec0bd0f1518fe1e886b904f21c24386829d0daa433a31eca6f15ae41645ad46398802078435c83d704f22f648108c231796034c0d78c75186d18d61f6816d0c4704e497146158b922f422f7c6b918e116f63bf8b808b3b1de45c04547837e466226ac4d5170114460b68b5c89ab1ddc5bf44d385c22a72241d1d7048201cc8aa4429880230941098177037d10660d98428854f1ef43df87d30fb60a9a20bc39506d100de1169175006d10561d5901a88271a24386440f81d63f2a1eed0550a8d0e6605f80d1005102f64a480bd0eee252405e839912864b6c3bd893c8733252405e877f11f903ae07780eb00510d9e20081bf041d033e07791fa80370fec00d9156817b24dc46480cf1266191c1b380cf0c460f7405e863d082a105c48688af0d9e0f4c3cc891f110e03745ea879111f205bc416889886cf1a9406783990bda103c209836702de22621b3c3dd019e0e6420785ed082605cc47c83f702d202f42e381db070e20b48ed83a1129a1e541b34413817a171c0ed83dd0826106420a85430d3220743a98813129a1854288440f817a18f42b28904873318f448280bd019e159446080cf0c460f7405e8415082e2ed439080d902d21e4448f40cf87ba02f420984190eaa16742f5839903b6171c31a88110906103c2b2868b019e144c28881690e7e04d409f871b0e4222cc55888b0881f17ac3aa840f103a0f7405e863d116a1c840b4868b0cc6159c4788fcf1121120e2ce85eb0eaa02f41cc85c703b6103c3de86350f620f7431e83f512ae120c4488be7246a23c48a188e489070e641fa859d0bd61d5405e85c703b6103c3de89570c6a204440081e70c460f742098419082a1594241868b019e144c03d816902e61cec09a813f0f36074c1c488ea8733229c2e684d30b3a17ac31183dd017a18f42098419048e455c8e58135073222d443b85650f4e144c445872d102d0e661ee85cd22ae04d48e584d30b3a188c05e863d082610640ee86351022144c2b28901073221e2269c3dd017a171426992db115a3f148e583bb119e221416788e089a724642ce85eb0c460f7420a84170b7a204440284d509a603643638bb5114a22ec8e5863e8b7b191c05e85c50b7a0f74209894304321c6c28b813522ae229a2cec7550c460f7405e88c9082617bc45186390ba2091c8ab83d3116e04d42ce85c5125e479c0b38219121e183431f871b0ac2201c40985168b3b23241ee8247116e07742e89157026a02f42098419082e167440a85130c8f158430645ef8eaa188c1ee80bd1192105420b81db0b8e17bc2078807121e135426980d90d8a1b3446a83f9207245fa2f7c8c90bdd188e05e87410b8a171c1ee863d0c4622b4484891d2022032c26d88848c471d0405e85c707ba18f4311889d25b6191a311c3dd07aa18f48f381670f521dc4481862312291ea643c862310f51d064a485cd0c1617dc2ef860d0ac20f7405e8507119218f42098419082e1d5435285910f4e229c0ed859d019e1a6440a873b0e7e05a428988f5027e1d023d3c3dd017a104c20c841522ae0f4c09a882d0a26204440d86350a82077439f88b28f370f7405e8889111e04fc210888c8f2b1d4c39d80ce8e83108447546a5919224aa31ac419082e1d542f587e0817b02f44a440cf883210543a040bd919224ac1ee87950d4a033c31c89230c7a2ec448280bd117e18d444a4795819e229a352c0cf0d4a0f7231cc8c90bd617cc4518247116d033e06786a31245033e1ee81db0eaa232431e89051256225406785eb0c7222fc390924d02d2250c2e486988d171d542f586988c8f229426c889e8c7f17c432343998832105420b868b01ba17c41cc863e8d53128c04643dd87ba23f234cc419082a1a62330cb0f019647c2311c4d909b621fa1eec94907ba188c8f387791285188e30685610eaa104c20c8415082e229c0ed86230b06198449585c70bd6167440a878f0a2614442a18541026a04fc38d81690e761cfc47588f505ee0e1496646238c1a158431e89050d5215ec3118c27117d188e4958895019e188a1eecc2707b91e4e02386de87bb18f448288811232136c45f83dd12311dc627384e112011cb6401872c87bb0f9c34540cf9256)) (q (ReplayFast.packedGroup 6 0x137c0cb420383ba05b4153820305560aa43ec47d3819a1ae44a38892850b07741f6875317ce1ef43d987d3050a212a4f8c0cb024927a60b99169182d279e0bc925a8d530bcc11b8be702e645a212ec4b9209610d4354425184a2353479c825d1e25272e23789ca8dbb0e8436e4475874204ca128c47504a209a46ae44759e9a093c6c9446f88de11d423b446f88de11ec23e8d7293c73bd469c81b11c59275e03690470a1d06ae7148e1b0356346a4e6cd831b4a11a46bc49cb9ae236024cbc00f132d2636048808b00511aae3558b7686c715e41b143c387862eda20ac79713190a860508415054124862f58920938b148444a49c38d6a1ca62ea87670e121ca439181ae926f24dc81e49bf85fa05248d349b38e3601423fec7fd043d26364c692db16720b7c54f40cf87fe033c10789b3024926364c68b828c530e0c17b92ad0d1a48f4337862892cb25945c349b38312087a4d8c58b1891263654f8fd1231e26324d5c019001a4a7a4d1c2811ff91aae2b68b4c8a3317643558fbf0ece108c28c498d85a22b6a4bec6bb043925d687b836c92cf0ea41d882fb187925963a592150005253e13c894e92bb47fc827427584ea0b024a7c17f080224420aac0890051051e0a381550051216e42d89e301ba27524a6c73f13dd25260548102928b15ec8ce4229845200a24a1c4b10a421d9a4a0c941141517a62f491ea855f0bcc8d882af069124ce06c812685670e6c159452d8b9614b2227c71d10310dde1bb89ee82871c940a1434b9266113a0fdc2f30695052e33982c281870f645ed814b018607ea4a0c779141922ae37788aa927f43740f7431b8636487a23bcf7f1f4611dc6c14905872a24141c94933978624da319c27907fa18ca44dc9331136279a49ece9d1b0e09a47d44939939a27c409f89e8926f19dc81982c2926b1284338849a86f70dec4fa49338d961b244fe493193ea1df4506492f8d92226a1dfc3bf1ca906e60b781b8925b0dfc0dc492b86ea06e60dc8bd0924b09fc01440df81be36ea0dcc1370371248e0b8816f149d24860b8873f1961247e51d877714790b6e16d8974923b0e0c309491b82e205bc4b3434787d60d1a48cc27f1209245e1eb8279181e248219ac3b107460cd21a3c379068d24569538b04922303cc8718c1e921f022c09145e580fe0de40dd45e38bc6179459548f791ee29e2486caa90efe2a2a331c5fd1546198a485d18f03e923ce554877b154107d647981f492132aa43bb8aa6920b0ff48444903847a0e42477c6d511dd204607680f10051106600384188f0f17f44088cab0f0e2e32480c37f215523f61138a408c2f185c51e48fb82da0fb446a48f98ffa00a247bc77b14e5185e3bd8a3885430f543b486b70542185c14e48eb91d62b72331caab0cc62a9247ac3f7203d07d65c68781171d032680f80c90756028465e81f491e71dec3bb8b8a91e30fcc3aa927291df1a1c38548eb8ef62b8a474ca450d8e292a3e4d2970f9227e216ec8e1165100ae32a802a85b70b7408282da90d71bec4354311878e0c4228dc3f70a35063e1ff818e8de714d437948e780d21fd2331c6e30cc51e9e1d787a6854b0194152489da26609e41fc92d307a22272472cbcb17f108861eb822082a3077c0a848e18f0a2d9a46ac13725c502d61ed80b50ed5233e82c8b6891830aa43ee48bf8f0e2b7245dc13915d122de4d5897d0d9226c216ec2dd15760ba453d42dd85ba0b3c54448b1951e2afa16dc2f105b60b9454048a7822634b220cc2790831228e025896c875f1e5c1d787d48097012c4c345118ae2144241fc9c90ef627021d7c83f233e0eba43ec279047a21f428447e1941a1dec504448f94161ddc50643af875e229c41f43af907e0ebc68688b10d7249643868709092e123c24a84b901a603043d488b70fc2228a458c79711750ebe3cb883f1a1a027c58687c7116202840e883ae91770b5418548b79a02228e451855a916b10cc24e48b396c62b743668b8c915f22bc57148b181b6037456648af8eee2b82456c5751149208e4118acd01ba2922453d25901fd22965a9877716a1228e7fa8675218d227e5b4877716cd0c2e570878115b90c1e183830a883308ec20c87cb0779106617f823d0831227618f829a91371b1c4f1489985de0b5456e48958b3e4322448ccf9104a127a447c49f0936193483846958c3e1a52446cdfb021a3592445c4a30dc1222607f8d0c910f019c035919c8b8317042e18a3a831b13fc443403d831a00f2443c743117922166ef810d1a79218606d886091034904150487f9de6095c758487d8eb21ab45e5487b84f20f448d1900e90f309e468a809b007e337212ccec11a660964757487790d63e9c3758fac90d71b9c37a8fa890c30374567412f83c604ba42fc07f217100ce38580330dc1216e06d80df13ad21262f38bb30041211e47b8bbe9087354c12b8d8290831e144e3483f8bfa20d63cb842c9047037c06d8a64903b17f4216456f8b8615bc5e0481790d649c2188c2f3026e0c4223ac48108ea35ba408cb410ef62cea407c4990082127a2d0c5a117c50016002829a843b176410e47e38fc629da403c5c10b862892402cb03100a2dd2024c2790091201691a8a3c9007034c4a748019002200c22f8b0890073b7423c8d3090033b24767846d1a5d1ff60f1907c84f709ec0608028863b) (ReplayFast.packedGroup 6 0x4f450f485b82121c22424c1711255113e27a844e9083155c5974807a3ce17f48e5842c8a4f1b0480e40cf81e6033a0aec6b512762f5c293815c8ff7032c4f88065025103be07791550fe7019c09341d99092076452347ed870a0882132c2651f8d0d2617983488bcb0e142f247df87da27a2186c3c706191f761fe91e88c530f3c314431b87620c6a3e4c5d512851e2e29a89148f132a0c45844118f021042209c6b1082511be2b0846e8e671f4c94345d78f92175a319c7871fa1162e0f18632809307840244547834603b2092c303024902f618180bc89f7162c21792d70d9e04d405884fb17fa19442a344fb8b162ff48c484fb0e651e16819906c8eef2c645e691cd215a47823a6cde50ab5076642488e883af075c0ec472784aa3a520c3d2350f6220ec0b481870e4e47bc61c47278bce4b8491a46d784c609846c1417982f226fa332c4d71651198e04a858b085e24d42e986b50cca26c22f7caf109ae2bba2a3cc91204d11d680d84d287cb19ec88343679d0e3e9429d8f9286930dcc1a4420d95521f641f24177916e1b343638984805b053c01681770a8e0832016c40106ce084c0a2802d0b5211d21f2c227046e3c421dfc213077e0f922a2c0af0a89133605780e301e2087c8e0802884030804266854286670ccc00385e48a2b405428a87f08bcb0bdc67781e5028d0a9e036918483cb079448c417f983e05f40bb817f01e6100404782a6865b0b8c4bb42a3865a0a8a2dfc2e105d62a2a2cdc0031ca614fc76c458f8e9a2bb2076c0ed1fba17f42168303239e04922b8c3fd04761afa076c303024a473c3c340af84fe03b425280bb015d15164c68127025203c410f45158cfa156a288c61b0c3a25f227bcfbf0dad138e83d927e89ab0bbc1708aa0898325b40b7895e884b40ec883442188ce3e521f2c20f0426428c64043bf9902011c44a410f807e043a17ac09707de330216ec94d14190aae477810908261e2a153c92521b507b6742853f1f15065e0348096824b02f441b80e9032e049429a848f105e4a2c4ec83f11f92280c4f78545141905ae94791010841053642d916680f3067c03c4125832e0f3c3fd80bd106e03a40cb8acf07e2255c3df87af0f7a1ecc0b7856b0a6a066c153874b04360aac16e8be9123e170c0a685350bfa04942c988a51d1605ac39f8b68824b170c0fa8125085e24241e592cf03da02c409a905d18e2452425284a30d621c9c4c6808d02461a1c081807109390b762f287d485570fc44ab87bf0f1e1ef40b781dd0ad6178429a85fd0b1e038461a85bf09ea24a449085110fbe13045b442a781d202f429a819b032e2b3c0b7856b0bfa0efa0cbc197055627d40cbc787017a20dc07482dd05ea2fa43c28fdd0ad62ad415385c311c2065c0b5884116a204941668aa685eb0f947ee8abf12ae1ef43d982f50f0a0a9c7918b7285eb2afc2b58d9f026a101c62842dd957e10942b583f102de2fa44ab87bd10ce1ecc2f082f507e23f744038a23079a4b8c42582dd026a02c40b58a891649109655f83f11fba0bd4597856b02de2cc45ae89570f7e1e3c3de81dd0bc213d44948c2d09822ca217acfdd167d049606685ee817b049405e894704ef4b6c26a41258f3602f605e8ab7128d038e09381250112087a05ec94715d2198c8e58837017a3f24071421b96461ddc59040e3a5b62b1c071848f123e242452285c307961ef43d981ed026a15f445288ad02d6227a071d2db01c505ae2f3905909ae2eca071c48f123e242452287bd0f6612dc070cb730eee2dd205ec83723961f8405e80e10fc215c43f6877b16e102f605e80e1905e07d205ec3f10bce07741e781f50c2e176452191d90ed6170c13b83cb0d3e1c6c3c48139096e086c3d887b50f6620ec40a883920b20824103905b0a2e145430180e101c605ac212859b09ee138c3ee82f5122602f23c4c2d116e1086e1e5827707e2077409c84b70f621edc3da883b0f9e2054104820720b6145c28a80e101c605ac2cd84f70fba1e2417a821b0fe602f45e78035051d29162f3905920b62c42331c947106e198c41b92db0faa4b6c1d787c5859e2422331c3af148a1f141678662948b290c1678a4482ab023c0aa484990921b343658a749093212453441d7852e075a574c94701d22ba447b4acf959e23da574c0e9159f4b6c3e348498d92298a288c5bf0a2113962728848935f039406d89ae958f0f5c3d3827d8d72464413e8826957f3f7455aca590f0a29da557c129024a019404e4aa58dc219b43864aa3824a46540944a8fa0b21ef43d98bdc8a8b1cfc2a244df89be2af241bc837155922fe0588a88832f15ac0cb9252906f20dc45f4a89885e31c492f9148906f2a244754197906e065a45fca8f117e2af2547cfdd157a1e14570429385260a4425c4a89a5b622ba540c627246503a60748a81249a293a00dc1c50396006a540c0e9088b11145754a7b96061dec57e4a4f96061ddc5804a4b8ad627d24cacb350ad22c924a3c94710390aa639f899481d3292c1ed82a907b603a2525c5fd17f610b2522c3db02ce20fa521c3db0f2e059c4794893819a1ae4959889293fb2b8c56b86f3156909f6386827d0cda1b824fbc0b104b9251e7ee87868fb343a45b444df8efe2b8a222c4450efe2c0a222c44507b6100c15442ab8efe2832154c1670f0d0a9e3c28a3a832f))))) (q (q (q (ReplayFast.packedGroup 6 0x8a415492db15c2053c11482a925b60f4c41680e914aa299c366834881d30f4c41683f30eaa07740748fc5164200941798c1724ea2a5a16dc1730e7e3722154c2290552176c32091568553008411482a90eda26f2154c5db22ae05148098bb10a6a1d5c0ef8b99239217ec3898504850b00845b74277804226ea114c229173e2cfa114cfc505b5086e0108b38829f086c5c785db22ae05140a782050432183441980a084373f143c4899e841b00845c2420580422e1a002c27907ae001448b41258eae162c0924201819a0d020fac78b0e5506ce3be8afc833309e41fe8647035e09e41fe86471ff608f420c81b30539061e81f870682bb032c0ae412587ae0e140f285e505ee184c677822881d3218407440ed9046228a010c0ed0bfa18cc0928fdd01da00842224125903a03b6076802114f64b6c09280ed956e03b2092c021149d038608484ba807b19cc1b4402181c200f4010879705c223ca01ec021007a20fa070c1f500430084092803d033224341d787a70ed21adc5cd871b239217540708187096e1dfc5ba4199807a008417088c4804300848c78125824a20748cf8020824b242401e82e10fa9008609287970041061e818884114450086010881c824b008426f812500420b3c48640e194461dfc51e4021a5b6008407088ae80433f1401040e1a5b61f140924021a5b6049448f88af00421f1c96d92590f8900862e1803d00421ef43d991f5240e48d4484848f01c21e9c2e1830300421ef43d984fb114a15a4272414185522722092c03d024a17f496d88d2824b00f43ea40e9935e2622062c067033102f61c880a0807b03a401e80bd024a031453d4125818a00f407480bd25b6293a05ed1cf0179031606280a1007903161b78125018a00f40fa83d50fc2472c3cb85d90c2e23cc3b583c7240e04dc113871b20150316092814123ce00f41c38187161a463c1ea8303081a0eac1f188f70c2e08044758237040a0834893800f001a023c0629236841b080417983c70b86179c0ee88eb05360a7405886bd0d9e1ec441d820920b208348d5923d11562d8a106cc4b1181081616588f284032c8c3bd8b1e830f03a43cd414183ea04961b78303007a04940a0839123964b6c3e987332402247c484848f0f8e170c1e38227240e04dc93485e71d3a1ec43da83970c0220ec3d787d7041206f418980850e36229488a841302c2227c1378e3b1c7213248658e36828300f496d803d024a49f41b7830304360bcc8e587d30e66247c4848227061a3a7407086010afe3a7a092c03d01d209da053c3c5044e0dfc189403d8bfa10b401e879705be243201ec5fd085a18cc7ee8b9f00a22bac511871b030e27d490387b50fae0c44053803d1609029e0c389f50bfa18cc21680e9166a178c5cf8a23014e05042ba8b24807b17f4319842d173e288c7ee8aeb030e27d490387b5102a04dc0748b350bc62ca4028871b0bb21ad45978161251a44fc092803d1032145c59284f30846225425a84b9094a031c10f898d032a112c2af849d0d1213aa0c3cb2901d22cd42fe842d0c66059c1cf91fd14b2296c5cf8a230b861e5c48686b5030e2cbc05386010e522af45478eea830f03a459a85fd085a18cc0b3839f23fa296452d8b9f14463f7457580510d6a48d40c381250f622c9441d858520b22af4155870d09fe1c442ac855b090e2252092c4d70add03a62fe80e9024a242c31941f7879a1d4c0b781db09ea04e473192e30f6220ec40d85e904020812092c0e9100e178410681250c2e1f8453d856b101207dc3bd84dd16d107de07488070c2e08343f0812514f607d41f883d5050a07dc58f42858b86151a106c3f101d2158c3c0877b041a4b7441683d506160b44555420d87e203a41068ab714f508362b1877b15c60fc40748b2303ea083414288f6841b0c0c1ea8ae324b2120c08092790419158e07483f10ac620b41ea81f48ac703a458f86f31719151e2b58848896f158c2ab43f181d21e1a1b9c3a125950a161b9866281d3180c074918f01d2180c8cf80e9100e0a142b5891f0b86151c52788490436033c3e3816f12590a163018723100e180c07483f9123e123c484821b156e0f2c379917f149e0e8c1798b8f12220a143e340e98c0603a413ec3d104f903a630188b1100e1aa42b592db01d2170450c8837149a170c1f8816f16ba255c3de87b310ce12da2e0c6030d5217bc0b7880725b615ac2e088bb125a284a45dc603100e4b6c2e08baf123d17be40386030d5215ac0748839149103a696d88b101d203bc48f89090142170c5e8813706de1ed439987af044e06f412a826f1d2a486c75044b78b862a142f78b0107964b0c25b92cf026a22fc57a48b1956e0492354c60325b61aa241cc2cb14811aa630186a90e4749f424746a9921214d416589fc8cc70fc43544603903a3f7440e86030efe198c2ea8b9b121a1ad4166872915c5198e30188070efe28f4581881d0a6a2dd495289b30aad180e40e88070bc2198c5258a231162029e2ea86b50ece180c592842f1f7e029c343870c8ccb24e445688ba8cc720744588663103a22c44038a230bc214d44ca8b250c0719942ea86b50ece1c8c2e18b9b121a180c41c87b30e121c34967866d13ed1e2e3c58b40841f11448b58071041d22c640e88070a6a176435a87670e3640c45978a2309ea206457548ad826e) (q (ReplayFast.packedGroup 6 0x7d22f7c77d16a517b637d8fb08bd3152c05e45e78bee1ce22f1c3f525bd0cce1bf8b9682f70bdc19991ba829305ec0a491de840f17cc1fa8df5040d178612382270095176e0c1926f06e117662e08c0a8bab30142d587388b870f742dd45c18c3643b227bd03509ed05c60b7817114a1169e6048b9d034a30721dbc0a50d3e30ea1d2c3a522fd0ed601787cb053b0edc1d280a50d3e0a7453e4331876a001c198459987a232121cec0e907390bfe10d8277106a0bfa2c5c64d0ca61c32157c183061a137c0a9804b055e08122c2d28f217515d643588770de21c047db456f9e1a09546a3456b98e64a522b4c0cd0d7212e22b1c495008210e228cc4730a31155e0d181e724b9151e2f6816f0c4500860108a2c8a8300843554415804210521aec02106b9146601089928a2f008458e439d80420e72282c021185113fe0108c7e89f7008446344f38042260a278c02114fd13be010899889d7008427844e9804213ba272c0211401137e0108b7689bb00844f544d780422bca267c021139d13160108a06896f0084543448f8042285a241c02109d111de0108ab888df00845c1444f80422d7a222c021171106f68bd81350c1a02842b0836f037910a603a80670939104e1318261177d063e07a818e87e31de451e41998d3e1acc052819887d306bc1f0c3b905890f763ac875b01190f5616b82d313350f164538da0875f01ac22a43ab80422ef21ccc02112c90dc60108a3686170ff44f384cc83b7004c0d9c021082a10b2009c013170216745bf837107a9004e613801307320eac1d7830b06e206cc0ed82e71719076e37987550bda0f9c0ed85cf0efa182c3068b63163e16a42b085890b1a0ff45b88b4f027e13d42e392350aae10f43d887b50e3620ec40d85e9102a1dac3b38bf1040e150426784c50a320e8435d81690e763bb438c892706d906ce0d98b02861729e41b8830a875f004c1cc8371075e2e341688ae2875f0a0c3be92fe875728f41b8877d14710e6600983970732489431b860d069615842c483ab16e62d9c5a8813f087a389420381cf1d7d0e6691286a30c1a15841cc83ab889e036a1ccc2cd15c10e5e51e87791475082603884ec8027004c1048b8f0f06082455487d317190d0e1a1862f000508462e688828413004c1048779154d08263e9817880270e5c1cc8013160606cc009c021082a0ebc1d58021082a173c5ba8b81147a084453c83e70bda201494487b1164620ec10480d90026233c5714211971a2e04108894f0b4e11440808ae316a62da43ec843d09b23e421d7c021082a0ebc1d583c507ab1df45bc43c58efa17ac1f48b7114e628e491a86f30f622c7c41d820901b2004c8b743af804210542e785a7075e3f8c360852710061b7a1d7c021082a0eae2c48bd287330e5c554877d15410e5e010841506e3429c30686370b120d2635a8051112a1e4c64041f98ba2006c8cd87948127006c3ca809303f10c4e10d82eb00420b7c4b94303939611bc181847708e63e12181c47f1ef90bfe0108c888417008454382e1133107ee44681110232344a0fac021169905ce382888082a7008458d401b80363f4c074401b80360eec0168153244a054c5cf802d0366054c5cf8173005a0bc457f4173805a263a0a9c02d15d505162fb8428805b006c1dd8303003605140a9863703ea00b40b9820b0ef229dc0fd8b208417272417280d5155105ce582878b133a29645a08b29164a05cc2f680dd087a136c5ea820b0b320f720fac145173e054e00d802d02a607d43be8b1f03f629ca0facb8d05e227220a9c53503e90516181801b028a0bfc0a9877905d627220a9c3030036051431b81530a6a0d2c5948b25087a1cd43fb8ee285ff271c1758b3e82f305e417f87830ef22e3217fcb3b0eea2d020bccb8b171e1df459f414587fa077c1f091c71e6a48145cc91c9028a194439b82ff0c8e09fc014860d219a33ba0a9c58902a617448df81790b524282181c0210a6a25948ee81f983f21d74216424780422a7a0fdc37103f507e6106802104ee2e7c3b64183804229c200dc01b03063f4c55681831fa6006c0fc824707a629345818af1105a009457341f98306006c0fc82d91fa62baa0fcc1831fa6006c4c741838036012c074c021177a26ea025c02115f5006e02580990035036e3bc8b748037008406d875d00960c0c29a842d24b233441e98bb1174a0e1c00d873506ba0aa424191731b323d441278f3a81b7012c04c802101b62e7c5c240db80421db413b80990097012c07480db0ef229e206dc1f9009603a418986a301b61de457140db86061d7439a80db0ef2060c5ba4313809603a43bc89c883f303a43ae804b080610b20c1c71d0ee1012e0c18bb1009629ac07481831762012c0fc896c8097060c1e9882d1762012c5698b5716ea0094589404b81d2060c5d883d3105a012c0fcc3030eba1cd407f871d1046377a025c5350e960c0c3ae87350282012c4da897f134e00944c8404b81fe1c740258e1883070c4c52c4179a1f607e40a981790732060c0ea80690db90c4e4b880e920562674181875d0e6a1fdc55e80db0ee10c4601080dd01b62b22186c02115b50aa6010921681d303a41548ae081d303a416c89c705532e7c07482a9061a1df456e430d95be0bc44c5430b8efa29ca154c0e905b208a64e4877d1381053e010876c81d3) (ReplayFast.packedGroup 6 0x178c3f146cf8b8a1fdc1dd8fc515a60b3c54c45c581b62dca286d1af06b900b60b28b7306ba309c3f186f3020a00b451885c90b8a1ef43d985a30a1917165f3927d1625143636791f501622a642e68c5283ef0d740b2871d03ee1fbc3068545014249f42c18ae106de07240e88b2116fe08dc390812705e61f8c06c87de83ef0d740b2871d020a14340fb8a3a8a1b1744016919b16fd07de1ae81650e3a48d43d8883b184e1f8c0decb670b662e3a0b2d2250fee059457889ed037a2864580835d03ee309c3f141f78c1a158457a85c50be207dc464868a837b2c041ae85d1238a2c0c3458af516020d7461387e315e20fd40de87ef2396151c50c41bd8bd62bd42b385c524a607dc3df8a190f5e01fc0de416595e205941ae8b010a1a1bce8d7868a8a1b1ccc3f1835d0e6e2c0a0b2c35d1602263c28681650ba2006c8cd868a8a1b0d7426d863715dd05964c787330fc6286406e835d15ea2c046ea907b10e60594713850d1dce160c3458b0306ba1f8c57a86f30e6f1cdc2a28aac8e6f009493e8ae68de7263c2d980dd0de61ef46ea8ae70f6603fc4b48c0315091cce613835c8d8f2bf45c5871d16e1082e082820a83031cec15481810bf232542ad43118622060a355c30d059e091a34bc3ab0095082e175820a8c8f17e434b447d84f2029c1fc864723a646cc23e8cc88c8f44cc0538391019a227223ec08f023a21ea235d23d09850b7630382dc884311ac23e84210e6e35ea2f6cb8d22162c7a2cfcf010dce17b22a2c3f9014210341d0834f1726133430685a90392073c09944b5a07640f221bc77115090d86023812886b739440d28e2486b31bbc746434f87f2029c2f4422f8eea29da053c3f91f92029c1b0901b24fa407c8cf80a1081a0d641ad834f07460b0415f8675172616a42cf85f5096a1424117860d086e05842c3869120d910de0998811086e15142c84437886e14c2284c61f25ed12d6540910087370afc4d182c2835b0f740d64361819e472c1998613014e49f43cd83710e7617241028183098a17cc1fa861525be1ec426f886f0e861d143b986c510b50cce309841108dd0a3e1648e9684bb012c1bf84c48173238c12a88de814f02e420a80a7041902e61fc901b017209741dd8a3a84bb3f24050836f070e45e41fc901b0172079c53b8b0114162e3c92b81370be60fd43c18aa70c1a089c2b08e1f17fe05840b790b316fd02e67e480a1070e1ccc25a825d017203c43f987c484bb172c1fc90b3140a27ec4f68a0d04ba1dd4305840d233e183450483a10eee277c2c3822713f20d2c74e843d1e5e1b54147870d21be2252147c70502123c84882909484bb0fe436286c7141245fc38483a30c1a1c2c32482c10b0e240c34841b98b9e105205cd19f216645e430687830ac2161c1a585c906de02e40dc8a4d15f22bbc0b78085040d06e61b78137037223f45378a6514c2021421e8e3710a635120dcc1370b9218540dc87b516961ebc19940b994f22c0c0dc8b80814f02841c384c5019e3f2402584110e6618543d8883b030608148f789a902d203643e2878108de08f4050836f0e660f342e48fc9009604dc30a87b50fae1edc3e784b507fa02e412385e1014e49a438d875f07360d8414783e901621ac412e40b9847a0ff413c83d10172191c3f48508896b1ccc05084b50d560a147e4875d06ba1cd40f3838702c204e471846ab896a3f243ae80a10e6a1ccc0f3838702c21aac3bf81371c611dfe3ae87351c6204e457a46aba33e12d439981e701420e1c7e48161079a0dbc30687830ac21aac57a8139176e098470f46ab8e3a04dc3bf8e1e896b3f243ae80a10e6a1ccc0f3838702c20ff4262919f0b9a2e4c206860d0f06168c8e285a9074616443e5854515260b044148ff71ffe12d424986ab15811cce1dd873314721dd451e473387763f243998a188f0708b4856803f02511cce3d3860d07fa10341d187830776467c50891790eba02841c38fc90e6617345c991c50b521f2c1a58a27141e28ac51a89d1010a10f4113816f1a8a39943eac7b901391f2e15585870e6a22f23e3ca8121751f1605083871f92474407887808f4f472c1b8479b9f92012a3c4c2c900151e1e16488451d411e0e1fe91a48f030ff44ba4447888e3984275477f9532089c57a477b8eae05e23aac9c10eaa2672332c665115a28523b8c137027a28c2311cafd026e188a3b6cb510ef22d4a3aac77d13911aee39a8161063a1fbc72044f39eaa3d6c2308d64815702ac01444d78272135a222c7550ea61112277c50509de0b4c279440b8d76102a3b4c68d126a1a4a3adc38116751a7634e84ba8e6f11f42328d8a89033a74955927b1aa511f6235842108f6118c6be442188fe11f4210446b939a3694240846b1f191ca63be8a3c8bdf17bc5a74723891a4202389c395120202da20bc6bf082d1b7619c82f707251b36859802308710cbe1978f608d93124434946bda1863f8a35bc5390a763a3a355c75f00b11aa672c8d39034a38b20d8ce5b034a38ba0d5c38106f22c120d3c1ab034e06940d88e54834f34d40d38d1e8d472b343638ae28b47168c734466383b61fda320c5a3228d18ce2e69141237d18be52f843d14c5188e57e813d145d185e2e78bf68c2710541064603882a180c3ba820c8c07105420884448c031b243ec45fd922a1e2c59b45fb984e))) (q (q (ReplayFast.packedGroup 6 0x25620f3c1e70bb513ce3838575138113960c6874320ca47dc252819489bb173436640778cfe01dc2fa9022896b044468544b385ba348224ec2eb0939128674e82611ac905de0bb88b70d96262a24ec2ef05aa2aea24dc2d305da2b4224ac0670fa9123e3a5843d8bda000a1e3c1db167506c60d88d3a877f1bbc77640118022006404e439d9eee1bc47b24399a36610545e986bd0a4d0e3e24a869286b322cc30086a286971da4154433b89361abc05943138cfe19cc1f9430383b205bc4544217842e38aa00fc01f0032040a180c60d08290aa618184a101650a2e38086eb1ed10a2670b81aa842f2dc409c8a38842b295c0b78b3283ff125c34941bf95fa0df459d41b59d7e373c27d8ec0833b1bfc1ac41998ca641d20c8d113220e0afa0c5c43d0165061e09b83ed02da2d84971418185c2091a07ac2790d66066407a8c3c82fb100481d84b506960cec0c84151834619920a2d123030d0346068845081d305044dc4021804212ac25986b101d202cc0f08c27073217e4477828b0555008607480b3019e00840a2911302a249bc068807110164b120a8c1b3028a008407480b3042a03420a2c0e9016600840a2844b019e4054687815102fa060413b83ab072233e20c0c4490bf207842e685810a02142c2508217086212a42a885c282fb05440a280e9016600842fc848b090e16842ac8169019e07fc0be8c2704ee184c1d5825d0bb613140da804a82fb17e4067818b237e034c1894151804217e42008552828b1c3c3a581450bee0a220a2c02101d202cc0688019001a05f410b40d189da3cc48114021804203a405980cf080203440a2819d030206ac0d985f70b9a218c2ea90a70e96084c07a81bf054a0a5c0a880d70c721aec146c00305d617f20a8c401042604c407480b303c205447e08735074e0c0446c90eb09460fcc343868901190606067840124de44cc0c0419d828a0084067840107260e449378639030306041df414581a200840a2839881a3008407480b3019e100421980d101a622541df819d0d4a06f406782fe804303a405980cf08020a348fe818b08660344021849b0afa160413b86130eba0e3c13b83ab0e6a0d7412e80211c810a3601d818a85170f7493b42898552000a0c0cc0d033a035a07bc0f71b5e0a2c6da40f785120a3479640e9984e033c13b80f708b203a41a58181161a0e3e1d58390830303a422c834b080203dc8fe849c81d303dc200839d01d20e3c0c0800324c20e3a074c0cf01d10e7630980cf04ee03dc1d5836f037a49bc3ae8459078e174c247874b0739123e22c875d24de0f1c0ff848f0ac209dc2ed84c5009617240408bd1026e1eb224ec0cf04ee0eac1c7439d8eba134c154849c81ef033c07b84dd184e06f41ce44dd81ee309c0d99091093f054c26283750095123e27c85f90aee15543a48528878f175c2ca873502c20d740108e4681ef116461386130eba139407b834b161a10b207bc3c7091e127c07b8459019e31e46e5803b091e23fc61386130eba12e435c84dc89cb033c2478459013d137648389510365135e6d981171ed9133e4e389c90ef22672247c49f01ee116461384cf091e458481f870a899f133c89981b2899f033c13b929b1faa12b693781b2893f100443181b3093e2ed40de449f8c8e1164067849f176a4b6c269834b05521d2c24ec44f08b2164c21e849d1f2d127e067840110c60bfa1bbc86d053d06ae0d5837713e9123e27991f31ac2119c7a94085810a02ca210c49f084202ca0bfc58b087103ce03a84ec819f03cc093848f019e10040bf85e8893b1504262448fa2f206ca1f9c49d100202ca1e3cebf1d82119476141f589923b820f7c69515d904fe35c870c816702cc09f8b2481670f1c0598a2707762b0c1678fc5152102ce0fa83f3169e02cc5489259091e2d441e685c9078e2d140f780b10682173435c870d09761c24336888a8167123c5a883cd0b9207d41e380b3168a309c0f7cb5314c207bc86c85b2891f0fcc96d8b4e87e70f1c1f98b510f2e0ba454843f38eea2d4a1e3c9a503ea2d4c30685fb14c217cc1f983f716160f1c2fa85832166471485389f9169217445a88635144d0fce2fd8a6116a607d42a28ac307e6407c80d854b144e2d4457785c9091e2d2c1e392df24fa27e2247c8c903e904fe0fa85ef0eda46b416f8a908043008426784dd027e1392010c02109ae123a235cdbf1ce639e427d8e74882344f486243c78e96000c2568b52841b053c12341f787a2490c095864908d5053e0a7820d04ed053e0fb814e841b02841c48415041a10443e9846e83ef07dc8cf830c83ef49640fb8613040a060c61092570f7a1a6c41841f79f8a0dc20decb0d07310596359822b0e5e342208dc3cf1239036e01687330fc500b60b2835d0b8a00b406d871d023628ec1e38e630f6220ec0de411b834607fc08285d122f640441dd8b6701fe208c0588043171e16cc3a787c11b761e8c0b7811b16fe008c5a840db86ba2dcc06d850d1462178c345402d83ee00b450141f782ca1c740fb8a0a8b8b1fdc2e281650e3a1fdc16c8ae107ce1b3c3de87b3246a0b9451d80d5154d1b3e6008b668bc717448e2450d96e6036c345850d140605941ae85c917a21ec441d8b75184e1f8c1fa8c0116ad036e5b985e301b61fda2f1cb730d9e28c42e48b7502ca0d740168c271406) (ReplayFast.packedGroup 6 0x44c6f982531bf9044e035811300ce01a408281911b86381422e853b1c0616f42e285548323118c6f782531bf1044e08981911c1e118c7044191867a11a470241139c1a381c2328e10805b00b444c84e9005a002408280a10712028c0fc80ff01f246b408990b30a09044e39a80db110900de7fb8438805b02848cf80a309d20fe480d8ff1024a06440ea802d006e044c540905309d2406c7f8863703dd044e2e58f090a5900b60c880a307f2406c7f88735005a049400481051a7a22140898c9b212636aa0c8c0a3041e0fe480d8ff1020a070419581910e6a34f44428113249636aa0c8c1c109d204940828190865713a41fc8125020a00b40c8c3f9203645fc85983a309a61d2c0c88342805b406c7f880090fc60bbc01686c6841f13a408281f8824b04942c684e8824b13a409280a10b0604942c481d107120e1c004850507f20bbc041901b0e6a34f410786c68037006c3ca42439dd211e4765417b9a6e05ec69841e5820a22220e1c0ad015240320a1c14307d503e6082929b01f234320bdc4651a65059e258870c824b059c27485830386059c08284e90b06024c092833500124a6c68690e121460f5c146817b01fd070e1c2828c82cf13a42c48125066a059c0418d3c82cf178417582ef05c22a2c8d68b3a824b13a408285830b120cd4004812509aa25bc1468167070a079494790bb0876070c121832b215d090e17b810520862eec439810683cb0bdc1c28cef020a1d5c1ed81e50bca410c62c4167a3fe1cd485d81670eca1c32092c589024a1cd48d6849d04f2499a092c589066a049424e91ad251e42ec121838507ae0bdc20890bb0bf1090e94782430ec504962c18589024a4a3c1d681c903860cc43f6828c824b049414643ad8b060a343f686e90eb21d1a19ac105039a071c0e884e90b12160c2f183310baa0cd4861928f217610ec1eb85f910f20eb42f745f98b9a127435c8c471f7e1b822f7cfd9051910ee082896f051a44043744335820a0cdc19a8bf51b3617bc1cf83d7087517be8dd828c8bc713a42c48009020a175439a85e10bc63f846ef45e382223bba2f0c2eb0fed175627481050baa12748d6896e8bab13a40498583001204142ea8b910baf3f8483145d5820a0f7c43c83fd0519170e0c58b2889f3136c27c436b84fe09e406b42d98e2e1d1a107c02d0fc508361b585c280130414106820f1f9e17542eb858d0b06002439082d88bab175c2ea820f1f9e17dc1068583192a0fec16c45d78c32083a2eac20f014217542c1900885b31d2c4fe800305b217f2282c2d513f9083e106820f029e1412107c6ab041b175c107846f05d20bc410645db8bfa0bc42f6420f880247f47e7828d0bee1a9420091fd0bee175c107869309aa44cc0518c950841175e20084e90bae18dc0508ff1231e028c30487350106036c69e45d789d210048fe85d59f9e0a363a5828c8ba7347c29f8d3089d30bac170820d841a086a221c4e9088517162fa888689d341fc27440fd81fe03f403687208b87213c1b44595801a10e22c9c353064115ae0e881c70ad5162e8408bc3024d0cbe7628d3b0352396a18cc319065e3d7429f8f72865f14ec197457d925e28222bbc7ef063a15b639a8e308a2b066c3dc909d177514365d6830900b6403227ec50d010a2eda27cc18b1db113364129177180e0fca009c583002511ee5048a3916762bf45bc813718a10f5605989c0855f089c57540a38146038a142c49d07aa25e20e5c2eb043507162848aec81c7038c1c381b281c7074427c8277012a10540d9814f071237a40e280e30e6a0d742f084df050a11ec79940e3838a13e413b81b30712023c0e881cb06de145442684fd01c603ac26682ae8a2b06cc0a783891bd213e413b84151502331404a81ef8f8e41b20e2c4f904ee025428a81ef038a07443a6451589f209dc0e281d1011214540d98389029e37a483645659e86092c79244f989d6053c0c044eb87560e3222cc45909d513a622c84e8884f1164213442b88b210aa221c4590885120e22c848281671a0c059447988f202ca041c0830165136e26d80b289b3136405944e789ce02ca239c473016511c623880b288ff15b4059447b8aca02ca236c46d016511a623480b288cf119c059446588ca02ca231c4630165118623080b288bf117c059445d88ba02ca22dc45b01650e7623f80b2867b11ec05940138806004a145c4f9067909f6145839c832340ec0c84201840209f228cc1511271111e2388446806300c428c4573834624020bdc38502f5158e20181da831f063c61243d585aa0f5218dc3a10635024e0828092816b06e405a4559a14e1052198c3a70661155632685628aa7309c30143eb8c2e1052043c0870829080e1f5820288330ff420c45518792205a2a5c3dd13fd150646883f28a532da43bc8b668a4f28cc70e8b7a89e30b7c16984f0803f265c00f815e8a1b15cc05945018b7a476426944f98d6e3a2429f8fb486870d0c42843bd84f20f441fc83bc867b3a047ca853d1f3505de0bb89c085b709a472b4081810202ca167c2cf141a13e480880cb24de17444a983bb238a25544ad80250f290b3e80880cb24de0f4c167917f02990b3e7e2926f05b6274c1dd82cf13a90b6e50684f9067a4044065926f0ba20eec8e280ff0f2a066c3a582da89f33f1480880cb077623d44ed89e1059e)) (q (ReplayFast.packedGroup 6 0x90412e8391188500760e5801d24b2060200ec4e9039613140c087a9003a1a5c1b88613040a060c1f68152803b0eac0e5926f033a0c4408280ff003a07640c281e70e6a2ec40ef41e7833a13a426281cb003a0c340ec861324de0c4408280ff088a377c02587610406054a0efc49f0722373a0ecc8f5039506761dd81ca830b079c0e540bf86f2294a00ec75d0c26400c8e484ab24de04141e9840d07f203fc1fb83e301420c9c2ee876b1e6a19440fc82cf0c1a1ad4080836f026a04140ef85610a4a36f4877924f20ca177c2fa87951a1a07fc00e830317fe076200ec0bf003a05c474840bf8bda0b740ce401ba0261f943f380bf025a1d3c01481850035141608384f289ab1354171c97705c62702059c0b30d8d00f63488aed00790fb62f988fa86eb0fb45f742858e960a12101c2f306ea080a23fc47f18a113c60b78206863f0f4413c909107f20c7c3d2446fa0b2060a230c5f102da37d482d42ff85fe1ea4230818104ed0bfe17f84618366180c2378fc9019e0c343e982cb048d06de2b385c7027213d42f5816f07ea107496f8ba917e61ef43df873d0f66204c3d7878f03d6144c0db85430c8a00d4230842b0f1a1c7a277c3f50a8d13ae2758300897b16342c08a050b1a12f4275c6b50b460c24248870c897b14d4012802c896f01c41f944b589620d92257c129095b12c415444779cc210aa142c0e90005026604c84ac845308a414244698b9a447a231c4af0ff9117e231845f1f32116c7d3445f88e2117c7c744639f0e3dec2328f8087e30fc4765445d8b9a03f405680a90979115e05081788877424c43284bc88231b9c77643f19a66118476c43df9a5e119c76443ad88e634e21c6c6230d8e39221c5c7031c4d0dde1bb91cb16690dde8f383678b3a2dfa1b2c70b04120fca19ac3a3073e3324162911b13cd0cc626584c71ba50a0e36e839484870a0c1218d2f08e234da121c39d04850cae6968ec108e63af2121cecf08e6090a061c5d10185069e9088075034d0c6e22b911306c90c168c6913722d62682175d197066e4a3c34842d1870213f2146c46d1a650a0e1218d3284cb2bdc09c8a1a841f37141f88a2282fb05f41078ecf08b63b72107c47108ca3b22100c4f108ee0b2c25b4191894a2a8a0beced91d96117c774402582fa4b6c0c88025141506462628c2713b1009626282cf13a228142e489fb141a06447e491cf004906460c880a113f628344b083910b660fdc3de92570f6647d44ef419182fa08040c8402593ca00944f74191869e277c16589e4831f1ae40668c81172505f626281910e4228240c7820f12c205140be420f94121514306810111361c0c37f8fa903fe04a406689de831f1314504818f0a8a0b444f2418f8506063c504419393ae049a05cc8b901710646504855303360fdc80d915c831f25840bec2e913bd05361fc827907a2183c90783a510e63f9c14d831f234105163cb8145233e00b20a2c0ff029a0404506857d1bb904361cf90f481eb131c2648dfe8063046437d80308127199c26386f10885012608681111b1100b64a089f4802b0ff413c8d1480130bac1708a8b05d6072c01685070126008400481e1002a01240a291ad01ea28947ec8161142a146438e91ad0a0e15b2024c2ef05d6072c049817d0322064c59e85cf00920f7c0c74193a35a2cfa0c8c6b902fa0bbc17586c1167905f604981e100421d740be8fd901ea05e20bec02d039605f417585f715d62b143da87af0272147c2b091be831f0c6c3b7417d8396024c004826500420bac17089dd0d7218e4401818e805b0bac10d802d05d600244fa80930b7e09e42fb80210bce05f40c8819312890646082807f05d616f40108093041e09e40be810500120642107c1e11fb21dec07ac3ff074e1d6407a420b86ee12e207ac0f51795075e26d8d788323027c1ca85730b86358a0a2c2ef144100860eb802109fe05142758dcf02223b020a2c02109d6075c0a282a5051905160eb802109fe082c08284ef028a3f6c27583c4828b13fc082800f001a21cc002838b24c500860eb8105028a00840c88d0f041d06460eb8393032107060e0811103db0d9c0f6853d0a7239fa0e0c1c1060a14f429f8e06860b1e746e04191828a019408280210b7a075c0d581908043088c01041458042088c0eb83930289099617582ef13e505160a281050b7a075c0d58264851b06ac0a28ec083231d2c0c88e0102223db2132c74b03223db2107c1d703560e4c08285bd0e96064426b41ef860a39120ebc28d0042088c27441c19c16384c29d8dc883230bac3c54145a5360514686812503ad051608c81ab1a5900b61758b2e8043044c0c88d0d03de01c4082814512de07040168393078a02a401080fa83df00b41c98191038207520a2c1c1032200b40f7838b0d7234340ea8071028907be0c88d0d038200b41c981ef188e45840ea41ef83820644016839310b21a4433881d59d7e3b042338d2c838300b40d54191820a00b404f411385de0bac59d40dd896a348a04dc07b1a19024e17582d5157900b6049802d001204142eb4093a53600b6082809b001221cc04d8105024a03740eb809b0012041409280dd212601c407f802d0126428c13c842100da1a4c1c686b904c9037601d8c78813713a401681250012041468680a30076026c08982eb1652037452c411380d2) (ReplayFast.packedGroup 6 0xb2c18682cf0a0e29241fb9257107106ee1868273059606ec10381e683770c3413982cb03760b3c283828704ba0f9c0e5820f07162cec52c8b2909b22f12107c30d04e60b2c0dd8b34840f0c3413982cb03762cd41078273040e148418682cb03762cfc2c5816f1652062c7718e510ebe3b7c25891190251083e139830d059606ec16789f4840f09cc18682cb03762cfc16789f504e60c3416581bb166a0c3413982cb03762ca413982cb061a162c0c58ed904e60b2c0c5816f085a0bcc05883090d3e0a1c330825d0b520c3416785070b163944764820f08e61c6c6988bc90a61079e0dd8273059e141c52c41bf830209cc3fa90f1002e189455184b103cd06ee143825d04e60b3c0dd8779037e072c1f38a0a837f06ec3bc877d080609cc16785070ac20b342908405037e2dfc0b78407010a081a0dfc2730a420b3c1438561105e2f943b386b5037e11ea202ca7300a229da0ddc28704ba177c13982cf0a0e10b40dd43e78d6a271402841bb859e2834143856116d22e0453c818b02de4b2420387bd0f7e10143d987af0f1e06ec2a1866100f6165c49f8a3c859b09cc167842d0ef20b340e58beb14150b363bc877d04e60b3c283828704ba177c1f3858b092a2dfc5bc8399153a0b344e18ad6892b1de42018273059e062c76c84071d923afc2398d31092a0e54728882f02de29da1f3c2cf0ac214a4532882f17ca0f9c4fd8b5b15e228ac0b7813706fa2ffa1dfc47913ae1254093438b871645ac0d185070f72143476c818b16c60efc37f88711dd11436139856102d2068c381850d0d263b741ce90bd1a611436233818b14c62d945939285040d0e2e139850d08060a1c12e85df22d6068c28387b902d215840bc882f17ca42a4289838b0e521df409b8b028a27100c51c8afd037e04dc609862f1c491436201872c8a0f09d4139825d050e1642207cef91dd6119476f418987fe062420744ff8b160fca276c58b02f9114e36386231c890d7e834835f024d0c1e22989c0849f105418441ef860e07ba125cd2f1d5a093c74c420388b239848c540ed840609841258d58809b03b402644eb8c9a1112274c4d909b6270218fc225063d070e2fe8002803b070c00e446988d2007222ec45d0039137e80c801c89bb14dc00e40c38186007225ec4bd00391316275801c8027004c00e44b58a1a007207ec0fd0039063e0c7801c80ef01dc00e449f91920072184c309003911e62a2801c88df471400e444f8c660072222c4dd003910b62d1801c882b190400e43ed8c6e00721e4c61900390846108801c8447088c00e4023804600721d5c73900390dee295801c84b7096c00e4375984e00721b8cb9300390d86612801c86bb1c8400e4219843200721a3cbb500390cce461801c864f26dc00e431fa3360072188cba100390c3e8d6801c861b42cc00e42ffa12e0072179d00d00390bc62fa801c85bb15ec00e42cf8b120072165c58700390ace2c1801c855b160400e42878b96007213bc58d003909d62fb801c84e7183400e425d8c160072123c605003908de2e8801c844b173400e421ba37e00720e5ca09003a072c2a2893084131bd477442058e460806104812683f3007433c85cd12961a7404641ed85860334814890f07fa1fc20efc01d0b9a19b427b41cb91361b8c08087031dd907067418e8709f637220d9c1b3038236242388d94838311e42398faa83673e246bb839d1f0504b6232846d1b1102ae0968593008602aa0c3c01d22f60e0c18e4183907a00720abc57306f505260a485bc82a701ac276414f838207b438089c0829305043a5819b0bb639ec49182f102e105060a0891b1cf503be34c801c81cb444c1f940e382520334619401d803a0cca064c06910b902f696a81268097106c9248cf8803b007413b81df0366012c07180c906e2054c07781830c262adc262816d0a2e02f4362844f16c2416c3de87c10f7e1ecc3e887db109602c4969831f061a039411b82b3068d03261e780c881c7091c0d9804b239e0b2c18640d980b630cc386404b83be03bc0c1851703ba054c0d980bd0d8a184c00e827700960bcc10083710b92061c26280a1029e038c1b782470f06049c09482cb044e2d0c054830d22fe03c41d080d902ae07e438d82050396137c2bf81490a5e011c40842039a92095478741f987921d4c18782870aa1036620a835d0e6a2b0205ec1df0c26080c0d9870b0d021c2405e91cf061a45dc15681b30bd2131405e84ff02a603bc0c1869f01b2089410d871b03f20dc41e685c90f760dd2112c153098a02f40d991cf061a08dc077818302da1fe4726421b803a09dc8e7830d046e131408a822500b604a403d837504e61f343df40bd817a06ca101c1df01de060c28b81dd02a606cc00e82770e121a7c38586130ea62adc050814f0096038c123812702520f24179923901620b2c113830d0f3e0fe413a4201836607e600e91cb04ed079e552870883bf06cc7e481b307ee007413b80a7061a012c80f927d06e2184c26286150f62113c41d80ef08dd07663868127096a04a20e5c9330f8506f63868763230e41b20cecd4f0496357a0c2c181255103be0d98bfb01dd0606020836081df007413b80cf01de06140c0830d05a6086a0c2c0ef082a053c216418185fe0fec1c88ff281df007413b80cf04020bfc0de801d04ee1e0c17f80cf01de)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c349864d0d2219b433982cf0376027c4138bad12f60b2c32686910cda1a4c4138bad03760edc38484b10a42014433985230a3a0b3c04f83950506056c08a9299074e0b04253827501f2133a01bc39907bd004e13b82b3059e05540e78013006e0614050858f00061ffc2fe40378026073c1678277006e02240a3913d20ea186c3f8841a828f09dc166403784ee0acc27f8277059e073c0098127007a186c6158cf88027004c0e782cf056609dc01b81db007b060421c4037802600dc0e782b304ee00f409481270a1213fc3298271237a1c1a01ec61d0c36004c01b81cf04ee0acc1d7817d0ca61c1c37085090615004e0e780a102aa0b3c1598277030a051c0e681c7007a192c8cb864f03a6076400984bf038a0dca0ecc7f71e4e097c7ac41d383722e9a0a3c27705660d7c167818502aa0f7a01bc2770d26073c01b882d07ee029c1d0814703b202240e38362828f20b416782b304ee060421c850906e6071c1388128806f073c1678277041a44f40c086df236e00dc09481270412032c05d8271070a074c9609293028d00de1678277030246dc36f913d0566073458783370ac600dc59d420d839e0acc13b81db83b2071c106817c83b30acc13b8129024e0fcc427807108aa19ec1388368839f07440948127059e09dc06680c7039e0e241c3822d03b612c4954879308720c4401b861b185605fc3638250839f0b3c13b81cf227a076a0e7c1cf04ee074409484b102aa0acc0ec835f07bd07660e88277056613fa0e7c1d10252031c0e78b0f059e0acc13b81db2552082415781d9070b0acc1e342af84ee074409480c7059e10e430d92a9024e0e146158c5683b7074413b81550566162c1ef4155856609dc22d84730b1605540e88d3082ab108c0ed84b9018e02ec2d0901d25d609dc159858b08e6116c69882b3039a071c08e815502664a541d083a9045a158c204800b055e2a2a0edc2770566162c0ed8277073311cc22d8d3083b709dc159858b03b611c422d86931db9076e0e68b0f04ee0acc2c5808f038e0744238845b0d6a1ac435c80a123aa3b7416782b304ee00f42c28aed05d6076c33185fd1f410e2e182812721fa0c140c2838b08b60f7a1c5c18507be11cc69842098dee016201bc30504120e642ba812722c20fcc18283990aea1b8c0c0803684130e2c10483050732117c892857487331b8c1828692871b1bfc7d3438b8aaa15d41828209224a103a104c6fb060a08243718692860b096c2498366827b0e540ab813d16e202642ab8a38827b2dc459d8afd027a29cc62883770aae28ca12dc277059604a4182838d04ee0e2c12d82cb077e2c3c0e5862304d609841d6831107320e543c18e34875b1cd41d686c724623a9a1dfc25b0df60e2c12d8411105208221c6c2770716072c12d82cb071a0efc1f343f58e6a1b1c68e43e7961e188c68d43bf8df634ca1d6c6230e6a114c36380311c850e36094827705960c121b3c42d061109963b88264867b092c1018d2885cf055c696425b86ce0a7c19e812904b60e2c173817884b70e2c19e82ad059609dc12d86a908f2064a1c5c42d0e1a124418442e7853e0d9c18882771e6a0b2c1cc84c505ce38b21b3c27705960cf4193429f84ee0a7a173c5190c460b9c21b433d84ee041424b8493067a0c441cc839502ae37a47b38f571eea3c743808202867b0b2c24b8493068a123439a833d07163e9c381836687171cd419e86ff06cf1c343634345823a12e219ecfaf1f3a3ee427d8e14864f04a4182c0cb02c1096e188873504b649bc2a9838c80af015c049429f897a072a02cc0591a72119c775405980b23b7a07bc29f01ee25da158ca09024a270202cc059075a3baa02cc059060a40cc15882551e950ac61588ed0860b01646ba8d8f0563089432692d9207e0bc4006843905ba091a02cc3271aea01646c6833d1b09016615882dd227a1a0481980588563213c6ac8d851786345c980819f226e34947808d97068a0ac42658b11060a2b32193c39d1dd50b4e15982cf064e114430d8594825b04b46bf839d1f25083e107869305a5083e0dd8181041d0b4e1398235059b0acc2764235837609cc24f8590841f46dc21c842d0612195c26e8178837f1a4c0dd8ff704e615d41f98657044a137423781790b220fcc32b81bb041e186c30f8273037e08d493e86c70bda3e840968fbc841f44f432783f2840f0ff41cd41ff96660b4c56a41e786ce2cd20eec529165106fe1598746837709cc16782cb061a06ec0f3901b07ee1d2c41783990a0e0efc01284790b16077430381bf1ca2062c3d08b6883bb18f456b8a6f17022a7457c8b170f7a077447841e7837602841b7830d04e60b3c01284790596141c2b081e706ee29bc31e8b5b16fe28d43de87b3109618540588af902523f2403d8461162d079e1868273059e0b2c28381e714ca079c1868273059e06ec012828704ba177c0b78b6916ce0fd40ff874b16221cfc0df41ff9f920fdc578901f11aa28aa0dfc30d04e60b3c165850703760efc2c58e83061a09cc16782cb0a0e06ec1df8e8708ce116c232830d04e60b3c165850703760efc23c80a11d1e39f469381bf03fd079e1868273059e0b2c28381bb077e162c0c581e7004a05bc72841e784e60b2c0c5830d059e141c0dd83bf004a162c53c81e70e96181c529873f1d05079e0dd847904e6) (ReplayFast.packedGroup 6 0x1d52009c013014100f611b8170802709cc04482770d26028c1c38389002600f418f812d0166020c07485ed229a46ac2738359127904b618f8ba4810709cc04482770d26028c1c38013063e02cc07485ed0106139c42140b384e609dc04486930146056c0964013807a09cc13b8089002602841c4838701461a4c09391b3250e475c240403d87f2406c0598479011209cc13b84e9028e00f2059c1b7038a09cc13b82cf063e05ec059816b0e6902ce0db827304ee060c0e282cf011202cc1e785e5156102ce77480b31ddd071613981bf84ee022434941b784e60b3c0db91d30e6906de18f82730e9611e48e981b71f66049407441b784e60b3c23c81250fdd00f618f803d1371059630f91b882bb1cd43f78f3904c2364a09bcfd909a900f64d68535013206ec13980a107da07442c58693007a0fca09ac3770f29026604489fb02ba2ca409b8a2b0fca06fc04c80a107a609cc206813516b629941b7856107c64a0a09bc08913f606dc0dd89ad038a071c3de8135026e1ecc578882f16ce2f7c4258a9501620594413813f06f62b920e3c15d165207143de87b31c3a4b6c5b341c5836e0c345ad837514ca02244fd841d16d106de0e281b716ad07160ae8b29079a0f2c5b382a1152906de0ae8b2901420dbc139856106ea299404489fb10ae05bc5ad822309f905765b4808913f61de45b3830f152a0f040e2808714ca17cc0db8b57061a20bc0ae8b5b15e228ac0b792c906fa04dc60987bd08fe15843d981e9075506de3bc8b67038a021c532830f152a0f040dc808913f6479c51581b716b6008c16841c58ef22d9c1878a9505ca26b20d9c59104e506669128137072d04c679e82551ac503ae1828590808f011c13b82cf0365011e02382ad05ba4adc07540478962011c24881d481d70ab416e8198808f014402381c70b21011e02381e104ea049c054806d052e03ac56c81c50261071e0cd8fc902d20b2c06680cb038d04c609890ea838f158438684df0396084c51c8b710eb62a3442b41c5874e07120d1c12903461ee40668230838b23b419c41998b2215340e283f283171234249849701121b8c0ab8ebd1d86368476086d11d7d06060b7896c82ab131c2688dfa81f30ab4889409b8136037207bc32102c102261f6827301120c7c16780f7002604a405181cd0142453c07c913d21863a7419b81ef0ac62baa07cc0f902fa0b3c126808901ee004c18f81290146055457681c7014203e42cd81e682ab192425c40f7863e05541428155063e49f416789b901f202240bf913d135a062c07b86b5099d05fe21682f282ab0dd407c82cf011210b417981550332089425d4155820a041c0b88873255103e618f92d902a90226139818103a202840bf82cf01f24adc2b4824d0111060613982cf01f24adc0c0417f84e60b3c07c92b702fe023c13981d101420b3c0bf831f0b7a089412e834903ba13e42674181811e05fe07c831f25b103e607c827302ab0c7c169822c81f309cc167817d227a055476c8edd1d3603e40e882671d7d0556139817d044a0c7c16780470872142400184b102fe140429f820d0392071c0aa80f9255d05fe13982cf030205fa068c129024e12c403880d082e303e40b8408f806e0fc2044c1cd161e09dc159808f0112071c0e882cf023a02ec10f825115b24a542b585b10a060e7c25a83350af20bac20d4251823a074400982cf05661cd433187831ed6097c005424d869215620adc27705660b4c0ad423784ee0acc16992d90485050e0a184de837f08dc237403d825200f42c581be81f303e4233839d1db908b6391824283d713d409c81eb0b8e15720b8ced9051a3ba20b6c171162a05b453642138e06084a0f7c1ef1c7d084e37c838c83130ffc0c48212841b394472b84651ca5082631182650d4210da0edc3fb0335063e6868176815b02b41e8847d07f20e9413c920f031e04ac921418f84f20fe4848812b11c902b61e880ad08fa09e4439829b113a2ee2056c0ff154604a4056818f071e08420bbc1a30336246c07481771d21076603780fa82ab05540ec8f5b073a3d7a0ecc46d08ce3d920ebc873212603ec8db846882f707540e4805102f6446489e90ae83ab01442c8412d825a3eac6ca84671f35074e0d581d4839f4a6c27941b3808e10e40d981be838b12a41788127030601b423141bf8962011c0bf81be83671534963861b007905ee980817c82b74b648c681b281030e044ce405183760b3c165808100a102161ca82e680a30b3c16581bb013e014469782dd059634cc01b847125b234da040c08501062582028c05105960b7416781bb0a420a1c12e8275010202841b7821909a6009404f8561086a056c348866d0e1212c494d808512da13c44e4415b80a20b2c16e82cf03760204012809f0e1644dc042817a81f334dc2328d308103009404f80f9010234cc26d814789ce2d8a07cc3d50d26009404f80851a6d014629082cf059606ec04f80f9105e1f24028839502ae0f143aa40f981f20b740dd82cf0596051c918839502ae027c016815b0499051e16782cb0376027c0a383930356133c01681dd010a136c6b2414781f2148c29082f7028e0ce40bc8185827e2eb20a3c2dd037616f416782cb073e051c16e82cb109e067c8b586be82b7213c04281559aca358c2328d66828f027c0ee802d099e062c04281d681f3)) (q (ReplayFast.packedGroup 6 0x569138347018a00940ea89c105c200543a08a3f02de371a00ac1111dd1001604880d10066028c03b8499055a001425c803b054a343c1b08197058610a400a911b0f0100561c981ab001f16f401084c108d5001604880d1014601dc007804b002a0a94032801d007e1004002805507460f6c16082ab2001015601980a300ee034424c800f0122005403283ef08360a9400e804b007e00142998051050619443988fdd09a900560518077001e012c048810d058600541c983fd05ee0afc13c8055012e043c32881af09a9015605180d1006601dc24c82ad001e00541c982c3009610a488d8570802b003c161810d0122034401980a300ee1264156841b230e016c1f780150d72207c21481ab0e9610040a4814480970e54025400f80aa028c04880691a1e0bcc2db800f015e028c068803300ee12640488069072a0ab41f78788815f01a429983ef015e0cdc44b8651187a259c08540af872608f47ec810909a9003e051809100d2343c17985ab032e003c29983ef00aa0344019807709320ab402881d914ba0ad415c80af019e0e4c11e8248819f16dc19b865105324444398867d03563f7413e89c10bda135a057c0a3072a055c147409181460d3c0688033014601dc24c82ad012202bc3a581c2815f028c048803300ee034424c81ab07260ab4067819b0556072c72782ed02d90246068808b005e02bc4c6809107fa0bf4069802b06cd034e051807720da0ff405180d1011600bc057898d006601dc24c82ad00a208f40bf82a50016034c1f4865d0212131439a85a106121c1c2db82b705462a4c16440d3814605fc152823d044a13dc05383fd01a200cc051807709320ab402882c5077205e4288840b01d50346051803302fa01de03b80958aaa020e028827280ef020c03b808d058623fc33983fd07c1023611282a505e616ac12e4083844a192444a825c80ef06bc0ef406b80421d5201fc01d10e900f616183fd05820ec413f8fdf0c5500ce05181c9012a10c4242842f02b600cc035808d007a020c01f80d1043604a403b81c481a3404c10d82f12046069c01240bb82520712041c06b039200cc046809502b619fc0414095839200cc035808d007a0bcc04a84150cfe1234094817a812b0724019806b011a00f404a844f091a0ab4883812302f502561119112811b19c424385ff097101ae01981c900d6121c245844e80d700cc0e4806b0862023433f8094811b089404684a301c10256035815b010700f462b406b839200cc01e84b92562315c179848d082900ce01e81c901a602543718089006601ac244848d1a1e0a94082821b0446002c03b8f450406098c2b24033817600cc04180c78b7e071a05dc09501a6072411280bb018e03ec15484310952039c06840fb839202540698485055a0d94093409581a600f40e481dd01f60ab404a40fb839200f406981dd044a0aa42858431095203ec05d80e7012903ee0e480d3007a020c01981dd01f607120eec48d043601dc836403381a6020c0e4803303ba122424683010436088c2ec889483bb07240698033007a0774156911302f602ec093837508f225aa019c70b0cee0aac01941dd81a600f410d807718ad0756177832c83a308940e840d38392121c338822501a607460468fbf0d4e1a3207dc0770435034e24584870c92093a041c1c901a6020c33886ad0916093a041c0cd01f601ac0418d0e81f7034c01e81c905520ab407d417b836e05ea069c15b007a0724243822501a6030424284310952039c07dd11318ad039e17891a908960f7447c403f844a0234356908a807b00f40e481d502b6017c3b1403d8392075407d81d10c3611242268239007a1a7c02d80a505e616c425280e70552020c01f809722c6263492483c905f204cc46683530335039e33f848d0ec500f611c82250972225418485a1008a091c07384a5046608c401e8029062a10fc09981db86a6076c1c941d1839207440ea80fb000e089404686550972225418482950b72091c01e848d055a408c88381dd222607a4149880b120907a632a84b9052a07a20eec1c9044a075407d81d1011a195425c8895048e0ab48839023091a0a5441281dd03d34a1c1918127097e4b120eec2250caa12e444a8247007a0744066822b072a04fc1a3868f0db615d418341d1844a07420eac2250ce2121c327808d03a3128c7df805b05e503ee0e481dd01f6075406681d11122122422741d5882a12d20e8c0fb014607740e480cd04161ab433f8cf9082a074207dc1dd03aa072411281e900d612241f78089063e0bfc8898153037e0b0c00e80fa83d30774154805f19f107760ee81c883c712cc6b641d5839207540eec48d055a444c67c41d58026086c20a807719f2074625a806b091208441f741c9a06607240e8876300d600fc04e41d183921e120e6c03d03a9072624f92d8838f25dc16f899c838b16fc0db89c0837f1274114415b80d6056a0dbc48118221c042b7417b9382217c158402f83c600bc10f83b482d7104c423826f11b5056e2448041013b028c04e414784322b04363814705de1fba0a3c6c70026058431087630d2604b412d86fb13c504b62ff91b30b8102ce096816d016504b638186ff1b0504960e08e8e81671d2c2f68d26814709cc01ec1bf04ee020c01e4095a2261d8a041c0830112004c04a820e810709cc0098089024a) (ReplayFast.packedGroup 6 0x1a4c00180a300320e54364802702f2144491e804880071a4c15686c9000e00140518225004a000c314874b1052011400d8313099a1eac91c85ff054e0d1c2808607009603a403f80dc8097167c0158d268037006c2f682ef01d1011634982ad000618a43a58007000a049c91c862100361c0c2f6401b867e0672001c69300a200144ae8219000604b4182400380a2257410c8045221e006c34982ad09a6012c05180250d92001c002803300ce051c17190d700fe174c001406780a20014051822524de1f940b1843b00b33434171404583ee01444ae80a30d260ab401280070d0215840028fc502c2051c96a8d0d063a38aa00dc6c9000e00144bd83130bfe20ac34986c9000a001c4bd83130bfe0c24252841f055a01444ae82190096028c012868100b249bc1e9915f003607641fb8d0d00890166028856102c20824715404b8d260ab4450404589a603a43f7891b1d2500fe0cd805109a6078c1bc80bf16262c8c50e84ef164100de4e089b901d2246c3768e90800f00dc003864f00221a4c83888d10d9200dc002805b007e04a417984a5014a00140228049804206fa022c4c301fa041c4e082d7130d00fe02d801109aa00140944011844a004423781cc806f1a7c0028033006e00fc02440378c9e014404c8011039a44f4576869105e212e418485a10cda011461984a50abe05644498fdf006e07c2008c49100210126327800501461b24349868d11a241c425c82ad0cde00f491f8c330c52130c06685ed08ba00ac4e080491a3100fe32786e30dce1bec46890711b0e09547a340078c9e001c00280a500b20ab42488011097243e491f8c331e020a44066804b05de00fc074404b855a17b401fc51b007b028c00c839509be05e2013c5b9023e0c22010c0a300320e4c0028033072a008425c8027020a0ff405c82f71fae0fcc6198621049603b401e8031067900f637d80ec804f00140518019072a0e4c1fe80b905ee3f5c26a4021814600641ca839307fa001405c82f71fae008409484d48043001401980ef0676028c00c8393072a0bdc1fe83f30c9243e41b6854902560a9c2ff80b91fae1a042b08225186612ac05581fd0c4216ec13a803d0396007638182168033009c00e80050066006401f8021047a08ec017803b247a23442ff8431009500fe0028033007e19e411d802f007600fc447812b11a21244025c41f04c209ac74e80311e2d00ee1f988cb215d00861fe8cf912f61f74160864f0cde0ee200cc027000a006412c8119000a00640808027014600cc0df826b039604c401d802080330074002803301de028c025923d11a2192490d8019001a019c0ab864d094206fc1c5833a80cf0bdc8cb92ad07b2057a025c00500660fcc8578039025206fa01ccbad019a06fa013c005014600e401381010146001400e803902ae009c01f8a5d0e2a088409384d4804f012c03386f104b24abc468802680cf097c13682531a9636444688d5a80971d6c5044039800a00cc6b28d63007235ac26386f116c500e66b18d65111e00fc52e81fb1a26132402e84fb1ace04ac24888d11ad235846a186fb0072184201fccf922b225ea015ca0900fe270200ec0a303560014019806b039600ac00e8d63026209bc1308f5f11a23c62015c005006603bc051888f005604ac8388491060a4bac325864f0db24b048cb8c6312f6484415e90da8057001401983f3215e33e42188bad019a07e200ec105003a008401d802b04fa2d8a01dc259012601f40318d50805723443d584a1009e024a010cd6b04de098412a8f771e3e23447a0401d803a35ac7b4826f04aa03d47bb92391e81007626381551aca096413792391ec900161128333003a001424f802100561c2c064813f037900ae04a8010803b00fc051849f00422824019801d00761264217800500ee00ac4eb805510fe33341a1402b800a127c0518021007600cc00e8499085e28240258077020a00ac0cd808d00d2159c03386850eb637f47b78f5d11ba3d8a046c0a3141200840198499086210bc00283011f921cc402a806715fa1b1c342837f1ee101de09a8a3316d62d645368ad5027241643de87b30602149a015c08b005e1264218880f00ee3334120828b04c609b40058319175a08e41a8834d019a09ec099802b058d01de24c842f00cd01a624d8b2c80cf0154626844080ab159c5b8404b800a22644e0403b807600fe00e88ab000a040201dc03f01460014675801d0066270418390630076065c0808dd905aa095c56588d71bdd00fe002849f0042124c01f80a3093e008400281050926007415280cd085a040425a800b1156098c76782031dd101060e583050aea3f242f6816d0336049201fc19105e500860e68272803b1a4c24b827280231a1c34481d0800b008400e80050082028c03b803f155e00445598786802301040088273013a2abc473881100a2434c065810d200a44f4141403f800a124c1394021803a00140208033014601dc04f8197012e3f6c24984310586019c0d78223058616f401082070ea100860a7828a803b00140208033014601dc1fc8479013e065c04b8fdb092610c4155880b00ce08c41cd855b0016098c1458790802b426c36185c1187d0016051808d01a2001415580910066028c03b8499055a007400a826300160fbc8b18ff712c500761fc82790c1e0f4468a8d0f103d))) (q (q (ReplayFast.packedGroup 6 0x122c0178491053e0dd4082800f007234e46978d2b0c861bec22c8203101a34a43f5842b084e04ec68d912f04a634b201cc007092e049c09480a906ea003c245802f092200e401882551d5900e612a8eb4806f088c0034033807a48fa017c007004a34cc1398375006600b401783b3007200ec01b80a3072601ec1a9825501460e546468621007b10fc619403b800e0ab403d8e53024e11e405189d6807300cc03d803908f202f201cc02f005a00cc86b8c2f00f6001c24880a3072a0e4c1a892b90a8210fc06c403784aa39ba019c033005e01ec1f9837500f604a472980070962096c15680470cb6068a019c007053e09ca016c07b006e00cc03d802d084100ce0178e5300f6049c0948297034100be017803303523b02019c02d006500de13080e31d3900be00380330596098474e807b005a0694017403384c23a7403d80e3084100be0518e2706460c9a016c29f000d00ae0518235004b00b4017802b023a09cc2468025055a125c051817908f20d1c080803300b60c140208fc90e9500ce131800a805b00bc015811d04e6123414f802505960ab404585610146004403d81b906661bfc016901b07ee1d2c0cd816d0bda0702016c0a3027a030c016402f805609cc156811d092e1c3402d800b04c60092016cb711472009c1e18214805700ac139402584e60094015c49302fd00961398497004a1c0c7744025823a09cc24b8dd904e6125c774811d04e60a7c01282ad092e04140158479068e00b402e84c90132110c5ac8a630cbe19ac334816f25ce3d3c2a78e70805b09cc246842d0926125c7bc802d00b60c22016c10504063caa015c273091a0a7c01282cb092e022c2b080a3002201ec1ca80c30056132476e402b81322d5451483c3164d00961398497014600447614007893e028c00340218026009200ec04325a2035a00dc065096d006684c8002802306ec24f801900360dbc05081b300221c2c043830f0356055c17b91e702860f6c33a8679135614541b4401b893e0dbc050802d03ce055c1c08b2f167e2d041ba805314b213bc511401986de115c1b780a102ae0fac392800280231a1c0a18156801f0af44c04007837606ca002c0a300060594313861f000a001c008805f08662eb4918800f048a079401c806f02461d52007c421055a000c17d83d70eb218b4313861f003205d401d82210a9601cc03781ab057607b4007401987262e8c88b887d002b16d438c401187e603e41a5400780060594857839502f21c941f540058006059431686270c3e33e41ca8005055a05e4392821d1fc6001c1f991072046049c00682310389001e2588bad01750016001816519f20e4c30f8421069610bc0038bad000a13546aa81b70e860d540e5805507ca0e6c0ff40078006059467c83950c5a189c0bc86c104390016001861f069610bc2198165084233e41c98627175a13546aa9213036e072c02a8005220e408c0ff80750f01001611282f109c9000e1398033000a000c1f9801b000e10c4001800500220dd4155870b027e03fc3868bad12960132008c005000605ac0518007055a0064012801b086200cc45a8051003a00840178011024200ac3a58015026a21547e281d9175a42bc303803707a60e4418b83f9035a08fc0fe40378202026c0bb4015a10e484483d90d1048245f41fc860f06d6406c00a850480570fdc7e4901f02c100460028003000e006c00c801d02d610c401e90af006e0d3400881f914ba040414e83bd00b1004600c8051007a00dc08d926b0432001400190af00221f9400d80a3000e0ab4012802b007e01142ba862307e9011600284b1253500fe10c81870fde3472015c02b00fe3cdc134815c806f0014001803d0022028c00382ad0036006400e816b004200bc01284310e9600fc188894b016601fc01b403f800a001c156801b0146006401287e50e960144001801d02d6008401e90af072210c411284d30e6200fc08a9299008a05348be920f002a447c0ec4045929607e48688fc7258900f600c87e5014600140288003000e0ab400d801d02d60084017802508622eb4918879709a61cc4558874b007a0c5401f83f90b4e3f5a01fc0ff0202063a01ec2ad0e961e5c26980a3004a001401f909100fe04040bb402f83360d5c8578fc92461008602881e104ea0d741a3854914ba129c87581ce803b001400187628033000c0028763000a000c003801d02d6028c00c83950726006c0108137037d0086017823b037d00760018005003a315c001870b000e10c4001894b0e190076001818480370014001801b02ce04a200dc005000600cc00388b50146007400c8393003609d40c4401b8146001c00e8019072a014c0e582ad0846000c0288561000a00840948127016212c40668bad00362dc451c821503d60b7c54d40218146001c00e8019072a000c002802123662eb2010c0210251009e5b88a39178e2cea010c0471a3e0b6c725401d8146001c156800300a200148d98127175a04a485784b101d60e0c3a5843d003706dc52e857480231b5c74e400780060014019817080070044003868100a2001405186c90d260ab40018019072a0e4c013801b00a6011405c8021007a192487c80490d7e0ffc31081cb00a21584093801f003901262a4804904ea064a024c2250b7612ac094404581461a4c0018019072a48f428881788037) (ReplayFast.packedGroup 6 0x16640b982ab00461064192831500661d2c00a4003800a0224001800b07f217a2001c0051f920024006808325b61cd400583bb0006063401082e1086d00360028fc90012020c96d873500160eec044816101b600041ba80891c8a044408c8db9214a3472004c0010106001496d8735250e002c1dd808902c225dc18e87ef131e089c71e400586e20224002839507260bdc00583fd0b5a16bc7eb801e800b0dd4000800d004a02241398051097a00140ab81611c420c740a8807f03320214187908f031500160008089001a088c04c800b000a066c271802700361b4c36a80b5000e343426740078002489c062400580020224139800d0446026400290a5003200440d58ec11d7e13246e74005800a02240068273097a088c004800b000e02dc1fe802720c230c400b83f30cfa4404014400580020094044800d04e612f402881830446002400592110a66001c01383f30242421c7ec907b000a0074083800e8053169c465833680230004005808907fa41846188e17225a1c4417a4009801a002424582728013003404c82730922002400d870506cd0026000800d001202241398011004a12f4156800709220144344868707ba002c439907b09c6057c38985a71fb2428c0bf401b83e20cc40fa8ddc801309d42ac80010012133a00bc36f0512055a006c2730002022404f800b039a003400b8029011e05c443990e50daa052a00bc001001a0734044809f24020e4c0e9400d839a0bc4005854d0b4a000404481cd0a9a067c8198051013e002c0158017001a01c400d8781035633e4873832a8057000481f893703ae090a014c17109d6023a013c00100160ff40449113004e138c07983290635009e889800b07fa022420b909f0cf60b62002c0010b7a393c696816f00fe0012012c00b01aa007e00080c680370734005808907260e540ca80790ae1001e00085bd0112001a00cc001091a027a008c0012169002e1ba800a801f0004040400b80164b6c000800b093e008413980a101fe026404484d3001e0f4c20683f703b60a144fe860701bd003e00081cd00a202240078d0d20c6125c09f908e801f00041428fc902c215da005c00112de1ae400c8708800f00041c981ab0e96066c0f1807f028100164b680018056003c0058037000a00040038105024e04a46998d3b1a6e016c6208d291a62024c031806104be34ac68f90d71a59003e00580050002001c09580251a6d002e0008681001600ac09484b107e5002e01b800b02a60802005c6810002001c0058485091212ba005c03722261bf4005803722260b0c003848d023a113a005c007004a00140008007020a049c0948d33001601c40278d31012634ec31884b10035002e1ba8127129204a2002c0070446009c005807b024e00041ba800701463104017800501e218c4007809904e606ec14f80110ff6007a007c02700f6049c00280f1001e002c6208e6d0052009c03d8127000200140788631001e095475b40298146072c0178375000e041418180931ca10016013807b024e3104000800f001604a40038029005a00140938375025202a4081803107fa192416083b121f20db2016c07b025200040078027005e001c08286e30e0a016c258803b04061c9a014c00100f6003c094802900b625ea014c07b024e0dd409480a9020611e40518392804f01ec0948001095a003c005807b0252049c054800106ea001c15684b100360fcc0819025004e0ff41b683b10849009e03d8127025200042588007055a0fcc10288ab06ca123a007c07b02520004003800f004e0ab425880e4804f04a400384210552142c88986530889003e00780010c9248f2007c673000219241ee807b0252016c09380a906ea260415c82b5001e01bc005869f014a001c05181050dc6026413981bb053e12c4245802f007600440218029025e07cc07b832f0406131c74d401180f606c4263835a801701ec0948127015200041ba80070146041400582ad0336009c0078357222600b40088ebf00ae3b12013c07b0ec6000403d800b025212ac0518375000e0ab401884b104221ee4082848b0c9200bc01d80270dc6080c1188726804f00040058007091600bc32481290956028c0938375055a02a4287819b07fa00c416082810746032c2588211014e0a7c165856102d21b0c7f28f2922620dbc3818026806304a42588007055a08141f9870503bd002e0038223024e04a40368007000b12c4410400184e600c400580010426001c0828039000a34dc249848d1d9e3b743218459101a1fac21580351b4e04746ec84c901322d8a005c007005e12346994005800a00e431d80010426001c182829f020a124c246800b1d92080c2238e9b1b46116408e880d0fd610ac213813b1c4a0c8c13681b48017001c182848d092600e40008213053e0ab41a284fb0c76001c0828dd10406002c22c880d0fd610ac213813b04da36dc19181b4807300041098031000e04147758d391df2124c2468ed11dbe111c27d8da9023a376a018c07b000b0004093812901520dd4002800f0ec50016003800106ea0c142ba870700623f240024031800e0ab42474001800e041424b848b092200bc01c8001007600c477f80571dbd00ee0178007020a3b2402b8ed2800300bc00381051a7234c46978d3b0dca024c32184c70906000423b4039800e125c09381290152)) (q (ReplayFast.packedGroup 3 0x1413a801305e2002c0cd83f72036271a005c001000e27041788005004209d40c087031ca5001e00482f1000a008413a800702d205bc006800f14e61384005859b245a0c44117400f8002001400482f1004209d4434800b001e03fc18183071bb9003e004800505e221a4005919f04ea0b8451f400d84ea2992005c4e10cb1001e000800500260bc413a800b09c63434002801305e209d4003400b8016394c68f800104ea045c0888d9d22a636ea005c2f1000a01fc01040098012000c5c6400980020bbc4e440058006000408987548007002c00283f9044a0dd400183d1027e0d0413c9133104e18fc05680c1057e) (ReplayFast.packedGroup 1 0x89412e8001000a001c1fb82f1000611d2003c001000e0bc400189b909a61cac2f682e90f2e2a72003c00105e21e64001c0030002001c4e080090eea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26523 : (runProg 6 (evenMask 217) (s26523,get4 s26523 0) p26523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  intro h16 h20 h24 h60 h64 h80 h88 h102 h103 h104 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26523 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z741,Z5037,Z741,Z741⟩,⟨(R u93 Z1593 93),Z6154,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u64 Z2452 64),Z7126,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z159,(R (R Z4039 u60 60) u124 124),Z159,Z159⟩,⟨(R u93 Z1083 93),Z5427,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1838,Z6394,Z1838,Z1838⟩,⟨Z2628,Z7364,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u103 103),(R Z4559 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1299 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2122 109),Z6666,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u24 Z2859 24),(R (R Z7481 u16 16) u80 80),(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z545,Z4820,Z545,Z545⟩,⟨(R u20 Z1430 20),(R (R (R Z5861 u60 60) u124 124) u127 127),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2273,(R Z6856 u104 104),Z2273,Z2273⟩,⟨(R u64 Z3278 64),(R Z7743 u104 104),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5144,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6238,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4164,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R Z1145 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1870 u104 104),Z6442,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2749,(R (R Z7405 u16 16) u80 80),Z2749,Z2749⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z4662 u60 60) u124 124),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1345,(R (R Z5705 u60 60) u124 124),Z1345,Z1345⟩,⟨Z2176,Z6768,Z2176,Z2176⟩,⟨(R Z2970 u60 60),Z7522,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z564,(R Z4860 u103 103),Z564,Z564⟩,⟨(R u93 Z1485 93),Z5974,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2314 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3390,Z7794,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3793,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z983 u84 84),(R (R Z5219 u60 60) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1787,Z6286,Z1787,Z1787⟩,⟨(R u49 Z2527 49),Z7245,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u102 Z283 102),(R Z4251 u127 127),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R Z1196 u88 88),(R Z5543 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1978,Z6542,Z1978,Z1978⟩,⟨(R u102 Z2780 102),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z481,(R (R Z4722 u60 60) u124 124),Z481,Z481⟩,⟨Z1369,(R (R (R Z5751 u60 60) u124 124) u127 127),Z1369,Z1369⟩,⟨Z2210,Z6793,Z2210,Z2210⟩,⟨(R Z3023 u60 60),Z7584,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z594,(R (R Z4898 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1502 29),Z6012,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2332 45),Z7059,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3866,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R (R Z5274 u60 60) u124 124),(R u24 (R u20 Z1001 20) 24),(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1822,(R (R Z6328 u16 16) u80 80),Z1822,Z1822⟩,⟨(R u49 Z2576 49),Z7309,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z314,Z4415,Z314,Z314⟩,⟨(R u24 (R u20 Z1213 20) 24),(R (R Z5584 u60 60) u124 124),(R u24 (R u20 Z1213 20) 24),(R u24 (R u20 Z1213 20) 24)⟩,⟨Z2040,(R Z6604 u104 104),Z2040,Z2040⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7457 u16 16) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z508,(R (R Z4748 u60 60) u124 124),Z508,Z508⟩,⟨Z1406,(R (R Z5831 u103 103) u127 127),Z1406,Z1406⟩,⟨Z2242,Z6829,Z2242,Z2242⟩,⟨(R u64 Z3171 64),Z7703,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4967,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1536 93),Z6108,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2383 45),(R (R Z7080 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3684,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z748 u16 16),(R (R Z5051 u60 60) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z6174 u16 16) u80 80),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u128 128),Z7139,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨Z172,Z4051,Z172,Z172⟩,⟨(R u24 Z1107 24),Z5460,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,Z6414,Z1848,Z1848⟩,⟨Z2666,Z7377,Z2666,Z2666⟩⟩,⟨⟨(R u24 Z356 24),Z4583,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1323,Z5668,Z1323,Z1323⟩,⟨Z2150,(R (R Z6716 u16 16) u80 80),Z2150,Z2150⟩,⟨(R (R (R Z2890 u88 88) u104 104) u128 128),Z7492,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R (R Z2890 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z550,Z4824,Z550,Z550⟩,⟨Z1451,(R Z5868 u127 127),Z1451,Z1451⟩,⟨Z2281,(R Z6861 u104 104),Z2281,Z2281⟩,⟨Z3317,Z7757,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3729,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5168 u103 103),Z926,Z926⟩,⟨(R Z1734 u38 38),Z6254,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2513 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4180 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),(R (R (R Z5507 u60 60) u124 124) u127 127),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u102 Z1957 102),Z6500,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2764,(R (R Z7409 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R (R Z4682 u60 60) u124 124),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1350,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1350,Z1350⟩,⟨Z2183,(R (R Z6779 u16 16) u80 80),Z2183,Z2183⟩,⟨Z2989,Z7532,Z2989,Z2989⟩⟩,⟨⟨Z573,(R Z4878 u103 103),Z573,Z573⟩,⟨(R u93 Z1489 93),Z5986,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2318 109),(R (R Z6941 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,(R Z7804 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3816,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z988,(R (R Z5232 u60 60) u124 124),Z988,Z988⟩,⟨Z1799,(R (R Z6298 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2549 113),Z7284,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z287,Z4354,Z287,Z287⟩,⟨Z1200,(R Z5561 u103 103),Z1200,Z1200⟩,⟨Z1984,(R Z6570 u104 104),Z1984,Z1984⟩,⟨Z2796,(R (R Z7444 u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨Z489,(R (R (R Z4727 u60 60) u124 124) u127 127),Z489,Z489⟩,⟨Z1382,(R (R Z5771 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2219,Z6801,Z2219,Z2219⟩,⟨(R (R Z3047 u124 124) u127 127),Z7612,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z601,(R (R (R Z4902 u60 60) u124 124) u127 127),Z601,Z601⟩,⟨(R u29 Z1507 29),Z6022,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z7066,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u20 Z1005 20),(R (R Z5291 u103 103) u127 127),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1826,(R (R Z6342 u16 16) u80 80),Z1826,Z1826⟩,⟨(R u49 Z2589 49),Z7317,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z325,(R (R Z4458 u60 60) u124 124),Z325,Z325⟩,⟨(R u24 Z1217 24),Z5601,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R Z2051 u38 38),(R Z6616 u104 104),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u64 Z2845 64),(R (R (R Z7462 u16 16) u80 80) u104 104),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,Z4773,Z512,Z512⟩,⟨Z1410,(R (R (R (R Z5836 u60 60) u103 103) u124 124) u127 127),Z1410,Z1410⟩,⟨Z2247,Z6834,Z2247,Z2247⟩,⟨(R Z3206 u128 128),(R Z7708 u104 104),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4980,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1557 29),Z6118,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2393 45),Z7089,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z772 u80 80),(R (R Z5099 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z6198,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2490 49),Z7152,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z180,Z4083,Z180,Z180⟩,⟨Z1127,(R (R Z5470 u60 60) u124 124),Z1127,Z1127⟩,⟨Z1858,Z6422,Z1858,Z1858⟩,⟨(R (R Z2678 u84 84) u124 124),Z7393,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4630 u103 103),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1330,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1330,Z1330⟩,⟨Z2157,Z6735,Z2157,Z2157⟩,⟨(R u113 Z2921 113),Z7497,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z556,Z4842,Z556,Z556⟩,⟨(R (R Z1463 u84 84) u124 124),Z5954,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R Z2292 u124 124),Z6870,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3335,(R Z7772 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z932 u84 84),(R (R Z5175 u60 60) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u102 Z1750 102),(R Z6264 u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2517 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z247,Z4203,Z247,Z247⟩,⟨Z1167,(R Z5524 u103 103),Z1167,Z1167⟩,⟨(R u102 Z1969 102),Z6510,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2772 102),(R (R Z7416 u16 16) u80 80),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨(R u65 Z447 65),Z4688,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1354,Z5736,Z1354,Z1354⟩,⟨Z2187,(R (R Z6784 u16 16) u80 80),Z2187,Z2187⟩,⟨(R Z2993 u124 124),Z7546,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z580,(R (R Z4882 u103 103) u127 127),Z580,Z580⟩,⟨(R u93 Z1493 93),Z5994,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2322 109),Z6956,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3451,(R Z7813 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3824,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u20 Z993 20),Z5254,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1813 u103 103),(R (R Z6310 u16 16) u80 80),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2553 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u102 Z291 102),Z4382,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u24 Z1205 24),Z5568,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1996,Z6578,Z1996,Z1996⟩,⟨Z2812,(R (R Z7448 u16 16) u80 80),Z2812,Z2812⟩⟩,⟨⟨Z497,Z4733,Z497,Z497⟩,⟨Z1391,(R (R Z5786 u60 60) u124 124),Z1391,Z1391⟩,⟨Z2230,Z6807,Z2230,Z2230⟩,⟨(R Z3051 u127 127),Z7630,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z611,(R (R Z4918 u60 60) u124 124),Z611,Z611⟩,⟨(R u93 Z1528 93),Z6050,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2359 109),(R (R Z7072 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3881,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u20 Z1009 20),(R (R Z5304 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1830,Z6358,Z1830,Z1830⟩,⟨(R u113 Z2604 113),Z7326,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z332,Z4475,Z332,Z332⟩,⟨(R u24 Z1221 24),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R Z2056 u38 38),Z6632,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u24 Z2850 24),(R (R (R Z7466 u16 16) u80 80) u104 104),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z522,Z4802,Z522,Z522⟩,⟨Z1414,(R (R Z5847 u60 60) u124 124),Z1414,Z1414⟩,⟨Z2255,Z6841,Z2255,Z2255⟩,⟨(R u64 Z3216 64),Z7715,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z696,Z5005,Z696,Z696⟩,⟨(R u29 Z1567 29),Z6134,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2397 45),(R Z7099 u104 104),(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5124 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6212,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z7170,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,(R Z4119 u127 127),Z189,Z189⟩,⟨Z1140,(R (R Z5491 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z1865 u104 104),Z6432,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2708 113),(R (R Z7401 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u24 Z372 24),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1341,(R Z5697 u127 127),Z1341,Z1341⟩,⟨Z2161,Z6746,Z2161,Z2161⟩,⟨Z2942,Z7513,Z2942,Z2942⟩⟩,⟨⟨Z560,Z4854,Z560,Z560⟩,⟨(R u29 Z1476 29),Z5966,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6881,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,Z7782,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z962,(R (R Z5187 u60 60) u124 124),Z962,Z962⟩,⟨Z1762,Z6272,Z1762,Z1762⟩,⟨(R u113 Z2521 113),Z7208,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z276,Z4234,Z276,Z276⟩,⟨Z1191,Z5537,Z1191,Z1191⟩,⟨(R (R u102 Z1973 102) u104 104),Z6534,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2776 102),(R (R Z7420 u16 16) u80 80),(R u102 Z2776 102),(R u102 Z2776 102)⟩⟩,⟨⟨Z472,(R (R Z4700 u60 60) u124 124),Z472,Z472⟩,⟨Z1358,(R (R Z5744 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2197,(R (R Z6788 u16 16) u80 80),Z2197,Z2197⟩,⟨(R Z2998 u124 124),Z7554,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4891 u60 60) u124 124),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1497 93),Z6002,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2326 109),Z7050,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z7834,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3848,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u20 Z997 20),(R (R Z5265 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1818,(R (R (R Z6318 u16 16) u80 80) u104 104),Z1818,Z1818⟩,⟨(R u113 Z2557 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z4406,Z300,Z300⟩,⟨(R u24 Z1209 24),(R Z5576 u127 127),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2036,Z6588,Z2036,Z2036⟩,⟨(R Z2835 u127 127),(R (R (R Z7453 u16 16) u80 80) u104 104),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z501,Z4739,Z501,Z501⟩,⟨Z1395,(R Z5824 u103 103),Z1395,Z1395⟩,⟨Z2238,Z6813,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7694,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z617 u80 80),(R (R Z4934 u60 60) u124 124),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1532 93),Z6078,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z7076 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z4011,Z139,Z139⟩,⟨(R u93 Z1070 93),(R (R (R Z5311 u60 60) u124 124) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,Z6374,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z7347,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z347,(R Z4511 u127 127),Z347,Z347⟩,⟨(R u93 Z1286 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2110 109),Z6658,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u24 Z2855 24) 64),(R (R Z7474 u16 16) u80 80),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z541,Z4815,Z541,Z541⟩,⟨(R u20 Z1421 20),(R (R Z5857 u60 60) u124 124),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R Z2268 u60 60),(R Z6848 u104 104),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u64 Z3268 64),Z7735,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z5018 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1581 93),Z6142,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2421 109),Z7119,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3656,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z745 u16 16),(R (R Z5039 u60 60) u124 124),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1606,Z6156,Z1606,Z1606⟩,⟨(R Z2457 u16 16),(R Z7129 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u20 Z160 20),(R (R Z4040 u60 60) u124 124),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1095,(R Z5430 u127 127),Z1095,Z1095⟩,⟨Z1840,Z6408,Z1840,Z1840⟩,⟨(R u20 Z2647 20),Z7368,(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R Z352 u103 103),Z4575,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,(R (R (R Z5651 u60 60) u124 124) u127 127),Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z6668,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 (R u24 Z2860 24) 64),(R (R Z7484 u16 16) u80 80),(R u64 (R u24 Z2860 24) 64),(R u64 (R u24 Z2860 24) 64)⟩⟩,⟨⟨Z546,Z4821,Z546,Z546⟩,⟨Z1440,(R (R Z5863 u60 60) u124 124),Z1440,Z1440⟩,⟨Z2275,(R Z6857 u104 104),Z2275,Z2275⟩,⟨(R u64 Z3279 64),(R Z7746 u104 104),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3724,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5145 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨(R u113 Z2510 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z4167,Z194,Z194⟩,⟨(R Z1147 u88 88),Z5504,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u102 Z1905 102) 109),Z6444,(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨(R Z2757 u38 38),(R (R Z7406 u16 16) u80 80),(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4663 u60 60) u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1347,(R (R (R Z5706 u60 60) u124 124) u127 127),Z1347,Z1347⟩,⟨Z2177,(R Z6771 u104 104),Z2177,Z2177⟩,⟨Z2978,Z7524,Z2978,Z2978⟩⟩,⟨⟨Z565,Z4864,Z565,Z565⟩,⟨(R u93 Z1486 93),Z5976,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2315 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3395,(R Z7797 u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z984 u84 84),Z5225,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1788,(R (R Z6293 u16 16) u80 80),Z1788,Z1788⟩,⟨(R u49 Z2528 49),Z7254,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z284,Z4314,Z284,Z284⟩,⟨(R Z1197 u88 88),(R (R Z5548 u60 60) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1980,Z6544,Z1980,Z1980⟩,⟨Z2782,(R (R Z7438 u16 16) u80 80),Z2782,Z2782⟩⟩,⟨⟨Z483,(R (R Z4723 u60 60) u124 124),Z483,Z483⟩,⟨Z1370,(R Z5762 u103 103),Z1370,Z1370⟩,⟨Z2211,Z6795,Z2211,Z2211⟩,⟨Z3041,Z7591,Z3041,Z3041⟩⟩,⟨⟨Z595,Z4899,Z595,Z595⟩,⟨(R u29 Z1503 29),Z6014,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2333 45),(R Z7060 u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3868,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z5288 u103 103),(R u24 (R u20 Z1002 20) 24),(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1823,(R (R Z6330 u16 16) u80 80),Z1823,Z1823⟩,⟨(R u49 Z2578 49),Z7310,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z317,(R Z4418 u127 127),Z317,Z317⟩,⟨(R u24 (R u20 Z1214 20) 24),(R (R (R Z5585 u60 60) u124 124) u127 127),(R u24 (R u20 Z1214 20) 24),(R u24 (R u20 Z1214 20) 24)⟩,⟨Z2047,(R Z6606 u104 104),Z2047,Z2047⟩,⟨Z2840,(R (R Z7458 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z509,Z4755,Z509,Z509⟩,⟨Z1407,(R (R (R Z5832 u60 60) u103 103) u124 124),Z1407,Z1407⟩,⟨Z2243,Z6830,Z2243,Z2243⟩,⟨Z3183,(R Z7705 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4971 u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,(R (R Z6110 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u45 Z2384 45),Z7082,(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3689,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z750,(R (R Z5054 u60 60) u124 124),Z750,Z750⟩,⟨(R (R Z1654 u88 88) u128 128),Z6178,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R (R Z2485 u80 80) u104 104) u128 128),Z7143,(R (R (R Z2485 u80 80) u104 104) u128 128),(R (R (R Z2485 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z174,Z4055,Z174,Z174⟩,⟨(R u24 Z1108 24),(R (R Z5461 u60 60) u124 124),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1852,Z6416,Z1852,Z1852⟩,⟨(R Z2675 u124 124),Z7381,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z357,Z4584,Z357,Z357⟩,⟨Z1327,(R (R Z5669 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2151,Z6732,Z2151,Z2151⟩,⟨(R (R (R Z2891 u88 88) u104 104) u128 128),Z7494,(R (R (R Z2891 u88 88) u104 104) u128 128),(R (R (R Z2891 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z551,(R Z4825 u127 127),Z551,Z551⟩,⟨(R Z1460 u84 84),(R (R Z5869 u60 60) u124 124),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2283,Z6863,Z2283,Z2283⟩,⟨Z3325,(R Z7769 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3732,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,(R (R (R Z5169 u60 60) u103 103) u124 124),Z927,Z927⟩,⟨(R Z1735 u38 38),Z6258,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2514 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4182,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1154 24),(R Z5508 u127 127),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u102 Z1960 102),(R Z6502 u104 104),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u102 Z2768 102),(R (R Z7412 u16 16) u80 80),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4683 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1351,(R (R Z5731 u103 103) u127 127),Z1351,Z1351⟩,⟨Z2184,(R (R Z6780 u16 16) u80 80),Z2184,Z2184⟩,⟨Z2990,Z7533,Z2990,Z2990⟩⟩,⟨⟨Z574,(R Z4879 u103 103),Z574,Z574⟩,⟨(R u93 Z1490 93),Z5988,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2319 109),(R (R Z6943 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3430,(R Z7806 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z5234 u127 127),(R u24 (R u20 Z990 20) 24),(R u24 (R u20 Z990 20) 24)⟩,⟨Z1800,(R (R Z6299 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2550 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u102 Z288 102),(R (R Z4358 u60 60) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u24 (R u20 Z1202 20) 24),(R Z5562 u103 103),(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1987,(R Z6572 u104 104),Z1987,Z1987⟩,⟨Z2797,(R (R (R Z7445 u16 16) u80 80) u104 104),Z2797,Z2797⟩⟩,⟨⟨Z491,(R (R (R Z4728 u60 60) u124 124) u127 127),Z491,Z491⟩,⟨Z1383,(R (R Z5776 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2223,Z6802,Z2223,Z2223⟩,⟨(R (R Z3048 u124 124) u127 127),Z7618,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨Z605,(R Z4903 u127 127),Z605,Z605⟩,⟨(R u29 Z1508 29),Z6024,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R (R Z7068 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3876,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z5295 u60 60) u124 124),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1827,(R (R Z6344 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z7318,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z328,(R (R Z4459 u60 60) u124 124),Z328,Z328⟩,⟨(R u24 (R u20 Z1218 20) 24),(R (R Z5605 u60 60) u124 124),(R u24 (R u20 Z1218 20) 24),(R u24 (R u20 Z1218 20) 24)⟩,⟨(R Z2053 u38 38),(R Z6622 u104 104),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u24 Z2847 24),(R (R (R Z7463 u16 16) u80 80) u104 104),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z513,Z4779,Z513,Z513⟩,⟨Z1411,Z5839,Z1411,Z1411⟩,⟨Z2249,Z6835,Z2249,Z2249⟩,⟨(R Z3207 u128 128),(R Z7709 u104 104),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4986,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1564 29),Z6120,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2394 45),Z7091,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z773 u80 80),(R (R Z5112 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6200,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2491 49),Z7156,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z182,(R (R Z4110 u60 60) u124 124),Z182,Z182⟩,⟨Z1128,(R Z5482 u103 103),Z1128,Z1128⟩,⟨Z1859,Z6424,Z1859,Z1859⟩,⟨(R (R Z2679 u84 84) u124 124),Z7395,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4633 u103 103),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1333,(R (R Z5690 u60 60) u124 124),Z1333,Z1333⟩,⟨Z2158,Z6737,Z2158,Z2158⟩,⟨(R u113 Z2927 113),Z7498,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z557,Z4844,Z557,Z557⟩,⟨(R (R Z1464 u84 84) u124 124),Z5956,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R Z2293 u124 124),Z6871,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3351,(R Z7774 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z5179,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u102 Z1751 102),Z6266,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2518 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z261,Z4207,Z261,Z261⟩,⟨Z1174,Z5526,Z1174,Z1174⟩,⟨(R u102 Z1970 102),Z6512,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2773,(R (R Z7417 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z455,(R Z4691 u127 127),Z455,Z455⟩,⟨Z1355,Z5739,Z1355,Z1355⟩,⟨Z2188,(R (R (R Z6785 u16 16) u80 80) u104 104),Z2188,Z2188⟩,⟨(R Z2994 u124 124),Z7549,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z581,(R (R Z4886 u60 60) u124 124),Z581,Z581⟩,⟨(R u93 Z1494 93),Z5996,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2323 109),Z6990,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3452,(R Z7815 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3825,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R u20 Z994 20) 24),(R (R Z5255 u60 60) u124 124),(R u24 (R u20 Z994 20) 24),(R u24 (R u20 Z994 20) 24)⟩,⟨(R Z1814 u103 103),(R (R Z6312 u16 16) u80 80),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2554 113),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4390 u103 103),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u24 (R u20 Z1206 20) 24),(R (R Z5569 u60 60) u124 124),(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1998,Z6580,Z1998,Z1998⟩,⟨Z2817,(R (R Z7449 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z498,Z4734,Z498,Z498⟩,⟨Z1392,(R (R (R Z5787 u60 60) u124 124) u127 127),Z1392,Z1392⟩,⟨Z2235,(R Z6810 u104 104),Z2235,Z2235⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7688,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z612 u80 80),Z4922,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z6062,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z7073 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3883,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u20 Z1013 20),(R (R Z5307 u60 60) u124 124),(R u20 Z1013 20),(R u20 Z1013 20)⟩,⟨Z1831,Z6362,Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z7344,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z334,(R (R Z4502 u60 60) u124 124),Z334,Z334⟩,⟨(R u29 Z1255 29),Z5633,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,Z6636,Z2083,Z2083⟩,⟨Z2852,(R (R Z7468 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨Z531,Z4808,Z531,Z531⟩,⟨(R u20 Z1415 20),(R (R Z5850 u60 60) u124 124),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2257,Z6842,Z2257,Z2257⟩,⟨Z3237,Z7716,Z3237,Z3237⟩⟩,⟨⟨Z714,Z5008,Z714,Z714⟩,⟨(R u29 Z1568 29),Z6136,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2398 45),Z7100,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5125,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6216,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4140,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1142 u88 88),Z5495,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1866 u104 104),Z6434,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2713 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R (R Z4640 u60 60) u103 103) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1342,(R (R Z5699 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2162,(R (R Z6749 u16 16) u80 80),Z2162,Z2162⟩,⟨Z2946,Z7516,Z2946,Z2946⟩⟩,⟨⟨Z561,Z4855,Z561,Z561⟩,⟨(R u29 Z1477 29),Z5968,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2307 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3375,Z7785,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,(R (R Z5190 u60 60) u124 124),Z979,Z979⟩,⟨Z1765,Z6278,Z1765,Z1765⟩,⟨(R u49 Z2523 49),Z7209,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u102 Z277 102),Z4239,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1192,Z5538,Z1192,Z1192⟩,⟨(R (R u102 Z1974 102) u104 104),Z6536,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u102 Z2777 102),(R (R Z7421 u16 16) u80 80),(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z474,(R (R Z4710 u60 60) u124 124),Z474,Z474⟩,⟨Z1359,(R (R Z5747 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2198,(R (R Z6789 u16 16) u80 80),Z2198,Z2198⟩,⟨Z2999,Z7564,Z2999,Z2999⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4895 u60 60) u124 124),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1498 93),Z6004,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2328 109),(R (R Z7053 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7838,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3854,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z998 20),(R Z5267 u127 127),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1819,(R (R (R Z6320 u16 16) u80 80) u104 104),Z1819,Z1819⟩,⟨(R u113 Z2558 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z308,(R (R Z4410 u60 60) u124 124),Z308,Z308⟩,⟨(R u24 Z1210 24),(R (R Z5578 u60 60) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2037,Z6592,Z2037,Z2037⟩,⟨(R Z2836 u103 103),(R (R Z7454 u16 16) u80 80),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z504,(R Z4743 u103 103),Z504,Z504⟩,⟨Z1396,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1396,Z1396⟩,⟨Z2239,Z6814,Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7697 u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4954,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),Z6086,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z7077 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,Z3575⟩⟩,⟨⟨⟨Z141,(R Z4019 u103 103),Z141,Z141⟩,⟨(R u93 Z1076 93),Z5420,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,Z6378,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z7351,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4542 u60 60) u124 124),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2115 109),Z6660,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u24 Z2856 24),(R (R Z7475 u16 16) u80 80),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z542,Z4816,Z542,Z542⟩,⟨(R u20 Z1424 20),Z5858,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2269,Z6849,Z2269,Z2269⟩,⟨(R u64 Z3272 64),Z7736,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5033 u60 60) u103 103) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1582 93),Z6144,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R Z7120 u104 104),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z746 u16 16),(R (R Z5044 u60 60) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 (R u24 Z1621 24) 64),Z6162,(R u64 (R u24 Z1621 24) 64),(R u64 (R u24 Z1621 24) 64)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7137 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩⟩,⟨⟨(R u20 Z161 20),Z4043,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u24 Z1098 24),(R (R Z5440 u60 60) u124 124),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1846,Z6410,Z1846,Z1846⟩,⟨(R Z2649 u60 60),(R Z7370 u104 104),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z353,(R (R Z4579 u60 60) u124 124),Z353,Z353⟩,⟨Z1321,(R (R Z5660 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2133,Z6680,Z2133,Z2133⟩,⟨Z2867,(R (R Z7486 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨Z547,Z4822,Z547,Z547⟩,⟨Z1442,(R (R Z5866 u60 60) u124 124),Z1442,Z1442⟩,⟨Z2277,(R Z6858 u104 104),Z2277,Z2277⟩,⟨(R u64 Z3280 64),Z7748,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3725,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z5146,Z883,Z883⟩,⟨Z1727,Z6244,Z1727,Z1727⟩,⟨(R u113 Z2511 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4175,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1148,(R Z5505 u127 127),Z1148,Z1148⟩,⟨(R u109 (R u102 Z1906 102) 109),Z6496,(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨Z2762,(R (R Z7407 u16 16) u80 80),Z2762,Z2762⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4664 u60 60) u124 124),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1348,(R (R Z5714 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2178,Z6774,Z2178,Z2178⟩,⟨Z2979,Z7525,Z2979,Z2979⟩⟩,⟨⟨Z567,(R (R Z4865 u60 60) u124 124),Z567,Z567⟩,⟨(R u93 Z1487 93),Z5978,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2316 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3413,(R Z7801 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3795,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z985 u84 84),(R Z5227 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1789,(R (R Z6294 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u49 Z2530 49),(R Z7269 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z285,Z4318,Z285,Z285⟩,⟨(R Z1198 u88 88),(R Z5559 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1981,Z6546,Z1981,Z1981⟩,⟨Z2787,(R (R Z7440 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z486,(R (R Z4724 u60 60) u124 124),Z486,Z486⟩,⟨Z1380,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1380,Z1380⟩,⟨Z2212,Z6797,Z2212,Z2212⟩,⟨Z3045,(R Z7606 u104 104),Z3045,Z3045⟩⟩,⟨⟨Z599,(R Z4900 u127 127),Z599,Z599⟩,⟨(R u29 Z1505 29),Z6016,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2335 45),Z7061,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u20 Z1003 20),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1824,(R (R Z6334 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u49 Z2579 49),Z7311,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z320,Z4431,Z320,Z320⟩,⟨(R u24 Z1215 24),(R Z5590 u103 103),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2048,(R Z6608 u104 104),Z2048,Z2048⟩,⟨Z2843,(R (R Z7459 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨Z510,Z4761,Z510,Z510⟩,⟨Z1408,(R (R Z5834 u103 103) u127 127),Z1408,Z1408⟩,⟨Z2244,(R Z6831 u104 104),Z2244,Z2244⟩,⟨Z3202,(R Z7706 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4976 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1555 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2385 45),Z7085,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3690,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z767,(R (R (R Z5055 u60 60) u124 124) u127 127),Z767,Z767⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z6182,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R (R Z2486 u80 80) u104 104) u128 128),(R Z7145 u104 104),(R (R (R Z2486 u80 80) u104 104) u128 128),(R (R (R Z2486 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z176,Z4071,Z176,Z176⟩,⟨(R u24 Z1111 24),Z5462,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1853,(R Z6418 u104 104),Z1853,Z1853⟩,⟨(R (R Z2676 u84 84) u124 124),Z7384,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4587 u127 127),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1328,(R Z5681 u103 103),Z1328,Z1328⟩,⟨Z2152,(R (R Z6733 u16 16) u80 80),Z2152,Z2152⟩,⟨(R (R (R Z2892 u88 88) u104 104) u128 128),Z7495,(R (R (R Z2892 u88 88) u104 104) u128 128),(R (R (R Z2892 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z554,Z4831,Z554,Z554⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R (R Z5870 u60 60) u124 124) u127 127),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2286,Z6864,Z2286,Z2286⟩,⟨Z3326,(R Z7770 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z930 u84 84),Z5173,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z6260,Z1736,Z1736⟩,⟨(R u113 Z2515 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4183,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1155 24),(R (R Z5518 u60 60) u124 124),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u102 Z1967 102),(R Z6504 u104 104),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2770 102),(R (R Z7413 u16 16) u80 80),(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4684 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1352,Z5734,Z1352,Z1352⟩,⟨Z2185,(R (R Z6782 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2991,Z7534,Z2991,Z2991⟩⟩,⟨⟨Z575,(R (R (R Z4880 u60 60) u103 103) u124 124),Z575,Z575⟩,⟨(R u93 Z1491 93),Z5990,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2320 109),(R (R Z6944 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3433,(R Z7808 u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z991 20),(R (R Z5244 u60 60) u124 124),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1801,(R (R Z6300 u16 16) u80 80),Z1801,Z1801⟩,⟨(R u113 Z2551 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4360 u60 60) u124 124),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u24 Z1203 24),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1990,Z6574,Z1990,Z1990⟩,⟨Z2807,(R (R Z7446 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨Z495,(R Z4731 u127 127),Z495,Z495⟩,⟨Z1388,(R (R Z5780 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2224,Z6803,Z2224,Z2224⟩,⟨(R Z3049 u124 124),Z7620,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z606,Z4910,Z606,Z606⟩,⟨(R u29 Z1510 29),(R (R Z6042 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R (R Z7069 u16 16) u80 80),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 (R u20 Z1007 20) 24),Z5299,(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1828,Z6350,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z7323,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z329,(R (R Z4460 u60 60) u124 124),Z329,Z329⟩,⟨(R u24 (R u20 Z1219 20) 24),(R Z5609 u103 103),(R u24 (R u20 Z1219 20) 24),(R u24 (R u20 Z1219 20) 24)⟩,⟨(R Z2054 u38 38),(R Z6624 u104 104),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u64 Z2848 64),(R (R (R Z7464 u16 16) u80 80) u104 104),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z518,(R (R Z4781 u60 60) u124 124),Z518,Z518⟩,⟨Z1412,(R (R Z5840 u60 60) u124 124),Z1412,Z1412⟩,⟨Z2251,Z6837,Z2251,Z2251⟩,⟨(R Z3208 u128 128),(R Z7710 u104 104),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4988 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1565 29),Z6128,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2395 45),Z7093,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z774 u80 80),Z5116,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6202 u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2492 49),Z7164,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z185,(R (R Z4111 u60 60) u124 124),Z185,Z185⟩,⟨Z1138,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1138,Z1138⟩,⟨Z1860,Z6426,Z1860,Z1860⟩,⟨(R (R Z2680 u84 84) u124 124),(R (R Z7398 u16 16) u80 80),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z366,(R Z4635 u103 103),Z366,Z366⟩,⟨Z1335,Z5694,Z1335,Z1335⟩,⟨Z2159,Z6742,Z2159,Z2159⟩,⟨(R u113 Z2933 113),Z7499,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R Z4846 u60 60) u124 124),Z558,Z558⟩,⟨(R (R Z1465 u84 84) u124 124),Z5958,(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R Z2294 u124 124),Z6872,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3352,Z7776,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z934,(R (R Z5180 u60 60) u124 124),Z934,Z934⟩,⟨(R u102 Z1755 102),Z6267,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2519 113),Z7204,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z270 u38 38),Z4215,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1186,(R (R Z5529 u60 60) u124 124),Z1186,Z1186⟩,⟨(R (R u102 Z1971 102) u104 104),Z6516,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2774 102),(R (R Z7418 u16 16) u80 80),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z459,(R (R Z4698 u60 60) u124 124),Z459,Z459⟩,⟨Z1356,(R (R Z5740 u60 60) u124 124),Z1356,Z1356⟩,⟨Z2189,(R (R Z6786 u16 16) u80 80),Z2189,Z2189⟩,⟨(R Z2995 u124 124),Z7552,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4888 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1495 93),(R Z5998 u104 104),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2324 109),Z7004,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,Z7821,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R u20 Z995 20) 24),Z5256,(R u24 (R u20 Z995 20) 24),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1815,(R (R Z6314 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u113 Z2555 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u102 Z293 102),Z4399,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u24 (R u20 Z1207 20) 24),Z5573,(R u24 (R u20 Z1207 20) 24),(R u24 (R u20 Z1207 20) 24)⟩,⟨Z1999,Z6584,Z1999,Z1999⟩,⟨Z2820,(R (R Z7450 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z499,Z4737,Z499,Z499⟩,⟨Z1393,(R Z5819 u103 103),Z1393,Z1393⟩,⟨Z2236,Z6811,Z2236,Z2236⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7689 u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z613 u80 80),Z4923,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1530 93),Z6066,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2361 109),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3561⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1042,(R Z5309 u127 127),Z1042,Z1042⟩,⟨Z1832,Z6366,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z7345 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,(R (R Z4503 u60 60) u124 124),Z340,Z340⟩,⟨Z1278,(R (R Z5635 u60 60) u124 124),Z1278,Z1278⟩,⟨(R u45 Z2084 45),Z6640,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u24 Z2853 24),(R (R Z7469 u16 16) u80 80),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z536,Z4809,Z536,Z536⟩,⟨Z1416,(R (R (R Z5851 u60 60) u124 124) u127 127),Z1416,Z1416⟩,⟨Z2260,Z6843,Z2260,Z2260⟩,⟨(R u64 Z3266 64),Z7718,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z5009 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1569 29),(R Z6138 u104 104),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2409 109),Z7101,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5135 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6234 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2507 113),Z7174,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4151,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1143 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1867 u104 104),Z6436,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2719 113),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z380,(R Z4643 u103 103),Z380,Z380⟩,⟨Z1343,(R Z5701 u127 127),Z1343,Z1343⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨Z2965,Z7517,Z2965,Z2965⟩⟩,⟨⟨Z562,(R (R Z4856 u60 60) u124 124),Z562,Z562⟩,⟨(R u29 Z1483 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2312 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3384,Z7788,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3767,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R (R Z5191 u60 60) u124 124) u127 127),Z980,Z980⟩,⟨Z1770,Z6280,Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z7212,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z281,(R (R Z4242 u60 60) u124 124),Z281,Z281⟩,⟨Z1193,(R (R Z5539 u60 60) u124 124),Z1193,Z1193⟩,⟨(R u102 Z1975 102),(R Z6538 u104 104),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2778,(R (R Z7434 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z475,(R (R Z4711 u60 60) u124 124),Z475,Z475⟩,⟨Z1360,Z5748,Z1360,Z1360⟩,⟨Z2199,(R (R Z6790 u16 16) u80 80),Z2199,Z2199⟩,⟨Z3011,Z7579,Z3011,Z3011⟩⟩,⟨⟨(R Z591 u16 16),Z4896,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1499 93),Z6006,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2329,Z7054,Z2329,Z2329⟩,⟨Z3462,Z7840,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3855,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u20 Z999 20),(R Z5269 u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1820,(R (R Z6322 u16 16) u80 80),Z1820,Z1820⟩,⟨Z2574,(R (R Z7305 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z309,(R (R Z4412 u60 60) u124 124),Z309,Z309⟩,⟨(R u24 Z1211 24),(R (R Z5581 u60 60) u124 124),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2038,Z6594,Z2038,Z2038⟩,⟨(R (R Z2837 u103 103) u127 127),(R (R Z7455 u16 16) u80 80),(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩⟩,⟨⟨Z506,Z4744,Z506,Z506⟩,⟨Z1400,(R (R Z5827 u103 103) u127 127),Z1400,Z1400⟩,⟨Z2240,Z6815,Z2240,Z2240⟩,⟨Z3158,Z7698,Z3158,Z3158⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4955,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),Z6096,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2365 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4034,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u93 Z1077 93),(R Z5423 u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,Z6380,Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z7360,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z349 u103 103),(R (R Z4543 u60 60) u124 124),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1292 93),(R (R Z5647 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2116 109),Z6662,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 Z2857 64),(R (R Z7477 u16 16) u80 80),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z543,(R Z4818 u103 103),Z543,Z543⟩,⟨Z1425,(R Z5859 u127 127),Z1425,Z1425⟩,⟨Z2270,Z6850,Z2270,Z2270⟩,⟨(R u64 Z3273 64),(R Z7741 u104 104),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z722,(R (R Z5035 u103 103) u127 127),Z722,Z722⟩,⟨(R u93 Z1590 93),Z6146,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2435,Z7121,Z2435,Z2435⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z747 u16 16),(R (R Z5048 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 (R u24 Z1624 24) 64),Z6170,(R u64 (R u24 Z1624 24) 64),(R u64 (R u24 Z1624 24) 64)⟩,⟨(R (R Z2483 u80 80) u104 104),Z7138,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z163,(R Z4047 u127 127),Z163,Z163⟩,⟨(R u24 Z1099 24),Z5459,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1847,Z6412,Z1847,Z1847⟩,⟨Z2660,(R Z7375 u104 104),Z2660,Z2660⟩⟩,⟨⟨Z354,(R (R Z4580 u60 60) u124 124),Z354,Z354⟩,⟨Z1322,(R Z5664 u103 103),Z1322,Z1322⟩,⟨Z2136,Z6696,Z2136,Z2136⟩,⟨(R (R Z2889 u88 88) u104 104),Z7490,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z548,(R (R Z4823 u60 60) u124 124),Z548,Z548⟩,⟨Z1445,(R (R (R Z5867 u60 60) u124 124) u127 127),Z1445,Z1445⟩,⟨Z2279,(R Z6859 u104 104),Z2279,Z2279⟩,⟨(R u64 Z3284 64),Z7754,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3726,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z894 20),(R (R Z5154 u60 60) u124 124),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R Z1733 u38 38),Z6252,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2512 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4179 u60 60) u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1149 24),(R (R Z5506 u60 60) u124 124),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u102 Z1956 102),Z6498,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2763 102),(R (R Z7408 u16 16) u80 80),(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4668,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1349,(R Z5728 u103 103),Z1349,Z1349⟩,⟨Z2182,Z6777,Z2182,Z2182⟩,⟨Z2982,Z7528,Z2982,Z2982⟩⟩,⟨⟨Z569,(R Z4876 u103 103),Z569,Z569⟩,⟨(R u93 Z1488 93),Z5980,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2317 109),(R (R Z6940 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,(R Z7803 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3799,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z986 u84 84),Z5231,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1791,(R (R Z6295 u16 16) u80 80),Z1791,Z1791⟩,⟨(R u49 Z2532 49),Z7275,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u102 Z286 102),Z4348,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1199 u88 88),(R Z5560 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1983,Z6548,Z1983,Z1983⟩,⟨Z2795,(R (R Z7442 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨Z488,(R (R (R Z4726 u60 60) u124 124) u127 127),Z488,Z488⟩,⟨Z1381,Z5768,Z1381,Z1381⟩,⟨Z2215,Z6800,Z2215,Z2215⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7608 u104 104),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z600,(R (R Z4901 u60 60) u124 124),Z600,Z600⟩,⟨(R u29 Z1506 29),Z6020,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2336 45),Z7062,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3874,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u20 Z1004 20),(R Z5290 u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1825,(R (R Z6336 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z7316,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z323,Z4454,Z323,Z323⟩,⟨(R u24 Z1216 24),(R (R Z5595 u60 60) u124 124),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2049,(R Z6614 u104 104),Z2049,Z2049⟩,⟨(R u24 Z2844 24),(R (R (R Z7461 u16 16) u80 80) u104 104),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z511,Z4772,Z511,Z511⟩,⟨Z1409,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1409,Z1409⟩,⟨Z2246,Z6833,Z2246,Z2246⟩,⟨(R Z3205 u128 128),(R Z7707 u104 104),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z671,(R Z4978 u127 127),Z671,Z671⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2386 45),Z7086,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3691,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z771 u80 80),(R (R Z5070 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z6184,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R (R Z2487 u80 80) u104 104) u128 128),(R Z7146 u104 104),(R (R (R Z2487 u80 80) u104 104) u128 128),(R (R (R Z2487 u80 80) u104 104) u128 128)⟩⟩,⟨⟨Z178,Z4075,Z178,Z178⟩,⟨Z1120,(R Z5463 u127 127),Z1120,Z1120⟩,⟨Z1854,(R Z6420 u104 104),Z1854,Z1854⟩,⟨(R Z2677 u84 84),Z7386,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z360,(R Z4627 u103 103),Z360,Z360⟩,⟨Z1329,(R Z5683 u103 103),Z1329,Z1329⟩,⟨Z2156,Z6734,Z2156,Z2156⟩,⟨(R u49 Z2895 49),Z7496,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z555,(R (R Z4835 u60 60) u124 124),Z555,Z555⟩,⟨(R Z1462 u124 124),(R (R (R Z5872 u60 60) u124 124) u127 127),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2291 u124 124),Z6869,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3333,(R Z7771 u104 104),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z931 u84 84),Z5174,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u102 Z1749 102),(R Z6262 u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u113 Z2516 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z244,(R Z4187 u127 127),Z244,Z244⟩,⟨(R u24 Z1158 24),Z5521,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u102 Z1968 102),Z6508,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2771,(R (R (R Z7415 u16 16) u80 80) u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u65 Z440 65),Z4687,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,(R (R Z5735 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2186,(R (R Z6783 u16 16) u80 80),Z2186,Z2186⟩,⟨Z2992,Z7535,Z2992,Z2992⟩⟩,⟨⟨Z579,(R Z4881 u103 103),Z579,Z579⟩,⟨(R u93 Z1492 93),Z5992,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2321 109),Z6950,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3434,(R Z7809 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3823,Z88,Z88⟩,⟨(R u20 Z992 20),Z5247,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z1812 u103 103),(R (R Z6306 u16 16) u80 80),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2552 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z290,Z4363,Z290,Z290⟩,⟨(R u24 Z1204 24),(R Z5564 u103 103),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1993,Z6576,Z1993,Z1993⟩,⟨Z2810,(R (R Z7447 u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨Z496,(R Z4732 u127 127),Z496,Z496⟩,⟨Z1390,(R (R Z5783 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2225,Z6804,Z2225,Z2225⟩,⟨(R (R Z3050 u124 124) u127 127),Z7621,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨Z607,Z4916,Z607,Z607⟩,⟨(R u93 Z1527 93),Z6046,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2358 109),(R (R Z7071 u16 16) u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3880,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R (R Z5300 u60 60) u124 124),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1829,Z6352,Z1829,Z1829⟩,⟨(R u113 Z2603 113),(R Z7324 u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z331,Z4462,Z331,Z331⟩,⟨(R u24 (R u20 Z1220 20) 24),(R (R Z5614 u60 60) u124 124),(R u24 (R u20 Z1220 20) 24),(R u24 (R u20 Z1220 20) 24)⟩,⟨Z2055,Z6630,Z2055,Z2055⟩,⟨(R u64 (R u24 Z2849 24) 64),(R (R (R Z7465 u16 16) u80 80) u104 104),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨Z519,Z4799,Z519,Z519⟩,⟨Z1413,(R (R Z5844 u60 60) u124 124),Z1413,Z1413⟩,⟨Z2253,(R Z6840 u104 104),Z2253,Z2253⟩,⟨Z3209,Z7712,Z3209,Z3209⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4999 u60 60) u124 124),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1566 29),Z6130,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2396 45),Z7098,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z776,Z5122,Z776,Z776⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6210,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2496 49),Z7168,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4112 u60 60) u124 124),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1139,(R Z5486 u103 103),Z1139,Z1139⟩,⟨Z1864,Z6428,Z1864,Z1864⟩,⟨(R u49 Z2682 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u24 Z369 24),(R (R (R Z4638 u60 60) u103 103) u124 124),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1336,(R (R Z5695 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2160,Z6743,Z2160,Z2160⟩,⟨(R u113 Z2934 113),Z7512,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R Z4851 u103 103),Z559,Z559⟩,⟨(R u29 Z1473 29),Z5960,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2298 45),Z6874,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3359,Z7780,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z941 20),(R (R Z5184 u60 60) u124 124),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u102 Z1756 102),Z6270,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u113 Z2520 113),Z7206,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z275,Z4231,Z275,Z275⟩,⟨Z1187,(R Z5534 u103 103),Z1187,Z1187⟩,⟨(R (R u102 Z1972 102) u104 104),Z6520,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2775,(R (R Z7419 u16 16) u80 80),Z2775,Z2775⟩⟩,⟨⟨Z471,(R (R Z4699 u60 60) u124 124),Z471,Z471⟩,⟨Z1357,(R Z5742 u127 127),Z1357,Z1357⟩,⟨Z2193,(R (R Z6787 u16 16) u80 80),Z2193,Z2193⟩,⟨(R Z2996 u124 124),Z7553,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4889,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1496 93),(R Z6000 u104 104),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2325 109),(R (R Z7038 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3455,Z7833,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3843,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 (R u20 Z996 20) 24),Z5264,(R u24 (R u20 Z996 20) 24),(R u24 (R u20 Z996 20) 24)⟩,⟨(R Z1817 u103 103),(R (R Z6316 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2556 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z294,Z4402,Z294,Z294⟩,⟨(R u24 (R u20 Z1208 20) 24),(R (R Z5574 u60 60) u124 124),(R u24 (R u20 Z1208 20) 24),(R u24 (R u20 Z1208 20) 24)⟩,⟨Z2035,Z6586,Z2035,Z2035⟩,⟨(R (R Z2834 u103 103) u127 127),(R (R Z7451 u16 16) u80 80),(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩⟩,⟨⟨Z500,Z4738,Z500,Z500⟩,⟨Z1394,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1394,Z1394⟩,⟨Z2237,Z6812,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7692,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4929 u103 103),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),(R Z6070 u104 104),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2362 109),(R (R Z7075 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R (R Z5310 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,Z6368,Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z7346,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z343,(R (R Z4504 u60 60) u124 124),Z343,Z343⟩,⟨(R u93 Z1281 93),Z5636,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2089 45),Z6656,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u64 Z2854 64),(R (R Z7472 u16 16) u80 80),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z539,(R (R Z4810 u60 60) u124 124),Z539,Z539⟩,⟨(R u20 Z1418 20),(R (R Z5854 u60 60) u124 124),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R Z2266 u60 60),Z6846,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 Z3267 64),Z7719,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z719 u80 80),(R Z5013 u103 103),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1580 93),(R Z6140 u104 104),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2412 109),Z7103,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5141,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6236 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4159 u103 103),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1144 u88 88),(R (R Z5500 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z1869 u104 104),Z6440,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2734,(R (R Z7404 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4647 u103 103) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1344,(R (R Z5702 u60 60) u124 124),Z1344,Z1344⟩,⟨Z2170,(R (R Z6764 u16 16) u80 80),Z2170,Z2170⟩,⟨(R Z2968 u60 60),Z7518,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z563,(R Z4858 u127 127),Z563,Z563⟩,⟨(R u93 Z1484 93),(R (R Z5972 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2313 109),(R (R Z6932 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3385,Z7792,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z981,Z5218,Z981,Z981⟩,⟨Z1786,Z6282,Z1786,Z1786⟩,⟨(R u49 Z2525 49),(R Z7240 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z4243 u60 60) u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1195 u88 88),(R Z5541 u127 127),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R u102 Z1976 102) u104 104),(R Z6540 u104 104),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u102 Z2779 102),(R (R Z7435 u16 16) u80 80),(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z478,(R (R Z4712 u60 60) u124 124),Z478,Z478⟩,⟨Z1368,(R (R Z5750 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2209,(R (R Z6791 u16 16) u80 80),Z2209,Z2209⟩,⟨Z3018,Z7582,Z3018,Z3018⟩⟩,⟨⟨Z593,(R Z4897 u127 127),Z593,Z593⟩,⟨Z1500,Z6008,Z1500,Z1500⟩,⟨(R u45 Z2330 45),Z7057,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),Z5273,(R u24 (R u20 Z1000 20) 24),(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1821,(R (R Z6326 u16 16) u80 80),Z1821,Z1821⟩,⟨Z2575,Z7307,Z2575,Z2575⟩⟩,⟨⟨Z310,Z4414,Z310,Z310⟩,⟨(R u24 (R u20 Z1212 20) 24),(R Z5583 u127 127),(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z2039,Z6596,Z2039,Z2039⟩,⟨(R (R Z2838 u103 103) u127 127),(R (R Z7456 u16 16) u80 80),(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩⟩,⟨⟨Z507,Z4745,Z507,Z507⟩,⟨Z1403,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1403,Z1403⟩,⟨Z2241,Z6816,Z2241,Z2241⟩,⟨(R u64 Z3169 64),Z7699,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4963 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1535 93),Z6106,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2382,(R (R Z7079 u16 16) u80 80),Z2382,Z2382⟩,Z3591⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4035,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u93 Z1082 93),Z5426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,Z6386,Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z7362 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4544 u60 60) u124 124),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1293 93),(R Z5649 u127 127),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2121 109),Z6664,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 (R u24 Z2858 24) 64),(R (R Z7479 u16 16) u80 80),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨Z544,Z4819,Z544,Z544⟩,⟨(R u20 Z1427 20),(R (R Z5860 u60 60) u124 124),(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2272,Z6854,Z2272,Z2272⟩,⟨(R u64 Z3274 64),(R Z7742 u104 104),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z724,Z5036,Z724,Z724⟩,⟨(R u93 Z1591 93),Z6148,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2440,Z7124,Z2440,Z2440⟩,Z3651⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26523 ok26523)
