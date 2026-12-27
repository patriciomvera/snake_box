import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s30088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 57349) (lf 57349)) (node (lf 1286299) (lf 9371864818334892130348) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 16509747227) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 9445624759837960749076) (lf 17114587351) (lf 17114587351))) (node (node (lf 9740205143286557491204) (lf 83572547584016) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11879620745) (lf 7896107283534492270646) (lf 11879620745) (lf 11879620745)) (node (lf 11953940565911115702276) (lf 1130533261996294212) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 9076870068535266164902) (lf 140750642741316) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956871) (lf 6641602569237720039448) (lf 9731956871) (lf 9731956871)) (node (lf 131403519221927) (lf 738675560167014408) (lf 131403519221927) (lf 131403519221927)) (node (lf 14832738501) (lf 8707601867903835865096) (lf 14832738501) (lf 14832738501)) (node (lf 13798700558169410289718) (lf 9445795912016963928112) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117108525670533) (lf 112160655638556) (lf 117108525670533) (lf 117108525670533)) (node (lf 6936804533563976614036) (lf 1130531059349127182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951430) (lf 8707754992490189996044) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3539297) (lf 2483101701) (lf 2483101701)) (node (lf 10551816850382935736334) (lf 7896026214343152943150) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559197) (lf 1062939682415673380) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 9445480645749396258838) (lf 1990885) (lf 1990885))) (node (node (lf 7379382255801213173892) (lf 9371720687753653223440) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745468587) (lf 7822338327135587500096) (lf 11745468587) (lf 11745468587)) (node (lf 1468220762355195910) (lf 1130533264412213352) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 9224444023324234301610) (lf 135255903092846) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 26939175837705) (lf 109961363914776) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 1098963530357309448) (lf 35737416605713) (lf 35737416605713)) (node (lf 1958031) (lf 9002893888271801679880) (lf 1958031) (lf 1958031)) (node (lf 8658002029) (lf 9445804930211334963268) (lf 8658002029) (lf 8658002029))) (node (node (lf 84023517438318590189256710) (lf 95668115193886) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 101717107859607) (lf 828747553519894548) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549285556453179416) (lf 101164599672846) (lf 1549285556453179416) (lf 1549285556453179416)) (lf 3440927))) (node (node (node (lf 13221666949) (lf 3211631) (lf 13221666949) (lf 13221666949)) (node (lf 1315106070263537668) (lf 112161863598126) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12953575599) (lf 1130533259983028262) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 135250937036836) (lf 15906709733) (lf 15906709733))) (node (node (lf 80999653353768227677749252) (lf 7527136352371890192400) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651596) (lf 9371900862525073948744) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028807) (lf 7231754255613330292744) (lf 7047028807) (lf 7047028807)) (node (lf 17114718443) (lf 8707655927592038826022) (lf 17114718443) (lf 17114718443))) (node (node (lf 1543675923) (lf 86871887822876) (lf 1543675923) (lf 1543675923)) (node (lf 12282405043) (lf 882790748511567884) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 81373255860236) (lf 14430150867) (lf 14430150867)) (node (lf 8658083937) (lf 9445840982098098176110) (lf 8658083937) (lf 8658083937))) (node (node (lf 118209782210711) (lf 1294366) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953558553) (lf 1130494776001740822) (lf 35737953558553) (lf 35737953558553)) (node (lf 1663131) (lf 9445525677347623534606) (lf 1663131) (lf 1663131)) (lf 3375405))) (node (node (node (lf 11208302727) (lf 3375485) (lf 11208302727) (lf 11208302727)) (node (lf 12282355879) (lf 105565196386356) (lf 12282355879) (lf 12282355879)) (node (lf 141300197744825) (lf 1130537658700693552) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986864231) (lf 134152230699056) (lf 7986864231) (lf 7986864231))) (node (node (lf 7526974222789667537028) (lf 9371900831738748370960) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 8707709976289488486540) (lf 1736788) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15638012041) (lf 8707538817509052563464) (lf 15638012041) (lf 15638012041)) (node (lf 9224480056519836713138) (lf 9002839867066505691184) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980840614172431630340) (lf 7822239228152575868956) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 698140415144149006) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364932) (lf 7305649320498383061004) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260675)) (node (node (lf 3825410069) (lf 7896026213243641315372) (lf 3825410069) (lf 3825410069)) (node (lf 516157) (lf 16845684774) (lf 516157) (lf 516157)) (node (lf 14832804045) (lf 91269397528596) (lf 14832804045) (lf 14832804045)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 10478020865789331144716) (lf 9371900847131911159852) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362575925) (lf 17181925504) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 91269531746326) (lf 17114587295) (lf 17114587295))) (node (node (lf 9731907719) (lf 85771570872336) (lf 9731907719) (lf 9731907719)) (node (lf 15637717129) (lf 112162400469046) (lf 15637717129) (lf 15637717129)) (node (lf 125907571875973) (lf 1130537660042870852) (lf 125907571875973) (lf 125907571875973)) (node (lf 1621353597059760200) (lf 134153707094086) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 96217938911371) (lf 94568200896536) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384938639) (lf 792718755695558664) (lf 131403384938639) (lf 131403384938639)) (node (lf 14832738445) (lf 9445480638052814864392) (lf 14832738445) (lf 14832738445)) (node (lf 140204310323383) (lf 8707746009480191049784) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 9002857884217955877012) (lf 1130537656418992142) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 9003056020057410568204) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3490065))) (node (node (node (lf 4630618117) (lf 3178857) (lf 4630618117) (lf 4630618117)) (node (lf 86441664369572064459407374) (lf 7379562416274619760686) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 1098968479434702884) (lf 1564735) (lf 1564735)) (node (lf 133056612319460) (lf 9002803823975835500566) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 11476770955) (lf 7895990169053459496976) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 116561118134336) (lf 15772016811) (lf 15772016811)) (node (lf 14430052551) (lf 1130537662458789992) (lf 14430052551) (lf 14430052551)) (node (lf 13429720636300764741676) (lf 9445480653445977653284) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1225005488064806920) (lf 9371864807339775852568) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 106114751783085) (lf 698139315498287116) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966907023) (lf 9076689871766028861448) (lf 14966907023) (lf 14966907023)) (node (lf 2089087) (lf 9445777909713082318918) (lf 2089087) (lf 2089087))) (node (node (lf 87421443301523) (lf 7822239229252087496734) (lf 87421443301523) (lf 87421443301523)) (node (lf 135801968418967) (lf 891797948303196180) (lf 135801968418967) (lf 135801968418967)) (node (lf 1810643) (lf 129751902421006) (lf 1810643) (lf 1810643)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3342703) (lf 1006706695) (lf 1006706695)) (node (lf 15369347237) (lf 9371900848231422787630) (lf 15369347237) (lf 15369347237)) (node (lf 12819292319) (lf 1130537658029604902) (lf 12819292319) (lf 12819292319)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413))) (node (node (lf 95118293049483) (lf 9371810759746200797200) (lf 95118293049483) (lf 95118293049483)) (node (lf 95119232770189) (lf 139651399532616) (lf 95119232770189) (lf 95119232770189)) (node (lf 4899512329) (lf 8707502788712033533960) (lf 4899512329) (lf 4899512329)) (node (lf 140203773452463) (lf 8707691956389057855526) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12013723795) (lf 7895981168451274506268) (lf 12013723795) (lf 12013723795)) (node (lf 16308953267) (lf 1044920335097200652) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 7305586270103599759372) (lf 14430134419) (lf 14430134419)) (lf 141304358772929)) (node (node (lf 7896026205551489900690) (lf 7527055302971760164908) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1405158271937314840) (lf 882790749182656534) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 6510321741) (lf 9002893891570336563214) (lf 6510321741) (lf 6510321741)) (lf 3506479))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981531652230) (lf 112162266251316) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 141300197695665) (lf 891813891691561016) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798631) (lf 108863999754296) (lf 7986798631) (lf 7986798631))) (node (node (lf 7527046286980976582788) (lf 139647641436176) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 26941189349415) (lf 139652339056726) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 91268592222216) (lf 15772262603) (lf 15772262603)) (node (lf 7852433461) (lf 8707746005082144538672) (lf 7852433461) (lf 7852433461))) (node (node (lf 99516071190675) (lf 7896071240443822080028) (lf 99516071190675) (lf 99516071190675)) (node (lf 101716973740181) (lf 738675560569667598) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 8560036924712169029644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3514795)) (node (node (lf 101715094462613) (lf 7527136367765052981292) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 16845832248) (lf 1564861) (lf 1564861)) (node (lf 1826911) (lf 108861583835156) (lf 1826911) (lf 1826911)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3178841) (lf 1204357) (lf 1204357)) (node (lf 85837127663780156267462668) (lf 1409068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4094074925) (lf 828752501791981604) (lf 4094074925) (lf 4094074925)) (node (lf 17248821469) (lf 108861718052886) (lf 17248821469) (lf 17248821469))) (node (node (lf 84122371432581) (lf 7526983229984559317008) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637880969) (lf 9371900852629469298742) (lf 15637880969) (lf 15637880969)) (node (lf 125908377182341) (lf 1130531063107223622) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241481) (lf 130857453863016) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671480967) (lf 7379508360984463310872) (lf 10671480967) (lf 10671480967)) (node (lf 8781442908838841073806) (lf 882790748243132424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 8707655911099364409352) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1144050111280365750) (lf 8707755023276515573828) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 7822230220957885309060) (lf 139648446742556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 65424767508531) (lf 10403086356) (lf 65424767508531) (lf 65424767508531)) (node (lf 5839167513) (lf 82472901722126) (lf 5839167513) (lf 5839167513)) (lf 3375385))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 999886538786652302) (lf 105564793733166) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 1130500274633703462) (lf 8523358271) (lf 8523358271)) (node (lf 7047258181) (lf 9445624760937472376854) (lf 7047258181) (lf 7047258181))) (node (node (lf 7453250302387237781643) (lf 7084360451406527102992) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131661) (lf 1572928) (lf 26941055131661) (lf 26941055131661)) (node (lf 15503909063) (lf 1130537662727225452) (lf 15503909063) (lf 15503909063)) (node (lf 130307833233580) (lf 9445615761434799013924) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 9731956877) (lf 117657945423896) (lf 9731956877) (lf 9731956877)) (node (lf 106114751783057) (lf 16845471756) (lf 106114751783057) (lf 106114751783057)) (node (lf 1843405) (lf 9445777875628221857800) (lf 1843405) (lf 1843405)) (node (lf 141304358953199) (lf 9445831952908610863174) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100615985504407) (lf 7822320294045380313118) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 1130534358286712852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 140747018862606) (lf 1827027) (lf 1827027)) (lf 3309861))) (node (node (node (lf 1543626759) (lf 3162487) (lf 1543626759) (lf 1543626759)) (node (lf 125906229502117) (lf 123156980039726) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325151) (lf 1130511270421233712) (lf 17114325151) (lf 17114325151)) (node (lf 16443547813) (lf 135251071254566) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743109) (lf 109960827043856) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304007577765) (lf 9371900864724097204300) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147973) (lf 6493920521460625080328) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990771) (lf 8781713119864653971494) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 7084333436405832597532) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 1071941932861472780) (lf 31339638579221) (lf 31339638579221)) (node (lf 7852433429) (lf 96766418878476) (lf 7852433429) (lf 7852433429)) (lf 141304291655872)) (node (node (lf 1253401) (lf 7084360466799689891884) (lf 1253401) (lf 1253401)) (node (lf 12953526455) (lf 1130531059885998102) (lf 12953526455) (lf 12953526455)) (node (lf 761941) (lf 8707908115977032499214) (lf 761941) (lf 761941)) (lf 3309873))) (node (node (node (lf 7305658333200028598407) (lf 3383707) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 1474612) (lf 15637733541) (lf 15637733541)) (node (lf 1153027620231151792) (lf 1071957876786708536) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 135252279214136) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 7526974227183351070744) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060967) (lf 698134917183275016) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 108860778528776) (lf 15772246155) (lf 15772246155)) (node (lf 134706416615604) (lf 9445615768031868780592) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 117110136283283) (lf 7527172387765978988572) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573461) (lf 792718756098211854) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839052823) (lf 9445525676248111906828) (lf 5839052823) (lf 5839052823)) (lf 3227913)) (node (node (lf 84122707067016) (lf 105564659515436) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 16845946950) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 134150351650836) (lf 8523604055) (lf 8523604055)) (lf 3473729)))) (node (node (node (node (lf 80273610948740) (lf 3375457) (lf 80273610948740) (lf 80273610948740)) (node (lf 990895282651873428) (lf 98967723868206) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499757) (lf 891802896575283236) (lf 499757) (lf 499757)) (node (lf 942183) (lf 135249997512726) (lf 942183) (lf 942183))) (node (node (lf 13490004101) (lf 7379472327789397770256) (lf 13490004101) (lf 13490004101)) (node (lf 1044936279761125512) (lf 139650191573046) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1026937276696404100) (lf 1098987171132375110) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 13355938164705535279146) (lf 134156257230956) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187857) (lf 7527136356769936703512) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 1130531058946473992) (lf 1450033) (lf 1450033)) (node (lf 1827015) (lf 9445525674049088651272) (lf 1827015) (lf 1827015)) (node (lf 9372058511608756486326) (lf 9445777908613570691140) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 47832447000599) (lf 94568603549726) (lf 47832447000599) (lf 47832447000599)) (node (lf 65424633159703) (lf 747682760227078164) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510256201) (lf 9445408583757311688718) (lf 6510256201) (lf 6510256201)) (lf 3440925))) (node (node (node (lf 10000375941) (lf 3195245) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 109962840309806) (lf 1351717) (lf 1351717)) (node (lf 4228243487) (lf 891803996086911014) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 107763145932836) (lf 7315693605) (lf 7315693605))) (node (node (lf 42333143965709) (lf 7379517363785671557136) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723173) (lf 112163608428616) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 1130538762373087342) (lf 1646665) (lf 1646665)) (node (lf 130307430383788) (lf 9445795905419894161444) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 11879456909) (lf 139648178307096) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 1130494775330652172) (lf 12953460881) (lf 12953460881)) (node (lf 1843345) (lf 9445831918823750402056) (lf 1843345) (lf 1843345)) (node (lf 9445881521099733975230) (lf 9003083094431732973676) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 118209782161559) (lf 112160789856286) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653868811560468630) (lf 16845553686) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 9076545759876487626766) (lf 1728715) (lf 1728715)) (lf 3227943))) (node (node (node (lf 4764917767) (lf 3342711) (lf 4764917767) (lf 4764917767)) (node (lf 1324114369164197927) (lf 100067638165556) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 11806492703664705601592) (lf 1130531061630828592) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449944167) (lf 108863462883376) (lf 7449944167) (lf 7449944167))) (node (node (lf 112710479093893) (lf 112159850332176) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739076749) (lf 139651667968076) (lf 130303739076749) (lf 130303739076749)) (node (lf 128106595147913) (lf 6051207670890045292552) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443662515) (lf 9445831935316424818726) (lf 16443662515) (lf 16443662515))) (node (node (lf 46732801155093) (lf 9371729701549977747484) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 1107970729880502284) (lf 31339638464533) (lf 31339638464533)) (node (lf 117112149942421) (lf 129751768203276) (lf 117112149942421) (lf 117112149942421)) (lf 3187075)) (node (node (lf 1677910025) (lf 98967589650476) (lf 1677910025) (lf 1677910025)) (node (lf 106115288703129) (lf 1130538756467507222) (lf 106115288703129) (lf 106115288703129)) (node (lf 761885) (lf 9445840929321540042766) (lf 761885) (lf 761885)) (lf 3424567))) (node (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416508041) (lf 7896071254737473241142) (lf 12416508041) (lf 12416508041)) (node (lf 46734412161093) (lf 891820488761327684) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911015) (lf 129755526299716) (lf 16040911015) (lf 16040911015))) (node (node (lf 9961448974183116652550) (lf 9371648634557661675544) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026049777679) (lf 698139315229851656) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980293) (lf 134149546344456) (lf 13758980293) (lf 13758980293)) (node (lf 134705476960436) (lf 9445624775231123537968) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 99516071190661) (lf 9371846795140289593372) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702591025301) (lf 1130511268139532302) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211661586583) (lf 8560172032700990390284) (lf 118211661586583) (lf 118211661586583)) (lf 3195149)) (node (node (lf 101165338624136) (lf 109962706092076) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056383) (lf 16846258284) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 7231916391796985692180) (lf 1843423) (lf 1843423)) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 1302683) (lf 7896161321232462676012) (lf 1302683) (lf 1302683)) (node (lf 2056363) (lf 16510050422) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 8707908119275567382548) (lf 14967038111) (lf 14967038111))) (node (node (lf 9740205143287027277830) (lf 9371630615761105649680) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637815461) (lf 109963377180726) (lf 15637815461) (lf 15637815461)) (node (lf 117111747322053) (lf 1071964473856475204) (lf 117111747322053) (lf 117111747322053)) (node (lf 1908841) (lf 127556637229126) (lf 1908841) (lf 1908841))) (node (node (lf 96217938927759) (lf 7527046284777389129752) (lf 96217938927759) (lf 96217938927759)) (node (lf 131403384971431) (lf 1130493675550572552) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480325) (lf 9445471630853560107016) (lf 15906480325) (lf 15906480325)) (node (lf 140204310421719) (lf 9445804919216218685488) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136348821) (lf 9371864809538799108124) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857885867424759972) (lf 1130533258372415502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 999917328870719638) (lf 9076689873965052117004) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375377))) (node (node (node (lf 4630585349) (lf 3162467) (lf 4630585349) (lf 4630585349)) (node (lf 10551960965571011592206) (lf 100067235512366) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12685058221) (lf 1130533259848810532) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 6789194535126662774806) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 6715398548333900709904) (lf 1138699) (lf 1138699)) (node (lf 11611234443) (lf 7896125303430559924288) (lf 11611234443) (lf 11611234443)) (node (lf 1468229558448218118) (lf 1071984265065775208) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1941613) (lf 140753461313646) (lf 1941613) (lf 1941613))) (node (node (lf 1224988445433233416) (lf 109961363914776) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1369129474381430828) (lf 1130537656016338952) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040681671) (lf 9445615746041636225032) (lf 16040681671) (lf 16040681671)) (node (lf 1711438234930348092) (lf 9445831951809099235396) (lf 1711438234930348092) (lf 1711438234930348092))) (node (node (lf 84023517546408279848181778) (lf 9371729702649489375262) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 135802102669479) (lf 1130504671472320532) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 107761669537806) (lf 778315) (lf 778315)) (lf 3473695))) (node (node (node (lf 13221798021) (lf 3244399) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927599370608644) (lf 7896161322331974303790) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12953575583) (lf 1071947981182058534) (lf 12953575583) (lf 12953575583)) (node (lf 16443580645) (lf 140748495257636) (lf 16443580645) (lf 16443580645))) (node (node (lf 81000834017446539126980612) (lf 7822284257551779889168) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238057828838834188) (lf 117661166649416) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 4899528713) (lf 9002641686692668473352) (lf 4899528713) (lf 4899528713)) (node (lf 140203773485231) (lf 9002803832771928522790) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10134659219) (lf 6420241642551826022428) (lf 10134659219) (lf 10134659219)) (node (lf 12148170899) (lf 1130511268005314572) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 7231790286609372577804) (lf 16309199059) (lf 16309199059)) (lf 8658083905)) (node (node (lf 118209782145159) (lf 139648580960286) (lf 118209782145159) (lf 118209782145159)) (node (lf 35737953542169) (lf 792718756635082774) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956932425629850) (lf 8707691943194918322190) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3391789))) (node (node (node (lf 13355786375) (lf 3391869) (lf 13355786375) (lf 13355786375)) (node (lf 11745419399) (lf 7822320306140008218676) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 1130538758212337712) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 135251742343216) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046280383705464964) (lf 117657408552976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8707709974640019669132) (lf 139652204838996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044945627757707400) (lf 9076473698983914684424) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 2007157) (lf 9076626843361478115376) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840616371454885892) (lf 100066027552796) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568025198314593337364) (lf 1130485979371716622) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 990909030104334484) (lf 8707601870102859120652) (lf 990909030104334484) (lf 990909030104334484)) (lf 3285391)) (node (node (lf 3825410057) (lf 100067101294636) (lf 3825410057) (lf 3825410057)) (node (lf 499755) (lf 11812429872) (lf 499755) (lf 499755)) (node (lf 14832803997) (lf 96766955749396) (lf 14832803997) (lf 14832803997)) (lf 3391803)))) (node (node (node (node (lf 1161938600137375748) (lf 3342663) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10478164980977407000588) (lf 117659287601196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362575917) (lf 747687708499165220) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 96767089967126) (lf 1843297) (lf 1843297))) (node (node (lf 10268778631) (lf 85771570872336) (lf 10268778631) (lf 10268778631)) (node (lf 12416589961) (lf 7896161326730020814902) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 1107993270875504708) (lf 125908377247941) (lf 125908377247941)) (node (lf 197919140266056) (lf 135253218738246) (lf 197919140266056) (lf 197919140266056))) (node (node (lf 10671480971) (lf 94568200896536) (lf 10671480971) (lf 10671480971)) (node (lf 131404458745999) (lf 1130500272620437512) (lf 131404458745999) (lf 131404458745999)) (node (lf 15906480269) (lf 7231916385199915925512) (lf 15906480269) (lf 15906480269)) (node (lf 140204310192311) (lf 8707755016679445807160) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7822230220957885309074) (lf 9371900838335818137628) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9002857885867424645268) (lf 1130538755930636302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 9003083041655174840332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3211625) (lf 2483200005) (lf 2483200005)) (node (lf 105014031999119) (lf 7527136368864564609070) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592311) (lf 1130537657895387172) (lf 4362592311) (lf 4362592311)) (node (lf 1876069) (lf 9076590800270807924758) (lf 1876069) (lf 1876069))) (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (node (lf 15771984011) (lf 9371900858127027437632) (lf 15771984011) (lf 15771984011)) (node (lf 13490512007) (lf 1108013062084804712) (lf 13490512007) (lf 13490512007)) (node (lf 130307900154029) (lf 7305703376888051138596) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1225005488064790536) (lf 116558433779736) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 97318524526737) (lf 1130484879725854732) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040648847) (lf 9445624753240890982408) (lf 16040648847) (lf 16040648847)) (node (lf 70927023792239) (lf 9003074066341757288518) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 100615582834835) (lf 100066161770526) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322663) (lf 1130512368053829652) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810635) (lf 130851414065166) (lf 1810635) (lf 1810635)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3482023) (lf 1543577607) (lf 1543577607)) (node (lf 12148056197) (lf 8265105211006091182126) (lf 12148056197) (lf 12148056197)) (node (lf 17114325175) (lf 1130538757541249062) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 108862791794726) (lf 15906676933) (lf 15906676933))) (node (node (lf 112710479093899) (lf 7527172381168909221904) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125925) (lf 139651399532616) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 9002650693891923230728) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 8707745999584586399782) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 94568469331996) (lf 14161207443) (lf 14161207443)) (node (lf 16308920467) (lf 1130531059214909452) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 9076473701182937939980) (lf 1744981) (lf 1744981)) (lf 17249059040)) (node (node (lf 7896026202252887867526) (lf 7822203208151649861676) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 106115288719541) (lf 891797948437413910) (lf 106115288719541) (lf 106115288719541)) (node (lf 794717) (lf 9445615749340171108366) (lf 794717) (lf 794717)) (lf 3178801))) (node (node (node (lf 11208417415) (lf 3506557) (lf 11208417415) (lf 11208417415)) (node (lf 11879637157) (lf 112162266251316) (lf 11879637157) (lf 11879637157)) (node (lf 869299194305118384) (lf 1130512370469748792) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 127555697705016) (lf 6912794663) (lf 6912794663))) (node (node (lf 1171471) (lf 139647641436176) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 1835104) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 96766150443016) (lf 13758980235) (lf 13758980235)) (node (lf 13724904574675183108148) (lf 8781532981377116962864) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117108257235091) (lf 105563585773596) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025331) (lf 1130493675953225742) (lf 134702591025331) (lf 134702591025331)) (node (lf 1098999269653250196) (lf 9445480640251838119948) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3547567)) (node (node (lf 101715094462601) (lf 7822284272944942678060) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 13154607172) (lf 1548467) (lf 1548467)) (node (lf 6510338135) (lf 127553281785876) (lf 6510338135) (lf 6510338135)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3211609) (lf 1138823) (lf 1138823)) (node (lf 103914386137229) (lf 139649520484396) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074909) (lf 1130504672546062372) (lf 4094074909) (lf 4094074909)) (node (lf 140752589668572) (lf 127553416003606) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 9731907717) (lf 86871082516496) (lf 9731907717) (lf 9731907717)) (node (lf 828759099600830600) (lf 117659958689846) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1026937276964864197) (lf 1130533262130511942) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 128108541542600) (lf 135255500439656) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11745222791) (lf 98966247473176) (lf 11745222791) (lf 11745222791)) (node (lf 8781505959783715651726) (lf 1130511267736879112) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663175) (lf 8781442887394336833544) (lf 1663175) (lf 1663175)) (node (lf 1144050111280234678) (lf 9002902928456405270596) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1237015) (lf 139648446742556) (lf 1237015) (lf 1237015)) (node (lf 31339772698647) (lf 16845537300) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510272585) (lf 6124994650483552600078) (lf 6510272585) (lf 6510272585)) (lf 3424537))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 999903581552459926) (lf 105564793733166) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 1130504672680280102) (lf 4228309039) (lf 4228309039)) (node (lf 7047258149) (lf 9445804904922567524374) (lf 7047258149) (lf 7047258149))) (node (node (lf 1155085) (lf 98965710602256) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 139650862661696) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036103) (lf 1099009161364930670) (lf 14430036103) (lf 14430036103)) (node (lf 1067481769849749676) (lf 8707755005684329529380) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731956873) (lf 9371909843336049639448) (lf 9731956873) (lf 9731956873)) (node (lf 12953460909) (lf 738675560435449868) (lf 12953460909) (lf 12953460909)) (node (lf 1679505) (lf 9003074032256896827400) (lf 1679505) (lf 1679505)) (node (lf 141304358953151) (lf 9445840960107865620550) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 118208171548823) (lf 109961766567966) (lf 118208171548823) (lf 118208171548823)) (node (lf 9076653869361651925142) (lf 1098963531162615828) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827019) (lf 8707601871202370748430) (lf 1827019) (lf 1827019)) (lf 3326245))) (node (node (node (lf 2617368583) (lf 3211639) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631049348) (lf 1425454) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1581121) (lf 891809493645049904) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 140748629475366) (lf 15369543845) (lf 15369543845))) (node (node (lf 95118293082253) (lf 109960827043856) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511117) (lf 117661435084876) (lf 103915728511117) (lf 103915728511117)) (node (lf 110514274869385) (lf 8707529810309797806088) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986913395) (lf 9003074048749571244070) (lf 7986913395) (lf 7986913395))) (node (node (lf 29139004465171) (lf 7895990175650529263644) (lf 29139004465171) (lf 29139004465171)) (node (lf 64325255864371) (lf 1130534357749841932) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327672045637) (lf 101164465455116) (lf 64327672045637) (lf 64327672045637)) (lf 141304291655872)) (node (node (lf 13745439023113) (lf 7527082324569524437036) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288719513) (lf 1130533258909286422) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241820701) (lf 9003074035555431710734) (lf 6241820701) (lf 6241820701)) (lf 3424565))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 12416589991) (lf 139650057355316) (lf 12416589991) (lf 12416589991)) (node (lf 1153027620231119024) (lf 1130534360702631992) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 140749837434936) (lf 15638257831) (lf 15638257831))) (node (node (lf 25840603750411) (lf 7895909108658213191704) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026184060943) (lf 1130480481410842632) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 127552476479496) (lf 1679437) (lf 1679437)) (node (lf 134706416484532) (lf 8560181059691454447664) (lf 134706416484532) (lf 134706416484532))) (node (node (lf 86321931657349) (lf 7822320292945868685340) (lf 86321931657349) (lf 86321931657349)) (node (lf 103916265447573) (lf 828747553117241358) (lf 103916265447573) (lf 103916265447573)) (node (lf 7986667543) (lf 7305739392490930634764) (lf 7986667543) (lf 7986667543)) (lf 3260681)) (node (node (lf 101165338640532) (lf 7527172396562072010796) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 15570526312) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 135249863294996) (lf 6376054815) (lf 6376054815)) (lf 3506497)))) (node (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 990895282651873420) (lf 7084369475098456277038) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499741) (lf 1130512369127571492) (lf 499741) (lf 499741)) (node (lf 1594336947366314084) (lf 6789140491931134230550) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 10268844169) (lf 7822194185559232315408) (lf 10268844169) (lf 10268844169)) (node (lf 1044936280432230536) (lf 7527172407557188288576) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 1026937276964839556) (lf 1130537660177088582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040960235) (lf 135255768875116) (lf 16040960235) (lf 16040960235))) (node (node (lf 9346855575561) (lf 105563317338136) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737416622125) (lf 1130533257969762312) (lf 35737416622125) (lf 35737416622125)) (node (lf 1958087) (lf 8707691939896383438856) (lf 1958087) (lf 1958087)) (node (lf 2089211) (lf 9003074065242245660740) (lf 2089211) (lf 2089211))) (node (node (lf 30238650327059) (lf 6715398556030482104350) (lf 30238650327059) (lf 30238650327059)) (node (lf 93694038668630720082395158) (lf 1130494775867523092) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510256153) (lf 90169483231246) (lf 6510256153) (lf 6510256153)) (lf 3490077))) (node (node (node (lf 11074117765) (lf 3244397) (lf 11074117765) (lf 11074117765)) (node (lf 1315079681447600132) (lf 7822338317239982850094) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 8523341871) (lf 1130512369261789222) (lf 8523341871) (lf 8523341871)) (node (lf 7852564549) (lf 108862657576996) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217707533) (lf 7822239221555506102288) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 112163608428616) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899528773) (lf 1130538762775740532) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 9445804912619148918820) (lf 1957999) (lf 1957999))) (node (node (lf 11879456905) (lf 139648178307096) (lf 11879456905) (lf 11879456905)) (node (lf 864788446912544912) (lf 792718755963994124) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101173961) (lf 78074720927756) (lf 15101173961) (lf 15101173961)) (node (lf 9445881521099197104318) (lf 9445804952201567518828) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 118208171532435) (lf 116558836432926) (lf 118208171532435) (lf 118208171532435)) (node (lf 1515577) (lf 738675561106538518) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 9445480641351349747726) (lf 2056403) (lf 2056403)) (lf 3260711))) (node (node (node (lf 4765048839) (lf 3449251) (lf 4765048839) (lf 4765048839)) (node (lf 1324114368627269638) (lf 9371765743541136310324) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 11806492703664705601584) (lf 1130533260654116912) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7986815079) (lf 127555160834096) (lf 7986815079) (lf 7986815079))) (node (node (lf 112711552835717) (lf 9371864802941729341456) (lf 112711552835717) (lf 112711552835717)) (node (lf 6936768500368374268044) (lf 139651667968076) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 6124994647185017716744) (lf 15638012101) (lf 15638012101)) (node (lf 16577880275) (lf 7231952435987167510576) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465157) (lf 7379508363183486566428) (lf 29139004465157) (lf 29139004465157)) (node (lf 64325255864357) (lf 1130538755796418572) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 134149814779916) (lf 134705007206597) (lf 134705007206597)) (lf 3195139)) (node (node (lf 3825410071) (lf 9371756731943835041836) (lf 3825410071) (lf 3825410071)) (node (lf 12416622745) (lf 11007123492) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 82473304375316) (lf 15101305045) (lf 15101305045)) (lf 3178809))) (node (node (node (lf 9739988966106397196292) (lf 6420151563962208682000) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637880999) (lf 105565330604086) (lf 15637880999) (lf 15637880999)) (node (lf 11953940565911115726917) (lf 1130512371275055172) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 16577781959) (lf 130855037943876) (lf 16577781959) (lf 16577781959))) (node (node (lf 87420906365067) (lf 6641539518842936737816) (lf 87420906365067) (lf 87420906365067)) (node (lf 91276186993368266130636814) (lf 1130485978969063432) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 15906480331) (lf 135249057988616) (lf 15906480331) (lf 15906480331)) (node (lf 2023543) (lf 8707908134668730171440) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 7822338307344378200092) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859460773) (lf 891797947900542990) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 8781532961585907662860) (lf 135804116164759) (lf 135804116164759)) (lf 3244301)) (node (node (lf 1269787) (lf 7822338316140471222316) (lf 1269787) (lf 1269787)) (node (lf 1466539) (lf 15973179502) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 7305703368091958116372) (lf 17114603743) (lf 17114603743)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 155653) (lf 155653)) (node (lf 1269907) (lf 116559775957036) (lf 1269907) (lf 1269907)) (node (lf 2056347) (lf 16846340214) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 9445777882225291624468) (lf 2089183) (lf 2089183))) (node (node (lf 9740205143287027277828) (lf 5829873768000938803216) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 12416491657) (lf 109963377180726) (lf 12416491657) (lf 12416491657)) (node (lf 125908377215173) (lf 1130534361507938372) (lf 125908377215173) (lf 125908377215173)) (node (lf 197919140266084) (lf 129755660517446) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 10671497359) (lf 7822194189957278826520) (lf 10671497359) (lf 10671497359)) (node (lf 131403384971407) (lf 747682759421771784) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 6494001586253917896712) (lf 13758931085) (lf 13758931085)) (node (lf 140204310421687) (lf 9445831940813982957616) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 117110136283269) (lf 7896161312436369653788) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002857885867424759956) (lf 1071941932995690510) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951382) (lf 8707908114877520871436) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408145))) (node (node (node (lf 1409392645) (lf 3195235) (lf 1409392645) (lf 1409392645)) (node (lf 10551960982613777399830) (lf 100067235512366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058205) (lf 1071946881670430756) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 7231916392896497319958) (lf 1990887) (lf 1990887))) (node (node (lf 1006739467) (lf 7379481334988652527632) (lf 1006739467) (lf 1006739467)) (node (lf 15772000427) (lf 112163071557696) (lf 15772000427) (lf 15772000427)) (node (lf 12027736550504451858438) (lf 1130534363923857512) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7315742797) (lf 135256305746036) (lf 7315742797) (lf 7315742797))) (node (node (lf 10035244958226898321416) (lf 112160387203096) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1369121227842879504) (lf 1130538755527983112) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 13624729743) (lf 8707754990291166740488) (lf 13624729743) (lf 13624729743)) (node (lf 1711438234393477180) (lf 9445840959008353992772) (lf 1711438234393477180) (lf 1711438234393477180))) (node (node (lf 84023517546404981246148614) (lf 98966650126366) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669463) (lf 882790749048438804) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 108861181181966) (lf 778267) (lf 778267)) (lf 3490079))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148121765) (lf 116559910174766) (lf 12148121765) (lf 12148121765)) (node (lf 17114341567) (lf 1130534359494672422) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 96768163708966) (lf 15638241477) (lf 15638241477))) (node (node (lf 86321394720907) (lf 105562780467216) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 117661166649416) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 78074452492296) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943791) (lf 9076590809066900946982) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 7084324429206577840156) (lf 12013707411) (lf 12013707411)) (node (lf 16308936883) (lf 891797947766325260) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 7305577262904345001996) (lf 14295916691) (lf 14295916691)) (lf 70927023611969)) (node (node (lf 6715326495144419672198) (lf 139648580960286) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1405154423445291032) (lf 1130500273559961622) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1810525) (lf 9076626824669780443150) (lf 1810525) (lf 1810525)) (lf 3457325))) (node (node (node (lf 10134610055) (lf 3416479) (lf 10134610055) (lf 10134610055)) (node (lf 12282290311) (lf 109963242962996) (lf 12282290311) (lf 12282290311)) (node (lf 106115557171377) (lf 882806692436803640) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927719) (lf 140749300564016) (lf 7449927719) (lf 7449927719))) (node (node (lf 7527046286980976582794) (lf 123154966773776) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8707709976289488437388) (lf 139652204838996) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7181279307) (lf 9445408580458776805384) (lf 7181279307) (lf 7181279307)) (node (lf 7852679253) (lf 7305793455477668479024) (lf 7852679253) (lf 7852679253))) (node (node (lf 83418980840616371656237060) (lf 9371765730346996776988) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 93091568025198314593222676) (lf 10403037198) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653364884) (lf 9445471633052583362572) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293443)) (node (node (lf 10330428896601853558792) (lf 100067101294636) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 516139) (lf 16845766704) (lf 516139) (lf 516139)) (node (lf 14832738461) (lf 101165002326036) (lf 14832738461) (lf 14832738461)) (lf 3473723)))) (node (node (node (node (lf 1106053) (lf 3457357) (lf 1106053) (lf 1106053)) (node (lf 10478164998020038606868) (lf 117659287601196) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575901) (lf 1130494776941264932) (lf 4362575901) (lf 4362575901)) (node (lf 1585337444088922204) (lf 101165136543766) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 110511187370119) (lf 9371648630159615164432) (lf 110511187370119) (lf 110511187370119)) (node (lf 15637881009) (lf 116560447045686) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 1130538759554515012) (lf 117111747289221) (lf 117111747289221)) (node (lf 197919140249672) (lf 140750776959046) (lf 197919140249672) (lf 197919140249672))) (node (node (lf 11745222795) (lf 6641611576436974796824) (lf 11745222795) (lf 11745222795)) (node (lf 7010555477762724118670) (lf 828747552714588168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 121509793800333) (lf 7305703361494888349704) (lf 121509793800333) (lf 121509793800333)) (node (lf 135805189939383) (lf 9076689898154307928120) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 7822230218758660702340) (lf 117658213859356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499191) (lf 1152999578522574862) (lf 1499191) (lf 1499191)) (node (lf 6510272597) (lf 9445804899425009385484) (lf 6510272597) (lf 6510272597)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 122606218043535) (lf 7822284274044454305838) (lf 122606218043535) (lf 122606218043535)) (node (lf 4362592303) (lf 1130538757407031332) (lf 4362592303) (lf 4362592303)) (node (lf 7315726437) (lf 7305739397988488773654) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476787339) (lf 95667175669776) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 117660629778496) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 127008023060679) (lf 1130538761970434152) (lf 127008023060679) (lf 127008023060679)) (node (lf 130307497500845) (lf 8707691955289546227748) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 116558433779736) (lf 79724190736521) (lf 79724190736521)) (node (lf 12953460911) (lf 698140415009931276) (lf 12953460911) (lf 12953460911)) (node (lf 1071978770662473870) (lf 8707908112678497615880) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 14093889002893308837950) (lf 9445795924111591833670) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 118207768879251) (lf 105563719991326) (lf 118207768879251) (lf 118207768879251)) (node (lf 135801968320663) (lf 1044920335634071572) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 134149948997646) (lf 2056413) (lf 2056413)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3195253) (lf 2617319431) (lf 2617319431)) (node (lf 15369412773) (lf 117659421818926) (lf 15369412773) (lf 15369412773)) (node (lf 12819226783) (lf 1130504673351368752) (lf 12819226783) (lf 12819226783)) (node (lf 15906676901) (lf 127554489745446) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835723) (lf 7822320286348798918672) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 116561923440716) (lf 130303739125901) (lf 130303739125901)) (node (lf 7047028745) (lf 9445372551661757775880) (lf 7047028745) (lf 7047028745)) (node (lf 17114718383) (lf 9445615762534310641702) (lf 17114718383) (lf 17114718383))) (node (node (lf 7748434236364146507923) (lf 94568469331996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089971177462849682) (lf 1062934733606715404) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7852433477) (lf 90169349013516) (lf 7852433477) (lf 7852433477)) (lf 17249059008)) (node (node (lf 7896026205551489900678) (lf 95669054717996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 1130512368188047382) (lf 12416639157) (lf 12416639157)) (node (lf 6510321693) (lf 9002902898769591320590) (lf 6510321693) (lf 6510321693)) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3539325) (lf 13355901063) (lf 13355901063)) (node (lf 12416508069) (lf 116560312827956) (lf 12416508069) (lf 12416508069)) (node (lf 9445602264933595545776) (lf 1130531062167699512) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 129754720993336) (lf 16040927463) (lf 16040927463))) (node (node (lf 17043571204107) (lf 6346382606463792283672) (lf 17043571204107) (lf 17043571204107)) (node (lf 61026184060971) (lf 139653010145376) (lf 61026184060971) (lf 61026184060971)) (node (lf 1925323) (lf 101164197019656) (lf 1925323) (lf 1925323)) (node (lf 134705544077493) (lf 9002893910262034235440) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99516339626131) (lf 105563585773596) (lf 99516339626131) (lf 99516339626131)) (node (lf 99517816152213) (lf 747682759824424974) (lf 99517816152213) (lf 99517816152213)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (lf 3178761)) (node (node (lf 101715094446217) (lf 7896071249239915102252) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 16845930564) (lf 1548459) (lf 1548459)) (node (lf 8523620447) (lf 129752305074196) (lf 8523620447) (lf 8523620447)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3277145) (lf 1204359) (lf 1204359)) (node (lf 846763051944411276) (lf 139649520484396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499765) (lf 882795697320525860) (lf 499765) (lf 499765)) (node (lf 843877) (lf 130851950936086) (lf 843877) (lf 843877))) (node (node (lf 10268778629) (lf 9371657637358869921808) (lf 10268778629) (lf 10268778629)) (node (lf 1044936280432230564) (lf 117659958689846) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 954875284611965060) (lf 1071965573368102982) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1925227) (lf 140753058660456) (lf 1925227) (lf 1925227))) (node (node (lf 11745353871) (lf 100065759117336) (lf 11745353871) (lf 11745353871)) (node (lf 8781505959783715618958) (lf 891797947497889800) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1958091) (lf 9002803816279254106120) (lf 1958091) (lf 1958091)) (node (lf 1112522164304265398) (lf 9445624786226239815748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 30238650343447) (lf 7084324430306089467934) (lf 30238650343447) (lf 30238650343447)) (node (lf 65424767508519) (lf 738675560972320788) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510272537) (lf 6789077437138304417806) (lf 6510272537) (lf 6510272537)) (lf 3375389))) (node (node (node (lf 11074084997) (lf 3506539) (lf 11074084997) (lf 11074084997)) (node (lf 999903581552459918) (lf 7527172397661583638574) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228309023) (lf 882796796832153638) (lf 4228309023) (lf 4228309023)) (node (lf 7852630117) (lf 96768029491236) (lf 7852630117) (lf 7852630117))) (node (node (lf 24740957888523) (lf 98965710602256) (lf 24740957888523) (lf 24740957888523)) (node (lf 59926672416805) (lf 139650862661696) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 1130537662861443182) (lf 15503777927) (lf 15503777927)) (node (lf 130307833036972) (lf 9445624768634053771300) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 97316510998665) (lf 123155503644696) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879686289) (lf 1130493675819008012) (lf 11879686289) (lf 11879686289)) (node (lf 1843401) (lf 9445795890026731372552) (lf 1843401) (lf 1843401)) (node (lf 141304358887615) (lf 8781713156148537688168) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100615582834823) (lf 109961766567966) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076626847213796245654) (lf 1130537656821645332) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056415) (lf 9445471634152094990350) (lf 2056415) (lf 2056415)) (lf 3162407))) (node (node (node (lf 4764852231) (lf 3252619) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 139649654702126) (lf 1368103) (lf 1368103)) (node (lf 11806208975238779568176) (lf 1130512369932877872) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9003074085041038983332) (lf 101166881374256) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 112710479126669) (lf 7822338300747308433424) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577741) (lf 9371909871923351961676) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638012103) (lf 9445399573259522048008) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 9445795906519405789222) (lf 16577896691) (lf 16577896691))) (node (node (lf 29139004497941) (lf 95667980976156) (lf 29139004497941) (lf 29139004497941)) (node (lf 29140480991253) (lf 1098963530625744908) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (lf 17248813248)) (node (node (lf 1677910037) (lf 7822230229749414133804) (lf 1677910037) (lf 1677910037)) (node (lf 12416639129) (lf 1130534358420930582) (lf 12416639129) (lf 12416639129)) (node (lf 761933) (lf 9445795893325266255886) (lf 761933) (lf 761933)) (lf 3359031))) (node (node (node (lf 13745036271623) (lf 3441023) (lf 13745036271623) (lf 13745036271623)) (node (lf 11879637129) (lf 139650057355316) (lf 11879637129) (lf 11879637129)) (node (lf 1153027620096901296) (lf 1130537659237564472) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 108864805060676) (lf 16577847527) (lf 16577847527))) (node (node (lf 25840603750407) (lf 85772107743256) (lf 25840603750407) (lf 25840603750407)) (node (lf 25841409253391) (lf 698136016694919176) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 129751499767816) (lf 59928551661581) (lf 59928551661581)) (node (lf 1103514964915290292) (lf 8707755012281399296048) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 99516339658901) (lf 109961632350236) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973625493) (lf 1130504671069667342) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 8707691942095406694412) (lf 65426780905495) (lf 65426780905495)) (lf 3293449)) (node (node (lf 828746454143238280) (lf 7896107278036934131756) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 16846225512) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 140747421515796) (lf 8523603999) (lf 8523603999)) (lf 3522881)))) (node (node (node (node (lf 872488965) (lf 3490145) (lf 872488965) (lf 872488965)) (node (lf 8117414155484147122316) (lf 7379517380278345973806) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 1044925283906158628) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 6494001593950499291158) (lf 1892581) (lf 1892581))) (node (node (lf 110511187435657) (lf 94567664025616) (lf 110511187435657) (lf 110511187435657)) (node (lf 1044936280432214152) (lf 109964048269376) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 1630279) (lf 1107994370387132486) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 140753327095916) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854093) (lf 105563317338136) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365777) (lf 1071941932593037320) (lf 26941189365777) (lf 26941189365777)) (node (lf 1630351) (lf 9445561702846107680776) (lf 1630351) (lf 1630351)) (node (lf 2056435) (lf 9445795923012080205892) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371475) (lf 7822203200455068467230) (lf 47830836371475) (lf 47830836371475)) (node (lf 93696104730989123407855654) (lf 792718756500865044) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5704851481) (lf 91268994875406) (lf 5704851481) (lf 5704851481)) (lf 3359007))) (node (node (node (lf 13221601413) (lf 3309933) (lf 13221601413) (lf 13221601413)) (node (lf 1315106070263595045) (lf 7896125293534955274286) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 8523341855) (lf 1044926383417786406) (lf 8523341855) (lf 8523341855)) (node (lf 7852564517) (lf 129753378816036) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217674757) (lf 100065222246416) (lf 42334217674757) (lf 42334217674757)) (node (lf 90673421238059478307651620) (lf 116561655005256) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 57729259987013) (lf 76974940848136) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584176538450182190) (lf 6789194543922755797030) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 792713258540826760) (lf 7526983236581629083676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 3691421747) (lf 828747552983023628) (lf 3691421747) (lf 3691421747)) (node (lf 13758963857) (lf 7231763265011608305676) (lf 13758963857) (lf 13758963857)) (node (lf 9408965512754617893054) (lf 9445831973799331790956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100615985488007) (lf 117658348077086) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 1130493676490096662) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 7231916388498450808846) (lf 1728667) (lf 1728667)) (lf 3309863))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 1324114369164140550) (lf 7527136372163099492404) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 11806492703664705568816) (lf 1071953478740197424) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7047274567) (lf 129754184122416) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552966797) (lf 116557896908816) (lf 112711552966797) (lf 112711552966797)) (node (lf 8707709976289488486564) (lf 117661971955796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 6493929528659879837704) (lf 13490495625) (lf 13490495625)) (node (lf 16577880243) (lf 7305739412282139934768) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 698139315632504846) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 135249326424076) (lf 121510330671253) (lf 121510330671253)) (lf 3219847)) (node (node (lf 31337759285257) (lf 7084369473998944649260) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 16845668388) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 6493929535256949604372) (lf 15101305037) (lf 15101305037)) (lf 3211577))) (node (node (node (lf 79791760533807327459983364) (lf 6641512492847125954576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637733513) (lf 9371810780636921724982) (lf 15637733513) (lf 15637733513)) (node (lf 11953940561512800755716) (lf 1044942876092203076) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16577781927) (lf 134153572876356) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731956875) (lf 86871619387416) (lf 9731956875) (lf 9731956875)) (node (lf 91277957943850287122169870) (lf 10402988040) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980237) (lf 140746616209416) (lf 13758980237) (lf 13758980237)) (node (lf 69826975260727) (lf 9445777897618454413360) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136316053) (lf 7896125283639350624284) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702859460757) (lf 1130512367651176462) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804653068487) (lf 9076680866765797359628) (lf 135804653068487) (lf 135804653068487)) (lf 3293453)) (node (node (lf 237595) (lf 112161729380396) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 16846274670) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 8707655917696434176020) (lf 15101321375) (lf 15101321375)) (lf 3293509))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 90119) (lf 90119)) (node (lf 1269899) (lf 116559775957036) (lf 1269899) (lf 1269899)) (node (lf 9224227824150015983770) (lf 17181139072) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 9445831925420820168724) (lf 1826975) (lf 1826975))) (node (node (lf 84122371432583) (lf 7379400270195359711248) (lf 84122371432583) (lf 84122371432583)) (node (lf 15637880997) (lf 7822338321638029361206) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 1098986071620747332) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621353597059760200) (lf 130855172161606) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11745239183) (lf 7895981166252251250712) (lf 11745239183) (lf 11745239183)) (node (lf 105015105872015) (lf 1130494775062216712) (lf 105015105872015) (lf 105015105872015)) (node (lf 15906611405) (lf 7305658325498614562824) (lf 15906611405) (lf 15906611405)) (node (lf 140204310323415) (lf 9445840948013237714992) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 6641530511650192507012) (lf 116558702215196) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9002839869819446395028) (lf 1130534357884059662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108003719927611542) (lf 8781695091172493295628) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 10551960982613777399822) (lf 9371765740242601426990) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12684992669) (lf 1130534359360454692) (lf 12684992669) (lf 12684992669)) (node (lf 1990891) (lf 7305703369191469744150) (lf 1990891) (lf 1990891))) (node (node (lf 9597722763) (lf 7822203192758487072784) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 7896161332227578953792) (lf 11745452171) (lf 11745452171)) (node (lf 1468229559387742214) (lf 1099005862830047336) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7315497005) (lf 140753863966836) (lf 7315497005) (lf 7315497005))) (node (node (lf 1225005488064806924) (lf 112160387203096) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11879702701) (lf 698136016963354636) (lf 11879702701) (lf 11879702701)) (node (lf 16040681615) (lf 9002902895471056437256) (lf 16040681615) (lf 16040681615)) (node (lf 1711431637323710524) (lf 9076843028238220197958) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 84023517546408279848181766) (lf 98966650126366) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968418983) (lf 1130511268542185492) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 127552879132686) (lf 1827037) (lf 1827037)) (lf 3522847))) (node (node (node (lf 1105927) (lf 3309935) (lf 1105927) (lf 1105927)) (node (lf 11611185285) (lf 116559910174766) (lf 11611185285) (lf 11611185285)) (node (lf 12819292335) (lf 1098969578946330662) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 101166210285606) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743115) (lf 105562780467216) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318390292621) (lf 1638472) (lf 97318390292621) (lf 97318390292621)) (node (lf 7047028805) (lf 6493893499862860808200) (lf 7047028805) (lf 7047028805)) (node (lf 17114718439) (lf 9445525690541763067942) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 7527046286976412385308) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 1130512367516958732) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 8707529812508821061644) (lf 16309215443) (lf 16309215443)) (lf 8657838145)) (node (node (lf 7895918115861830975622) (lf 7084333445201925619756) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1405158271937331224) (lf 1130504671606538262) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 6510321749) (lf 8707745986390446866446) (lf 6510321749) (lf 6510321749)) (lf 3457327))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 15503515783) (lf 9371846808334429126708) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728441) (lf 1130511270958104632) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 107764488110136) (lf 7986798663) (lf 7986798663))) (node (node (lf 7527046286980775231620) (lf 1179664) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1433647) (lf 1753174) (lf 1433647) (lf 1433647)) (node (lf 1679563) (lf 90169080578056) (lf 1679563) (lf 1679563)) (node (lf 64329148440629) (lf 8560172052492199690288) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 86321931657363) (lf 7822284264148849655836) (lf 86321931657363) (lf 86321931657363)) (node (lf 101716973740197) (lf 16845488142) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098995421161226388) (lf 7231871351402665394188) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3350935)) (node (node (lf 84122774184073) (lf 9371765739143089799212) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 12349300792) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1008927826794610844) (lf 107762072190996) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3506491)))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1138821) (lf 1138821)) (node (lf 10478164998020038606860) (lf 9371909854331165917228) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 532541) (lf 792723704772952100) (lf 532541) (lf 532541)) (node (lf 17248821471) (lf 107762206408726) (lf 17248821471) (lf 17248821471))) (node (node (lf 13490004103) (lf 7379409277394614468624) (lf 13490004103) (lf 13490004103)) (node (lf 15637815433) (lf 116560447045686) (lf 15637815433) (lf 15637815433)) (node (lf 125907840311429) (lf 1044943975603830854) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638257865) (lf 129757942218856) (lf 15638257865) (lf 15638257865))) (node (node (lf 96217938911367) (lf 95667712540696) (lf 96217938911367) (lf 96217938911367)) (node (lf 8781505959783715651750) (lf 1130504670667014152) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130305886822541) (lf 8560081958509419560968) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144050111280365782) (lf 9003074058645175894072) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 7822230220957683957892) (lf 1277980) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772796967) (lf 698140415546802196) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167561) (lf 9076897039547911536652) (lf 5839167561) (lf 5839167561)) (lf 3277079))) (node (node (node (lf 4630814725) (lf 3260777) (lf 4630814725) (lf 4630814725)) (node (lf 855771350710796430) (lf 7896071250339426730030) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 792724804284579878) (lf 4362592287) (lf 4362592287)) (node (lf 7852597349) (lf 9076626829067826954262) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624270987) (lf 9371729694952907980816) (lf 13624270987) (lf 13624270987)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 118210990497927) (lf 1130534364192292972) (lf 118210990497927) (lf 118210990497927)) (node (lf 130307833233612) (lf 8707745998485074772004) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 97316511015053) (lf 117657945423896) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879702673) (lf 10403020812) (lf 11879702673) (lf 11879702673)) (node (lf 1679561) (lf 9076842994153359736840) (lf 1679561) (lf 1679561)) (node (lf 14093889002892771967038) (lf 9445804931310846591046) (lf 14093889002892771967038) (lf 14093889002892771967038))) (node (node (lf 87421443301511) (lf 105563719991326) (lf 87421443301511) (lf 87421443301511)) (node (lf 7010591510958326464662) (lf 1071941933398343700) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 135249460641806) (lf 1810587) (lf 1810587)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3277173) (lf 4764803079) (lf 4764803079)) (node (lf 99517413499013) (lf 9371909855430677545006) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 882802294390292528) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 130853024677926) (lf 16443547845) (lf 16443547845))) (node (node (lf 86321394720901) (lf 7896107262643771342864) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512069) (lf 81372987424776) (lf 13490512069) (lf 13490512069)) (node (lf 1144045712696983726) (lf 8707908129171172032550) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1220629) (lf 9371720694350722990108) (lf 1220629) (lf 1220629)) (node (lf 1482805) (lf 1130533258238197772) (lf 1482805) (lf 1482805)) (node (lf 5704818709) (lf 91268860657676) (lf 5704818709) (lf 5704818709)) (lf 141304291655872)) (node (node (lf 7896026205551422750854) (lf 95669054717996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 1044920335768289302) (lf 101717107974297) (lf 101717107974297)) (node (lf 6241820749) (lf 9445624756539425865742) (lf 6241820749) (lf 6241820749)) (lf 3244337))) (node (node (node (lf 13356032135) (lf 3359103) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 123157382692916) (lf 11208532105) (lf 11208532105)) (node (lf 1153027620231151800) (lf 1130533261190987832) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 130854232637496) (lf 16577798375) (lf 16577798375))) (node (node (lf 17043571204103) (lf 7379400274593406222360) (lf 17043571204103) (lf 17043571204103)) (node (lf 26941189316623) (lf 2080894) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 107761266884616) (lf 1663115) (lf 1663115)) (node (lf 134706416615636) (lf 9076680886557006659632) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 117108525670547) (lf 9371810766343270563868) (lf 117108525670547) (lf 117108525670547)) (node (lf 134702322573477) (lf 1130494775464869902) (lf 134702322573477) (lf 134702322573477)) (node (lf 7986667591) (lf 9076590794773249785868) (lf 7986667591) (lf 7986667591)) (lf 3211529)) (node (node (lf 828746454143238280) (lf 105564659515436) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 13288824902) (lf 1548443) (lf 1548443)) (node (lf 6510338079) (lf 130851816718356) (lf 6510338079) (lf 6510338079)) (lf 3440961)))) (node (node (node (node (lf 1204363) (lf 3318163) (lf 1204363) (lf 1204363)) (node (lf 990878240020267148) (lf 98967723868206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 1130511269615927332) (lf 4094009373) (lf 4094009373)) (node (lf 942181) (lf 134150485868566) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 7084324422609508073488) (lf 110511187370117) (lf 110511187370117)) (node (lf 1044931881714614408) (lf 1490998) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1026932878649892996) (lf 1130534361642156102) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7449976939) (lf 130857722298476) (lf 7449976939) (lf 7449976939))) (node (node (lf 6420178585566483398790) (lf 100065759117336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 1130512367248523272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 9076590792574226530312) (lf 1663119) (lf 1663119)) (node (lf 1144050110474928310) (lf 8707908145663846449220) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 47830836387863) (lf 94568603549726) (lf 47830836387863) (lf 47830836387863)) (node (lf 65424767508503) (lf 1130493676355878932) (lf 65424767508503) (lf 65424767508503)) (node (lf 5839069209) (lf 9076473702282449567758) (lf 5839069209) (lf 5839069209)) (lf 3391773))) (node (node (node (lf 13221568645) (lf 3178861) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140077751713934) (lf 109962840309806) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8523341879) (lf 1130511269750145062) (lf 8523341879) (lf 8523341879)) (node (lf 7315693637) (lf 101166076067876) (lf 7315693637) (lf 7315693637))) (node (node (lf 24740957921293) (lf 7084369458605781860368) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 7822338331533634011208) (lf 59926672416781) (lf 59926672416781)) (node (lf 1035945575462789254) (lf 1108016360619688046) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1067481769849749676) (lf 8707908128071660404772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 9731940489) (lf 1245208) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 747682759690207244) (lf 106114751766673) (lf 106114751766673)) (node (lf 1646737) (lf 9445804897225986129928) (lf 1646737) (lf 1646737)) (node (lf 9445881521099734106334) (lf 9003074085033454960744) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 118207768879239) (lf 112160789856286) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651826838) (lf 1130538756333289492) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826971) (lf 6789149494732342476814) (lf 1826971) (lf 1826971)) (lf 3211559))) (node (node (node (lf 2617434119) (lf 3277175) (lf 2617434119) (lf 2617434119)) (node (lf 1324087980348203014) (lf 139649654702126) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 96718788228421268288241712) (lf 1044931880975925296) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1892455) (lf 107763951239216) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 112159850332176) (lf 95118293049477) (lf 95118293049477)) (node (lf 130304812884133) (lf 1671244) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490512009) (lf 82472499068936) (lf 13490512009) (lf 13490512009)) (node (lf 16443662547) (lf 9445804913718660546598) (lf 16443662547) (lf 16443662547))) (node (node (lf 46731190542357) (lf 95667980976156) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412517) (lf 1130537656284774412) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470319301) (lf 127552744914956) (lf 134704470319301) (lf 134704470319301)) (lf 3162371)) (node (node (lf 31337759301641) (lf 98967589650476) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526453) (lf 1098963531296833558) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 9445804900524521013262) (lf 6241755165) (lf 6241755165)) (lf 3408183))) (node (node (node (lf 40133315338247) (lf 3506559) (lf 40133315338247) (lf 40133315338247)) (node (lf 15637815463) (lf 7822284278442500816950) (lf 15637815463) (lf 15637815463)) (node (lf 1613893) (lf 1130538758749208632) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 127556503011396) (lf 16040911047) (lf 16040911047))) (node (node (lf 9961376916589078724614) (lf 85772107743256) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 34637770711055) (lf 1130481580922486792) (lf 34637770711055) (lf 34637770711055)) (node (lf 12249124504285601153036) (lf 130851011411976) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1103514964915290292) (lf 9002902917461288992816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117108525703317) (lf 109961632350236) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702591025317) (lf 882790748645785614) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164807) (lf 7305793435686459179020) (lf 135804116164807) (lf 135804116164807)) (lf 3326217)) (node (node (lf 101165338640520) (lf 109962706092076) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 15838961772) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 6789194534027151147028) (lf 15101321431) (lf 15101321431)) (lf 3178821)))) (node (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 1302559) (lf 7822239238048180518958) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 1062939679260966939) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 7305658333195195957270) (lf 1925349) (lf 1925349))) (node (node (lf 13490135177) (lf 94567664025616) (lf 13490135177) (lf 13490135177)) (node (lf 3154485291) (lf 109964048269376) (lf 3154485291) (lf 3154485291)) (node (lf 1468229559387750471) (lf 1130538759688732742) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16040943787) (lf 134156391448686) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854089) (lf 7822320290746845429784) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622097) (lf 1130534357481406472) (lf 35737416622097) (lf 35737416622097)) (node (lf 1826959) (lf 8707745983091911983112) (lf 1826959) (lf 1826959)) (node (lf 2056427) (lf 9003083072441500418116) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 95668115193886) (lf 47832447049751) (lf 47832447049751)) (node (lf 93696104730989123407855638) (lf 1130500273425743892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510157849) (lf 96766553096206) (lf 6510157849) (lf 6510157849)) (lf 3408159))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 1315106069726666756) (lf 112161863598126) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 12953575607) (lf 1130531060959739942) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 130852890460196) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 100065222246416) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 116561655005256) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 40136939708425) (lf 6493884492663606050824) (lf 40136939708425) (lf 40136939708425)) (node (lf 1648378493627318318) (lf 7231916401692590342182) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 1204243) (lf 86871887822876) (lf 1204243) (lf 1204243)) (node (lf 3691405331) (lf 1130504670935449612) (lf 3691405331) (lf 3691405331)) (node (lf 123158994157712) (lf 8559928838321111941132) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105473) (lf 9445831974898843418734) (lf 2105473) (lf 2105473))) (node (node (lf 118208171532423) (lf 123155906297886) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813337) (lf 747682760361295894) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 9002803819577788989454) (lf 2056395) (lf 2056395)) (lf 3326247))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912193109417990) (lf 7896071253637961613364) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 11806492703664571351088) (lf 1130534360165761072) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 7047274535) (lf 130853695766576) (lf 7047274535) (lf 7047274535))) (node (node (lf 6346382602072256233604) (lf 116557896908816) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 8707655931444491223180) (lf 9371909876321398472788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128106595131529) (lf 7305586267904576503816) (lf 128106595131529) (lf 128106595131529)) (node (lf 16309182643) (lf 8707691961886615994416) (lf 16309182643) (lf 16309182643))) (node (node (lf 83418980840616371656237074) (lf 9371756723147742019612) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 64325524299813) (lf 1130484879860072462) (lf 64325524299813) (lf 64325524299813)) (node (lf 134704470204565) (lf 140746884644876) (lf 134704470204565) (lf 134704470204565)) (lf 3227907)) (node (node (lf 1677893641) (lf 7822239236948668891180) (lf 1677893641) (lf 1677893641)) (node (lf 864792845495992472) (lf 11141341222) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 90169885884436) (lf 15101304989) (lf 15101304989)) (lf 3277113))) (node (node (node (lf 9740205138888510980100) (lf 7379382255796850196496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589989) (lf 7822320307239519846454) (lf 12416589989) (lf 12416589989)) (node (lf 11953940565910847266820) (lf 1130531062973005892) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15503777959) (lf 135253084520516) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365063) (lf 86871619387416) (lf 87420906365063) (lf 87420906365063)) (node (lf 97318524477583) (lf 16845438984) (lf 97318524477583) (lf 97318524477583)) (node (lf 112713566560397) (lf 6789140484234552836104) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826975031351) (lf 9003074054247129382960) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626117) (lf 112160655638556) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322458773) (lf 1044920335231418382) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8560181039900245147660) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 253979) (lf 112161729380396) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 16846323828) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 9002803822876323872788) (lf 1827031) (lf 1827031)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30088 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x200425150758cd6128a839c05b094941c63d7884f908a213a837c341080d41b61f7840105b541ae33c8628a0d30974833cf7b0ed940f602e903ca0cb01fc3d5c7ab20c7217c3b75061905a1f3e42a87cea0bf1a1c82ec25b20b73dec41447cb90ba1f2a82cc4a300fe415e400885d0ed94156150830c976b31d41ac8bb4a0a700dc24c50518c521c7436d85c2a09f10b422b504d881a1162825c7a92093217440050478cda1a4a822c77b0f59410e1ac863300560902820c631098e1a2281fc3c50f6a21743ed503d854202b408b503b8286062281cc1b30c0608da074c60908a21cea072c0e5001e03a27c0c4491f0140de38d86010e161ce281ac1ff086a06541125033885a408a818c4190d4e1c92817c40f0b9617ac816c60d08b640ae40e881f0fe508ce101823295db17ec576501d85420ca41894aed8e361d24557c4450e7511d6557874315d906460fe85510419062e0c58011032111ce23a83e908e53ff602084948ebb152428e85828eb7002c3ae875a9f5302ac27e80e29b3715ec2e147df8c1a1cbc3d9c86f10311e4e1948fa88ec7216c3c946fd889e1cf217fc645092501de32c868a80eb012c026804f0092046403b807502421bf43d98da51c22396472582ff0fbe195c3b14d918c6608fa3b1c2771d06000413582731c7639a431987628fbf011c13b8e83000209cc1348e6904d60eb471d8e8b0c66196c3b1c689105620bc3ae87630f561f7c11f83c7055e114c19d47b3809601243d9851d1b211ece3d980490a3a146c6d547b3809a012480e87b31ffa09dc28e8da68f67407403a8077009a01246cd8ffd008e19fc7ec851d0f6612dc0dc89229b37407437e8077009a01247fe82ff0f66098454247b3899e368c3d9826b1b35156e2ab855b0b8540a61d28714a007000480150278ce212da812c3410761408e207845aa043401c3ee501f90ba20a280bcf4f130202ec4a64ff98286072a39ec71b0e79382642287de8dfb0484025804d0092011c1c68ff90dfa36447048e0b05fe3f627fcc38d024201dc026804f0092011c0008da51cb2392c17f82690c3a188c32b86790ce609ac7438e831c7618cc3d986891ff220ac3ae87ab047e0abc15d90171d091bf602680490dfa3ff628e8d9c8dfb011c1c68fd905ce19fc0908077009a013c024901f1ffa133c25b85ff0afe15e47ef85130a3a146c6d78277064e2d9c5b28dab1b4e170c28086fd1b52192c35c501f871a011c7ec80770092407418082ff04ee09ac6d58da70f66366a80ec121009e01247ef501b8086006280cc5410b85405e28186b2a02b126c2978498a027152c2d050118bc2170a807d0090d111e2e42f878a907f217441f500d8a2614642bc85c2a0172e1c5c285c2a013401c41548238ca6010c24b46fd8cc218b434b868910521d64411883f0c361bf435e47fd902e1ff2803c85f0f5540160a284069f8700fc1bf818c8f67196431880011f861a2405d8833047e1d9e3b387b28163081c05850038c621a247df847e902b211440a4fed86ba29b23d3c51d0a360c4a3b5c7a70c1a1dac410479d9fda1e72800c6bb06253ffe40c860c9ffb368c72b82ff1c913fee38d82690cf219f439e4ff99cea3f647244ff7829207127fac14303893d662ef8f589fe70a8419383129fe31b3408a83129fdf109c10c4fed90e220627f5c18102de00627f4c16b02f600627f3c6270de13f9615083128433178c10c4fe38bc2158a7f0c3dd083e0ccc2354fdf9b3e147472c4fdd8c0e080c08a82349f9708047e54fdb8e361814366873a9fb319fc1344fd7884211c23fdc7fb0ef721543bd4fc38cb23f0a7eac3dd12753f261008fc88f1b21143c6483b90aa20ea7e9c6d50ddd3f4642f87f89f9f1e5c40d47c390ca1f0a7e6c86310353f2e2f28fc98842086a7e3c32d08d93f163fe88170f61204e2d087f910be204a7adc5e51eb51e663e9885b0f313f0e00086311f8311f43448fbf8ff2217c4154a29886210ec5144fbd865a3e9a7ddc7d310b6219a7dcc2a1061d3ede33786929f6b0a84356824905b93ece32186f10c4a1a4a7d8c61d0e213ebe7aa886a9f5b02cc3518f9e9f5719d43884fa9883e11aa7d3c3dd08d53e961ec8f5e9f470fec18b4fa181b2086a7cfc2a105c13e760dc81f09f1310ac7c44f9b9f1e11627ccc7ed0f2f21943cb47899f1e115a3b4c7f3024e1da43c44f97829608ca7cac14f0dc615927c9c3410542108c2034f9183fa17641064f8f90c61fb27c6c42502ea117a7c5c21b042e10940c64f89867a0e7a7c3c3d503ed3e162ec87229f0705f40fc4f81840606c41194f7f8c9e12627bec7a91ef721743da47f58ed61fd27bcc7591046186a7bbc08b036a07da3e3c84b0f8d3dd622784410e993dce0a180189ee3080c11a4f6f8a8215927b6c24b0531218e43288629ed71fac7b4c8710f393d9e43b87a5903e1e92437c87110dd3d9605982e09ec70fac1d84f6187ae3d7e20e846a9ebb21bc43887ea9eb7080406e8f59884e086a7abc42d081a07f418d845b016e1fcc1078f558ed21e6a7a9c1fd016e083c0938f518f2e21943c24f4f9e9e27fc05c889e9e9f02dc05f88d8843308040bb82189e9b189c3118203046606cc7a5c1b10e29117e100821888bb117c1f0845c9e9307f42e6840d04193d1e0ff85ef085e08927a2c09f03f13d0e35084010b85) (ReplayFast.packedGroup 6 0xef47c4422983fe08a2112c1ff0449088e0ff8222902f0c9c7da480f898e4632406c81f10391fa640f880e8eef1fa43bb4765902e1d92404c81710111df640b877c8fcf212c406478790961e1a3e9c85b0fa51d8643287608fab21c43ea47e5908a215a3bcc85f0ef11d5e42e87568d3320d434c461b904e186a1f3c7e707cd1f8e3f283e68ec31f8c1f3400b8ec2002a3afc75f00151d5e3ab800a8ecb1d9400550eb8c9243aa89cc2012271448602a9120a217016c88543ab89860eaa84cc639213141d602d9074a073080c81c479388821e4a557c71b155d3d661008f58829b08140a646e18e3a1b8239bc71b0e6d1ce638d87388e771c6c39d42158402085210bc201042d0876100821c8d431c7c3504231840608c211bc203046d08be101822e9f0b106c7c2514d8c0a4532420c67b108140de225903681d31c6c0744fd980de3f628cfc505092d467632e90f1093d466e2a08580a33306a400c519781f600628cac4c72309464e2f1818ca323197c8c1825c85cb13bc2e142df85be0fb4172517f898e45fa8c7c0a501f14636016917ea03f005c06f47b58cba1ed480f90b486e7192c1b94f93888e3e4a3cdc79b07ce207c3f3518b869e06323dfc7e90f7d20062d485808f6b1ed4400825d094a0e342b681caa0bb01dc178905ca2db19d48b6518985e2417a872c65d21c9461e32e8758a30b00b48208fbf22fd460e82d8688a30316e42c546b98bca1ae28bfc63121bd45f6026917b8d12453c8b15179828e170a857c55d215d45de17c825aa2eb18bc34451738cbe44c28b8d12105f2440a8b7c65d20ed45b6398870ea2d7046c03f516980d60eb484751678c923f4a8b2c65d0945458e00f81df010145860868018a2bf15c4252515d8cbe44228adc0ab0b85456631886590d0d455e090807ea2ab18bc85a51198daa193c88c51538d3a170a8a8c69b0d5d42763bb909d0d0d453e84e8776a29b1b3437e51258ff202020d2c14103aa06922bec57d224914a629485c2908301b42bf84b6904b1a5c35f861b1082217c412514b8bc215923efc5ed0fbd214e33086970e02446c429483990be20e28a4c4e70b8521561ca903f20f51dfe42e877e9087215442146a9856e18dc27a86a8a28f1f2c192514585f22892424c25b0d7e1f863df87e910911e3e43887e107cd1dce3c788450ee544563389114a27b15c4335913d22870e4c88551418066028289fc4451ec143fe400885d102216822b5c05b21fe442a2b3c5670b5215aa897c05b225d43fe87f87bea27b43dc252513b81f21e0440251398bc6085a89bc5b90b66160289ac5ff028e160a3e5c7cb0f6944ce30a913187260972286c5b90b010dce01e850c86d30dcc1b48406a25f199c87b907aa203013c88080808d531a5c354512d86f2062a895c6dd0e2144a62b68712a24f0e6486c910b21ef43dc404450d8a1e125a27fc50d09fe170a88ac645222944962bb85c285a70b4c40051238cc61afa890c6630945447e05682aca23b06e40fb43ab809e199a1d3c3a70756101a88dc85f104a186a428c85d10a144662af83790de9445e026907b8cd241ea042c69b0d65020e0418001010944562688692a227008c23f4ff983d23fe2888c66b20b143a687486aea0c71e5c3cf47f9a0c61fe2887c213031d443601190e6a21719ac12e506983ae0e4c8348082a2130bbc12d51078cd609742529105871a15b438a5103901243dc12d51018eee43fe3f4880b20e943f601c903a8ccf199c2b784a4a1f711443048232906720cc3df50c9a07e4322169c85d0eda0202163c2d3058e101a87ccfd11005439687287bea1ef205c3de50f58c4e1b3a879c62d0d1143c634490efa09220a2876c2f104b543ae35890e98c4e1bba873c63b0a9a11fa872c7e91016128a2c4c4d320a5161e2c385b10b11438e2a08584a1c31b543278628a1bf153c23f50dd809606940028080a1b70e6486448338fd220cc34250d98cce15d425250d7a16a013c41890d581021dd640b8774876f018c25b43b5876a0fcc1db50d3806204b484850d18dde0d1437950cf872a097482d868aa19b1ee43c0c8550f01432e008800d0389432632f805704b90e2e422878e870f0e2c1f58386a18f07fc2f6843d0e5a3d9c11250c58bfe12a42c050c382ee178c2b24fdb889e3f6a860c4db217f191434950bd881e10644e841cd83c6077c6f241c9839a00540e450bb9d4e390c1b08df48df3050c0c346f38df2188437946b9802e032c7c546b58d72187c35a50b98baa02ec81886a7058242de43487c590961f1285ac65d0d1142ce14f82fca163194c12950af8ab2170a856c6d50de142ae36a90a98c9e1bc211ac3ef07d217f411a50a782160062852c449089a09a2851c65304a605b40c180190196126a850c447075d427e30e861f0d9d42763f48832a137197c02d86890eb31d644145099804e0aec11f50978286063284ac0a7022d424e2ff85c2a123029c07150898e361d3a38bc6dd06991c4e38986250e2d3e5e1018f970b8505be0b79088a11f19f4134501d88824072846c3ed07ea422e19984708fb3216c3ec50898bc6117a843c2dd05ca0a8c0704fdd889a3f72842c3a50b05086e100821aa10711043675081814e038283fc20704020382426c85f109941f61518018a0b3013c82c507b872a097283cc44108d541de3b687598eb2)) (q (ReplayFast.packedGroup 6 0x4b8627780b0a5bf1104198846aa5bb05d410a529f829e4a7a17bc64905ee1aca87ac62521e94b6e1d0806b1fe94b6636e9254a0031074237435581d6400217ec35505f94b5e3028aae86ab1e943e4421186aa084296ac5db24f94b4e130830ea5a303547e552cf8d4e175439350318baa40c27ddc6e91f754b361318018a57713bc95d52cb88621cb28f3c43f23cd4b26083830ca58f10543748722a58b0f4423552bd81a24af2961c2a10656041c366844f06254b061228380a57f19cc34952bd818e006295dc0fd01614ae63258498a56f3e3c39252b58bbe4a5a958c5df25614ace0c981f0a5633d6422f80390192059c00c4fbb882a3eec39152af8c9e125a956c5df08bd4aa621392a8a55715140a652a98bbe49e2953c3dd011607da952c41b0bb21a8c39252a3848a0e0a941c41f06524a0a950c5410b054a7e3718384a53b034c10a529b80ce006294cc4b3036e161a938c62124e14a5e2fc8612a52b17f47c05293887a1cb47b38226a5231bfc573528f82aa08327ddcfbb06c54a361fd82dca51711ac944c3f505b94a1e222874908e1060e0c1845ea50b0cc4941c44108e14a062ef91b2a4ff1bfc396527d8bee184a2e7c4110b9e02fc0ae8210a4f70f7419c84728fcf21a43f384f6a4f3034c10d527785b60a943575275808245c2939c6490de249c631386ae9ebf10fc1e58f5ea4df064c37d83b2a4db0984186526b8bbe3f22934c5df0435499e21f83d308dd387e05d80f1063a341e1138127824e337e3c387a299b7387c66f805b00b2336a66fce1f1a0e015c66f4e1f809601340278e1ea0af0134261866b0102415c25252658c7e483a8d5c4d92355498e32186451e354986024811f00f5497e0ee920d0f56020a92ec02f24363f148734f7380ca3dca92dc66b04b54966907812120c9495e3ba8082a4ab05141a651eb80ce47aa929c0210242419491d52518c0608ca927c1e300eb020403a8082a49b008c0f1917fa24a439a3fcc01f22c61fe48bf51bd8aaa46f2925c65f0d111f0632f904085ef189c37a42f58c66008432f80490ede1db48038f7b1b22090442b91a304ba0cf420882f505ee1e3c3e082c0a493007c26490dea48f0d6411d522d8ca648b2922c7ab0481462e31f918aa487180c7b8524189721a4a36cc6d90699443e01c910ea47f00f424a523d823e416291dc633241d48e63298043093548de32e84c5004248d6319922a8d3f007482c42ad8d3e0ab2919c023010148c63198659201e483a8b5c01d009245aa917c14306ea0632916c043093148ae84e807e8f1b1e3412050a385f2468a06fd0a301bd48a6267919ea44f074c04052258c8a136c8cf4f7f80823dfa8cfc03d233d488e31e920e8a53191490845258a4a14a2876c66521d94886332884aa4370d6c90d521f8c861a4a90ec63f08f94856332801d0236485290dc63d048113a627486a0a04340841e2478d8f1a058290cc54f111d485e332825aa42b0be4909c07f20ce096a908c4d1092d01f6024912120ae01f2866c0532199483e01382b3047d48360168359048144c602b9130a19b029408e90cca3f747ec4155061864a4184345520b8b4e1612849c1ad02991ffe2a090928ecf00bc31f90df06b21ffc3b38240a413016c33590eca40f470c3d4520586b2410c81083c8911f18fc11f8fc508fd21fe467887f032e223a901c41f08d648061fa82e0a3ff457c2b890fea3fb410c319900ea3f7401c120478d8f1a1eba8fcc175084a179422f51f78c661a228fac65f2341462e017847f0482152c8c547d78ec21f5c1cf51f3809a458a8f8c66b00b60bc488151ef91c623948f6c58d11bd47ae18491e98cf209a28afc05922bd479e1e9846a8fc70b0c3e287e2a277015489082f3227547961a083808d2b1a5435f51e38b2a238a8f0c14d0031477e17986bea3bb157c24d51db8c461aba8ecc69f01520ab28ebc44308e11fee31b80a500520adc06187fb08f9475649b91d38b2a2b9a8e8c5610319435e22190d6a39f17948d951cd8896101a8b9c05722e5472e1bc8560a393176c2b151c78d16471641491c3a09241d2878c65d094618c487851c18c123dc2870c69b21c146fe3189190a37b18ec23f51bb833212928dcc6311f110ee61f483b88d1b1a3407c51b7806e46d63228496a19b0bbc86651b38842117a8d8c449045d22e645c819f119d46be1a1814c8ebf179410b468d8f021d7a345c68d0c2a1a2a8d6c5fd04613dfe2af8f7ea357018c81344eb89d602c28d4cc191836170a005c38b0015469e3038230a34b1d943de515d80a645728d1c65f04b546863188686a31b19dc25b50f7a1ee442a8a1c0552285440e8819074a31318bc34651718c96125a0e3c143038d45560628018a28741d433582ef220544f62fe8f70a267177c10b50cd81f2433412d51278c0e11447b851078f1a002a0e3c1c70396112486bc6071ee1433e33f84b6a173016c88341918b9a0642817c65f219d3ed626290d69f431d1c8174f8b84023e2a7a9c4171ea53e2632f91889e87197c82e48718cc645c242ac04d10a9219602d913c90bf106485c485d8e3e3d0a42dc4c122a9215e024915c90970134884484580ae44ca41ac05b224d209e02d9142841b07f4106422183fe0882113c1ff044d207e2f28fa0841f07f4107421183fa0842104c1fd0411082e0fe820a903b) (ReplayFast.packedGroup 6 0x6c05288390aaa31f40218041183a2eb484c87a90f5a1ec43ab877b0eea03040a8807a8aab048425f8554907318b4262865d213a45aa3e6c01b0a36048415b8c8f10761dbc3db87cd064a0b9c41c8041175214845bd915d24c230e40e981dd0cf209a45e583a118d120e62e085af107120ee31685c1040a16dc2d785bd040e3f4480390992352406c63c883789ea132c23e46d18f621dd403a46a98d5218e490787b10eea024c99d801b0a361b4492c916b009e14845bd46d18da2130c1f782b708020b8441b48398a22212463c4837993208e41f785af07fa16f42648c7900820e245d4856506c215444ea46d18c72483c3d6877b0cda048415b801b0c861b44061800724824962368c01b0da21dc633690c08da313d432186390cda1a4c25c84d524b2013c63c46a98126048415b933b00360fbc20082e10b8208142d785bd040e1aa4368901b007e191c12582870a221dc44ff84f518ca30d45d281dd009a01ec3b68f7b20f6322c36a85630de91dc62d785c10a2208042de85690ee2274c4a389fb0dd205745d9477189ea31946438ba506ba275a368c2b707de100417086d10ee11fee020856505fd1dc633685c10b5e27fc86085108da319b43b846a98d52024c3368121056e4cec00d82710a422da405286d10ede1de4061877189ea430460a46d180364d02354c27104f630422aac4f50ff512062aa836113a9024e049933b00361b442408771056a18e411f87a9107e1aa458e803719051aa6173840107ee1a5c35f86630d5200dc3d38c788d5310041fb87a7162912061f7840105c20b9c1fb83130b8216bc23b8511090220e434b883b15e21aa441b87a7107e448c58a483b806a2f6a41ccb1d006a3092240c6370036080415a823f0f521eb43d8883f10761ff441c8b51163a13d401989471206120241cc6970d7e1aa433193308fa3401c3e647718ee2010c01b8b008ee32c4401a8c148da310041fb8093061e0c4c173933b00361dc45a686d10c7208fc3d487ad107e1f3c192840107ee0b9c0908b510f4e1a5c35f866316891dc620083f701260c3c18982e726760814103901b0ee204845a892490f4e1a5c5a28663009e1afc2518809108d1dc601f8207040a406c173801b04064ce4830877124920adc19287cd0fa220e43ba86a900f62e940e881d303ba2f24632934b8742432a924cb41097e4cc23b8c207040a406c03f876f0ee23f443e78325056e2d045948637249141861738b5119060adc1388ca30996418299cc207040a406c02793312672147464a5339856e0c943e688390d52147463c46d1803617042db85af0b7a2d345998c2502420c943e687d110721dd43548c1500822e5442e86d100f52176102820303a207740e98c11177620f61d081c48da3013c28e91a88127024c57e86d1107a024c0908b4d07de1004170889d027a14dc28e8bef098627da368c09307de1004170933b107a2fec5a685af0b6e17042de885d00362ccc5788639047e1ea47bd86d1166e3de602690ec8da31a5c5998639003608fc803882b0f621dd43d483ef07fa4ce45a4867304f62cf49a58f790da218a43218b5507060d6c4eb534b8cc62d1428e8b272683078c93053398cb21334343409381262cba610c20704064d02049c5af0b824cec01b851107de1004170883d17f62d341038203012642643d6883b0f9e1aa44e4934116ed2726179811d0649024e01b82070406305427a89c905e6024c08b8b68920702545d78157120520f65fd85af0b82081c102901b0a224cec1f7840105c220f2424c4f513f920f601f8035040e081480d801b0496212415b883d16222e940908c21186a4cd61788665009a0c943e5825a9843081c102901b04da09c46328c7d03ba196426690f3229e01d241ec2b7040213d431b86a91392251c4e9883d05e21ff423e848102ba2e6457c827109962eb2424c697006a081c102901b16822bc431b8849166e09c45a48659266921261788665009a21225a6cc2126722d32610c2b3056e30829a4d34905e60bbc62153498b8216dc2d785bd16da4d1e178900aa68b081c1018533022d4d0e2178458a68304cc08b533f8cba4162807d00f1b214cf6803882b0d094cee102820700314ce615a8b32a66f00d400c5335840e081480d8b41003600d401f8af11652132c34388310eea4ccc0ee826d16794cce0409261009e2c9c998c51d16894cbe2b790ff0ccd4cb605f820ea65705f4994c3db03e94c9e2cc88d2a64b192c3248560a6471d1c2e58f9b0e491fbe3ec87eea6431734947531f837606fc00c531d86fe4c2a98dc2a706254c662248603038208ca98bc5cd26194c5622481b1045d4c4e30181b304614c4630181b3046506f622481bd045d0f8e2e6930d058b3f3c30642bf858a0f8c15f530f90de3da421e92e7044e1aec075852ca30317fc8c0852ca18f1bec0c990c6a61b105c05b820ea607102c18d9302a6171944129530987aa099414953078bfe12cc29643158d9a0c4618a83f506214c160bb9138a5bb109496e5303853e0b02980c26107694ba638592e8a5ff29941de8a84a5fb05dc2b152fb836e07da97cc5df1f194bde7ae872ca5eb1ba455f52f381aa085a978c29f063a217a977c54902993ef62208fbca5db10741ec846ea5d7210486783b0a5d306e41d952e7887a17d439752e58bf6184a971c601155d))) (q (q (ReplayFast.packedGroup 6 0x130c6478b45099631e457c895498bb2da48908c24970b3f146298c5718ba196482c485780e6001c0378857052d2dc6267883a90af001c034806f008e2fdc28d933310ae31746278c2f16e2315c59d84cb2429215e9988857170a2dfc5b691b916ed215e597876d0eea3dec418933710ae48846515337987a310c8ac8c34a667133c927533197ee12e4927931d899a132463e4b2fa2d62cba927c50310452d065a08c2ea02711a43a64a958ae62a525ddc64b099a170410285b70b5e16f41038041225a00648d4806b0cba2eec0ec857122be201c40a90130a06126a924c1b903e54906285907e9767157c5d9523783be3ed23c6c63d06c21e32915c2ef03ae0e4c930906704ad472e7be823ea2cf00f4282907ea29f10041f78201040e0384072803b05b9451e25f84a2a25b0814103806f0031448e31f802f20cb419411f51078bea089a830c5d908361c92822cf6b08b13f9e2668bf29f8b315c2628c52996f1fb422a4c9d9e9e222a3e8d23b064b1f441924c21a29e43ca5b2c2f1228e43b20b0d10702c11eb626188648ad307642b890568127001c5f18b2f023a04845b2805d15f9001e0038205040e4cdc04980070f9a2fac5f1800701261f3465b8b2f184213cc20083f700522f6c15992650f5a1dec0608568984313cc5ed8beb005e18fc64e92648ad32d9461085210a3a0c3c13e8568996f024c1f78401000e4cec01a82db0d6932ce2b48c79098231f23e6c64b006e13743e64c9d9f8a11f2645c5c10b6e16bc2de8b45056646a2623cc0b05de2da2465cc0b22ba307244cc205040e00dc00c48879196221c05f8898982310041fb82070406045c295830e975b19048234ba183c62e82578c07f20ce43b2003c00715e22fca5a0cb37188630e43fe8b6c95e30fbc2008af105b6091c99d4b33803a008c5a04af195e2024c599852f0c8210041fb8bad257e0c3a5ebc3ef07ee11aa5d6caf101262ccc2978641268a2eb43388692975b17042db852c915722ac4628b99863622725a6cfe70d612cce35a80929643198c82c4b118c461a4a586d04501852bc60498af116222c3258ec4c3099231e258ac021003a2cca588c641010a19b42978692961b001c5f94b01807e4c72578c00715e22fca57ac56d10912bc604983ef08020b6c336864d0d361a4c51fc52f0d5d20f6367875b8a420c32003c093080208141f78207000e1d6c41e901b05b62be241ec51b147e132c262883c947f2c5425e8b108eb7001c266875a92ab17042db85af0b7a46a44aa8c948eb71d6c5f18af1163a2c044aac6590c664cf491d475b800e2f8c200820507ee081c80d875b15e22c7458884bd162a147457a8313023a0bcc1038205003208044558955048e273405f8533147d1d6e103820520362f8c26584c5168231e400c851d007e2e94090801d1906100410083f706262ddc052804905e625541258a1702a605543ad876f00f52be63258af8960b013c91b49d580b63e223fec0a5023a44ea003cbe3040a081c3fe800715e22c4480d8b01247648c48038b1d1056081c102901b160218cc85a89d4800f001c5f5483d8a3631e2003cbe30126100410283ef0402081c80d82db000e2ccc3198021107a20ac41890070eea0904999834f03a207640ef8b2d1652010437c483d840e081480d8b330c6601dc85a8b510a362d12003c64b000e048410382052036192c41e8775106201dc6128af98a06021241ec01d040a080c03a807f03a2078c0ec804d18222eec41e8c0a800f048400e82b32476494c91887ad0f62001c027877b0eea030c27986b3161a1a6c64a47fd97c61ff40494849809e12923fec7fd0ede1dd47e88831109241023fec7fd169a18c457c8fd1105645648208839216a197c5828b0d168a325464e8c3922d60e8c8f58b7a961b146c28e8b5122d62e12582cc710a3631a257cc0230c6211dc407847f21ce152c5f38b05024201d403f81d115f201341008c47225a2e6257ccb0500ea07640e88205040e09b457c804500312be6100820315f12c161008b2916aa0de40c581d103d202040258b2c95f34b6c0c5837917ad1ff65a68af1161a2be432f8b0504da2c0491d87b10ffa212257cc0290c6208141008689232a20ac57c8fd1200e11fc87392650a962c845808379007e063a5a6c631040a08045a68689232a20ac4188fd1200e1dd45d68af115f200a4932847f21ce2c042a58b21007e2ece1bf818e969b196432e8bb30ede2d345d689d497673f444244bad8046078c03a9332969b2c745a88023249d212632e865b0cb218c44248b1d13ab146c58a48498046443423e847f09e6152c42489d50a3632ca4eac64922ce454465b49038d3641aa424cc9d22ce3262423c205040216bc2de81892396061a41dc64b0f9920e632d86888f9b140c24b4757809e1b460f180808d53188c35b46378da24262049cbe301262fda240c04b03a601ea060c0a5023a030a049c3ef08020b8499d809301822bf4240803717d616bc2e080370a220adc424456997de12f45f9448180362bc401b803500662d045a68b330c6e2d24240866d09c2487a240cb2916662d041f785af07fa16f45aa83890ad2120231bc6371b22401c415851b168a155625e90b481832cbc049933b00360fbc20082e102421aa43e680c102a214845bf4151809e18b4262865d245503060278121056e) (ReplayFast.packedGroup 6 0x1ec2582cc79175230645bd8c690c7e047c92f4af184020034003803d0072099c5fb885d0262142c07282af0076006c5c88bdb24322faa42ec00d000e00f458e469f97ee1a7c00147fd90ba099c5fb80030d3e0034003803d186a30e425f801b18861ff4331923d16d92176133800d000e00f40018bf704aa013458e869f0ffa4d2442e876d1ef643b412d866b1929217600680070072006c03f808103be20d234fc00d0d3e001a42bc66b22051ff620083f7061e001c10382030262045a34fc6410d361abc06d86b084cf000c338826717ed11de31f920c85eb19c4133c64103f7135434940f78ce21904349400397ee03dc00184b906e64c72068c03b0031000e5f980f700e62fdc00181fb0036008c010801f225a11dc06841fb8006146c07b800304ce07ec896803d007200ec627869f023e14745bb41fb81ee000c13381fb17ee11dc61a8857009a313c5bb811f05ea01fa23bc64b24510bd6627934910b907ee5fb850b016607ec1008207001a011c037806901ce41fc16c811916e2305403f8c3505ea2dda133c00301ee2fdc100820708ee099c3fe800d008e01a4285851b2482039c08c82af05b201fc8918c0f188e21723fec0030a36099c3188477000603dc3fe8c2f009a4cec01c87f917391ff642b93490ffa012442e88cb823e01fa42ec76d0eea3dec41891a3266d1ff65b687fd009a3e2242bc1311821099e00180f7225a00e41338be3023e215c28e8b5c90af146c08f87fd0cb2461241acb9d023e2d72133c0f7000644b401d80390c62099c41a91590a362eba41ac8350ede3f44407483583be020a3fec5c10b6e16bc2de851d2015099e0068203105620c47e890070eea11fc03f8083009607441338b8f26962e82133c26710b91a7e1018c15174a18cc64186590d0e20ac41890070eea410c041848118ca07449a58bc884cf056412040d1982a2e9432682d904a60dd414d400381ee2fdc001826701a2006c0118021003e20d45fb8201040e142c42b80e705b230545ca864b0936157c5dd8c291196416c42d40d197ee034434f811924811a7e068933f17ee0804103850b248204c40738b7b055e0b640248c1900fe1eac6c840d197ee1a6c068850b0d3d034601d800d055e03443fe90071b222f6a3fec7fd100645945f747fd840e080c027804d009230e45bd8309022d1a7e01d8039007a080410180e502321a7c3b7807f0106013c026804b03a231e45d48c1918722f2c318925f269631a234fcbf7200e1a7c5d28c150c66090435983610c92321a34fcfd117ee4cfc5d491bd19321924359426797ee314c02782670d3e01fc3b790070ffa22e628586b48ffb2fdc15782d91b22303a34fc201040e1a7a133c04f17ee0804103811904ce006c01180e10a1e313a133c11917ee490408c87fc800703dc13380028ffb19745fb82010076303c28580e5055e22e2133c11917ee0804133804f0cba1ff4285924101ca006c01d82af184a22e66c8904b09451ff632e8bf704021ff4285907f01ca006c01e803b055e3054319900e8ffb1974027875922b1099e5fb8201192a142c920916701ca006c01d8c79055e30648ac90091b21000e07b82050402080c13387fd00064cfc64a865911724564318882b10623f443ba847f00fe020c2a58047009607445e581c5074231a40ee90fd175122e65fb8205040e31e401e8019106a011c91a48578a160804103885702620382001cbf7040a081c00d80030046008445c883522764a6c42b426585b2099241ac5c1040216dc2d785bd040e46a441a8c78917308041038c83106a309242bc201040e2ddc41a8b688ffb03dc5fb8201040e2e1434fc01b10ad099e07b8bf70402081c133865f0d3e314c3fe905910af008c0108c4f181e20d628782d901cd1a7e34f82668ffb006c82c469f97f6197c026905c84cf03dc5fb8201040e30e45828c0b05b200ec132c50b01cd03de0038093008e215c07b806700ca099c7f3869f04ca2cdc61c8bbf003a197403f876d0eff41248af4265800e03dc033826710ae3f9c34f8065008e024c32f877f1666007400f8b3b168a2cb41328b5116522754834862f167a44645aa477f8cbe001c023809300fe1db47bd91a30efe0bc482c8c528eff197c049905919291a7e00380470126315c5a48c3d1946007457842678a4203da132cb49165a2cdc5ac84c5106903de42b8007008e024c5fb82670c9a1a7c6478c5316f62d1405287fd22d61db47bd877f22ba30e40358bcb01ee03e417382f3192a1a6c33c906b04ca1a6c02385b70b7a2c54357858b0a6614bc45c47fd8972132c9278c788d3f001c02380930ffa131432e869f0cba13145939077165d2556318847c8ffb001c023809318ae2d245bf801d098601fc3b68f7b0ffa2f3c0358c3d109719ac42547fd97ee315c5bf8b49000e130c3fe8ca30d36024c023801d00fe1db43bf9049014a099c326885700e6064c86c8071195619e4835895505ce2c5634d86cf0d5e14bc38287030a6622e407b49558986011c00e807f0eda1dfc8c7426790ae001c023809317ee2c544aa807f0ede401c1338c8f18a6322c6c88c1884cf024c58a8bf710ae255499f800700e60a5c133806b0126011c58a8bf710ae255403f876d20921dbc8038c57183a2d245bf8bcf24ca49643fe90d918fa18f46518cab21c2329a4aad06d1f8a)) (q (ReplayFast.packedGroup 6 0xe020b2c40d071d057e02e806503e100160b2800502bd46c65b991a39ece08928cccb7324de0892288c5a90b7214428c7c797064246163f6845a86ab4b9c1aa9106a2c306cc51f51599f5e2c527f9c6cd1fe5451e38f82a5080d3f162fa8fc4a27706bc8cc4c8f82d205e400c40dd81ba323a891c0d7003144660b48179214d44360d492aaa14f04448535109848a0a52881c6050e75430e2a090c2a1fb176439250f18872089a870c11322c1043e2ec841b21c20832084c10f021143a60788439190543867d78f84a1bf093c84050d9a12a003484850d58c123e02867c6ef070942c60b6817f003142961fd830ea1473e6422d507f836228fa83bcf6b08b541b634d82dca0d33fec03391c0a0bb0fec1f683828213042400c505b849a027c14e46e182d200621a2c3450dc13fce22781151fe513b627686a0991f179410e47098e12323a36dc71b0dfa170c33d86db0aee1c52825c45f043600e407150338436117c01c9090a01f3e6422e485f8642217a805c245052d3f962278fe49fcf0d142034fc581e2089a62ec6210c3a1c521c4cc5d07110d9e21183669f3700f424d4e1f8db618a2659c6050e6d32ae39f8fda994f0cec7324ca38906159a1b3c2dd06ce101a64cc60908a21cf2364c6c90c51325618f9032991f1c143144b778bc62dda62bc6a718ad13a615284e8991710ac7cd4c878fea1162641c5f3044d217e207903110be21b41f287f508b531f63e2930298f3064c0f94183884a060a638c19f18d317cc1124c658bb24c3262ec3fb05c51b96372911a98af02ec1604c5382ea109410e4c4f884a117a623c4391c3d037e02180de973b2e545ce4849897a2122621c04d245530f632f90f29873103c99146d1809a1b423abc4c30ead18de01386368ff3131c3fc4c35898e46fa617c4bd21e11ae600786b890e344b44384c298c5e20e23fec63d0ff92e6618f8b98984b013c8a34c1d88964ba260cc08b261130562a092fc8903007c2404c118bea4a4a607c413251d01d600e80749817108c9514bfb899a47ca5f9c02b248d2fbe02690a2911f00bc447402d805a437a5f1c05322112e1620b8b8496e717d45b94b61886e2d8258ac41b16292f7e017921c97b7016c92d4bcf8c82498a5e5c5d1258d2f26264910c978700b48de4bbf83d24b6a5ddc419259d2ebe21392788307178c0c14bad888644f240fc201103d2d562108218947f181c5aa43718c9a28fa0a2c3710289229632788a49753137c8db4ba580de433a5d0c04321612e7630480e916523e0433a8714972310f47b4886f17212e562219310972317d45b982250df6064c2c24b8f8b9218325c2c5d726592dfe2fe861296f7175c22c8f9926592dde22f821b014e3faa0c0c18104392dce21e872c96db106c2ec879710c6083494f8f8496d309848504b618be249fa5aec5d326192d662fa8f6910de08941cb872c871f175c1c74b55889a045411b4b51884e4ac25a4c0d325b92d163aa8fda968306547a34b3d8eaa03a259dc1c1236104a61138cdf02512cde212821882c302940128160832f17cc0cb82249667181c597c1051ee11ece3d9872c965b111c9364b298c12114439c4b27a0561832590c3fb07d6091416e4b1d88464a341c14b158bb2083a582c067211d2bc602090af25710f9e2f2821a871f02e410742fb88560c6c14f845507ce0e3c17d4a3f80760b641294849804618c47da865d0c6242d4011882b10523f44824847f0b22212235ec6970d7927ce85282328db300843198fb4828b051436c48cf809a468a454cfd1200e462a452c04123b9162602c81db265d13668d585ff09b219142c491b710ff17842a0914890f700bc31f847e90e31914268921100de1264813885d8bc2139c3ff485780be050c0f381ca9077065c0cc89aa906b192487447fd86c209022e0c393232116de28186ae83f701940e7408992e202dc4f9407d8c62131c7c4400380062bf403e85c117ee02240fd407d8b822fdc03e81fb83f6001a03ec08f17ee16dc2de87fd000e024c031805f0b0601f441a8c53178620ec2b888ce906b1ff4003809307ee0184200805d061a20d403e80630b6e16f402f858317ee080c41d8857011621fa42bcbbf05de2d8241dc7cd196520d603185b70b7a017c2c188a51152022c2cb887a80fb1ff40038bf7175a018c03e47fd8b8207ec5fb45c1801a00c4003426780b6215a132c05b10e107ee09b924081cf00bc31f823e80fb17042db805d0a59000e5fb807d01ce099c001869f1639039e5fb80030c82039c33881fa81cf2fbc03e800317ee039c01080230402081c34f8b3304ca3052073c04f00fa000c5fb8201040e1ff441a869f0a16490409880e702320abc16c807f0eda412462e912316ee448464148358ffa2fdc00186410d36142c35747fd97ee000c41d87fd0c821a6c51f47fd809e024c03f876d20923dec5f180030ffa20d482c86150cc62d4492c827118b920ee5fb8003175a013c049807f0eda3dec5f186410ffa4afc41ac49d16824d2492d47fd809e024c03f876d1ef6001c0338bfb21da2f7a34fc4db107501f65f1800d000e00ec01c803d0036000c13387fd0d3e2174578827b160a013c593883503ba01f40408b150eda412462e407d99062ddc08f807c906b0034003803900362ebc41a8b20964f31c45b9866324792c5623b81dd21aa) (ReplayFast.packedGroup 6 0x266444280bb016e24f2442c891017e22128e6c71b0682473256ec0570b8124c656e89312827163449653f1a7e22ab2a08c16902f24382a07c59b0b3e2afaa06c1b30b05502e2a087ff0a26160a884c3db2211502617982ef1c9d501e406860ca80b4c9c46f54038c1647baa00c5ef0c194ffe312861d0ddd4d16207934524214ff647f859b137526f64de858d13754fd6217842d27e90f9e06a83e6a7f717bc21793f2a7f32aa42cc8a9ea7ef24742cd8aa8a7eb10ac4cd53f38ed6089a9f8c58d15514d462dc852ca19f24c42c98922870b0e1436a9351219d2b762ca859b15b94fbe18f93ed8642273a1aac86f1ed20a84195844706a94fae0829312a7d3041498a53e7970a3e649a953e588922cca9f1c105224d4eb60358582a1fb106c3cb8863162a43f405993aca6134c248eb4b2f8c0e110c59752c984c24b229f0c33d27714eee21a93baa7bf111480053dd8ca21bc260ac5e318294f6e04087ab047d4f662f1821aa7a30f441eb834c83f74f440fd534ba7a24d2a915c24724554f5e06b93d582e608521d4c3df1ce50e961d283de82930ea40a453099652108498484510c1208cc1d2912701d2080438d8149080e0ccc0564d9f9aa233ac08d8d9ea7a707ac1195395888a4e529e8c017002a045a70fce1f0b854f3e302851b155d4f3614a8293013e1a4a6ffc35b06b237fa0a4c1490e2d491e1ee9246a78f17940b993c6a70f06ac9c3504f9f1e413a800c3d720014e2e0db805d03ed037621380dc8ec706549c5422183ca1d8c11041818bc6109c06b81809f8b10ec7e253cb85f23b1a1b1c40906c54f262ff8b90a78f036410b53c585aa0cea9e1c1bf096601c2392c40f0e494f0668784c11a194efe2f187fe87370ba41cd532da14e4cb400c53bd8cf641429ddc7a10fb248829dcc29f08221d828ebc42123ad488619e83bf24414ede30e864d0fd14ed632887e8a6e717fc9b951b1877e0d8a5b4c0d704391fbe2238261087a17d45b491b107610e7619e842b26f21fbc1ce53a9848e4ea29bec6bb27493e469be8f90a767016c61753b185b61a6c32686aea75f111420f908aa75b1a8c16f47998f32303a9d5c433067a1e6a384c6050c521c24363873ca753036c16d46df8dbe15241a653a786920ec29d2c32704c2111c7dc53a389ae02821a5c71d0696101a9d0c017002203829cfc01701c14b167b4886f06a946e63a59282834f10fc96241a3881a46e2004c1a70012068a9ced37b1f5e2f2a643d37f190d4e6e290822ea73300c407053978c3a1b3a7d3c4431f4d4e5620f8470a7271ea47bd8bdaa7231c2c8a647698ed21172608c0eb18214e3e36a8710a41b112c906538d887e0f44236510f8ce218a280fc039203e443a181c261165a0c441fd8302a34b016c8d28bdaa71303ac0c99301a7122cb2852c22303264c045b4873121494e2e21a87d51ed20e6c110825501d60c329c4c3fb16d14dfe20d937ea70f0d1c5b443058a8a150c1a640ad860a02b25a6c64916994e1632382dea70706e49c0c5ff21c54dfe3cb88631f220d747c2537d86c23e129bdc4130ba605741065379885611627d6c41b0bb21e5c4318fac86ab10f41aa4c71886a31c29bbc61d0de13eb658a8fad0e494dd632186f09fe321ac7aa8c0e857b102c15e46c9889a3fc2361c6c30d914dce29684a90a7d0b0620582c0a6e31a74296536f870a00fc1c1536d8026003407151b7849646da9b5c5f5087a08925acc43d16b1441e21e9106947f3fd422f41158c12045451f86cd229a4da6947852f10814d9e3238643070d4d9635d80eb0621188e31386230e291d8e3b187a0a6c715049b0c4831fc54d7e33e871486071cc4181535d854e4b8285bc6010e790b0e85b82c2a6b71934358430386060ec29acc0e525c13f9e38e8fe6a03300e401d8386855b178480c40ad815a0ab29abc6d51f621bba9aac5490b854d4e205845aa33317d421e9198857f40c485b82bea3333da44379198a6a30e043288384a69f1bec2c542bf81761a9c15f47e9852a0a74030826885fb1aec17e44f78fd213da9a6c4310e86116a9a5c06503894d263398268a68b3e3c22d53418cf61c4299fc6071f014ce633e8710a51b19b494653379f321162998c2a1064e0b72997cf5102554cb60d791a6a6470174030830ca63b4a242365309888611ba981c6790d9d46c637d819323614bf605c820a8b6716cc974c0c901614b6e20d838ea59f429c8d34db788363e426c9cdb7072e364a671c74b08e5066637f819919c53d9e21e8f66a58f14ac2c352bf86820eba958c23300ca3dc2951c42302fe035c10a529f9c8a367c17c8e5ea537429c11752938b4e16ac2965279884649e2947c4e70a594a36337873ca4ff00c4050527984a2190c1c1526f90e62d82936c66f0e21498e35d92d6a34717cc21e8b61033e468a8dfc607046646fc7b8525f80620b6a7b3c2a1061a3ee407586bb1ece441a58ec2511639496e1998f60a48f0ccc2395241853a0a54030908ea3d301848f44f679ece4b9a91ec5510e4548d63208b1196221aba915c0d705b548860ca839ea43b10ac1e08458a43341c437552158eaa39ca834c60908a241a2908c40f0e454836385873ca113422460451f38ea639ca8eec5ff174947060be8386a37f06a485342a9855213b28dec0e90c1211442908f70a373428c1c751b782f2)))) (q (q (q (ReplayFast.packedGroup 6 0x2dd4639915f0a5631aa50ec71d0b6a1c6c2dd8bc716c628745ec851d179a160c02d871921da19d45ea4a1d872a44bc12c8bcd05e214ac5ea475b8e22312a269c26f05020a148c48b9f0eb620ac7e884d30cae197c50e44d384de0a041429189173e3dec38e871b09a62e1c8ae825d071a2f0c61890038cf631862bf8718986341247bd90ed04ba0e3438e871b18621c6433a9075192d30c62b684a517e12f0e8c48f7b21da0a145e18b7518e614ac8e18c6a978746247bd90ed209241ec5c58cb90a5641d464f4b8784de2f8250ec26f006a1c7c38e85ad0b76450c3148c370ca209346248bc31736079c0a191d089a709bc140828523122e7c3ad882b1fa23dec38f85bf0e3a10142da85ad0e3600042698a1d0cf615fc9de91430e3219441c68b87186e439c6244b87a2ba09641788b8716f2439c5c44b878a422ff250ec26f1439134e13784d3143b2fc402d8be089a709bc14284d317c22fa41ca8c0489a70ffc1fc826f050a0ec41409189173e3dec20184d3061a2874618915d05e2146c5c34c3196de0bcc28d8c44943b135c50e44d384de46247bd84d304b22f82269c26f17c209bc140828523122e7c17883ff07f20ec42dd8c3109a643142958857190a46545d84c3184de0a141ff83f907622a125cfcf7b07f20ffc6188c4d0cbe45cc5e2947f10563f44a4083b118c60e5483d910b18aa2e7c62884d315092e7e0008035232a400c8738b9f0a9631841bf81e7212d52067bd8c4d22e62f14824907518aa135c4205189850209bc144882923123164618947f8cbe1a24879863118b61f34628518990520a14140826f05121d6c5fa51438e3e1c74329862896e30bbc2958b808eb700d438f871d0eb6450c32986290cae19dc879807716e232ba8a1c71f0e3a450c31486570cee468403b8c84a287193432891430cbe46246245143a1e645d4658475b88060fe4a3f94810eb65214a418c6b186614848a18b74a90b197432f8c3aa9071c7c38d94830cea1b3aa41d483290a46846465485872a492c318856b18f5520e61d8555186d520638f871d0ca618a432b8675290243cc3e68c40a90352048799483225e1f3464954838f9a3a6aa40cc77107218b4a3e547fa8fe01dc64b547f8cba01dc8798caf0aaa1f34642547d8f9a31baa3dcbe117ca45745b35479992231fc25f8b18a8ef18c43178c88a8eb48b429d9238a8e719ac5f18f7d01cd51c615a823ea8df014c177905ea8db193c7b7546b8e8a4b2a46bc6a711ad15563188554a8d3108410a46eb8cda19e414b463b8a9a18ec375436d86da4952a33c0590aea129a82fc65f20bd51865d293db8a261ffa7c2c42f0bde40b20c8c7ed0f2e218c0c88f84a02317f42218232909b139c8084845856a4f6a3e5c7cb28ce34aa3eec393078a1f6c3ee8f7b10891f763ee87db109a3deca30477b87fa0fdc1d746198c321baa060cbe301821dec3dc503fa07e442aa33c4c91e291f2e25d84c31a450c8e3e58322a8cb01740505157803a455aa31c02100fd41ce3359072a8c31bac30c9130a8bf00bc90d5071a0e2090297bd049094d090e0178242a147428c7a445f1886217c497b934ca80f501c9654a738e8a29caa2ecd0b09763432a2dc84103ed2b3650286a7159951662fb92a091eb249448480bf11e924d649589350b322482a1dc5ed28754c7620f931ca8af1074a1c846ea64b177c10e4f6f8bb63dba1c4c423048a0e228a9d3250d5e1c7c8a954559b6e418c1124197981e418c0cb54538666107c8f353878b9a222a9aec413041908a621e8228a5fb175c97e475780421d5a35cc2010d714c861ea9386a21b05ac8864b7f8bb62dfa3fec02b0ff91f262099320821b04349ae42a98d8a0aa217dc7c905f51ed602d87b4a61f17d498752eb80da4baaa28c43714353ebe2068fae869708141a5544f8bda271258ec64316395136218842d0856289aa25c90b0b2a2832a24c3831efe0e0299bc417041d0ece1f483b2a12726645c289409f5f4cdc107416982d2424a7b2cfaf20612db65b68b1507f63d92826c42f209943c607890f0a88f17fc2c153518b624d42a22c06d096d1e763ce860ca88719fc3144d9f8bde0b1269dc81b0c1922466cf8891198a048469d493d9276167c56546a18a1e24f2155c2ab0d4151062f6902ca87f1034816543d8c3a12daa03d40710ed50ee3d9860ca8730fcc1f483828a1b14342965437802e004407150df88460b7486f82e0a86b10c43ef5079883a41e2a0fd41f11a550ce2a281ce96f7105c5bd54318bda1832a17c40d041d50b62e485c715414d36207934ca033406484850938a92424a4a8c7730341250e4a88945063e250a4a8c321063a254246ac5c90b8e2352a15c82309263ff43278386a64f190c3238382919b4c9ca0f88cca853191424c54278dfe2ab27a7cf4f1325232645088af063623224bdc5cd0b92171c4bd4ae995d216345725425881e4d0aa11d1690b0150861ed817d1e8927ce33e916913e5088e2f7876b0445507e2cf8880a83b0d0422583aea1270d0c84946a98c3a1aa2a0dc42f08b5433e86785950b3e2b12a0cc00f001a045a8f1d1e31101505e3028c9908a22104119541590361e5c55289f1170a25b2370c0390dc14e9e3cb8b849f37192c249493d8c963e6a382c44b0e0a4e9a448c11f023a32f2003d14f000d1e763ce8224910b) (ReplayFast.packedGroup 6 0x18b431787e51961157e00e81e31f690996132855f17550b46269868305360b448a1862d0c5e2d5c65882cf0a1e1aa2168cbe909a61a0c14d80df15f6099416884c521350b46262914303c60b4400e8b39059e2e845808c4910b620a441890490eea0eac0418c4b023219d4622912116de141480c42d183c62e2c7da82d10c5e2c04624426584ca2e6c00f87e5171509960f184c52286010c5c0801f165604e41678505225e42445db8b5f0cea09945d84bab8ca61c743774b8b9882078c3168fb48eb31d648ba4b81898a4402595c01d003e2caa57dc0df09a62bec5834b478cea2c7a57dc4c1238d20de0218bb281bf194c2698be90e3e16fc20285b507f216b41ff80df160e2c5c9de83b118c22c9206fc4d30d060a6c06f88370fca324a41bc0df17d2194c38f85bf080a16d42d693bd2666310474d804d099a40ba06fcbe909a61a0c14d84a515f6450c33b85b50ca616b438f85bf080a4ef4036862d0cae037c41b8be081bf18b48a18657189632e402684cd03c643cc82f883105f21dd45c58bfb00ea020c5db80df16b52bee3168be909a61a0c14d91430cae129461d8837193e19d464b8afb105220c47bd877517de2df403284cd03c62fec03a808317562d1c06fc119059e029c06f4afba286195c5cf48379066445a413c4cd0da115d62bf867b0e1d12962698575050612945878c3318da2f1c026865f104e31dc41b8afb18ce4684418877503b21d6a57dc4d3161e0a0c6368837009a1c7c2df84050b6a16b432993bd18d6461c2698b0f050631b441b871d169631d457d824527b92d2e32f917495f716d42d6871f0b7e101432993bd18d62c045d18a95803e15a241bc4cb098a319c635867b2285209e26984a5161e30cc0268bc70aea0a0c63690db0f7a3dec3ba8829104e13346148c7516022e8c00f9226904f15d414184a518da30cc5e390db1ef620a432f82d1173e31ba30bc01d0c5a20da252c5750506134c38f871d094a1bec30b8827187e2f44026911703ae1edc3de877515f631fc011808100f651e442a834f16962e041248a950c512e06334930b04a632a4315864d0da6328488d86970a3632925a5c03b1696046c28e8b8095f70a0c61f91170f7a1dd40eb86fb22862a545d0834f10a92a561418c3f009a0b3c5a5801d00f6046c5c0851d0a421a02413c575094a0ffc1fc83af104e2f041cb8a96904f196c30b91171ef620a45cf8bf90fcb1c7c41346178506134c58c8b0715f6436c7bd88290f761f941ca865f0d0a185c2b98700904f0b449ad45c18a362c7a252c57505060ffc1fc83af09a61c7438d84a50b824d0459245c18e3e16fc20285b50b5a170461f8bc11896012c0eb867b277a450c3288c371892209c3ad45c1809a170432b867b195a2f648b981d70f7a3dec3ba8829099a2f123adc4cb24651706026871f0e3a1c6c8a186290c5619443ad8a950b822f5438c45c18b822f625eac71d0b6a1c6c2dd87110b092a563ad8bd118fe32a40eb802322fd209e3b7877f9fa22f223adc4cd099231fa252c57505060ffc1fc83af09a612948a18bcd19b61c7438d875b0e222c923adc8270efe1d6a413c71d0e361c445ec477f8726075c3bf882722e632423bfc71d0e361eec3de838b0eea4374040856d00461c64646475b8e3a1c6c3ad44a589a6336c2ba828307fe0fe41d7871b0cae2a5461f8b07178230ec62584c50efe1db4824912909491dfe0eb84c500ea020459c801f059e2e6c5808c4922ea1dfc4144a958cae134c66d857505062a5433a8cad164a2f6464f84c522e6075c3de8f7b0eea20a45e2c075010245d45ad801f19760b3c5808bb6952b15d414183ff07f20ebc54a8680973f18b434245f18e8617c22bac3ff07f20ebc26984030b6a16ec14d8b8724da195c3368671061e162c2ba8c771896318c5ec8cb907262e7a2baccdb07f20ffc1d78c310aea2a4e20183f9061e315461d8bc3192d15d620183f9061e2f145e083970aea2a4a5e2d07b072a1ef4404946717aa28941788bc49863100c1fc830f07fe0ebc6268c33178e31ac63983990aea30c2936c4d305364746323918d8e3e1c74314518987e231661fc871b08d61d325e6cbcd1626130c63d4bcd8976132458b4b878e3a1c6c93644d38e3a0fe438d83ff04de0a145c383af09a64d041ff83f9075e2a562da871b0b76160c3894a1d898231aa269cb87143a134c142826f18b216d42dd858b07fe0fe41d784c118d630ec5e68c9f07262a5262cc26f050a2e1c26984b9050216d42dd80630b0a463420183f9061e16d42dd858507fe0ebc5f28be9180a2ee45f08bfd072a15cc618c2f114412e1e26984b9170e210450e8285050209bc61884c70a363162630c395152d316620183f9061e0ffc1d88c8d186e319c6288bc3190930c6201828104de0fe45c391430cee0c3c26984b90ca60a141f887cd233e11ac1708be51422294c18d8ab097870e545cfc2f114492e1e2698a1d16e313045f84b638982131c63d4a1d85122fd2269c28909a62d8c50e8c9096c7134c144918904de470c61f4a1d89a60a248c48f7b050a31b41378c3f0502316450e8bd10e3a1c6c28e8b8105de014c5f1825720f6195c1c68c611959287602b8827072643b4648825716e23292269d18920923dec142828104de0fe41ff8b9f09a60ebc5c3865f22ba287402b913121da)) (q (ReplayFast.packedGroup 6 0xce489f4c6f87ae11ca636c4512621318e2f292f298c312fc6794789882a1e245e54c459f1e2f2a620c603281930fe04e81f896432c846054c319f320832614c40f24392ffe122838697f3064c37d858697df206c4318bca97b317b4a354bd58886490a5e8cef51d560aec6b64bc9883e4a2a5e2c3d920f12f0e2209054978317f42ef8612976f0ad40734bb3856a51ca5d8c5a708bd2eae1739392974f19645cf430388960c0a5cdc6010b851e762f784350f392e2e4328e70971311347b84b819efa486a5becf6517092dbe20e847096bf10c422c4b57a2b24182422c639108918ee31e802f20e218ea595c11b00f52bde0258af696333dec82491bb04b92bee027802120c92bde01081d701012a4e32490ac95032a0470885731d152a062b8856f1c3125564aa8de70a9a37c24aac5510a9e39f242bc563255e15923bfc63928e11d6634d93970d5d1b962da85bb0b022c1c5928b17072a15bc54046b7992e15bc65c46a998aa15bc63146a583c62152340c71b202519f6369911a8cef048402692128ca3439c7df90408c3719bc252461783b647fa2e0c38d0ada215a2dbc829209215d632e8c248abf013c00f81dd01010e8e38e871b0cfa0e8c38845538e3e1c6c180930289ef1fdc269d0491849097e419915c81bf4af495d407f8da60e6430d87bf04bd01de26980df04e201dc27b867f228601fc26384c9163101fe58984cd18fd01de27b807700fe037c13884a30ca22fd45ff868b0efe20aa256c51b195d01de5f68077095a037a27bc07717e112b63298bf109471c7c38e944280ff01dc06f826b04e2134c38f871d16322c5c33f86290c9a1a2c414883f0b822c2c58c8b1b0cb21a5c28e91df15ed01de2698aff00ee037c1388bf480ef037c38f871d0cba131403f865320d6157c38f90f300ee16dc657407f898a197402780df04da09ac25684a3189a319c63a84f7049609148d08023105620c47e8877512aa01fc27981190242047c59f909116e9128e0278c2f094513de38e93dc8947078c2568c89098a197402784a3101620243bb8831010201d4879801f168632045d3837f06e112b6262865d009e1d6223dc71d0e3619f43874377807e48ba174d18710b5037e5f084d30aea197c17480df04fe2c2c1bb88291ef6457457b8553071a412441586b7164618bc3408b1708f612e42638b13249e13da23dcb23071a1a6459286d31fa21c7c38e84ad228618a4589864d0a9a2c6c88d86a508f512b61c68699164a2c2c20183f90cee0c3c58f861705e212b451c46998e3a1c6c9a046818e36016c260866720e644a459246179616100c1fc871b061e2c7c1788a570dfe29322a9c25922160bc430b8b1686ef0ba426980df0aea197c342862f0d6e2c8a174c57505d20ddc262804d21c913de329840307e216b42dd922d233e159417086a886ef0ba47bd88290aea197c06f86b709ee0ddc34244f781be1adc1748f7b105215d432f94770d090ba62ba84cd05d1139628d8c8486ef18b43178cb12666326a174c0df0e3a0ddc2ba8681152613941748bfe89cb013406f827f0aea1a045f2882921da45746428b790a56470c63d42e98aea1a04549882b1fa251dc32f91130dca037c13f85750d022f9454988310eea008c4158fd1009a51dc889855312aa455c46782e921da1a9427284f70d312a4ea3b924a8d6f1c741bb468181be09fc5f2804d21da15d48ae91430d0220a4418877522ae1adc33b8a930a422df2549c575009a461c34046b78ca62d4c91491c3192d1a0602690ed2286194c2ba80df050e09fc269871f0b7e1c7420285b50b5a30f43408675277a32bc64b85030d6e216c80593dd19691a0661e804d21da45748a186530e3e1a0433b8a930b6e3a6a340d1430d024ccc6574a939852450c38e86810a422e241bbc37727b91aa61ba8ba08aeb037c1438bf4894b1c7438d870f0e2215b41c6857481bf037c5fa84a517d20a0c8e8866f0d1e19b43548ac68fcb4bfc54f46a987fe0fe41d8864705a2130c5498c9e8aeb43dc83944a581be2fa42698b190506191c8c68b071616100c1fc83ff0cde19b41d88b25061e2f0c58f42d18e3e1c7488740df97d2129426980df05a22c1c58993b3162e15d4029851d15ed185e2958b1e825f04bc848457589a64ecc58b865f0e3a1c6c3e088291ef641ec12e8b25071a400a168c0df09a61a0c14d82d1009e30bc262865d0c2e157e262804f230d0b4606f84d30d060a6c5f484a50abe30dc026865f05a2445c7bd8829173e15d230bd0f30aeb1f9464042d198f61c7438d8c8d05a215fc33d88410c561c6425c838d2321157e2528be90abe185c26586310d521dd4418924b0ae9209e0f1875a8d53008c2528be90abe185c41385758e3a1c6c61d85751895185e26586310cb61a2441588291fa23dec88b8bc91891157e265863100461c7c38e86510abe196c344882b105220c47e88f7b0eea444c23e91170a9613cc37b824b048a0dfc35b8b9b1882077430b808101062ce4024811921222dba2afc651099618c438f85bf0e3a10142da85ad0d5218a49de86570d1220ac4188fd10eea444c2af854b06fe1bda354c4cb0c621c7461d924b10563f44889854b0ddd157e6258bb7009a07743ad42d18e3e16fc20285b50b5a32349de8c7a84cb449488940df97d2134c341829b01be2bec13282d10abe) (ReplayFast.packedGroup 6 0x305c5de8631098e2b721e2c077181a197c609871d0e36186c5de83a3172e46541e2461b80ee1c741c98057186a0f168548c16827705c41878c0900ee1c6c59a813b1826303432f83c50cae0e8c5de883322e50f1603b8c13181a0f145de81db072643221e2c07718560ffc1f883830b5a1c6c2dd83a30aca2e5c2a88a6c82770c3c1ff871b181204ec1d1865700ee0fc41c18a70874700cc0f383a282770c3c0b8861b17d204ec59a8be115ba2ee209dc0630b6a0fe409d851b0466131c1e28c3318e6319c5e3947d0cbe015c5cf882b1052401c7bd909904b62cfc17382f9212a2dd21e2cbe11772197c0ed839322621eec7bd8e0910520f1433e835b0f9a2e7c658461b861e05c45b88bf117d22f844328bb88b1313042c4417197ea196c14781708b13326c1ad8c6a830b275c3538a6882e32fd432d830f02e22c3c03b871d07e20fe41ff8277030a2c8c9ba921f070219bc3388f7f07622f343724185960e01dc5818b0f0e3e1c741f883f907fe1b8c1ad8383030a2c9433786b714ca18a43228bcc830b1bec1ca83b114b105c65fa865b061e09dc03b81850c3605c42c48c2a8c3701dc26484c3182e1aa460d458980ee30340268c130b7e16d42d685bb249a305c32282d1235244bc30d8c2c830b2fd432d830f04ee00843408171030a1adc3fd86b118ee162462546b18042061435b87fb17d2078c358835b10a91fee63a8c4919761b4483391168d6f0fe41ff8841075e2e1a358cc4924ba30dc354c64505a106165f48021030a326c61d8589a4361eac36841858042013c3ab876f0eda401c824921b0cce312430d8cba82e32fd432d827718120c3c03b85bf0e3a0fc42da83f90e360ffc2dd864326ea487c377874d208e0e0433786710a9605c40c2902506720cb42c0852d214e07ec5f88be9180a16245dc46818d02130c5f8468197ea44542648bec8cfb319c1ad8c888cb7302418791888caf01dc32b8c1318560d745cb4657976a0d6c1b08ba2894b25e4533939d15810e8e02f80a106721d32187ccaf0d5201dc340831907460c3c039829687570134a31430f894a1aa434083a30a360eac031830f0cae07ac83887fa8caf01dc5f08bdd17fa2ee431980571f110eae18c8077052d0c3e60483a30d021c742da85bb00c60eac33e81eb0b0a12dc835861d061e0f64378430f80c616ec34083a30cfa0eac2da81eb0b0a12dc32b830f0cb519f628d851d00c641c403b8be116622f745b38ac30fa10eae1d58c088cb72cd4342430f98120e8c340830f07571a641e8906a861f20a47bd882b200e018c18c840307f2146c18783ab00621adca3d43ab80ee0eac65d8c2d24462d6a1d5cb3500ee196c342882b0cfa401c1d58c0c8cfb196c0318b350a3620ac41490071ef6457486d89d50d6220e433e923b047e2d4c00090ec8cfb01dc6138c2b0d2e19f24eac0770f9a2754907851d16d527562638b42907301dc5e98c2303d648ec8388b4e894b2dc434083a3094a2fc45f086fb0e3a1c6c02d8acb10721bfc8c88a850c562cd41e686f0907316d42dd85811589129603b8839160e2c0c5928b170c6612944ea8b46907301dc6028be1107218cc318862d182e1f34611483997e212944ea867517f90eae91d8b38874709e457f868106320e8c26683aa87470e8c20185b507f216ec5d287a71fb20e842c243ab874601dc5ee8c0517e218cc1d590ef10711a065f28681181132be3548bf4990b4ee43f64b3580ee18cc3178c2a8ff71fec5fe8bf524622cc2561c5bf0b6a16b42dd82ef268d1ade2da83f9025a1ada4fac65d23ed1ac603b89f50d62308a4fac2b505662d3a41ec07708060fc416d83731d551fee03b8bdc8d6f02849e990948d5309ec35446b1856e2cd2354cc0900ee1c7c20183f107f21c6c35486710d621474860874d0d260c5c23482910c820b745f287fb107a132403b8c37182e321435b8c80907b0fe4201831717c22ff41788a388ff701dc5838b03163e2c6c35bc2f1056a2732358c6710a561b3c3a6832d06191aa638f840307f21c6c14686a90cda20f2354c077080630248428bf1051a0fc438d85b50e3e1ac414885bb0b021c7435b874b0e9a14c41eb93750ff62f345f08ac323e21aa23fdc5ad0b7619143fd84968d6f01dc20183f105ba16ec2da858118be2c7c35b8caf098627d2657c077184e0ad465746b18c821ac4357850b05b542162da85bb170e421486e50e5a5ee1ea286ec71d0e3619bc38750798c9e128a838c13724fd1f4608e87d09f8b00cc02f81e701413e5e30e870e9ed7051c7cb83e908bd367e20685cd1b3e083a2b0c5410ac1325664a8f6b1f891f4615987d0a0d71c6c3a64903819e4552326c64d120541960ba92c0a0bf0a841958312a0ab102482a4bf99ed221bc7a38bf928d541561e184589713180c5c44b5f881a2d7a820c44b0e75400e0759002a04b0f2c812502f9b824f2c7814fb988820ca47dc50139ca23a8417c8daea007502494f4fc78842479a7dfc4411f8d3aae2018eaa9f331d14a1a4f8f9a463e3c6954b8982062e227c7c4bd1a613d96216845a9ea7107c9434eab80ee0b72708c74b250935b620b82b7041d2f0e1948bc2997310842354cb58b9a10347c24cad8b96103c7c24ca98e8e4842652c0eb27f5327e9d3881a992317347a941978872065a646c3cb08dd31fe3a58e9c98f7))) (q (q (ReplayFast.packedGroup 6 0x31cc91d877f09722de66ae83731d352d9611f88cf8a3a3a2a30cc51d1b5d0bd6177823f1d162d943bf8e9b0c320bd474946198cbe132c30c88ce85eb08fc17a8e8a96cb01342e0c7a91ef643b4270425d847e3a2c28e8daf244a357412e84e18a363a8212ec665219908fe02d85c1047e097467d84bf1cfe48946ae82b302421dc45b28ea084bb08fc12e84bb1cfd09762e08ba909e619ac02d831904721f349128e9b1aba2de484c802701821ea46d78f7b21da1484750423f8b820c6411c823f19f6138412e8e7f0f9a489474d82df16f227da12ec5c1047e33ec24e8b8b04ba0a44738423f804208fc6ae8121222108fe01085c1244a39fc31f91c30f521fdc3bf823f17be3a6c15784f30d69170674985c109823a4a639c63310521a1a2e0c6332135097612e87671be50976335805b061e1edc401825d0b8241ca5c5ce8b05222e2c70c4c6b8a3a0c42633d04920e5317e6f9830f1055316e0ef81d91be61eec70c4c598a86213227fc2010c02150427f8c148e3f08c411785a70e3d0996011826498af008c264917e98ab10bc82a4c51881a1fac3f68f690f2e3d1c0ea820c873b10241ce42138426407a165c0770595313602691569893111c6244c358d2230d2623c5ef188d2c3e3018b0e989710fc81245618bb615821bbc1e906ed090e31f8242845317d411447f387e23aaa274c6ab09d10bee3f982fa873b0ef41ce4c49865e4b22384c44b0e1130ee32093b6986f106462b4c3587b6416a619c02724b12c763208b1c985b10d49104c2b82224f0a613c3db236d308e3008b070e71306e2a0864c982f05dc06e4c1387d22cca3cdc3190f36375c1778ed696af02e45ab4c0d889e101a5fed10705e64b9a5fac44521052c360138b0d047d2fc6801929f1b560bc46ce4363877a0cf41b141278172049a5f6c40d21452f962058b5a97a710c45e94be18f2e2f7640d8b8e871f104c1c74bd38e8a51025e6c5fb0e752f1e6aa84c71aad049e57980f1024d2e0e5c18d5916f32de46a682b51aa12ef62e58ca888ab0c6c22a4bb9a20e4d949734bb58bda1cba419c5cb26890e5e5da83971066388a1cbc399072e3af25dacee3072e38aa3e2c86f0f1e0bb4397479b8d7640bc17982f11b75173e3cd85ce88af13742b343e590d221b43e287f505820f9422b4ba38f2e218c9bf8f911c6d1436806850c973f146c2c34b978ec232da5c9c359208607848104b87823633f25c1cb791c7a0acc72e4b7985760adc71a43af87d20eba5bbc0c922452dd605d80b9129d235e46b889c96e3004c00680e096d741141124b6782fa3dba2ebc5d701723eba5b1c42d06364f9a5adc42f063e41dc8784b53885e1034439887710f21e5c3d287f5041e441c08e845a969f17247c24b478d761f7a5a1c105234d2cfe2268103045d2ce63538ac490cb11344324b358c863f4a598c6cd20392c96220832d1ec12c7e21085df24d22c0c22f4b178c0e2c4e7b892b116ed2c3e2a481bb0b092c1e38387030c512c0e80887bb17592bce2f790f0958b103c95b845a9587103405b918f266d19362549446861b0a841868f9f0c9a0b6a560c51b0b01299e2fd8749088a1ce250ec6cd1fc927562068c3116bd25e63a18c9492a30c849a648cb9ed23d1a454c6010e6d21962fe913d1ee608ca42ac79710c636dc7ca872290a3177c972483d8d8e1b0431442d7804201348e5825c85970b2c16b84069073486c36987a910a21c021cbc39707263b12419ce2b072a38723fdc097011a00620fdc55703f608b442640c3856e030a3ddc0a700723dca3d3cf710e3f0fa410d46e58642403c98646b78092232a358d15d20ce49820b0cdb702c22c52340c5f7233519f6318865909ea3f02098c1312121196e38a91cd0e1d186e32f804d0c66008430d825d0cb602041df91fb2495196e319909c8c37197c30cc6332305074e02581d3028225441e345898c5e18648ba455389a61db2272c4e519e212ec67744e58992130c73a44a3806e12521e3c02100960202187c14303ce00cc454413b82762b1a0b8c60b0e9504ee09d8171061e302403b840307e20fe41ff861b0dc60e0c1e384a316c6147426684c71626305c2728b7904ea0d6c62887a70cf9128e604830f02e2128c09d44ad8cb240245cf44a38c361b8c03b83ff07e20e0c31784cd0982128c60d8589162e1f3464984ad192e19645cf882b200e08f415a827518a912b603b8c1b0aa6315441e8680894713341e3861b0946192c32d84ad00ee0ffc1f886e30706146c6138b1f06b609d441e8c5f0d030ad44ec465b8946192c26683c70c361b8c03b83ff07e20e0c20183f90cb62c6c611827506b614743d38c5b170619f61798a188cb7196426683c70c361b8c03b83ff07e20e0c317865b16060d6c5cf882b200e426411e8af3055e14140c243c780ee100c1fc8c13143a0f1c263827518ce313441e851b0a3a1e9ca3e82b518e62dd417989ce8c37133430d865b87e209d462c461b964613042638b1720f22c4a09dc1710d060c3c03b813b05310f1e2668b0e878b140c93a43a3877a4de209dc30f181246240b8830f181204ec5f4871b078e0e8c1e2861b1725195e37990ab0ac50f1e5f08be9078e2ee230dc71b03c2186c90243c78e36076c1c991730f7638241e3861b88a61d321e2c07707e21c6c1ff8c13181a0f141c08f7f0746) (ReplayFast.packedGroup 6 0x9cc7318043003e300c60281cb1c32012c0ec9253108a2de20e5c04102862efc0f4806b0742072c00c86030182030e27790ae818301047fe86b92075019e7388043003e3dfc752862f1802197c03e8e63051633ec010804d2496464441588291062401c7bd87751b22090412d808106ae0d7c219829f03b21f5a021c0671ca201f4731828b0085019e13c8043899a33ea00fc01f1cc6030473880c300ce3a4c00f8e63018239c40fd804319f613346f98633060245f47284301803e398c06082f584e639c20fdc65f02a309cc72840c181823a2c0338e93008633ec266801f1cc637cc0a88e410c3647f45c98e510cb20e3475083011fb105460338e93008633ec0608e8b099a007c7318df304d6394432f8bfb0eea20c487993331d3503066f9804319f6019c74984cd009e0304738916f0abd03060338e931be6010c67d801f1cc60304061c27f1c8103060ef86d88087010c72081511d16019c749865d0182007c7318df30516030a0a8c0431c8237cc0338e93003e398c060851b1d420a2c32c80c3a3fa39c2060c01f1cc6019c7498df309823a2c3e6851b1d363a841458e71095a410a021c01f0502398a00fc01f09ba0bd474580671d261304021856d003e03047208df3245a152c1428e7103c21684137881118ce3942021c01f09ba010a042d0751ca1010e17a8e8b00ce3a4c260865d003e03047208043010a36bc6f98c03180a48b4411854b0bc2030c2b282851ce2078430b8e1904de394402d8f431d4205445d08f5b00ba248c4bb8a650136054c0ad81fb05ce1e4c8d287e501464c8400c41fb91a628e40fd831f28a62a7a0a8d22d10460d3c122837b06de40fc0568923080e0e3404d830b03f5030e0608e41245a0bd474580671d2613040428daf003e01746f985450aae406c0538d5d22720a147528e7103c20d74491897714ca026c12288d3016e27e200fc0851b5e233c67d80671d2613140618df3003e019c91b8e928187019c74980851b5e03047208df3003e030c72881511d42194c3168e9b0a0645420a8c65f009a010c1788f890cee18b46ae8e9b0a1e0b6409840c380ce3a4c6f980c31d3618b40a88ea10cb20bd474584c5009e45ea17ac0850c3105460618e9b00ce3a4c0608e41010a36bc6f9826d1ce20bd4262865d1842157a061c0671d26030472080c30eea20c492784b90d15030e0608e411be64ccc9278e8b0972013c8b140c1810a36bc0338e931be600ac06081511d36030c4159007247636446ae82af007a143c09840c399f6030c749415199f63a4c015877f200e20ac061c8cf098a27d2060ce930182401c41587cd0186185474540c39d363a4c2958150818348ec6c8877f1aba0abc74d850f21a50216061808509ba33ea042c0c30972030472080671d2637cc01580490d6e494c26c876f0eea357474d90071062192c2878d91055e0214750865923ed030e0608e4100fa39440338e931be600ac06182e705e63a842408e9b0a16136467d450b84f247a41c6850a8c2b18cc32e86848a1739c40338e93172637ca26cc0671d2603047208df300561dfc3d88775099a1ada240c0c11c8201f472880671d2637cc01580c305e63a8433c82e70c660c6432583731aba0474052923b05662c343d884f30eea125c006803704d233ec14e8481074238621accea1064b146c74542838efe0ad419240c38fa235741b980c31d363a2c3bf90071056146c0a8cba71d41030e32e863306e63a6c99e877e818337cc32980c1004a007c6ae8cfb09ba467a060c0c119f609bc0608cfb0ca6019c7498e5122ba1edc3bc84dd0f9a208c8cf8e9b09e6357408e80a5018503060338e931be6077c060815104bf133c7454151818212e4930876d209201248b240c18d62394408f8c03180a48b4411807b1d1605442818e9a80f721745d240679be6300c60280671b5e097c731807b1d16136467d801f0182394403e8e410b8201b470c8c43050e39c2060cc051806136467d801f00de21c42e0803d1c823574159827b1ce2078c5f987ab24c101ee12f8e6300ce36bc6f9922509b6357401280c11ca20a0c5d4882319f601ec7204283818239449128d5d014a047427985031d36030c3be87b104e2426472040c1a44a357426d866b00fa390492788231d3613cc15b80c084bf097c1478cfa84bf019c6f9801f03be0a3414182771ce239041ac80699ca236bc02492251aba2cac3b7876d200e3dec11d824121320abc30a8e9b04b62be480940679be6097c032805d00d2019c70c8cfb1d162a54728425f980a300c2858e410b82097c74546958506398a2e0c04309a2409c294885d2459097e2858e41051233ec1388e511be6077c00f825e8a1737cc2858e5104ee398c912851d1aba3a2c03d827d19f501ee159802b0242077c027807b0ede401c5f9827b1ce1142e467807d1cc60a3c67d802b03be097e261910084bb05043c6423f856a3a6a03ec25d19f6301411f8e8b180601f473f84d91d26197c3198b6504be36ba17ac52b1d1501f603e8b651b5d01f6017823f1d160bbc02982f51aba146c750866521da1edc3dc900710861dfc0738e9b055e142c2e0807d1d25170632086950d650bd6029823f1d161704932425d84ba39fc010823f1d160bd430c425d809a08fc745825d1d26197c5c590ed22ba3a842958dae971700843db8f7b200e)) (q (ReplayFast.packedGroup 6 0x39fc0138e5104de390413c8e710ece37cc0258e6323ba2e94030807b03ce41c203dc01d1cfe09bc72082791ce24974752801f1d2600bc31890e30b0a151c03a882b200e1dfc1208e9b069e192437b4075803e1a2c749404b804e09d47284027804e3a2c02588291ef6095428d851d1b5e014c034404b803e3a4c00e91f51cfd009e00e8e7f003e3a4c013880910621552013c01f1d26016c8b2401f809633ec00f80271ca1012e0258e7100ea0a1c7204075803e39440258e7100fa0a34731404b803e394400e8e7f0046012c03a87bd0eea1b4203ac0751d16007c728804d00f6146c034407b919e01d600f8e51003a39fc011807510161ddc3684075803e0212034ce511d42404c90b404b803a132473f401f803a39fc13e8cfb0992007c6f9801d1cfe09c4720863f04fa33ec13d8e7104ee398c0258e8b009e30cc6ae80750ede401c0344075803a39fc01186b715ee0302034c01d1cfe09c4720863f04ee398c13e8cfb00963a2c0278c331aba008c3bf80e71d360abc45c404b803a39fc13e8cfb004609ec73882771cc609c4720804b0ede3f44803887b0efe039c90d854b1d360abc8758ea48097007473f827d19f6008c13b8e6300871adc30c401f803a39fc13e8cfb004609ec73882771cc609c472081dd08ee1ec43ba92611b5e233c25f855e803b007467d801f1d26010c13e8e508087007c749801d19f6009e14782891cc601f4720401f803a33ec26e8026803b300c60280431d26012c72080691c320074745806d0b81007600f80431d26012c72082871ce2300c02080691c3209c4728814303c63014261807b1b5e01943dd8f731aba02bc00e807520ae1db42b68f7b22160e340e7822d215e136c916407b809639040218e9304e2394426182871ce2078c34a884b023e495c3de406980863a4c0258e41050e39c40348e8b0f5a09c47284069803e010c749804b1c820a1c039819303ee39c40f186450082300c60284d10b8221c42948f7f093200547288ea50a961f741a78ba11eb6061a025c01f00863a4c32280411806301403d804b1d16134424c855d0ab204d470c81d90a4a01a209ac67110ba5112034c01f0082010c7498c0500963a2c4388e5100fa398c2688f7f1d4a0084034828d06b639c2025c1351ca2007c0218e9304f639c40258ea509b63dfa09ac01f00863a4c261807b004219140208c03180a15a43358e19244a136c34f84f91aba126474d90af0c72426415d86370f520b5c57d81d11ef60e3408c811b17b636bc173822d269501ee00f80431d26191402084db092d012e31e80210eae0d6c9224043803e009c25c807b1ca2010c745865d026a2294752804b1c821b6442d81e303b220a47388e19209201ac1d08af51ff104d601384b9003e14142818d5d1d36012c720863703a2076409c8e18809701ec0258e5080f7009c25c801f0cbe01ec09a876f0eda401c82481cb0906133c28285031d16357474d915f213238641bb8e40839704d43ba8831004e12e400f88a516963a9209ac04d004e12e400f81351c82008404081d1099e3a2c0ec8e19027222941748ea48273050c02084830a0a14047c5903a826b01ec01384b904fe398c6268d5d003e01ec1ba83711d3618b401384b904fe398ca378daf0f76386461e88292092197c8af825e80f7009c25c8e7100f6186c7318e41039604d46ae82cf1742141409c9239030603920e5c65f004e12e400f876d0eea3dec418917322ea38647528143114a2c047ad8836826b007425c86d080f701ec18c868300e60a6a060ce190f7636ba03dc04b06321a0c039829c8097012c73180431d16197401384b904da39c403d8d5d003a048482c407b9d16197401384b900f6386428286170a9648e203dc01f0f7636bc08f8e8b0cba009c25c801f03c6020c2828775114a20c48ba8ea48097010c74582f503c61b641358e408087133c013c01f00823dfc752862f0086009c67d804b1c82008490d9007105601ec95c8e9b174e3a8406090b506490306262832480f7012c7208043003e3dfc752802719f6008490d900710561ebc427835b0a9613342c4404b804e33ec025801f1efe3a94021862f0082300c602922d1046152c03d8e8b099a078c32e91ff1f6a248c70c801d02d605f40358d5d003203345d040278096009c033c26f1c81009e0258043003e3dfc752862f18063014033855d004e401c415885b28c23a2a013c01f1efe3a941ad921b047a009c6ae827506e608fc7314067803e3dfc752804306b6012c317804125723a6c033823d056a09d47314067803e010495c8e9b1efe3a94803882b10b62e9c1ac404b9ca2007c7bf8ea50086010402584cd098233ec74580630f9a146c74d8ea1174e20ac414882d200e3dec3e791731c32079c050907100ce04cc6ae8e631b5e0adc4e4404b80861a0c00f8f7f1ca2197c752862f0082300c602917515ba20ac41488311c32401c7bd87750286012c67d805f03ce00643da80a101823a2c2ae855900ce398c8ae85251b5d019e14081351c823574013921a80970eec00f807303c60a6414d8075124648b46ae817d059e2e82021c01f1efe3a943178e7100863904916854b04fe0a141368e6319f63944266804d24963e24414882f10623a847bd88150eea45746268daf1aba14ac3dd8c5b15021682021ce7100ce394413c8cfb0042) (q (ReplayFast.packedGroup 6 0x1d04474484d8e8224e2424c6e912591a0e0c08682908b194c95192cf214e06fc3d6d31f20fa1eb241bc80910634c441f993130366042c996850b25dd20be2139064905b4c441f981b3221a4b3a3b5c5ef0ed62bca415c33318dd088621a822090530054006818c904f40ac17a4661888e4b4a316c5d90e862d4c5b945b3881e4dfc9a143a7874e1b749af437186e2185461c86610fd504260ba8bfe8087113415084271012010c3168109227616cc7b840438352059c02148258826083a29dc5dd0c1e14ec2ae481580be073a408c6a30a211cbe20f83331f4d1986437863517b21cbc36986611049202621393d689171c6c304884d0a8a3164228848a8ff30f741998cb88fbb03242d4932d227605323ebc32917891f462e5860d1f9a40c23bcc79716d90c2e30393c70bca0c2c8d387790f4d1f3e83193168f8305cc06b94688aab177c2aa412980f204a23dac31d053e30da3bfc3330efd048e8838cdf02451ebe91f8ffd22651eb627792e88f57103c2e5831f17a50ba619082e88cb73f9c32d47a186664c72052c40f01490d266cf8cb5023a4fea181c26106050c367cf82db061a0d241654303860603ac852478d8e9221420e3d2a31f1a4b740ba85a9019244ec0e383f3029a4cb23bfc43f07a232e21cdc79f0f421d843ec839a8efb4eec81a4779819644ea3bac42d20591d9e3cf936a8eb70d041e687ee8eaf17643ca88611ada418238fc819171d1bde64f8b8e8db3240c9ea46d188961c2c32f4345868a18a235cc85d0a5e04ea35bc09b03e91ace32784928c371b04611448d8a824f221a2c5470689122e245848d107a186c94d93691931134621684d08b1317842c4465f8c0a197a358c64f09c5162e22186030b162f52110c195044108de301931f046d036606580d900311a7e25994468d37064c9504695a05630a2346cc1304311a2e3748689877a0dc20afc0a703e2057c01880188d0f05d40b492dd120606dc342c08703e11a0e30185410bc608041188f710f4e4c7c1fc915a8617042c1854677884e4a72291c70b0a4648322c5c7bb0465148e291858a8cbf1d5439c465da0620c6c82746538a9206ec0b691ae8c7306ac0da89028c6f1c7c319c0ff232d18c622191be8c5b1134084822e837b03fc0de461b909a151485346199fd644e230bc42108862c4a30ac74508b1170625980a08b6f449c29594168b4317dc871458989ce1ffc2a08207040a15d40db84b3254115d67f48019091a158a2b4c57316e5157e98f91ac8abb04ec2e1455988a246fa2abc4970ac115562138f590192117c06b88648aa7064c5a144d98e520e3426c45298e260072287c49509260034a1e450b82ce4cb2270c5df084e3d643dd845e89b31c4c37f801c89af0d041e78c1c89a30c7c0d144cf813a07c2256c7490c2512ae30192a08923107483742658c7e1324132447588ea1d1c23a84818e822ad223bc431053e102c5cb43c7878e3c6425f8f28878f132c2628f1487433da44378bfc86f70bd41bbcfcf071d0dd67338e6b097a39a21b8c40f191648421b7c36f077e0f04530436f92260ef448e436193f6274c9ce894686bf016c25d866721f221ea0c4c039273e06221aec32716590d663358553078d0d5e2818f9a864b18342f685ef13890c3e0d8931503de03ec07f8fe8814b1d1c052430b8c0e139c2f290a706160fe41f882331ee6117a185c2011ed6170a180c31f20590bd62e4943085d3102c5e942d78ae615bc71642cf8032061c0c680c927b109fe7ad853e84e7109c10d426b867a3eea12fd0e1062d09761f98fa284b7172c30642579c5a15bc717423f847e095c477815d123d095e0aa815912e508fe4ad891102ae298a116c69b26e104de09b803100ba42045a89070842f0bbc029825683f70d8490c82408397085410b83e9038f169c119415183aa078471141398aa200ac12e413588122f4a06ac0d50bca181c08287a68183464c10a40af8e8e32b2052c5ef16b502160c9934e80fb449c03dc521167901d62278bcc80d314d409d40678b961d1c562404d9b622e1c6af404ba15e124499d40499fd23fd2016c29b006a0a52013c62f15b9007e02880a50d19007600e8e7f003e3a4c263802d19f6007473f801f1d2618c4013876d0eea412441885750099009e0168cfb004e007c749801d1cfe012c28e84a9095636bc02487f90eb637cc0e881d9038e3862025c01d1cfe00b467d801f00fa3a4a021cbb1046500b600f8e93003a39fc0168e510f82009c26b8e8b005a4714728402d804e007c749802d0cba010a016c04b003a39fc00f8e930c621a1c00e8e7f003e3a4c318882b1fa211fc2a588292092009c26b8e8b0ca200b48af8ea51be638640f3830f02863f0c720404b803a39fc01780668087135c745402780ea009c67d88291ef60214745807b0086398c025851d0a3609cc034404390621dd40428e8b003a010c73f4085803a39fc0138cfb003e2124749407d90923a2a03dce71003a39fc0138cfb003e3a4c03a88310b6e3a2c3ba851d1b5e0124413404d8d1201347454043804e33ec0118042809b007c749865909c1012e0268150804f007c749804b1d1619740138e51003a39fc13782791c8239c403d855523fa317a03dce1900b2007c749801d185e39fa025c04b1cc6009c728801f1d2609bc720807b1aba48c4270407b803a) (ReplayFast.packedGroup 6 0x7cc0f890e10d620a2c7324029895204ec27385ff0eee142401440db9d4e1214740854d01b618843498e95098e2afa06dc0db1abe1aac28e8db10a36047408d84e91cca33f4314828f006a1952111c2230d624fe2111c4a5044628a443c93f90fea408a0f5c0db090a14420e9c6ab01b6074c288852103d500a674e8d5f005214746d84029823a046c7328cfd0a3614041478ea31d023a5401484c70cf9088e25285ed14521cb20e9c1d3207107ae274848f0c51074e1f483f5048e0b8a066c047043e13ac2e5808d0ada064c0dc81ad03661bcc75382f50ff63a341118853019a357c0e981ea84471bcc75380db1abe14bc0f5c19305ea1f9473981eb03d233f46fa811b0aa2088c4d847fb89524bd45324777840a4d52242c037008207c21c5c5ff1f01087e27589c909520234023856d090a19342a4838a834319342a385bd0b7616a425485870972087c39993391f561c449a8866f0a4a042c04b81a08e6703a4228939a890b12a42b681ad07173a340e9c4b903a2027c67e804f0942202c3bb808122c6006c0c78df48343336c00d81d10bfe15b4242923900821ccc0e984a1100e202c1c58777034202040a08cd483a7380475a81d31a551cce7188e2120ae3392275c60b0ea90bd62cc8a8f0f3a26ea046c4eb0a5e011c17a9319011a25ec34193f710924ff2345cb7100ca017c02644eb808e02340c5860b0ea237d411f85990b3e24aa17ac08d0c160b1e1ef836f23e5087627580cd0031023630588a8808f109c023808d0a82178c0c08c1702ee298c10e80c90387214c326408d85ea0234225870b0c16197a06bc71b05423032046c04704fe070c0ba80d70c9a16a441b808d2651035e06b82f5008e31b47ad88d50326224c3ce88be8387035c2e588bf118e237c34588b4808f0bd43fd82010e3618042a085e30b86060406b84270ada13bc0c1816f08be09cc1d482cf008e12cc0e1836f07be507c73492a1218a12e42508f730292017c0358733101636841638ced1c8e1efc4258e5495eb114432f4a5980ca3fd213fc60b04fd1fee06b86ac8a4717bc9f944858b0614fc2a487fa8387070c300852281af0bd4300842701ae178c0c08a59182e30540bb90c314c6121410e80c910a6438c95090ad095e20da52cc2f501ae182c0c188a98eaa0ea681b83a906df29641b78a7a8f5b243c2cd8a46821302944dd40d785ea182c3aa903701ae31b45a285cb0712042435893f5015e20cc244c92313750e1618f899e8213035c0ba82f51eb6109c1c2860b0a7e146c1ed8108870b182c3aa860111521cec1f983db07090e264d785ef0c1a20647b48af31465035e17a860b0eaa40dc9fb848901ae4ff40528b4515e9035e17a860b0eaa40dc9fb848914b211440748b290e063fcc41e90690d622bd4216883300ce1b8c351865304a2035c1c44489a7ee0bd43058755206e12249fe85ef0b9618345a288210fea2bda244c2f50c161d5422880e916521c0c7ad883d0752194c06b84888d630c7c529448984a24e6c29f85210f5a05fc04c848900890426084882f013e434432186b094b30dbc52c43a9a06e0ea257cc7551d4d296648b83c314b12bde22e831f144a30a44874af5944a0f044874add94c21ba455440d78192035c85382368713109c17182df07120a8c82e828b185642c230ac431103220845ac87f50c292b165bb827294c7298c60a4837884e05d40b48836954316a49054a9591be1ba445a4a63a55e430a52ec541288d126e30e866f0936138a356c9fb11bd1aae35686ab0c5113ae275801893f7166c44049f58862274e21d94508f5b06fc0dd87ac8a4b429c2a48525288d2726305853e878f0f1c7c744eba0fa13aa48fc5ab01612466150832710e3109c9154865a6a2511a180c40906010e8e20483a290a706dc48f48498bfe17b4305943527f6183440c86bb01d62e442dc9372908b4fe42548844906f2ddc10e46839276166c57242f595de1a0c17a8853106e172c9518848906f3d6c21388370b8a171c2e4827308be0324567854110ca3faa41bc42710e2209c2ff821f172220da429c2f50d06214c0c193f690a7109c42988718a82178c0b7818108be0b3c432c4b30bfe511c863858090a73d6c41389192792206217ac8650b961a0c17a88091093087c41b85ff0bde2e445fc85a90a9212cc43848458bfe087ca2385b9261e20de40c832485eb3d6c2138219285a0bd4883936b01d6064c21e93f90952511c5a39350904f109c2d4854904e6117c06b818c8e4b018c9d1463590de2dcc5de8725284a1b4c31a8b5910a50bd63cf8f6910c6206417a8aa117962972341c683138a1a0c41b882703064ff2413c9af1eb610c44dc882711fe41544d346838d06272441b8849108a4c641ef860b0e9e39cc48983c114b121264e49319106e182c1a783df069e1d3c3798e731d4e0f0c42449c993921a0e213816f0302429c34149c9906e4fda4b9c40f17a5246617a8aa10b36246241bc42704323d6c41b89af138a26e44dd85c92862206c41088630fea10c42078bcb0e4618544d386e3077604224adcbef0c19251e0db92a6925b12cc2c349238dd2269a48fc1ad003124463a089c491df06b40b381f2919f12a427147fb8ff6138a45cd07d080d21ee00c87fb25f521c600c80c904e521964048f8d02d24b742d480c90032216e0db869e909f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115e7ec84010ce20a6a200c29b09420a4a1f0c29b0526191c82343d1823e368a1a6c1c5177e46ca166c2970dd609a213fcdad1cc2047c67c420b8cae15920c0c285210d02660c080050c16082c20f873f06660f74166854108c20f5c1e8852f0c9a43148b48149069a09fc1018349228e091c04c82970d222c1c3a5434d87ae0f441ee8333083e2f5486586f9038a224414284571526421a0e2d0cb16e20712166c541027614fc2f0885d0802024c8b393a9108e158a105c00508c20f5c1e883dd0666107c166820b069a14749a5827f2832161c2d485b10b7216ec2de80f90a5e2c14152903d0936387c3488249052d0d3610582cd0302001430184610466182c29785210a2e05c430182030e3632642f38d9a841700145ea82cd07ba0f5c0c0818b06661cfc20f852f12f6082c04c84dd050a421c41a897b27fa25543b58a44841722449fe80b30bde1dac306881910363da43cb8525041e082c1f08413044a075448643498bfe08cc0dd90a6859b00141ee81d2859336ac08f8cf684cf4a7c72282671cb109fe9a5864c8303001419983dd07a20f5c230827f0402107c305874b0e36180416685410bc606040b782e108be086c167808f06921c5c8a38407160e0b243488296859b182c3a5871b000a0ccc1ee83d107ae118413f8201083e1bcc41382e10c9a43140a49147080e2c1c3488249052e026426e90970caa0b3410a42e18c023fec7ec93ac83a7503c0e942518e822b22127c40701f21c5c2c241c5a73e07120e6c1cd199e078467642438c3a476a117c41f088608bc0dd834d117108ee2de80f8843f081480241eba4ee0b7a0e9c60b126906867ec908f0b0d019684a80651259058e2a0882681f316ec36f840681c300645bb80b081b719342e0944681470cf40aa91b0808f1d1c55840298e8e1202002cab10e8e0014462802902c613ac0148541000a172c02389ad139217bc30681eb0c9a20640c98f690f3a2bcc0518fdb1435011e301800509d600a42e585411fba4c644e484a90b021bec8de821f156900a600280e10052036c30580471fba42242758c071f263f6c002897b064a20647b489af0146064c4228ab481b70014463800501b6038629793f881b713ac4e4804712f60014014860b27ee06841c440a3a6d6127a002c4eb0146001406d852f0145036e6048c0710ba5012051c60b008e00a4002867d09d6272407c82e7054212a4746856d097230246038f9303a620143c080a31006401c7ed8fdd0bfe4e1c0708541254243140c986fb01b503e6193867c81c30a8407085ff1812108c1a785e701f20944357869d0f1608b207cc2af1c860b6c12186a11d0103861a782af0036093c11d8e428147108c16e82e121be093c0708db10146015407c478b8eee438233ec67d0c1642243d980050bfe1e2a3fdc17d26c51e2e2c4868b8a5e501233ec7b3000a00a415784eb283e1ab44fd84b909060914740888f1c85141e215842d1145036e25280db11290d262a0858100da438a002c507000a058e3058755027f3024603885c800b182c02385070f663f7484480290eaa301c7c9860b0eaa272425c85cb0a82152c1a7856d0952193474681d310061e2c09f81d102fa37d433e8004827f1a2c86581c51fea005c09f8df501c2357c0128163069202e44db47b3808e088a2d9c60b1689141e2d985070e1b173433ec349138116ce7ee85b326325134283840d0cfa1ac422d467d8a0e2b8420681908b67182c03e456b8ce2161a283c0470a0e142629785008a0f011c284850710323da42b5897b132621244a0456b8c162d14292c95715e62502284c9c9095212e43058029069e0abc2b685090ea64c64746824503a6390c4019007047608f4121801b0c56405474041a18952080c21181b3188206842d485bb06822cec61385248a0f011c283856b0a5e25ea2b5c56b0a5e141a2b5c0470ad618342f789408ad7011c30685ed132614260238ff30445141e023850192ee16644c444e9863e3d9225ec5cd069112962f694068943191c349449f8f3a29f2247caa5017225b21d4c81b10421fd42d9421f8bda18344e987b2805315b4014854b0a8213ac10f81d1075212e4254864d03723a3487f81d2875b121c27143a9843e17fc09d858913910e2e01b917085eb3ecc2b3422391ce2ac456b898f09a2294a10fc5410c160ea46048c07058e21744e481eb89523a3425c838d218a19341d6856b1ca5074e2509075093e015472986631b6247ac751408d8c1604ec603885d0a7d00a6023860b011a00a40f584eb03a614bc0d9838b0341074e9c388930bde074c30641eb805250120e9c81b0f2e237c445937b116904d69ce888881b717bc306879d1032232c45b40cd819a036c25e8c6081b73a0c2658cf0819b39d473b84c519dd00a610f852f043e13ac379804701b63a9c56e80291d1a03342ff85830a92161c0468135031e0bd404581f0826b1bcc75385470b9612140f58e810d5612ec2a687070e1a0c942078a7f094a18544d840db819a17fc01485830a8e16f42dd85a90b0e087c09a85250a5e036a09ac5ff224e4a3c59d8faa81b702348b080cd0bfe00a42c185470b0e1bec023821f0b96074c383822327f21ac49fc859914da04d45724029843e13ac37980cd09ce02342ff8047095212c4259813b27f2036c17a87770a0e00a217ac18f043a) (ReplayFast.packedGroup 6 0x1a6e49b86178b3e12a22f4c5ef152e1df453845898e820122254c537158d123621d93e0850b02ec05c894c80932b5c142804905eb02ec099c5c90b1101261428049000a04cc0334285850a012400289ce850b019c024828525e2001450842e19216166c5034285800a0a14099c7d10bd217bc35688930c2e04ca142c005113d04ce44f8b7d111503f62548084809314dc0338049165e17240e9848d0c022abc81b80fd0a361a6a024c067165e012207ec0fd0b3e23fc3ce891681fb26d43ce8a848093182c3a5860103a6019c14280490e62150456040498a821d2c22285e705c21d2c22286010e7a1c1c38185e7067231ec5f880fd0202147409992a100921e0414b90c105e91e0641193dd0acd1de68188908850b0a14487448d965e24f40e985ed0c1a206424687599366167c47e471da13e411a042c86f1ed217fc987936b16e616e4042471790361e5c849470b96ea223405f88a081c341f4070453b8e7e14ea36cc0110db104de09b90d28a1705cc285461b8e8e20ca27fc71b09fd01fe2e68c5080af015c03f405980b2186a1a5d3ef069505be213816e8df308049df42db85b64b5a051c4130145122e101848a8dd70f6c4174491887e124226cc56d09b11b2638e8c588d87011c57546ab800a2b9a1aec2a106b9024e08c80928d2b0f5c379450d8bfe143232ec41b1745194e2ff940a85f7102c17d43e588160f92328c42f16d501fe334807e8c3719ac58c4191883606421b3c7f306cd173e26386508b8310b4218842f1345168e216842f133d11b62168431115d0b261e0846c80cf011c52985cb1562019c16485ed0c1a20644e083a106990b2657785cb0592168c2f7860d10323da449b8b410c161d5481b8a968b47019c4e044a7885a129a252c7f508e10b2630586d1094a172c16444a580ce26ba176c24521f90b262f7860d10323da448e903514f5019e023806705da0b244564067956210b4176800505922e6446b806685db2ac40828b3b05da172c9f1890f14aa288c2f68b2718510bb60828b3b15624f8c17685cb09490bb69f1810516762ac42e582ec894b2bbc2f6860d0d2a2a5a176c40f085a182c3a88939122a17b47cc84a5069a183417682f3103220845c687f50f1e0e4422c45898fa240c435385a30fcd13c618d890889d7166c4c4439b853e0e6a253c31b0d4e019a238c42d06364d4a236c40d26f1105e207865c82ff180c329817f019e0314319931f046105fe301865302fe18dc98f863306450e6e20b81fd067a173a0bfc42502fe08521a6c5cb12e50b2600282c906960d32164c00505920d3619d84eb008e39921a5ca31063a27ba191cf7107ea247c3d342ab89e20aaa164cb9927d90a960908cec81333f6404c9446843b206c431821c84db19c42c04267831637c210ed2a50ef1060638b88b881333f64a114005800a239a046c333083e069a002c00501324a0c04641718b322b1a093c0cd158d03be3cd902e811b023404c80ef000a4ebc29784e70bfe107c199817107ba11b41fb83f9055a049c1284171800a0264077852f09ce17fc20f833308e20fdc1fc82ad03a5049e2cc8ae0811b001404c924701de14bc04c808d03a503be0028099043a11cc1ee826d083e11c421f844301de4b8c093934b0302306c0b84127800a026410e847307ae0f74136841f08e210fc2218429077603bc9718267122207fc49b8a71131e294c54b812708260cf457981950735099e0028099043a11cc20f8471087e110c1fa80ef10e206041ee84b909524d44949821b23660a941a5826706460b246d291f11b390d2e25483d707ba0d342e08c1b10510c8e133811f059233a48f88cf0854b023c7fa80da8303001404c821d08e609b407792e3054a0602136c0050132491c002821d0132107c2388443087e0abc22984731cca03bc75183231b624d2c4e48c1b04d90c8e179811f19fa0a4413c8e951ca619641918be2859b2b6c96d8992854b167c12842858b3e28e2124c5890b0d08be03c8ac6838b19ac25340ef8a42087404c800508e600141ee80ee83031d047ea40ef8c16087404c8005083e11cc29f80ef0cda0a1c34882db0d9e0a9483640ef800a026407793af0eb103be28d80ef050a2dc40028099083e20ac10e938d08e6024c3f98181059a00ec12482db21ea3eac11781c50b0d0b6e222861a830300c40c04285800a087404c84731122107c142908d05b505c633c884c81df03bc10e80930eb20d2c3f9884d02e219e62cd8ae08697001410e809923ae03bc04987590fe614549df826d8b9619e2077c21d01324e5400240ed81de03b43b2412795ae294c093898e843b0ccc00241718a2a4efa089c3dd053503e615093a90542205c13186c30696087204cc005013203e420f8fbc81f303e40b840938006024c351914e81f3001404c844106520a8420f871b27222cc48a686c90d9a044c38187071f721e4c592826d26621a8c3558003080e03e47fb864d13911b7e7f481f88d431c6c5cd469d8372120233ec76b11fd19e69fe876b0f59195e32093848bcf180490645e38c423ec20b7c16f16ed170684782690cf246022d8c24724bd02660028333083e0264235844502e116262a387108a4b17fc906870b258d127e2a084a1093e0282058c2a30161128601b80330ac5127e02f80632541126e2ff8588890317fc906870b173d)) (q (ReplayFast.packedGroup 6 0x1fac4378bb50baa24a217dc07d05f614cc34d88f10baa23b217dc5330b9a103c21684530d360bec22d87ed0f2e23d4a17407d80fa294a189c69b121d01f63a3807d116a14ac03e861b08a642f427487ed10c60c4c535830b1226167c2978a648c3701f422990bd09d21fb43cb89d918ca2572278ca05130e1e3c57142c3940e16644fc41c78cbe1d5431184f080fb239c229860b00fa0b0c361831f08a6182c0e387c28587114c30586c3058614ae35584e7885a0c7c7d044ab8b9a50fa161c31f085a01f41618fa115cd0b0e18f842d0c361b8c207845b0fda1e5c22981b30f560b0c30584ab0eaa1cca255cae513262d7450a42c38366114c305817d0a82452c25582c3224e14ac59e407d80fa114c30586c309ce19d2284c5c72059139e02484e70a5e04ec37c81d280fb114c30587750a1201f44c947c38eaa329a284c50915ce1ed62ca88f68a131d1430584532112080c024885d0a111dd6229860b0f6a1aac36185eb081a173418f87748f6b114c30586c30b9a3d5ca25804904061ae4170478f8b9a1d142188ac28e2f1c5c5b0437191c22d8445d42c3863e10b420784e90fda1e5c3e182c3129e068c50042c3a62e1ed44c142118bda10ac20787470b960dc205fc5d9082202fc161903110c221ac3c78f5504211e9698281770f4915d62f0857485871a9c05f82c32061200e04881ed23c10ee61f583b88f63004400681ce8ecb33d40ef8dec8dc3376c0ec8cce8463010424b4187801a061a0a6d31302d218ca07fd13b0b52169c119823107e603fc31986e102990ebe1f583ae868f0d1c0b592aa8cb7123443942b185621e3a11bc4ef046d037e06f80910ec903ee07d809b191e07ba187c09b07aa0c3a278c203224e114459480e9223e196a197c32f09e10cd604d83348c6f034c3198637035e03823d6c10100311e9631c81ee81bf2ccc5a183f5035206bc06f913a8acb041c2b24335866a1d965a18105035206bc95e813c8c7b0f6c7a24103967e040c0d481af257a159604d832f027913c61ea930085470a8c95d433f8d4e40c463e886885f713c448d42c18bb6159215ec41b10a90a9e21887950f2e0e848c2416d87da0a9c82540f3884a313c0b68903043502f60ff84550d4e0c6c14f840f085a1e7c3d287c310c61d8417d82c1057a2eec19f80f501e602f431e87650f6209022eac5d50f59115621683bd067a321422a447786360ef419e84768fcf144c2be47b39cb6131c72b41618a9e378a0a0c14102c11eb618d842d167107ee31e81fa8f4f10746464455881610b422a479b86664e323c5cfdb14a51e063a0899286970d2c45543cd879a4afa1cfc433073d1df62ca86aa8607111419683031f7d1de602491d48ceb060c498465b8cea196a3acc9e708e2289a38bc71710ed1d5e37f88bc8ea71bfc54b4717901a2e3a34dc04923a518d6a138a7a8bd32cbc5564589965e25b2195cb2f15690bb63f5875726a5012656b802980923f7401440858c1646e2014c02911fe01240428cab00520bb42e485ef0c1a206c43180050ef10bb60148085009232ac2f782ed25860122042c08500522132042c029127200a419580291272182c01485890b9217bc30680851031162649d85891032012440d886308820cc496282a10ef110f6190840b169d0cae2e4856d087a17bc306881910421fd440d88630fbe18d448e42ed8fa2242a014c0290e7e01247ed82ec861b0f5c7df42f58e82284a176c029059f1d0457740fd8d4e265a014c2cf05ea00a400280fd13310b3e16780fd81fa01242e485ef0c1a4e4434d40fd81fa162417640fd81fa2702167c029112503f60148aef01fa2062042c86f1ed2441c97380eb0d760214289937281fb03f44e44133888e41ba014c60b02661b0c0148716858f087c16740298bde2e3c01485ef0d3500a62c48049026600a42f485ef085e20647b4822701d60c3441087f51036218c3058755206e1df4163831926990c362238201084e0a84069832b061a417a2f4c1330c161d5481b858910322ad4024832f058d0c4e81889d8858f21bc7b48261177101fe20682c700fe4d0c3ca81db11950b1e7a4840d00fe07849a1402982660124163873f1fb600a2163c133058e0c4c2f487178a6e1d62189c2c700920c4c9c8871705d90c4e02493910092111c16381330c1617243a985891032206c4108f6910de1e5c3fa83130682206435a8e9d0f020eec8cc86a714251e0641087f50f021a9ca1289448f0320843fa881b0f2e106c5c2934313dd0c4e1898261065e2ee2163c13300921e043c592c306560b1c40d82eda89e2e3a163c60b058e0bb449f478b8bde1a6c2c4478180920a8462445e98bde172430685ef103217a47b4896d1682258a189c31312de31544af477da062285234dc8191ed240d454b45e99032206c7b48797206a2e144f245898bde2e3a189cc0f170a276a16dcb7d142104ce024844102661cfc3a09285083a2bbc4e08601206e1ce437d85e88267012416d92c30662110408386cd062a0c4c1f692df04f204f4059813314210b6e024860b0e964a0c35a8e9d0d4e2842033c13b201901265298ad700ce012434d858911ce1cfc0028a11188e24dc4e082db27be4c2216dc73f000a1ad405d856d0c160394353859f0a7e4f3c16d8d810d2218ac8ce8d848b131624577470783265152381cb2f1381) (ReplayFast.packedGroup 6 0xa4529856d0c46186ca01858d23f2311c567409d869e084403e89c1028217341a78211005217ac2b68a5301fe074421c8a110b26163455f805127e20f6404e4141869e0844014856d00fa26f41a78211028200a2161c7cf21d105062d3856d0c1605048f742119fba270410885cb2801084607f83db042205f440c8f6908ea20647b480ff07b617bc181875b0586182c3a582db15650c0e40c8f6901fe0f6c2f7821102fa2a5c21a8c7904490b0e2d9841d060508462758211164a16ca0cdc3cf0335084610882c31fba1d6c20d840b0b962a5c30a83248837182c3a582db1561084607f821102ea18f425542c381fe08440ba863d05850bf63cb8b8513710aa61f188c6804b173425e842f004908467ee8211133208444a58211140a17bc2e58d3b08361e5c431923d041908464c7821111ce05a65be8168842313ac07f860b0422169c16185ab15ce0b6c1968c3505521d2a108c67501fe04643288501013e0f6c27582e70c161d2c16d81f705fa084233ac0ff0ca206c457385010c162d14154832d18690aa68a68b070a5e1ad41544651828213aa108c96b1322084454b46238362263230dc5a7141916ae4a684bd13e1169e2c68a068937126c57344eb9fba270226bc59312ee14bc4c044b990be224a18ec6e51331067e0cf8650861b00f495742fd888e06e43d382fc85a7013c1698c2485fb2b9c3058ae927e206c42c684310b9a47bc5618a06842325441088b590fd503fe07f8778827f17bc3e840ff869e064407f873f1fb60b3a07fc0ff069e06443058b250ea903fe0e9813f01fd023e2208b6e80e3098c047807085eb13ac47b42498492160a16dc41d06190a06310861d0e31096e2f5825a84a31c6c3029148832300a406fc595126d02f605e8c70819f0a048f2402995ce03ec06f84f30052033c39f92ed088a0b3a067ca530c6e03ec06f84f300520f643058191019e188c00240cf89e600a41ec8251019e0b6a128c4f30d6a17243b5860b11ae31fa0c8ca5301be172431b876b0bde03ec2798029088a06441288fa5066e0b6e16d898e84a300145ee84f311ae218c8308888832303ec06f84f3005212e496e8f8d0b5601f41ec80cf21b2182c9b991d926da169c0ba8201083a064206fc0df0c6e03ec52982510e7e0bd497684450a660c7217ac2f505fa0c763a08ad885eb00142f791f905fa213c87882f50f3e1e5c98b878084a309440b4c53315ad033e0b4817525ba0314067890310a6021c0f742518c6e094452985cb0ed62362128ca530c6e037c33a85cb0ed61a2a0c8c44509ae3fec36386c11fce18a49b3824d0532027c29f40df8c6e186c07d80df14a504a618e90b281bf19dc0028049087217bc06f884d109e03c417a831d0251037e33b80490c1606442e5876b01bd04a6297812904a1037e06f80488cef012417e85cb0a5e1daca0f42fd800a10e42f7873f11ce284497190f101e20a7c18e82fc8c470cdc67142ed8f7607da0c8c74b027d01463a3840d0bde10b423882ed0fda06447b4879700a23d1a25ccb490d5512ae57285991595074e29781d288eb31e47a340fb808e03ea10ed3ff243d03ee5738a530c6e10e42f784750c462ac44c785cd00fe12a407d84b9027624dc24d8ad716c612ac50883190c1a108c1ed821c81f701fc2f780fb009214dc55c871f1ed23d1c04d8193265503ee07d86758ff604ec24d44a995c21664254463780fa2702311cae70d0e186e29980488bab1bdc460447595ce001423a458b8326053c1dd86b6813b30fc04e814f0e0e07da0cdc17525ba18e435b41418bde0f8a028c22700a2050410640258bde3da45ac8f47044e3ebc4ea819b004a007a295c19f0f3911d6305834b0f85109620f879a87cf2934389801d14ae1bfc512434d8c4a4dda0e3cc5d193101f603e8a7082f30a3c239407d82f21144599807c815b449c3048451223e02b47a68c9880fb05e40e3807d08a2496a03ec07d1561071e0bc834d038e0f648938631223202540fc41c782f20d3403e81c70696449c07583e6838f182c636896d0c1211442128f81038d0f9e4638c9113e10d3649b817923a61a6c38d820310ba19e219acb1520c202cc4084313863a284217dc5951239086e5568593153d06f626c88be836316344c4417980fa05e455841af835e01220bcc60b0e9605e20d7c5e52366162c10d41798886400207fcae70b2a164c07dc52f1241037e29788cc80fb037c50c807d27c601f407d80df01fe29cc0bc895d02ff04143038b3316860fa40d481af12061b64191932c82f329a45b1833513ad053633b8baf1012059c2d5863681f7037c07f869b1225037e06f807d01fe053418980fb149a289426c93e314ad05360a6804881f74c541e781b1037a03ea06fc07d27c6037a079d3eb15cd037e229860b08ea03cc03e817915de037c18c834c82f305e407f869b127505e603e80ff0d3601242f693e5124a245438b892e81ff14cc03e40f388a6182c23a807d01e605e47c692dd019e031407f417980fa05fc079414d829a05e40a681b3012207c20bfd3eb27d214cc0bf8a150bda282c4f1871713f905fe29985cb081e0c6c5e9817f094e260a0bfcb6315b503ce03e84530c160bec0bf842503060f9c29586bb020a4f945a187511b620be47298fd900d64a4c079452b8d3614ac483858d120914ae34d842d08e2))) (q (q (ReplayFast.packedGroup 6 0x2c07593fb039601ec12885330016041c04b82fd0fd902b60d58346804b06e4292401f80a2007c4ca889713d227442f78be1071d007e4d685ef07c61752005c00b13e2007c00580ad004a17bc15440258016069200fc96d00170944005807b0e19002e0568251054e002c00f802506320d2c18a914d04aa1bec130839d117900961288cb5054d007e02888b28017227402888b311d200940058319069622f41ea8114801710bc2f7840d0b9a2fb422d800b02b6054c3f587ed1ed21e5c7a38227003e50ba153c07b015a224a128c07b04a224fc4a5840b0642172c7c24251815a222a107d3fb1f0a0bcc7cc40ad854e083c2f780ad0a660b0c12889e8858717bc37b8aa4854f02b44b64251a82a2e3a107c07b135e02b604e80ad131d072e03d8998834b01ec4d740f59ed221bc2b4936a816b01444ec400b804a10342e6842f0bde11c418d82a70fd62fb41078f6910de056c0a980b51e8e089c396857301ea002c0d2402583fe11dc1d180250fd5067e1de819e822b1fbc1fd8b2c815b17342f7860d081a173440c881b10423da43cb87f51e8e08342c59342813b01ec4e0409788e2267a048c18f040a45e203dc60b012202740e580ad00f62d54318912701ca025a03dc60b039601ec08a40978222042c7f4853f0a3a121c04b83ad008a0a1c0fc421ba02e327208ad127039502b60e584510c121c6c048820300a2178410d90d5022a122c12886c90c6202b4182817b173a101c233856703f22d3401885108437024410186b90122072c30482030c161b24228865f0eaa03a43638f4b0e6508462888fe28397024405e8ae7033715040d9869f2626042c7f481f1012a20b20bfc3770c1902fe38588da817b02f499f8a96817b1364577409da7c602747ee80bd02fe072c0cd93e500fa2cbc05f89dc833714cc04e819a83974f945978a7c82ff02f47ee809d0a6602440cd8211061e279205fc1fd13ea02fc50d40bd82fe0276299809127d61a3405e8fdd00fa072c04e81fd141e2b5410d8a4e839725244be8953165e072c4b440bf853e02fa158c98120622532108d3eb16c60c3c1f3419ba7ca2a220bfc0910d1a4f944b1409d8bd24fac04e8a0c817b02f40bf843716c221cc0cd81fd1fba01f419e84130ec22cbc519829f13e1066e05e80910d1a16220bfc32b017b02f437f8b6110ea1f647ee807d0aa6207205ec42b0a66014405e8adb14ea066c50a40bd81221a344c9409d8b9a17b4108860c812302440bf8c6d061602f404e8ae70bd63f7456782c30c364bc4a0141cb877a105a05ec17f18da02f20bfc09d039605fc46f82b1159e4bc450342b183963f740bf809d11be0ac42f682c393961f4451d42b194122b449788a4883970244028860b1fba01f42c68ae7172a06cc379874f106205cc0e5803b2175057e008817302be072a0bfc30b012102760bf8091813a0ac40488b9515510246048809d11be2b9c4c48a070bd60f8a158cfdd013a024446f8a07131217347ab8a4682bb41fc547409d813a3f749ce807c82830c0c456409d817a2e544b68091017a2e5404e8fdd00fa222c4a1860b0da20b0c622845c817b1634573409d813a02f42e68141172a3f740ae82b10bda13c41f189ea85630ac45554141817a02740a08ae90bda0b141f18a02858b4cfc16284d913bd0b1698b879510de2d8454741419fba01f405e81fd013a024445388e30282226a158ca091eae29220aec09d0122237a05ec989013b171c05e815d056217b404e82c526f50ac62c68ae7172a2ad20aec0bd0b8e02447ee807d26f61e5c40d943100fa4dec3cb87ed02ba103415884e914ad0ac6229846d11922fb2108c431081a07f440c881b104221bc3cb87f517b2083c5af935307220ac205ec0bd0c462e544b640bd8c0e3e047ee807d017a16942f6894f12ca11544ac40bd9fba01f405e840908a6024444489430a1102f6216843112b102469f193e504223f740488b2f27d607f403e8533017a2b7c5458a03148611dc55340bd83fa0b6c05e8aaa85b70b6c19289df143e2d8c543432596c23d741d142119fba01f4048898b27ca258410893eb130908465b088790fea0e8c10842db94122a44568842b03370ef45bd40919fba01f416d937b08261e543cb886f0fda14cc0cd858d00fa02449f4832481234c4421481b326264c6403e83a308b21d641dd85ed25961bec58781f7012218ca192c3a3144211c44f042dba7d616344c642c3877a258a10dc29f086602fa05ecfdd27ca28b453b80bd24dd0846597896683372cbc028858d03363f7459993eb27ca10a455189ed145e0e6c53c419b80fa458452f4141a67e238445d865b06e102f64f5848d14ed02767ee807c80a301441a782110c6d014604e85cb00a1027604e8b3701fd01461a78211005202f452980ff0ada0744508841900a217ac0a0819a80a3086c253805109ad086e4b6821b16fa14f4552419b91162d6c4b640bd81fe02740be83d9017a026c0fc40bd813a0d3c07f82110052294c5aa80bd131e050616188e6817b172c3b5889e813b0d3c07f821100fa00a42f5809d017a25048fc89990fa226e205ec09d069e0844014856d14a603fc16d81410c46186c2c693f102ea318c0cd8acf017a2a3a181c471113d0b6e04e834f042200a42b680ff07b2050431185930b1a05d461f8abe82830d3c07f809d0422) (ReplayFast.packedGroup 6 0x4a649b81290e5e040a094c129121e04a42e58197005219f20cbc129032322040b8c02901f504a652981291382057e2e580290ed504a6014809b11cd040e0148009126d00a630580290d8502d605a825c80530b3c22280290e7e4bb407f4029805229c2080c673076900a601482ce81bf04040b3850b01be004c5bb4101901246fc1f98427042a1f7422f40df8c0e05cc0b3850b214e0c8a04bc5eb0bda24ca047d313106206cc0af40478eae23aa014c60b0d861cfc7ed873f069e011c984898f0052239c529808f152e025c50886ab0e5e037a04bc41303fa4c5c14f93aa811f1cfc02390d5206e4752023c047011e24dc014877c811f00a447389c1008e1aac222873f1fb6294c579808f0ff2263a047c79f0f2e00a4473834f0b9a0e3c9bd859315c22b1c04b8ad6808f270439f8a110f1600a4473873f15e603c421c87a30f8e498c09440298e7e0404023802914e20b3c02383390e7e11147eb927b020605c449b898f0c022a5c3e48739067a0efc3ca86fb0faa30b44e08b8921f6294c0c9839e805300a4198808f005105c639f82cf206e040e5738101859e32ac0238101022a040c49b898f14a629c42e681970e0505061f583b2827b050455a410382064b4402341038ef2040639f927b008d03ee29980d281e710c404e825a81ab0354069c09b0ef1031e08a807d11f502be1a880c6813714dc04d409d8826206c643882081372b1c04e80092586027404d8009088a3f8204dc09b069e164c07d409b9562026c0578a710bde173408040af813a4f8c4e0409d95de002404e860b015e107c70840af813a026c00481030bda173455889c1081a183440c80af06aa2a5a04ecaef0012027419b809b0b9a182c2f68b2f14a61d2c4e08e6507423ffa04ecaef0136027455880d313810276004809d15624f9454b832501e504061d4860c81a7294c2e6840d041d031e21d87c4813700240808337083e263c04d80d3042a1f0409e8167018e1eb20b4c073256505362a481c282032ac44c7800901a6109c10a8167175e1714404809b029a103c0638019020204f418c8f84829b263c004814d1381056e2e5842f0bde07fc20493fb1f0a1834175881b10421d8443187f524220d4c9a141538ba209aa0a0c56d0c6902d623d80b4827f10840d7413583a203fa08ac34f032100a61a78028818f031c151410783a21a6a07cc30901f1031625f8358816b0fec1d340af8e8a1852015c02b03f50276081807c80130024508409789064d74412814f0166025c6518649042101ee3cb886300f5025e65193610a861bc203dc3350579002603d8009012e17bc1f188e6812f05a4004c009012e2d544c7407b8012025c5aa807b013a24fc5be852f136d0276004809716aa01ec09d893f13662df42c9849b136d025e04b8a07013a17bc2e3809700a2256c4ec409d80f6266404bcae102e2171c0048051012e108404e85ef0fa22b5c53885e5278e3f2c2c6845f01962b9c0a7816710f60eec1e9826b152d025e04b85ef015e0f8c4c740af80a212a409a88b4812f01ec02889a5273a2502043c2ed03f1002e07a88608013002400589f0803f2aa423c8a9e8017002403d89af027e002400f8aa48013007c00489ff0016021c2f780090b92025c057860d0812172421785ef103220847b487f51e8e089c9a1845b032603ac44f89e507760c643b59301139d02be2e485ef164e0e8a005c0870012007c00589ff016a02bc08a85c900a2182c3798a070dd21a2475389e50da21d3a057c5c90bde2c9c05a840f07464d0c4f28a0d07761634503809b0f49025e00480b4810f072c004c0870bde05042e480af001210f402880c5164e10bc205934307464d4c1dd88bf063206e46528096818b10f445a40878012050403d84b8810706e47c34009828204fc0058119028202bc2b6807b03a201444d39031094e21b43fa83a3018a021c379809b001226744d48107065d002649185991c2e33e40418773001103160d681b9036e266c4818564810f05dc2a08219227207cc0f883eb018a021c4014141815e007c005807b137210bc0a9814121861b8c2e59345064223620a9c0af003e002c08a814180a2007c30586f314d62b3c3748af8822b05dc60a9139007a03145318853099d02be0ad8153001604540bb842f015d0456005815302ee44e4059815b00f604540a0415b803e2b4c0a9840b003e002c03d80510bd604544dc8a6b033e2a240ad88d916b629020adc0ad02ee44e431c8685120504562d9811482a72b9c00f8153027e1634567415380f626f20a0c33f1341045600f860b0e9e1ad474e86a715ad02be81886a710c230e47b483bb08e9007e5588a11003e045419080ae822b14cc473409780a222d41d188bf2602050200fc05100f614cc005809711260c8420582010c161d547ed833b022a2b9c35c85cb0de63c1400f892310da12944ce411580f614cc04b860b0eaa3f6c44983210b463e8204bc8930b960ba44e2401f80a21224391400b801601ec04b811502a6007c08389ad0bde03ac0ad84390b9a148a0adca2b0dee271a0a9c115012e01ec4f789ad0bde14cc154411592da025e08a809704a217bc00580eb085e089c7b487eb209a0eec3cf87971e92053c0fc840d08b612f4028834b116602549bd83a321c2237405688bc822b01ec04b82510e1a224a04bc2510b9a)) (q (ReplayFast.packedGroup 6 0x45b409b8316807b002c2b68201084e2d4440480d7002a029201dc3210d4e02ec1f290308017002497c8a710016002401d806100fa00f40218b1f0616021201ec73f16fe00f2042c74d06760d2c35a8b7f159a3c0203ec0610086002c004803b163e01f403fc74315dd01f62a5834f0de61ba403dc74d06760d2c78240618016002494a8b1f0ada00ec094403d8e862b9201dcb1f252a0d3c0e8912708a241a406f833b06960c2c29a91bf0b6e006c0b9913321a600ec01e806115c2159c7d9829680c30d3c2a586e90de634547618ef71dda19ac25f82d28087037c00540299796219c3e986e906c610543c48365063208e460c88bc8017270403d80290b8215b42f988e700163fbc98280b30086295c1f389cf0e860c8442f85f114821bec030400b80fa295c523874300162f2a03ec97915dd00a64e088e700f610bc2f98029082a01f40bb8fef260a21449f780b30e7e116c3f587f11ed21e1c1128169025501f6014834f0de62b843748ae10a6a14c45638ad70f5e11e473e4029800a26fc03d8029000a17cc229841514a21b0c5ad4061a60a08640bb80ad01b206d40f88061077101ee0048ab116aa2b8429a80518b1e2b1a024c00514a1010e078831f1a0d00a600288e480132bac002c07d1fba002400280ff016a010c0818029000a03fc0218009016a468c54b404380fa00a40028051054203fc3eb842300fe182c3a88c07181204ca004c07f138600a4002805101fe01f43eb860b013601fc3a88c0718123e4c07a85cb001212f44744009800a03fc05a802900a201f43eb807f018d001653881710052001400485cd012e17b4024804315ce074c2f0854102b5010e2e680290ada24c486785e100f6096a004c0430f6a0352002c005010a01f2002c07f0052182c3a780050212002460380af013a00a407982fa809300a4083804923c60dec49340af822a02760578ae6801302d42f58029021217340698ab108620272002c07f01f600249fb86ad0d0624c43c7800505c1002607d807d00fe00a400480b5000a16348f693f115d212f4192815d137503ee02182f5036202d206ac13501f6035209ac107009223ca04bc07f127a14bc0218107012d04a609e852881f7167c07d411580fe165449d41098086263a07ac04302bd035647b8043808616540838ae7040200a435c8678808724dc06a80f5008602d408485cb086200a43a9943a8213010c218807d005200242e5937d0fbd040e26c89aa808701f40148009008602144d640f581aa01f401480090086040a06ac5cb01a602d42f580290c1a03d440c40d380fe2bba063c52b14f90216014800900fe021205ac0290012026c355407d94a602d403e8107040600a4094867900f902be014811480fb24dc0148009016a01f4063933f02321aac26c8a9680fb01f405a8b2f110201f405a8b2f018e00a4004933f037a1aaa03ec0af018e17b405a807d0b96069455840af81a60644014809b018e02d403e9387118e17b4445860d03fa102421d8819103620843cb87f526ba116c057845881a702d406980d515ce10842218109162e504a069c0b50212034c063807d0bda172c0d2891c81a702d40698109110103565ca813e81a700a406a40c781a602d40638107040600a4094c6b923a5034e063859b032d031e09a80c7016a00a43978008818f00a404d80090d5604a427380290136031a04bc1ab005201fc069804911f224a4441809702fd06ae03f85cd0b92260a0d2c029085a0c020cbc07f15c9057e03f8992816b05c405a415b857a34ea09ac07f127504a603f8ab4822b1ae402440b5816a2702081c07f1389031e03f88ea816b239c0af8a52814b4384052407f82b601fa052d14d0d9a02d203fc17100fe01f40638135134e031c09a810300fe029452940c780fe294c081842d00fa04540638893070a00a40048fa10d55045603f81150205029605288b4822b294c08a86ab034a294c08a86ab10323da487488e6822b17bc0148051001224045f2887c820701fc09480290206026c08a8a60820701fc03e81290b96040a03dc81b090601ea084c02901be0022081c0290712231207dc52f12ed01260148049000a002203fc0fb00fe00a42cd81ab02060f0c0e8834f0252182c36883df2429040e1008029020e04a435c8aa880ff01fc30b80fa80ff06ac30080fb02120f0c014859b0b96041c38d800500fe080c43f8a0713121b9446f407f8356001407d81d10252182c08483c30052166c2e58107069e1b441ef8be70206065c4c4802900fe0c720d5d1d301f5042608381290a5e167c54f4103825200a430586d10d720f7c5f340fb820603ec0848f5b0ef103ee01480fb0212040c1a781290052182c355888111ee247425e88ff04b643ec57a881b074a4dfc90a41a58bd6172c0d241098212056e09485b28213040c08480df035600a404d8103000a2b9c0ad84e714a5056e01485eb0b96222c456842d013b02743064109835600a404d8103000a2b9c2c6815b1fde291c08488de82b706ac014809b02b606bc01489a1097a255a0d7c0a51381056e014889302b622b20d5cab1025300a407d8128832f1ae446f4129832e040c0d581290ef211143fc41ab82523d6c0814129926e04a40148009083e0ca42e586ab0356206c0148fad131d06ae2f581a580521832094c129032f041c2cf852f158d) (ReplayFast.packedGroup 6 0xb8c35180ff03a7016473440ff83c603fc673925d19f1072ea1589370396450427241cb870e2cd41ba81e11bd213046f540e98012080c64c80e90af6145c30886a080f7080c03d840683871d340cd41b380122c14134827b04f21a0430e8493019901ee3a680090c0601ec0cdc8010c2501ee00492d5227a0d2400d85350c064ac41198b3326323f74298801f040615b40a489f300fe3a8c72986650dba24dc38885e3048619bc249807a829b053470d81d919fd05360ed81e319b101ee03f836906d601ec14583c7029a066c70281df1a61066e2e7862f233a3c520a6ce0703be34e203dc07f06ce0d2c03d8ef10b9e3bf207ac8c7078222fa047c42716d1007e00481b3010a072c04a81f70776070c9899119029e066c00f9295262210a40478c6d0a6205349f586030a3a511c2c382490b5219bc93e80cd0e7e2a0c4bb88d301ea175c2e98ab683974c4c0d986030395070e98883f3262606cc0e140fb8a9e03ea00fc1b326264c441f9801f038707c497781c28223350c25d851d1a89007e8b081b300124a5498981110342042c0478531029a4fac5ca81d10ada3fa40e9853503aa429c00d8039118e2a94247801f1ace330482b851d1aed075698981b30c061d720e9d3130366180c01981cb8eba429a0e1c095214d053663681b3090a06cc989810b214e15240a6944709624c64587912b161e44342f18498837b208c8e041b19ffa125401b81f4835f10340d740f5881a08343cb87ed074603d20d7cc3109d106ae38d807f0275069673781e319ed067e16b8f0c832f1b840ef81d519ad06465d2941c82ff14e44734177814a239a0bac5fb095905c62a08549031905b6a2e84c909863b920b4d3c109861334779415f835a05ac977412b82563d44104415d9a8e07846ba415b8a6240ca0a9ccf51ab2046c6d4413f865a294a09ec70b016e260a09aca130d4e2b6207ec0fd136d04ce4a586a712fd04be2988008825b184c0044129963e002208ace6d19ea07746f641099ef63de2083c24d0689040e26f905280030e5436988390e02000442c87bf20f503fe6678cf5078a33ba07dc4c71026203a002c005149503d60028a6f1fba14c450b84d114d103ce2f18fb680eb1cfc361807500fd03060068015018209ca06fc35d0a424e9206cc01d09ca08fc6ef8de71bd225541af8de0814f029c096939881ab0a849d88f9e81a7177c7c680248097004c277804a818f14c47fe40c59caa0a946a940bb87d24802059c119015f00a401e83db0dd605d4573834325ba20240648b7710a6022c0f7405999da38dc0108e4705260a6433580591cce02bc6d080b309864162057cbe717d2136c05785170a3e2bc405ac1cd03f224da059c11b244a354a02cc66b097e016427b8bde80b302cc6d0866b09a612fc31f804f00421db43d487f707560204073824108fe02ec15781591aa601646f240b3897e18fc0278021016611fc23e84f3016a1db43d483ab010245ac0738241023207446a982af02b250dc6f28039231502d625f91c2816719ac27b4059807212fc09787bb09e638345ef80c500b21fda057ce371cda48946a98ced0986481c84c40a5800a14e45754025807a2b9c00485f70bbe184c0128c6d0e9900ee3798a9511a6227c46f88d908f21a9c78d4025801214c401e8ae70012009404285f70bbe184c3a680a500521a7447380610de601cc39f87af0d6a2ac4207803b085e116c3f88787015e397472b812b1cc2153427a8ace815f177c01e8ae705160cec13a809511de113c0b686cd04bd00ee4dc89ab1332269c1de803a814b177c2a09305094213fc531409d889e1b34870931a804b00f45738009010a027405285f70bbe184c39f80290e9a0094298851d0f5e139405740a5801214c4004803d15ce17dc2ef86130e7e00a4059874d010a027417f8083014a02bc13d828d062a0d2c72b84c919d502ce0048085007a2b9c04e87af0bee177c309873f005208043a6869d015e033428d851311ce1b6c030833b0f6502be3f28a9f11a627e401d8aba814b00f4573808320d608040fb81f9036e40340b9885309de14b439a90470d9a191c19d8ffb052501860308ab0813b05dc8619305182a0c349e381f10ebe032c429409b8a0a48fa038c0a9049d00a6014803d15ce00244a38b50804f39547228e0b1cb61ecc0138e60805300245a88809002a00a487080290542002401e8ae70bee177c309873f16a2109c038813b007a2b9c0db801504021d347ba809b049d01c60db84af00e100a600485df007a2b9c2fb861316a21d34014809b0bee177c309874d0e7e3d640598b51036e4a6434f87310b724c1c075938b077602743588768813b109c2ef845f029e298421382191552054c53d409b836e1202014c009007a2b9c2fb85df0c261d34213821908be053c39f8b51036e4a6434f869d0e6216e4983938b0776026c28388b30052237a04dc8b11186054c45b403d807a025e97c8008807b00f453840858a6a002201ec009007a1cfc95a407f80fe2ac201ec03d001601f62108fbc807b002c01e8ab11fba270420a85f3033e2a5a030c321142100f6004803d0bbe010e3a69296807b0024005856d007a05dc0568219260a21441f583ed008500f655888e700124a5401e89c115c2284421786e90ba20c849a24043888e09841ea8f770e0a0ec47a281f901b2)))) (q (q (q (ReplayFast.packedGroup 6 0x34440ee81cb1a16489465f86450ee2344c3318fb70d26345c339856f1a0a426402d90e4847f4e840c7423791de2b9a11ac2f9148d08ae01b822a84670be4024422b892e128c30e818883af39bc67b81d71c29067e12b8571033d076667681d91c19089e2ef822a8017177c0058226845700f4113d27d15cd089627182108447033400e4219954249f20d7c0e5035d08461088e83039639da07dcd411aae03ec6aa42159d0207d474a421183aa07d473a420f8ae63522106c5db10ad082677381cb1de507fe0ea8ee483fb132456341fb89962b1a0fac4c7158d07be2cb8ac683c7131456341dd89862b1a0eac4c1158d073625f8ac6839712ec56341c3899a2b1a040c3270101030621380c0804b314c012409d801e0272021c0530085002e173800a834b046406941038c8a040a07cc041025e125a073c05300861ee442182f90cca1af2040c44f01f1013e2ef913300663e2a011c02319ee130c2648e87222a39ea011ccf7158e135426d868f034a3a1c73d804f18ae008c74f80810ede1db47e890071ef64124333801d0daa42e4727827704e2397c71f8bb704ca18fc5ef80e71d2e152c12084f3055e0d3c17b41878c8a08c20b6c015030d05a6563816d05fe05a206cc1c301b2365c1c98dc481b30e5406c41c39b2636e20e0cdfd1d363b0477d8ee90cd246520dfc59d158d06ee5388b2113dd066e2fb819a836713f415641af8d6a221407e8d5880f31ad408c81351ab20a1403c8a008297231c1e188b4828f051c0a5811183e204420b0c1611cad02c62dc8549016200620cbc077104648b427c82ac8313018c2898149096d011e02388e282bb2f440ae8d61056a36020aec2b3056e3aca07ac0f51101055e23c8ac6804b3f2401241518a82454a0a2d411070d04f66349389190504460cb8936821748b4a244105892e51b424a40e98bbe44cc22f927f00ba08d206cc3991b29028e3cc80a2819b2bbc9488a96817f18847cb408994e201ee3748ae080f30abc09e80be808b03fc2ab40438cca45da00dc0090036011494984510886010a022c0450012006c1158105088611341f48531288e16a422f92970e7e088a022c009003614d411580450892114401980410b0e2b1c07980cc808b011400486030a5a13bc2af4045803608ac8538549288d006e00d83490036180c11b852c806b05446ee81db1bed006e004801b0c0608cc89e80e90a6a2ccc085801f0a6200d402280790e9a2f0203cc0090c0608cc89e80e90a6a2ccc7ee8531003e01fc06c40458252107420f818b047e1ad407280451a8201ec044404581ca235c4438d46806b4c640068fdd028a09a4004801b227a14d4599810b003e14c449b80350252107420f818b008a208c17f8037039a119414b404581ca1ad40c5893702ae1a4c32380450522044201ac00d1fba00243018233227a03a429a8b33003e14c403c8fc524fe44cc01a40798012180c119913d01d214d4085853102ba01fc03c415d8012180c119913d01d21d3203cc7cb05fe01e467e41458012006c3018233227a03a429a8b331fba042c00f8145035e0624298861d092624dc121874d0252107420f8467031603940d981118222086c0ae818502aa05644c4411181ca086c08841b38316255455e41af8a6a14c430e84930b52177c3088581048619bc01a841d083e062c0ab823f1bea37b43908df082af03940dd4145a7fe042e00d83f10012080c0a48517227903fe2b080411edd01ee1428886803701ec00d40d9926e2af44688145153625c451a85d902ae06ba03dd251001203a489e407989861334794401b801214e492885311fba44f408580ff003600d603f82228037080c0048079080644f428b814924a20d2400d85310a72042c07f8fdd0a6a06fc0e083fb003e15b403d80d903663f1401b8035038608fc3798deb1be237bc6f386590b9d070e1eb8380836706cc34a86f327fe09a47b641b38366062c1eb936e836724dc0e683d7047e37ac6f88de90c5e467206cc93703660bfc0e1827b050e0f5c34a818b01e603620e1c1cd031608749b7407b801214c41018079080644f428b81490a6a01ec0d982ff09c906ce148828f08d501ee0048531040601e42019251227a145c29c810b01fe0d2429a81bf003e24dc0d9927f0386423430887ff00f5070e01b81bb84362f1a0d9cfdd037e070400f8937001203344118041039a06cc14b833308d2447c96a861f092505262ed87fe828b25d454e84d1146d01ee2ce8ae080f301e4004853502761cfc2d6814480f300242988603166644f4119810b01fe01ec03c8009227a180c98c82030a2e05242e1925b04750526308908a80f300242988b33227a180c119810b01fe01ec101840700f21844237819b07ae052203cc0090a622ccc89e86030466042c07f807b00f2002489e8603046606ec10184070a2e170c2a393d0831300240a2c6030c2501e60048531166644f43018233021603fc0728535003e24dc237846b0e7e0c6409f8ad711ce05140758079050a04943c2879710c60ac497e81e11aa505164738ad725e227da07fc5df09c2412a03dc009227a180c11980e900f6070a000c669000101ee10180090c0608cc89e851701d201ec1a4853525622ccc98c8fdd080e007c29881490af627cc2e185db0496072c07f9357070d03fe49b814f031205148a082930676) (ReplayFast.packedGroup 6 0x47c67a4197836607140cb800504f6190428d81d105e60bbc76841d1832e147413d828d0a360c4405288ac836706cc34881fd032e07140d9800504f60a443238ce719d22edc3d48f7b0086146c67b41c5832e14741488cc50d2207f40d9c1970a3a001432281b307a206cc0cb800504f6191c32286411cf238e472482b5266a146c73d41b3852219146774197836619140cb8e7483671914148819719de1a440ee41af9b92148478f41ad9d6a2edc79641978d2207f41488cf10d22072a0c0c69705e2199435f417b80b60712002c647051a0a44348800482bf08cc473415d83fa3322093c73f0c221572091cbeb03fa01e208ec447174a4bac850410d839a3a32085cd351e5a073478e4109821234940e58d1e821307f40ee8f1081ff0754678407980f233ca07dc3cb083a0d049938fb704ee312a079cd5503ea355a068c5df001103167788ef9039a346205ec0b71a0d02ee77b8ef50e423be2059c1dd02b902ae0ee81cb1a1501f610481f503fd01e60fa8cee80ef33c40e58cee80cb3e9420e83f328720e040be821c80af34f40fa8d3e809301246bf81cb1af101260ea81f51aed00fe10981f2805b002418c80bd00ae0f742398749015600b400e80cd0bee00fc03287e9053a0a5430e867f012a027c8cd804880cb00fc00483dd01560c6405e8057005a00742398749019a2f5c03b80bb0166019403e826f213e01e2059c3dd17ae01dc05d8531247202cc08988cf1fb2049a059c09f0a3a084203ec3190012015c1ee8bd7017a02ac01684730e920074066803f00ee02ec0328095013e09bc24c82110632146c03c406582263f64a3a8224807f002418c805707ba11cc3a480bd015600b400e80cd00ca191c01f406582320f742398749005a251c9a4853100fa0a4c61d909f00e6019403ccbf114a501962398749023203ac032926b240601e40d7821b024501f62fb83dd08e61d2414993cd0a62027c338866d0486161c89b852d03263f140329281070e480c5c18222807f002418c805707ba11cc3a480bd015600b400e80cd128e17dc5eb84530232074403b8271051207dc0fc81ad007e006429884ef029214d41f0840108ae1894121852d06da02cc0758087069e4be460580c500f20f240d7821b00461f6c09181091a9d00b61ee84730e9200b429a80f2805b0f7423987490e26251c84785e30df62f5c39f811924820a6c016809f00fa126410888410cf607cc38885310c4e1b7435780b325f23e946058c8f07ea06bc072807918224b82059c3dd0232094c059823f240501f603e8b6704a502ae18c800907ba2f5c23987490156007438985e326ae1b549c785f7215a176c2a093390cde05f4a108563032e0a52055c31900120f745eb84730e92015c08c86fb019a02ac06883f1083a02ec37940d187ba15b45eb81d108d60fcc1fc80bb0de64ffc97c87e9048a2c047a2810b0a62039410d80fa8177176c340900d0b4102ae4a383dd017602ac10385bd040a15d404940bb8c860f744a380ab0bb61a042d082d1201902ae37993ff043a09a404f8f4506fe0a4a03ecf530e2617dc2ed92d50a8201f42df87f30a76454a03ecf530e26150496a8fef0bb617dc2e1807d07e60fd4230815f015606cc27d80ba8157107c8a9920305ba02ac5b880d080fb3d4c38985410bee176c2e185e3083e3e9423590ad1ede03fc2b081e902d613e49508181095e011202bc11d0012110418c83dd08d60fc41f784730e921e4c08c807d00ae05ec2ed85f7128e15042e18fe91f52043203ec009023a110418c83dd08d60fc41f784730e921e4c03e8fa5017a04640f981f90326022c04a8213069a2d34985938f003a088c5c180cd01ca17dc0d942238e7e25344ec8a15133219743b342139ede50cc160411d8012110418c83dd0f2601f47d281190de6047410982350446354c6a085511fd9084e10980b7131d084e3c98285063211cc39f8240823b0c642208fa50de611ac1f884730f2601f408c821301120472120c53106c104760048d5b023a0484308860f1b5a33e404a8517012108d66ad82238a6203920e3c51520a106a601e8ae6817b0024111811906323f741a5801f15ce02f487d81a9252a41a489390a7012a091c14b85fd08a24a3429a8521038e1a4a119c6b11561088e7ee872f01ef0c4c52940578e26088a024c49904210016124867101ee14741199027174a511400685190a26146c1888057198e344c6828cdd05f200140248b0b1612176c2e18ae70a8607bc2b989371a2e306438a4005998e344c68282f9062250a411a8d0b00a2055c00285311479015e0fe851b0ce251145d2851d243e1a4c88a8eed0c5636f47758ee91d7e389434b82f901ce015c39480bf1ddd08ce124851d01ee19c471a85130a36092c0fe82410a3607f413d851d062219c490f91150ac236f477582331d7d0906010851b0a3a19c490f827b0d26445477683111d7e18ac6de8eeb1dd2199417c80430d2e291c3db900722361b9c120424b8bfe093412590bf1a1509366898cc716162c240a4827b062208cc682424b84963344126824f1a2a153413d82359a2608d4663424f8c860de47db86f50dae1612126cd13198e09ec0f483111a0a0be452381bf121d092e6898cc70a9e09ec11ac311046a341207bc0f7049339640ee81cb1a16191412485031621092672c81dd1c6a)) (q (ReplayFast.packedGroup 6 0x1c0a286430c821914323800501b20004004853101de03d456b84f502621ea47bd805b023e0ad4290883f03fe052c1ad80211d19047e75a8d65039a047a098c1ad176e07346da8d65023f04dc68140f58c8e191471a8dc1018a04dc32b817f1ae1016e00386470d22373c6da81cd176e33343d4827d209236ec02d907b029a3762077c14501b2001c32286431e46191c758835b1de200140048a710a722c7403088e68043001432086430d2e198c0048a7103761afc29c8b1d1731000628e851b000209f45d280ef1a463bc47588dcb1e42047c01082f3050503be00485310ac204c2000c293062203bc8d5856d02a600047548ec71db20d6c15a89cd164229c2000c15d0002199402180f504b221041ca8dd880033c0c79f8ebb1bae000410b8f4107262104719415d8f6e1ee4803884302ae2edc0c08eba82af38d4a2f8f0482a73b347788dcb1e4206043f08042828b036400380050c8e19143218691051e09dc0a28d231e463b34758802124361ea47bd9049222e3c940a68f150a3a146c42080f51e41053630e8621221644140bd41458c8a05140e2414b9e5e073469b41458c86191c322851d0a3607f466681d11a1103d633280432262366206cc007000a39cc34881ab000e001432386450c82190c30e80090a6214e403f8fdb01b22fdc7878f091d5a03d4147827d1dbe3b241a582af1642195c04481370312370ca398f0a81b3002429c88e7000a1a440a2893701b20a3c1178cec81b3036432180050295051606c8643000a05140a5c7211dc10516004800700fe1a440028647051e09dc0e980e78bf2146ca2d873681b3001c004807f1fb614e40af4023870e0222003c0d900121d2432186410e521a4439f813b000a191c322862b0c2214c429c8023051e09f40a6814b126e039c00381451cf2072c74241458a72054c7448e3b06b6057c18a814514e1054e0e58e391c9239f415a835b047a2eac0af40e79cba395c72281cb1cb23f7c28d80e71cbd001e302851d0a36144c8d58063062a001c1a5857d04961cf20a6c28f0a721d240a5893711ce022c2988e671caa04c42b38fe902d60274119414b837e07bc573856115c1008e34880050c8a008c10440f59e1207f468d4023801214e430880d90e921a4439f813b000a1914320861d00462fdc084851b012607dc49b81db19c208bc07a814b0bce0642049d00d2889008e00485390c2203643a486050d221cfc09d80050c8a18740a68023012607dc03b851b1082511439e83f72019024e49b80f502960d0493c40238d2219043228647000a0364004814d0c221cfc03b85310c0a1ca409d851d0a36144c049802302ae039c0a9409384ee2e9412580930afa1cf20abcda303fa33120a9c23519d10536298853911ae1d240a681fd00c201dc394851d0a36008c6758cc504ee039c674414d8e9214e439480611cae09dc19d86cd004601dc72480e70a3a368a098cad702ae2b8206cc74b0e9a190c2fc864101b22fdc348873f0276001432386450c3e187431085310a72054c940926b084200e41288fa90262038c9b68127015205340ae846b034e11045fa85e304d214b474d8293235606242b6803b01ee38d47608edf00023bfa0aecbf70e7e04ec14784630212101c8139255010605c20a6c74d02a649ac29c85310c82191c002842104a24db49408039026204a406c8bf70d221cfc09d86450c860d3ca1c8f6104260e0c59292f9051e09dc09f85e31fee1c7449b815d1d36075c0a68e9905f21b4c31d8eca82a714e4298874d01b2191c320815308c6092c12a41538a7214c43a680d9000a191c32286410d22095c128846b01ca0a3c084851d02a6239a12bc74d01b2107c32085310a720956072821b1ab10946199928a849f0d6c730424d9bfe38d2109d05d092105fe27a82bb13fd03ee1998bc881b30364004817f0d221cfc09d80050c8a0824147827d001214c40498ad70c3a399c0ab84f501f6084c7238da103960bbc734851b03120c44522421380121874127819681f7147409b81cb1ae5036632386450c861a44126828f01b203ec673835b042503ee109835b03fa38e206cc24d014a09dc1478691000a191c322864314e250e43a6925b027e03ec2f18a71083a0e0c1c388e7001214c4128901901ca4db45818a9725f203f47fb80f101b1094656b8a7111ce0024935828504a2055c56685612382094e57381ef126d09466b38d7d0d4a3302126c0050c8e190c12686910c861914323800500121cfc09d861d0a622b5c29c861111ce024c128840104a60d6c71c815700ee518457042538366147413f42518c8a191c00485310a72239c049825106b638e4004853115ae1a4439f813b0c8e18740ab81cb049e38ea128c6910c86191473e80090a6214e4473809315ae1cfc09d86430c3a055c0e58e89049f0624570424d94e250e47b0874c84970fa494442499dd2072c77a42418c82190c7958bcf039a34ca0ffc1ff1a7108fe6758e59039a395a11ac1fd1c91088e77b81cb1dd901de03b81fd03ba39d210ecdbf1b920a3c0fe8cca842739f40fe8cf8841333b40fe8e6682bb05746e341ff9e46073479841d19a3a34dc69c8d231a06010c0178b80838b07140ee81fd1e29071669581cb1a4506ce0d98d210396349a0d9c1dd03fa3c4a0cbcedb03963b72002c641052200140e281b3032e) (ReplayFast.packedGroup 6 0x4649408055126e089c029803908c207a40d485df044e183c39f928102ce4be4014926b084208042988535209604ec038403980aa24dc08c80730352177c1138053005a183c39f926b250200e40148fa916aa4be4210820103ee214c01e80a90a6a04ec093900d0476118c0b440558a6a08ba029c1a907a64472026c919259900f67e591cf103e032c0a19097003206dc0d44035a65e2c5200fc0090372007c056854127064b54a2c85db0d3e1cfc289813b0afa081c00c8fe909423e7200fc00903720f540419249012a007c026873f0c2204ec01a91e71f8e3d7c0a0818f007a44d201ac1b907aa00240418095003e013439f813b0c2214c401a81b104ea0ed401e8210809b499c2398275075d007e34e801e807b144c2be912d0ef5007e00480a501a606e400f803d0df6239c4e08ab115de18b44c7403d8e9a086201ac3d5000200bc0808692805f00047db40239fe21c9a010c53900462ea40108937005e0a440cb81e103b600d47e28e250396389a01acdfb039637e2010c021006205cc89940218a7200a42ef85f90c261ad4011873f0276008400d8034804314e401e81a9052208dc00c88532716018c0104035805206a42ef85f9040213bc15585c30002151c314867101a64d44210815a804714e401a81a90046128c01b8a62804714e401a80290bbe17e4309873f027606a4100807d00c612c4011851b0a264034019816703da170c2be80190a8e013413781a9182a00a497c86b5055618a43798654809b0a541cb83b5047222fc4f282bf151100d629c85df0bf2080449b81bf03de2b9c24f84a300fa018c8a080a124fe023c99283f1201a144c35a80350afa09e456681c080534be4014402f80c646ac49b914101d2028493f829104fa4c9401a83eb07d2432c2bf83b080474a0429c80d2804314e40d4886500370004823400b883a0f5c92d8245287220d4128400789f201048579428800b07740ea81cb19d6396c5d48e56800319043238005000e00043d086410046006c01080070c86191c0028001014a002429886450d2211cca2b828f027e002c49b8115256a062c0b6802f0ac2346c7849027039a3c2a017c0e5005d002e004800b01ca39b4017c02f1e9e358c1ad8a74805f29c421d8a11053e10441ad83530436307c3f140238036001c3218647000a000405280090a6219143488473051e0ccc09f88d728ae0614017893700161c84011851d038900be1178ce706b633b200dc007000a0004239802f0042001c3218001014a002429886450d22187c30e862106320a3c199813f065a235c09a86cf087601340ff8a1100a60154094801b01ca04cc38780b71b1e1cac6c5405581d6235c07e90d90bea49ac05e813280a72eb407e80f11b9a014c6e4404d8002190c05280090a6200bc19988d7027e0c6432286910a3a2eb407e80f1043900be01080070c86001400086410d22187c30e8473051e09dc09f832d04823b4c367851d1e720be46e94021800e00140008691279e00840178179048100be0108001000e4b5c2908643000a02940048bad0d764f3c29886450d2211cc1478333027e015446b80f101f900860038001279e001405286450c821a44010802f02f2042a017d2d70a420024298878d004711cc147833301ca013446b4021800e000496b8521279e3f6c3218641000a191c3228691001214e40108e6908e60a3c13b80588043515c3908021116a0d6c75981cb1d5d00860048bad14a6270453880f106b636ca000c007000a1a4406c8001001201fc010802f051e008c390805a804717e432386430045016e3218645036501566e681af00a70734665402f8002001c3208643001214e403f8fdb000a1914348861d005e057c2008fdb00aa115c0294055a06e2e94029c0ab017500be00080070c86002429c88e700fe3f6c2fc80d9000a191c322869104fa014c1c6844b206e410402d8ae7235614840af8e3514e20d6c1268ec31dda3bdc6df8fc5005e442c9cd8e290f7a27040ce80ec80a700840038001001201fc7ed853901b200140af86471c6a01cc32180090a7214c44738a9700a60e1c58e814f14222ac415c82bb078204ac49b80d30265014e1278a708043190c32086450c8e001400380d900021a44004807f00420a3c029851b1fb614e402a405b870e3f141e640558c8a19040af824880a7002403f8fdb0a7217e488190410e6e50e41258c5d069615840448efe804317e432386430042008e28d9103208250e4073836e8043191432081088003036434880070c8e1914320864300023c7479e8eb9005e486c3d48f7b0042375428e852102163cb479d828f04fa3c049048ed480433c740108f010046042c796827d1daa19ac5f140238a363cec0218ed504fa07f469a4021851e09dc0858ed50a36010c79d400181b2001c00286470c8a19043218691028a000407780210046055c77c80c50f52015413e8f7b20923b1c83d814d1e0d008e077800701b2190432186910c8a191c00281450002008c0868cfc80470084077800701b2002429c86410c861a443228647000a0514000827d1ca6390c0298bb717661ea47988f7b042e41ec1c683931e6638c462e8fc50ac2008a010c0ef000e036400485310d22190c32086450c8e00140a2800101ea2b5c27a81310f523dec41f805b0a42008413e81371ad606046c640218d22))) (q (q (ReplayFast.packedGroup 6 0x326203cc07d013201e203ec1c300f101a605486a3000601a49a8807d042102b6040805922a501f6040805922a60d5a034c069015201f41db8ba5052d01f602c8081014a1cfc09d86a30006024c2898119093a01a40548653260e15dc7cd874d143a120439e81a107d20fd414b85b100021c92034c6a30006029402c882305b2091c03e8513023201a498380b080d302a41db8ba5009a01a40af407d904602a4112807d04de0c440af404d809a3b9c0fe8d0e813b33cc0ef809924ea37aa04cc1fd1ced025e0e180fe812306fc08f407f817a02dc24f4075a852040c02081f880cf019c147807680cf1874146828f01f207e2012c0bb016e04b200ec28d0169005e000809f012a04bc0788495114a079c06a873f01b1002610382e48003005c000809f042209d4145809f012a029428d80fd003a0ccc09f851d00ce08040688115012e009447784211f520022033c027025e039410d8056804f04bc072821b004e019c17c81f51acd019e0fa8d7a804f361c17c8d68803b027c28d82750516007c05280d3003a079c28e812f00ea0c9c013807f03ea39ac7268e9100ce384a03fce0f1cce392473d806787264512013cda303ea369a010cab111ce2b5c0d1898e803b07cc2bf8026802f0004052801d0a3603f400b802100ce15fc28e81f304f201a40af8bf102c2291a033c017004203f401383db0de625545704027813e146c04a81f310a6081c2bc80bd0a260464659807f0429008604f83dd08e62f5c0f9873f0102019a00bc0fd002e16a42dc85bb0a8e15dc013812f03da027c28d801f0962008406d86ef1f7a4ed2010c0bd03da027c00f8095014a239c016802101222c940058fa50fd21ad41fa84ed020d009e05e801701fa16a409685770a92009a03ac0e5043603ca013c0a501a6025404581e7013e146c00f812f0a3a1d3400c809d216e0684057401783ce07b407e809f0116146c00f8095017a029428980170032323c102811908e61bcc10a80750132057c0134017813e007c0f380bd0b0a1a640568513025e14740f680fd0a3602540528017040e0464239821500fe01d439d8099015f0fd4057935881fb027c04580bd01aa1504082873f03ce3fa409d90e3040e19ec07e40af815e44240c7401d8002027c10840018002027c34986711cea027c00086930ce200bc06e812903ce09f4148801f003a37a47258e69072a153c54741358ce202a206dc37d0de5036606c80db0a8202f442d864d1fd204ec0258044826710bc0b285d70f2a2bbc5ac8a96824f02f40934131817a02a4017826c82571034a0d4129815200bc2b54127816e054208fc989159e2d5c46f403d8f62073c24a81470215002601e8008804300840044119824e002208ac227001104361158008821708340044105a3920022080c175001100fe01f800881a7034c004404f809e002207ec189001103d60cd800881e304140044045808a0022077c1490011031e063800881db069400440e98f5e0022073c13700110386533800881bb1a0400440db8ac2002206ccf6f0011035e935800881ab4b5400440cba52e0022064d133001103165768008817b17dc00440bb8bf2002205bc5db001102ae3a480088103184400440598c1e002202ac5dd001101360e181f51a1500e600485bb0b5a16d420285bf0c2614d40934029801201541318261123200e49548029084e0a842aa820106de0f7c0408059015602dc2dc85bb080e0c1c0708549009902de0048055084e020413085550072098c05580b70e2617dc95480290bbe02ec51f858281770024040805504c21c4c01c80ab255200a41ef836f123215fc00492a900521c940ec40b780124aa401483df06de109c2ef8a3f001201342fb858480b30024954802900aa098c48c842705420fcc1ff82c700b101360268ae68103002421385df08be00240408201084e035c22785fb0e360154131832704c20a8410f92d916ee035437e40818012080421380d70bf60154130808101ba4b6437e40ad8012177c10087e680d3146c635405580124aa4014893700d2037c01c836f07be239c02a8cec815700249548029126d01a600480df00724aa4014836f00124aa4014891900d2017c29a80a080d300240348919255200a406d817100b101a60048919255200a4392800901be4aa4014803907be002448c92a90052037c19380690a6a5192034c00925522b9c2aa80290392067c2fc85df0402287418882810d8a1b2c0e340598012109c956404d8e260724066883b1c5d00e63bf8009088249ac06487932502109c1508555015600e4056805904f2098c0268feb043e1a542448b2280b300242aa80ad135600243c692830aaa4a04935873f17863ee47ad852700d21c4c9548ae7005229642208329015a27140558039019224dc1508591033226ec991805880d3002495480290bbe08042fb816300d2170a056c009015600e43c99283255200a41dd873f08820ca4940814f126e1e3415080b717863d9c07580ad0442296a056c0ad153102de004926b01921e4c2209281084e0a8413c804d15fe087a056c195067a07943b187908157002495488e6815300043494083887e3d8c8f34071a04e00348da405b801e0034018861880b31864018816f01c5014e0e18ef2807b17dc2348463024e007c04d823b0152214c00c81f700c60a3c108403980e6) (ReplayFast.packedGroup 6 0x5600a80a5001206a4002800f15ce003400c8211174a0ccc09f801b004e015a00dc333043500660018009006e128c24b861d017e0edc9a8810b03ce2a0200ac003000a003428d828f042200dc24b832d213d003e19980e4801b001400180c50202146c14780b700aa027c2518210800b0294473812f000a002400180a507ba11cc57380ab03524e8407280a7083e1e4c86b91e70e2600b440a8a811fb20e5c54b4005800a00241ee8473010a0004901800f001a479c1f583ed1aa203dc08e804900361982007c009014a06a410d400d81560024389802d019a35ba002c003006e002405283dd08e62b9c0558bd7035200e43e684dd1046125c0868631017e001407d80e4800b2ea401b84dd092e193c25188230f9a029416f821b0056017c0f3803f052a098407b80048007003c00680bb00060f4c8f38f5f1f8e07e40fb8bd707e201040a181b50032030c0c74003800604bc00780090e2631740808085016e124a001c03b001a00240708003010a029400a8029005a011a001c12f001e003401e81f10072021400180451ff900f601e851d21ad00f602181e900da003c0978009010a00f2021c00f001207e40fb8041028601b431881ce801f003401d8009044a012c02c8081010a144c28e8123174a010c00790d703ee051c420806d0106073a025c085001a11cc021c03b014a00341e9806f0099003604280bb025e002401d800d008604b423481f903ee511430e823100f1010e004812f007602dc2878078801b0024097803b044a010c05b80810926031c24a81f903e200341e9803d18ba2ca40668028808704bc01d8225104600e405d812d08d207e40fb82311ffa012c7f4806b053100ee031804307a600ec041867300a500ee01d8064808700ec0218065810a019c054404380760f740978085014a010c037823e80c70214017403b89aa04d2004c009010a018c00f80a5026204a4054857900ce0f7401d8065051204bc0b4806f805a239a01dc009010a0f7409885bd0b5204a4017801b007204bc286803b01ce021a01dc009010a04c403183dd00ea04bc91a81290af202a403393ff003e0294901806f044600b401d406f80120214098806307ba04bc91a81290af202a4033920301ae007c0528a95043600b46a840638a8204c2004c00900de005c24e80bd016e018c2a0919b14ba079c105406f810a00240378017093a0842037c12f09ba128a004c3dd03f204bc00480851ffa01e2004c1f7036e00e405e80b70a82002436f4063810a018a010ca97156210ac0104069812e33cc0ee8e8280c704bc1ed8f83012a3e0c0be81f300be02dc065800100c61d3402c873f0276042c2a085430a8a006403485670dda20f415587090ab22052034c5bd0b72156c0de406382fa10741ec8f8303e6017c04a810b0c6215042a281cf019e3d7a029c0850151008e2ec8022805700ac2b7820e8057352c2b88d82800b001472c401d9986070c6c44007805633d40038e8503c63a3a003c02b0212191400380f90eca24da003c0bb005633d40299225014a001c41181870192007405982df113e0a144ff4007805633d40299225014a2fdc02a84f90152003c03385bb000e07e414380b305be227c0908e5c80a748946ac4043830e02d2003c007030d00ae015813519ea07ec747402b825e00ac0218ca10d523202021c06300562fdc05285130a3a01a4029804301de026c7fe82ff1b0a380c6e88f370236154446f404397ee014c411851d0a362e942878071008a010a034c02b026a3c5a021ceb71ba23cd47678f371c06010c7be87fc80c700ac5fb8d1f1a5a2c6c322812f0926125c05b800d27b6409a015cbf70386347c58d802b1a6604bc029c6b30176144c2ad402b96362fdc0158e9b0a322104670812f1046340428980330a1e42bc5738cd303de04e2019c12f0a2621040778ffd022100ae369812f16362fdc4118d010066152c0158cd3008b02ec28990ae8067208c6808ffd19a615440154029805234a40ea8d2e805307740e18f26802b00540ee8052802b34340ea8d0e802702f405b8541001f0464096400387ba2f5a000c029002a004c12180a924e21ad4351851d0a360ccc046901d00063f640008063052e0a6c088836d08c20b2a000c0150026029428980590d6a0ccc121851d0a3640740468fd9015649c4388808100521274054800f0e7e04ec25b93810eee2b1404889370002044a014c0150026090c35a86a30e7e04ec04080930666000a00ac2430152022a009d235001e0844052803301a6147428d804500260054006806d00c601bc25a811100fa060c35a802901824f14034407d81a23e2c0c680e305aa402a022c03304021cfc09d80d100b2144c2e1804501a21ad42a28ac4808b00cc05280d3126e003c022807d0139011639290710022013a019c0a50066011449b873f01231a8c04840338116011449b80a5001e02bc0568105024600cc39240af8a8202660f78ae68117003c1084045801e0844022800f00f10116007849d0002022c12184b6801f208c3258373015e0114052800e808b11a423381eb0d69003e1c592750222192c8b88f9b00b21ad412192710e9a1abc8a8804522e20034007838b24ea04440579445045a02c404c8116816304447ee80df0079011609380450bce080c1fe83ef24e6309c86540afa4ea0e2c05a4099a052)) (q (ReplayFast.packedGroup 4 0x7c000893700222ac40bb84d102ca1e5c3f689c102ee0b240958a53152e037c030401f825e2b5a000c12f15ae02ec042812f025a0004004801100262ac40bb81650f2a1e5c7b487ed0032007c573802102562702010c17706321ac44e0842f07aa04f200cc177014a05943cb87ed00320c64358806113822a5c15081330746287486f8a70803305dc0b287970fda068c095842b13550046052812f00123f740af8011267e0082008c12f15ae021449b80091fba263c0528177045e057c0084013931e00260428177003224dc0048099014a05dc00c80390402004c03f800d0a2600bc0344009814a05dc00c8023010a04bc074802700121c94050805f0b0e00bc1084027810a04bc0748004804702140bb801904a5003600693808013016c004401b81a2023a00cc00301d9005600a80190bb2055400d8acd00f6043c39f80a3084a2a3200dc415069e02240114019931200563748159069e1bcc0018266802302e401a400f8e7e032a006c0b7201a0372004c0110062013a002c079026a01da001c085000604bc0044003800a0a3c0014009801a029400481a900360012006c003014a005428b851d00ba03ac00481a9000a003c05d800d007205dc18c83dd00e601240928037094622643c187850c6242bc7b4879703e6064c4e082290599) (q (ReplayFast.packedGroup 3 0xe0978009093a001c00b84b320e20014251800b01a22b5c00180f2800f001c03c400b801e0002001c003131d001e000812f000a026c1ab8ffd092a1acc56b80070e421a9c00e8a110006006c4c74009825e001410884a300d10016000873f0049000e05c81768003001400080d1016e01540018937002a2b5c4c78a7116fa002c508400582ee000405b85af0b5a034402a8ad715c2263c55884d110be2d5c9ce8a5314221a8c5388fdd1f260062000c12f15ae02140528177025e00040018013017224dc00281ef037e2b9c03f8ae0800b05dc117803915fa32f400281ef247e4894573806900660032000c009131e) (ReplayFast.packedGroup 0 0x115ce0214028800515c1000604280010e7e000c09a802f01e9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30088 : (runProg 6 (evenMask 217) (s30088,get4 s30088 0) p30088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [12] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h16 h44 h56 h60 h80 h84 h103 h104 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4709 u56 56) u60 60) u120 120) u124 124)
  have u81 := (R (R (R (R Z4710 u56 56) u60 60) u120 120) u124 124)
  have u33 := (R (R (R (R Z4711 u56 56) u60 60) u120 120) u124 124)
  have u97 := (R (R (R (R Z4712 u56 56) u60 60) u120 120) u124 124)
  have u62 := (R (R (R (R (R Z5869 u56 56) u60 60) u120 120) u124 124) u126 126)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s30088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5480,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z7264,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R Z165 u20 20),(R (R Z4748 u60 60) u124 124),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1027 84),Z5666,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R Z1737 u33 33),Z6552,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨Z2626,(R (R Z7452 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u103 Z333 103),Z4953,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1181,Z5974,Z1181,Z1181⟩,⟨(R u104 Z1961 104),Z6801,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3023 u60 60),Z7681,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z503,(R (R Z5162 u60 60) u124 124),Z503,Z503⟩,⟨Z1354,Z6148,Z1354,Z1354⟩,⟨(R Z2236 u108 108),Z7004,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3764,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z745 u16 16),Z5526,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1529 93),Z6382,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z7331,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z189,Z4812,Z189,Z189⟩,⟨(R u93 Z1070 93),Z5718,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6656,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2731,(R (R Z7484 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z365,(R (R Z5017 u56 56) u120 120),Z365,Z365⟩,⟨Z1215,Z6018,Z1215,Z1215⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6845,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u62 Z3169 62),Z7765,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨Z534,(R (R Z5232 u60 60) u124 124),Z534,Z534⟩,⟨Z1394,Z6190,Z1394,Z1394⟩,⟨(R (R u44 Z2266 44) u60 60),(R (R Z7071 u16 16) u80 80),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3820,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5556 u60 60) u124 124),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R u93 Z1581 93),Z6432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),(R (R Z7409 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z268,Z4850,Z268,Z268⟩,⟨Z1119,Z5773,Z1119,Z1119⟩,⟨(R u44 Z1826 44),Z6721,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u103 Z2827 103),Z7573,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5070 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1281 93),Z6062,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),(R (R Z6902 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u62 Z3267 62),Z7851,(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z557,(R (R (R (R Z5307 u56 56) u60 60) u120 120) u124 124),Z557,Z557⟩,⟨Z1419,Z6244,Z1419,Z1419⟩,⟨(R u109 Z2326 109),Z7117,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3873,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z967 84),(R (R Z5605 u60 60) u124 124),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1639,Z6484,Z1639,Z1639⟩,⟨(R u49 Z2586 49),(R (R Z7431 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z295,Z4888,Z295,Z295⟩,⟨Z1145,(R (R (R (R Z5847 u56 56) u60 60) u120 120) u124 124),Z1145,Z1145⟩,⟨(R u104 Z1863 104),Z6774,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2942,Z7640,Z2942,Z2942⟩⟩,⟨⟨Z483,Z5131,Z483,Z483⟩,⟨Z1327,Z6106,Z1327,Z1327⟩,⟨(R Z2183 u108 108),Z6950,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3323⟩,⟨⟨(R u44 Z581 44),Z5448,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1468 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2360 109),(R (R Z7189 u16 16) u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z692 u16 16),Z5493,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z6348 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4764 u56 56) u120 120),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u84 Z1031 84),(R (R Z5677 u60 60) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1754,Z6560,Z1754,Z1754⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7458 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z340,(R (R Z4962 u56 56) u120 120),Z340,Z340⟩,⟨Z1193,Z5982,Z1193,Z1193⟩,⟨(R u104 Z1965 104),Z6817,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3043,Z7692,Z3043,Z3043⟩⟩,⟨⟨Z507,(R (R Z5175 u60 60) u124 124),Z507,Z507⟩,⟨Z1358,Z6160,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z7024,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3793,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z750,Z5532,Z750,Z750⟩,⟨Z1553,Z6390,Z1553,Z1553⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7340,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4820,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1796 103),Z6664,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R Z2757 u56 56),Z7500,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z5028,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨Z1229,Z6034,Z1229,Z1229⟩,⟨(R u103 Z2021 103),Z6854,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z3211,Z7786,Z3211,Z3211⟩⟩,⟨⟨Z539,Z5251,Z539,Z539⟩,⟨Z1402,Z6198,Z1402,Z1402⟩,⟨(R u109 Z2314 109),(R (R Z7077 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3825,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z922 84),Z5571,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u93 Z1591 93),Z6440,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2553 113),(R (R Z7413 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z281,Z4858,Z281,Z281⟩,⟨Z1127,(R (R Z5785 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u44 Z1833 44),Z6743,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2831,Z7583,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z446 65),Z5096,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1293 93),Z6078,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),Z6923,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3300⟩,⟨⟨Z561,Z5422,Z561,Z561⟩,⟨(R (R Z1439 u20 20) u60 60),Z6254,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2331 45),Z7134,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u81 81),(R (R Z5621 u56 56) u120 120),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1650,Z6498,Z1650,Z1650⟩,⟨(R u49 Z2590 49),(R (R Z7435 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z299,(R (R Z4900 u56 56) u120 120),Z299,Z299⟩,⟨Z1149,(R (R Z5861 u60 60) u124 124),Z1149,Z1149⟩,⟨(R u109 Z1905 109),(R (R Z6780 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u62 Z2965 62),Z7647,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z488,Z5142,Z488,Z488⟩,⟨Z1336,Z6114,Z1336,Z1336⟩,⟨Z2187,Z6965,Z2187,Z2187⟩,Z3337⟩,⟨⟨Z594,Z5455,Z594,Z594⟩,⟨(R u93 Z1484 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2382,(R (R Z7193 u16 16) u80 80),Z2382,Z2382⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3725,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z696,(R (R (R (R Z5503 u56 56) u60 60) u120 120) u124 124),Z696,Z696⟩,⟨(R u29 Z1505 29),Z6358,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u104 Z2475 104),(R (R Z7298 u16 16) u80 80),(R u104 Z2475 104),(R u104 Z2475 104)⟩⟩,⟨⟨Z178,Z4775,Z178,Z178⟩,⟨(R u84 Z1035 84),Z5692,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1758,Z6580,Z1758,Z1758⟩,⟨(R u84 Z2670 84),(R (R Z7475 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R u103 Z344 103),Z4981,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1197,Z5990,Z1197,Z1197⟩,⟨Z1975,Z6824,Z1975,Z1975⟩,⟨(R Z3047 u124 124),Z7736,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z511,(R (R Z5189 u56 56) u120 120),Z511,Z511⟩,⟨Z1364,(R (R Z6174 u16 16) u80 80),Z1364,Z1364⟩,⟨(R u44 Z2246 44),(R (R Z7053 u16 16) u80 80),(R u44 Z2246 44),(R u44 Z2246 44)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z772 u80 80),(R (R Z5538 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),Z6404,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2525 49),Z7369,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z244,Z4827,Z244,Z244⟩,⟨Z1098,(R (R (R (R Z5747 u56 56) u60 60) u120 120) u124 124),Z1098,Z1098⟩,⟨(R u103 Z1808 103),Z6680,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7530,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z5044 u60 60) u124 124),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1235,(R (R Z6044 u16 16) u80 80),Z1235,Z1235⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6873,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨Z3242,Z7795,Z3242,Z3242⟩⟩,⟨⟨Z544,Z5270,Z544,Z544⟩,⟨Z1408,Z6220,Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R Z7081 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3850,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z927,(R (R Z5578 u60 60) u124 124),Z927,Z927⟩,⟨(R u93 Z1595 93),Z6456,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2557 113),(R (R Z7421 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z285,(R (R Z4864 u56 56) u120 120),Z285,Z285⟩,⟨Z1134,Z5801,Z1134,Z1134⟩,⟨Z1847,Z6752,Z1847,Z1847⟩,⟨Z2893,Z7623,Z2893,Z2893⟩⟩,⟨⟨Z460,Z5104,Z460,Z460⟩,⟨Z1310,Z6086,Z1310,Z1310⟩,⟨(R u44 Z2152 44),(R (R Z6934 u16 16) u80 80),(R u44 Z2152 44),(R u44 Z2152 44)⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z565,Z5432,Z565,Z565⟩,⟨(R u84 Z1444 84),Z6272,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7158,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3550⟩⟩,⟨⟨⟨Z139,Z3881,Z139,Z139⟩,⟨(R u84 Z1019 84),(R (R (R (R Z5647 u56 56) u60 60) u120 120) u124 124),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z1656 u80 80),Z6518,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,Z4912,Z308,Z308⟩,⟨Z1155,Z5954,Z1155,Z1155⟩,⟨(R u109 Z1917 109),(R (R Z6784 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2994 u124 124) u126 126),Z7651,(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z495,Z5148,Z495,Z495⟩,⟨Z1343,Z6122,Z1343,Z1343⟩,⟨(R u44 Z2198 44),Z6981,(R u44 Z2198 44),(R u44 Z2198 44)⟩,Z3353⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5461 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),(R (R Z6316 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),(R (R Z7199 u16 16) u80 80),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3758,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z720 u80 80),(R (R Z5518 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6366,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2496 49),(R (R Z7305 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u84 Z183 84),Z4803,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1039 84),(R (R Z5704 u56 56) u120 120),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R Z1762 u97 97),Z6590,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R Z2705 u61 61),(R (R Z7480 u16 16) u80 80),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z353,Z5003,Z353,Z353⟩,⟨Z1201,Z6008,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2008 103) 104),Z6828,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z3051,Z7758,Z3051,Z3051⟩⟩,⟨⟨Z522,(R (R Z5219 u60 60) u124 124),Z522,Z522⟩,⟨Z1380,Z6182,Z1380,Z1380⟩,⟨(R u44 Z2253 44),Z7067,(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z883,(R (R Z5548 u60 60) u124 124),Z883,Z883⟩,⟨(R u29 Z1567 29),Z6414,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2529 49),(R (R Z7401 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z262,Z4839,Z262,Z262⟩,⟨Z1113,(R (R Z5757 u56 56) u120 120),Z1113,Z1113⟩,⟨Z1818,Z6696,Z1818,Z1818⟩,⟨(R (R Z2786 u120 120) u126 126),Z7560,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u104 Z395 104),(R (R Z5053 u56 56) u120 120),(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u84 Z1244 84),Z6052,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z6882,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨Z3260,Z7843,Z3260,Z3260⟩⟩,⟨⟨Z548,(R (R Z5282 u60 60) u124 124),Z548,Z548⟩,⟨Z1412,(R (R Z6236 u16 16) u80 80),Z1412,Z1412⟩,⟨(R u109 Z2322 109),Z7105,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3857,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5595 u60 60) u124 124),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R Z1629 u16 16),Z6472,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u49 Z2576 49),(R (R Z7425 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z291,(R (R Z4873 u60 60) u124 124),Z291,Z291⟩,⟨Z1140,(R (R Z5813 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1854,Z6765,Z1854,Z1854⟩,⟨(R u113 Z2928 113),Z7631,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z475,Z5114,Z475,Z475⟩,⟨Z1321,Z6094,Z1321,Z1321⟩,⟨Z2171,(R (R Z6941 u16 16) u80 80),Z2171,Z2171⟩,Z3318⟩,⟨⟨(R u44 Z574 44),(R (R Z5440 u60 60) u124 124),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1451,Z6288,Z1451,Z1451⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7172,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3575⟩⟩,⟨⟨⟨Z159,Z3886,Z159,Z159⟩,⟨(R u84 Z1023 84),Z5657,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1723,Z6534,Z1723,Z1723⟩,⟨(R u113 Z2614 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z323 u39 39),Z4920,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1167,Z5962,Z1167,Z1167⟩,⟨(R u104 Z1951 104),(R (R Z6790 u16 16) u80 80),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2998 u124 124) u126 126),Z7659,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z499,Z5156,Z499,Z499⟩,⟨Z1349,Z6132,Z1349,Z1349⟩,⟨Z2230,Z6995,Z2230,Z2230⟩,Z3373⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5470 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7228,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5488,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z6342 u16 16) u80 80),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z7278,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z166 u20 20),Z4750,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1028 84),(R (R Z5668 u56 56) u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1749,Z6554,Z1749,Z1749⟩,⟨Z2628,(R (R Z7455 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z334,Z4957,Z334,Z334⟩,⟨Z1187,Z5976,Z1187,Z1187⟩,⟨(R u104 Z1962 104),Z6805,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3037,Z7684,Z3037,Z3037⟩⟩,⟨⟨Z504,Z5164,Z504,Z504⟩,⟨Z1355,Z6152,Z1355,Z1355⟩,⟨(R Z2237 u108 108),Z7007,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3765,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z746 u16 16),(R (R Z5528 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1531 93),Z6384,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),Z7332,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z4814,Z194,Z194⟩,⟨(R u93 Z1076 93),Z5719,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6658,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2734,(R (R Z7485 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z5018 u60 60) u124 124),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R (R Z1223 u20 20) u56 56),Z6020,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u103 Z2015 103),Z6847,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 (R Z3181 u61 61) 62),Z7767,(R u62 (R Z3181 u61 61) 62),(R u62 (R Z3181 u61 61) 62)⟩⟩,⟨⟨Z535,Z5234,Z535,Z535⟩,⟨Z1395,Z6192,Z1395,Z1395⟩,⟨(R u45 Z2303 45),(R (R Z7072 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z908 u17 17),Z5566,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1582 93),Z6434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2550 113),(R (R Z7410 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z270,Z4852,Z270,Z270⟩,⟨Z1120,(R (R Z5775 u56 56) u120 120),Z1120,Z1120⟩,⟨(R u44 Z1827 44),Z6728,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2828,Z7575,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z434 65),Z5088,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1286 93),Z6064,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),Z6907,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u62 Z3268 62)⟩,⟨⟨Z558,(R (R Z5309 u56 56) u120 120),Z558,Z558⟩,⟨Z1425,Z6246,Z1425,Z1425⟩,⟨(R u109 Z2328 109),Z7123,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3874,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z968 84),Z5610,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1641,Z6488,Z1641,Z1641⟩,⟨(R u49 Z2587 49),(R (R Z7432 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z296,(R (R Z4891 u60 60) u124 124),Z296,Z296⟩,⟨Z1146,(R (R Z5849 u56 56) u120 120),Z1146,Z1146⟩,⟨(R Z1868 u108 108),Z6777,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2946,Z7641,Z2946,Z2946⟩⟩,⟨⟨Z484,(R (R Z5135 u60 60) u124 124),Z484,Z484⟩,⟨Z1330,Z6108,Z1330,Z1330⟩,⟨(R Z2184 u108 108),Z6954,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3324⟩,⟨⟨(R u44 Z585 44),(R (R Z5450 u56 56) u120 120),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1470 29),(R (R Z6302 u16 16) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2362 109),(R (R Z7190 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3651,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z693 u16 16),(R (R Z5495 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1502 29),Z6350,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,(R (R Z7295 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z4765 u60 60) u124 124),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u84 Z1032 84),Z5687,(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1755,Z6562,Z1755,Z1755⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z7459 u16 16) u80 80),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4963 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1194,Z5984,Z1194,Z1194⟩,⟨(R u104 Z1966 104),Z6819,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3044,Z7700,Z3044,Z3044⟩⟩,⟨⟨Z508,Z5177,Z508,Z508⟩,⟨Z1359,Z6164,Z1359,Z1359⟩,⟨Z2241,Z7031,Z2241,Z2241⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3794,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z767,Z5533,Z767,Z767⟩,⟨(R u29 Z1554 29),Z6392,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2522,Z7341,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4822 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1088 93),Z5737,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z1798 103),Z6666,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2770,Z7503,Z2770,Z2770⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z5038 u56 56) u120 120),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨Z1230,Z6036,Z1230,Z1230⟩,⟨(R u103 Z2022 103),Z6855,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3216,Z7788,Z3216,Z3216⟩⟩,⟨⟨Z541,(R (R Z5255 u60 60) u124 124),Z541,Z541⟩,⟨Z1404,Z6200,Z1404,Z1404⟩,⟨(R u109 Z2315 109),(R (R Z7078 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u84 Z923 84),Z5572,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨(R u93 Z1592 93),Z6444,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),(R (R Z7414 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z282,Z4859,Z282,Z282⟩,⟨Z1128,(R (R Z5787 u60 60) u124 124),Z1128,Z1128⟩,⟨Z1834,Z6745,Z1834,Z1834⟩,⟨(R u103 Z2832 103),Z7592,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5098 u56 56) u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1299 93),Z6080,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2136,Z6930,Z2136,Z2136⟩,(R (R (R Z3311 u120 120) u124 124) u126 126)⟩,⟨⟨Z562,Z5424,Z562,Z562⟩,⟨Z1440,Z6258,Z1440,Z1440⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7136,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3878,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1016 84),(R (R Z5622 u60 60) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1653 u80 80),Z6500,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),(R (R Z7438 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z300,(R (R Z4902 u60 60) u124 124),Z300,Z300⟩,⟨Z1151,(R (R (R (R Z5863 u56 56) u60 60) u120 120) u124 124),Z1151,Z1151⟩,⟨(R u109 Z1906 109),(R (R Z6781 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2970 u60 60),Z7648,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z489,(R (R Z5144 u56 56) u120 120),Z489,Z489⟩,⟨Z1337,Z6116,Z1337,Z1337⟩,⟨(R Z2188 u108 108),Z6970,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3339⟩,⟨⟨Z599,Z5457,Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2383 45),(R (R Z7196 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3726,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z714,(R (R Z5505 u56 56) u120 120),Z714,Z714⟩,⟨(R u29 Z1506 29),Z6360,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7301 u16 16) u80 80),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z4781 u60 60) u124 124),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1036 84),(R (R Z5694 u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R Z1759 u97 97),Z6584,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7477 u16 16) u80 80),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4988 u60 60) u124 124),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1198,Z5992,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2004 103) 104),Z6825,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z3048 u124 124),Z7738,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z512,(R (R Z5191 u60 60) u124 124),Z512,Z512⟩,⟨Z1368,(R (R Z6176 u16 16) u80 80),Z1368,Z1368⟩,⟨(R u44 Z2247 44),Z7055,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z773 u80 80),(R (R Z5539 u60 60) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z6408,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2526 49),Z7394,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z247,(R (R Z4834 u56 56) u120 120),Z247,Z247⟩,⟨Z1107,(R (R Z5749 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u103 Z1809 103),Z6690,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2783 u120 120),Z7534,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u104 Z386 104),Z5046,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u84 Z1238 84),Z6046,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u104 (R u103 Z2060 103) 104),Z6875,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨Z3244,Z7796,Z3244,Z3244⟩⟩,⟨⟨Z545,(R (R Z5273 u56 56) u120 120),Z545,Z545⟩,⟨Z1409,Z6222,Z1409,Z1409⟩,⟨(R u109 Z2319 109),Z7090,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3852,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z934 u81 81),(R (R (R (R Z5581 u56 56) u60 60) u120 120) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1606,Z6458,Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R (R Z7422 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z287,(R (R Z4865 u60 60) u124 124),Z287,Z287⟩,⟨Z1135,(R (R Z5804 u60 60) u124 124),Z1135,Z1135⟩,⟨Z1848,Z6759,Z1848,Z1848⟩,⟨(R u49 Z2895 49),Z7624,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z465,Z5109,Z465,Z465⟩,⟨Z1311,Z6088,Z1311,Z1311⟩,⟨Z2153,(R (R Z6935 u16 16) u80 80),Z2153,Z2153⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨Z567,Z5434,Z567,Z567⟩,⟨Z1445,Z6276,Z1445,Z1445⟩,⟨(R u45 Z2336 45),Z7164,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3566⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R u84 Z1020 84),(R (R Z5649 u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z1657 u80 80),Z6520,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),(R (R Z7443 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z314,Z4915,Z314,Z314⟩,⟨Z1158,Z5956,Z1158,Z1158⟩,⟨Z1924,(R (R Z6787 u16 16) u80 80),Z1924,Z1924⟩,⟨(R (R Z2995 u124 124) u126 126),Z7654,(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩,⟨⟨Z496,Z5150,Z496,Z496⟩,⟨Z1345,Z6126,Z1345,Z1345⟩,⟨(R u44 Z2199 44),Z6983,(R u44 Z2199 44),(R u44 Z2199 44)⟩,Z3355⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5464,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z6326 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),(R (R Z7200 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨(R Z721 u80 80),Z5521,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6368,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7309,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u84 Z184 84),Z4806,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1040 84),Z5708,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R Z1763 u97 97),Z6592,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2708 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z354,(R (R Z5008 u56 56) u120 120),Z354,Z354⟩,⟨Z1203,Z6012,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2009 103) 104),Z6834,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7760,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z524,Z5223,Z524,Z524⟩,⟨Z1381,Z6184,Z1381,Z1381⟩,⟨(R u44 Z2255 44),(R (R Z7068 u16 16) u80 80),(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3813,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z904 u17 17) u20 20),Z5552,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R u29 Z1568 29),Z6416,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2530 49),(R (R Z7402 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z263,Z4842,Z263,Z263⟩,⟨Z1114,(R (R Z5758 u60 60) u124 124),Z1114,Z1114⟩,⟨(R u44 Z1820 44),Z6704,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2787,Z7563,Z2787,Z2787⟩⟩,⟨⟨(R u104 Z398 104),(R (R Z5055 u60 60) u124 124),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1251 u120 120),Z6054,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u104 Z2067 104),(R (R Z6886 u16 16) u80 80),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3261,Z7845,Z3261,Z3261⟩⟩,⟨⟨Z551,(R (R Z5295 u60 60) u124 124),Z551,Z551⟩,⟨Z1413,Z6238,Z1413,Z1413⟩,⟨(R u109 Z2323 109),Z7106,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z959 u17 17) u20 20),Z5597,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1630 u16 16),Z6476,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u49 Z2577 49),(R (R Z7428 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z292,Z4875,Z292,Z292⟩,⟨Z1142,(R (R Z5815 u60 60) u124 124),Z1142,Z1142⟩,⟨(R u104 Z1856 104),Z6766,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u113 Z2933 113),Z7633,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z476,Z5117,Z476,Z476⟩,⟨Z1322,Z6096,Z1322,Z1322⟩,⟨Z2179,(R (R Z6943 u16 16) u80 80),Z2179,Z2179⟩,Z3319⟩,⟨⟨(R u44 Z575 44),Z5442,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u84 Z1453 84),(R (R Z6294 u16 16) u80 80),(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u109 Z2356 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3581⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4737,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1024 84),(R (R Z5660 u60 60) u124 124),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R Z1733 u33 33),Z6536,(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u113 Z2615 113),(R (R Z7449 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z328,Z4924,Z328,Z328⟩,⟨Z1169,Z5968,Z1169,Z1169⟩,⟨(R u104 Z1953 104),(R (R Z6791 u16 16) u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2999,Z7673,Z2999,Z2999⟩⟩,⟨⟨Z500,Z5158,Z500,Z500⟩,⟨Z1351,Z6134,Z1351,Z1351⟩,⟨Z2231,Z6997,Z2231,Z2231⟩,Z3375⟩,⟨⟨Z618,Z5474,Z618,Z618⟩,⟨(R u93 Z1493 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z7229,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5490 u56 56) u120 120),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7282,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨(R Z167 u20 20),Z4751,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u84 Z1029 84),(R (R Z5669 u60 60) u124 124),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1752,Z6556,Z1752,Z1752⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7456 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z335 103),Z4959,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1190,Z5978,Z1190,Z1190⟩,⟨(R u104 Z1963 104),Z6806,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3038,Z7686,Z3038,Z3038⟩⟩,⟨⟨Z505,Z5172,Z505,Z505⟩,⟨Z1356,Z6154,Z1356,Z1356⟩,⟨(R Z2238 u108 108),Z7022,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3767,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z747 u16 16),(R (R Z5529 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1532 93),Z6386,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z7333,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1077 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1789 u33 33),Z6660,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u62 Z2742 62),(R (R Z7486 u16 16) u80 80),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R Z376 u40 40),(R (R Z5025 u56 56) u120 120),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R (R Z1224 u20 20) u56 56),Z6024,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u103 Z2016 103),Z6851,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u62 (R Z3182 u61 61) 62),Z7768,(R u62 (R Z3182 u61 61) 62),(R u62 (R Z3182 u61 61) 62)⟩⟩,⟨⟨Z536,(R (R Z5243 u56 56) u120 120),Z536,Z536⟩,⟨Z1396,Z6194,Z1396,Z1396⟩,⟨(R u45 Z2305 45),(R (R Z7073 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3465⟩⟩,⟨⟨⟨Z87,Z3823,Z87,Z87⟩,⟨(R u84 Z920 84),(R (R Z5568 u56 56) u120 120),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1583 93),Z6436,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),(R (R Z7411 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z275,(R (R Z4855 u56 56) u120 120),Z275,Z275⟩,⟨Z1121,(R (R Z5776 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1828,(R (R Z6733 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u103 Z2829 103),Z7576,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u65 Z440 65),Z5091,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1287 93),Z6066,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),Z6908,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3274⟩,⟨⟨Z559,(R (R Z5311 u60 60) u124 124),Z559,Z559⟩,⟨(R (R Z1437 u20 20) u60 60),Z6248,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨Z2329,Z7126,Z2329,Z2329⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3875,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z970 84),(R (R Z5614 u60 60) u124 124),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1643,Z6494,Z1643,Z1643⟩,⟨(R u49 Z2588 49),(R (R Z7433 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z297,(R (R Z4895 u60 60) u124 124),Z297,Z297⟩,⟨Z1147,(R (R Z5851 u60 60) u124 124),Z1147,Z1147⟩,⟨(R u45 Z1879 45),Z6778,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u62 Z2952 62),Z7643,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z485,Z5137,Z485,Z485⟩,⟨Z1333,(R (R Z6110 u16 16) u80 80),Z1333,Z1333⟩,⟨(R Z2185 u108 108),Z6958,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3325⟩,⟨⟨(R Z586 u16 16),(R (R Z5451 u60 60) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1474 29),(R (R Z6304 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2364 109),(R (R Z7191 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3675,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z694 u16 16),(R (R Z5496 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1503 29),Z6352,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R (R Z2459 u16 16) u40 40),(R (R Z7296 u16 16) u80 80),(R (R Z2459 u16 16) u40 40),(R (R Z2459 u16 16) u40 40)⟩⟩,⟨⟨Z176,Z4767,Z176,Z176⟩,⟨(R u84 Z1033 84),(R (R Z5689 u56 56) u120 120),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1756,Z6564,Z1756,Z1756⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R Z7460 u16 16) u80 80),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u103 Z342 103),Z4966,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1195,Z5986,Z1195,Z1195⟩,⟨Z1968,Z6820,Z1968,Z1968⟩,⟨Z3045,Z7703,Z3045,Z3045⟩⟩,⟨⟨Z509,(R (R Z5180 u60 60) u124 124),Z509,Z509⟩,⟨Z1360,Z6165,Z1360,Z1360⟩,⟨(R u44 Z2243 44),Z7033,(R u44 Z2243 44),(R u44 Z2243 44)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z768,Z5535,Z768,Z768⟩,⟨(R u29 Z1555 29),Z6396,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2523 49),Z7344,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4823 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),(R (R Z5740 u60 60) u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1799,Z6668,Z1799,Z1799⟩,⟨Z2779,Z7517,Z2779,Z2779⟩⟩,⟨⟨Z380,(R (R Z5039 u60 60) u124 124),Z380,Z380⟩,⟨(R u84 Z1232 84),Z6038,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u103 Z2029 103),Z6869,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z3234 u61 61),Z7790,(R Z3234 u61 61),(R Z3234 u61 61)⟩⟩,⟨⟨Z542,(R (R Z5264 u56 56) u120 120),Z542,Z542⟩,⟨Z1406,Z6210,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z7079 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3843,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z924 84),(R (R Z5574 u60 60) u124 124),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R u93 Z1593 93),Z6452,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2555 113),(R (R Z7417 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z283,Z4861,Z283,Z283⟩,⟨Z1131,(R (R Z5798 u56 56) u120 120),Z1131,Z1131⟩,⟨(R u44 Z1838 44),Z6747,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u103 Z2833 103),Z7596,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z455,(R (R Z5099 u60 60) u124 124),Z455,Z455⟩,⟨(R Z1304 u81 81),Z6082,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u44 Z2150 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2150 44),(R u44 Z2150 44)⟩,(R (R (R Z3312 u120 120) u124 124) u126 126)⟩,⟨⟨Z563,(R (R Z5427 u56 56) u120 120),Z563,Z563⟩,⟨(R u84 Z1441 84),Z6260,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2333 45),Z7142,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3879,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z1017 84),(R (R Z5635 u60 60) u124 124),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1654,Z6512,Z1654,Z1654⟩,⟨(R u113 Z2602 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z302,Z4906,Z302,Z302⟩,⟨Z1152,(R (R Z5865 u56 56) u120 120),Z1152,Z1152⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6782 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2992,Z7649,Z2992,Z2992⟩⟩,⟨⟨Z491,(R (R Z5145 u60 60) u124 124),Z491,Z491⟩,⟨Z1341,Z6118,Z1341,Z1341⟩,⟨Z2189,Z6973,Z2189,Z2189⟩,Z3351⟩,⟨⟨Z605,Z5458,Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2385 45),(R (R Z7197 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3729,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R (R Z5507 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6362,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2490 49),(R (R Z7303 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u84 Z181 84),Z4783,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1037 84),(R (R Z5695 u60 60) u124 124),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨(R Z1760 u97 97),Z6586,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨Z2681,(R (R Z7478 u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4998 u56 56) u120 120),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1199,Z5994,Z1199,Z1199⟩,⟨(R u104 (R u103 Z2006 103) 104),Z6826,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z3049 u124 124),Z7740,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z518,Z5211,Z518,Z518⟩,⟨Z1369,Z6178,Z1369,Z1369⟩,⟨(R u44 Z2249 44),Z7057,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3808,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z774 u80 80),Z5542,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1565 29),Z6410,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2527 49),(R (R Z7399 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z255,(R (R Z4835 u60 60) u124 124),Z255,Z255⟩,⟨Z1108,(R (R Z5751 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u103 Z1810 103),Z6692,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R Z2784 u120 120) u126 126),Z7538,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z391,(R (R Z5047 u56 56) u120 120),Z391,Z391⟩,⟨(R u84 Z1239 84),Z6048,(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6877,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z3246,Z7833,Z3246,Z3246⟩⟩,⟨⟨Z546,(R (R Z5274 u60 60) u124 124),Z546,Z546⟩,⟨Z1410,Z6224,Z1410,Z1410⟩,⟨(R u109 Z2320 109),Z7094,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,(R (R Z5583 u56 56) u120 120),Z936,Z936⟩,⟨(R Z1627 u16 16),Z6460,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2574,(R (R Z7423 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z288,Z4869,Z288,Z288⟩,⟨Z1137,Z5806,Z1137,Z1137⟩,⟨(R u104 Z1850 104),Z6763,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2921 113),Z7626,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z471,(R (R Z5111 u56 56) u120 120),Z471,Z471⟩,⟨Z1315,Z6090,Z1315,Z1315⟩,⟨Z2156,(R (R Z6936 u16 16) u80 80),Z2156,Z2156⟩,(R (R (R Z3316 u120 120) u124 124) u126 126)⟩,⟨⟨(R u44 Z569 44),Z5436,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u84 Z1447 84),Z6280,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7166,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3572⟩⟩,⟨⟨⟨Z146,Z3883,Z146,Z146⟩,⟨(R u84 Z1021 84),(R (R Z5651 u60 60) u124 124),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R Z1658 u80 80),Z6524,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2612 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z317,(R (R Z4917 u56 56) u120 120),Z317,Z317⟩,⟨Z1160,Z5958,Z1160,Z1160⟩,⟨Z1943,(R (R Z6788 u16 16) u80 80),Z1943,Z1943⟩,⟨(R Z2996 u124 124),Z7655,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z497,(R (R Z5153 u56 56) u120 120),Z497,Z497⟩,⟨Z1347,Z6128,Z1347,Z1347⟩,⟨Z2209,Z6987,Z2209,Z2209⟩,Z3357⟩,⟨⟨(R Z615 u108 108),Z5467,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),(R (R Z7201 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3762,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z722,Z5522,Z722,Z722⟩,⟨(R u93 Z1527 93),Z6378,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z7320,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z185,(R (R Z4809 u56 56) u120 120),Z185,Z185⟩,⟨(R u84 Z1041 84),(R (R Z5713 u56 56) u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1765,Z6594,Z1765,Z1765⟩,⟨(R u113 Z2713 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z356,(R (R Z5009 u60 60) u124 124),Z356,Z356⟩,⟨Z1204,Z6014,Z1204,Z1204⟩,⟨(R u104 (R u103 Z2010 103) 104),Z6838,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7762,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z525,Z5228,Z525,Z525⟩,⟨Z1382,Z6186,Z1382,Z1382⟩,⟨(R u44 Z2257 44),(R (R Z7069 u16 16) u80 80),(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3816,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z905 u17 17) u20 20),Z5553,(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R u29 Z1569 29),Z6426,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2531 49),(R (R Z7406 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z266,(R (R Z4845 u56 56) u120 120),Z266,Z266⟩,⟨Z1117,(R (R Z5770 u56 56) u120 120),Z1117,Z1117⟩,⟨Z1821,(R (R Z6716 u16 16) u80 80),Z1821,Z1821⟩,⟨(R Z2809 u56 56),Z7567,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z400 u80 80),Z5064,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u29 Z1255 29),Z6058,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2069 104),Z6891,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3263,Z7847,Z3263,Z3263⟩⟩,⟨⟨Z555,(R (R Z5300 u60 60) u124 124),Z555,Z555⟩,⟨Z1414,Z6240,Z1414,Z1414⟩,⟨(R u109 Z2324 109),Z7108,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5599,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1631 u16 16),Z6478,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u49 Z2578 49),(R (R Z7429 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z293,(R (R Z4885 u56 56) u120 120),Z293,Z293⟩,⟨Z1143,(R (R Z5840 u60 60) u124 124),Z1143,Z1143⟩,⟨(R u104 Z1857 104),Z6767,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u113 Z2934 113),Z7634,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z478,(R (R Z5124 u60 60) u124 124),Z478,Z478⟩,⟨Z1323,Z6102,Z1323,Z1323⟩,⟨Z2180,(R (R Z6944 u16 16) u80 80),Z2180,Z2180⟩,Z3320⟩,⟨⟨Z579,Z5443,Z579,Z579⟩,⟨(R u84 Z1456 84),(R (R Z6296 u16 16) u80 80),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u109 Z2357 109),Z7176,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3582⟩⟩,⟨⟨⟨Z163,Z4738,Z163,Z163⟩,⟨(R u84 Z1025 84),Z5662,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R Z1735 u33 33),Z6546,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2616 113),(R (R Z7450 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4933 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1172,(R (R Z5970 u16 16) u80 80),Z1172,Z1172⟩,⟨(R u104 Z1954 104),(R (R Z6792 u16 16) u80 80),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3012,Z7677,Z3012,Z3012⟩⟩,⟨⟨Z501,Z5159,Z501,Z501⟩,⟨Z1352,Z6136,Z1352,Z1352⟩,⟨Z2232,Z6999,Z2232,Z2232⟩,Z3378⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5477 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z7233,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5491 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1499 93),(R (R Z6346 u16 16) u80 80),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7291,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z172,Z4758,Z172,Z172⟩,⟨(R u84 Z1030 84),Z5673,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1753,Z6558,Z1753,Z1753⟩,⟨(R (R Z2651 u20 20) u56 56),(R (R Z7457 u16 16) u80 80),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨(R u103 Z336 103),Z4960,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1191,Z5980,Z1191,Z1191⟩,⟨(R u104 Z1964 104),Z6809,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨Z3042,Z7687,Z3042,Z3042⟩⟩,⟨⟨Z506,(R (R Z5174 u56 56) u120 120),Z506,Z506⟩,⟨Z1357,Z6156,Z1357,Z1357⟩,⟨(R Z2239 u108 108),Z7023,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z748 u16 16),Z5531,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1534 93),Z6388,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2515 113),Z7334,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4819,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),Z5732,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6662,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u62 Z2754 62),(R (R Z7487 u16 16) u80 80),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z5026 u60 60) u124 124),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R u84 Z1228 84),Z6030,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u103 Z2019 103),Z6853,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7785,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z537,(R (R Z5244 u60 60) u124 124),Z537,Z537⟩,⟨Z1401,Z6196,Z1401,Z1401⟩,⟨(R u109 Z2313 109),(R (R Z7076 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3467⟩⟩,⟨⟨⟨Z88,Z3824,Z88,Z88⟩,⟨(R u84 Z921 84),(R (R Z5569 u60 60) u124 124),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1590 93),Z6438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),(R (R Z7412 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z276,(R (R Z4856 u60 60) u124 124),Z276,Z276⟩,⟨Z1124,(R (R (R (R Z5783 u56 56) u60 60) u120 120) u124 124),Z1124,Z1124⟩,⟨(R u44 Z1832 44),Z6736,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u103 Z2830 103),Z7577,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u65 Z441 65),Z5093,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1292 93),Z6068,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),Z6912,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u62 Z3280 62)⟩,⟨⟨Z560,Z5420,Z560,Z560⟩,⟨(R (R Z1438 u20 20) u60 60),Z6252,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R u45 Z2330 45),Z7132,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u84 Z972 84),Z5616,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1645,Z6496,Z1645,Z1645⟩,⟨(R u49 Z2589 49),(R (R Z7434 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z298,(R (R (R (R Z4898 u56 56) u60 60) u120 120) u124 124),Z298,Z298⟩,⟨Z1148,(R (R (R (R Z5857 u56 56) u60 60) u120 120) u124 124),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6779 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2956,Z7646,Z2956,Z2956⟩⟩,⟨⟨Z486,Z5141,Z486,Z486⟩,⟨Z1335,(R (R Z6112 u16 16) u80 80),Z1335,Z1335⟩,⟨(R Z2186 u108 108),Z6961,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3328⟩,⟨⟨Z593,Z5453,Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6306 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R Z2381 u126 126),(R (R Z7192 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z695 u16 16),Z5498,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6354,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u104 Z2469 104),(R (R Z7297 u16 16) u80 80),(R u104 Z2469 104),(R u104 Z2469 104)⟩⟩,⟨⟨(R u84 Z177 84),Z4774,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u84 Z1034 84),(R (R Z5690 u60 60) u124 124),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1757,Z6578,Z1757,Z1757⟩,⟨(R u84 Z2664 84),(R (R Z7474 u16 16) u80 80),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z343,(R (R Z4976 u60 60) u124 124),Z343,Z343⟩,⟨Z1196,Z5988,Z1196,Z1196⟩,⟨Z1969,Z6823,Z1969,Z1969⟩,⟨(R Z3046 u124 124),Z7724,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z510,(R (R (R (R Z5187 u56 56) u60 60) u120 120) u124 124),Z510,Z510⟩,⟨Z1362,Z6170,Z1362,Z1362⟩,⟨(R u44 Z2244 44),Z7034,(R u44 Z2244 44),(R u44 Z2244 44)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3797,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z771 u80 80),Z5536,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),Z6402,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2524 49),Z7351,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4825,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1095,(R (R Z5743 u56 56) u120 120),Z1095,Z1095⟩,⟨Z1800,Z6676,Z1800,Z1800⟩,⟨(R (R Z2781 u120 120) u126 126),Z7526,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨Z382,(R (R Z5043 u56 56) u120 120),Z382,Z382⟩,⟨(R u84 Z1233 84),(R (R Z6042 u16 16) u80 80),(R u84 Z1233 84),(R u84 Z1233 84)⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6872,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R Z3235 u61 61),Z7793,(R Z3235 u61 61),(R Z3235 u61 61)⟩⟩,⟨⟨Z543,(R (R Z5265 u60 60) u124 124),Z543,Z543⟩,⟨Z1407,Z6218,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R Z7080 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3847,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z926,Z5576,Z926,Z926⟩,⟨(R u93 Z1594 93),Z6454,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R (R Z7419 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z284,Z4862,Z284,Z284⟩,⟨Z1133,(R (R Z5799 u60 60) u124 124),Z1133,Z1133⟩,⟨(R u104 Z1845 104),(R (R Z6749 u16 16) u80 80),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2835 u120 120),Z7618,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z459,Z5101,Z459,Z459⟩,⟨Z1307,Z6084,Z1307,Z1307⟩,⟨(R u44 Z2151 44),(R (R Z6933 u16 16) u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z564,(R (R Z5428 u60 60) u124 124),Z564,Z564⟩,⟨Z1442,Z6270,Z1442,Z1442⟩,⟨(R u45 Z2334 45),Z7144,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3880,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),(R (R Z5643 u56 56) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R Z1655 u80 80),Z6516,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R (R Z7440 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z305,Z4911,Z305,Z305⟩,⟨Z1154,(R (R (R (R Z5870 u56 56) u60 60) u120 120) u124 124),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6783 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7650,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z492,Z5147,Z492,Z492⟩,⟨Z1342,Z6120,Z1342,Z1342⟩,⟨(R u44 Z2197 44),Z6980,(R u44 Z2197 44),(R u44 Z2197 44)⟩,Z3352⟩,⟨⟨(R Z612 u80 80),(R (R Z5460 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z6314 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2386 45),(R (R Z7198 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3756,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z719 u80 80),(R (R Z5517 u56 56) u120 120),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),Z6364,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2492 49),(R (R Z7304 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z4802,Z182,Z182⟩,⟨(R u84 Z1038 84),(R (R (R (R Z5702 u56 56) u60 60) u120 120) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨(R Z1761 u97 97),Z6588,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2682 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z347,(R (R Z4999 u60 60) u124 124),Z347,Z347⟩,⟨Z1200,Z5996,Z1200,Z1200⟩,⟨(R u104 (R u103 Z2007 103) 104),Z6827,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z3050 u124 124),Z7754,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z519,(R (R Z5218 u56 56) u120 120),Z519,Z519⟩,⟨Z1370,Z6180,Z1370,Z1370⟩,⟨(R u44 Z2251 44),Z7066,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z776,(R (R Z5547 u56 56) u120 120),Z776,Z776⟩,⟨(R u29 Z1566 29),Z6412,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2528 49),(R (R Z7400 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z261,Z4838,Z261,Z261⟩,⟨Z1111,Z5754,Z1111,Z1111⟩,⟨(R Z1815 u97 97),Z6694,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R Z2785 u126 126),Z7552,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u104 Z392 104),(R (R (R (R Z5051 u56 56) u60 60) u120 120) u124 124),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1241,Z6050,Z1241,Z1241⟩,⟨(R u104 (R u103 Z2063 103) 104),Z6880,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z3258,Z7834,Z3258,Z3258⟩⟩,⟨⟨Z547,(R (R Z5281 u56 56) u120 120),Z547,Z547⟩,⟨Z1411,Z6228,Z1411,Z1411⟩,⟨(R u109 Z2321 109),Z7096,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3855,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5585 u60 60) u124 124),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1628,Z6470,Z1628,Z1628⟩,⟨Z2575,(R (R Z7424 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨Z290,(R (R Z4872 u56 56) u120 120),Z290,Z290⟩,⟨Z1139,(R (R (R (R Z5811 u56 56) u60 60) u120 120) u124 124),Z1139,Z1139⟩,⟨(R u104 Z1851 104),(R (R Z6764 u16 16) u80 80),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2927 113),Z7629,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z472,(R (R Z5112 u60 60) u124 124),Z472,Z472⟩,⟨Z1316,Z6092,Z1316,Z1316⟩,⟨Z2170,(R (R Z6940 u16 16) u80 80),Z2170,Z2170⟩,Z3317⟩,⟨⟨Z573,(R (R Z5439 u56 56) u120 120),Z573,Z573⟩,⟨(R u84 Z1450 84),Z6282,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2338 45),Z7169,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3574⟩⟩,⟨⟨⟨Z148,Z3885,Z148,Z148⟩,⟨(R u84 Z1022 84),Z5656,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1712,Z6528,Z1712,Z1712⟩,⟨(R u113 Z2613 113),(R (R Z7447 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4918 u60 60) u124 124),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1165,Z5960,Z1165,Z1165⟩,⟨(R Z1948 u40 40),(R (R Z6789 u16 16) u80 80),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R Z2997 u126 126),Z7657,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z498,(R (R Z5154 u60 60) u124 124),Z498,Z498⟩,⟨Z1348,Z6130,Z1348,Z1348⟩,⟨Z2229,Z6992,Z2229,Z2229⟩,Z3359⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5469 u56 56) u120 120),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z7227,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z724,Z5525,Z724,Z724⟩,⟨(R u93 Z1528 93),Z6381,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z7323,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u84 Z187 84),(R (R Z4810 u60 60) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u29 Z1044 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6596,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2720 113),(R (R Z7483 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z359,Z5014,Z359,Z359⟩,⟨Z1209,Z6016,Z1209,Z1209⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6843,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7763,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,(R (R Z5231 u56 56) u120 120),Z531,Z531⟩,⟨Z1383,Z6188,Z1383,Z1383⟩,⟨(R u44 Z2260 44),(R (R Z7070 u16 16) u80 80),(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z906 u17 17) u20 20),(R (R Z5555 u56 56) u120 120),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u93 Z1580 93),Z6428,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),(R (R Z7407 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,(R (R Z4846 u60 60) u124 124),Z267,Z267⟩,⟨Z1118,(R (R Z5771 u60 60) u124 124),Z1118,Z1118⟩,⟨Z1822,Z6719,Z1822,Z1822⟩,⟨(R (R Z2810 u39 39) u56 56),Z7568,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z406,(R (R Z5069 u56 56) u120 120),Z406,Z406⟩,⟨(R u29 Z1266 29),Z6060,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R u104 Z2082 104) u120 120),Z6895,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨Z3264,Z7850,Z3264,Z3264⟩⟩,⟨⟨Z556,(R (R Z5304 u60 60) u124 124),Z556,Z556⟩,⟨Z1416,Z6242,Z1416,Z1416⟩,⟨(R u109 Z2325 109),Z7115,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z962 u17 17),Z5602,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1632 u16 16),Z6480,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2579 49),(R (R Z7430 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z294,(R (R Z4886 u60 60) u124 124),Z294,Z294⟩,⟨Z1144,Z5842,Z1144,Z1144⟩,⟨Z1860,Z6770,Z1860,Z1860⟩,⟨(R u113 Z2939 113),Z7638,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z482,Z5126,Z482,Z482⟩,⟨Z1325,Z6104,Z1325,Z1325⟩,⟨Z2182,(R (R Z6945 u16 16) u80 80),Z2182,Z2182⟩,Z3321⟩,⟨⟨(R u44 Z580 44),Z5447,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1462 u124 124),(R (R Z6298 u16 16) u80 80),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2359 109),(R (R Z7188 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3585⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4741,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1026 84),Z5665,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R Z1736 u33 33),Z6548,(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u113 Z2617 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z331,(R (R Z4934 u60 60) u124 124),Z331,Z331⟩,⟨Z1180,(R (R Z5972 u16 16) u80 80),Z1180,Z1180⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨Z3018,Z7679,Z3018,Z3018⟩⟩,⟨⟨Z502,(R (R Z5161 u56 56) u120 120),Z502,Z502⟩,⟨Z1353,Z6146,Z1353,Z1353⟩,⟨Z2235,Z7003,Z2235,Z2235⟩,Z3382⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5478 u60 60) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z7235,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30088 ok30088)
