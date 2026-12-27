import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s41646 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195139) (lf 101166881636408) (lf 57349)) (node (lf 11068316684945203691532) (lf 1135007172595253302) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 1144006672785342504) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1130537662727225452) (lf 16040911047) (lf 16040911047))) (node (node (lf 40133315338247) (lf 3506497) (lf 1153052358839484472) (lf 40133315338247)) (node (lf 12282388627) (lf 524304) (lf 12282388627) (lf 12282388627)) (node (lf 13624729743) (lf 8855401025763917086774) (lf 13624729743) (lf 13624729743)) (node (lf 139104396091597) (lf 7674584201973245181964) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1237015) (lf 3506547) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 100066832859176) (lf 4362543159) (lf 4362543159)) (node (lf 135804116164807) (lf 1130534357481406472) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303419314353) (lf 891803990382395412) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 100617059360903) (lf 14362001475) (lf 100617059360903) (lf 100617059360903)) (node (lf 581699) (lf 131954818023496) (lf 581699) (lf 581699)) (node (lf 53332555800657) (lf 140754334040102) (lf 53332555800657) (lf 53332555800657)) (node (lf 9372058511608756486326) (lf 936845490522816548) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1107994371796418630) (lf 1204363)) (node (lf 130303739076749) (lf 918844288233209928) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 132506789404873) (lf 792723703497785352) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1138699) (lf 3391821) (lf 140750642413636) (lf 1138699)) (node (lf 134702322573477) (lf 1134999473395925008) (lf 134702322573477) (lf 134702322573477)) (node (lf 62128917192781) (lf 1080980466318344256) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826572574767) (lf 6124994650483552600078) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1515657) (lf 3383707) (lf 1515657) (lf 1515657)) (node (lf 516147) (lf 116559775957036) (lf 516147) (lf 516147)) (node (lf 53332287348809) (lf 140754333827084) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577880243) (lf 108857557303316) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999397) (lf 900827139132686376) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 138552827412566) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876131) (lf 17181925552) (lf 1876131) (lf 1876131)) (node (lf 1024123) (lf 8560226089090658467876) (lf 1024123) (lf 1024123)))) (node (node (node (lf 4630814725) (lf 3211543) (lf 140753059053672) (lf 4630814725)) (node (lf 105015240155303) (lf 1080976073842098252) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827885064449117683724) (lf 954858784151830574) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 109412288176133265261412394) (lf 96766150770696) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472325) (lf 3375457) (lf 1098992666073038928) (lf 13758472325)) (node (lf 65424633258023) (lf 1080962874132037648) (lf 65424633258023) (lf 65424633258023)) (node (lf 7718215763) (lf 7896161338824648720460) (lf 7718215763) (lf 7718215763)) (node (lf 17114718443) (lf 828759097989333006) (lf 17114718443) (lf 17114718443))) (node (node (lf 29140078338053) (lf 112163272884240) (lf 29140078338053) (lf 29140078338053)) (node (lf 1126004373065187498) (lf 139649654702126) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 104576584825608356753915930) (lf 138001057775636) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664461525) (lf 936845489583292438) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 97318121808009) (lf 107213927219244) (lf 97318121808009) (lf 97318121808009)) (node (lf 14430052551) (lf 7379508369780556333096) (lf 14430052551) (lf 14430052551)) (node (lf 7852630117) (lf 1130533261996294212) (lf 7852630117) (lf 7852630117)) (node (lf 141304224653533) (lf 1107982276497424422) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 2617434119) (lf 3391789) (lf 936849883469054008) (lf 2617434119)) (node (lf 97318524526761) (lf 131948912312387) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132676) (lf 8855355988668131672116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930605) (lf 891787498916200456) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080250851340) (lf 3359083) (lf 140753461166168) (lf 1225023080250851340)) (node (lf 135801968418967) (lf 1144024264971190288) (lf 135801968418967) (lf 135801968418967)) (node (lf 102762974726248130400632852) (lf 1144046255204073568) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 882783598196326414) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8412490009117514285188) (lf 12215148598) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8523358271) (lf 12214599734) (lf 8523358271) (lf 8523358271)) (node (lf 6241820749) (lf 1130537656955863062) (lf 6241820749) (lf 6241820749)) (node (lf 7986667575) (lf 936831191771381782) (lf 7986667575) (lf 7986667575))) (node (node (lf 3154485291) (lf 918833290969448500) (lf 3154485291) (lf 3154485291)) (node (lf 57729796874311) (lf 8855337967672552390696) (lf 57729796874311) (lf 57729796874311)) (node (lf 9003074085041038983332) (lf 1130534362313244752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 140204310388959) (lf 9002902911963730853926) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 286727) (lf 3293443) (lf 1098979475960266808) (lf 286727)) (node (lf 11068532865973856010252) (lf 112161125400640) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 114912455614601) (lf 7822203208151649861676) (lf 114912455614601) (lf 114912455614601)) (node (lf 15503777959) (lf 140754334613612) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740061023700435124228) (lf 3195205) (lf 7674737355146901635140) (lf 9740061023700435124228)) (node (lf 1482805) (lf 14362001424) (lf 1482805) (lf 1482805)) (node (lf 16040648847) (lf 954873077803057216) (lf 16040648847) (lf 16040648847)) (node (lf 139104127590573) (lf 140749300662284) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1252047976952643590) (lf 3506553) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 3825639465) (lf 116559507521576) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1130481581190922252) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445818464107210014896) (lf 108863462883348) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 8486322024707362447522) (lf 786499) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630403) (lf 117661435084876) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 138001864065092) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 7986815065) (lf 1107982276363206692) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 1597587) (lf 3244303) (lf 1071971072335528016) (lf 1597587)) (node (lf 8707709976289488486540) (lf 1135017068199903304) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15772262603) (lf 963864884700430380) (lf 15772262603) (lf 15772262603)) (node (lf 132506789388457) (lf 8560027915313891016712) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 13624254603) (lf 3178833) (lf 936857580050448454) (lf 13624254603)) (node (lf 846777897163571364) (lf 954857684640038928) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 53331750363153) (lf 7822338331533634011208) (lf 53331750363153) (lf 53331750363153)) (node (lf 13503521126143666995246) (lf 7674521152677973508110) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1810621) (lf 3539327) (lf 1810621) (lf 1810621)) (node (lf 417835) (lf 138550008840236) (lf 417835) (lf 417835)) (node (lf 6510288981) (lf 1130504671069667342) (lf 6510288981) (lf 6510288981)) (node (lf 8389566579) (lf 127550328864788) (lf 8389566579) (lf 8389566579))) (node (node (lf 10920940896786378440712) (lf 963877533915988008) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125908377247941) (lf 17046683744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892515) (lf 138001058037816) (lf 1892515) (lf 1892515)) (node (lf 2072827) (lf 9076734923155465437220) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074117765) (lf 3195173) (lf 140753864360052) (lf 11074117765)) (node (lf 131404458762415) (lf 963886879429279828) (lf 131404458762415) (lf 131404458762415)) (node (lf 130305886871749) (lf 918829987938271278) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 7231952413996934955016) (lf 16040943819) (lf 16040943819))) (node (node (lf 25839664226315) (lf 3490145) (lf 9076843033735778336848) (lf 25839664226315)) (node (lf 93696104730989123407855638) (lf 918834384642424848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 9371900864724097204300) (lf 16309215443) (lf 16309215443)) (node (lf 140203773452463) (lf 96766553423886) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88255274414891845003001860) (lf 139648916504592) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094074925) (lf 112162266251316) (lf 4094074925) (lf 4094074925)) (node (lf 2056413) (lf 138004279394324) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980628) (lf 140749300744214) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 128104447385737) (lf 819750800632234030) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 7896026211044618059816) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564517) (lf 140754334285892) (lf 7852564517) (lf 7852564517)) (node (lf 9445872513899808129212) (lf 828753596807315494) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 10134560903) (lf 3391797) (lf 1153035866164822072) (lf 10134560903)) (node (lf 97318457409704) (lf 139648916504672) (lf 97318457409704) (lf 97318457409704)) (node (lf 8707854107422429315212) (lf 1080962874132398132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 8560226073697495678984) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1543675923) (lf 3309933) (lf 9076861061328427384936) (lf 1543675923)) (node (lf 135801968320663) (lf 1135019264605519888) (lf 135801968320663) (lf 135801968320663)) (node (lf 120960574963908) (lf 137997836255240) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507192074449) (lf 8560181040999756775438) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 30239724216359) (lf 1335360) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819292335) (lf 13422362688) (lf 12819292335) (lf 12819292335)) (node (lf 16980353237) (lf 140754334023716) (lf 16980353237) (lf 16980353237)) (node (lf 140204310421719) (lf 140747555405846) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11745468587) (lf 98966986031156) (lf 11745468587) (lf 11745468587)) (node (lf 57729259986953) (lf 7896125290236420390952) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047274535) (lf 138004279394392) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099733975230) (lf 8560226090190170095654) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 936856486444400708) (lf 1138821)) (node (lf 95119232770189) (lf 13087014976) (lf 95119232770189) (lf 95119232770189)) (node (lf 128106595131529) (lf 819749694476828716) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584161893) (lf 1130538762775740532) (lf 7584161893) (lf 7584161893))) (node (node (lf 9740205152083120300038) (lf 3342661) (lf 1153030369411907652) (lf 9740205152083120300038)) (node (lf 64325255864357) (lf 17046683664) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071971074081079438) (lf 1135017065582231616) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8855504637150434525356) (lf 7305793435686459179020) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159239) (lf 3375485) (lf 12282159239) (lf 12282159239)) (node (lf 12416639145) (lf 138549740404776) (lf 12416639145) (lf 12416639145)) (node (lf 999917328870719638) (lf 1130511268005314572) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445818463007429755056) (lf 134152230699028) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1384489) (lf 16912769148) (lf 1384489) (lf 1384489)) (node (lf 46734412161093) (lf 139651667968076) (lf 46734412161093) (lf 46734412161093)) (node (lf 827459) (lf 11812167768) (lf 827459) (lf 827459)) (node (lf 7852597305) (lf 8560118002699601379364) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3490065) (lf 127555160834136) (lf 1409359877)) (node (lf 61026049810471) (lf 1144024264971190339) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1144008871808598060) (lf 1679437) (lf 1679437)) (node (lf 1080992019110461608) (lf 7305658325498614562824) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1155085) (lf 3391829) (lf 1107994367903858758) (lf 1155085)) (node (lf 1098981675319574692) (lf 95661806960656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12396716465226405969936) (lf 9371864833728054919240) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175194347) (lf 7674584203072756809742) (lf 16175194347) (lf 16175194347))) (node (node (lf 319523) (lf 1597456) (lf 319523) (lf 319523)) (node (lf 1548459) (lf 11677466670) (lf 1548459) (lf 1548459)) (node (lf 778333) (lf 1130533258372415502) (lf 778333) (lf 778333)) (node (lf 8389566549) (lf 140753326931988) (lf 8389566549) (lf 8389566549))) (node (node (lf 128104447402149) (lf 1135014319756378152) (lf 128104447402149) (lf 128104447402149)) (node (lf 8412634141899923931268) (lf 774711499179786280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 1130537659237564472) (lf 1990851) (lf 1990851)) (node (lf 2072701) (lf 9076861023945032040484) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1105927) (lf 3162407) (lf 8560172056890246201400) (lf 1105927)) (node (lf 105015105872015) (lf 1080980471888609364) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 7379517383576880857140) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930667) (lf 9002839845076273135624) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11745222795) (lf 3195235) (lf 1153056758496673872) (lf 11745222795)) (node (lf 135802102669491) (lf 6442975248) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 9298122900026426048596) (lf 1744981) (lf 1744981)) (node (lf 1974385) (lf 140749300678670) (lf 1974385) (lf 1974385))) (node (node (lf 125905692598437) (lf 11544059948) (lf 125905692598437) (lf 125905692598437)) (node (lf 1548469) (lf 131953475846196) (lf 1548469) (lf 1548469)) (node (lf 1728715) (lf 138005219033108) (lf 1728715) (lf 1728715)) (node (lf 9298262528114529304756) (lf 9002839852772854530070) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 128105521160329) (lf 95668451147822) (lf 128105521160329) (lf 128105521160329)) (node (lf 15503777927) (lf 954855485616947240) (lf 15503777927) (lf 15503777927)) (node (lf 15638241477) (lf 1130533262130511942) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544902398014) (lf 7305793449980110340134) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11208351879) (lf 3359035) (lf 1107986671322464312) (lf 11208351879)) (node (lf 1466419) (lf 1144046257687216240) (lf 1466419) (lf 1466419)) (node (lf 14027415695) (lf 100062001102902) (lf 14027415695) (lf 14027415695)) (node (lf 139104396091627) (lf 1098953083654438920) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 115460667523219) (lf 3309935) (lf 1153055660864077932) (lf 115460667523219)) (node (lf 9076626847213796245654) (lf 1135023662652096528) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 138000521560072) (lf 1761367) (lf 1761367)) (node (lf 132507191877809) (lf 8560226076996030562318) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 88859811084653856798556166) (lf 13423370312) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1441187619047702584) (lf 786496) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 2072797) (lf 1130512369261789222) (lf 2072797) (lf 2072797)) (node (lf 140204310323383) (lf 6789149506826970382372) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 15772016811) (lf 100066497396790) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745221) (lf 9371864816135868874792) (lf 57730333745221) (lf 57730333745221)) (node (lf 7986798663) (lf 138005219033176) (lf 7986798663) (lf 7986798663)) (node (lf 141304291885296) (lf 1044926379995103270) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 936857585956028486) (lf 1138823)) (node (lf 130304007577765) (lf 138551552344128) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560226109437932765320) (lf 900814488306450476) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7584161833) (lf 792711608869699592) (lf 7584161833) (lf 7584161833))) (node (node (lf 11342520453) (lf 3260743) (lf 1044942872669519940) (lf 11342520453)) (node (lf 93091568025198314593337380) (lf 918826688060915728) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1712209) (lf 1080976068271767616) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 140746884317196) (lf 1957999) (lf 1957999))) (node (node (lf 963870385950048390) (lf 3473789) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 499763) (lf 100067101294636) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 1130531059214909452) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896691) (lf 140749836845076) (lf 16577896691) (lf 16577896691))) (node (node (lf 31338833174537) (lf 17046683715) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 138552693194836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 138004682637422) (lf 1892581) (lf 1892581)) (node (lf 1693418338862825528) (lf 882795692824231972) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 2483134469) (lf 3227925) (lf 135251742343256) (lf 2483134469)) (node (lf 11142328850567594852390) (lf 112161125564492) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162573) (lf 819750796135940142) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080992018976014504) (lf 828759097586679816) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 81000834017446539126980612) (lf 3211609) (lf 9076861042636729712710) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 98960341893136) (lf 31339772698647) (lf 31339772698647)) (node (lf 132505178579145) (lf 9371909869724328706120) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192058031) (lf 7674593210272011567118) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1400995) (lf 100066497314832) (lf 1400995) (lf 1400995)) (node (lf 2056383) (lf 117659421818926) (lf 2056383) (lf 2056383)) (node (lf 778315) (lf 137999849668628) (lf 778315) (lf 778315)) (node (lf 68727329169461) (lf 7305658333195195957270) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101716168335497) (lf 94568939257900) (lf 101716168335497) (lf 101716168335497)) (node (lf 12027664485213765386246) (lf 9297933724652820332584) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7315726437) (lf 1130512371275055172) (lf 7315726437) (lf 7315726437)) (node (lf 14020088513050138345532) (lf 936845490657034278) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 4764803079) (lf 3309863) (lf 891813887195267128) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 1144030866671910996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 130306155323533) (lf 98962489475124) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930661) (lf 882780299661443080) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 44531361898509) (lf 3178857) (lf 1108013059601662040) (lf 44531361898509)) (node (lf 135802102669479) (lf 954873077803057168) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610133) (lf 1144030862041153620) (lf 64327403610133) (lf 64327403610133)) (node (lf 62129722695761) (lf 828740402667782158) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 125906229502117) (lf 12080021539) (lf 125906229502117) (lf 125906229502117)) (node (lf 2072765) (lf 109963377180726) (lf 2072765) (lf 2072765)) (node (lf 1810525) (lf 1130504671606538262) (lf 1810525) (lf 1810525)) (node (lf 7986896951) (lf 7674737329858134196246) (lf 7986896951) (lf 7986896951))) (node (node (lf 8560118005452542083208) (lf 819754099167117364) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 48933166964805) (lf 7527172394363048755240) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676901) (lf 140754334302278) (lf 15906676901) (lf 15906676901)) (node (lf 141304358953151) (lf 7674737338654227218470) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 1153049060304551992) (lf 13356032135)) (node (lf 7717969971) (lf 11543085072) (lf 7717969971) (lf 7717969971)) (node (lf 16040845521) (lf 900819987475267638) (lf 16040845521) (lf 16040845521)) (node (lf 139104127639725) (lf 1153049057083326472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039678052057092) (lf 3457393) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35737953558581) (lf 1135039055815114768) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 1130517864806744072) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419347153) (lf 9076842997451894620174) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 96218610196615) (lf 14228414548) (lf 96218610196615) (lf 96218610196615)) (node (lf 175926223028280) (lf 112163608428616) (lf 175926223028280) (lf 175926223028280)) (node (lf 8523604055) (lf 1130533259983028262) (lf 8523604055) (lf 8523604055)) (node (lf 1144050111280365750) (lf 8560036937906308562980) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 59926403964965) (lf 100062001127478) (lf 59926403964965) (lf 59926403964965)) (node (lf 48933703852041) (lf 9298113868637915480104) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577798375) (lf 1130537662458789992) (lf 16577798375) (lf 16577798375)) (node (lf 17249059056) (lf 1153055656166457382) (lf 17249059056) (lf 17249059056)))))) (node (node (node (node (node (lf 90117) (lf 3219847) (lf 1044936280431722552) (lf 90117)) (node (lf 11068532865973856059428) (lf 1144014371850010678) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128106595147973) (lf 9372080988917983051816) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1108015258624950299) (lf 16040911015) (lf 16040911015))) (node (node (lf 40134925950983) (lf 3522881) (lf 9076897063737167347768) (lf 40134925950983)) (node (lf 16308953267) (lf 13422362640) (lf 16308953267) (lf 16308953267)) (node (lf 16040681615) (lf 9371909859828724056118) (lf 16040681615) (lf 16040681615)) (node (lf 139104396091565) (lf 828759097855115276) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832446984211) (lf 3252619) (lf 47832446984211) (lf 47832446984211)) (node (lf 3825655849) (lf 11274813480) (lf 3825655849) (lf 3825655849)) (node (lf 118211661586583) (lf 1130537656016338952) (lf 118211661586583) (lf 118211661586583)) (node (lf 132506789224625) (lf 936839987327189012) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 127005875364007) (lf 14362894422) (lf 127005875364007) (lf 127005875364007)) (node (lf 614467) (lf 138551887888456) (lf 614467) (lf 614467)) (node (lf 12986944728738600517712) (lf 101166881374235) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986913385) (lf 96768029818916) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1335435) (lf 3326217) (lf 140750777352262) (lf 1335435)) (node (lf 6936768500368374268044) (lf 954873083104755784) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 918828888426643500) (lf 7181279307) (lf 7181279307)) (node (lf 132506789404841) (lf 6789140484234552836104) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1006739467) (lf 3457357) (lf 1153049061109858372) (lf 1006739467)) (node (lf 103916265447589) (lf 1144006672784883728) (lf 103916265447589) (lf 103916265447589)) (node (lf 53331750395921) (lf 1135023662652096576) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826438324271) (lf 792716007318929422) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12349259912) (lf 3408255) (lf 12349259912) (lf 12349259912)) (node (lf 516139) (lf 117659287601196) (lf 516139) (lf 516139)) (node (lf 6510288983) (lf 137998238908430) (lf 6510288983) (lf 6510288983)) (node (lf 16309182643) (lf 140750776483860) (lf 16309182643) (lf 16309182643))) (node (node (lf 57727112224777) (lf 918826688060915747) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 139652339056726) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925351) (lf 1130511270958104632) (lf 1925351) (lf 1925351)) (node (lf 1040507) (lf 8707800041680603316260) (lf 1040507) (lf 1040507)))) (node (node (node (lf 9463472261) (lf 3277079) (lf 1108015262517346412) (lf 9463472261)) (node (lf 97318524477583) (lf 1135019267223158860) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947084) (lf 95663954591790) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 1044931879700856840) (lf 16040960235) (lf 16040960235))) (node (node (lf 13758734477) (lf 3408225) (lf 1107999865461997648) (lf 13758734477)) (node (lf 34638307581975) (lf 1135006070465789968) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430150867) (lf 954875277631717452) (lf 14430150867) (lf 14430150867)) (node (lf 140203773485231) (lf 882802293517877262) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 55528894341157) (lf 116561319460880) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362575925) (lf 100067638165556) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 138001997414420) (lf 1827037) (lf 1827037)) (node (lf 139104664461493) (lf 96767090294806) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 128104984289445) (lf 1080971124496269356) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 7822230227550390878248) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 1130534361507938372) (lf 7315693637) (lf 7315693637)) (node (lf 9445872513900345131228) (lf 140749300875302) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4764917767) (lf 3457325) (lf 8560226100085774745656) (lf 4764917767)) (node (lf 132503030849709) (lf 131954482479200) (lf 132503030849709) (lf 132503030849709)) (node (lf 8117504253868195217548) (lf 954862083492184116) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722466349) (lf 8560181037701221892104) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1225023080250851336) (lf 3178861) (lf 1108019656671527000) (lf 1225023080250851336)) (node (lf 105015642742935) (lf 954875276826345488) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319301) (lf 1144052852273938528) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419363565) (lf 8560172033800502018062) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 8412526037914533249156) (lf 12214362166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228309039) (lf 131953610063926) (lf 4228309039) (lf 4228309039)) (node (lf 8389369941) (lf 1130538756467507222) (lf 8389369941) (lf 8389369941)) (node (lf 69826975260727) (lf 8560226081394077073430) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 3020251147) (lf 918833285130903604) (lf 3020251147) (lf 3020251147)) (node (lf 44535120453641) (lf 9298059825442386935848) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 1130537660848177232) (lf 1892455) (lf 1892455)) (node (lf 140204310388927) (lf 9076689888258703278118) (lf 140204310388927) (lf 140204310388927))))) (node (node (node (node (lf 548871) (lf 3318163) (lf 1107986675215024184) (lf 548871)) (node (lf 97318390292645) (lf 112163272884288) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 783720899605282860) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076870068535266164902) (lf 1130537662861443182) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205138888510980100) (lf 3227973) (lf 891820484265033796) (lf 9740205138888510980100)) (node (lf 64324987412517) (lf 786448) (lf 64324987412517) (lf 64324987412517)) (node (lf 16040845455) (lf 963880277192015936) (lf 16040845455) (lf 16040845455)) (node (lf 139104127393965) (lf 828739303156154380) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10256777044238822162438) (lf 3539321) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362543145) (lf 117659019165736) (lf 4362543145) (lf 4362543145)) (node (lf 135804653068439) (lf 137998104690700) (lf 135804653068439) (lf 135804653068439)) (node (lf 8892402629997261095088) (lf 114361021104148) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 8486285992611741450374) (lf 1597536) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1663171) (lf 13690994764) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 138001998282822) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 7986815033) (lf 140749300858916) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 7158066364012550996100) (lf 3260687) (lf 1098992670099800144) (lf 7158066364012550996100)) (node (lf 8707709974640019669132) (lf 1135017065582231619) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9371909854331165917228) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 1153011673687425032) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 3211601) (lf 8560226107782356140102) (lf 11476787339)) (node (lf 9002857885867424759972) (lf 94564442800144) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 62127843385361) (lf 918844281589432392) (lf 62127843385361) (lf 62127843385361)) (node (lf 13503584177088541573166) (lf 675618015336906766) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 14765490316) (lf 131952334995523) (lf 14765490316) (lf 14765490316)) (node (lf 94905178124558540946620442) (lf 139649520484396) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 5973385289) (lf 1130511268139532302) (lf 5973385289) (lf 5973385289)) (node (lf 7852679253) (lf 129749620555796) (lf 7852679253) (lf 7852679253))) (node (node (lf 10920940896786378424328) (lf 92365419733032) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 117111747289221) (lf 138554572243056) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990891) (lf 1130531062167699512) (lf 1990891) (lf 1990891)) (node (lf 2089211) (lf 1153035864822644772) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221601413) (lf 3260709) (lf 140753998577782) (lf 13221601413)) (node (lf 131403519221903) (lf 963886881576763476) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 954858784957300782) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 7305739390291907379208) (lf 16040943787) (lf 16040943787))) (node (node (lf 25839664226311) (lf 3514795) (lf 1153049061915164752) (lf 25839664226311)) (node (lf 93696104703966975552176150) (lf 100062001020944) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 9371909871923351961676) (lf 14430134419) (lf 14430134419)) (node (lf 16040911023) (lf 1044931880103510030) (lf 16040911023) (lf 16040911023))) (node (node (lf 88255274414894044026257412) (lf 139651063988240) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8389107765) (lf 116560312827956) (lf 8389107765) (lf 8389107765)) (node (lf 1827027) (lf 138004547862548) (lf 1827027) (lf 1827027)) (node (lf 1135041812513980596) (lf 7305739397988488773654) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101716705222793) (lf 95668450885678) (lf 101716705222793) (lf 101716705222793)) (node (lf 127007083520135) (lf 819747497601056808) (lf 127007083520135) (lf 127007083520135)) (node (lf 6778560549) (lf 1130517868967493702) (lf 6778560549) (lf 6778560549)) (node (lf 9335178535360133824700) (lf 8560118003799113007142) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11208302727) (lf 3424565) (lf 1044936275599753272) (lf 11208302727)) (node (lf 131953275027628) (lf 139651063988320) (lf 131953275027628) (lf 131953275027628)) (node (lf 8707854109071898083468) (lf 1135006070466150452) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110016824881924623630630988) (lf 9002947931467330224136) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12013723795) (lf 3162479) (lf 1153055660595642472) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 1144026463994478608) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134155184283858) (lf 1130494775062216712) (lf 134155184283858) (lf 134155184283858)) (node (lf 132507192074417) (lf 9002902898769591320590) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 30239724199943) (lf 548928) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325175) (lf 13690830912) (lf 17114325175) (lf 17114325175)) (node (lf 1810645) (lf 138000521805862) (lf 1810645) (lf 1810645)) (node (lf 140204310421687) (lf 9076861016248450646038) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 11611234443) (lf 98962489499700) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852101) (lf 918826689403387944) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986864231) (lf 138004547862616) (lf 7986864231) (lf 7986864231)) (node (lf 9445881521099197104318) (lf 9002947947960004640806) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 107763951403076) (lf 1204357)) (node (lf 130303739125901) (lf 131952334995520) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 7822239236948668891180) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258185) (lf 140754334679156) (lf 7047258185) (lf 7047258185))) (node (node (lf 9740205152083120300036) (lf 3162439) (lf 936856480538820676) (lf 9740205152083120300036)) (node (lf 64325255864341) (lf 819747494782369808) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065159822) (lf 1144024264971190336) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298240007368015970476) (lf 882782498684698636) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14429642887) (lf 3391869) (lf 14429642887) (lf 14429642887)) (node (lf 12416622761) (lf 139649252048936) (lf 12416622761) (lf 12416622761)) (node (lf 1108007568553951382) (lf 1130512367516958732) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1990771) (lf 135251742343188) (lf 1990771) (lf 1990771))) (node (node (lf 31338833174565) (lf 16912449603) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412128261) (lf 117661971955796) (lf 46734412128261) (lf 46734412128261)) (node (lf 827427) (lf 16845766744) (lf 827427) (lf 827427)) (node (lf 7852466233) (lf 9002839860469435924516) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 2483101701) (lf 3522833) (lf 129754184122456) (lf 2483101701)) (node (lf 61027123585063) (lf 1144024269602144328) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710789) (lf 819750793988456494) (lf 59928551710789) (lf 59928551710789)) (node (lf 8855486620552901755048) (lf 747672310840082440) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 24740152582155) (lf 3424597) (lf 140750776631366) (lf 24740152582155)) (node (lf 1098981675520925860) (lf 900815587817930768) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027432137) (lf 7896161336625625464904) (lf 14027432137) (lf 14027432137)) (node (lf 132507192090799) (lf 792724803412082702) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 417827) (lf 94568939094032) (lf 417827) (lf 417827)) (node (lf 2056381) (lf 109962840309806) (lf 2056381) (lf 2056381)) (node (lf 761939) (lf 1130537656418992142) (lf 761939) (lf 761939)) (node (lf 8389566517) (lf 140753863868436) (lf 8389566517) (lf 8389566517))) (node (node (lf 101716705222823) (lf 1144006672785104936) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 7379472340983537303592) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 1130538758749208632) (lf 1990819) (lf 1990819)) (node (lf 14020088513050675347548) (lf 1153055656032239652) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 9002893914660080746552) (lf 1006706695)) (node (lf 131403384938639) (lf 1135023665269669972) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 819754094670823476) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722712141) (lf 1153022668803866632) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11745222791) (lf 3228003) (lf 1062977062656868440) (lf 11745222791)) (node (lf 105015777091751) (lf 131948912050192) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076821) (lf 9371909876321398472788) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856946281) (lf 7231952417295469838350) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 99517145063557) (lf 13087637548) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 138550545711156) (lf 16980091061) (lf 16980091061)) (node (lf 2056403) (lf 17181925396) (lf 2056403) (lf 2056403)) (node (lf 1135041811574325428) (lf 7305793441184017317910) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6789194545579406164104) (lf 107214061436974) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486466154191170060422) (lf 92365419708456) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241445) (lf 1130534361642156102) (lf 15638241445) (lf 15638241445)) (node (lf 14093884496544365527102) (lf 7674728331454972461094) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 140749837107256) (lf 13355835527)) (node (lf 3691421747) (lf 1144052854756982908) (lf 3691421747) (lf 3691421747)) (node (lf 14966988999) (lf 1135007169977516086) (lf 14966988999) (lf 14966988999)) (node (lf 132507057873101) (lf 1107960283043397640) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801122323) (lf 3342703) (lf 1153056760375722092) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 131948912312336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 1130504670667014152) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419347177) (lf 9076734911060837531662) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 88859811120682653817520134) (lf 13691543628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1441187619047702584) (lf 16107044928) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1826911) (lf 1130517866820010022) (lf 1826911) (lf 1826911)) (node (lf 140204310192311) (lf 7305658340891777351716) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8633859947400709554314) (lf 900819991971561526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166948361) (lf 7896161319033439420456) (lf 48933166948361) (lf 48933166948361)) (node (lf 7986798631) (lf 17181925464) (lf 7986798631) (lf 7986798631)) (node (lf 141304291885296) (lf 140748629147686) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 108863463030854) (lf 1204359)) (node (lf 103915728511117) (lf 139648916504640) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044945627757707400) (lf 94564442964012) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129453998121) (lf 6124994647185017716744) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 13490004101) (lf 3293511) (lf 1062957271447437380) (lf 13490004101)) (node (lf 93091568025198314593337364) (lf 954855485616750608) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53331750395977) (lf 1135019264605519936) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574827) (lf 9003074034455920082956) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237129) (lf 3506557) (lf 1237129) (lf 1237129)) (node (lf 499755) (lf 11543248940) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1130533258238197772) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662547) (lf 891820483057057812) (lf 16443662547) (lf 16443662547))) (node (node (lf 57728185999399) (lf 17047249022) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 139652204838996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 138005085290612) (lf 1925349) (lf 1925349)) (node (lf 1693418338862694456) (lf 7674737337554715590692) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4630618117) (lf 3277077) (lf 17181311064) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 112163273048140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551661581) (lf 9371765740242601426990) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 882802293115224072) (lf 1925227) (lf 1925227))) (node (node (lf 11610988683) (lf 3359067) (lf 1044949469739286608) (lf 11610988683)) (node (lf 65424767508519) (lf 918833285130780688) (lf 65424767508519) (lf 65424767508519)) (node (lf 131955422757064) (lf 1080973869248675912) (lf 131955422757064) (lf 131955422757064)) (node (lf 17114734831) (lf 747675609374965774) (lf 17114734831) (lf 17114734831))) (node (node (lf 1466531) (lf 10939269136) (lf 1466531) (lf 1466531)) (node (lf 1466539) (lf 11677728814) (lf 1466539) (lf 1466539)) (node (lf 1007711) (lf 11811381268) (lf 1007711) (lf 1007711)) (node (lf 139104664576213) (lf 7674593214670058078230) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 128105521160359) (lf 900814494413422636) (lf 128105521160359) (lf 128105521160359)) (node (lf 12027736542807803314182) (lf 783718698434543656) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852597349) (lf 1130517868833275972) (lf 7852597349) (lf 7852597349)) (node (lf 114852565098911132447113276) (lf 96768164036646) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543626759) (lf 3326247) (lf 8560181064089500958776) (lf 1543626759)) (node (lf 8781505959783715651726) (lf 117660831187030) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306960629957) (lf 1135006070465888308) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129722662989) (lf 8560172030501967134728) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 44531361898505) (lf 3211625) (lf 140753058463832) (lf 44531361898505)) (node (lf 135802102669463) (lf 109957605818384) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135043605) (lf 1080981565830070358) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171728) (lf 8560117990604973473806) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 125906229436549) (lf 12080930868) (lf 125906229436549) (lf 125906229436549)) (node (lf 1564735) (lf 112162400469046) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 8523800679) (lf 891795195497594902) (lf 8523800679) (lf 8523800679))) (node (node (lf 8560118009301034123400) (lf 819754092724666420) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729259987013) (lf 7822320299542938452008) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547845) (lf 138002668650576) (lf 16443547845) (lf 16443547845)) (node (lf 141304358887647) (lf 891803991590617126) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 9076861034940148318264) (lf 7305658333200028598407)) (node (lf 12282405043) (lf 11677319184) (lf 12282405043) (lf 12282405043)) (node (lf 14966988943) (lf 9371846809433940754486) (lf 14966988943) (lf 14966988943)) (node (lf 139104396091621) (lf 9076861008551869251592) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1243039680132456466) (lf 3482023) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 31339772813353) (lf 94569274638376) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 137997836812296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303419347121) (lf 9076861011850404134926) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 127005338443943) (lf 14227767363) (lf 127005338443943) (lf 127005338443943)) (node (lf 175926223011896) (lf 116561655005256) (lf 175926223011896) (lf 175926223011896)) (node (lf 1827031) (lf 1130534359494672422) (lf 1827031) (lf 1827031)) (node (lf 1144050111280234678) (lf 1153012775078117412) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 59926403964941) (lf 107214598307894) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729796874249) (lf 963862685677174824) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257863) (lf 1130538761970434152) (lf 15638257863) (lf 15638257863)) (node (lf 17249042672) (lf 882806693846089784) (lf 17249042672) (lf 17249042672)))))) (node (node (node (node (node (lf 155653) (lf 3260675) (lf 1062950678941237304) (lf 155653)) (node (lf 11068532857727317475340) (lf 1144021519950659638) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 110514274869385) (lf 783720897457799212) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577781959) (lf 1108015258960576620) (lf 16577781959) (lf 16577781959))) (node (node (lf 22541129293829) (lf 3547567) (lf 1153055657374416952) (lf 22541129293829)) (node (lf 16308920467) (lf 13690830864) (lf 16308920467) (lf 16308920467)) (node (lf 16040845511) (lf 1080963973644025910) (lf 16040845511) (lf 16040845511)) (node (lf 132507057627309) (lf 936845488912203788) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 47832446984199) (lf 3424633) (lf 47832446984199) (lf 47832446984199)) (node (lf 35737953542185) (lf 109962437656616) (lf 35737953542185) (lf 35737953542185)) (node (lf 135804116164759) (lf 1130538755527983112) (lf 135804116164759) (lf 135804116164759)) (node (lf 141303419117745) (lf 140748628738068) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 127005338427527) (lf 786467) (lf 127005338427527) (lf 127005338427527)) (node (lf 680003) (lf 139651399532616) (lf 680003) (lf 680003)) (node (lf 12986944728738600517712) (lf 101166881923128) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 7986913369) (lf 1044931881579905060) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 1597579) (lf 3195149) (lf 114361021169744) (lf 1597579)) (node (lf 8707709976289488486564) (lf 963880282359513160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 954857685445673004) (lf 5167996939) (lf 5167996939)) (node (lf 128108608430249) (lf 7674584199774221926408) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 9597722763) (lf 3490125) (lf 9076861041537218084932) (lf 9597722763)) (node (lf 134702859493557) (lf 94562295316496) (lf 134702859493557) (lf 134702859493557)) (node (lf 62127843418129) (lf 131948912312384) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573222) (lf 6789077437138304417806) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1548429) (lf 3441023) (lf 1548429) (lf 1548429)) (node (lf 516123) (lf 11543511084) (lf 516123) (lf 516123)) (node (lf 5973401673) (lf 1130494775464869902) (lf 5973401673) (lf 5973401673)) (node (lf 9224480056519836713138) (lf 114355115524116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 57728185999369) (lf 918841537642201128) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 16107044960) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990887) (lf 1130512370469748792) (lf 1990887) (lf 1990887)) (node (lf 1007731) (lf 8781587017975575740452) (lf 1007731) (lf 1007731)))) (node (node (node (lf 11074084997) (lf 3326231) (lf 140753327489132) (lf 11074084997)) (node (lf 131403519221927) (lf 1135019269370642508) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114897932) (lf 1135002771931004974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906726091) (lf 1098975075229401096) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 3440993) (lf 140751447720016) (lf 918828891447050372)) (node (lf 65424633159703) (lf 100059853537296) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309199059) (lf 8855392030659290234956) (lf 16309199059) (lf 16309199059)) (node (lf 16040943791) (lf 891809492772634638) (lf 16040943791) (lf 16040943791))) (node (node (lf 88253503491431971867082756) (lf 10939531280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362575917) (lf 12080119860) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 138002668584980) (lf 1810643) (lf 1810643)) (node (lf 139104664330421) (lf 1098975076168925206) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101716168319113) (lf 1135001675037114412) (lf 101716168319113) (lf 101716168319113)) (node (lf 13490512007) (lf 810740298346299432) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 1130537660042870852) (lf 7315693605) (lf 7315693605)) (node (lf 9445872513900345131196) (lf 7305739406784581795878) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4765048839) (lf 3522861) (lf 9002947957855609290808) (lf 4765048839)) (node (lf 132503030849705) (lf 138549404860512) (lf 132503030849705) (lf 132503030849705)) (node (lf 8707800064226900869260) (lf 963869282746941492) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68726792429613) (lf 1153030365385375752) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1225023080250834952) (lf 3195245) (lf 140753863868504) (lf 1225023080250834952)) (node (lf 135802505322663) (lf 112156629106704) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 1130480481410842632) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192107185) (lf 7674737325460087685134) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8412526040113556504708) (lf 13087719478) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8523341879) (lf 138550679928886) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 140754333909014) (lf 8389369933) (lf 8389369933)) (node (lf 65428660084791) (lf 1153035863883120662) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 7181017131) (lf 954862087988478004) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745223) (lf 9371846801737359360040) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449944167) (lf 1130538760359821392) (lf 7449944167) (lf 7449944167)) (node (lf 9445881521099734106334) (lf 1153030367398641702) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326211) (lf 140749837828152) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 116561319460928) (lf 97318390292621) (lf 97318390292621)) (node (lf 128107132035269) (lf 810742497369554988) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 1130538762373087342) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 8560181070686570725444) (lf 79791760605864921497911300)) (node (lf 64324987412501) (lf 16107044880) (lf 64324987412501) (lf 64324987412501)) (node (lf 1071978771065159878) (lf 109957605818432) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 9298240007368016167116) (lf 9002839847275296391180) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282159251) (lf 3187075) (lf 12282159251) (lf 12282159251)) (node (lf 101717107974313) (lf 11275075624) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804116066455) (lf 1130494775330652172) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445818464107209818288) (lf 11811880980) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 8486322021408760414342) (lf 16107462768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1728707) (lf 131955086458956) (lf 1728707) (lf 1728707)) (node (lf 1585320401323098192) (lf 138002669371472) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 7986683961) (lf 7674674287159932289060) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 1089541) (lf 3408145) (lf 1107999869354557520) (lf 1089541)) (node (lf 8707709976289488437388) (lf 1135017070347386952) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1925323) (lf 1080958476085887020) (lf 1925323) (lf 1925323)) (node (lf 132506789159081) (lf 792724803009429512) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13624270987) (lf 3244369) (lf 1153035867104346182) (lf 13624270987)) (node (lf 1098981675520925874) (lf 1080958476085461008) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 62128917192721) (lf 8855355999663247949896) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503584177088541540398) (lf 8559964868217642598414) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 1335331) (lf 1335312) (lf 1335331) (lf 1335331)) (node (lf 1564861) (lf 98967723868206) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 1130512367651176462) (lf 6510288969) (lf 6510288969)) (node (lf 68727329415221) (lf 17180590100) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 97318121824421) (lf 107213658783784) (lf 97318121824421) (lf 97318121824421)) (node (lf 8412670172896167502018) (lf 139654083887216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 1130533261190987832) (lf 1925315) (lf 1925315)) (node (lf 2056435) (lf 1044925280483475492) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 7305793459875714990136) (lf 13221798021)) (node (lf 96218744414351) (lf 116561319559252) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871693) (lf 1080959575597514798) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 828737104132898824) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961448974183116652550) (lf 3539297) (lf 9076861048134287851600) (lf 9961448974183116652550)) (node (lf 93696104730989123407757334) (lf 109955995140112) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309182611) (lf 1080976068271931468) (lf 16309182611) (lf 16309182611)) (node (lf 17114718383) (lf 1062946278613024782) (lf 17114718383) (lf 17114718383))) (node (node (lf 99517413531813) (lf 11275624488) (lf 99517413531813) (lf 99517413531813)) (node (lf 8389107757) (lf 117659824472116) (lf 8389107757) (lf 8389107757)) (node (lf 1827019) (lf 138004682096660) (lf 1827019) (lf 1827019)) (node (lf 1135041812513849524) (lf 7674674279463350894614) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 128105521225897) (lf 107214061174830) (lf 128105521225897) (lf 128105521225897)) (node (lf 15503909063) (lf 8855256902879259574312) (lf 15503909063) (lf 15503909063)) (node (lf 15906709733) (lf 138001997561926) (lf 15906709733) (lf 15906709733)) (node (lf 2089087) (lf 9002839861568947552294) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355786375) (lf 3359031) (lf 1071957873766629432) (lf 13355786375)) (node (lf 131953275027624) (lf 1135039058432458864) (lf 131953275027624) (lf 131953275027624)) (node (lf 14027415751) (lf 900819985864589366) (lf 14027415751) (lf 14027415751)) (node (lf 110016824881924623630630956) (lf 1153035862943596552) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14161207443) (lf 3211631) (lf 9076870070726705397868) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 963886874261880848) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 96766150270984) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363537) (lf 9076689875064563744782) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 88858040197222780681601030) (lf 1597504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17114325167) (lf 14227767360) (lf 17114325167) (lf 17114325167)) (node (lf 16980353229) (lf 1130504672680280102) (lf 16980353229) (lf 16980353229)) (node (lf 135805995245751) (lf 1153055655092715542) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 15772000427) (lf 1135006073083625524) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874309) (lf 8855355982071061905448) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449927751) (lf 138004682096728) (lf 7449927751) (lf 7449927751)) (node (lf 9408965512754617893054) (lf 9076734924254977064998) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1044942877501489220) (lf 1335429)) (node (lf 103915728511141) (lf 131954482479168) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 819749696624312364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047258153) (lf 140754334695542) (lf 7047258153) (lf 7047258153))) (node (node (lf 11342520455) (lf 3211591) (lf 8560226106682844512324) (lf 11342520455)) (node (lf 64324987297813) (lf 92363272028176) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978771065127054) (lf 954875276826345536) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9298226494919463764140) (lf 891789697939456012) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429905047) (lf 3416479) (lf 14429905047) (lf 14429905047)) (node (lf 101717040857256) (lf 95669054717996) (lf 101717040857256) (lf 101717040857256)) (node (lf 1108003719927611542) (lf 1130517865075179532) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 7986913395) (lf 17181310996) (lf 7986913395) (lf 7986913395))) (node (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115943860034904130) (lf 14227865684) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 876647) (lf 138004279984232) (lf 876647) (lf 876647)) (node (lf 7047159865) (lf 1153022670682914852) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 4630585349) (lf 3178773) (lf 130853695766616) (lf 4630585349)) (node (lf 61026049777679) (lf 954875276826345507) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 7379517380278345973806) (lf 59928820162629) (lf 59928820162629)) (node (lf 1049465172316979368) (lf 8560036922513145774088) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 42334217707533) (lf 3359063) (lf 9076843028238220197958) (lf 42334217707533)) (node (lf 1499191) (lf 954858784151683088) (lf 1499191) (lf 1499191)) (node (lf 16174948557) (lf 954873078608461896) (lf 16174948557) (lf 16174948557)) (node (lf 140203907735783) (lf 6789149494732342476814) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1351843) (lf 95668450738192) (lf 1351843) (lf 1351843)) (node (lf 1564851) (lf 112161863598126) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 140754333843470) (lf 761931) (lf 761931)) (node (lf 7852433461) (lf 7674584207470803320854) (lf 7852433461) (lf 7852433461))) (node (node (lf 97318121824393) (lf 810742501865848876) (lf 97318121824393) (lf 97318121824393)) (node (lf 8412670172895966150788) (lf 7822194198753371848744) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 140749836845083) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 14020088513050675347516) (lf 828759099599945766) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1543577607) (lf 3227943) (lf 1153029269094957112) (lf 1543577607)) (node (lf 7010555477762724118670) (lf 1135023667417153620) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 900818886352961588) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792478797) (lf 7305793433487435923464) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 95667109314694) (lf 3309923) (lf 1071984262045827160) (lf 95667109314694)) (node (lf 135802505339063) (lf 138546787123216) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327403610181) (lf 1080980466318442580) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856946257) (lf 7305739393590442262542) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 125906229469349) (lf 11678277678) (lf 125906229469349) (lf 125906229469349)) (node (lf 1548461) (lf 139650057355316) (lf 1548461) (lf 1548461)) (node (lf 2056395) (lf 1130494776001740822) (lf 2056395) (lf 2056395)) (node (lf 2023543) (lf 882787996242837526) (lf 2023543) (lf 2023543))) (node (node (lf 8560118009301034123428) (lf 1135002774548742190) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1646665) (lf 1080956277062369320) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 1130537660177088582) (lf 16443613413) (lf 16443613413)) (node (lf 141304358953199) (lf 882796792335859750) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 8707908139066776682552) (lf 11208417415)) (node (lf 7717953587) (lf 1144052856904466556) (lf 7717953587) (lf 7717953587)) (node (lf 16040730823) (lf 7527172402059630149686) (lf 16040730823) (lf 16040730823)) (node (lf 132507057873069) (lf 140746615881736) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46732801122309) (lf 3375473) (lf 1153055660998295662) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 138546787385360) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 1130511267736879112) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 1044913185855569934) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 88859811120685952352403462) (lf 13690830915) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1441187619047702584) (lf 16912449600) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6510338135) (lf 137999850078246) (lf 6510338135) (lf 6510338135)) (node (lf 135805189939383) (lf 7674593222366639472676) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1417261) (lf 963877534855512118) (lf 1417261) (lf 1417261)) (node (lf 57729259970569) (lf 954855486422417448) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1130533264412213352) (lf 6912794663) (lf 6912794663)) (node (lf 17249059068) (lf 1153049059096592422) (lf 17249059068) (lf 17249059068))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 1044943977013116998) (lf 1335431)) (node (lf 130304007577741) (lf 139651063988288) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249747592) (lf 7527172396562072010796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047028777) (lf 7305586267904576503816) (lf 7047028777) (lf 7047028777))) (node (node (lf 13490266249) (lf 3342663) (lf 1071964470836396100) (lf 13490266249)) (node (lf 101716973740197) (lf 963862685005709328) (lf 101716973740197) (lf 101716973740197)) (node (lf 62127843418185) (lf 963886874261880896) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856929839) (lf 9076861010750892507148) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1515671) (lf 3539325) (lf 1515671) (lf 1515671)) (node (lf 499739) (lf 109962706092076) (lf 499739) (lf 499739)) (node (lf 48934106603593) (lf 1130537656284774412) (lf 48934106603593) (lf 48934106603593)) (node (lf 16443662515) (lf 107758045659156) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727112241161) (lf 92369916002344) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 14362083414) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990885) (lf 138005219508342) (lf 1990885) (lf 1990885)) (node (lf 1693418338057388088) (lf 891802892078989348) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483200005) (lf 3293461) (lf 1099005864239333480) (lf 2483200005)) (node (lf 97318524510375) (lf 1080976071694614604) (lf 97318524510375) (lf 97318524510375)) (node (lf 100344827939109294114947140) (lf 900815587818078254) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 891809492369981448) (lf 7449976939) (lf 7449976939))) (node (node (lf 13758472331) (lf 3391835) (lf 1062963868517204048) (lf 13758472331)) (node (lf 65424767508503) (lf 954862082686615568) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 1135017065582428232) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 8560036925811680657422) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1351717) (lf 13086752784) (lf 1351717) (lf 1351717)) (node (lf 2056371) (lf 131953073193006) (lf 2056371) (lf 2056371)) (node (lf 778267) (lf 11812167700) (lf 778267) (lf 778267)) (node (lf 139104664576181) (lf 828759098526203926) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 128104447402121) (lf 918841537910636588) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217821732469624815622) (lf 7379481348182792060968) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 138001863344196) (lf 7047258181) (lf 7047258181)) (node (lf 141304224719085) (lf 1044931881714122790) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3457321) (lf 9076689898154307928120) (lf 2617368583)) (node (lf 8781505959783715618958) (lf 1144031964036055126) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793800333) (lf 900818887963639860) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722662957) (lf 1153029265873731592) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 44531361882121) (lf 3309929) (lf 1108015258624950360) (lf 44531361882121)) (node (lf 100617327796375) (lf 1080973869248479248) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726248130400632900) (lf 1144031961552781398) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1657386792662138960) (lf 9076626824669780443150) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 6641602578041397330052) (lf 12080144436) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592311) (lf 116560447045686) (lf 4362592311) (lf 4362592311)) (node (lf 6510321741) (lf 137998776336406) (lf 6510321741) (lf 6510321741)) (node (lf 8523800663) (lf 8560181045397803286550) (lf 8523800663) (lf 8523800663))) (node (node (lf 8560118009301034107016) (lf 98966985769012) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 40136939708425) (lf 7896107275837910876200) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547813) (lf 1130531063778312272) (lf 16443547813) (lf 16443547813)) (node (lf 141304358887615) (lf 8560181054193896308774) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1122313) (lf 3440961) (lf 1153051259327840312) (lf 1122313)) (node (lf 12148170899) (lf 12080021520) (lf 12148170899) (lf 12148170899)) (node (lf 16040730767) (lf 918834385984782390) (lf 16040730767) (lf 16040730767)) (node (lf 132507057823949) (lf 1153055654153191432) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10182981059645083369476) (lf 3506545) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3825655861) (lf 95668786282536) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 1130531058946473992) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 132507057660081) (lf 1153055654555844622) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 100616656707719) (lf 14228676692) (lf 100616656707719) (lf 100616656707719)) (node (lf 1597507) (lf 117661166649416) (lf 1597507) (lf 1597507)) (node (lf 17114587351) (lf 1130537658029604902) (lf 17114587351) (lf 17114587351)) (node (lf 1112522164304265398) (lf 828759099465728036) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 33538124849165) (lf 1080963977066709046) (lf 33538124849165) (lf 33538124849165)) (node (lf 57730333745161) (lf 1080956277062631464) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257831) (lf 140754334580840) (lf 15638257831) (lf 15638257831)) (node (lf 3162371) (lf 891813893100847160) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 155655) (lf 3285391) (lf 1071957878195994680) (lf 155655)) (node (lf 11068532865973856059404) (lf 109964249595968) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035271) (lf 7379481350381815316524) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 1130538762238869612) (lf 16577781927) (lf 16577781927))) (node (node (lf 40134926016521) (lf 3178821) (lf 1153056756886061112) (lf 40134926016521)) (node (lf 8929043885775664726162) (lf 14227767312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14966907023) (lf 1144014369366736950) (lf 14966907023) (lf 14966907023)) (node (lf 139104127590605) (lf 96766419206156) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252030384766599174) (lf 3449251) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4362543157) (lf 112161460944936) (lf 4362543157) (lf 4362543157)) (node (lf 135804653068487) (lf 140754333794312) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445818464107210014928) (lf 101166881374228) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 6715398561535624495238) (lf 1335392) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1614019) (lf 116561923440716) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 138001058758712) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 7986913337) (lf 1098975077108449316) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1335443) (lf 3162383) (lf 1044949474571255888) (lf 1335443)) (node (lf 8707655931444491223180) (lf 109964249792584) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679563) (lf 9298113870836938735660) (lf 1679563) (lf 1679563)) (node (lf 132506789388489) (lf 738665111585325064) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11476770955) (lf 3539277) (lf 1153051260133146692) (lf 11476770955)) (node (lf 134702591025317) (lf 918828887084204048) (lf 134702591025317) (lf 134702591025317)) (node (lf 62128917192777) (lf 138546787385408) (lf 62128917192777) (lf 62128917192777)) (node (lf 110621361578709332567834670) (lf 7305586271203111387150) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1810573) (lf 3506559) (lf 1810573) (lf 1810573)) (node (lf 1007679) (lf 131952938975276) (lf 1007679) (lf 1007679)) (node (lf 53332287332425) (lf 138000521609230) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007157) (lf 140751447654420) (lf 2007157) (lf 2007157))) (node (node (lf 10920940896786378440740) (lf 954870334661230632) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 125907571875973) (lf 16912449632) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892547) (lf 1130517868027969592) (lf 1892547) (lf 1892547)) (node (lf 1007723) (lf 9002947946860493013028) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13221568645) (lf 3178789) (lf 140753461706862) (lf 13221568645)) (node (lf 105015240155279) (lf 1144026466477916236) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082829) (lf 7527172397661583638574) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726059) (lf 140749300629512) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3473761) (lf 9003056057440805912656) (lf 1171471)) (node (lf 93696104730989123407855654) (lf 900819985864507408) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14295916691) (lf 9298113888429124780108) (lf 14295916691) (lf 14295916691)) (node (lf 17114718439) (lf 936845489046421518) (lf 17114718439) (lf 17114718439))) (node (node (lf 88255274378863047984037892) (lf 138549404860432) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8389140541) (lf 109963242962996) (lf 8389140541) (lf 8389140541)) (node (lf 1810635) (lf 16845045780) (lf 1810635) (lf 1810635)) (node (lf 134705544077493) (lf 1107982275423682582) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 128105521160357) (lf 810743601377476654) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 7379517376979811090472) (lf 127008023060679) (lf 127008023060679)) (node (lf 7852564549) (lf 1130538759554515012) (lf 7852564549) (lf 7852564549)) (node (lf 9445872513900345000124) (lf 7674674288259443916838) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9076734934150581715000) (lf 9597689991)) (node (lf 132503030833321) (lf 138551552344160) (lf 132503030833321) (lf 132503030833321)) (node (lf 8707854109071898132620) (lf 9371909858729212428340) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 59930162339885) (lf 936823495189987336) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1204243) (lf 3244397) (lf 140753998102616) (lf 1204243)) (node (lf 135802505322647) (lf 1080976068271767568) (lf 135802505322647) (lf 135802505322647)) (node (lf 1098999269653364932) (lf 1130481580922486792) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419363561) (lf 891790797451083790) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1368103) (lf 524323) (lf 1368103) (lf 1368103)) (node (lf 8523341871) (lf 139650191573046) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 1130517866685792292) (lf 14832804045) (lf 14832804045)) (node (lf 69826975031351) (lf 1044917583902081046) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7181033515) (lf 954862082686738484) (lf 7181033515) (lf 7181033515)) (node (lf 48933166964745) (lf 7822338313941447966760) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274567) (lf 140754334384208) (lf 7047274567) (lf 7047274567)) (node (lf 9445881521099734106302) (lf 936839987864404006) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 891820490170613828) (lf 1106053)) (node (lf 130304007577771) (lf 10939531328) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455598217) (lf 9297969755648862617644) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584161895) (lf 140754334629998) (lf 7584161895) (lf 7584161895))) (node (node (lf 9740205152082650513412) (lf 3293509) (lf 8781541999571487998020) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 16912449552) (lf 31339638464533) (lf 31339638464533)) (node (lf 999913480043151502) (lf 1080973869248479296) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 9298240007368016167084) (lf 1153022669072302092) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14429642899) (lf 3219847) (lf 14429642899) (lf 14429642899)) (node (lf 12416639157) (lf 131952670539816) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 138000521592844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445818464106941382832) (lf 127555160834068) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 8486322024707295297670) (lf 16107044931) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1613893) (lf 138552156323916) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 11811880987) (lf 843877) (lf 843877)) (node (lf 7852597337) (lf 828752497295687716) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 872488965) (lf 3457297) (lf 140751448440912) (lf 872488965)) (node (lf 1433647) (lf 1144024267454660680) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1135001672419639340) (lf 1663115) (lf 1663115)) (node (lf 1080992019110461640) (lf 6789149491433807593480) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 909820592747806859) (lf 3293521) (lf 1044943972181147718) (lf 909820592747806859)) (node (lf 1098979476296319140) (lf 1135001672419213328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12396716473473078755400) (lf 9298077857433082495048) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203907735787) (lf 9076473702282449567758) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 303139) (lf 548880) (lf 303139) (lf 303139)) (node (lf 1548467) (lf 100067235512366) (lf 1548467) (lf 1548467)) (node (lf 12691792317210438565960) (lf 1130531059349127182) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 8389566565) (lf 1108015258624950292) (lf 8389566565) (lf 8389566565))) (node (node (lf 101716168335525) (lf 1080971124227833896) (lf 101716168335525) (lf 101716168335525)) (node (lf 7822338331541218279556) (lf 139654889193596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 1130534360702631992) (lf 1925283) (lf 1925283)) (node (lf 2056427) (lf 1153049058962374692) (lf 2056427) (lf 2056427)))) (node (node (node (lf 882795696314450053) (lf 3326245) (lf 882806687940509752) (lf 882795696314450053)) (node (lf 131403384971431) (lf 1080980466318344259) (lf 131403384971431) (lf 131403384971431)) (node (lf 121510062301381) (lf 1144009971320225838) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613))) (node (node (lf 1215997189164187654) (lf 3162467) (lf 1153055658985029712) (lf 1215997189164187654)) (node (lf 101717107957927) (lf 116553870213136) (lf 101717107957927) (lf 101717107957927)) (node (lf 8929188018558074372242) (lf 1144026463994642508) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9372026984762366017710) (lf 1107982274886811662) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 95119098552453) (lf 13087604776) (lf 95119098552453) (lf 95119098552453)) (node (lf 12685058221) (lf 12080382004) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 138005084798996) (lf 2056415) (lf 2056415)) (node (lf 1103514964915290292) (lf 828744800714293270) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 128104984289417) (lf 954870335063883822) (lf 128104984289417) (lf 128104984289417)) (node (lf 14430036103) (lf 900812289283194920) (lf 14430036103) (lf 14430036103)) (node (lf 16443580645) (lf 1130531063107223622) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902529086) (lf 1153022670817132582) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 10134610055) (lf 3424567) (lf 1098979471933505592) (lf 10134610055)) (node (lf 131953275011240) (lf 1135039055815114819) (lf 131953275011240) (lf 131953275011240)) (node (lf 16040730827) (lf 918834384642506806) (lf 16040730827) (lf 16040730827)) (node (lf 110016382146554406048989228) (lf 1044909887320686600) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14161436819) (lf 3285391) (lf 9076897092324469669996) (lf 14161436819)) (node (lf 9076653869361651925142) (lf 116554675683344) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134155184283844) (lf 96766151057416) (lf 134155184283844) (lf 134155184283844)) (node (lf 141303419363505) (lf 936826793724870670) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88859811120685952419553314) (lf 13422362691) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 139650796011694) (lf 14362001472) (lf 139650796011694) (lf 139650796011694)) (node (lf 1810637) (lf 1130511269750145062) (lf 1810637) (lf 1810637)) (node (lf 140204310323415) (lf 792724804888477732) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 11745452171) (lf 1144013272338382900) (lf 11745452171) (lf 11745452171)) (node (lf 44535120437257) (lf 9298077839840896450600) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449927719) (lf 138005084799064) (lf 7449927719) (lf 7449927719)) (node (lf 141304359002353) (lf 1153035864956862502) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 140750643134532) (lf 1597573)) (node (lf 97318390243469) (lf 138549404860480) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 9297978762848117375020) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584161865) (lf 792710509358055432) (lf 7584161865) (lf 7584161865))) (node (node (lf 13490004103) (lf 3227975) (lf 1153035866970128452) (lf 13490004103)) (node (lf 93089501971846011145191444) (lf 900812289282998288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1071978770662473870) (lf 112156629106752) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 9298240007367613317292) (lf 1044912086343942156) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 118209782145171) (lf 3441021) (lf 118209782145171) (lf 118209782145171)) (node (lf 516157) (lf 98967589650476) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 137998105247756) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 111830139851395719213236274) (lf 1098979471933243412) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926090784102505085681668) (lf 131955623329876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 138004548419692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1693418338862825560) (lf 7674728330355460833316) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1409392645) (lf 3195157) (lf 134152230699096) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 954875284275494988) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535388872717) (lf 7896026214343152943150) (lf 44535388872717) (lf 44535388872717)) (node (lf 1080992019110232232) (lf 1153012773199069192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 9887652990688889487364) (lf 3490135) (lf 1153049061244076102) (lf 9887652990688889487364)) (node (lf 31339772796967) (lf 1135002771930857488) (lf 31339772796967) (lf 31339772796967)) (node (lf 16174948553) (lf 8855392028460266979400) (lf 16174948553) (lf 16174948553)) (node (lf 16175194343) (lf 7305658328797149446158) (lf 16175194343) (lf 16175194343))) (node (node (lf 1368227) (lf 98966985670672) (lf 1368227) (lf 1368227)) (node (lf 1564843) (lf 116559910174766) (lf 1564843) (lf 1564843)) (node (lf 761883) (lf 137998775795732) (lf 761883) (lf 761883)) (node (lf 68727329300533) (lf 792724803948953622) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 128104984289447) (lf 819749701120606252) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 774711501327269928) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 140754334187576) (lf 1876069) (lf 1876069)) (node (lf 14020088513050675216444) (lf 891809494383247398) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 2617319431) (lf 3260711) (lf 7674737348549831868472) (lf 2617319431)) (node (lf 8781505959783715651750) (lf 1144030864524427348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301325) (lf 954862082686713908) (lf 121510062301325) (lf 121510062301325)) (node (lf 68726792478765) (lf 7674728314962298044424) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9346855575561) (lf 3342691) (lf 1099005860212703320) (lf 9346855575561)) (node (lf 101717107859607) (lf 918844280247222288) (lf 101717107859607) (lf 101717107859607)) (node (lf 48933972254741) (lf 1135023662652194900) (lf 48933972254741) (lf 48933972254741)) (node (lf 62129856913489) (lf 7674674275065304383502) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 99517413499013) (lf 13087653934) (lf 99517413499013) (lf 99517413499013)) (node (lf 16980091053) (lf 12214337590) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967398977738) (lf 138000521674774) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 8523800691) (lf 1153029266813255702) (lf 8523800691) (lf 8523800691))) (node (node (lf 8560081976655523119240) (lf 1144009973803499566) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535120453701) (lf 1134999473396121640) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 1130538759688732742) (lf 15906676933) (lf 15906676933)) (node (lf 141304358953183) (lf 1153029267886997542) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 9003056044246666379320) (lf 13355901063)) (node (lf 3691405331) (lf 11274616848) (lf 3691405331) (lf 3691405331)) (node (lf 14027382927) (lf 7896107283534492270646) (lf 14027382927) (lf 14027382927)) (node (lf 139104127639757) (lf 9003056017858387312648) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1243022085866012676) (lf 3408241) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1515577) (lf 139646433230864) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 1130512367248523272) (lf 65426915254295) (lf 65426915254295)) (node (lf 132507057856689) (lf 1107963581578280974) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 100617059377319) (lf 13691805772) (lf 100617059377319) (lf 100617059377319)) (node (lf 175926223028284) (lf 17046683712) (lf 175926223028284) (lf 175926223028284)) (node (lf 8523620447) (lf 1130531060959739942) (lf 8523620447) (lf 8523620447)) (node (lf 1144050111280365782) (lf 747687704002871332) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 24741897609229) (lf 100066497658934) (lf 24741897609229) (lf 24741897609229)) (node (lf 57730333810761) (lf 8855392010868080934952) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040927463) (lf 1130534363923857512) (lf 16040927463) (lf 16040927463)) (node (lf 141304291885296) (lf 9076861025044543668262) (lf 141304291885296) (lf 141304291885296))))) (node (node (node (node (lf 1597575) (lf 3260681) (lf 1098987172541661254) (lf 1597575)) (node (lf 103915460010125) (lf 918844280247222307) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249731208) (lf 900814489917128748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 108807456308923179341512744) (lf 6125057697579801018376) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 900812293645844612) (lf 3457353) (lf 1107993268392230980) (lf 900812293645844612)) (node (lf 134702591025331) (lf 92365419511824) (lf 134702591025331) (lf 134702591025331)) (node (lf 44535388905489) (lf 116554675683392) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129856897071) (lf 96766552866830) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 12416376969) (lf 3359103) (lf 12416376969) (lf 12416376969)) (node (lf 1007677) (lf 112161729380396) (lf 1007677) (lf 1007677)) (node (lf 5973401685) (lf 1130538755796418572) (lf 5973401685) (lf 5973401685)) (node (lf 16577880275) (lf 140750642249748) (lf 16577880275) (lf 16577880275))) (node (node (lf 31338833158153) (lf 900812295390167080) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 131955757547606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1876163) (lf 17181311003) (lf 1876163) (lf 1876163)) (node (lf 1693417238545760312) (lf 936838888352776228) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 1108013063494090856) (lf 4630683653)) (node (lf 97318524510351) (lf 1080976068271767619) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344237589254090412032012) (lf 918829986595995694) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449960523) (lf 936845488643768328) (lf 7449960523) (lf 7449960523))) (node (node (lf 11610988677) (lf 3318163) (lf 1071971067906162768) (lf 11610988677)) (node (lf 30239992635415) (lf 98962489376784) (lf 30239992635415) (lf 30239992635415)) (node (lf 5839167571) (lf 1144024264971386952) (lf 5839167571) (lf 5839167571)) (node (lf 16175194287) (lf 9076545759876487626766) (lf 16175194287) (lf 16175194287))) (node (node (lf 29140078370853) (lf 109962102112272) (lf 29140078370853) (lf 29140078370853)) (node (lf 2056363) (lf 138550143057966) (lf 2056363) (lf 2056363)) (node (lf 680011) (lf 16845766676) (lf 680011) (lf 680011)) (node (lf 134706483601589) (lf 891809493309505558) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 101716705222821) (lf 94568939520044) (lf 101716705222821) (lf 101716705222821)) (node (lf 12027736550504384708614) (lf 783718700582027304) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7047258149) (lf 1130531062973005892) (lf 7047258149) (lf 7047258149)) (node (lf 141304224719069) (lf 1098975077242667046) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764852231) (lf 3522857) (lf 1153030368606601272) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 131952334995552) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886822541) (lf 918833286473154612) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930637) (lf 7674737322161552801800) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224988445433233416) (lf 3342697) (lf 140753326932056) (lf 1224988445433233416)) (node (lf 135801968418983) (lf 1135017065582231568) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762089264516544363790356) (lf 1135039055815114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792527921232) (lf 1153022669206519822) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 8412526040113757855906) (lf 13087703092) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 8389402717) (lf 1130531059885998102) (lf 8389402717) (lf 8389402717)) (node (lf 8523800631) (lf 1153030366324899862) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400875) (lf 900818892459933748) (lf 1400875) (lf 1400875)) (node (lf 48933703852103) (lf 900812290893873192) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369543845) (lf 1130533262801600592) (lf 15369543845) (lf 15369543845)) (node (lf 141304358756543) (lf 8707755006783841157158) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 22541129293831) (lf 3473729) (lf 9003083065844430651448) (lf 22541129293831)) (node (lf 16308936883) (lf 12214255632) (lf 16308936883) (lf 16308936883)) (node (lf 16040681671) (lf 954863183003811894) (lf 16040681671) (lf 16040681671)) (node (lf 132507057823917) (lf 792711609138135052) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243039680132456452) (lf 3539313) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 35737953558569) (lf 98967321215016) (lf 35737953558569) (lf 35737953558569)) (node (lf 103367511432038939215151126) (lf 1130533257969762312) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141303419314385) (lf 936838887815544852) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 127004935774343) (lf 14362632278) (lf 127004935774343) (lf 127004935774343)) (node (lf 565315) (lf 13422559304) (lf 565315) (lf 565315)) (node (lf 2089183) (lf 1130538757541249062) (lf 2089183) (lf 2089183)) (node (lf 1144050110474928310) (lf 891809494249029668) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 59926403915789) (lf 1080963973643788342) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877828) (lf 1134999473396383784) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577847527) (lf 1130534364192292972) (lf 16577847527) (lf 16577847527)) (node (lf 3187075) (lf 936849889374634040) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p41646 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4541e984011da63b8c3ca8ee085bb3b6c767805300a2113c16e817708ee18241c4811507a612dc2008d2b04820d54137444f9d9e18240288137031a099476d8477071202c4029807d08da11cc40383d31fbe140c2274edb9d9e11dc3048137071201448b483d308da12dc76d9151031606b41c780b100fa0144086804f005602bc0f5826a9db71824028838922d20f4c203847700120ba416b80531db63b7277cc4d7100622241cd4edd9df23bdc3ca8edca2d33b3c058805122d204548a85169878204548b44edb9db63bd43c58ed89db71e343c48eda8fdb1eac3f64ecf80a618241c480511d9e0f4c08e91729d9f0f0408e8ecea0af415c3ca90a8a2eb0e1c8ba5185870e04d4026802aa2ef130c2ab5175876a12cc1d94ee780b2014c028811d1daa3b9c8ba9177031945d602c8053036e45d28c1c5d708b60ed28c0c5670aad45fe20183d30a1a1e348165171921e20da8a5c1dd009a120424380d1229600aa475c90d11d53c0623684730a06155a403c47308da090c1c484011a56201c07580ed1e020902227d171089e12ea8bec5df009a0ec28bcc83701ed45be45f888ea2cb1c0c8824ea188ee3a82282c05700b2014408e916f22ca45e406a8021004610bc23d8119216a35c47ed8fc50f2a3f74381878d1fc63f9428287fb22f715c42ab50b580a2063c30385fd20bb4174857905b0f1a42d2858c90f1091417685890590f124172858c7950f1642c28bcc05700b2014c0288eb71dce3b5409b818f22ef17f48bac7951dd1459602b805300a20e248a884771d763ad43ca8ebd080e45928b7c05700b2014c028916f1f6e3ff480d8137031e17f43ca901ca2df454423b8eb2a2d71c643be4eb9826e18240c681b70366213e7568ea5101f1e5475540f9901e213a004c00901ba015c02c811d01f23ae48b7916b1fb145be06e805700a601441c4916f1f8e3f9c3ca8fe90bf60f4c286878d1fd945be02881370486182476b8eef031a06dc3ca8ef09d730e3c06e805700a601f40288417083e0f048b78eb91ae6091c11f8487090204648a5c0eb01da0d04780c1290aad03e608e8009010202c402b805901f245a48b58f011fb63f1426b87951fba1c0c0058007000212ec218914aa2d701640298051026e090c76a8ee70f2a3ba42fe81b7031945a608e838f00ae014c03e8051071211b423b8fdf1d6a3aec3ca8ebd22cb17ec1e9850d0f1a3afa7efc389026e08f4304818d07a606b4087804f1ee702bc01540f9823a03e40044807826e08f48b480af035a013c01540f9896e0e3c04080b100ae016403e80510016001c0009165083645bc7808fdb09ae03e441d8807111a0e5c1cd843b0b963f7c8b58f73043209ba8b2c05700a60144236847708e60f04203811901d603b48b885490252090475a8ebb0f2a3af2120c241047a0d02004c0dd00aa0164029916501ba020408e80091e17015c02c80510016001c00090191f723c2c7ff9025026e182426b818d0f2a409c0d891611f01002608e808100ae0164028800b000e00040048ecf1f6e3ff4784901b026e135c3ca901d0bfa06340d88f7f22c3172c147914da29a0e6a767c05700a601441c484771d663b04764860907a614343c68ece8013047403f808100b2014c8b9800922c145ce23b84071d823b243ca8eca801302d400451718aae0ccc0954ea99d52090c79d51618016001c0008f0922c2406a8b7c1b722d145b6300860904ad45a609b9168a2d7101c0e18f72a2d306342fe86090835459e095854906813b3602a805700a601f40288009078612dc203847708ea3a8c7598ecd04b6047409b818d03e207a40ee85d90d2100261c7805700b201f40288009000e00047db81371e12106c80d85fd09ae063407c81b110763dfc40385cb1096051a8b2cf4122c73cfc23b8ea2a2c3135c8a5c0f922960e5a8afc6070319457609b818ea2b716ac3a5515983d2096a8abc56709d1455689e8588a2a71eac2bf86cd0fd5454609b8609031d453e2de85c30dbd13be2b584eea29b03f48a5c88d229323bc41d48e79206239a8a3c7190e9144d689a852ea28b1ea43e45143921e22228a0c609031944fe4738903111522d649088b490c32454430513da1fe230a45bc8cb116d44ee00580090002172c1cc81492273223c45f884ca26f15b423451359112243c45c50f98b2e43e444347e78f561f9a899c889121e236a898c73306961eda897c619027e3e12896c6430d1d23d647a86da90d721ac4838916923f07a412b46398b321de231bc6370b3218e247cc5ff0ef123d648f892111e9205640a88f8a25743f448851298676097a893c13902760d02892c1e90451448e3d483570d161f2a883c35d220d448640a882f01c1447e8858372a23b031c418c88101c2205e40b8830a23705341a78222a23321ec434c91510d1445e1c5838d0aad138628f84bf09c1445625f84fe91ef23dc36f51138cc2081a888c27b221f07a41a78340a21b1e84183873306e61ed4885d0ff10f544260a6826c986b0d7c1ae8c34a20f09cc1645105839a09b2494c847119f2434428488392520dcc40cc81911051ffe3ff88cf0b2d219e4908866a207130c27551018db61ee447bc8f721ff245448950fd9242247a87dc34f044943e648688ce8b1b0ddc1bdc91f124221e21bcc37b062e0de22c5c58d0a62162a87bc42d0919) (ReplayFast.packedGroup 6 0x46f602a810b000a023a8ddc035011d46e616291aaa36f00cc0178e80a36b0e041de8109233222628d9c5f109f20ef2179c8bf10410bc6178833505e546c602190e2a35f173c31a4ee5825e3b928d6c74904fe1a5a8d5c131233d46a642a91a7920620a28d2c1310332468e0b891a19f8e023a8cfc5e900c205ca8cec13101d20ae40b9810b2337215c8ccc8ef10850ace0a982af85660cbc15751978af60f04287514180f245028cac56b09d5464e2bf86bb0fc9454e1b69152a32310342e8862e981f0d1c1a18345181d463e2a4854306d61fa23a9c135009205723a6c427091d1a5e3a9859d0e991a4e34b859b0d2546363d08565016a3afc334820723172464431c8fb10c546263998735194502b624a848d015a0352432c88510c9461e46c890d1126407a8bfc1e1047545e62ef8164a2e71c643a551698e32176c3a5516386d20baa8b0c83308822214453514ba17e42ec36990bca27721dc46f4fd9921a224c7f641478bce17a47ec4039825e00e40ff8146a203029406a50e3814a0312864c7ab0f521fd23bfc7190e9d1dee3bd85a50efd241e09b818f8c0e063a43ac32b110a21d2437c90710dd430e2ff87d50ef142d63bc877705d21442838c2db0a213a862628724909f213c75041eb827207ac01550678faa1b3a82ecfed20af3d7c0484f6180b23d8281fc2bb02e5408600e85b4a03f17d47f6c38107753fae7f587910f1e41c27f5d0830f2a438a7f1c24b04d93f861c0806507793f7e13d83409fbb04dc30185b49fa705cc7e3c8cf10352b0e0338ee2957b3f1c561873115793f1e399873515e13f16046884990923dfe487881c9ec7233c46c48af917e22ba7b0c381077602347afc893121a206a7aecd9b122f1e0c6ce48b389ba245c48388b29eb31e848804f4d8d9a03542474f4b808e0eca79fc5b50f5a1c7c2ab4f3b8bee18c2785c32b10f22484438491386be0dca408c9131022230c2c34f09922e24163cd881390262412781c55f0f653bce1bf83989de324344494eef85762f1a776c12f028d1ed63d087b48f671e843d94eeb8f420d2c3da4ee78f5a3b9a774c37f0b7a0fb41cc4ee78e36155a772c28f0b7e00f40a44ee383d202ac06a4ed58e8a1f1a29ac5350b0d3b3e2b3839f08c53b363d5857d0ee61fa2227c35f089d3b163a0873b0b693afe1a686690f713af61a3855f0aea3ae62c4853586ee111646488cb11011106220853508893ade2b2865f22011f262b687c89d5f10b43d7857f0d821fac19b864c9d5b1ea43e387c90e3217542da4eab826a01142ee82a7038a058a401c81d001a200c4004ea98152111c0624ea78b121f4c752d0fd11813a8681890030f1a40fa427c84f20021e2c81c484f8f2a1e24805483d86da1fb2407c5d107590b9e09b82d703760632004c5bf028d001e00380550012016402880571e723cfc0298ea704863ad47ae80dd1eb20b9c0d98f4b0f2a3d6a173c2e71ebd202e1b587e685cf1c141364009800e037402a805700a601440048f411e763aa409b86091d6a062c7b181b31e9a1e547b04251901620f2004c00700aa015c0298ea10c1204dc003805500a6014400482511d6a062c0d98477109d0946004800700aa014c02882431d7205dc0408ead101e3a9416c8eaf0f123aaa040c703080e18da004c00700aa01640299162800f037402b805900a6001c0048ee520323f6412180511d6a42ac08e90568013001c02b805900a6020475b8fb700a2002475f825101aa02ac7ed8ebd0f1a0b9c7f14ebf86d208fc7ed8ebd84a235c43c687951fc63f747f282e10e061fec1ac83408a0b138c272855684a304747e24009800e015c02c80811f6e04747e285051fb61e343ca87931fc63f747f085f90e06173c3178009081a3f42040c00700b2014c0408ec504a20b5c1748ed51dda1e2c3c38ee91dd61c0c2fe81b705b90946003805900a6020476281371dcd0206003805900a20204128824301aa008408e811905d2014482e8eb5826e17f40db818a84a302040038059023a3ff480d87950f1a1e4c80e9021203e17f4174916a8103001c02c8eb5026e001c03f808100b2014408e81151e123ff480d87950f264074811901f0bfa1bfc2e7818d031e18bc0d88251081a3dfc807828f227610c421d80b51d993ad61218137023a045485a424d8156093406a42dd8b9e18c2003c2dd07120374040805700a2002c0038001023a3b3c75a8f031f8e3f9c3c687950f263fb47f48fef1fd6143430287010b9e0f4c318840303863f4c7ba84d722c13aee14183409d6b047416e805700a6014423b8eb51d761e343ca8ebf1d7a143476ec389080e17ec1e94ed784f60bb2767c2dd01ba015c0298eb308ee3ee2227c34706ed0b7676782e905ae113c16e80dd00a63b7476b8ef30f1a3bba76ec609026e0144121818b036e3b4a76dc80322f13b4e769906120c61e248334ed39da642ec3c690c89da71e543c590c29d9f113c16e8609026e0374029805122a2063412181b703663b5c77887951ddd113e16e80dd1d9e0b7406e844f2022014c7638609026e0e2403e805122a206341268251023a3ffc812917f023a36341c4914a889f037416e844f1d9f0b5c1748fff205a1e34812444f85ba0374040811d1e150b76304813700a6014476784771db60b748a8818b05ae06dc227480783ea09aa227c38900a2)) (q (ReplayFast.packedGroup 6 0xb9e2f68fec81233e841738091032216dc7c090570bf648f43188f970dee170c7d15057a3e6415c7ba91f91f3547168e2885aa3f33ea402b8f9f23b2224c486881b00ae48c28f9c09120ae3dd47c081991f1a015c0c885b70b22163c2fc92370c6a3e8c2e085c31f4e3e5c2018f9f1f36488c8b584f124560ef282bc0910bfa47e47cf43b980b24762048c5930b1e0ee482b91fb1f5247cc7ba80570122208445f885902e60aec90c51fd8e3a0d028fdc58f0772415c7cf859323e63dd402b8091103a208448788bf111221640b982b5241648047c6850d1fa63cd28f9d0570bf60ee42db8f8120bb06dc37b863085cb0b7c1728340a0af3e6c02c858f20b90ee62db85930b1e3e8c2e085c31f4e3e5c1dc923d20ae3ea48f9805723923dd28f9c091104222fc42c91c91eea05cc15d91f2a0af17ec1c3840307a615ec317923d1ace14342808f3500aa415c7ba8fd323e748447c650578e320e1c09b81b7238210b435885570e1a13948fd43b99f360ee42fc9056877301647d185c11f4e3e7c000882310ee22748ec8fa90e3216442c78823104221dc45f889d10b20ef48f984f109ea47f47ba42e79f420b9c1dc522d880618ca90bc05524710b9e17385cd032248b42fd9216a45b0b9c91b8fa9245a3e6a920c90f11a2165a91fc5cd0322485a91bc5cd032217e490b5233826e0632173c2e70bf606447cf923d1f2e00d491f8f7500ae48cc31885cf246e3e9a91fc2e71f3e17ec8fc523d8bf6100c91dc5d10c6947e609b819103163e041218eb100a647e42e885cf1f2e3e9c91cc035246f472c7bf808aa3f347e47d552358c6e48ce9128f809053000c06642e79f3620a47c682e70bf23ea4916c0591f3e4764915c893121a206c91842e79f463e7c0c88f8100b248ac1738f750bea488c0988059245a48c68e6808aa45f1f3436886eb1f4a18f4352522d87022074411890f10ee234444e91df23e20ef2911c2b500b2488c79a82db24573ea48ec8893121a206c04580351f2e1744913522380b20e0427a9223077948a644a901ea44f18c4912c7011f55477e2ce87130c62165c37591de85cf01641c081370bfa0b9c0c68f35056a0b647d491b309f2488e4498899121a23bc40d88430116001408548299f3601641c0819103323dd47c081370bfa062c8c38243045e3e9475885ed0776224c44b890d1206206c41480cd0006022a90ccf8d2417482c2fd85cd243148860988057207f17cc81f40938c861a42000c0910002024a90fc4030c5d487616c818ca4370dfc01a839aa43348443185217a41618c290ac7190f7a1d22905c6f31f5547f63be82e91e690ee67d083b91f3e47f47ba805724163e340489213903a243c44492130806483c7cb52138bf6483c7cb85d10c6a48460e68f80a41f0dfc01a920d8736135c77f520b9f3e015c0489209903a243c4448821117e216402b878d0f263eac7d48fa70e32173c90382b5057248042868f34a40f04c42fd81730bde3e9437387d50c5e0f043bb51fd9f3e17ec09b91fd1f1a0b9c0dd8f35031a015415a82d901223ea440d84f7121a20fc902c10b01d23bfa901c1f1068148062fd838907a61df420187191f2e47fc7d34f7f9efe22228ffc03523951dfe01a839b239613447d385cf0efd47f67cf87931f563e9c2e791f91f0147ee3df874887730ee47d051f98bfa06dc3808630a3ef04c42fa8172a3eb17f41734fd382620ae47e98090a3e70e0409885f502e60ef415a91f189e21df282bcf9b1f3e01647d4905723b147be44d91dd02e10ee67cd83b91eea016404891eb904621dc44e901ea3bf18f47d243b99f3601647cf8091104621dc44e91d91f5217f409b83b91e6a0ba48e4818ca3b30e042f884f307790ee61c084f50771461e1228eb4828f01448c38e2500da01a403580671f363cd47ba81471d6247641f28f9ea3b3477c7cf8131070213d41de889b117e216446e81710c3e08d436891d8a30f461c03e91eb032206940ce8f8d1f023dd403c860d003a003c00f8d671f3e10743c4878f1f523e9c7d587190c0e0b642ed90c3031247041d8823d085219328f5d1eb23db0ff47cf51eb9f4601448f6807900ee3dd479a85e91dfe00c48f551d99f4a47647d551eda39a3e6c2f3805123d3471c04751e1921a206c0475187a30e3e5c71283f500a2478403c8f75033a47a28f5c08f1f56208c4108877117e237c42c861f0da21b4c8ec8fa4a3d300d41bf808f1df33e7c77f8ef91039479e10d820d068147868f08f8d023a3e6c2f391871f2e38941fa803500a23cd48f2c37f1f3e3bfc27a84d7077a0e6c8f1d143112947863ca8f9ea30f3e5c8c3803f1dfd461e7cb806d1f3601ac7ba80691e6a051c7d18051230e477e0cd81211f19477645f8858a3b71534230518787b6461c09883db06fe187c36886d31f4a3eac8ec885310b6243c43b88d1111222741cc83bd2366194c2788fa90b2e17fc3ea87130eed47660988173237205c415a8fa9045e17fc3ea90c30b561b3a8ebc21d018a10c422f8f97006a0e628eac00f003216e48ea51d3843a474a8eacfa30b7a08747cb91d388be03128e8cfed239f3bc446c51cd80623bfa8e5c37f0b8e13541cd51c9836e3e028e3c823238b21dc44e8fec9e970e041dc4517871210147a545158a2a152c28b51c38986144a8e0c7190bb616d28dfc4d70735) (q (ReplayFast.packedGroup 6 0x17d41c08f9f09ea0ef4449890d103648c444c88ef1086225448788371dfe00c4074810b056a0c5414480f6a46306448fd522fa3d6014403a8f35037617f47cd8f9f246213d47c086eb1f4a3bfc2f680e923694816018922ea3d73e6c8f5806b1eea17d47c680691e6a0ae41c08051240920ee27a883a908b21dc422522fa45e022a91bc58f1fd948be4118877113a3d2a8f5ce251f36014409180751eea3e340cc91ea90770e0441d521786a60aa241dc199107548362e885cf1f2e485c7d3483b8bea48343bfc2b923ed01fe7d0807f1c4a1dfc09085fb08163e7c90c86350b9e48ba3bfc07f1c4a3e840908f9b0efe20ea917cf8d24171e4c7d3477f9f1a1dfc7cf920b1f011dfe031877ea45304dc8a05219839e3e02400c065100148167cf84f5077a2264477884324090ece1c383b2a41b47741de520b8f261e347d58fa71f521c048e6c5cf236f17e4318505d8aa215342874ef9867609523bfc381032206f47ba81310bea0ae43bf8172907f22244878065245120ee08d8f348eff216c43b889d077a13d47cf4593882248ea2c8c03f09ae03a41cd810b110e0246486883e80ff3e8404885930b2201fc9058fa30b863e5c908923c8b273e342c8807f0b26066441d45938efe01fc2c8905d1e6a164c7d491cd011e208445f8859010a20ea2c9d1cd0bf60e242c9858f0a1a0f4c2018f970b8e3e9c38c877d056a0ba47ba80571df1417603f8591239a01540478821117e21648a6883b9eea3e042fd85b7036e417491e883aa29b164c2c79057857205ca81fc3870096486241dd0571f45164641d903f1eea06647c68f9b00b23e7c2c88fa923b213cc08e88991dfe3cd447780e9058a210c08545919f02064402c807f0b6e16442c785f9246e18c47d185c11f4e1c6408e8f3509ea0ef444d8899117e23bc4788843023a3cd42fc922f1dfe1de407482b5021543e611786a8a0af170c7cb503f9f3620ec7c0805920ad20ee7cd91cd00b201fc2c791e8900347648ee808485bf109c2494085826240fa03fc2df032201fc04288011d02035c9248f811d623dd409881991f1a20ec2fd923d1f2e3e7c1bf914d056a48347d485f3236e08bc12581751f4a214c87c890f0c62222437b839908763e8a8dbc37f04da1bdc7d1843b073244fc8db520d8262064491b920f1f46223c21d88bf11d221648db822f049605d42f78fa4a36f09b413486d10dd607d47d291058c7a19ba41dc8011d023e0416f92491eea06647c68131010a01fc0c88f9b0bea20ec15a91b7045e05d442d8877113a490a41dc381062a0a2408e8f9f1dfe3cd427a80e9077a3b6c44a480185be021403f8191220a3dd40cc8f8d1f02200441d920ca1f30dfc2e785cd1f4e3e8c38a91cb0c7a43e2906cf9f1eea3ea42f9923d1f2e0dfc098914d056a46dc117817510a6243c906514d86fe0c54144811d1f3e3bfc79a80e909ae45328dbd22504d920ee16f8191100248f47cb837f0bf644147ba8f8103323e34042807f1ace48dc7d18f9f241e223c44688bf11de235442c88f1107648fc75886a70c6209bc2e78fa709aa477c18a8289023a3bfc8db8f34a3bf0b4416a91e68d4f04c436886eb1f4a17bc11a863d23be05d435382b50f9a1de291fcf9f247a3e5c0989101045e092c7d285ef02ea0ad418a8289023a3bfc79a80e909ae03f2400c2df220a021403f88011f3547962e8863090033dd42fa83811f0206647c68131032204747cf8eff1e6a03a427a91e5077a3e5c44a889b11321744025890f117e23bc4688889100223c4421800d0216028415a82c523ae3ea47d185f923be18c49178778a47303a408551b781d203f2882c2df032204dc2fe818b031a0da47c0823d1f3e46dc6b39239059e44141a052399f521e347c651b78bfa04dc0c8818b047a06346b382e5220b086c912826ea0af461c7d285fd026e06440c5822f00fa3e6c91f90570bda48e47d142df85be1dfe02b8053248e3dd216fc2df1f521dfc7ba9105236e492c79a91a10be604c40b982bb023a3e32926c1cd2347489431b51058efe3dd416f8fa9239a468c7588f81234217cc098817102e608bc11a82bb1f4a3e343759104a347473416f8fa90efe3dd42f98131220208bc8d1524b8be604c41628ef9a34205ca3bfd1cd0efe3be47cd445d87121744025840307620ecc22e802b098e155a924c0d7248f3e049228eb09df33e0404781b7247a3e5c1bf8ef8a41b2224906524584863ad23bfd1cd0efd490e02c901ea4570e0416291b323ee47768ee889a8eff0b7c7d480590efe48aa91cc89b0c7a22fc47886a90da248c631886370ba2105a915c5f11fd9486622f83b0a413015404742df85be3dd490c8f9b24120e242fc8d67005a00d48db8f970ba2100c1e983b10a02141c909c45d0896155a904cf9f00ae48249098f8ca4133e7c02b9209011d487e2e8921ea44714042ab5213a426023a90cc2df1eea015c8f5d1eb00ae47ea900c57b0aad47ee8e6808ea3f3015c8f0d01f0eff478444942df8bf2359c09b91f91f363e7c8e4818b031a48f416f82e91f2e3cd41bf803500aa023c40e890f11121dfc8e5839b1f4e13447c085cf0e321d241a98240a3f304dc2fc80592392063415a82e91e6a47ec04780051f3e13d4085884311de22648fc51fb80b2208c43b889d23f3415c7c051f38bda1aa282bd1871f4a) (ReplayFast.packedGroup 6 0x221441948a59196232243bc8cb1149203643b880c904721dc4114809917e202244dc8bf1135228e47d88a2913f23ec44f485d91f62172417c8fb105d201648a88048657245419548a1922a2282320c9210c811506490854090db248443648ad920622b2412c90f10491ff648687fc8e2f240438b464191c219022cbc8d70b2d22ee46a859690e7234c2cb454191761502402c8bd0a810cae439832a801b201400647fd8ffa0032404c80900192036406800c85cf017c173518380ca47da1dcc3e7077145e609a91789d431eb475040398b8a00e28bec7ab2325407e032901e8f931ea43e44ee583423b928afc3872305203e1c3880e849b01c412647258f5a1c920f9c13903e51f963d587e48fd31eac3f447eb8f561faa0c5c1370315062609b818882cb04d40b24163826a058a0afc13502bd058609a8160830f04dc0c343af870e0eba1dac387076919363d7864c8f8f1ea43e347c58f521f123e1c7a90f850f4e1c483d2850f04ec14344cf871a133a0aec13502b91f2e3d487ca87630e1c1d843ad870e0eb2712c0751c4945462bf920691a31814468514180ea47d2891c07124893b361b58ecca22301e48a850c3870e45f282bc56d224540fe22983b09f570cec19b82ec9f53130c287422d80d604dc0da82430315089e113833104593e9e2a3849289c7011c1c485db0a2e0ec427284e309293e96035809e9f471afc3854f9f80c204c491c919b233d3e6e1f891be9f2f00fc8df4f8d8bae40fa7c0c369222106e603581b911bd216e43b885a9eeb066c82b4399807602d41cc4f6381aa09a4880826d01561bec1154f35884e119a77fc5ff23ad3ac67b1861e9d03190c87b407fa49a048403f4e25826e0ba48af43bba39e187a0a3c5510a3101fe03f8e25077606440d28f8d028e01649078f9a91df15ec289414787760644712807f034a3e340ce8f75028e01e446f8fa90f123e7a444c22f0199051e03f8e25077606947c6811d028d210e09b82d90c0e06220a3cf35028e3bfa0c6c137031a062c1678240828f01fc7128f9b077606747ba8137034a3e340c88f81108601c40a38fa905b2181c9248188828f01fc71283bb033a3dd40388eb1001e0fa41c091b309f22254902890f01ae22240a38e8090873894074807f1f360fa41c083bb033a3dd409b81a51f1a06447c088df1f5246cc27c889911de210c08582b52486063246fc13724150eee712807f23da0eea458c4dd1127230c41bc91511610eee71288df1eea015c7128f9f0776224c278807f0f121e3c7d48fa71f56143479a88371dfd237e449924d1f3e3e040d99140906f1c6403f8031243a488c074881d10460ad448788772186222441b88df1f4a17948df8f9723f63e8c2dc86d30c3d47ee2ed92150f7a13448b4828901f946fe1bf85bd237d224e1dd84f11c4a01fc7cd83810bce01641de922f112546ae0d9920c90433d7c90e43bba49a3e7c712807f0f121e3c7d48fa724a23dd42f4805710423cd416d916b0c0a3e6c1c08eff07764872410c07f0f123ea43c78fa724a23dd402b91fb00fe49447ba85e91046208443b88bf113a21648d582b522d618147cd921187024842928c60705b245aa927cee70aae03b4267524d9f3e3e343ca807ea497136c1cdc37f073505ce0988172a0af04c42f49056a4930914248524786a60d02921c1870c06090c24851ef82620b9c11a91eea46b179c8e343bb904621dc1dd51d78faa1dda8eac0d701190eee44e83ba831f01d409b82e9031d051e7c08e2500fe00648ea91d7028d489e2ea9214a44b179c7f6522380aa48741689238a41b04dc906514180fe04dc8a082d90f123ea290ec031011d4866068802aa42313d41de520f80ae483c09b8f74a41f015c02a8f751e6a483616b9140a3a3179c8e8520b8c0e487289dc8232276187a903c6cd10793e867bf808e8a0f141c911488f90b6165c43b88d680ff01fc7d0888f07aa48d2447cfa12422223a8f5c4870aad23461c480770a1a0f4a414c82901111aa6354859711da243c46851c9839e1c04319519d80c246728d1c56709d5359e0e78d66911f3e347cf920b111e3e842fd807f07aa468c2e792190c69468e8d18e251f42223c03f8f9f07e63e5c91e921f244a074a753c5771d4d468e447807f07aa3e842fd8f8d234606f431a85cf1f4e1e4c7cf51a39c4a3e7c4478fa100fe0fcc7cb91c92479359e375863291cb243c4724495884e155a248c4910a9a1252479c0cd104f2434413488f9f3601fc1ea8fa11f3e0f9c7128f81039e468a438c6a910a3216c43b88f28d4f15fc88b42d5924221c419542d1908623bc40f407f9f4201fc8f5885100e63ac40368e2500ee3cd403c8f750bf601447cf8f81039a48f47cb924d07920b447d482c509ee489c1bf85b70b223bfa168c37f039a0b4437b8fa30b86483c4478889121e22fc42988ed11aa1a9a168c1cd1ace18c42ce920d0efa035c16882d51d02479c137485180f201b4712807700a23dd47c681991e6a0ae47c088510be617bc7d48fa50dd63e7c90f8f97006a023c40e8821121e22fc444885923963e9c7d585cf0e32481a90fc5fb243d21460cc82b9026205cc428922f921a206c8fd51eb80fe47ac090922ea47f03a426b803f01f948be7d0922f00fd48ee1a782b0a4631c643bb522fa3d604749178f7523d6014479a8e251f36)))) (q (q (ReplayFast.packedGroup 6 0x497e035903f0af6046c92f8512a4db085c0b05267823649b4874927321ba49dc7978f6b24ce42e403685fb081649bc1e9809f214a15ec02284d70a263ec42618bdb0242064c83d52679e5e437493b822d1df601742fa921109ea22648cc92390572499a936d0dd24da066c0cb907b25023ec2936d0dd24da08b477d8f2f24ee49cc93f8fb121ba4a06755878f21dd49fe2f4805d007a16fc93f800903ea4a0446c88cf02e208bc13452818c3e1b44137527f8bd2211c85888cf11b605c430f822f0da209b293dc1491f6149e6022815ca4ef49e486683d5045a3bec02e8f2f21ba49dc87483e50bd20fc485c90a500da011c04f81910396070483d8fb11dca211c4678171046a11d48765277a1ba49e486683d5045a3bec02e81311e5e073c381927b214a0f6485c806d0bf6027c31980450086173c7d88e9d21de0a540519277216b00fc1bf80e9216a48fa93dd279219a1c0c0e783d5045a3bec02e81311e5e011c2e8926f11f618cc03680691d3a178c85c8f6b014600dc1c080e909ea203444e83bea4f30f54116849921ba0fdc1ef83eb21d242e4852806d1fa6174491888e10af60b7a935c57b0a1d48ae37790f2a3c701b4205809e845b3cbc033922b032208b4852926f21d2011c04f84052172437493583d502363dac03184f5242222648cc9239056a048483d819b1fee090c0c3422d845a499a7f1c4d7107e0e6a116d27f07aa48ac0c880671c0e49ec7d8804524f243a47f1926b03363a747fb822d04861664304818702c2058c85c827b042a082c1a082e31ed609b403184b71fda478c8665279a4560644022927f07aa448c20584130ba63fdc86e90b9219a05842fa82171d3a10dc797839724f2221a93fd22b0322019c04f80451f62048483d927b8342064c87491231fed48ae9159273839e49cc8745269a292212a915c06721ba3cbc93490e924de429401f922b008a3ec42e5812120f60a3c0a4884b229248fc93b522b80ce027c1ea922aa4df011c208809ea4d3490c933522b80ce49a48749123039e3fdc04f840b217243742fa8121023641ec7b5922b1e5d49a6935926921b949ae2f185e9045a3fda934cfe324d643349379268a4d749ac85c8067081249cc04f526b8bce49aa93ac79524cd49ce0e59271a0f6490e3ca90dc9fc749d4866927124f63f8c0da81cb03823fdc7d8924307ee4372921c5bf0bd241ec30f88db216249ca7f1d27b24ea433493880a50086019c04f83d524fe3ec42df8fe3214a101485c85e70c3e23649218ff724fb090c06a4fe3a4fe3ec40338043013e0f5493d9275219a49c47f1927d1fee178c116527f80ce010c04f83d524f649d486680a5042e03140b08599074208b48528fe31fed49ee93a80a50086019c0c8927b013e3ec410b80c502c20e842b7924ea4f70684933527580ce010c93d9275013d49f602085bf0c3e236c8a190b11de63bb421881f5236149ee23e90ed0bca0f54204840f2172429486e926ba4d649e6778921124ef046c7b5526b910e49aa93ac1b51fee07047d881cb20f611dc85c927507ca437293ad243108e49ce7728f2ea4e3410c03386d721da092c880526f839649b63ca907a9fc717a49368fe3236549b646d914321ba49ae4428f2ea4d33a748df8fe38da21b5c8768fe32085499e090907aa20f17a40ce817088d7015c0ce921c88cb11942a3846a872f00fc1cb425384a6441a8dfd1bf233d1336266872101e148460319210a383084c323925a915300ec21b88a8900b161c40288c2915312c445588a922863bc48e0526584f60aa2750c2831d41498e0f885b4a4c3152c92fc55109254976325925b814e07ca92cc10d0055495e2fb85cd0dc218c2774c4351dd147de8fb84b0a4ab03a475b52538dd63cea1cbc4d7072d494627a9238a49f109c230524d86d60d02924c6ef04d93dd60308f7487773fb436b83baa48b1c6477f52439de2407a8f1d1e3233f00ec8cf52378b8e0e6a918c0470ba20ec2917c5f90c6948ae27a919ca42b0ae48d4520f895a2e02906c6e70c5d3e960de8fa4a41717e49185131a2623df2903c4e90aa2118a902c42708c547ee0da806b222547de456888aa3eb175c79a51ef960a0c0c5ac51ed80da3f4a8ebc42b015d00368cc800c9013202442c51cf886e3bca8e0d2371de546fe89991b2a36b46cc2de803f11b6450c1cd51b38b7a187a8d4d01f234b47748c1519f886e3ba28a6d14d203d466e39285b4a327152c2a8848ea31b08d406691a902e1453644e885b02e144c67c2819b1edd444e12291078c06062a7cbc5431f2d42d68a4800ca07f18241e94fd38bf60f4a7cbc547091d3b5688b924e9d7f181c85a44e3880a138a0c6c1b303193ade03191b49acf015c8d2492183323f4a48ac7a11d6d0e661bf8398921f17b48f7483b80ca20ea486c34d2319240e3d7855692030d3488948fb870e40fa470c5f71acd235e030914c91ab0e1c8e048d380ca48aa3bfc0650efd0026097800891971e8475f48c98f523b523ddc7a10f75052e097814a828b04bc0a24149825e05221cac37f07290e5e1bf8396873b0dfc1ce48bf85f2441a0bac13102e905b6098816c877b0e041de4171826205c20b7c13102dd1f3e3d187ce8fa31e8c3e848bd8f4244c23dbc7a10f6d0efe1c083be8f731e843dc47d38f461f4a442c3f11f2d217e442885e9067) (q (ReplayFast.packedGroup 6 0x20c876800d1cf6015c2f7845d1df6036c11a817110aa21648d382f31051117687685ef001a39ec83d8083014a23cc22e8f73217201cc201924a9ee743b42f7800d1cf6015c0418fed242a22747b5885b00de05c411780d488bb02940068e7b00ae41ec4cf8f7308ba01bc06a90b9045e453222ec0a5001a39ec70380731fa615ec240845d2497429401a80d5238b08bc6b34f7382ce41ec7b582f105722f1a479c00d1cf60e5e1fc90dc843743341cb90ed001a39ec703929b042e086c7d8803311e63fdc2fe9123031a3bec85c80db252523ce0068e7b219a0e5c94d82171f6200cc0fa808321da015c2f7808f001a39ec02b8033103a206c85888cf028a05cc14482b50629063603c818c872f003473d83ef021608562e890a4829717bc02b80db017308d40468fc702e1020e876800d1cf6381c0c88083001e00b405c90e9042a052c74e804b009242947d88f2f032a067c2e58ff7208641ec2fe9123031a3bec10d80532532433406d808b103a450c93a90dc842b410c1cb821521490e5e0c885d1021508560068e7b07e643720a5d043017243a4016800f001a39ec0a58ff7032a17bc7d8804d214a3cbc1cb90b9042a052c7fb8397217217bc0068e7b00ae4a4210ac00d1cf606547d885d3033241ec02b80130322381c06e80d7219a3bec381916504de08bc12381e902ae08541a086310b4a0a1c15a91c502e90e5e0068e7b072e037406b90cd105711dc77d4397801a39ec02b808b103a206c8a1882710563bec23b90cd086e0e5c86e482b801a39ec02b80a3046a03320a5c00d1cf6448c75a8efb045e014c05180d7011623cc40d40b9805a003c008800d1cf606740d18ff720863ec40268049214a3cbc74e83f5017242e40068e7b253a49f477d40b98b7a003473d83f503463ec482181a520f606747fb81911c0e4aa43048efb031a014c06b82150546022c0af881d0bba450c92590ee81070644876800d1cf6381c0a58e9d0172020c7d8882b21d206740d283e91fee41ec82192ad217120ae0418fb10ba60644821810ba1ba0f540068e7b07ce0fe485c90cd0bf649da041c00d1cf6020c04383d51d3a064470381a3032a067c8748ff7208641ec09b85fd2246450477d8f6b01464a7c85c838900f248a40c6818b1fa60ad4198822f09e215ec066882b2332042c28980e70aa23dca94fc00d1cf60f9c86e40b9801a39ec01781911c0e4a9485c929f1df6014c06b808b103a206c4128827017243a40ce81a503463fdc83d90431f624ab603c8609031a4aae10a82a302b902e60068e7b01ae028c02980b91f6206547fb904300f2222475a40b98bf6003473d802f0322174c0b081f5017210c495590a5086e433420386330e06410a955c40307614a7e0068e7b005e064495490e9253e410c866912301ba3fdc0ca805703323ec4045907b0ba620740b19143054e43bc91e90a523964372954c0730322003473d819d1fee410c12192a78c12062a952c191001a39ec7039295219a4a7477d929f21d206740d281a31fee41ec8218fb100e2090c0c3818b059e0b4c2cc92a382c6058415192a184160d0294fc191001a39ec703904322463fdc0ca81991f6241ec2e9816302c20854105829d0682091c8b2529d805e035c94952958bda016401780dd25234a447f6414b832243b40068e7b1c0e4a547d881a3032a067c01990e91fee410c83d91230bfa3bec94e81f50436063403c90b924e60b9c44a90b12526036c866870304da060431883150b6e0a240a55273801a39ec1ea83e307ba49ca949c05325254a760068e7b252a3ec482181a321d2064494dc26f21e71c0487952998e0609ba94ac191001a39ec94d907b252a3fdc0ce9298a53706440068e7b034a4a6682190e9252f085c94152958322381c821821f843e085c0b087530b32166c14e818d048200640c481f305a60d02949c2e725233d7c045421f8546087a947c43717b14a3601f828f02914a2e03082b902e54a262ee8162a50f0d3c8925285821e03c2941c5d302c13f8e01f8fe2a503130c900527f8082172c93a828f01f3224407c8148a4eb135c1cd400d801a410a10fc21f02b949ce86690a524cf174447d520d8bee48328fdc5fd0ba647de919818b02c63e040b0422d8bbe058a006d2671fee01ac0da800d045a49d485290dd07e20f648748081810242e2116d0cd21ba00349338ff7036a01ac1fb83eb21d249bc852400da4ce3fdc8fd90ed036a01ac1168efb001a42e402f82e7112e469c9398e9d014649fc86680d9019a08bc0c382b5023647dc7b5527fa1ba499c7fb806b036a49d48528f2f24e63a7401b822d1df647ec876800d21720b9c44a914309ae3e6c1cd90e90b6e17f420992778e0618ca93ac047081e027a939c22d1df6499c7fb91fb21da003485c82e7112a450c0da806b1e5e010c04f92730826103c87490dd110a4292939d2671fee08b48fd800d0921497e2ef8160a3ef08b477d92671fee47ec876800d21720b9c44c91991e5e03a402f810b00b713d486e400da4ce3fdc0da806b001a3a74021809f0816437493a90e8801b499c7fb81b524520ad40358f2f045a3bec051803723ee102481f809f09e2011c0228115214a3ec47b5837f025e016c074800d021547de9338ff723f643b4797822d1df6433406c925f080a102c85290dd21d2221421b86d723ed) (ReplayFast.packedGroup 6 0x222470242e785ce42e2702c8fb043e3a74041800d1cf60334003c0070001033647d800d1cf6087c74e802f0106023a05cc8fb001a39ec10f8e9d005e020c02a808f000643a493880cd1f62000c874881d2286087c74e80b9219a467c852804d001a39ec876808311f6015441585bb21de16dc1538163037e410a444ce0511124292702c81d228623ec0068e7b043e3a74017800321d216f493a8f2e9113000c87490430bbe01343ca878f20f643bc43ac1bf054e058a05cc0b92085209e02683b28173206c4138ef1119e03347d8800d1cf6015447d821f1d3a020c8768e031df60b9c05180d7017242e47fb88750c1206b4444818a9c07206c56fcef111f643b400190e90bca11dc7f690b8819b003473d805511f6087c74e90ed000643a42f280830b7e20ac86680cd2172471c04188fb001a39ec10f8e9d00aa00bc047482b805e179406e86d70d5744ec04640cd801a39ec10f8e9d1056000c87485bf001a39ec02a88fb043e3a7401790ed0bca020c046881d10360bcc858882711ba002430f81f520861b4423b8efb01461aac0664921801a20a473d48fb801a39ec001882921d121d600190e921da003473d807900e63fdc4798efa9057035c415421f800643a40068e7b043e20a61fe90dc900f20a40a4421fa086003473d821f00a63bec05280571fee014493e421f800643a410f8fb10b7e21d487685e50106003473d808f103a206c17990b1119e2374004861f03ea1b44821881f1fee201c938481f800643a40068e7b220e1aae117826a843f21d4041800d1cf61aac77d8053011e1aac77d821f20851aae02486ab21720e2409a8073014a00ac0738f2f10ea020c0068e7b1c0e11dc2409043042e438c2b78461080e45e407682891ed6015404780f72292207a10fc00d1cf6014c024800321d243b440d88cf043e3fdc479c235220d21d600686ad1cf5203e1798000900f06cc137421f800643a47038217035a058410f85dd20f61e4487746ab801a39ec35586ad80623cba1ddc5e507751aae00190e9001a39ec02c90ed0bca1aaa001c00320851aae04191e88b2b174420684e5809623ea232c1b123f5101e24091ea87330a4447942b78b9e18ba0fec6ab0b2a1ab2085c00d011239ea001c08321da003473d8f7300063a7408581b71fee17bc0fe82b71df6028c06b918c856f003473d929f217211dc1cb90cc83fb43b408581b71fee17bc0068e7b00063a740178f73010607f486680b91df611dc1cc42338b963bca05cc5ef005e035c05c41fda1da042c0db8ff70bde073483d81c31f62003473d80031d3a00bc7b980831c06381c70280dd1fb2052c934808d12423bec85c881d10363dac03991432162233c7e9880702e205cc2848503090242941188233056e155c2ac8f2f051e05140a481fd0b9221d4877891d09ca1eec407856d15bd042e04180031d3a003473d810b219a101c86e83f908ca17448769295217217ec879863291e717240a44465a19a3a740068e7b214a11941f7928e8217042c86e445d87ba3fb2085c00d1cf623cc0068e7b00063a740178f730106042c85285d12522178c2fd8399a3d242e2085c00d1cf6000c74e802f1ee6020c7d0810b1f62172c2038703001a39ec0018e9d005e3dcc04191cb08ba43bc40e85cf216218cc77685fb07323d8485c440782163ec47ec840721993f661ea800d1cf6000c74e802f1ee6020c87680dd011a20748a18807252e4292403c5cb239d101e1ea810b1f62003473d80031d3a00bc7b9808321da103420390a52172172c2f68f611fb2211c44383991dd9042e0068e7b00063a7401780830216201c2f185fb21723dcc00691e91cf5201e2e98807219a1c0c3198807219a042c0068e7b00063a740178f73010643b420390b90bda47a27b0d0ed0bda003473d80031d3a00bc0418f60900f49cc852800d1cf6000c74e80830932201a939c10b0ba6000c74e808321da003473d92732522433406e8a97252f100c85c92938bda49a2948c703081a18ca939c10b00063a74041800d1cf6178c2fd90b924d243342069266a4d300bc06e8f60a4cf1c0c31b410b8ba6042a925c4290c99485613d82ee900f119406e8437153111760068e7b005e023c04483ef07ba035c8668081905642e2001c00d1cf6201c001802d00664a5c7d840038006201c3818f73010643b40068e7b01023fdc2f792151036023c1ea821b217217ec23b86331df6174c11a8fb108ba05c290ad0ed0bde000c7b98083119e3bc40b882351df611dc85c821b1fd9020600188070e063dcc04190ed001a39ec8918efb242a023c40d8ef105ce020290ac3d50c6d3dce0068e7b00ae014c7fb91231df53ad60068e7b11e7042c1f98214905349a407e4807a1da06dc7fb85ef001a39ec02b81c31f6200cc001808308ba05c411a8efb08ee42e410d91e088bb003473d803310b20bcc04783d521ba0fcc852804b24cd086e0068e7b24e60f7402590a48007003473d90cd072e43b400181b71fee17bc0068e7b00ae070c7d88033039a41ec866808302963bec052821b011e206c467928b1ed601bc06a42dd900e051210dc00d238a39ea001d0cd010643b40068e7b043611747fb85fd22463bec02980db11e64374000881d1036450c778882705ce42e403c8eb5045e033400182dd21de472c8528403152d0b7687982dc88bb))) (q (ReplayFast.packedGroup 6 0x433688587b6a173447c3db50a586e641ee88587b8a087176c1d84ff78312444436384909fdb180c0c44fd98d7a0db412b807104b53ec692088949f3743f43e94f73832a3ef27b5c81912153d863ae87d09ebf186436f4f398c9e1ee2797c14d1d6a3bee3de82249d6b05341554e9d8986144273dc7350f3538c61e685b49c3b05a41634e1b8ebe18643cc4e0780e200aa47ac6a111e9245625289149c0b1a0c8a248f591ea1f4a701c5230b15359e773874e887b0e3c6b3864f0879359e1c790c3087e02c41134adf8ac61cc43db4927a2561eda492c79b10262492490c7670fa123ee1b288b78ebe1f42444c5fd031120ae45b8926905321dc48d48278bba057a412c9191146110a40fc38f08791ba62e9815e8d5b1ab4374806500c6386a374c6ad1c62018470e46ad80aa015c02c8f388d57015c1f385f5011e3d7c1de458f8ba602de022816080b7102c8f6400d8ba248b2001c00d1cf61ab4001805b091242e40068e7b08fa43341f180b6872f17d40b842538e9e1d2413d9246816f410c1cb805b22463fdc12980b70006003473d848923c242e2129c00300b600341298e7a872f016c001800d1cf60e5c129c05904a50e5e02d800304a6003473d86ad001a39ec87483e90bce471c1cb4215842a0d021cbc0b7001a023c73d4007800e023a16ec6e90c65094e24490b884373e848e5416d806248747bf8f9a8217136c91b40b780b6000c0068e7b032203347fb8195016e3ec2066c07104a502de0c88003001a39ec0ce90e92086174c92940898b561d3a040c04902c1016e797800d1cf6020483d805b1fee06640188efb00a6042c2c780cd219a036c044881d103642c44678171208608bc0b6826b03ea02dc0a28fb082db48ac00140b7801a39ec797803100b63fdc040907b03323bec02980db0112207441281f5042e3a7405180b6819b042c2c78f2f001a39ec040907b00b63fdc0cc80311df6014c1cb9043019a023c6b3881d045e2094858826b03ea051410d8fb0828b0a3c0a240cda0863cbc1cb810b0b6e003473d808120f6016c7fb819900623bec00183d5124243a42fb80cd0c66207440d81c32162233c7d886ab051e08bc16e410b9e5e003473d808120f6016c7fb819900623bec029810b21d205b4414808e82db016c7fb810b21d205b486690431e5e0e5c0068e7b010241ec0188efb00a6207440d88252162233c77291071f6208bc13581f50437085c74e80a301ae02da085c16d219a410c7978397001a39ec040907b00b63fdc0cc80311df6033440e881b2162233c40f822f0d5503360068e7b00a6000c085808f01ae3a7410d80cc8d57016c7fb800d1cf6066477d8053000605c42fa80cc872f000c378904282db3cbc0068e7b010241ec02d8ff7033200c477d80530006036c04482f311ba05b436890430dd643a42f483fb0c3d05b6821800d1cf60e5c040907b00b63fdc0068e7b03323cbc0188efb00a6036c044881b119e207485886ab21d2207c117816d000617dc7789143203e42e486e9275214a17442018633159a070c17c927a903f09b413581c303ea3bb47d846ab801a39ec797803100b63fdc040907b03323bec02980db0112206c467881d216217a4772910702e63ec4821822f04da09ac17e8301029a2ae2040c00d1cf63cbc018805b1fee3bec029808121d206742f4904321ba0ff4235881d10360bcc8a190b1119e23747cd9107214a08bc355861f0da209b413581bf03ea00247d846ab8b6e16fc2dd8fb121de013443a464b8bbe209a040c05b1fee003473d86ab1f6206540188efb00a602040479043039a192a040c081039a410a040d0430102192e75a90dc8103000c375881d228643740068e7b006202042db85d10c951aae00185d3038e494c821464ba4ea4292173c71d050d0b4e02583ae80b7016c821421f8bbe01341da40b98bce0fa401985bf0d55016e0018603001a39ec703824500b606440c581890032003c05c86eb21d206940d1907b1f620b4c16792ab0682082c10ac64b03e502e600182450c0606440c480b90b361b3c2bf836b24921fa205cc003048a180c0c8818b001e06240068e7b1c0e02e487481a5034641ec7d882d3059e4a8a05cc19101033cec001405b8006180c77d808121d2461c0db86eb00f201d485c8f6b042a02e440d8ef12172003473d8efb00a6016c7a54215801a39ec1ea83dd042a18ca040c0031df6003473d808101720fec1f490cd019b11d485c40b9801a39ec0298e051d3a02e47d88033011d02e60068e7b035a085c02481610bbe46ec8524081801a39ec77d8053010249c2041c5ab0b361d3a040c00d1cf6206c7788003048a180c0d9818b00f242e41f492248007003473d90ed0106087c74e88fb01723dac821882b103e3fdc0018efb1c0a3d8440d907b1de246ac17340038102000c87490ed010623ec4448fb10b7e1794415861f0dae433470180cc810343b4041800321d223ec4448fb1105616fc2f2861f0dae43340068e7b00a60164040482b91f6087c74e8083001a39ec46e82f3000e003473d8083043e3a7447d88dd05e6381477d88d921da000c87488891f6216fc4158adf2199207e0068e7b21da020c02b88fb043e3a7400190e911123ec42df802f0bca187c36880cd103a206c85888cf001207d440f4f618006490c8744e05805e014c8ea4889a1ba) (q (ReplayFast.packedGroup 6 0x4e6640c8376a72f07b432653758c5a4dd29cac2f706f149b6024926ca7270e7c230855109d14e461a7814d04ce4d5415848f78cbe129447b9246a71f1544230538d818604aa923c65f248d4e2e03b802aa71302c479a53878d3208e22f0c3a10bc14e161cf84eea70712647d15381844e08ac0f4826ca6ff04f4102537d816a081a9bdc07d01c94de635886b70b694dd61339374a6ef12dc3875375813a4dce0a681dca6e30f0420a536f8af6124a9afc34f04c60564995c1e904491ae61e085148d671acc35c85b491eb0d9c47a48a987ae22a2753c7a31d4d0b361ed82cc87770f841dd45c98b924caa989c5e9262542961a390a4a5e7015c97952f587ce4bd20b6c3f102d90636304818ca37f0fb48df52d98bb64b6286ec36721b947d621391f4a56b098c9af50ef8aea43ba93ec36b24f94a5604a92b4a4eb0d441564eb5869e3ad2235c3fd08d5051601e8144a3a70f8c94a40b9834602e2479c05711e51e9e01f92748f4b012c8e946418f4e190238bc7a50e2d24861b28920a63301b498c4233808208ca987c1b7261d0e5e032839682bf17740af50f38ac643ca006c5fb001947fe1f991fe821700fc08547bb869a1eea886c34722193fae7f587830f161e24837445b8bb2116a92fc04d24bd4afe2b892be8b1f07242c7503f80f240fa8bcc04d22f14db63d483590f961a1c33b8557099216d29b5c55d094216228f6d1ed04014da61a987450559458e0bb9162924315e44905367868a0dc296cc3ad0ade4b629b2c6050a020f4a9b1c5770b0d47d68fa8462a6c309f4703535f82f61ae448f535d85521bcc9aa535b8ff6454a9acc5490255345e68b8556a213442415442c1a1fa1f4c3e7853d05820b529abc2ff06f144562c38ea50fa143be28d91148a6714cc29883610eba43bc3e8535586760cbc0a682249c0f095c12d80a51c0d4d4e1a38adea6a31264070534f894a03829a6c071120d4d0e9a18492a69715bc09553498d161f229a3c55902554d1625a8f34a6874404039848ca683193c386533f86da1af43f3533d80d606d404f445b809208840b244498892116c2ab42cd806a16f42f3808f103a206c8a18ef10736147c97e42cb859a0c84165510780ae441a98cc409263148c602d857b0816174428b92310ace130c24a533b8ace109c94053399c323b2c0ce8eb2877701941dd5337852a2f0a99ac1bf05593ac67588170a66712cc3a6533180de0462997c04b083544e62e59138a65b019c247514d80ca453289cc0412271243e032890ea657042c14a80f8a043007c81051399de644e4776514d8bea4532946c5cb251921264248008a65316f477953278ee61462992c40126414c8e8aa87b8a6431144861531d80924c72983c5cd260d49260269248a63f012c20c530f8dee17f4987531d8bb208840b045938bf2164a470c8e1092d4c6e20a809ea493086492448758bba21d2403c5c9052a201a319c5d30e06070c319445d80b2221c778845ca633010c04f4fc58b9601047e28eeca62f031c247531590ea13aa989c5b9033a187a953c079254d4c46431887ea5270f8c949530f8b9a18ca41dc3e710754c3627a86aaa61717d48ce52f78bae011c20792f6a6130e2424653078de618c2982c6bf04ad4c0e18981d2a6030454091515ba2b61a3a97fc5ab0d2902e602c80b8800f00bc00352fd80b20ef297dc6431fb94be61c3838908354bde22883b0a5eb01640cf808ea5e7066404752f18b461a52438c87102e14bbe1c48496919315a41a988c882bf0a9c0af467d82ee0c440ed46738ce619f42da4ab3956a149c55952ed871a0e2428850a58abe4292437c86f10f919263d786490aad4bae26184e8a5d307bc12d52e7870e0e2c23052e58cf619c42da52e38e7a1d0c2da52e18aee22dc7528586a5bf16942cc874e916f0d9445b52dd884e4b6423052db8b160384419c83311994b662ed83b325af030409542098aa21534289420584120c6c10252c384ca4b0a96ac0c7092d4b4e2bd8147092d4b4625a82dea59f15dc5bb52cda12a39a41ee90aaa5973fec80083f31c714b261eb83ef1c954b1e1f783ed1cf14b1684b8e5d07f6428a961c17704b14b060be82f0a57f0d643e352bd8c1a075a8e5c57123954aee8d682a8a39f0d148e752b98e6a32d295bc5dd02c94ad6188817d03a54ace2bd83cf092d0976366825984ba0cdc12c52b18d021182957c17705e14ab677384cea5571af4951527d8ee649f2628c30706023142954c69720914a960bb8fab04ad39ee1838e7aa5470db43f5529f8bba058294ec60703114a6e2af88bca53307844865297899603c2948c071030d4a3e9148490a4fb0454177527b8c3241028fdc30923f549ce80287bd201102be21780aea4e304f4934c0b1040149262ec8160811317540448690a48f15943dc52438e3e133a91bcf8b208a48b62ec815e90d721ac14c522b888614e42c151fb827e080c8f6c329053147ae2ad85290b0547562ee85d90f9522de2bb88b6a39f078410347bb8cd215943dd51cb86b24512465c5651195471e40c88a6a31b2184434918ca3570f4424844ff897e147c27f518d840e0ca414d40938baa024a8c3c18122c519d633f86750b693d862bc8f60a2770d843e8512b894a1b6a879c34b0e721eda877c82b09fd24262c188a5121143b613d90e9829a0aa286ec6a10fa5) (ReplayFast.packedGroup 6 0x491ca06826b27f244b42ea9274a81b0d3c884834f068e4f2c1bb887b21fe49d439382a90f6a05343278fed273e5012a05c14d055d50262b39116a80b31f4624940517d5501e0f68340989b31346428bfd280b05a417f8fb4a8070dac2bf87e8a8034d6c5d453ff86022d829fec33b0662498a9fdc155013a0772977c38b25dd4fe6822900d0cc20c0460a53f784fe1c929fac35d06ed08ce4df89c10b6903e67c5900d202e41041198041034203e29f9c66118454f7e666890d18594e663dc938fa7322472974c42d0c994a1e5d29247171547de0f4834f123e096c9438225026e0294038814d02ae47dc88785a7254709f401549ad93f60bfc4d6400d801a2dc22f0c567073e4e3c27341eb8ade101a006cba9169e00340f585e1254612dc9ef86bb27e61bcc97453f38afe109c3f59343065a4d2a9efd2a30c9e0d1c17b837910f6218487f87b90ab215946248c23239e0d4498fc0b102554a8e951931f27bd4fc609593efa63a0ac29efc4b925d14eb63b893aca5d315bc1a881210256117c20f52a3a5461bec8a952a3a5460c4c1b687ab06a2449c35e82f725d24c7e3799152a5d30d44327834706f221ec43090ff0f721ed42ac85650e4e28ec611812b01624c7410382b103be09ec13e825704b6381c91491b1263d4a8e35e836d09321be437a92a30a860d1c17b835106260c3c09093d902560dc49748817902e22022f0cba9169e00340f584b70d7617849ef856f27db15fc213934327414f7e35d84b70afe0bdc1bc887b06a243fc9a993df0ad604ac9a18551085e4fae27483a501894fa62a8848ca7bf330c4658c248bc31aec25b857f26121eac1b6915327be4b44213848d07864fa4380823f273a0d442f053e9884e12dc7d1840327cf15bc23053dfa2a612dc1b686bb0f564f9c380830f27bd4f9e17b84b727460d448a8836d0d7615fc98487ab1f46189c31093e327aa15ac09593e5067607bc93180c50e32012415853e584ae4f4c12d53e386a209ec9ee4429885210ac0f945e1a24e17841a053e18c0a1df238fc7ab107a155c302871f0a021df29efc2f727aa0d442b5812b0242107c20e83a5031a031487181ef04bd4f761b687ab0ee21dac931d12724c60d029edc27106760b1c0b3825ea7b30d745b045e1853e0a7413f85e10b694f5e0249282a7970d7c9e553d5a7aa24341bc8cc310f643fc9a953d5868e3054612835d223e4d4a997c07111bd4ba605880e1018e4ba412c80c524524cba9e9c07124654f465db890d17d54f3e92f82b0a78b0f0c46a41eb96e207ac342864f068e0bdc1bc887b21fe4f143dc53cb86ba30e28acc36d22b1466e13f834083d70d3c95081eb0d7615fc25b919b0c4e1c04310917d1d5e1fac19a833706b60dac9cd93cb092612442a383c1025645ac10b82b0a7970d3c9e5822b0562440438c9020a7970d1c17b837110f643fc1a782a7278613bc9e5519b8d7612dc2bf930904ce4a841a3834f05ee1c1c1bc887b21fe0c3c08e81212736107c20e93c3078a3d8c24985510a8e10bc09580bf23360cd415880f10e4e00ac3db93cd8aca28e28cdc7ab23361fb29e5d35317294f262ce85990ef94f1e13f82b0a68f4d1c3db53c58aca2e2a9e1c217043e4eae2b5812aa3370d3c893860523360cec0f688d50561466e302834f224e0d04115827f04fa02fc05d877d079200aa0f5d2a1069e1aec9e193ab0c4e188437f857f261207ac19a83370fb208941148135054e4d0c2a8842d233507ae2bf9309069e1eac3f6811d02424ec489393b5067607b42da87190e3e1334158919502ae087c0f583c5082d4c261c59308a76b0d3c9da53c3896e1c32950c34f0f560db413181e9044a0a74887527b8236107292bc34f053a4a82621c04b076900360068ca524ae306c33093c30ff6454c1358313194a2f4c62185cd24f54f0e3fd9045062609ba9dfc9290291495e00693bf0ff64f0a621cc43194a2f4c13686192082495c31891b70bfa202c7e1816918e14f0e8a98313194a2f4c13686192082173492b91b7278315fc3f253bf801a1fec8a993b1194a325c32f9045062609b29dcc06b030d03f6417885d01ca06ac058813d0455003617b83d5068e03f432787fb27720de443d90ff0f6a1ee42b1831304de048408e8f151c8e3d2481d803101fe45c48a488b9111a14bc8ff84f50f1e405c811800d20814ee6327834705ee0de443d90ff0f721594189915304da0c3c9df939b27714efe9cd8ccca7771a643f640fd8ff60c4c07e53b7873e118207ec2f727760de443d90ff068e0f54137904522a60c3c090811d1c8e3d2478a903b006203f43308bb7182a4edc60553bb868e0bdc1bc887b21fe454c18993baa77b1d541a7856b0256479c05d80bf04e209fc13e82c90efa00ac08083c91d394eee1ea826d061e048408e8e471e923c5481d803101fa491c9d893b997d631f462493b78c3205a482088891f8503f60748c4d190a2ff456f816901fa3f0c41a911103123bc481185e324214ed611293b3853a0d029d8c34f271b15bc9c653af8d9216d29d6c76b0b694e4e25c9392a75712dc38553a9a2a609aa9d3c177013a076a9bec66926f94e961ae911ea72715bc9c953a38d7a18b4132870a9d9f12cc76753a189663cd29cdc56f27354e7e1aa80c304514e76361924aa7370d549c6490d868e232c486891d0646))))) (q (q (q (ReplayFast.packedGroup 6 0x403410b93c302563a3c82a856b09b610ec6614c3980ce027a605c34f04ce0534a15490198723134605827b06d61eac1a3820f06ee21ec43090ff06a249d41a0872703be1edc2ac812b01622e944808b2498174f2c6268c39068e0ddc43d886121fe0d445d29247268e302c62486610ade50463da812b0e4e02c49bf82aea68f0d1c59292870cc250b48e74c4d8f56313413d836b041e0d3c1a3837710f643fc93a834105521c9c1089346a81f0d3c1a3837710f643fca02d38d250d31369e5834f18721ec414487cd001a0d1c1bb887b21fe4fec3dc87b70c9e1c9c93a82af06760534136939f097603e4626924728094fae9de900c98731aec61c93eb2822083c13d927506a20aa42ee836b068e1ec42bf87ed0ed61d241bb856b10f621fc09590ff105e02c49a8940ea80715fc3f553eb98721ec4a014c39a7d630e4a08c0c70afe4b44592890d171530e63d882890f9a00349f593cb068e0d44a088c1518720ddaa04c2a90ade04f4934812a987330e40f0887b10c24df42bf940918f950469e5834706ee504443f882f06a20c04a0c812b0162038424c857f0fda4d0c19a8427085e0aa402480c4a8234f2c1a3941106ed50b6058934aa823504459d5409896a109c2b79408a8234f2c3aa8879284621fc41783510602506409580b101c2037c24c807d0afe4d0c213842f27a24f54062800f02a6012c48380ad25d63f4c0ec53eb96760d1ca08942d27d62d82a16d3cb06ed4fae1a793cb068e21ec87f93fb0f721edc327872727224ef493a93eb066a1fb42be8761173950ae15482af26aa1c9c32787b4a84721b4433816905fe508aa14c14d03a950463d882890f9a0034a088b3aa84b130c8ca5411a7960d1c1bb887f10ba21ec87f8755069e4fec3dc87b70c9e1c9c1579391027a4ef49f58bcb18f25036043861d03554fae93a827110f221b4163816727d54fee2ac85650256030c5c553eb90f643fc43c886d069e0d1c3d09275055e09c4a0e8e1d042e4eaca1253c184ce4d529bac27105a908c61948231058d48660699218a25b09f48874ff7831e02740914bbf9d824a447da48f184f60d4493a82a90bba4f740b0883d00924fea457c00d16e103e69488ff6801b00345a78ba901f244b4a08857f096e1aec45793ff06a2506409593430aa2109c21793eb27a922be07c8ba9169e0034896941126ea4ef48968b4f001a03e45d49411069e1aec2bf84b70f5622bc8be87eb066a23c43138621201a1bdc757927505521c6409a940c91e30d3c387870704320aa2457d3750d7612dc36883d5177e1bcc3808621200a401c7ff81890c7a3ed42f786a511e2226c457901f095e3ff421a84031ff52efe1a393cb06e221ec87f834f0d7615fc25b9429177e1fb44278335055a0aa43938217268d2efe1e086bb0afe12dc98487d90c0a4f045df5429815a025c20e54278a8e04aa9dec30b277950969a98bf4a84738741948236a843440400790e2977f1eac1a88341224e2efc10582a8977f07b41a886bb096e2efc38c82ac977f19d45df85b4a83f13ac39387b6a83b401c6c18fb504620b52a0dc39f25d550662b7856b27a95036a0685b5282f1d242b59116a82b0d3c10882a8a8270d3c33f8159045550461a3820f096e1aec1bb887b21fe503e1b5857f26121fb413d87ab06a249d489382a90e4e17743db93ad0ab210b4a04d3430255500e1a7836b04f61eac93a8341055205340ac8211025615ac3a485a50ed60bb4177807503154fe63a482aca27f44fc337512d81f200345a78ba9225a45441b686bd27f212dc592890d171650062bf84270ade1c7c24651f784c64d7c8fb53fb8a8604aa9fcc26303d2247c303937527c94f0613f877ca77b0c045e553a78e4e1e6a896cba9001a2d3c32c857f22a22c94486912ca53f159c9db51b78c5a09949d3512d8ed609ec3d5835124ea0aa42ee93dd0e92502451d510986a249d409582a901824a7a5dfc6270e15297e15787e1a4be13ba32cc27b06da1eac88740f9868e00345a78ba928021fec07c93c1041e15fc1bb87eb10f60cd4196836b21fe2e9432c910904d519661a3904724ea0aa439385dd0f6a193c36993f9208205348db420f86be2cea07cc7fb068e1eaca0187e30fc217fc89693cb06ee21ec87f8a5f248e083c13580f927f1083e3d587e30fc217fc52f834727960ddc43d90ff069e449c32c826d277a479c1a08eb503da083c38c8bbea77b09b40a6834727960ddc43d90ff055e0cec1a787270f6a193c11580c3250d274e9a98cc28cb30d3c893834727960ddc43d90ff0cb20d040f689d30e3249d232cd00d068e0f5481d86590f26412232cc27f06760d3c2ff86590542190c1124a5f868e4f2c1bb887b21fe21e44368a5f14c632149a9830119aa40349de826aa25b500c3f087e30ff61eac3b58ba527f609ac896891d1032113c605890d0cc203e4822512d868e491c07c90450cc22c9207cc3d50d2644b42db85d90742173407c53fb84f617fc1a3834f224e0d040f689d304da479c1078eb5177e247440c844f16752efe39392470f6e15642b19117274216d43a38cc293a717fc1a383d5201a503432c891d1032113c4e985b50616173c9fd8bbea81b0d3c1564659a48e1c9c46a87b50f6e19642ac91170b6a05642e780f8a8071fec1a3940327960ddc43d90ff0afe1fa419a8337174a) (q (ReplayFast.packedGroup 6 0x12be2bf92d081fb1a043e440fb91c623ac352400d85121ec41a380fb05ee0c4c00687cd06c21fd41ba887910f643f487f80fd095e09bc297d39b250d03f600680fb05ee0d1c1b0837510f643fc43c90fd0f621f343fa830f01fa14bc592890d13a62d84490834726a623ec5ca8b9d0a62130ca0f452f85ee0d1c1b0837510f243f41448263095f3c5408e81211e92391c0748055006203dc41a8091095e3d8491c44af8122248408440fd801a03ec17b87b10f9a1fd4187831301fa2d841a884af068e0d841ba887b21fe21fc42e882f0c3512be5868289096e0f541a3836106ea21e487e892110fa204c43d90ff26a623ec3af85310f9e1ee434c864f0e0e1834310879d031214bc45c9171000a3c140b48b3a81fb03ec18983510da21ec400687cd0fea0a24218938d04d204740908f151e92391c81d84b501d200c481780f707f220e445684ae801b1ec4144800d01f60c4c17b834701fa1fec1bc887b21fe1c3c136826f2736454c6709247199d1c3e31b90410242391c81d83fd197618645ef40fd8f620a2400680fb01fa22ac5d486bf05ee0de443f882f06a20c3c79c857f27aa15ac095870f01621c7c24b848d018e4d42455c0fb05ee0c4c3d88289001a03f41bc887f10ba20bc43d90ff06a20c3ca0c82690256048438788ab135a32fc3fa8c01010e391a4d6c57f0d764d0a455c4b50c351c3e2a88427085e03149ea8659809613a207ec351061e0c4c17b834727361c3c0f486bf27b20dd443d90ff01fa1eac1b686588e1f0bdc189837910fe2174417887b21fe4e6c1a8830f0c374d4c5868b7f010e18740d4861b02d22d8230dcc491896127c2b5823ba63e039207eccbf190e300466780870c3a127c2b280fc81f70d1c11d861b06a21c3c13d836924ea0aa439385dd01f60d841bb88ab10f221ec0bb90fd21fe0bb43db87550a621f4207dc7b105120034387827b24ea0d4415485dd026a1c9c11d861b01f626b48b18153022204349ad8a6b197e30c40159347121a04ac05e8cce935b05840248b25025624342b78b8a8e1f0d4430d80fb068e26b41b0837710f6218487f8ba5164a19843dc93c30e1d26b63d88289001a0d4430d80fb04760d1c9ec837710f6218445090ff26b632fc6708c3119b21984a0841ab8232048a07dc61b04760d4407d87cd06c206ac13d836924ea0aa439385dd115609940bb916305da0454905811b0cf922ae1a3816106ee012443d812b21fe15643db41ab8476186c0d582650d7e03ec1b087cd06a20d1c3d887f5164a24341bb887b10c243fc4e9812b01621c3c327870d096a2e2a387c7b5189e08120d5c70f0476186c592890d17161afc2b784b5221206ac19a833b0b4e26b497393e50df60d4409586bf096a06ac0609069070e007c1c48a2720aa027c964470f84761afc07d87cd0f6212dc45582650c5a1fd438741aba21204ec0d548ab868e186c07d836106ee21ec87f84b707aa1f3436887b105121fd49de8f1920d22c9448684af115645c49a98004a683044c1e4851481f70d4430d823b0f620a2400680fb04f649d41548727026a177435f934114d632fc6189347025601240b091632586043490c53478ade336466788a312321eea9a0c7ab0afe45443b5941727b933662b7856b199e336433480b523ef127c1c8844081f708ec30d87b1051200349ec8351068e03ec5348a6b186224341bb8ccf10f615bc87f812b01821afc25a81ab04ca433493a87270f6a1fd49a050cd866a0cec9b041ab86a215bc09580c122120cd419d827d24321244914825e81f74f64368822f05121af40d582651e720d1c1bb887b21fe433448680fb18f9433660a80fb86024d4c80380fb1e0d330e0fe80ff91d620d207dc1fd11da45c4002c0ff000a03ea0d5d3d9068e0ddc43f887d10ba204c8a88755277a330c4868f3927a206ac6554f398d7a12d4a004cc3976e307c0d5c0870c3a06ac3cc8c4f827a1c9c1574c4d90f60dda605c2a9017602fc480c13b2545186e30d890106c2503a480c23b04c6186c4808f8121923682480c34706c20ddc43d90ff1816098c3e687b1198519661a791f70c9e240230dc34f04760d1c3d88289001a19646268cbf0fee3384255938d0976333c81788f704c2186c60040fd868e4d5c17f887b10fe03f487f8f38989b1ec411d935b0cb308ec5d487ab06da1af432c91f70c9e4f641a7834706ee21ec87f8901a7f61ee211dcb3b04762404227887b10c243fc1a893471749240611d834712020d841bb887b21fe0d3ca024901869e08ec4808347189e3384227887b21fe491c9c68cce8477240411d8c4d04f6433459d834706c20ddc43d90ff10c209ec1a8927505521c9c592813d0f6e078410093c38ab24c7a866c347189e30c4227890d03c221ec667886106a25022626c23b04f6240493a8727069e4e341a38c4d06c20ddc43d90ff27f61eda626c347189e333c227856521990b063d7940684772cec9e58c4d068e0ddc43c886721fa24043d083510476031c5d48b61164a248448681e1173a2e2c2bd82c084774f2c1a3837710f2219c87e8ba9164a24340f08b8b047615bc25a84270d3204ac9a18b610af624845ce49d38ade15ac4e942c1a5a21a64160823899871fd49f54817902e038a626cb3b068e113c43d90ff18160d3c48087b127f61ee43db8727055e4e343fa93bd1e32) (ReplayFast.packedGroup 6 0x4ac05887cd257e1f2c3fc864f0de61bec37c86e3263a1a0410382b103be0cd412d93e504ae031c30480e1083a2e2c24f8b7e828b062409992c9001a0d843e6814506ee0d144df89c106f20d4c2b8812b0f5209dc60a87450e7a1d0c13d836906160aa41298bb7009207bc8b1811124b10ca612f81ad04b5051643d8861031204cc96483530ae204ac05887a9065209ec1b4814516490ca6964800d0f9a04cc0c482770e861cf43a2872706a615c409582cb0ff20d4c43c90fd164a15c409580b110f621848e5864f040a04f4154813b10fa204c4508361174a262c5b083010ebe3c643e787d10f321c3c9e585390a621b5c21f8b8a859721f4409887921fa0d844c3898b172a2d847b086b306021d7c5ce87d10f361e642b9852b0c1a2dfc1e084b7082a1244246804b084e438a13bc3530ae204ac93a82af257e1f2c19a833b00921fe434086fb0dc6438c12d418982664b241a98571025602c43d4800d06c21f3413b82f706260c3c134837906de21e443d91ab10c22c9419482710632081c1a0864f014e1f2c0f9873d0b461de40c48b3b16c22c340b4875f1f8109de099800d04ee0d841bb8345164909de09992c906a615c409580b110f221ec4308b2504ee0d1413d82a9027a08040f08b3a84ef00341b092c902662c941a283530ae204ac05887a90f9a0dbc0a2827121fa1e8c59d8b6103c21d7c16a82398a7a1f420a2c3451c0d04ce96483530ae204ac00683610f9a4e3405f814505ee0c4c187837910f221f44098133030a1fe446492bf23961c9c3a1821d076a40ec78a901709ae4f2c63f418583d20d4c34182630f960a9c112413390da219c87e83530f521f348d5836f04e2449c7b0834103da084c3e587270e7a1d0c09983291676262c4c48b61161a16d40b4827704f21d7c2f182cb046e08e43cc80cb0d46185408488450b2d051696483530ae204ac05f938d03ea00343e68289030a1c9c3a28743076a49cc9de87f9239608741108f15201a405c7c5830b028a212c8a4888900094ef63d48f8103d20d4c3418263044a05349de83791e0e3fec43e881316c24f2e3af93d4a4e74b240069273279506161a98184a7970d4c2b8812b0f9a1fe48e5821d04424034154827b27fd49ce96483530ae204ac05f938d0d06472c3e587270e8a1d0c1da93cb04f60aa40a6821724e60c2c5865273a4e63fec5c58b95086a0e447ff84b716fd4f563cd93d189ae2e529e5d2c906a615c409587a9001a0d843e6836f279609c496a93bd235621e41bc51ab96c21d7c43691ab058d4f2ea0a8340a71312d49c453c19d12035c768537b83461e6296ac683278108c611887cea3572cec0b48b0c99c74dec0914cd9896e107a535d25f055d23c61a293f4830b15c4157812b04421f2a006c00d11560d440c2827b061e49d415485dd026a29ac1b48f81068207bc4788571025601240b09163022204344c5802a91e309ec1a888ab06d20d047c0830f055249d42ee8ce314ce4f741768177049e23c2626d1cf068a21846264a6b801a06145d388ab175209ec187927506a20aa42b8812b00924da41b5927d06825054053925d018a10a42bf93431daa12cc175903f049a125a0c2c18517511c3e8e592bf06a215c409580c1017a116433b845f25c606a413e82a9062609bc090870f0786105a0d4c6cb005648648d54185830a454c0d4418594d60d442b8812b016200340d48cd911561fe40c291510eaa1b341b693d916c22e945928c1506020d1443c887b10fe21b4430882f25aa2e2c252866301c2081c06381df27b60d0296ac57f0d9a500421384990e3e4b540704c1586f20ddc18083451829381e1548341027a077c100418586a215c409580bf01760db489681e906a2449c2b886cd0afe445c01592191c0e097c10e8185278b1f2c9a892e294d700340d48a6b19b333648a98ba8a6eb46c40ed4cd999b22e9a9a8c1f125d13c16090841f278a1072670d3e90a2106a69ff93cb25920d442b8812b016233840d491cb0c9e3c149648ce103524afc3a191cb11920d442b8812b271a02fc10e83b5172a3c5480b888989ae40ea0d4c7f9111209ac9ff83510ae204ac058837910f221ec43f886110ba06a24fdc6631ebd06a643393cb16c22cec5d28b251e0a0d140f0864f0cc608045c5813d13f60c4c586861902d206a411c80870d322dfc25993ec93f736146c19375055122263fc83510ae204ac05d80bf11120bdc9de8301029a27ec4fb82a9055e0cd419d827f04fa1d0c3de802b012a4d42444c37910fe21f4417885d102a204c44453c382024d8603e812291130d449c68571025602c45b08b3b174a2e2c25280e500fa15fc444831304da2c3430c81691ebe069c36e864f027a1a643e582250e4e0cdc3cc87550fd922264c3898b06a215c409580bf017622240a682a9055e0cd419d827f04fa1d0c3de802b26a305fc8109347885a1b04326417f8afe1b1c0bf87ed0bf20762444cba516762d84136888916194b260068ba699c30d440068ba70ae204ac6708cd923964ffc32780b127963c1659d8b2526ce4c448e74ce1974e1a0c8e58cd98fde2ea265fc3c1082d313e3df911725c5312e88b8eac986345449f2860704ad29ae9ad8ce2944f054c15449d38e8a4e1245cc26d201922260b486191f6a222480148ab8f561ea467148398d76500a30dc7ef22a5))) (q (ReplayFast.packedGroup 6 0x5ba13ac2750e5a531416a5511843a09aa11cc347122908c687e87a3047208c2895c6a122562e2aa87c34306ed54361a387b8aa17012c87155098ad64a02a83c4cb01e20cf42ab4f3f8c0a3cfaa82c4bf2a070e4426e539f8d0a4e7aa54d281267610b434853f38af652a49b7428b90c20cac1458202999b333432f93f2999b3334616534986ae4d22a44c16710df09cc1ae948910de0b1aa80c35706814af62ed874e86e30c1c1bb887d10260dc495e8798a9ff04840eb54fd8bb21a3236ec023003a035234fc69f0c1e1b72a7dc7610a3e1e6aa7cc6790d124eb266bc73519ad53de38e874aa9eb15fc2da93ad0d8e1fb2a79c77323851c8e39184cb050d31c617c948898a731c462c830118a531c618382fd18e153c614182eca9df09cc14c4fa78a863e9aa76c26102ee0da448f4e899c8e3a2406e902ea9d71eb4142834087ff0e441ff54e986865362a73d343268953961e0841ca9c71c4423e8708880f1ea42b484c3080e1442a70c31120190dc613982f906e1537e09a813703a9537614082eea9b717a40b954d986c20c1c1ba54d790f243f47b054d587022022a69c00d169d20c64188378a23b44741bc52b783aa4adc0ed54d1860e2dc2a67c64f0e4e1f2aa66c7190ef106261b58188a99717ec2da54c98ada1a049a24d3d8a3e39ea69dcd3b1a7a0caaa63c71925be1de2404c06510120e5aa62c1f90531530e1409162a9830d749b352b7808a4ada8adc5d522b552fe1729150847b08f47d554bd9d121d4c7c554bb8af6470aa5cc4c30eaa144aa5bc1e928121b3448f54b5834641e2116c04d04590dc61b89119053152ce2e7874aa96352c4629830518e152c617d82ff18b152be1148225295b012494454ab80920aa20bdc17b04bd4cd699a82b0a75f1b0c9d754a9892e0f0425d54a7868a081aa52c645092d528e13d830f010152861a982aca93f109c348549da63a0aba00cc019001e0312a4dc3530e8a15a43e5549980864cf2a4bc4b7292b18841e18418a927159c234855109d95246a378045055150063669400a91f01d412f548d8d7e4b429e7c351279e13b271bc19b1c6d33363348ccca9170f1c20e51d783de02f48eb548986ba0dc2a43c1f90f6952162e985cf055d520e22c8692a9030f043fec57b0ff94a3e9478258a8ff130ca3ec39f22ad51ee3fa8da0a8f3175434754778c0e1df2884c56f221151d609c813704ad51ce8028f7d03fe3a0aa38c35101024eaaa37c2a922c20582a36c5d90d1d480e3d7920291ff219447f546b8d8a1b2c2da519b8f5a466a8bbc049055d3a1612d82550c0648ca73fc56722ed385e70b8e7f01ae036c74252bd827a4af2a34c7290ffd519e2b7835125ad5196316937699b74cec66d54638e3218e43a4482b905613eaa30c4cb0aad517e1a88a26a8bb0d141bb538782ce4e1aa2dc13502760aaa718c493092210b47184a3b947228ec0155459a22e15bc51d4081a2c2020415454578dda464a8b0c2a90bba0ab224fc0b50cd2127c1c8916101c951562bf86bb084e12d49a1453f914220dc21f853f09b9510621384b509261ac4a205453869a2b7aa28c4290681513e2b686810f9533663168cd8a89b0d841bb423186c643f4436823105a9512e0f08200a893054c02181d8a88f159c230518b8c2e1b7a3ddc34d0f76462c9be54458c0a1de2a21c27b24f9200e401808e977f05a41818bbe9c6b06847de4e2f8baa173c3834e1f9c5e387c0d08e34a88312d424986b70b6a19cc2ed8460a87f150c274542b8aa6152427453d58bee4f527b9c1e904c208927b7c6c1285538867108f851ee6390a710ce21033a068c7b7543d80ce01ac12a51878222461aa1dc33b05420892a1cc34f044204aaa1bce471f8606547c54e219c42065c7165435876a087c025822282af0d3c0ab866ca86715c48e5821d025550c630186cea85f3ed411a9006a85b15fc3f587e90d824eb2a15c6c725c5507e2fe8630a8330f0c24854178cea504697485b4a81f046c28a54098d9a454430393e4a80f0f6c72f540584f60baaa01c1691c594f069e08e46a7ff035c74453fb8236074a73fce191cfe037476353ed8a86151c24b53eb99e2361c0d28d949c2f386470b80d91c7d4fa63a482aaa7bb109c24b53db8aaa125a9eac5f90fd94f2e771910104514ef61e093758af612329afc74905611a8e3518e36a6b315ec6705257869e495c10b93588fcf18c479d85f90fcd4b262fc8778a4e7133c2ab516786ce3d82105c34f0552085c1059166a357046c1774f359f9e38dc0cf8f7a801b00345b84e07817e381a78cc25b04aa180c70dc06b2465381e1a780bb25460aa263fce871c82035c7644c15a06a40c4369903293f307740ea890780d6241a4e0d35319a926ae33f935e8cdb02fc11140fb81f619b20a2c57b06d61dcc0a248899c4e065c737484b86d620e2422c0c30ade3cd23fed1930a211c3e94e9111030e01d428a46a39c56065c73c461584fa0aa2165c33b056109de1a387b683131dcc3f641458d761fb2099c26502f6188c9ba8258801b4b241a98571025602c400687cd051204cc0c4814505ee0c4c187811d02420de443d887f10fa21844178813164a0d1413b8727054e1d1439e874305961fe413791cb1e923e2c78a8e470c9e0154097803d01d2081c07b81e3106a1ff44d589f91c36298213bc3530ae2) (q (ReplayFast.packedGroup 6 0x11648174239801a101c11c888f257e472c2ea872700ba15fc3d58571222e0d648a9819118a6116c3f487e5066e0d6c36086c7130e2d845d28b4f16e23b142da827306860dcc773887b08fe11bc2138869204640bc34882990f6a12940fa94352272405a22dcc530baa1c9c2b883590eaa04ac22d89eb02422d845a78b71041e0dc24f5c9f90bf218bc7fb832a911f101c11c888f001a01742bf904b18a640345d38b61169e1d8439990490d2e04748e18b9c911f101c11c800d174e2d3c399888f209108e602e857f0f560dac3f487eb0ee21b0411c83590ae2449c625423980ba15fc1b587eb0d32101c3d58239062240344c394d1285a2d3c1a8827b22c11ed61ef903a880f101c02e87b5275103ae0758122880f003402e915304d60d54203805d174a2e9c5a7857f06961f9434c8915271a2e2a457d1071f8e11aa447c9eb14cd101e203915300b921262ee874a880f06444478311036606fc0e681cb062609ac9cd81f500ba1f345318a6710924f245d3840702de1ccc20388af076213ba533c7190e9616648b54a6393d62124a128a61880e335c63544078e66101a424cff91cfa43947998fb321d600cc424846a93d71a5c8b489c18ad64baa447c26b001a2e944c38ba7169e0d2c39994d1210a1a5c8b4888f0e321d2c2b5859925d61df2447d08500ba15fc0fa81910f560dac3b587eb0d321b0411c8915275a0544a599079210a3e5430b91692272415242ac24d05c91a6e36e869b0b691f9e093846121c51f3e39793308f6b0d54a19421580420a0410a47a3a9622f2c5e282f917a519b60a7866c85c315ac2744239a8b2299c5318239142103ae17080ea8e6f06447e187a3201a0484a1b8e470e6e067482047a38322064c0cd8f8b0e6e41023adc1211c411cde2e987e68e5f008400d80d48d37408401280d48a5f04fc7be432b83aa074c04e862e85170c5480640eb81d608ee390828683f70a3c7c541e5821a530a067c34705f243cc885891280bb2ea4a6980cf00ba0d540f287a9269215c495f91cb0e4e193c0fd8b7106c20d0c1bb887b10fe21a44178815174a0a2c5b0827304750a2e1b0834306ee21fc40a882f10f621a40f4864f06aa0da41a0827104770d0c5868b8b060a129436f8299034608ea0fdcba5161a2dc41b0834306ee21fc40a912b189212947af41e5819e2e9c1a58b7106c20ddc43d90ff0a5d05be2b58355017e04aa067c05d001a07941b0826f02de31a46068da128ba21e487e81fb18d615c495f91cb019e3d8463241fb86c20034606945d10f643fc43c90fd068a3684486866118be1ee429885632276318c99d875d18c905be02e81e504de0d8400683431b420ddc43c90fd03f615c41ac92bf239605bc7c5832b027e3d84145432b9ec2033c5fd41fb86860d841bb887b21fe21e487e826f1b421e8c006869b03f630bc7b08adf221a30a4612933b19990a365fe813f185907ee6cf872f17fe04fc7c59237297a209c0fd90491e2a0a34195472fa1fe198491b87b5052a3c5234dc26f001a2ff46168cdf027e4f7c8798f8b19aa209c916875322f2524a0f2c00d03ca3162203c73118c50a2e61480cf8baa033a0f2c05d001a2f4c1378ca5183604fc91b864f0cc2472c653416f904e48b43e2405d80ba2ea2067c57b29521d3c2d5949f1dcd01760c88b71001a01741838b4e80bb2dc41b0800d03ca15c41ac92bf23961c9c327805d269205bc130828b174a0de4806887910f643f44508121023a033c78a812b1c8e40ec7a484f10162101c3af8b4f06e30d0ca448370880f31f491184a507e61102145c26129c105be0f2805d2692472c3278b7106f221fc40a8ba522562cea0a0c343053501760f291cb0c9e4afc39383590ae22dc45d2805d201a0c4409580b1164a0504a69405d974a2dc40f2800d04d62d3c8e5864f257e1c9c1ac857100ba2c9498f814186f221ec4308343016621f4409887f105e21a443c886d21fa0d848f6918d025e05045b0875f10de22fc3cc87cf00c203a436b86171312200c07240cf9ec22e7202ec343045e0d848e5864f06f221ec430887921fa4afc2ea800d056a05dc5928f6101662e742bd8311022a4abc02e876d080e1d3a02ecfcf1dbe53140b7805d019d02ce0f180b3040d07965b881e506f221ec87f939b174e0d1c94341e596e20034607837910f221ec87e90ff03ca51ec1458b25174e40ec33087b50f7214c43c2913a85170de443d90ff10f243f41b08cdf27be27047b08cda83cb2dc41bc887b21fe21e487e800d181e0d84135822f03ca0a2c39b89eb18d6303492386611ec24d4c62f87b50f72319463187290e5e14c499d88fb22761f4c6c0875b0d36223a39bcb7103ca0d845928ba70e5b198488641e584d60de443d90ff10f243f40068c6919be22f429888fb190a0c440f24665894a1102067c855234e033a145c261048a090c0d981b7036a420476f90791ca61b5c06b86d320d23a3ca41907c84eb0d0c1a28c0c83cb003413a900d04c2303c5a7836102ee3f3c1bc887921fa531443d90ff201a09846da82b5045e1e8c5d38989164a19840f2427582ee3f3c15a83610f4600346348cdf06860dd443c887b21fa5314117816f10a643fc4348a61026236d48068261185a09d40f2ceeb0e6e1cb414581e5111d09d6332865704ea4902a62c5ef0be61f3a447c131111e) (ReplayFast.packedGroup 6 0xebc29e830b102d220e5c993531741205e7e4906b032e06747c780451c9914f65838a7715f6243458843af84e21d5417b8121053a08dc1d7453b96362a045628b6a875f0de443c888110da22942c583af093f2c1c2518a76875f0ebc4448e32875f0ebc24f82c786ba0b1a24fc195033a3eb21d7cb59010e29fa11bc23709021072101c7050e02031c16083510fde1aec2bf86d104d24d342e48191062650846318c0d025609c413f8547046e1234468807301aa004409183af00fa14f4101853b18e62ac46028c45187e310424f8c3c8a77318c5998c5f06be0d140f0945d0a7614d2101cfc920da3a2c830906b209e17bc8df40ab95fa0bfc597404f96060c0c5ab40378d7615fc3f683510f56449c16087ef009e09c419d827d04fe02ac01b82031e7248641c59309046e126440b858b12e214ac4be4817918643fc4bb895311962652101c0c70fde1aec2bf934d0b925084631812b0a8e08dc1018883183201f429ecaa50a7a2acc6098817180e14ac6044817868a205c0718bbb105914f629e8c7d963a14ac590453d86be318c29e945d10f643fc42a84a311962a3a60cc1910fde318c9a686bb110601f408d8c19166729ec59a8b33162a2cdc24f8b3e9833400460c8c7396ea2a045b58c6fa5322c6a632cfbb05723d0a60ccc1918bf0c0458c4c1986be0d1429a8f0d206a3eec7a1857513f317bc8ce48838d7615fc09181db00de234437f80ac84070ebc61c87ef18c650849a68755018e1aec2bf812300de2344056849911062a9410189f9068a14f460c945d188f0d745974c1990f62eee87f879318bd27e61858bb48a7b0d7c0f0834528ba3ae429dc8790a7614f416a420384062acc9658e83188e02d4603420386be080c1bc83451b0a507443c48838fde162c46188cd21fe20648008c1913f2220c1818bba93f327e459a8ac5162930663f780a111060c0c58140a186be113ca2e8b28806f0d4416087ab224e013c19d827f015609c435d857f0fda1fbc14482f70626048408e829d053e4cbc12b85c9284204ac2a28547006e08dc55280a115662cd458a890d167d304e25484a3188d2a9629685291911028611b8c630eaa031c0508202846f12dc9de93e10919080e1af8bb506f221e443d942321fe305c9a98c1281430d7c06381e106f20d1443c887b1a76219c11b8aa50142126425b84771d72144462440a180ae04c4246860500e61df406a93bd01420ebc101819518ca0fe460c8a9698cb3d0485a901098330fe4608c4a317b12a966778ced05a900dea1080c7006e2a945588c3f180a2b1625180b525b52a965e88a7a8b9351549a540378eaa50840958547006e12642c588c1119a21b440c837911062c0c2cdc3631c3900de24686050efa4ef41d7803703e62a946088c19184a2ec20f9cbd114f100de0f988831e1a3a1c01b8f0d1c823eec8129013206e3e0c0b483ef0b9107ce0f0835f06f20d146c88d8f1e1502ae35d857f0fda004400b800f01aa095ca0486070626054c04c8ac503b9013e35d857f0fda0d443d5912705821fbc1a08c0d01560c4c090811d009e07cc79c80d321c604ac2a280f1005616c42d392ed0ef907ce2cd85ab03e5013e3f783510d7615fc3f68c0d06260bdc3d58341049a02ac3e686d10512003c016946701aa08bc0278499096e11dc37f8c6318ca012409585450a22056c5fd8c490b1231ae466881906f13196631831305120ac4393815b18ca1d6c5dacbb30a562ed2632c2f718ca1d6c2968bce98cb0de41a2887b21fe317a631c55f0aba156c6634c5f8f6e312e2968b82989315d45be852b1725013e35d857f0fda0d443f7804f00920ac491387190e92173c7d1404f86a2480c1179467005a005c35d857f0fda303417b87ab0682077c3e686d1051204ac2a3848d0c0a013c9fe86950e321da47d182b1247a04f40ad8c4917f52a762918a9c9893080c617c52316452fee2918b6e84070de443d8861040621562948b8682b73d0c786903501d2330c07b404f82b60ac42ed804e85830d4435d857f0f5609ec1b58341224e1fb43b5877118924eac2b5911710aa30bc1608bfa985f15fc35d92d106a24eac6258019185d312e2bf87ab0ad6445c1a8836b04f60d049d580a70d761fb48938551085a4eb40f9874725864f3a42ac27b0682029c8938855061e0baca55806f24b1312635d857f06d61fb43f78c488b3707cc2cd8c32989309ec1a8830f181930ce0b0935e985f1aec2bf836b0fda1dc40a28497092612dc1e94203868a080c100843b08724042616c4e91853154424b4c25810e500a606c2ad0e322ffe8b093f897f70d449d5856b0422445c15887470b692f461bc8e411d0e220406e8bb9914a162a562c7ef0d7618a437985b50e9210b4165864c902f205c1bc4ab78a4614b45ee4ab580920772533cbd7069a2ec2531c347177127e655b9353156927ae2d885a70ef9223e5e88adf17ad220e6198c73158a31bc94c8c10893b12748c547b586c2220c7b047a38b62167c3a7473786c22ea2049d2bf0126472a145c5691d8a1f1a02ec00d00b908e64218fed0fc9017611c805d0e6e0dac3d1836d05151cde44787372962017411c87b48e6f223c02e823922a615fc13687e90e6e0b648068309169d223e11c8b0c8f6b454c145c26d051511be3c2904888b704440c082f0859f0d041678254880f)))) (q (q (ReplayFast.packedGroup 6 0x124c2a3842f02563064062453d8fde15fc35d92d105ee14f425b8889154914f62bf86bb25a21fbc249849101f2151c217812b01620314024853d15532a9429185290782327229ec37910f621fc87f882f15522c1c072807f1f72065429e4aa98a522b8c55488cb15e12c1e42a8bbf11962cca352c3510fde30cc352814d062619fe15782a926aa19fc8d646a5806e1aec619915903ea1fbc2bf92d105821f343688289160e30fc25b86f90dfe40047869035206640c431e85b90bca1a9447688e522e242c433780051dca3e0c10f9013072247ba61fc6bb22b215fc96883510926124407c854702563114385923d2026409481a8ec91f7631048198435046a30fa622c3510cfe088495d949c9883400481a8ec91f7602ae11a80aa960f1aec3e686d1023a048458386f90dfe03fa583c7cd01f204847868e4100622c1a61ec4970032509a619cc3309321bfc37c87ef0d7600dc16083510f9a1b4461e8c4120023c3481a90332062179431e86a511da42c47728f83109e1e440aa8c0d235a40da620c58b119a20643f7857f0d764b44620804f200131065628378987b0a2408e812101ff3d0c7868e41206a40cc81880e90062179431e80f701fe1a92619c57f0d7600dc96882c106a21fbc24984910a8e10bc09580c5183230cc189928e986700b43e686d1051244445834c25866a1fb260cd4ab22ee46b42ea85cf0e152c1e08e8ec91f76056c407c2352069055e09a813b101d00de01b8157046f1a1425a88448427151c246420ba35a0aba0abc0370d7615fc0ab870504c6084c1058bfb154a08dc1e089ab0159082e10981570fde318c105472586160de2105c03704c61c143f786bb0afe1c945df8c050fda082c19d89ab0dba15fc35d9309220202b4a098b06980b0cd41ad927517a31c9c5dd4bbf8a522e625ddc347271e09da583c3510d761f64302919b282d1c9601b87ef05ee08dc6024213806e055c13182c104ce4a443828213093f2a045b58b3116ae2c0c25181691fcd084e16087ef18c600dc0ab826304ce1c1437d821310f621f444090ff102622942c585870aea220c11b849f06161c944d5c06f00ce048a392c3510d7615fc7719101015a4ba4a09812b079a0f0434d854504fe1da4392872704ee2e0c14ec61d0f3d08de38286bb0afe047411b83cf19c108de13382630e0a1bec1a886bb0afe3b8c88080ad1ec64ba4a09812b079a0a7492b82a70d3615143ec872482af00dc16087ef0f56055c1b694b7221e26ac0a691ad06260aba0abc7ef006e031c16083510afe1eac0ab8499096e11dc37c86ff279601bc0338071046e2c1c552812305ee0de443d887f21fe20bc5ac85150a221f642a293b502560844058875b01c229da583c58b118e2334417881904262a045818b69010e038a109c379061602ac2278b1082af2c1c10987d90fde1aec2bf8157091a02b42a8806f00ce14640918bfb17762f420abcb07006e084c19b81570fb20d6c3f782c106a215fc2408073222226b49e5812b2236193c379915f0a8a2efa5e8c2f7023a0de42898bfa977f213c17b811d0242144c20f8bfb214a2c445478b8316ca309459f4b0784261f6416086bb0afe2c1c24680ad0aa201bc03885192072406c7dd8f4309f20b145af4b07818e1fbc109835b006e0cdc0ab82c106a2120403989ad279604ac88d864f0de6457c583812117a2107c3898b68960f2c1c5df84a32049302681690270f163ffa5e8c2f702422f448528a8e980f0d7c6234237829a4c0a109c57f0d760d44160803726121fb4603848d0aa202b403785470256084c13f833b00ce4d343d58c09024614449da829d06261bcc11b875b156d30261a886bb0afe4c243f68c07015a019c03782c1269a30225dfca7b14fe2efc53b4c1389464b6a583cb3516b62efc5834c0984fe0cec35d857f0fda1eac091901b204a39049da829d06260f8c379875b046e2c12109c7ed0f560d0410982110e160ac428893d522d5301e36e860500e63b8c9e5919b0ce9203e2d985a127d1022e01883d5277a022c08c881d01ce3b6a389d0251c820fbc80945c996422ca462f81f3a6a60d1c88f4037806e1f641b6835b066a0b041a887ef0d7615fc2e48c63284204ac40781f30e0209a4189933505521c9c10f81c10e26107c60947138e26301c6048b3394f2128c58f480f893212dc60987138b16301c466881906f2517462f41f38a8e1514a108c63018e1234039911101aa0044599859d0b4a16ac3898725076a1a54393870b03e618d40c883130552163c4078c13954a205e63e881722165172407cc07101e317c604d45d181221ec5428a8f21fe232a604c34528ba21ec44090ff114a1edc2c584a3171d203e8058fff1f6a38e48028ffb200e3a0c09885f301ba18f41bf83ef0b86203c45d4c0798e62cc20f9c70b277a18b4205946f02c20bdc0f98bfb180b0de45ddc87b21fe2d66291888283e714ec0f990331d0e07fc7c14b338a8a2ffc08e83130242144c619859907a6189c385915f083d2ace2138f390ade515423343af8a522a1a101d0311c820fa480d40378d7615fc3f683510f56449c16087ef006e1c04382930904063ce411f824304ca466c1a0827d24320ebc5598aa511122b16185853c9567026c11b4ab18a5a2da2444c37910f643fc40bc85518fa232c62543af8afe1aec3f680c70a76) (q (ReplayFast.packedGroup 6 0x2da55bc27d25092ad62cc92f09567157c2ae8ae88023004400780d494cf20dc26e488f94ce223a511c52d0a52288a558c13703a52aa62eb83ac953b175c621404f809e0c2c1808b0095330dac3b594f0948701b4022809e935b44440eb4905808a30e2151c2a32765220e3d5827b24991eee2ba85868cb3196444187bb032e068c70f48838cb206940cd8e1e8f77388c0ce8f708cb319643dd8193033e387a3ddcfcb032a393a32ccf911ef2066471444e38952126c54c449f893e138c0cb81a31c65138e713819d1eed127e7d68e6f032a3fc2165c34f02b2173c1658224887b10f47da8fbd034a38b221ec43d1c86066c71c443d833a066480142c182420aba0c3c5230a5232720abc5b528ea1a6a07fc5d9055d03e67a08fb91c7e406403f8195261900de3f786bb06a20b0401b93ab01fe1bec3828ab302ae05bc131820d135a4ba42a880f909220d442bf87ab0ad6445c8ca84e90e4e1d1c39f83b128320f042da8ac506b6061c4b48bbb1321061e2af855d148503e61a88037275603fc16087050df62acc0ab826301f2220a0abc351275615ac35d857f02ae124c2a8842f0cb203120abc351275615ac35d81570879056e2af855d171d03fe35d815b006e0b0407f8187096e1bfc271849f0aa214f230ac55f04ed14f62b5835127564654274874709c9127e1a893ab017605bc2bf87ab0ad6445c94084970aae127c81f84c7055214f409a93192716048a271c2c1006e056c1a880ff030e1bfc35d93ab09c6185475480431569185635d82c1006e056c2bf92d101fe0d440c384b70dfe4eac00c856b0f564a0424b83d30c0a213a271c351275615aca38849f0aa21964754449f86760cd42bf87ab25022b1424b41878afe1aec96883512756124c2488551085e061c06291592222127c29e814d26b9127e2bf86bb030e1eac2b58351275646542748747247a138c1d8870b02460f041e282210c2a04620c3c56b06a24eac02594ab25d60cd419d8ac481ff0d4401b857f0d76056c968856b27560b043688289062604740908905096e1be437f87bb153a03fc112833b066e0ac43f6874722d613943028c2c81ff1f3400c80ff22a2237c12c40ff830e127c07f4a9d8afe1eac261928108da1442482c35102420c4c2bf86bb25a21eac2b591172756124c2488551085e48a48ca84e90e8e1cfc153804b247a0ec4062870b283219d4710894c82b715fc3d580370ad6445c1a893ab05821aec0ad8a9d2502155c21e84c7096a2aa40b7888306da2412554c4c7236200640d54a9d86a24eac2bf87ab0ad6445c0ab816f11060db48968905a24e4862441c9ab2201056e1a880372756031c058856b05821aec3d587cd0da20a2417b8313023a04840ad938d01f2126425b84710df21bfc94092a1252203fc3dd8ab106f2388443f912115391eee86182a709dd03e61a8938d02de04849d5856b0d7615fc07c843d21ee15448ca84e90e8e1cfc1d8841d0de61884950869a82b71aec3d587cd0da2055c940843d096a12dc37f90e3284200b4024822f22a24cbc24f815a8e3f157c2ae8c9a893f388455b443d8afe03e424641578aa2109ca8584e881f315fc240871f268502ae5b58b6909363b4a01bc6bb0afe00dc0558705092610bc2a384910e024b44160835101f2099c1329111062604aca2480c481f31aec2bf803701561c14249854709221c0497792d105820d443f7812b01f2098c1068217017e10f40ab82a91c0e0cd41e78ac4887b48a42178c6306a215fc3d5811d02421eec5548ac5066a0d6c1588727093e31245998aa5087a2eec482449f98c6220c24f4ac58fda466c9f04aa986a20f1420f86a5076a0cd42ed82b091070bdc21e83790b0e21ec2ba90ff11051eee21787ab079e08243ec86a481f31244914857f092610bc21680c504d20054024836d22a2097c3aa81df0676303415882f70e4e3c1407c87ba920b162425184a9195d1eee40b87ba9113241446247bb96362a045b587bb16e9205e1bc8713920a21f2352c351224e4a8c1a0467f9d921c4c78690351c823eec8128031029514f61899428887b23340b6c819272902ae01b82c106a21fbc35d857f0d4a02ac189816d029a19fa0b6d2d1111212dc07ccaa510aa2efc63e8817121a0d7453f40ab8d4a1fbc2bf86bb006e4b4463192ef058214f40b680ab093212dc37c8aa506a2055c2bf8bbf180a1fb4606833b04fe4ba411281590b6a1dbc5ac8c4922a902ae1a881570d7645642bf92d125de124c24880f90a8e10bc599812b017e311438591e3024601dc015810f17f6456442a84a31d8e3ee481480ab1ffd05b601b86bb0a7a456435287ef0afe4b4416082f7023a04845548499096e1bfc5528c6310aa2efc1a3837910f621fc44088a121fe20bc4528b5904ee1ee42c4870f0a7210f40b683af158a035c21d8e3a958b10fc07283f309aa2dea0b6cea31d663a7c7618e1926723b2c030816c955315fc9778351092612442a3812b017e2aa463182f7158a3066885837896672bb41e08b078a5214b456c4aed8a4614a45764ac5885e15443d58bbf16b20d1c3dc8209079e193c3ec9127276a00ac19d80f08a7b15fc35d803725a20b041a8853d22a209643039229187a48ca29ec6a50fde15fc35d803725a20b041a8853d111212dc37c8aa510aa2efc5628c7d0cd24012444d2d106a2) (ReplayFast.packedGroup 6 0xf7480e4e1da0a20f7482d443d887a33345f9cbf317b6146c5ee4bf38a4e14845f94e199d82401c7da92cb046a2ef26dac5b503da505a6cfcc4118eb396463a8e6e84071dec101903906f231b43af8c929b23390c71d83db1c79363e2a8854709d5311e20f8353188e087c00a93c725c934ee1a987ca99df3e6c4604ced8aee44ea5dac06f176a33862bb8361068a3ae266fc0810255335e1a98cd699b71fd41a9848b004e30fa66bcc4f0f9533562bb83611d71333612c90351c82404c8188ec91f760fd411a819d1779330e635858a9963127c13484e3045e01fc85d8fe7217a399c88385c5277d008601080130189327696886ff09261244216842f0bf6326c0624c89826a3272245cc890fe9120e2b887ca805b00b424586b10d6e120c35f86e3006e1fd41a986dd191330f42b8838d191132a605c87f4994738841518d9519e206746b54c4586c23a9a571c54f0aaa123254dc6f901e1289e19d827b27c911c61a893aa81e3526c3fa402d805a00dc07887f483530fd484940f98d06526a078c3512756526c3a28c45009613ba039c49f09c64092037c52d17c900b6016834f01e200dc3fa868300de109c25a856d289e312c233874300960eca037c02d00e6098c01b87f50d060d3c2b8812b041a4404037812301730c3c1b780f880e700b41a780370fea15c409580bf014a02c407886830f9629243a190c9018e01cc0919415055226ac797813527963e0405c870b08f611c488b8c3d01da486205cc0370dfe18d42d381a9156e289a039c02d069e00dc3fa8571025602c407886830f961d0c06386d106260c3c08e8185054e4f2c0398a9b0e16126457180b895371bfc9178515144f289c5528aed152e2a6a620cc4121320f748574c9d8272089263ecc411cb231d61ed8e6098830fa41fa908a982315742ad8c9481733e0c72092db206202e480d4c09868e513214fcc09087a138a099c5d90d2900b60788037053e31f4099802c956f132c55b4ac986be5172168c2d1021104ce1a983130ae204ac87194210266005c00a82b30f7a4f12016c03701e200b414fc7f5096a2b22016c0f1005a126406380370fea0d4c2b8812b0162528c14f8ae3954a0ebc54dcc2f01c10a7e2c588cd1032231c41780e1053e29da29dc55d0ab62b8a14fc7250a7500b607880c718fa00b414f86fb0e0209a4123823f04860d4c3d4857102560d043e580b129460a8432c84e318222a9461780e10a522a6a617c82f10fe304e027837898234b6c53b429f805a0a7c63e47c18c6a17ec109429f86a615c409580812946438ca108335067645dc12b93e50f7a17f4385402d98fa00b437d8269048e08fc07cc3530f5215c41a0829f0f9500b663e80f1005a1c2c3e087bd01f204741878353188a04ac00893ef066a0cec12b932f24522bae28a815681f303c463e802d0e161f0401b830f06a6031c575402d806e1bcc608811d06a615c409587cb21c61d0c8d782a7005a48bc2fd85fd0a2a2bb454b80f89823031c18783530ae22bae09580b1144f289c8124ae1822a501254bc4a9094614a465444e389c6304454b4ad9a1860eb42ed82ae95930d4c2b6944f0d024b72563c5cf0ba60aaa513ca27158e126c5648aeb090e2b8a563cac715b22b5c570856125c1289e60984a918ea32a465884878ab64b82078c0f10c5a12dc243841c908b157c2ad8ca28fcf0d845dd448781e2121c3f347cfa2220762243c4b70c5a107c01b87f506a60f0403984870902099437d87cf04fa30fa3e7c31306a6289c42287bf22021f3a422c353289e087c15547e781e218b425b841d006e12dc078862d0e16120424383c10fea1f043de8c41062649d20abc5230a522e4a078c0f1193a1f9c01b87f50d0612dc1a782130f961d0c422815694930d3ca1d48d38aba156c51b47cf86a6311c3e593a10e860ed20abc3b5082d03c625b87e7083a189c31086f30e02327425b87e7006e1b44941835104260f543fa90c90f621f2c39e812b0162438c218842725ce12349de854b0ae6528c078812328de1f3c09d90cc81e34f4c3bb835105ee0a7c08e80f102ae2bb44694157a7a61ddc0ab836f2432234c0efc5230a5229220abc6ad0eee031c1a0815703be18ec469818706f221e443d887f21fa218441780df198644ec61783450402529c2e280330cd6238c4748ef105e60ee404781951f6d330e291852919a5234e7c18fbb2036390481c8f43032a234a64ec7e7096e107401b87e7096e084c379862100224d443fa8c9b802a005c645c35319134b8c3e542138a86084a642c5772229310e0098c428fcf0d443f386fb07820f0c2438481071200dc63e8571187e1f2c01392e3278a19340f6826898fb00dc3fa4c739f063eec0ca8e40989715b42304c4184fa3102624c59d25fd311e33d86810769310619e827f24e51f9e1e083c3090e120425b803706a20e243f3870b1882107c2eb915f076a117c0954c458ae21a0c34090e30255310600a8c410fe9310e0269265023131061a892e50ae21ef413f93f08fcf0d441c486f3247a30fc00983510fea30fc2b887cb004e04ac97193970fcd30fe3fa8c3d0ae24ab43e54c3d8fea43248bd418f831e143a619c135026e0762558c135156130b61d880150b69301681a8fbb1e863c344fc900097f714b46454b59893e2532562cb23174219a45c440b78bb2))) (q (ReplayFast.packedGroup 6 0x3f941ec8fd695bb30bc56e849b15cd30be25484a3195930a661490f095af129c2568ad69853437c26a90a698170d1c9b18c851186233487f881904ee1e1c1ba4bf384f60c3c1564bb59e1209da219c5290e6215943d084bf0aea47ac46088c3106e43fc26e87b70f660c74219854096b309fca3590cc96670d1c330907b28b91b6e36d8815118d2bb62968a9a95d70c1c4724ad98a5a162a554c52d153b2ee44404a9b8b161114a6c4a638d8e15fc24647b586860c1c3da4a4b8cee492a524c30111cb31ac701480f8d0e1d043e546c58aea148c2c3449f893e1242358c367190919fe70f83f507d2403a31dc311236d0b3602c82cc8b5700cc97a41e5862207922c8c1f1273915ce36293508a7b00cc03f45338ae24db2245c34923d912161a491fa88e70dfc2c8446d8abe4c8a21ec57719de161a171d45d14c50b2e72c83ed1cdd0a7e4078fba84a715dc589420d96ae24845bb42038a42149c52541858aee15d45d140ed8a9e123a05cc5db076901ce2bb8a90805b153c2aa8492800301cc37f8705000202e437c86ed096e12d4016803701da4fb40c6853d15b20d3c095812326e61fd48648d3b149250541a0818504b23894427418586de0454171843c81db02e40918073000200dc23684730df20d3c3fa90c9187a03e42b88f0101da30fa05cc0730e0a00041a786f919121bfc37684b7093200b401b82f7023a0c3c3fa80f90ae234ec0c280b925b207b4106818d040608862bd85108407055c2c588cd1032080a106c2a706260e2495392e3079a094c666407380020d3c016803700e61bbc37d826309223e9c1c4812b041a085c6548123031601dc703418b869e03c609a808b82760aa2039c0f100020d3c0168037271a01cc9b9812301161b8c35f86b70d62322416582211f2e1fd48648d3b1916313c00f857b0316491414f42218d621adc371822085970d3c3718c890d621adc20e8221890a11fc245408b869e12447d3870b071201dc0958221181501ce000834f271a00dc189830f0fea432407c86830ae234ec0c28c890e160a9c35b86b101163fb466b80730af6094e3ad8bf281e3000401680370dce12447d383890bf61c041a786f319121b9c1658db50b56322c3fa4001806e000454d80f0831b152c61440f1800200dc016818d0dc603c20c6cfa724c213ac3a287f48003000454e818d006e1ac435b86ed0dc60d443fa85711a76326c09587430e7a022c33f80c5004600949bc408b883a0f04242847f19b500060c68001011612d437c8705153a00b401b8ad906a243243fa81230ae234ec09587430e7a00640108253023215ec78084970aa23aa428780491d7e077432c8259009e3862129c35104f6528ca2f81db018a0b8c05382528117000454e818d005a00dc045849124c23e9c1a88123025623443fa83510df60e2433d86710f7a5274a2d93f703b602ae30485b4811700b40008a9d031a048c7d3835102561244468867f006e1fd469d87430e7a02ac0458aed152e3b4a055c491071215ec9b78e31085e0054062408b892201dc46881011f4e0d440958021006e40fc08c827b29463b5c961945f06b6031421784930ae6022c2ae855b198233242998c948117161c46088cd015643f440c945d162a2cac8b38b2280032a7401684b7031a00dc368841f1f4e0d4409583ad083a0f041e2812318864be4a0c82890fea1ec469d87430e7a0ed415287770862109c05e910905520644619918525c6043431d8157083a0f141ea8b3315522bac0298001011620747958f2911ca16e43354b339dea3b643c58ef695d72aa406d8ed295533934737878b1ce52a760c6802d006e2a7437386ff09223e9c37983510fea048c0958077193a15ec7e94a9d8dce00b437f84910bf60e247d386f3031a189c31682a506a2337a152c13b0549288e27584e90e8e237e02583b08cff0d44213856f25ba118432582ae893f4dbc1e943ad88be2a72152c33b04fe50420efce250a1d06360c6802d006e1fd4a4d87450df21b8c8ca8d8f0a96124a0c6c18d0d7e1b8c01b87f506a615c4095925d017106360168037054a1bec380870509223e9c86487f503be34ec153835307120a2409592dd06260c3c0c680b104d20eb45528a23166630bc9e28a9701ca0f3403f8bf3034606547f443ad893e32c4271807f0066399a0efcfa7092250641e08d3b054e0d4c1c48313031a09a49e281df16b10a960168037054a124425a84b70df21bfc24884990fea0c4c1a9811d0ae20c3c69d812b054e4b6400c83ad0cfe237c575467f954a1d6c5da43ad85ee162c4668819199a237c28a8202854b0a9437c86f3071200b401b87f50d021ef41d6831306a62aa47d3830f245204ac98e875b09c638b21d6c6812832311a152c02d006e0a9433f84b50dfe12641c487f506a638a415387bf075a0c340eb81370c124f1488843ad8e860eb41538e2d861e48a46668e21154a2ed65da855d0ab62f9a714c5711a7519fe152802d0e163e9c2fd80370fea34ec18991ae854b00b401b84b728320f04385862d080638a415282a71c5a150c719813703be19fa719c3890fea4f1495381570cff39047dd8f83032a19fa716ce29054a12dc385802d006e124c2a387f5193a04aa714c02d006e38b42a18e289c5b12dc01b84930a8e38a669d87f49c4f39241ed8e4a9c470fd47fd4e1fa02a) (q (ReplayFast.packedGroup 6 0x341a739c7af0f5a0e24a654d238092085c8714c818dfa32020edc1db0be61eb43d487950f2237bc2ee890fa8561d2241dc7af0aaa153c2a48dc71b720e2479f43bb9f42486a0edc1c50c1a076c2f9883b1ce60eec3ca8d7487770fa402c83b71c5a18340e28191121e10748f083e9006200bc6a38d451f1a20046a58d510b7217fc1dd8d4c921f0fa4716804d1d0e00c40178d47042e114c40090e31aa2348c2ff890f1a993a1e1f491f8805f00bc0188d0a9ce717cc0e28e418f2a33ea41dc5df070e07142f987af0aaa153c2a48135107633dc79f878b1a0920ee0e2860d03b620ec7208dd119021bec6ec4e41907617cc0e2860d03b6177c1c387af0aaa153c2a481351e7e36cc64086fb1c9136ce3c58002907717cc41d854f0bbe04d41c385490f5e155479f878b1ab338fc6f8483b8be6071430681db107635c46ac88dd05e637342358d429ab330dc989483b9c5a1b44640883b1ba21b4c6e985ff0f16375a41dce2d0bbe0e1c3d785550a9e152409a8f3f0c021e2c70686d3000517ce0e28cf31ada17cc6d18e2d107636942fd860103b636ac6d78e411c5a17ec6d58d5911ba0bcc6d4846b1a81356671685fb1b5639cc6d9483b9ab220ec6d54d598be6368c71681c519e635b402b860d07d2076c6ac91d11b674c4c6d68c810df636da6acc6d1190236b43698daf0bfe38ec6d945f38be6369441d8dab038a33cc0c882cd1b5120ee0e18d868be71ebc3d68135071217cc6d585d3299517ce6b686ad038a33cc41d8db30be60e240c8860d07ea076c6ac86011b5e3a548d98e418da21b4c6408dac9ab31ebc3d681350b6a0554743483b8f5a1eac28686050eed1ab60e2819106720cf4175883b03861ab46798d6d1b56356402b85e91d1636cc7478e911b463a4c3d687ab23661b4464088f91c8236b274ac0571d2723741798d569d23071467981910a9e04d41c385490f5e15542ef8f3f1b4a3504018930d1b513a3e1fa83e91b4636943028e2c9d1707143568cf31ada015c6ac883b038636ac0c891b910b20bcc739921d1a813a1e3d687a90f0621246d84e7387fa36a2720c6d31b5d35fe21d8ef28d5b20ec3568d7f1c8139363d487ab1bfa1c143f94e418386363e3c68de89aff1e2c3564d7b9af61bbc6c04c818f5e1ea46404d638c0238b47204d5587ca33ea641c7af0f521b443698cff19030864a36477f88ea3402356c83b03860cf419c82eb038a06443d687ab0d5a1dfca228d048eff0e243d785550a9e152409a877f1aee35546bf80550c0a3cfc71685dd1ade35f46ab8d75190620723bfc0570efe18146fd8d631eea21641798c8107fa37c26abc3f523751dfe02b83890f5e1eb43d581351c5a16d42ee877f1b1e355c3c04d8f8f2238426abc7ad0a9e1eac2a987790a251dfe3bf8dbf1bf200d4047881d1bd2320e8a191fe8eff1dfc6df8c3b87e637a23bfc3fd07ea36f2356c83b03860cf419c82eb038a064461d8e2d1cba1ab43d687ab0efe1de4682477f9aae1dfc6414d578f5a1eac3bc8d628eff0ae46ab877f1eea373a6abc7ad0f56215c42c919905e646f404784f1006a1e046e34c838f5a1eac3bc8d7e98770714356883b038606442f18c3b1aee33ac6aa8d7107d2355c641881a9aaf0fa404780311a71320e77892111ae930ee0e286ad1076070c0c88c3b0bfe37ec6828d631bae0fa47ba885905e6320604780311aa130ee41d81c3067a0ce4175860b0a9e154c28887ab0ef530de1fe8dcc93eb37a41f48cfa90770cf419c82eb038a06442a78553026a076c2e98e4d13ea178c31185f70bf6146461b8d051b6635fc6b18dd7107637c261bc6ad06720cf41758d871b160cfc19c82570f5630ec6aa8d7b057a13e461b8c830d42320261dc08510b2226c6c78d56986f30dc3ae8c3a9ccb37241ee8d0693eb04d419e833905d607140ed85d31c9a1ebc3d68e2d0b6a0e2419e833905d606444fa8cf31ada35646d48da51cca368a4fac54f0aa60e2428c8e731aaa35c46ba8d7f09e60af44fa4e73871239742a785530a3239cc6b18d5d1002356a739c3890f560ae450289f50eba34146eb8dc71be2399601a930c9cbb397467d8dcd07ba36f272ece5d19ea0f9c6dc4e5d87b20fcc67b4e4d8f5e1eb42a787ab0bf21e0497685b49c9736a41f28da49c9336dc3c58e149c8311d46dd4e3f8f121e546d94e3d9c7a0f6c1f28dbc9c7b37341f88db89c771e2c3c48da89c67361c3c58d9c838b07140e081c91b2a361c3ca8d928daf1b5c6c586011b3138b63d787ad026a0e1c2ef85b49c53170426a84350729387e2f385e91ae138666e78dbf07ba33f2703c5bd0b76371257ccaf907b60f947494af99d220fc474a4ae98942197c2364ae795d22be43348ae695d3198c3308ae89b1f018c27c83be9a7717a47584c0b86c2157c6054cef8a52156c9b14cdf8d423a9a66dc34d0cc211b266bc4272301235e01a85c307350946074803d01ee20d412888cf109a235c0a44cb1854e52b2654cca919623992666cccd19ae42cc1f190c499af0f9c1fc90ac999b39d473683df1cc9330679a8199032638aa658d09107e642ca654cca91cea0f748504ca987b20f9c72e4c9d83263f0a64dc2b5119e460a634c21724bd313e10b93d69887104c6214c478bea3f82621c1cf24ed30fe82f83d920a930ce87284db1e590a361468c68985f) (ReplayFast.packedGroup 6 0x1ddc3bc84f105b2311c6bb49f593ea187a649cbe317b61ce45e04c839d3e364c3828df290eb37ac936887490e71e0c4394c4f85da06647774bcd9aee1d5419c833d1b560bb40cc82bb179930de3d787ab048a50c25dec11f1a0d27d6683819d1b0124167098dc91a7e354a470c78300d237ba3f9cdad034a33fa234cdf51902365222ec5d308ba11a40348d930f0a366a234c5d300d211740d887af0f5a153c3d581351b3a17e43bc87770b6a18c497686ff05b6364c6cd8793201911762e981b119021c0c31885f900d211747008deb0f0a000a22ec5d300d211a464081b10e063cec31885f911c2178ca0f83810c7a11746e28dbd1ade371c2e0813107721c547d8445d8e061ea43d5845d0fe637ca22ec5d30e0606c431885e308ba2412487c1992441117622e91fe920b1ea43d587f11c2523860058dc31bda37fc70685c3077222548a187a71a9921d621d8d168ddb2f945f086a1177911a623485d3076e06c42aa854f08260b74482849688d3174c0d88e8708d2340c31885f919f61e1468244698ba601a63d687a9121d002e1ea800b00d21bb48618e5c85bb17dc16e446388c206c42aa85491902313c2344461836215542a48463263a1182376c6ed07aa06c431b885727ae085c43a859500d2002c6c588e119f20f7c67d48e187c60f9c6ed48758dda06c41ea863710ae4c74034800b0aaa152423086ff1d1d215e0d885550a92215c92f84630dea11a242bc33f0aaa0ccc2a4868508ce1c0c11446ed8dda01a40058cfd1b9e0f9c4fa46ed80d2002c37683e9186d1bb66aa8cf680d31bb4033854f00161554034848e82eb238c86140698dda019c2a7801f00161ebc2aa87ad026a05d40348dcf0ba6320c2da40698dda01a40058d5b00d635c40d88339067a215c17b819b05720bac58041758dda0ce4034806b03620cf40ba83e510ae0bdc1758d751aba0ae40cd8b0090af002c1ea85490aa638f4725864b10933aac27541758dda019c034806b00a2002c0d8887511c235dc6af8c93045e21242fa82b902ea215c8cc8de924a23522649cc930de209b2649c54f27b52386376806700160f542aa854f0ba6238243ac6ed00ce153c005855510ea3654641c5f7092d21d6376801f0f5e1eb409a8e2d0b6a174c6df83d91bd11bb60d8804507aa027a005c3d503621bb4521800a909304846d546ed8dda07141ea88491b7e430c4d9887511c526ce0e28d9491c706c42aa8549249231a42334875909207143768dbf0bbe06c492f83d5067e0ccc99284e51c9a08a2424c6ed07fa36f442487831c7621ce0ed8dee9093153c1c481350a921ebc2aa85df0cdf3cfc6f846138f161e0c6d181db1b8916ee31e86d30cdd002e0e28cfd0c26071467e8c930b761bb467a8e2d0a9e0e2409a85490f5e15542ef8f3f1a0a02ac67583d50bc606c40e28cfd0f56212447188cf0c3a002c0b9875f136516ee09a86ed19ea177c0558ceb026238b43008d010a9e0e242a487af0aaa3cfc68285e303620f5492f804d038a33f419f83330b7633e499284e5109208a467f88e70c7a21cc38a8d0310ea1e2c6794c3b99fe492467848499c5a180468090c3086206c492f81f50bbe071467e833f06664c94272822919fe320c88246ed8dda0fc41fa83d519f606c452146ed838a0f540d88c3b148633f20e2c1350ba639ca0e1c6ed1bb106c60e28849038606bc0d681b1026a02ac2ee8d951b0e1e446cd4849838606b46c542cd806a3ba2055c7af0f5a0e2405541c5838606b40e28cf1038606b40d88d9503860b34716860710921e543c58df09093070c0d781ad1b0d0b3616681c3035a3a2c6cd805903221eb43d485dd1aae20748a1874909a22122745c1c3035a3622166c1c3035e0b343c88da2859b06440e181af059a3a2a70cc7ad0f563862745c7911b51386630387769b1f1eb43d594449a7f0f6c0854c9399f216ee1fb8cfa838f38b42dd81c698ab37143c78dbc909316f41fa921a8daf37543c18dd68b7716ec6cd41c79b1a0fec36b861e8387070c0df81c703b61ab63568d9a83b71eb43d481da8d57015c6c592350d551ab63c78d928d5734fc2358d928be7206c7788c4709e21dea0edc2a71091071e0e181c7037e36520e1c1c303b617cc35687af0f5a1eac09a86ab18aa0e242da85dd1bf2324c286877699271e1c6fd4c558386076c3558e2d1aee07140c88dcf1c32315463dc7ad0f561ddc3bc84f1056a3a42355ce8b03b6070c6bb81910f5631543028dcf0d561dec15a91a907ce37a2355c4f11bd21aac0188d4898ab076c0e185f31b1e37ea502c7f31bf9070e74585f30a9e0ce419e8553026a070c2e98e73140a188c2fc862505da3a8c28787ab1d2a315463d8c7718db1d7470a4c558f560c04649875f1c2931466288c6d05fa3152751c1350ba639cc6c583e71d3f37cc74ac7a90f561fc2747ce651bb1281609a85d31ce6070c74585f30d5a07143d787ad1c5a16d45028db9006a39747474e938dfe3762747c1910f5a1eac7498d711bae488442c82f325e5281674783dd1d2a367419e833905da06443d58a050f1a35d2502c2bb140a1d747484e958f5a1eac749c777022a1de2748d1a5188d3a3e0c887ad0f5635bc2fa8e8f1b8e1ddc3bc84f1056a39748c191dd25f93a3e6b781912442216444d83b91b793a2e0ed81c519fa070c6784e878dfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a422e83b7036206743288cf08e2303644d1806908ba11841db81b10aaa153c388865517662f6c5f38d231a1a06743b28ce497cf34940ce819b19ce04846944bdb876e15542a7931697670edc2aa854f1a3227d6024821721c6123a06cc6d113461d5c034845d076e002c0d885550a9e2ecc5ed865501b237d46bb85c3107f20fc68540d98a9e15540d883b708ba268c32a875701b2467c8a188db0eae16f42f3845d076e002c0d88d350eca27d25edc6d101b2002c0d887ad0dde365c6ca8d270b86342c06688871ad63bc40ce819b188e33c46c384f11d563bfc7ae4bb393461b8c22e84610d2a3682454c45d076e06c43b28cf081b3017c06c88a8912f1ebc3d494fc8eaf117423083b70f5e1ea444b8dbf0ba61d5c6828dc08eaf225c6df845d1b760edc3d785550a9e1eac3ab86d10daa370c6c489a98bee1b3c125848e8eaf1d5c4d1c3b708ba2b8a3abc64f112e36fc2e9845d1b7611840d887af067e1eb419981350bee16d400b81610eae344411484390dd629023abc1b1112e36fc2e9875693430edc076c55501d9225e22e8dbb00d2118400581b1134234ac2e38897115a362434a8dc10db2184c6e389a71a2249b42ee8dc50f22368c4d18d3f19ea06746b749a78872036425846958f5e1ea42ec82190d29268e7558c5493431834034845d076e06c43b28cf5033a35bc0668ae28ecb0114328c0672635171e02f922480d3117403484610f5e1ea42e38dc10bb21a344d486e31b91171e22e80691b76118400581b10f5e1eb43d487ab026a193c2e38dbf0bce16e436c861f11b21d944d08be317b22f8433484391766344410b870b134635347ee8dc70ca235ba4d1c00b036215243d485530bba05642768c931b891d962e38c828cab033424746519de2233c1c081312306311c3b287670ffe300c32a8bf08b8f01a422e846103621ebc3d687a9026a174c32885c71b8e17e42da89b1134a197c4d747638bee2b8a2e3c1b108ba01a42e98dbb08c20edc2e384391a221d5e9368d888ca30edc6e486e715c5171e3aa854f0f56154c2878be880d311742308381001606c43d787ad0f521eac09a85c7007e2f6c2e187630ba601a421a8bd917de26944d18bf11de616d444385e30bee17e43108bed0daa194470687570ffd01a63b185d317b6171c22e8461001606c409a80690f5e1eb42a487a90aa613b46f18d3709b635445fc89a70cbe16d43108bf68ec72f6c2e3803f08ba118400581b10a921ea42a987630bba13b466885e71ac2378c26d8bf917ce197c8da4d619dd244cc6bf4cd19bba37e421a84db17cd1d8e5ed85c30b8e00fc22e84610702002c0d887af0f5a1ea43d581351ac233446ee843517de26944d18bf11de62fb432885b5110e1b542f188cf1bee1ffc7ee85ff1aee37ec3b1918299a335845ed845d08c206c466884350db22fb2668c5e717b6170c2e3803f08ba11841c0800b03621ebc3d687a90f5604d472e926d19a23454369843b1a1637845f789a513462fc444386510b6a1ffc2ff87571bc9397622e8d8c9ac32f6c2e185c7007e117400586d11ac2179c30f91b511b6135c8a18ee91bb535863688bdb0b86171c01f845d08c20edc00581b10f5a04d46ee843517b22694779841911160114473816103ea44149bc8df699a3170c2f3861f11b6450c7748d0b1a292f6e6ae85c7285611741db800b03623344306841517b6135c26d8dee99a3171ca15845d08c20edc00581b11cba358426d8bdb134e105466881b10f5e1eb43d48135263a176468c85b50c421a3272ec3330a924c7a6d8cfdd15c52fa65f8875d17d1000e3d58df52416000a6bfc5e70db246ca6b0c1b11c024c7468e4d5197de1cc45f34d3797b613546ed4d0b807635fa682c68d0dc22b8a668c5d30362346c9368d96990711741db841493530edc57145c788ba11841db800b036235144d48bd92856171c5f38d47082e13547558d4e935306c421a84371a964c7468545c79a8e350422e83b7001606c419987a9067a04d4a1585c70bba174c8b08d4f082a324a2e3c5c70f1a35422e3c5c7076e1ebc3d6854f0aa626a42888e251a72320c3ca8d48990717e463d49a993522f742da85f90829171e3d687ab09e213d469b8e251a7246a415a87810f2a17e46a4445d9aba171c62a8c830aa6152427385c719a211741db800b036234146d88bdb08361e3c2f38d4f110a221c7789211023e35826d8c4d509ae353a682ce5d0b8d2f0e3c78db08b8f3344641845d076e002c0d885490aa636fc6ae84e71bf213545ed841b0b8e36ac6fc8333067a352415682931785334622e8cd11906002c6ae8df90f261e146d58d051bf533466688c83076e1eb42a787ab0aa61e3c3c48d5d1a0638440ce8ebf1af9392e2ee8e07854e50ac3a84cd199a235762ee806899a3320c22e85490aa6139c6ae8dbf1bf2171c3c98daa8b8f13542e383b70016153c3d485531a921e9c4469149023e14446af84f5247e1ccc6684d5d9906002c2f38e071aba371472592111ac2047c72ecd5d1b62320a725c00b112a450c3d38d4e9b631e546d84d5d8f1e320a6adc6f1186d355602c921c9a9b3bc43d787ad134216d4303901f1add21d60d885550a9e15242a98c8110e934fe3d687ab1a2f181c16c8778920b22548a189049a0b36fc6a4810b110e3bc46828607203e35da682c7ad0f56) (q (ReplayFast.packedGroup 6 0x152427380cd086a0dfc2f285b90c7a1264230800b0f5237bc0998395146a331ca3488868267136c6a340ed81ae011406686d50d32193c1c4849908c2002c0d887af0f5a04d42da816101da085c6c4870b086a0f0c65640ed80d204d40768613107503b602281b102c207d42a78389026a15243d785551e7e16e406684350b7623a48b7919f1a3e1e2447040d7808a033436a863d001606c46df85c3086a365406b816124da07d43288d1881af17746fc80cd1b7e10d42e1837f0c7a1264230800b0a92154c6f484e709aa38a451a888701ae1ffc2f785eb0f2635dc6fd81b91b55035e26a87a90e52331a066c069019a03b406b81331b9e057c67e41338362174c0e28cf708260b742348dd281af03b4066813300d2002c0d881c31b72373c1bf85c30ba6035c0ed8d431baa042c44384631bb21bfc31844638bc617dc2fc85fd1ba6375c6b8863d0e2a04c43ff40d780d236946e680d70bf21e346eb40d780d2171c6d285d3026606c43d787ad0f5204d42da80d713623a4c4d7865f0966269206bc1b1026a1eb43d785d30b6a01a46dc81991b1635c4231912324da34b4689843b01ae25022e3c00b0362171c3198d8a8b8f369419c833d0bf217f46eb8c4f1ae110263828e948387070c07681c51c9a03320e1c1c51b2a03b603480ed038636e46b18dc2838703b406681c300d2171c2048da50f2a37322e3c5c70813057c3bf41c381da18340668069001601f42048dd30cae1b5c0ed8dd50a92154c6e6841b09ce13540e18cb68daf01a46e9807d0c1a002c0d88da5034a106c0e18be08caf00d4034800b0f5e1eac3688d8b1ab635c470f85c71b4a1e2c6eb85ff238a1b3a2e3c06903b637543c78dcc881303b4066840903b611d4705878f1bd911760ce80571a75102607680cd08ea36bc3ca8dec81db033409985b90c1a002c36985e50b8e195c07686d71b1233c46c393eb006a117430f914311ba0bcc6c9878f110a4bcc2048d9a8daf033407686570b8e179409986d30dae11748a18753026616e4034800b026a1d5c0d2861f11b2237446782f30eca37142ee80ab1076243c6b747658b72002c01a8d0b26521d946f785dd10e91d960058035265210c40d2888525e6355c02984091a3a348c6994409826a177420447579b4636a44428d408ea70334099865701da171c36b845d22861e446d191ff1b5111762f286d30c7a16e400581b111b623b430f9313034a11746b646d79c8233ca076c6570b8e179409986d30c7a002c36b88db11b2450c46788eb03b61d4c0768cf51a06042c67447538362117687c92a681db076c8a1800b01da23cc6b78d7d021634e2076c1330bca18f422e8131033a015c0b982b501d9076e3d687a91c9503b68a181330b72002c07681db1b1e371c708837f11ae1cac9204711a62635aa36bc1db0266002c07686d70f1e37c469f8d75262633ea36bcd031c224c4c69f8d7c8caf171c09986d30b7201a40058db91b1633dc32b87112286236c9898d711a7e076c36b4711801606c46858d13196237540858d428caf179436985b9001606c4199833d1b4a06948d988db2286342c689821701021d4a2e3c06902be37342e387951b49171e0348eab0f1e3752234c0450d3206c42aa854f1872125a0afc1b102bd117623b8d24881302ac69c413380d204cc6e88c811b1504ce0e28469026632046f5878f1aba38020afc409148504ce1c487af0aaa153c2a481351b2e176479f8d9d1c7603b63c48872819b01a46e581c51bba03340348dcb038a37741c487af0aaa1eb42a785490f5204d42ee8f3f1c0e37943c58da681b31ebc3d48132819b378c3c78dda80d3117423080cd00d234546c683b70aaa153c4fa406988ba11840348757019a03646ee83b701da171c0af8ddf0bce0e0400585bd1a1645bc21d8de30a921ea42a98d4509da136c6108a35198e195c39488ba8b8f1a546c6415f83ea1d5c22e80cd01b237742de800b1bbe057c6f0863d0da6171c68a843b0ca344fc68545c7819a117410b8d8c82bf033422e80d91bba01a41db81b10aaa153c32a8d73033a066c67c81211b4d03b62de800b036215542a785dd1b1a1a549368ddf1a2a10ec685888b11ce057c0fa85bb1bc219546b9819d033603b20afc5dd036205840af80451b4e069467c40ed99f23aac6d340d988ba0edc57180cd08ba0edc06c86e71bcd03663d785f70aaa153c3d586cf091e092c6c640cd8eae117423083b70f5e15543d6854f0f5604d44d180cd0ba617dc2da80d901da1b3c247824b1b2e10d44bb40ed8dd61b9c6d040d98f5e1ea4370868c819b1d5c0d880cd086a10dc06c8df5263a346206cc0d913461d5c06684370ca103664d18757019a10d421b80d908ba118400581b10d2a1bbc6fa8d1b24da348c2ee8d31120a171a06cc45d08c20edc2aa854f112e37d468d89f50ca103364d1875708ba118406680d91b2a225c6fa85c3001630dc6bb89a11a4620fc68c40d9819a117423083b70016036420a8cac81b3268c06680d9186e1174230889700d20edc0d885550a9e1b646bc819d19fe1d9424740d988ba11840668897076e002c07680d900fa22a206ccd9708321b6465640cd9346117423081b101b21c4498e86951a322f6c0668d088e23268c38886ef1b2a268c38886ef01b2194622e83b70aaa153c24780cd836203346878d6b0092) (ReplayFast.packedGroup 6 0x17dc20e410b805a126406bc8e301ae087a034c3b709321ebc01683870f5a177c6d88045005a38b40d880690216365c6ca931d0bee343c8e98d9882170edc24c876319f9037602281b101ba365c98e8d0e81b3206c64d85f280d333c46b583b700161aaa017c1b1006200bc98e8d4a808b01a406c8cf1036200b492f864f067e0ccc06c82290932011406d802d1c5a15542a7848f0d96019c8804045808a036e0d8802d080a290a06cc499005a38b406c81c50ec50366016849911c6087c08580d701b238b43d487ab0fe201142ff80da821706c4016925f04c6036424c88e3043e05d47168339067a035c20e810b0c0e46ac9dc410b893200b40ba80d9083a238c10f80d70216153c19c87ab067a154c08d82eb026314443bd410b805a036471685df070e1eb409a93790c1503b60cd880081b739246fe40d9805a1264471821f02ea01a42ef83870f5e15542a78549026a3cfc2028cfb01ae38fc67e40698c9e12640168e2d00fa01a406c81750c42036a06cc499005a38b406c81c50c021c2a06cc02d093238b43b1802d0932177c1c387ad026a4de4385406980fa193c24c802d1c5a03b403489b3021604c420e80d882171b546ca85f71b3101a603e8499005a38b40ba88e3043e035c08586d5026610743008068826717dc2fc8e0d1bda1e346d7410b805a1264471821f01ae06c40ba80ed1c5a177c1c3813502160714098c5f70089042e03e87af0aaa153c2a4841d01563cfc5e68dfa81db01f43278499005a38b430686d901b2036e1e1841c81b300b400581b10aaa15242a990c30c9605d45f0846727d632c48d140d7805a177c02685490aa64c52066c07d067e0ce465193ea80d31b6436a8df6808b1264571402d8362033424c806901ae4a9c03c815f00d207146ca813500d2035c05585dd036248a401681c5008a01f4066849908c2002c6c484351b3604c49f582d9122d035e06b8d89019a00b4005804500d2071406b8d950db20b348a188db0e21035e0168069038a0114066800b01ae36fc01a85c3086a3bcc44588ad01b21ea43d584b10da2281206cc069038a0114066849908c2036c06e8d2f1a46346206bc02d008a033424c8461001606c43d787ab0db216e406b8d6f033a4c4c22e88d9045e233c06c84391a2249b469185991a5623cc6e186cf0dde372206cc069038a011403e80cd0932118400581b10261035e066802d0db2011400582cd2286236c98980d7034a35b40ed8d7d0f1e35d206bc00b008a00b406686d9059a450c46d9313086a126423081b117da46cc2f28d7a805b01a40e28389008a033424c846100161ebc3d6813501ae03646e08df5006a10dc68d802d1bfe18042da85dd1c0203b46bc819d00ae365c6918d3101b6023440e91430216352a076c0d900d200b46ff81b100f2444c6cb402d81b2365c06c80cd00d203b46bc81b1254e1a6424c802c81db036406680d71b8210dc68d8069038a37d4022803509321184005819d029634c46918d9681b3035c066849908c206c498e869501b210dc68740d9819a1264230813281af011403e8069038a033424c841f00d2071402280cd0932118400581b10aaa2f6406b86951bea06746bc92a70c1201e48898243093d035e03481c5008a04d46ca8d97033a17640558d6a80d3033424c846100d2035c06c8dd081af01a46dc80d71b9e16f40668499008a01f420c837f08c2002c0d885550a9e1ea421a82cd195e287c5ec8887034a06746d28d7103b619546ea8dd30c7a1794a3440d7808a01a46dc803500fa033424c846100161ebc3d681350ba6035c6e885c3086a3bcc44588e701da07d40e18dd30bee16d420b8a2083871b5488240ed80d236e406680d71ba210d402280350016170c7798887119e174c1bf81b10f5e1eb409a86e92506005c2da85f90bfa118c6eb8d711baa243c1538da481af01a40e280cd0932118444b86f31bb101160348045038a362c0228069038a33dc2c781f51b72174c066849908c2002c0d887af0aaa153c3d581350d2a49b46e88d130b8610d4685888b11ce035c36886d51352374a06bc7af0f5a44146e985f70dd629042da4045819a126403481b101ae33dc022931b019a12642aa854f2659036634a8d8a81af035c06c80ec82671a546c440d98712033424c84610f5a04d46ae81330f1e1e247008e11112e0364302867482670e243d785550a9e152409a8deb1bde17643c1866e81db035c066849908c237d434a8d9481af0e24066800b0f5e1eb409a80d701da04cc6df8df70c0216d42ee8df91bd238a44469149023604846af8d491b560a4c91f4133826636f409087951b45057e889802d848600b2099c3890f5e1eb409a81331b3218042da85dd0d5904ce0998ded02421e546d74133819a10d436c81350f5a1ebc1c486010b6a1774066849908c215242a984e70266070c6f784db02be37ca0e1c78f09ae384c0afc6ef198904ce6a3878f1a9d03b606b83890f5e1eb409a8cfd1a0218042da85dd01da340a098c41f17b103b63c78cfa81af033400581b10c7a1b5406b8cfd19ea16e42f2843519e203b467291bf233e221c44588e7115a19ac0998ce7026233ac12192a6826333d41bf813103361ffc679872903b6340a099c6d5134d03b6066869909321184691802c81af035c07685dd18aa03b42ee80d7026604845e141338aa6))) (q (ReplayFast.packedGroup 6 0x70480940a383220e1c06e80a31fa9037642388cf00be179c2d385b1070e05c48c18235056a42743c087d52141021601d8451070e00a420083e10322052c1ea801721323bd486985c32062072c0e0933d20d63eb47f880410bea02147768847119e4a2c08d8f66810b0e1c84c80410b86005c1c5838d004a07d40ff8e97018a10c422b855708f2435411a839710a6450c858839d02920e6426882890f46435a01dc0dd007611f486a403b81ba00a4869803b0296114420083e103220f542d380170b6217b481881cb03824cf48358fad1fe212ec032847b222e115c74b8039108e233c7789183010a0efc15a91f121b1037600f802501aa10041ed838701ba11f484e40dd845e00a41c3840107b6426c2f3814b07c20644369863d01ba3f54032887081bb0e1c051c1b5202500ee25a840100761c1420983db206100ee01483e102960e1c051803b01ba0704850840107b63a5c7d690d303fe0e5206ec02929c500ee1f080290075028e0a591b10077099ca71402987aa00a422c84368053117425a81c308ba11541f0814b07160e342308557005211e486a81cf206900a61c5845d08aa0e341f0814b038611842ab81db0afe15ec23d80291d2e3bd401d80a301ba3d9c79480e9206210041f0819102960f541be801703824cf47d68ff1025e08d440440dd8236052a014c01707aa052c34c840107c206440e78fa503a200a408d84630362482c95f402987c2052c0e8801707aa3e940e481cf003e1a6420081910b5a167c014868f06aa03741118fab0232118e0998c0488c316b42cf87a906660cfc0018de90d1e073c11141db87c2052c1c381da8387117422a83e1080206440a583d5002e0e1c1ed81c32026072c0e0933d209e3e647ea8479213a11ec7708235072e214c8588ee51e3911761ea8437886e12ec37c90db070e10041ed90a088a30e241c38e3d1bd110de37a84ba8803052c1f0838908023f6c0da901a88030e242008f9d07c2052c09090592036073c857811b1eb63c847ba89291dc910061c483e10296070480d43e1802e007c1ea809f02950f5e81283d720250e5621d89bc859b0b3484983db21750b361f083d72131052e0a5838707120b3416c8401070e0e24166839505b110665dc891a88270e1c80944018dfe32a216ccc4107ce0ff41f9908c859b052c16c84130dfe0b342004413870e0e2465444098afa155a166c389070e0b34116c3d907ca396a0a5c14b045910061c4838718e90f8e2bf839b8ade445a1cac59f0b4e0f5431742d98b3e169c1ea82d9070e0e2463e862f1cdd0b662cf85a707aa0e2416c83d907e218bc73142038406296c28e8a4c85bb0e241c6926a85b30e1c1ea859f0b4e39641c48e5507ca18bc72d42cd9caa0a4e1f88e62845b0e241c3822d1cb239841eb8e66845b0e241c3822d07c60fbc845422d87120e1c84983dd2151070e1c381c2838f052c1c4838721120fc485581cf2031052e0a58389070e071a10bc3f5280d076e84c81cf2025071e0e38e5507be395a0e3c3eb07b2397a0a5c3f3029507161878ae082bf0e241c584b702bd070e6de91168363169c2d887d70eed066e04e863082eb24c4251897682bf1aec246414b87120e1c1fc83e7211104ce81c84f91e85042e209926681db16642d1869081bb0f542e680db8bf218ba06cc5bf0c3d0336261943f1d3901a633f8d90808b1d145f9402f869a19842af87b8805b00b45fe861717bd00b630c861d1975002e020839a8007000c0058ddb005a38b40d8822d008a369c1538de30f1e1e1401740458f1a1e54017cde50bf23772005c1b1005a08b42ef925f067e0ccc01782a7008a002c861932109ca08a4204808d10ae18da005c02d005e01140d8822d054e38b4005840f081a1004066802d081a011403487950812365206bc4f51ac903363d58d411b5633cc6d28e3f0c0e35b4235819d01b102366db80698f2a37f2022c1b1005a497c02281b1005e351c016822d054e36a471685e30016430c207840d080233ec6f48dcd0062069402c91e8808b0cfc199845308a208a42048df2805f00b42ef85490aa613ac0269174800700b471680030c0a12642ff8ae2800700bc0018e3b1ab100be022802f0a92154c4244045805e126401685df070e1ebc3d685171b62126401685df005e145c5718499005a087c4718d93005a177c01785171c5a17fc24c821f11c6000c00580451d56362c6c38d6b01da3672022c78f1b35000e0178045005a06c400184111bea49246ca4003805e036c0228499005a38b40d8822d24be430c0ba80690666153c19e8553055a36542fc86370a1e1a140018dad0f1a37aa034c02d0c96430c01785531d56468a017c045005a06c4034802f011a07144d992491be9023601681b1011900be0d8802d00d20114017808d9ba249246c5402f8216126401680d7026a00b42ef80ab1ad600b471681b1045a04cc09a85df0156183406680dd02160a9c03480450932178c0058057005e023417988dd038d04ce0d8802d008a30ea085c10b00d204cc4d98d8a8267042c0348d8b005a177c1c387af0aaa153c2a481351e7e38ca085c069008a00b42ef838703621ebc2aa854f0a9204d49248dd11b5a071479f8db31be901a60228499005a38b40d883b700d205d4634924919fe346c0858dad026637fc94987f3033237d42fe8d788267) (q (ReplayFast.packedGroup 6 0xe2e1a18a9a807700ec014897085bb0c2c635403b85ba005c1c5803b096e4ef44b6899b06c2262c27c846b0a46321216ec017007612dc1c593bd130500ee16e803b0966066a235c98b0ab60e1c1c682e112f900ee4c58387071a00ea16ec98b12da266c235819b0932162446090fd19da1d5416e896d1336262c235819b0932162446090fd19da13e64cd875d130513d63ae913a89cb12b466144e18eaa43ba26ac4a3153900962af80248963232407c87f888f712b42c5447989f23852234c7eb0fca0dac4f543e18aee43721cdc4ad04530d9c66f40dd8aee03720d0c6a3032a068c7fa4175834a068471540a3a262028c0c98e3482c70cfc0b140a39f6a065c801401793160e1c1c682e102ea005c051869911a631144b6403b8aba156c01d4175814605d200bc01702be266a051c0a3002e0e2c1c3822927ce1b8c372902e845312d400b40a387160e1c24c93e7002e1b84342864f0932028c0af8389070e08a44a584a9082a28ca114c9950452248c87f855f0f720d344a942298aee005c34c87d306ce1afc4ab41c386be0dda0e0c6db0b15058e0018224810b4b1c962403b85c228da00bc469038611e425891170ad6262c0e38699005216b41cd83e10b3e1a3424c83870fee11ec01d8347002e021486f8f31214e135c52c857708d9005e34c898b08d212640e18479038e00a42d685a70d9e0e6c1f0847b0962445c01d83470fee04a4093856b0b3e1a3400b838703d208ac114824904c20d040b182a1038213546148f5914a113564c5852909c1033626a80cc89c3294432f8a368963262c23481c308f2071c34c80290b5a169c367839b07c2167c346849907120e1c199833f00061fdc7048df31b9237646b485c508f6021411282451b023f8c6a9447b9432311453a446b8aee266a1cdc1c7093212cc5168a330abe3a9c1b08a0683830e1c8508e991e5a439486f84db0381070e4c587ab08d2167c2d8838708d611e436691170736071c2b5874908f6428461981c288f714a44be446b8fb6071c3fd4469805225c40cdc389070e105c2d3859f07120e1c0cd841488c70d1c9234025868e14d200fc4990afe0e2400f838b004a3d34246443b95ba128456b443787d2395a1f1c585072f228c463415f872e1eac1f183e10f561a9c0af843a8387070c52a439586da0e520afc4370712007c1c58025132a15fc35d849702be00dc06a897112be454429683070e661d545da443b8a864aac1c4801f0716009421d4461888a0dd222ec0371071115e3f7884a88a315f41c4838d08a11156180837888a30454993443b8d76035424b44378afe057c0148a0688271a048e54401a7f60baa1f0c55f0aba29121edd2bf0df61f2a1ebc73509c10efe1ab8e04814715b4051420384063874727439d860e0de21cbc57f038d0e5635e825a86fb1a0c99542cd86b204aa101ce2707d20fd482641db8ff201720e5c347217107261a5911f21e5071e3d48571222d070e51b8943139e28342518a9d089d06d61b08c84836312b42c4414b918643fc8794133860a0de2097c4a31d7103762518588807700ec2b88a18807715bc06e8a11070e0e34294803a81bb037450a87b10b5a167c505868d0cbe1fec86f40dd942215bc505893d094628440148a070ab2150c1c4838b02be12dc2468a1d0d321afc75383671399033626b8f3281470e2c1c392b0810b021452086691385021632f86611379017e099901a80770b845064029819a00a404283df036200ec02f838707aa052c0979010807700a404283e5036203341c3803b01461c1480a403b80760332051c3d5029600a41c48387071a12ec08d9157036902161c381b10712037482680290296047c051852d0a56021206ec38703620e2406e908d0f2a00a206ec0dd0362052c2d3859f07120e1c621900e81bb06c401483d50b4e167c02f862f070e06c41c483d502960334014805f01ba413400f80170dce423c04f8fa50322046c7e88f531e36028c4fc40dd8b4e167c06e41b18052052c1ea801f002e0f641f581b1038e027a0e0c43b146d06c60d880cd00520fc41ec814b07aa169c1c48387071a046c80e86ff056e13bc0dac221040506c601483eb07e20f64066814b07aa0e240978dcf21561c1425d838b071a1fe43fd857f0ada155a097c5a70b3e472206ec1d10c6903360a583d5003e005c04f814b024200a405180cd0052052c1c4838701ba424408d8f2309ae14b404240dd83220e241c383d907ca428c08d81bd1eae3c7c9858c2e819b0e241c38c3e814700a42788387071a0b84101408587120e1c52680cd14b5017e1c4838700be42341fb908880bf0f941ef90948053052c1c383e1080200a416681cf07ad00a61f0814b005207440de81cf080206448008fbb00be211c46791830236319202fc38707c2052c01481cf202607247c181d1200206449468f0c80770f542d3859f0dfe18ba014c40107c2052c1c3808507b600a406e8f988053017c0fa8029070e100404283db213600ec770845107120f840c8814b07aa005c1c5838d004a07fc8098af9267a03147ea84570aae11e484e86d30c7a08d48f98851072d017e2008387007602141ed8ee100be179c1f08191025e3e640d88009108e3bc41df8401070e0f6c1f0814b09e2028c84f84f902363d520d8c387007a3c72097c40107b6052c1f0838701bb) (ReplayFast.packedGroup 6 0x154c3a586970bb613a202dc69722d213a201cc19304a1002686480031ad2016c6ec80091bfa354c0318dc90b9637cc1ec87a7110e3bc401c8d8100ca311c8ec84f102e2385201cc0ab00b637640048dfd007237cc6a980031ad2018c6e485cb07b21e9c4438ef1019a341c26b85530a9213a48a082c90372359423c8cb2819b000c6b481950772360469f8e1480c7005c02d8dd9001237f401c8191015617449178e150be2354c0018d690f5e1eb42a785531be6143c27980cd00c6289444c85b5233217f46c0819500ca341c08f8d65058a48e2066cdf3001237f401c819100b637641f383df1a0e379c0858da0807303340048dfd00b63764055854f0f56154c01c80d71be60f9c68381d10b2601bc287852519b9035e6e483d91be500e60048dfd00b602ac2a7855300720c6483881708073016c2a785530a1e385406b80cd001237f402d8dd9015600e46f98d651c2a0ce419e83e7062e341c6c082f503a20b145e44039819a00246fe805b1bb202ac8a08d810ebe460c42990b11be60f9c01c8d0681af00246fe84f102e2035c70a41718f5a1eac2fc877681af016c0ff8dd8819b00246fe80ab0f56035c27880cd1b0206ec70c8c6d17c9033605580091bfa03340b841ff89e637ca0b8c017001237f40b88e0f0bee035c278805b1bb2000c6b487af0f5a1ea43d5899f17c62f948d785b51c2616dc2e88dc903fe214c8c182b50ece1e0470a4171801237f402d8dd90d3205c46d082db229905c60048dfd019a02aa06bc0091bfa016c6ec80ab01ae0a4470785ed00c6227442d82c91b0201940b88da1039a0b6e11785550a9e1eac376870309190b262a7855322821442031cc47077a360403191411ac90a4600b80d7001237f402d8dd90156000c6b487af0f5a153c3d485530bee03344cf8be3235e16d470985b70ba237240ff8895188e36048a08d3f0a3107fe02091432162002c39c814881af00246fe80ab17ba03360e68da0801337cc0ff80ab000635a40048197034636040dc8d068013016c6ec8df307ca02ac3d58d3f1b0231ec2cc80090ef60ad416d80d71d21002602d8dd9019a383c6f983e5000635a42f380ab0a9e154c2788511188e047c00480331a0d033602d8dd91be61eb42a787ab0aa603346c08ebf03fe37ca066c0cd03ff1e2470a40cd800635a40cb83e50bfe31ea004c0031ad21ebc3d48895113642c446e800901b207d436886d30d1e382202dcdf3019a38542a78339067a154c1488dc903fe359428984f7207e360417a82c518ee0fc41f98dfd00b6341a0ffc2911b9202ac0ff83f3177907fe00b8077019a38543c48dfd1fa617ec3d787ad059207fc2da42c98b9e1e147094291819a0a442fd82c91c290a460668e1505220b263c48dfc8523005c0668e1501561ebc3d6854f0aa6174481085b5185a0f4c28981ff243e48f425a81d11bce0fe468341ff8f5628bc3af811513e5033605587ad0f5618144688d6503fe37f469f83190eee36042788061019a0a44188923c85230ad46f980031ad237242e584731aa5033605581ff1bfa34fc6c08df3000635a40668191032a48f46838da11b92042c16440cd802e07fc6fe8df30c0a1ebc3d680cd1a0e0fcc1fc8dc91bce17448c884b51859033605581ff1bfa37cc30280031ad20ccc2a4833d0aa6074491e91af1b92139c7098d530562033499b41ff815607fc0908d0683ff23446b280ab1be6000c6b48033034601541fe808f1036233c69f8d8f1b020ad4a6d40ab815602366db808d063238543c68df2815702ac046c08d1be506de2af87e681570e1c09b81b71bb202ac6db80031ad207fc683819f0066173c2e88e131b920e64426916f23fe37ca0dbc017070e04dc3d787ad05d237f42fe85b5052206dc6d042e9876e0e1c3d6854f06721eac19e855305d23afc17742e9870e0ba47244387856a36dc0018d6903fe341c0cf8339067a360417682eb11a237648c1838710b10a466db80031ad207fc683819f06660cf42e785d1158e384c732829117810e1e17985ab1be507fe0ff8da086331eb43d592c8862f005c09b87af0f5a0f941ec8dfd1b9217f42e885b48073000c6b483df07ca0f646f38dfd1b92165497b8d21007238220ffc1ff062e37f40e79266862f0c5c6db41ff9b6e07fc6fe83178f2a37ca0ffc017062e36dc0018d690f5e1eb419985490f520cf42a981cf03fe36040c9899f063238542fc85b50b9e2b1c2e88e1309ce324a18cc339067a1d541768eee83ff526498781fe862f379c18b8dc907d637ca18bcde7062e073c0238df307be478c6ec43179bfa0fdc6f942c987d6379a0ffce091bce000c6b4833f0aaa0ccc2a484671a4208ac21c81ff1839071e09584e909d6012c2ed844b0761066e2568eb882bf0f34969403b86760cc41544029827e081200fc3ad257a1f2a00bc96d003e233440c802906ba25941af8957062e0c8c461886100761eac00b854306f20bdc183895f04f60d441548f81025604f49348952803f0e1c4c5801f007500a64b6945d12a60d541bb837906860bdc180830b12be2594876894e802f00a44c5803b02be005c0e387fb08d1007e00f858a805300ec2be8451070e262c0af896d07120e34014850f0a221d54080897112ca066c1ae83010932162c46088cd10da2064164831906e90e1e4c583870a4614a44c189c112f9)))) (q (q (ReplayFast.packedGroup 6 0x16bc2d485a10b62062ca8883130c6217c44a6451781aa0d5c12481390f5204ec1a0836d0dba0dac1ad81350fbe1f743f782cd0162145c0c582b106261ef413690fa8a2f009c4c3849f8cea26344b4897312b60afc2ae834310f622040cd88a1114a14e421f858b071e14a44e08978804f2634013866f12d1009e00a801d004e008c33984a514750afe335837884930d5c09c81350d16030c11541ab826e04d4a1b81210ca9035600a8023059a03142138127024a16a42d0801d0b6606ac07e8681096a493c06a800b057e3e8c31a926f0c66092215fc2cd002a008c06281ab01aa049407e8127057e1b9c0058137026a1aca15fc5af0b5216842d9869b057d035600a8023059a031409280fd0bc6049c00e86ef057e091c06a42bf8d0212d492780fd084e16a42d0801d0b66127c24886330a2e092600f8001001906ae00a8023059a031421385e3024a007401386ad0b8609ac1378249048e0db415f81cf039a1b5c22c936f03550afe2f1826b06da076c4c680150046178c135836d048e09241ad80c5095a1b2c4b4837706f20afc17b86aa8daf1fe43e446cb884e02c42d4801d004621fc41780e500fa1fe48e587a508b2107c24f46b38d422532356c00b0b52168409b8135129a18c435043db86b215c41ed45e78bce277417f89d88d5704ec09a92168d4f50bc76046a586c20d7c4eb46a18eb6028a34ad33b14ad1a3e50989cb0d42286a2dfc137027216fa33fc4ad19bd19d624c82df0ce7128c2568a3c8cdf261c4b08a4912fd19ae183830113b116d609d813524750c3618685b48caf3d844bf44f785f211be1a393a50f6d113689e86c4880314a422842c58abe161a15fc343068a26d215dc5770fa5078e2568ebc8017078c189800a8573157c5dd400b92a2078c17b896903220ae408e8121026e04d40eb800b06f221f440983450c1a261c15d82bf058a1e142268f8908023c4a226c5a90b661df43bc87d9284a178c30f4401852a256a162c137026a195c7a18f0d1f063eec162829513b10afe7df8f451e2240dc7228799058a13dc29692228577432430682f70b4200542d980230e4e1d2c3a787bf0f3e0d64291812b018a4cec4bf400b80164afc15d94250c3e412215dc5a90b661df481d846f2095002e2d485a1002a16cc011874b0e9e178c1ac8571239613441ad812b0c9e4d9c05880c510f603f422f88610c5e08141ea8e471e92002c80b42b98622078a0fcc35f0a69078e0c885a90b4204dc09d813529be2ac4195811b013a25a40f1840105e21d544a8836b06b6517443c90fd132e33b44c341e38236183409b81e3127224cc49f835d06020d144a2852d1f923d3c16282ba83c7078c4dd89b7060226fc29684a920c21bfc83941f786da19aa0f1c11b12c20d142d48137002a04b42d9813500460d7418082b91e0e3cf49b38d831b0a3df47da8d870efa03a401e82bf10f20b540f081e303ee07e4a6a8e83200a3ff409380c5089a141a335c13702724c1215dc2bb06e9195e3ce890b10324fd44b042bb9ed61e7215cc65705720aec79e42b9858a0ae47da4657a0160ae47a34655826e04d47c58c9d201911b61a68661094e11b2328c73312b5193639989e08c6712e49db461f8c3e27b439a8a528c3f1ccc39889e48c273e1c7df81951c89182e7be8e39032a3ed2304c9e90e662992302c9470e6624da300c919123a218c40c94a706460dca2fbc2f906f117d61b089968be711d428a45f1826e04d43ad45e994360be450145e785f60c144f8437d84c60df22f1c7a906b2449a2e1c7a906b2170c89345d993be1ccc51445cb8ff245122e3c9b50e6627122e2c77322a1170e1b4826a8b7f0da412f454d8ce216fc3f585430a9a4514198864c8b7f0cb419b91450a8e19322dec291101516ee3b784788b731af43f645b582ee3b5a12dcaf70ebe2b2a12acae7154e2ab432f8aae83ff096c0ff82548b634e6c09585710d19038e07188330b1116b61168e548b5715ec1e0933283e307c452542cd8ae20b322d3c5210952162a2cfc5cf228d16562ba84508b0b128c2c5454f8ede1da408f4549868e4e62299c3590ae24b5a28ec42706b215c4345905701864e8496c913689f315dc2ad881121e513ce1e08220815f07a405d80d1015d139e261919688f315f43f242bd8d8e1b0408f42b9857a0ae47e042bb9e8e0aec79b4473925a26344b988f7132111ae02e894488d3026c04b802a88cf1d1488140ab8bfe451432181308017172c0558f7f001511462ad8586889700043fc4439867a1ea4199800305521d421f2c04b075a0ed42ed87ca802f005c5ac43df802e36d21ecc01719150a9600b82a4877b005c48043b9802e1a92145c01705150e6600b94f8871b005ca7a4389802e51aa1c3c017275d0ce600b8f6e8633005ca204317802e38c2177c01726f10ba600b942c85b7005c90c42d1802e498a164c01727f90a4600b93ac84a3005c9f141ff802e4bea0e8c0170ce906ee00b85328373005c3594193802e4b920b9c0170ce505c600b92e28293005c7624131802e3ab208fc0170b6900ae00b802a80af17a402b819f0066047c0b9808f0b7e207485882fd0291047e02b819f00664682085c62f0c6a1c0c0e940d780aa03a416880aa819b011c036840507a6145c99d83b0815700cc90440658a9e1eac2a98d8f0261018e3d685490f52) (q (ReplayFast.packedGroup 6 0x3c411a80cf001616a42d08137026a009c1b7862f07aa3c547c58fc31e9240ec723803d00c24c34119921f2045062e07880cf129a002c0c58247004e07ec49b4247819e25340058137026a074c0c5809d01e216842d9874b209240ec304852d0bb108d64a680cf026e04d4a7f94de81e3033c4a6800b06aa033c09a894d0016322409b82350242075c37980f0846b253406785a90b4204dc09a81d50de60caa0fdc0cf026a40340fd8f148467033c4a6800b03ea04d47238f8b1f8a405a0d3c73313b9068638086f7239506560b4878f034d0216962808521960fd4736412d99823f3c7ca81951ca504a62b28548824f06843518f7b033a3eba067c9690252033c093812d04c608d41198996846b0d1c2fa837710f643fc4b988cb12a108ce0968c0910f243f41b08127019e1afc25a8233048e195c2b784270b52168400a85b302764ef400482d1267604941d992048467109c2df936f130e25844bf876719d904a609380cf22a61bec09d85a90f5616842d9836d05a204b413185af025204949a28235141e08cc4a2890d147108d609380cf027616a43d585a10b660db4168812922a61bec09293450e0a098c09a8235127626e43b18a09094601fa11ac127019e04ec2d487ab0b4216cc1b682d10252454c37d8125268a04e4011801d002a0ee409682630ea6092443d90ff0c2a08d42e34249819e049c13283790616253211ac61511961932093c127025b1d4c4c8412792d2049c067822f002a04e400e8023025a1eac1b683b9093e26342af895b12a2198418386e0825b17d44cb834706ee21e487e855f0a922eec2e0812d0aee33543e98ced0c7a1b542f5871512561aa2093c46b01e31d4c3fd40cf846a03c40938753019e27c45018a01139227f4227887913ee43f41f040cf8ea6049c11a826d01e21e043fb846b08e617c44c886a50276157c1a38bbb06ee1c9c43c8eb521fa22dc352834706ee21ec87f855f13ae252453889ef248e066c2f480cf148e15d46db82488be308d409387530fee11ac239826d05ee0de443c887b21fa43fc2f888b70fee11ac2af8313117a27ba239c127046a286c2398a131276272c1b3855f0cfd17c64ea8a7307c229b2239c753142d08d609387ab0f021d4c24f835b27361fec235892d132225a44c6823512e60d1c3ab86d3122908d64c88969068e11ca078c781046a127c2d785a9024e0d542da86cf0ea609b43fb8e0f0d1e0d542da86a50fee11ac2d785a90b4216cc34d80f0846b1e041aa85b5024e1d4c1ad86dd04da1fdc4b4846b01e30c442d785a906aa16d436780f1046a18149cd85f0846b16842d9874b026e42147fc8efd21ea08d418389c68b6b1eac1b59126824f049c4b4449f86aa449a093c7530f02049c4c887ab06aa449c1ad86850f222eec39385b50ca1049e3c08753093e286c4eb894914e61a94227887b21fe1a14523856517761524393864f0eb6049c2da89ef21e6295c8818a5d14d21e0e2518ebc893f25a43a989910f021a943c1813b026a0d5434287910fce1c9c158849e8f23157c9e6468581861a143ad47838ea6251c49a844f10f221ec87e90ff128a302c67687850c291e064b4875313222544496890d12aa09ac4c385b30b4216bc2d4869b089e0d7c43c90fd0f0625cc2bb87d30d321e023c1c753125a25a44c885b30b4216bc2d4869b04d625444cb890d12e612be35d84ae8f03109c25a936f0cad1dfe3998bba8eef12b466d476589522b6215fc55f006e15fc15f887b21fe1854a8685c70cd21934a0086dd25a11d8e00a8139003a008c132836d133a0ee409f89dc81e30d44078475b827204d41aa822a8eaf157c2a44753804e24b2305c137026a182a3a8c1511ee51ca60bc80d304b1077e91481de8e2315b43e546f585024a5a03cc07908c91bb607488068dcb131466b46e38afa130c90989c08c3b098c892448386b2120a1ddc2a7251100d601a83ba843700d41f9821a810f1874043852b1cdd1b861a68c190f711b6e2be86da8daf1114a2e44f586861b5a21cc7ad08710fb62b4846687cf15dc27a422d87ce08b210bc3ed042d1b6e08a94f288cb000c232454d8fde15322dcc36d0b7101161a980448db315b440743338b9e45ca164c3370591058e199816286e30c041b842cf86d20b3a36bc2f910dd1b2e1a88080862f15ec18b46b386be31321efc2ef07bd1ab619a8a26871b0dac1c6433f869a4df2151c00305450ba61b582e885930cfc16446ab8afa20f40f8854e8d2b15f42a787e88ceb130c27946738fde03f2337d1510d9a07c4148466b8abe2c4232ac1e9273d1186230858686df0d5c1b746338f5254022f1c36d068103c618980f084631d7c118451787a612421bec5a90b4218c20a0c2f904e605021b7c6831911092634a8a5c82db0d5c1be4027804e178a06ac57711e9009e1ad836f130e25a406a8249026a0d5c1be8673004e26344cb89730aee157475c936b068623344ad816d03150dbe06a824906b6009c1b78517093f261c4b4899712e6256c2bb855d0946127a2f8c67312aa26344cb89730aba337a2e1c55d0b630d0c0cd4517861e062a013c0d506ae1ea409c813b068215c41b686dd0492145c95f91cb0d06009c235449f86863ae2013c13902760d041b6836b06b616bc2d085b30b861d3c2d880b1004e15f424f84c30fc6155c8cb81c68b87) (ReplayFast.packedGroup 6 0xd6496c85bf05990e5e089839688cf025c1cb44518f5215c4213855709960f3c1cbc2cd018302f4060802281571f5405543858466106c1c1c5cf0b9a120a1bfc3cf044106de0db8993054606dc1c283830aee15ac29682cd016225bc497941b06fe25d21c1c45107090dfe1bf83830aba128c21f83970b111146228856b283615ac1bf838312ea264c4b589990aba119c16686db125e2574058896309460d0c9fa91c7087d114629689c1284a176c5158a31059a13f446f43818cc21b820dbc1b705460c942af899912d60e041c2c52313010e06a1286db0e4e258c195c30108dd0c9e25c832a836f0a8c2918981054606dc192c52912f506dea128727036e25aa151c2a313120c94605896a864b25ac4c482a3064a0e144c0899312f615dc3d48451064e15741c0445192f60fb42d043858aee0dfc1c2855b08a2158c0da45bf875a120a151c2a3131116be3b985af031114ce3f791cb0ce219ec29945bd860e13922dac7ef23964afc338804d0b671ad42dd44fd8f521b8c16642a3864a0a8c4c984fd12d516be23f851889fb13f42d989990b5e0bdc180944312c516ce2d089990b5f16bc4c784e5125d16be3f7917d257e1d542d4c727102d1686183895c89fb0c944c042a38546260224fc35d08c10a8e4cc82a3125d0e0699d8974854725ac4c4838105460bdc18089630ee60dac08a921512b90a8e15187ab0abe1ec427284fd10f621f444090ff10262294a86858b0c9e126425185a90b42127c99d8a3e8b43168435d80370eaa1c1c306879c8b53279c99d89e28b4345f401b895c89fb0d1c2be87b127ea0dd41ad84690ee627fc22e89da88d31fa43f686bb0ff50e062af8307183222f2192c98907020c944ba43e38fde45f2192c92f0aea0c94251855d06fe0e0c1f182cc87030e04192c993131215d42af87a1070a0e0c4b58347100a0c9429a4381931225ac234838106b22664339898e870315d41ac856f070a0e0409580b1125e12b4272858b05ee230446388b5105e13f49e180e48ac70c9c461878714cd15061a28534864f0e141c18587064e230418f831d0a8111362af844d11790c9e1c2838308c20c94193880487cb0d642b883e50599153e1ed826e87c702c41f1843e8a931ccc1838565039514ce119917c893f293c1518a6e891721e4a744473860e3062235c3a525d511a61b08385070215e43ae882b1ec10fa613d830f24f90f7e327848287bb32fc2e8841c87b341749de43d18e622eea1ddc23309d6176c97543b38ee61452151c37f070a1cc42b188b326a5084610882a287330844062438da9361d149f74199a0f239e40cc8ff4865f07a41978281044a1874024802287130e2485183dd216d0e261fa83e921210e1e21383590db214cc2b487a90aae1b940d581f1098e009c09b91d727ba0f44011437d84f652821b7c6830fde472a19cc36925490cae1cf856705c24e4c90384c7098a028c05e824729290c662fc86310efa494c3bc87010a161faa18bc361068e302c2af83750f1a1e4c4938cec860b162c2c485770a522e6a177c55d01b90ba672381991f850b6e19a9128857f0d1c66a41298cbe04a215ec6432949002e00586948523002c355428b801619ba124c00b0b79091e0058468846b002c15e42338016153a055c00b0155005e005801683f7002c1ef41f780160f620e8c00b051506ee00583988373002c1c641ab80160e220d3c00b070d064e005833882e7002c18c417180160c5a0a4c00b05dd04e600582e8826f002c16d413580160a42098c00b03a1047e00581ba81e3002c0dc40cf8016064a051c00b02e5022e005817080c3002c46a404d80160522015c00b0261009e005811e8047002c015401da3fa1f1a00ac04d0775002e0678137001604d407880a3032200742d98061004e008ca5980150c16402493784ef0c3d005600a830b0015018603083510ea6251c00a80cf026e002c09a80f1014616cc49b94b3060a1ccc8044061834e009c0678135027204dc00580f1014601842d481910b4218c437982250dce022c86491270fea07dc1b585e70356274436e86a683570dac06785a9026e002c09a80f1014606442d08631004e018437386ff002a0afc4c841a7826a04e40678137001603c405180610b5206442d086310de608940458015126e24cc09dc30b0a5d022e09a80f1011500560678137001604d407880a30b6624ec0138a17002a0d541a881a713710056078800b0322005409d81ab28de033c09b800b026a03c4051893b004e285c0d589b90b66069e4ee94b3027e069c7c341ab9276009c0678137001604d407880a300c216bc2d081391912088c37980c30d1903c6078802380c204ec09a8351056216a4005819103564c1c2d0863506fa16cc01187530e91008e09a80cf027243ec00a802308e24e4c06241ab819e002c09b81350d4103c62d085b303561d2c078800b019e04dc09a8a17034e048430941ab81e2009c49d40f185ee01841bc887b10d221840058191026a04dc06781211c420df437f85a9260e03c4013836f09060b3449b89330e4e02c40c5c13f091503c60058191062a04dc09a80cf00c216842d9874b0fea184c0fb85b50c0a1b740928e1680c3002c06781aa8017033c2d98135129a08d4078818b023a0c4c00594b320923c547c58f492076136401e86ec801725340c58121023a))) (q (ReplayFast.packedGroup 6 0x156c3904281850218ca3ccc14d02d90e2e6058b8f16a6128c1c54791a57e120c34187f8844707a413182228f1b0d0c5a947858a522db23c0c55b0aba2e1a3b1c2ef170d1c862ae8cc88dbb1ce45c3459b85f21ce423743038606166a36ac26303d215f41b686bd0b7206243b4876f27ca04c4367c75103f51abe087802285bf0b7c3bc46a9916e1d7c17e89248d1b0f0420d4685848e106a056c0ad02264d6233fc4b7064919f61aa90e88cdf00ec77d82ae8cc304d499f465d8c2e184629587350f3d170e32787bd0db9124e3228492825f0c1c9b340ef973a2a2409280ef16de04bc2e1865d06c2184232ec3590ce61a0461581850d9e517444088a5080212d42138cd3253e1d9465c46118c22156c3408b2317260d14193949b16fa2d342548aec8c2315dc30884a916462df41a2832702ae14d232dc5290a69170e9cd812f96de04bc2e18a8917121574251861199c22c8a2e1cb6f025e049454485c30aba2e222e1c65b06ae15dc3e68cd50b120d0c46088cd21fa2064676837905ee2d34337830b04f60aa40a68b0a825f2dbc07785c3024a2a24308861b199630ac0c286cf0aba0d14097465b89462e22308cb8917462c8c59c87ef016a1abc8e545c3824a0dbc5d14459817e008a077cb9d173e2a2422c812501de2dbc3fc91cb0c9e1b3c2568ba31646517443c887f110243f440a88a519da1b7c3c4847a828719740a1820488b32e7c092845927362a240778b6f0ff2472c36781850f52170c7c082cd0ef619bc10e904a8b872d342e18b8888b303bc0928a890cb609ac5cf84ad0c222e243fc91cb205e1164166465b951203bc308939b171118462ae867f1745178630c8f5f299e1e62077ca8901de12b45cf42df8bf2106a077cb9f0cb62a242f08b6f01de0492128c61105bd03be8a8857f0ae20d643d48b2307a62e2421383870aae1d6c0ab80ef09ca0bdc1838301169a2d7c8b082508cb717845b78b9f0afe049435483590f522a2459183d328ba2e244408427114a11ec0ab852d0db21b945be82cd046a12cc9a145e1824a19841b683590f5207a41a08b6f151217841408b9f0d1a196a330cb6f024a2a245cf86a90cb715fc9cd857106b22e242ae867d0a72196c5a68343060e0ddc272887b10fe055c29688a1105e05bc5be82cd016202ec221843f01c2193c1c780c7090613a439d87410aa2131c11a86d5092d196e1ac865b06f2139443d81571142198233ec55d03364dac1a188cd169a20641bc865b85ee0c041858b5f1616220c0a6803a8c234f7425993648bc30db41ac87a903d20d048a886cd072a097c09b8573817e0b32239c23526851196263947c87a70d14256855d016a198c232936b0a72110c453881910ca0f4a232c34511862334430881907a7081c191945c840f02d43318206804f1a2433c80268743184432d86de872b0b94390947685ff185c0db4125824a2e82094c309031504965ce855f02522a245b7834705fe06143678eb90a6a1d5c15c83770932128c2548879072a0e84562856f21fa1c9c3279345024a11945f983d30f0a33b21e9c727197217841e94465830a1a121e9cc670e72334a1d0c65517110e5636783470abe06140cd8b9e85ff2dbc09482ff072a157c8a9803707422d34239950c8743193c35e91510afe15cc5628f390ade523421384b50ee204d492780d3091a0e841e943958d7a0db43d581e904c60d5448f8395297e1a321cac1e904c60e5406386bd06da247c7ec8355068e2a243ab83770c9e21fc30e8225105e02c405f80e108ca4e0a17fd35b0251065631482650b7e19f2094cb9d16de2a242af834702521aa41bb8881114a065417f81851d72161c25184a917122df419381568d0b2e8c3248b5e85ff1aa43ab855f0d0906560ca86a90abe1dfc5a6419586aa2a241a386a906ee220445287570c9e0ae439393b127222fcc5c482ef16162d7c5d182ff08ba0cd4158813d068e1aa41bb8881114a21fc42e82b909462ce45858b5f032a162a094cb6f068e04a4354837710f643fc5cf802f164504a65b786a927362e7c0948b888eb71eac21391510afe490c2ab475386da117238ac55f0b1244f446547078c320c243cf41a5834a38da376c34d0cad19be3378ba28dc3198c35946dda6fe0ac236ac3c500451b4e3d68eba8d9f0d845d146af8c9e1aca0dbc1b710051aae0db880c8b2f06dc2cb46a986be2ce2353c6170f390cfe0f0833e8d4b498426381368cab098c32a46a38c9e4e2407046a1871e10fa34ac2730b351a3e1a58ae88d1b0d745af46858afe193c59c835f16462b145998427173e15bc35d84b529cd19fe59c839b173d19be3af8b5e865f04c419746618a6214e43a2949b09de193c40f458d86c2163486e465795be44f420043cba7aa0f2c20d465190f223044888375058a1e4c30a464d904e1f82324c34711f60dec9fa461f8fde0efa309c36b0ee611a2305c5d10469002e2be832d0fd6192400546098ad201343e14605884e3b3a2fac4c927ed1536357854c8be310b448145eb8ee616e22f4c7850f6d179e1e0842709664dd22ecc0a9004517363fd805c88d315fc23441b7836e26222e3c0b1059917062ed841a8b7f02640f2809500451686259929e828344640a043d984124dba192c3c10fa61f4434c875507b10a8e2fc83830c6106de15181b70649158e26580c08973) (q (ReplayFast.packedGroup 6 0x391c02c8f4b10423c520d9c09d06aa06cc08e84f300f6151426584f8837f41a4842900d097609b41e0809d0322417c729805904364154206878f20f1004600a939b1d9a13c418a81910022035e817811d024206fc0e68f651cda3c9c03f90cb07fa035a008c01509760f041ea84f106f221fc4178011208e3c54811811d0bda49547a44011813a0f042be87eb066e11e41aa9165037e106c00883a70bae08ac05880bb01c21abc063818d09e500462be8233076a3abc00882bc87ff0e243fd801526b64e6c2d48ecd06aa170417b85ef07fe19b479382f703220534a05867d00fe46b42e785db2196425c1f8927e87ff0bdc25d847507fe013a2f7c57d08f21f743f545c1956e1fec00a935b273616a4766857d06aa17042f79069062619b6136902e8bdf1fec25d847d08ea17bc1ff88b88bdf0c4c11c826d1da20474090866d00f611622e0d35b0ff63b342be84f108f21fac19a8c0d062608e41368fc3208e3c5481785ef023a12ec7a483d5078203a475b90228b3714b46284389802a0d541c482f70b361b542e087d30fbe1e342c584a3060e2d223c6c8c3119a43fc40c859f06be113c3c683768fa7318c17b83550fbe1f4c2c584a316d51f4e46190ff0fa51f7e01b845d22fa1f7619a8c0c8fa72d1445e8b748b8308dc2cdd39b0b3616a625684a31719166e00a87fb27364d6c27890c509760f0485987d307aa064404e8e7500b23d2c44e88231aaa3cb21ffd40b0cfa02748d685cf0b810e2600a83550712166c36a823718d6162c2518b35170e0ffc5c7459f966e4d4c59f459ba736167a1c4c3890d2e166c87287fb20de00540a2831504ce40da1c4c01506aa4ec41c4859f006e1aec22e917d0b760cd43aa876903f605642d482b08b3f13945c684a319850e2655b801506aa1f7401b86bb08ba45f42dd8335066e1da40fd815928260ac405884590b3e38bc2ed83cf093212dc16e838916d11f763fd935b20e60c4c3e9c26d20751f460a6826721f5166e8c48c5b0e62315a031c4ad0946326200ac063152200542cd816f098615c43d48791250210b4217804d079a1abc110459b80c60ebc2cd4721861e1de22cdc0632736166c390853b26c6233440c94e914f91c862cd8063273614ec0da87550e4200522cdc06315010b7e5438a7f0b3629f200ad39b002a1f4416f47a78f4e270200ac01506aa0b7c2b5816f138250942ed812b01761abc3e9916929ee4d0494b84588fa705bc1aa856b025602ec3579425156e1e9439f824707924d0403d8d1702450b7e16f8063075d0b7e031939b00e62acc16f47a586aa2adc27c4015a73600543d289c102de50942ed83c107611e96031939b15661f4c3d247d7a5d645a4a1247d387820056031939b156600543d287d1938205bc3d3d04328491e96583807305bf161c46190ff04232a1c5409353151d00561aa8015042227042b5816f284a04ac8b480bb0d5e1452108c063075e1a5c3fa87a6802b1fd49cd806306aa0b7c05d80bf156e1abc12380230a2a048c0388313061e08444e09425002a53342fc812714ed08460398755017e0d5429d94630fa21de42ce827f076a0ac420b821109320d6c2c487a511811f462cc85f9076a106a16fc471025615142a185110a1e045408d811d28c63034157827f043e0b7a3e4c1b515011f0e2af855b15e11efe34b87a7957a43923bac7750eda40823d2d0fd0fa22a420d2c1a5033119b69ff8e46886f132447c4217a59a085c21b908887ff0d7c0f942dd8b1620cc07240dd83d2098406e4227804e120a0a7c0bf029e089a06ec3550cd9018e03193b101ba0b721c5c18d04410b761c58b9109460ffc5bb830505ba23345898819062619f41bc827b06022d9a16ec2dd0609037603193b101ba0ffe2ae855f0f020fb45c740dd80c64ec406e838b898615ac0b784710716288a06ec06307fe4ec45b580dd118620dc46090fd16da0d543c288b716ae045413d830f17e6458439384391f022cc435887550f4d0ffe03193b107fe230446690fd10321e9460488b706f22d9417b830b04f619f458847a5a7620ffc46090fd19da1d54390cab7059a02ec05f86af004615661e7851487ff0bbc42a936280c70d5403187a50ab20ffc9cd87208f4b0d543b180630f491ee60588ce28f5f13248cb47a596ee2e6c5aa8529060e13945d687a5060a128c11b8b908f4b2ddc5aa83431736230c46690ff10324d4ca8793f5175e0d7c5b387a51681018e1aa80630ab21ebc1ffc4c307fe27023d7c06327361e02031c35500c61d8e26189c10ad60ffe9cd816f284a176c09583b1071702ec0bec6af09e5018e9cd806306aa1ebc3b18b4916962cb425180dd0a52311411488c7119a06d41c592e10d322d4444f88190eaa2d0c3418379022a0bdc185878b05e22bfc0be826727964b4c1db83c107fe2d1a3d7c763169614a41c592e10f4a2d0a3b1c3610aee0d0c18394e908c2220429488a50ec51abe08986ae89f304ac22cc0bb08b1018e1aa84f9138215ac9cd9425071e2dac09580630946157406e80b11186228421f8421250113e65a2857716da1e142ad84010e6a13e497088c316ea2d5c41b81150f4a2cc435887550f4e14745b547a78ab615ec28a8513078212f4a818b688f4b0d540f483690da61e943fc92bf23961a243a747a58d0605b424185dd0e9d1e8e341861c8e43) (ReplayFast.packedGroup 6 0x110c21093f284431574315418f831e08821ddc56908d507d626186bb0af60f040fa90f7077509462a58250871b0d4c1c646e38f561b8a0e3c551038d0b5e16b870e837f15440df46f5862619f2372c3132815165628d8594872f043c1cb46d58f5a1b9201cc28f007118061ab87a286e30044077430d86d20c321b1c35d06e108c61b182308a8f0d1430041c78a8e071a34dc3570d061f2a342c35f166919be1af8361168119b61af8b3c86f70dec45b45458fde15341a9863d011615143e2867b019e08cc9fb43bb878215ec1dd850e8c7b0d4c04587c68c7315742ad8cc482e305240b8460b86be182a318c8cd0c5f2064564462b8e2a232c33485391049182e33487568bff0d4c3a187c48be71574416882f1142231c91542bf8abe0afa2f8c8612396193c8e7416582ca012416645ef80860b322f6c57b0b76359a2f5d3d5035d0a0e0f482828bc711fc20442e985d2403216bd2a710860b5c28a422983463e2a111c55d045106be1c1862e82f34ad40f481af02f2088c7b9845929d604c221bd153086d00763d491cb0ae2007228cc5190a2916be2d786308ba305d473c401d803a009a21bc11d0a2a10dc110432fa28a1f142b492de850706041a0828303060cba2e0c4c3091a465a2ddc7a90ad24a022dbd2a70e1e04541d944098f5610222d7c3c70bf214522cec54323b506262be81888b37107420b85d11e75154e08d94808a7b0f042bd841d197e4f548f2451d8b3a18e227cc11509f114662648778808f011c27444f98af606243b985f289d715ec0c487730f5e08d226dc14d0cdd132e20b841d009618ac1da4117822e1bd2247c57b0922123c82e842d0bfe419a246c05b09d506961a0847f0476144a05cc415083a011c05c419983320694729819d1f9d11fe2a98723068111f62aa93bd001111e625684a317d911d61fe83f11cad08a6250822887ff02c496d43dd8afa4aaa1e4d461026d0e9e1e0935887470d841ae8b66871317ec28a40d5895a0352195c3e90ff10b7e2b681f685631aec2f34291834e0a42142c57d0bd5099e78684db202508e621384b5091907ee0a286bb0af607a42dc836d04c61da43b793e503f604c413386290e1507ce2b4842d009a13aa0acc3570ad2130c2bd87690ede009c2f8804d0f9503ee1af950e81af433c834878721a10056213848d23ea08d2008c3550ec60054008811506d61dcc2348571074e15640a340598f5607a42f14011802a00442be835500b20dbc36a86bb01f6035c01b845d0fbe45f42dd833505ee1d543b481fb02b20ac43938e2f093222242c540fb815a2c1a02cc015002201641e080fb27620cac27985150a8a1544264876f0f4a025c0918313042e07cc1f280270836473424141f385ee15f43fd935b047201ec23e87eb06b62a1c54081f3151d085e1e093bd197e182c20e40fb80b20f0400a857d06aa0cac27985150a8a132c11d80fb0966085c1f281b301560b3411980bb07060e2210bc01100b20d5400a832b09e6132c1e08515047603ec259853b05bd051e1aa84f881f713cc26483c10a2a1eaca4093590fc608d41a08ac307b9035e3e182de80b300542be832b01f64ec425d81470ed21dbc02c857101ae009c3d281f7079e43da0a3c015276212ec2be915100b215c406b82cd0f4a4d0c1e7814680b34ec40088b0700b103ee0088b0701f612ec28e87fb0f7d03ee0088b07065600549cd843b042e0e8c1f281b3059a02ec07d4217802a4544008857d08760e8c2b883e503660b3405d80bf050a0e9c01183cf0a3215448c98a630d36019c1c1821715050e9e2be84cb2a0e146494b847f18490e8e3fd8697157a433a195c011057a1f0c5438a81151e29fc398832a85bf2a0416f8a8e83eb1aec25b821280b31fec25d843b2189004600a857d00220af402c84c302de4e6c28883c10f4d016600882bd002a15f416683a3074e0054008805903660b3405d80b127360f9415e836f0ae215f41aa81f50ee61da43b780ab0466009c2db838309060e242ee83c1154a12ec54b83c90f7220bc43f859b06f10f2603f82f7062a0de40c8887f105e038407280530a7a3bb442682f30a5a023a1d3c015002201640d982cd01764e6c1f282bd0afa03ec1d1c5130a2a132c1e7845881f74e6c15e836f0ae21ec42be87cd06aa07d43b4876f015608cc01385b707060e241e084bb087642fc85e90bb229618f42f280fa87134d6428884bb09961a12142c4c90a320f3c0118285252d0af6089810f08b20b3210dc3830bfa408202cc01500220dbc2b887a52762044c1f280d7079e016403393590a2a26ac25d83130546106a0dfc57d0b5d06ce33c80830905035e2b8835503261b1c2418027015617d202cc57d25a6125c3b4876f085a009c0fb4011802a15f41aa80110ad605bc9cd89c1284a1e9c1d1812b01761abc8e18e9d22e60f243d24011802a15f41aa838900221b5402c86bb028a02b4552852d18a230d45df81f316f502b625b83c1015901660088355002a016417b87de80b30054008835500b2318c1c486bb08ba00dc19a835b22fa16ec3b481fb02b20ac43938e2f096e2a9429681cb1705016611b8011871200543fd8ecd26b61e140088c07177e1e4c15c401187fe1a5c1c487fb002a4d6c9cd87850b523b3427881bf062a00440c880d7032213c425d847d08ea0f5404e81b32046))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea41a980fd0d0215b4a648c4b289e0004a30804b0e7a05cc03380a50045101e9b1858b152212a45c241498af605221f4c3d1175d0cfe2948b208657230c46690ff10324d4c5648b2885bf16249b587c484f32adc1a8856f28ce04ac05e80c10d5e156210dc55f0ab62e62028c72b09821d6413c8716807f2b2462f8378807b167c077801104d600f401f86930ff641143d18da11e2a095402884711382012c03dc0c501525422028c15b177e1e14227835f177621ec26c886116420cfc5c3403f86a200442b883ed059a02c4a10803f093210ec2bd83c1091e124a01fc011007e17645b9403f8022137c01f80510a521e8c195821a80a32c843708b86807f1e040088b1b0f0a2dac331858b038211ac461403d8b3e0d440778ab7002209ac2b79467025602f406086af00a201ec3fd8f151e9203a4084884122e2001407b84d1007e00c401e90171c8e3e2c04b864a80f70d442b7812b016200441f6807b09320fa454083af151a29e4543835f094e0d142ad8a830a6a15ec22882df00e50fa624c8011095a2dcc593857b084e11449a1835f15921d3434c8879018e1efa03dc3ed28ce0d442b7812b017a1abc55b80c101620044135840709be01ec1f485d9964e2e5c294867a89bf2a041d7867b14f10fa62be83e907da519c1a8856f025602f43578ab7018202c403d84df16ba086c180852d106211445bd80c72665101e3fc84070c11137e1f6946706a215bc09580bd0d5e2adc06080b107d201ec294821b8b161394466862f18bd01ee2be856f0f0a0b7496d807d018e109c22885ab2566102403d84b916d21b04264821b00d10b7e00884ad150229e435984270bce298c32786c105bd07b633c87bd03d90e4e1c9803109bd167e596839987322cc42cf855f062e2d041a8856b08e217643628b3909861b8c1708a228bb30d1c46188cd21fe206430a93f50e4e2fcc597459f8abe0c5c5a083470f622cdc2cf8657123a15d440c8b3927ea0fa4597454184f61bd21ccc54107310b862be87ab098651fc55b856b08e20b8400880190aae0e942ec4541967e148c2948b3907da2cda1ccc3990cfa15021d4c7a5075115065988b3f167215d43e187db0b0e15544668b4110321f0c1b785408fb70d4c2ae855b166a2cdc33983a88f870d7433785ff165d19f61cc8b31167e0fb42a28b37168219bc67788cd103200442a0d45d16290e662a0867c85530c3c13d8353059a220c15494ab014e0e6233ecb31167e2ce42918353167a29ec272847b05ee0c0418588c3119a2cbc57e8861103209ec33e8b15068a517419182cd24e249923d1c01104d640ea345c3450f4515062788b31167a2cfc1f68b370a52150459a84a10b16233440c87c3165e0fa4337945d06e22c522a0c3ed166e14a42ad8b3d16621f6c3378b410d1615dc2a08b148fb70fb459b852907d22cbc3e1c30109ca29ea07ec35301f9136e2cc915c843323241a783130432136a3d2c7ef11911c4654a8bb117aa1ddc5eb469d8a462fea2aac5230d390c9619280ee84331d14a4d8219055d11f62aa945080134ceca3f8008829312d499d814908f917a629185e887530d4c38841498d6e109c36a814901460ea4a2346318c62380a293c5270f491a2e2b6868b0c111e861a2944a8e231d14464944f0ff106d6291875d03691a9e2af83168d3b1d74642467b8c62162a329c5231815190604e84ca88eb128c67042d584e60d2443d82d510d253ba16ac7a110f221ec16a90ff290d043608694dc85970fac165400f8026003c08c43eb87d611d43a843eb87d60fdc1fc8e5a85970b2c733463d8c7a2c922d9cb250c7a2d3a19bca6121090bae19b833b06220baa2a6c6af041109263f7854d049216ca31ec13f161918261a985ca8beb149435344ed8e4e0d8a224c6d90ada1ea436186c9034e074402684c50fb61c4422484ec8a870c1c3f141398f8e45142ea813885230db42be854305221fb21a0c341049e0bd2148c6c90d860b7c04586870bea0a422a1c3590ae21da43b780ab052207c434382de82cb0d642b891d502c9122e2a6933f2556150c015423184e60d0c118848a8b6715343f78609009a19ec3f480ce8a8b1fbc2d985448bff15343f7863d231e1dc42ff40898ff202220f6c7c303da4d1a17cc2f929dd108e53092a88113472c04492be83cf108c34e865303ce19023f4c1351d411f8e1858bc48a1f11dc28747b38cd2159439891f710521eca348c5fd035d190e7af88ff0051124e3e391450baa1a4432184928ea3425485d83f31cd11a261ab86890ea10a060f48369050116b66cf82d90b591f86721901507e640c23efc35500b11f762af950c8c7b1fbc2a6863d0493166412447d386d61fb49c382f48f871cec3a081b88d6b1f0c5a445ff8ed604d406785fe84931ad412447c5895a2a123e1c44d171d1efe433917e8cc315343f786610cf645123d6c5430b711ac61b5845c8cf3120c344867903763a840dc465183de1d8a198cb2b15922d02156c33b06620ab22f4c75d0d610c5e1a383610aee302c18b865110f643f487f85e919d91e96253858a8f47156c230479386c22e423c7cecd050a1fea1bdc37b27e91e361ae8b5a8e2b128c38a478782ee07623b1c3691fbd0a0e00182828eaf1fbc1ee4723902a3d7a387c4a113f518ae2ae88a510ee48aa20cc4ad083200ba235c8a10d32) (q (ReplayFast.packedGroup 6 0x3c002856b08e2047402ac523024a012626186750012288a002c2890002003c26886570fea04741878e751e5a3da402a80e9000a20d404888eb0fea3da41178109020e40ec278826f0ef61b4435f90e721c21d9c0fe400f8002195c3fa800f0092015c55b811d061e2efc3c2833f075e243442a856f28ce09e4213813700ca141c21b838a80af0004144800f0cae012427887f5023a39d47968f6900aa03a401880f7106a02440844049824a148c2ba821b0b0e230c46690ff10321c945ba8b6d28a62c6a007c001023a0bdc0249153001e01d42388523024a2704025867500121e9a007c2530cd6161c4668819001d01263fa87530ff5003e1bc8b028003015c024800f059a1b2c13f8001257e472c15080cf01c604b2007c00f00af069c024812301a2015c1668571072e1fe413786cb0c12024c19a833b01da4f9203ac5291611015e1a8826f00e9003e024812301a2003c1f6800101fa0f9416692bf23961b2c3a1873d0542033c19a833b01e201dc12b81a10dfa525c04284e300ae41a203bd2290bfa32a420d8b04801f03441a88075001e51bc19a827f04fa0f6c03b874301e103461a8827b01020b3203bc00f023251bc19d85d880df48a426f9232809307dc1a881a70fea048c037826f00ea044c03b82e9245248cc2cc86030bfa08a492f81610092106ca33812b0976084a03bc12306a207dc037826f00ea044c0d387f50cd6094c388807701a251c411e40d1866a0cec19e85ad01a20ee423c80d70b1101d6007946f066a09f433c406f8246069c3fa81f706a201d4089806f0d7e15ec0ba8243025a066492f85d324da1c0c0958cbf0f8105d61749229047248ca071c5fd01c6174472940e381c652d47ca40e3833e05d47d740d7919a2064609406f824601d4037847128e215ac4e0833d00961abc054928080df069c0fb825300ee048c03a81130fea0d4412682e30d7e01bc19a833b067a09fc121825f01a20ee407194850e061bdc8d6831901ae0a9431084e281c7031c3fa80e3078211dc32586070109038e3358253043e41749ba8499096e038c325860705b1087e3fa94630ef2087ca4b8ca90c95090e2bd9229048606340ef406f8cd649d4a378c0d17fe519c38d9197154a138c03782bf19c20bc2126c1a703ee094c03b80750fea0d4435f857b047a0cec35683350d7e095c8b682398bfa08e455a8708847b15ec93a86cb181a2ffc74493c10e36143a03bca93152a2a8c3248aa080eb048c0d387f503ee0d44007946f066a0cec13e8679023201d403b85d9092a1bac378927b199a192a0fbc27b230e0da41a881a70fea49d4365947102464584a3784390e9204ac606811528ce1d8ca788c49047a093c12693c103ee095482241f78fea1c343848edd27d9069e0fb865706da0b342b881230d960cec13f827d034e03fc13785d90a8a046233cc00f023251bc4d580751df1195e3a9935a8bb326aca4741f786a209ec04082cd26b609ec2ff94710bb1069e61880ff8d921b0c0d3808b01fe07da171c2530cd6161c46188cd21fe206444783a305c60dda105d46f02c2082a325c253178e2f8c5e7864917c9181e96c8a6a8bb30d443658c0d0f5a04aa2d6c26f1d0916862ad8595097e22c22c2c7c70df21f2a0cecfbf1c8a067481e456d8ab61552270c10109c115662ad821b0ce62e6a2a9c3a328b9146639188c689bf181c28a44d9975a4b845b144d586da1f543b484d48927109c2d043c981a2034c249424b8b56092c2f342ab8af6109c1e4429384f61d8c00182aa845b367c2d682d9045a0a4a10fc21f055d135616493e480af3fbc865807f00ae39b2114d0410452391a260c3530d02513c2b687430e7a03c40f8870b0c4607da1dcd467077112560cc92830259124e16683bd0d9511ae28c8510887b00d422044178f5615fc24a43d1972e00bc59043cd96c600bc58c434d8bd22eba0a9c02f069a054a198c55d0aa90cae5b68b770ab617a2178c46b25c2305a15dc55d060a128c03983af0b0d06b63b487ae8147109c25a857b04724d0c1e680a3268905ce33f8b7882e314a45cb415f97562a3c1cd8bae82a7195c5cb403d807a03ba03cc3c1096e154c20b403d8b3e00f40b9815f02a601e40ad835f02e22f44a12417182a601e40ad835f0022113c43d888121fe229410881710c16128c19f858a82e30f445c3415380f22e3c0ad8153098615ac2388011151e288c59484a305c233845d74153977e2e640088a8f0656161203cc3ed0f0215141af8011059a02c4a108079067e517435988810c9e229424183050e861cf424c817080f300442a280790aee01cc5c884d5066101e62a283ed00221e041a9835f0b0e14d446088cd068a43f440c8b1f165629e415d8ced0e4a0de401f84a305ba1a643aa8afb05ee1e2c08a82f124ca01f40d6815325a601e4000904082bf05cc5b5803d0b3e057c5ba801118de2a020afc54507da2ddc3c283670a8a2ddc1a98b6b0aba15c40088a8102562c6c05a84a32842321421e92e105ba1d5434c8b5700fa04545f9800102be1cf406791ca82e705cc07741eb8d76117401b857f04721f941b586d527c105ce01e81730af61eac01b84af0d7645f411c850103d511ae2948c2682e72adc21384b50af60d442b79467025602f406093430d5e0f3c35b874d0a2209e44d584c90e41019e21384b50af6) (ReplayFast.packedGroup 6 0xf4278815706a61ea42ba839916422c6c16685710ab616541af88c1119a155429a886710322cac18d803f05520dac13d830f11060df423e84170afe497439e84cf1daa1f4c00d872f04a1001656493110f41000e0338b74800300040018043000a00ec07785750172005c29180490102157c0ad8a8f16ca0c9c1808b8309522392040c5230aea161c32b80b68093022c1628a8f08f62eaa021c005007603bc2ba80b900022ca42af83470006148c62f849f163100ee000803b04ca005c05c84c3062615ac23894250102288c3a3873f05c203c43fa9464807702e400087fb0092005c2618313011a15ac23889c10102288c1d2807a800b00040028b1b017204942ba803b15022dd400185230e2a157c5ab8b6b25c23ce45bb4005802e035c0a4801716360fb45408b75000a010a06bc01707da00ea068c4450d8901d636280ee80070d4418980750006499205cc0170e8a000418982b326d20abc156833504fe09f40aa81ab026e0ca205bc3a30dad022e46188cd21fe2064a2e835d079a2d92021c71516d500ee58d8b7515022dcc0028776802f00ec10d801706a2000418980b9008602dc1ae808b0b921b5c0ab87bb01dd02de10d8b1916ca29fc486831716b63ce45b3408b802e00ec00080b706a20c4c05c835d0116172205bc313010201ba045c35d0dae086c9b1865707d22e6a021c03b0436022c0ab80ef0aea161c46190ff002e015c021815316c9022e000803b002e0124045805700862d945b1841914fd022e00083130076034403740438076086c00b805711e221ec44090ff114a195c108847b09b100ee00b87a90002010c0ab80750076156c3c08a8716ba035c18084e5172d00ee3d4800100ea010c077857502ae005c2c388c1119a43f440c803b0c36022c1d1855516cd022e4908553165501d6189835104f60794328918728be008a01dc8cd1032230c430804302ae000418982cd016215c400b8057068a23c45b18a7f07a6154ca2e84ad16b60db419192db294e0804063864f027a120c2c8803b0e7a022c07f817a80af29e462f84e5164d010e0008017009202dc03a875700ae010c58c8a7f16b611d45b3405786260202021c043067e21542a984450575010e02185531102229402b40b78002012400b855b0f022c845ae8291068a0dec5cd407580020124189801701020b3403a80b70b16233440c80e316322d8c53f83d316b5038e1ae945d008502de24c843b0782190203ac33f02e20ebc1e98854808729e462f92e10085005e03a82cd016200045408b1b0f0a2db4189855b01c62dbc36288c1116a005c5ab92e116ee02dc30d8b72816f2db45b7855b0d8a230445a87850aea0c4c00b8b570ec213fc08080b1016d038e2ad819112ce01245ab92e116ee1d5c1488b7300c62dac2c586630c564b6c16e88c3038223f4028805311420e8436f84410886183c6ab863f1046165a06bc265096a1302068cab706a2519c2b7808128de04ac1378335067602f406086af287a048a040cab706a2519c2b7812b017a03043578080817309ec606830c816f12b49b082dc81030254091404986d2012203bc317173501ae2be85b907ba1af49d1870b0c4e135202ac3a306ed01260bb81c4802f09ec18684e122c5000600080170092526c3a280b705810126000801706a6034416681210102012419a833b04fe09f478c826f03420f6c3a180f104be48a40359499018202e437e8705239501262f783c880872c6c59584e50a8a2c9a00bc017000201dc2b584710236015200bc04915020124000807d00ee11c409080b100861b2c52f827f0e8e005c13782dd01e2126425184a916d62da4352947c81a309ec187949080ef012403acb75000a019e5b686ed163501260248067151e0ebc2af85230a5a0c5c0928a8305c22a4200bc043002d019e03a804980920d44000807d00ee0de443d887f21fe20bc0338471024202c452f80e50e4e160425184a9095a09dc5c18bab064e2e3a033c00106a201dc1bc887b21fe055c5df806f0c2a519c13c86570e4e04841058bf30a3901261a8800100ee13941bc8881114a162c25480930a6215d409280670ad611c408d804880cf2adc1bc8881114a019ca338657026e16ac20340938b0e0b140ad821b175602461938b8280ef0bdc027827b292101d65478c0b0cae2a42037c855177e1e1419f890d075d019e10d83791102229432b805785764d8c5c840058cae4b3a000c00500ae0fb4000830f05ee01bc033878506f221e444090fd114a01d4294807680cf0fb40338b5716ee121c5b6406787da0de443c888121fa229415d858b093201d403b855b26c6101c5c883c10bce019c2cd4077916e2e6a03acb6719de2d72037c001000a015c1f682cd0162047418782f706da0a442a283e5003209bc037807500ee2c0c3c28b6d18e6099c153903680ef0de443f8881105e22942c583af01c2031c12e4075893214f421d40578002001418782f701de015c03a844b119101d60328b5716ee2db41b2856c80cb0de443c888121fa22942ca83e71735015e166830f05ee015c1b687a529361d141c6826f09de0cec13f804b08be175c87181fe80af03bc2ba8157001e015c46288cd102620641bc8b5716da1d84a7d879d0e4e186495f87ef16e5015e2ba85870b161e0424c9400801f2c0c5848afb16020d7434540058002))) (q (ReplayFast.packedGroup 6 0x2442008e0316da03fc07740919182230c46390fd10c221a440a88b7090a1b7c5ab8b030c1a185c18881e502ee07642338b6881172a0401fc08b012200fc0008b17060e035c07b8b27064e1d9458e40f7895a11ec472852d01de51fc58e40d78002015c58b4091807e022c04880d716421654077833f08f6162c59384a905622c7206bc56f119a206446190ff00022c5c59083430bee43cc0e18b1916522c541ac8661067e16f45934091807e024406b40ed884e17b206bcb211656156c19f9362812300fc46688190002035c58b408b807e29e2040c57f0daa109c1ac82cd070e1b64239407786b219ca032c14b0b2900fe1a2856f000200fc03b87cd082e020403284b5095e1aec063808b01de184c26494010145022e2b7857502a6022c04884a901da0c9c2268b4681db11345a540918abe162446188c721fe20bc35187dc81170244254813c80cb000401f80770f9a02041a287fb22a609ac03280ef0012184c10d86970116412407b80ed0e6224743178b3681ef2eac5df847a80cb000401f80770ff6454c3e680810aea019407b813d0eee19b475e408194fa2a3c2af8307089a1ccc1c0846f01de03a45464077868a1fd408480810232002410d8697020212a40968077012104b609681550e621f9c15c9049170a092c337415599de2eba08cc109068a03bc08c84a902a60244226865316a9054e096859482330d140838aeb0231020608480810012086c08084ad17562eb40b88c0a810303bc0c28081095a2d443da8bac8103020415f813d95d62d4a084ca8f0d4e2a4207bc57f0ade126425684a9172e2e0400b8493270a1814a3c80c10d820f1487b409181222e62040cbad19b62eba032c55b09a20d142ba85950a36230c04090ff26b603b459f403f884e15bc0008359021203dc09e8499095a12a40a9803f0afe19cc20b8b971702131436c838708e6181201fc359084e15bc01f8681289e493c2ed85ed01de019419387b517090196183806482a70d64213856f09a2156c0a98171170200fc18387350afe105c1bc84bd10f621f444088371026229426e879f0b2a0e3c30680ef08a210520a9c4d1084e1a04a27924f0e4e0e3c2ed85ed01de055c2d0403f807e2eb43da80ee827b03dc084815302c204f40048154827b15bc20b83590ce615fc3d48427172e0c1c57584e501de14b4a3084c9027a2dea0b0c359084e15bc0b084b50d02513c92785db0bda05520b0c359084e15bc01f815595d603ba0a9c3070a52330a09ec4670966085a07bc10906b20d142b780f7095a12a45a88b470ce60c9c5aa8b4b0aee0d842ad865a81ef03dc5a580090db203bc4728e030c620c04460859f168643f414583e716a903de1a284d1020e14a4339858b16a22334272881906020c2c0e18b4315fe167c2e280f682130d642138a7d02aa054c24c8109150e002436c82cd01de1ed4548857f0daa0e1c239410986b2054c18383450ab61cd409e867300e60424548413d8ab6134424c856f151a04f4253841706f22a0c25e887b10fa220441b8813114a13743cf8595071e18349b880ee82ab0ebc291800901dd054e1838cc2827b0d140398a91150e0d842ad945d0a6a338443c8b070a36126487e8324825b230c46690ff10320de41838adf16a5049602b858882332d2c5aa832706c22d1c554837682130d8423041078ab61344080c30519c223345aa8819073903fe4e0845f059903f6060804d0a960f2a055c1e502ee0d642b780b101820384088845b018e0bac055825e81ef07943ad40ed800200bc3db83d10e722d42074ca7f028a2a42071cb5116aa0f842cf40d7a9d22caa05cc36b05e902de7928295218102862b483a509de13a402683c30319024e26181f30b75023617e87610be902060008c0f03f1019e44983d680931dcc024405f8e6a09cc17e829b0f3e03cc17f4057860e31aa01ec7350079012618892ae808712dc1d3403f8ff21f1c8a285d50bd900f617e94fa807712a424d8a84802f131c20b400f8cc6128428c858280030a2400b8001007a15d4291800f0d8a380c2af8a8f08f612a4049400f801e0a240008017007a15d427883991182233487e881922ce02845bb8b1b15022dd494c877716d607ac5b940178512003c000803d07321d14464949b008a193c01d855d08e202c400b803f0d662dac5408e0313a60ea4254920e807f011458d8b1f0a460ea402b403b801e526c144804511921d14000803d073211c405886c5002f193c1a988c1118623344368861103200fc58d8b570b8608143b08271027a0c0c15783131605003e1448001007a15d42788399001e055c10d8587119a20640508002801f0d4c1448001007a0e6400b800f0ab61e045438b6d06be18c4a2e84ad10f22e5c87e91670ab1003e00b8289000200f4278815706a615d41cc8587119a2064564832b059a15fc00785ff11060aa45b9826b0852497492d91c12686168c25981af1829003e1448001007a0e6400b84f102ae15d42c388cd10322b245b684bf118222d45ab876121de13ec08083b700760bdc189800f04d2017c0b488431f7500ee1448001007a13c40ab8399002e15d42c388cd10322b245b684bf118222d43b084fb076e43bc080832b1502231c41782cd016215fc1a9803b16e61fbc07e845d0d76508419a8491092e52ac754403b895a338a00bc2890002) (q (ReplayFast.packedGroup 6 0x1d40008081001e00ec2c388c5102603bc5a28b6d007a2d5c22b8b6d007a2d5c39a832b16ee2cc43ae863b0f360c24581400f8002002400a807501020f54608803b0b0e231c41788c310c22d144b38a8116e62db40338349016a128c331800f01ea03cc059802f01c90206608803b0b0e230c41b80ef168a2da40378b6c80eb00540048b6a80e714cc96740678aba00ec5a28b6f16e62db4250806723d501be39a9504807715d45b7402f81c2014c0db4015802a00240008b1f162e15740178b29089a1ccc18b80ef09ee2cac3098b18805f00540048b1f14f2128c3d4802f01de00ec19f852d163a0b341dd807a8077035c2c5402f81ae380a00ac03b0aba0054004800100e600bc0558075016a128c183837910f6220445088a50b16162405e806e80eb15745478109060e182c3998a7b08de0a1405140738076157400a80010ae20d640408075032202ac03980b509460e7443d887f1102228441788a501c203942c5858900a614e4221843f0c9e199c1f99145006a1fbc083407381560d643d480d110f2220487e88a50af614cc15d8073152250944e0850506c219fc0e340d1959253a453d8757152102ae2ae80ab016a0f4c251830706f221ec44088a1114a162c2c48171017b14e435089c08157157454683070cc612841bc887b11022284452858b0b120ebc29c881f138101d60008015007602041ac85710aba02ac05a84a300ea0e7443d8881114222942c48539087e110c1c7864f138245143f782ba80eb00ec05584a30aba33841e98001002a02040b2826f00ea2eb4183813f0a5e01fc27c83148157000400a803b010229dc099887910f621fc44090fd10d22054452857b01560ad408a870f151a03a40a28ced29720aea055ca77027e0c1c0b2834514fe0c5417c852f0e4e153a040c3590ae2157453e80b507a6128c6708b5116aa02043ab87ef10f617c42cf40a396ca243453f407594ee0f4c587403b802a0024000807502b62d245c780a3284a00ec39386db09ee2d6a051cb49170e1ce43f382b917221a142e2878c80eb15c400a800900022d24542830706f221f44408813114a01d4a1289c1059a1d040258091818a02a42f64075970e215473d8cef08f61d545c883e3171900ee54283450f262e44a2e857719c221e40cd803b21fa05cc5c64057828231c200ac0ef002a01d4000802f089a2a3c2518aea805f2d4c4868a7c802b0054077835900ea15ac01780010122015c01f40918aba0344040407580122e2403a800900021ad203ac0150ad600bc1a2800906b20b3407780b100ea1a141bb8881114a2a1459a85230d6611ec3278b8d0fde451203ac001001200bc0778b49150a148c18384e50c362e3200ac0ef00020024017807502ae1e041a285750b0e230c46690ff10320054048815317310246000857106b20e74040cac9068a29f42cf83d327ea2d443308b4280eb2d245c48b87060e31ac2ca402f801200040c2802f01de01d41b094d728b901d65c88b550aba128c092402f805e03ba01fc55d0d8900be0048a85152215740da40159196185436e8b48801300fc58d80910ade00240518091001201dc017803f01de005419380810b4e01d2040c57515aa2b342af85210b0d0056077807702a900260408009007e0244040857d005e1eac2b78427082e13240559461078212cc10b8015017a091a055cb7316da149c5b4408b96e61e1423d4081805e024401f800101de15d42ca80810116169c05580fd270a456c24940fd991e1ddc64840ab908a06c4650408b8ade2b4c56a8acf0afe005c66d846d09322b34302938509260304a3c83c51d01020601780ef0b2a024401f808b0156020424c84b30d3a162a055cca1030e11ea045c595159e380c24c8080805f02442b7802f0116028e20b86bb028a132479c80a2811f15f403b87ab284a270473f83ab22d210ac2a6408b81de02440178077007e00045a2844d16e900be46190ff007e022c5b9802f16e9022e0458091000200fc27e857d072e11445a28b7316da1e1439a808f07662d5a047c397118a204c17e879b0f3e1d5430b8b69059a4d042b18512811700fc07785750116023c5b9877716e9023e1ac800102ca022c07788c7105e230c4308091007e15bc5a28b73069212b404786d9059a02c429182dd01c201f406380ab166209ac0f0857f002e080436a80c1027e08d4581829f27ba4a5488840ab859a0d641b6844903e202ac5b4839f270a51f423280fc81570db44628813118e21744178119011a2d5c18880aa811f022c01f8b73095a00045a2816501de231440988c7102a20bc4618837012210c45b6855b0a3615fc01e873507ae2d5c2d080f506d6453c166812d01622da477982dd01c212cc448805300fe208c09f808e825b0f5430b85eb0c220a3c7d64091807e2c6c000803f259e0244540812d027a052a03acc910abe01d20aac8450d89052e5ba855f0b12161c2548b69064e1e1209ec8c321fe2d1494d8b74825b024401f8a81259e2ddc096840116da0c9c3b28b68825b00fc1ac944f0d0215bc00080f701de12d492785db01d904665818101827e0c24a0640f7918243f445b8b57118a204c0008b450e4e148c3ae91670f361e5c59882f706121834581826502ee4ada048c08b007e4b3c0008b4516ee2dcc256877716ea05943fc91cb257e193c39388f51662) (ReplayFast.packedGroup 6 0x2ddc22a8b66804b00440718781006e009486e8b30806f004433785b0804b00445a080fb16ed00560088a8d14f62a4411180fd150900061878001069e00442b8926528721822008c01100761d4c0088001276200542cf803706be004400083710aea148c012804e80c74b5437a404f80c600dc008800106e202f401d845d00fe0cd437a8b8f009e128c47240bd951e01fe008803b06de000201bc063002200041b8852316ae00542cf8011000200ec2bf845d0d7600dc19a87e50dea2c0c94e81691fe5018e00886b10075004603180030076004403ec35501ea1f7a031c0150b3e000c1b8806300fa00ec03f823706be2d4c3c18b4880ff005453e407d802a2d12031c36f00750146366836d186100ee028803b0cae0144000803b0f560db489687df00220d3c2b9813700f5014603180fd0076005407b80ef00fa318456084a300a101f6001803b01ee03bc00a8a7d095a043203dd1510d9a02f2031d35b007501460868002807700542cf803b06be000c1b8805100c601ec03e93b10b5101f600183711d7a23941858301162215045b2407b8aea0d7c54785230049018e2cf835f14fa2d4c0f18b5080a3000c02893b100a2000c1b8803b00c616a4701800300220aa416680bb016215cc46388cd105e2064072837900fa0bdc02786e50dea053419a83bd0e7a15fc0c9817f0efa1fb2031c05100060dc401d8a85151a12844728301055229fa028c01500060dc42ba80110b3e00ec3d58a7d12b22d44256852311ca380c2b8830b0602230c46388cd0afe4e6c5a18837105e20645a4836b0102070c2ae8b4b063e0c7425f88050842171c212855701c20394065807b00a2120c32781bb27760702028c7271dce01fc267839101ce06da01dc0fd002a167c001837106aa00ec0748b750d8a2dcc46188c7114220bc40a805109a24eac0588a8116d616a407080e50cbe0e840658f5f093a10f2028c37101d21b1446190ff04222db40688b6a8077000c1aa857100760054001837101022a040318e03118e231440a881316e62d145ab82190ec2013c2f08b02807715c400a859f00060d5407b803b06e23044084818716e6230446188c7114a22d441b882f102a259c5b68a81168a2dac25f85a90552079c1d0869f16ae04ac3b08051016213fc2cb934f05ba041408180c900f61aaa084c0f701de16542c48acf09463252079d1510ed61dc436683590366016414081bb29da089c09a80bd026e177405f938081570db43d587730682062200ac0fd000603dc0778015060e03cc2b8861f015616a447240ab81e602ac07b80ef0a4615d400a830706862a142ae846106ba020453f40ab800603dc07785230aea0054183834301e615c430f80ab09ca18e4230866d0b520422055c5230aea0c1c1a1853b0d8a118446288cd06b60d744098819150e29fc3928d3d14ee1d54037c10705990056001806f01e603f454080f701de148c2b8861f00c62dac00a8109166100561ac93ab016215742b8861f16e6380c4628813118e205441788c31142230443684d10a464d3c16e83a1019602045ab876105fa02ac00a879b006a1c9c1ef8440821b148c084406f800603f407b80ef18221b144628813118620dc29180f30ae20d6414487ab0c3e06cc5b68b6b16e61cd4037803d0e0e2da45ab82cd160602741b58107062204d41c1815103ba076402091e682130d6402c91510d9a02f406383ff0599041e188810d08b2044496040fda736000a07bc011000503d61b686bd015a01048a840f381e6000c008844d01dd03ce0018b7501e60044077830718d61b12079d39b02b503a69cd871e81af0dc400140d18b5210ca05ec04105b502de188817722c60bb495b8115241502ce35f9376815b098c48f40ab85f61a52051c6870cee08ca045c6af252e008a039c3570d061fbc1978072811319bca87408186ae15a40f6813880ff146c2d0407b8ac20e4a03ac4b703e900761aa801c8083386402040738fde122a00bc567002d019e2b587d680bf15ec056405386aa05e2020c33b0729005629684a70aea2424046400f86120a72004c28705a1000e00a8b1b001e000c00a800916d62a0405a84a30a4614b411080ef16d22dd41dd87a900f60b32007c07500a6128c2c588c310d2218405a82210006134400a800900022d145ba82cd001e2dcc02f80ef284a27042da87270e82012c1d88b770d52010404e8b5706224c0202fc0150006134403a805300022d140078b73016a128c1108b750b162314409805f04921fbc5ab92bf05fa1d849d3405f802a000c268807500a600045a2800f16e602d4251822116ea0d640b2858b0ad62ddc07b8585016e01fa007c4a30b16231c40a88c31142218405a86630e1e110496d82dd028612740074053802a2a02017c4bb0a2d000e00a87850005003e02980348007005403a8003150202d4251822116e9000e00a8b6d00ea000400a80091822000c1f2800f00e600bc5408587118602d44348861168a1cd4020809d19b101060948b02805f161c461802f16da128c05a8b4516d21cd41c8853e805f2ae45678acd0e6a126c1c885c70a7d003e000800300ea00540048089168a259c5408b7316da0d2405a84a30116198c46188c50c8617cc07280e10382218443488a11026014c34c8205016611040c4804100be2d5a001c0150076000c00a80091822)))) (q (q (ReplayFast.packedGroup 6 0x45a78001002200541a580050066003c62980250caa4f6401b837310f243f401a873300530d2c1b98029039500d600080351e72321a014c53705a9003e00a8733000a00cc0128655002200543d8801d00520c1c32a803700020d2c586863d001e2dfc1938b95039243cc190886a806f00045924025802a1ccc00e8011002a009401b8307007a00045c5403d8cd202d42a388ca80530da41328177062200a43fa9049256e02dc38e86290e9500de000834b18460c1c2b28c190f6d00d61b08f60804b00040198011002a0d2c0128737060e42e42b287b5199d00ce00a80010f621fec018c05d1515003e2928101001e217c485402f8cd202d474d40298d7a0db4132817706220ce454c82570ee207bc0ca82c8804b0014278807c802b00543da8010802b0004455801d004a2ea40008029174e0014008800127b20d6430d91510afe1d545b08ba5164a04bc43c887b10fe21f44368861114220bc40a8813117e00f40828b95070e4eac5c580b1002900a60008ba702ca00040088307000a0d642b88661174a13c48a8857f0ee200c40bb8029070e4eac5c580b1005e129488e403180022c945d2826f00622c32017c0190d9a0db403d825f005e480c0f780a1018900c6151912e805345443b5857f0ae2079418884cf0aae10bc21685bf03720e0c3c34025800200745d48001004a2e9c002800118a61f7c138836d03d20d5427891510d9a01ec3aa804104ae031c1668261043a02c4241872700220d0c1bc887b10fe21f4434882f10260a6406f937b16190096002802500764d6a012c00509e201cc04080f2800b0014012800d80020034545402580022d3a00bd0f315dd0016000800500221ed45d4400580020044002834b0f62083c00b8b3b0e660c1c3bf8913039214dc2b2887d172a2e2c409939b064e2c945bf82d50a4a2d843cd875506d611a200bc0010f621fec02e8af30e5a1dfc555856527362b92002c01700022e9c0028011003a1ed4000835f17520dbc03b87ef164a2e2c8e580b50c9e473c430887b025d00760008a8a800b00140008ba6800b001400bc001167500560a18663094a12740148441006a0392002c00100220d0c00285790b1a2e92002c00106b200441a1898515162e9418380fb10f221ec43f887d10da21a44178813000a2d841398761011a00f41638303117e2dfc5ca816b161a040c04e93ab016200545c580c3270a09ac2764015894a4d3c07280c9036e00c40198296800b00440008ba517522a2c07d887d102621ec430835906860a242bf801504d6059459281e1040e2e2c00e8b952756005c05880c1000a4a5431e401d80020a240b2836b060e0d643d487350a3e39ec383879f0eaa2c3430686170fda0c445bf821508ce077200ac00106d602045ca87350a3e39ec383875500de2c32008c00116e1000e2139200800300940018001273600541b080d70022056c2aa4011803a00541b08003002200dc2ae878109622d2201bc55501ad007600a87b501ad005607e801d006e035c00a801116d6083475282ee802b000c01d8014806f0054001804501ae15d40f48355002216a42c48b7316d62dd446088c30d1e197c87e90ff168a3c0c106830f0e4e0a4a00ec0032736005400180450ae20d5401f816d0d3618045b585dd0176128c01b801c807f01142d4803f003901162ae8b6a803b035c2ba80110b12230487e820c8003000c008800127362e42000c0d70aea005400181e906aa0094008855d0946162446188cd21fe20645bb8001175e1f7413b84630c9e1c9c5d6861d04c602ec0b18225003a2d547c087d116ce4d5c589401d802a000c1aa80d7002217dc0328b67173600dc2ef84ee8003004400a800301ae15742ba8025094616245bb88cd10320d542b8800102da1a6c30085dd01761c9401b8b1316ce1e642fb8b548003004400a80d70aba15d401284a30b122ddc466881900022d541a1801d00a900fe00e801480770d5401d403783d20da436980f1006d00ee05786bf006f098c0f483690da602b40c182830262089200ec00303d200441b480370b321fe400e40378ae207a41aa836905021b4c31981470356060406982da804b009406b803701fa2acc291875d0f91009601d80110006035c9cd8037004a230402284b1007e2aea022c5230a764d8a01dc03701ee03bc3da8a80806f00445484025a1fa0f9c5404015800600540088b410b3e0dc43da8b30802b00941b3801500060dc401b800306e2004401d80fd008a056c1a6404586e20d9c07c804506622d22022c5e90aba1ed45b5403b800608dc001836706e21e042aa4025804a004400183710aea03f45c88b770aba128c33785891d7a233440c8003002a00445d78b770e4a0224589806316a900960088a9106ce009400140378abe1552012c37100222a4454087b50aaa29f42ae93b11509005607e80f7002a00445d68b3d06ce2e7c1988b8c802b03f4012801101ee061400a803717222d0401d855d26d6233440c804f00060044022821916ce2c4c9ab8b76806f00dc1cd807f02b500de2cf8b350aba00dc598407f8ad2004406a864f06b2172a01dc01116aa2e442ae803716ed009600880f7030a00543c082df1182233487e8819004a0e641cd803b009f057c2278b768077004400a878101ee061416f88c121fa233440c802507320e6c000c0110002) (q (ReplayFast.packedGroup 6 0x76400b401d8012472c00c867106b215c400280ef003a1884067802b0f5d007600491cb003219c42098359000a03bc00e86fd2916107c0e883e4803b0014077801902460b342998115002605942b887a9003e130c1dd86af0152155c285801c803f001407780090032048c166811308260f940598070803300040188009800200140778019070600246298045022a007c90681890ff21bcc3118483006a012402685ef037a014c3d34035800a4c04077401f870618b427587f8801300641c187a9000a03bc00487ef0de61b9c241801f0bde046c01a8fa5009227043d392310a2a17e4a6680610b26014e175924a80931d3c264871911dd00d6310840b082214544e094cd0eda1d3a00fc01907060d6400280ef003e00d425c93ab0246012c1cb83b0806b007c00c80090e021bfc029801a803f0064004800501de188400f8123072e024c1f2401f800a03bc00480190dfe32fa004c0190706004c00280ef0ff215f4004826f04d6073c1b685eb27aa0db41ac87a9024604540244009800a03bc3fc857d00320e0c009816506b21ea401a8023003e103420180650c4a074c02c817706da048c1668397021e132c004873b284901962018383054616bc7d4839707c9016620183830c4a074c0c78551098613241f2874f023d00d61c181af0c6e036c2fd940f0069012608781ad0011007e00280ef1382007c7fd4023823602742d7401f800240049e88f0680330004009816506b21ea400280ef00b217bc08d82cd0032314c0228117012a030401190e3014e02a400f80490dde1c149b740498002011462981d505ca213a00fc7f90ee60124135884e8033007c02c85ef0ae21ea400280ef003212e426180030f4d006603287ef003e0164166811b0bde004c00280ef138201bc37787050df60f6c99e92df00e6027c61c8269003201b416d859d230e11aa039c11b000a03bc1328095220201cca6383d880e7440408b802301524dba01fc001007d019600f80590bde001407787f900ca12e427e87a680cb001407787f90afa007c02c82cd023617bc009816506b21ea4032807f04d60db4039804900f901fe002806e80fb500403bc021018a029c0d24073800a03bc2be85ef0ae21ea425d86cd08a20aac9ee406fa002400c7fd83f100e5007e02c82cd023617bc1ac857100260014077809700de10142078515003e02943fe401f818a008c1cf84cd003d01be02c811b00de0274022800501de01dc3778705074d01ee00085b280f300044348861157e2aac0c58a9e80ef00141ea8073800240048018ffb1e0e221426b913480e3440403c406f813a0114166801302ca0d642b8800501de1fe42be8065080a144474e84c9003d0196000801304de001407789c120023df48018ffb1e0e0a3430c84d717e90166000801302ca0d642b8800501de016426193ab1382048c0258115072e1abc62987a70152102461e87f90a12142c20e8705003b07747be8e392006402c0d1801c80b3000400280ef00b2018e9808c5280b30014077805907ca0e5c091405980b2018c032870500360b2c1f5906b07ea413a032c01300b205940ee8041045a018c2b887a9000a03bc032812300d30454284850303be1afc2ab848104b101960ee803a80c7004c0b283590f52001407787f90afa018c135826f06da0764122824101d61fb2031c00103ba00b4020906b1c9e0fcc8284059800a1a340774055800209d2029ce391ff60fbc7ff404f808a013a01dc04504d200ec71c8e23008101465309008809f09a480440458002150c62c830917a501060008c8d183e317409d8bde807f2afc5688acb04b613d201ec001157e0c1c568403b8002400c7c28f0f0a860a3c62c403583a61a440ee40278a562fd200ec00118021d7c5e5401b80022dfa00bc001010a049c5ef401580022afc00b8af480270004009801b0fea00540f4800501de02bc00e800f0caa098c01d86bf18a6009c5308697210a0c5406e872901160cd40298256804f130c0b7817d0f4d006e009801506aa0014077878f03d2454c9ad915104c607ec3b7876900a21be43674013803a000400a939b000a03bc15e81e906aa02bc01a8001002a4e6c00280ef057a07a41aa836d06de01642e2915118a611fc0ac876f0ed208ec27983e5044e009c3a78013003612ec15b86890bba027c18a9233005a1964828906320ea10d45f5403583b61e44131868302da1afca57814f0bba1ca4012874f0e3a022a00ac01d002a003c11b8015002200041078034806f00042114035969e2e9c2a48b8a802b4e6c000801518a600d40088b4f16762d841188ba8806b000400a8c53000a03bc15e801d06de00445a78b3b174a03ec43e8813059a02fc01a802502420f940d98b95006619745bf403580022e2c25280fb10fe20bc3dc4015800a03bc15e801502de009200ac001002a1e4400280ef057a1ea41f281b3006a0c4409082cd19620b5c05f80bb022e008c1e785150eea477c1c1841b1c4201a45ef4035800200542b8801d03b60efc00280ef057a0b3405f80bb022e008c1e7837f1356515c1c54015800a03bc15e85710f521b6c1b7857d03123b343b9836b036606fc363840928c2132401382270372177400a833b028e02e49a083cf00e212ec247403387820e1428a40258cea1e9a00ac35504560894083826c801f00042e64005801a) (ReplayFast.packedGroup 6 0x114c16940158002298434b801b096a000400e8c0f27b20dd443d90ff002a0084116847718fe1f841fe8e44803b000460d8ad1194e00bc64b401b816212d4000849914c2006c60793d906ea21ec43f90ff105e005400e80218002307c62e8cbd005231e200dc00118362b4464f8c8d194e1ecc64b4017800a03bc003811d00061fec3fa80118d76010a004c00501de0ad4188878f0b6e09a481e8f111e8a3efc0ce8f9e800700140778571059a000ca1289c10e82012c00480ed0f4d0026003800501de000c08e86748007000c3fc8007023a0014077800907061bcc02484828013000400187f9000e0b341ac8571024200242418585075a00c420f8b7e8013000400187f9000e0b34058801302ca048417b8727001212e400b8311002201549ec837510fe20bc00d803109321c140eb8167003a00fa00bc0010ff2003c02a873706ea21ec43f886110d220bc00b807900621264382801d8fc203941fe83f52025005e0008c1f18ba062c5ef400f80022b4464f8c8d010e2f4a004c08325be001c090800501de003c030868c8007001c166835921920474009800501de15f400189c109fa1b6c8e1804b0fb201da001c7ef000e047400280ef004e000c1c181af01b60e22001c001004e001c166800909060eb43f7800501de004c0b2812100060c5401685c50045000e0138007059a002424183ad0fde0014077857d0162004c0b283590ae24324090811d05ee0c4400b87550faa1f640518021097606948e0801d0a02000c018c2cb07d600c43a883ef213100c61fd81a88007000462e8cb50e6a000a00ec001045a007495c8c5c804f001c166800909060eb43f783590ae2048408e800501de1a341c185af0622003c3ec82330c8e19142f1400f800e0014077811d0d71002600087ef000e004c0b283592192048408e800501de4b7c00484b9035e003c18a826f005a06243b985150912008c055833b059d008e000826f0b6e38843f08bde801f4b7c3f78007023a048486482cd001206bc25c80830f7a1c9c00280ef0afa02c4009816506b215c417b8311002e1d543ea87d9001e007428085070006008c22384ba804700041f5802300aa4f643898374804700045688ca50956452a001c0012192323460f8c5d15b632d463c8cbb00aa530440b805710f6135c45080031956198c332401d80021444116847f191a317463c8363047e0e2a007c26b24b6003c0eb847f031d005e28a9151001f09ac4d6400981064b7c00280ef001201840194009800a1ae40774007802600140778009000e046c00b801d007a01140078099013a008c0a487a68047000434b8a611e6643947b6879521d6163c0de8fb300723fe200ec017000e046c004800501de36dc01194251382176c8b4874b0a2a1694066400b803a002a011c0010061005e0008009000a03bc3fa80170c26314a00bc0090fea1fec003800501de008c00b856b0986011c04787a6802f000400487fb0d2e298400b8001000e046c004869714c23d448378f170046001407787f50ff6004c83b8feb0ede1dcc01a8e1b24f23f347c98197004e2f7a01ad077032200d41329008806b000448390091f9a1c147cf906505860fdc6468c1f18ba00a465e4023800a03bc00487f50afa001c08d8013013a026c0ae80230057019c8e1402380021a5c530807b1f25001e000800501de018c0008009000a03bc0038023000e00240098019000a03bc015803520e61a5ca5985cf1382169409191790c6a044c08a803b04ca403201dce53003645741fc810b20d100d6000800501de0024003802b00461a5c19984e6801715f43d586970ad6130c4e085050bb6002c0e3402b800241cc01580318d2e0cda015d07900ce1e248434023a84a0cda00ec0750d2d00660008030800f0004004800501de43243fd87f5000e00643738701003a5094028401d8afa1a5c19989c10a0a1fb419681c680330004003800501de00243fa857d0ff643240098123022a007434b80190ad6130c4e0808f0c9a016c0ef85db0f4e16e432c874b009609a45db8c4928e500760008123022a5094530906f1ca241dc78b83fd191a317465a8cbd18f2134c27b4019824604542be86970ad6130c4e0850500b645e482e85b90f9d001e00487f50ff600140778123022a001c37986ff0dce1c04310806b00bd001e0008005002600243fd87f5024603bc2be800700325094530906f1ca241dc0278f17045e16e44578e251f99006600280ef00121a5c2b585c0800f0004087811502260f54368819100321a5c5308e5120ee001c74680c1003a45e402581dd03b20ed413284da803b41dc837841b0a1a1e2484140198afa270403391791f5216e40ec83c722b9005e3809008800f001c17988dd1fd61f5483f85e501b246cc7c9917920a50026000800501de002495f91cb0baa005c629803d008a045402e8413024617bc04e87a70091005e00492bf2396175400280ef002e046c166801900923e344e04019802e0b342f78009257e472c2ea801302ca15c400280ef0032104c04840198002027402e802304de2afc5558af3225e2a7a00bc0090032007400b81a12019005e95f800501de472c1668f8d13824b7c091810f022a0b9c089801302ca0d643d4802b0dfa005c120915c8057004c0b285710f52001407781dd008200ec0348202803f00ac10485ec802f))) (q (ReplayFast.packedGroup 3 0x2ca128a61002200568758e7d21ca0ff400d4011800a03bc00180070032047400840098006001c08e800501de0b348e58009138203fc02580248013000c95f91cb0baa001c1ac8571023a001407792df0106007a001c001000e048408e82f70026001407780030ff61fd42be801700561a5c53080090dfe1b9c38081890036391481b83f920550026000801700061fd40038121023a0bdc009869714c2002400a801b003a008473b83f71cd500861fe83f9218d007673890d707f6430200dc001191a307c62e8cbd18f24f6401440158ff61be43828015003612d40008a610d2e00749ec8021207a39141fe90368037) (q (ReplayFast.packedGroup 2 0xccca5d401180f63eca007c1cd006d002e0008003000e048417b80130012002c00880170d2e298400a90eb1cfa439418883fd001e317465a8cbd0e6e072200bc009000e047400280ef0ad6130c24688ee8023001c090800501de539400184b70031002e00080130006001c17b80090032048400280ef1d9a) (ReplayFast.packedGroup 1 0x680010026001407780070006002c0048015284a2984008800f0629004618886e90021005600280ef000e047400580090d2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41646 : (runProg 6 (evenMask 217) (s41646,get4 s41646 0) p41646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3959 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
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
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [12] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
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
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h15 h24 h60 h64 h74 h76 h78 h80 h103 h108
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u124 := (R u60 Z3052 60)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s41646 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3319,(R (R Z7636 u24 24) u108 108),(R u1 Z3 1)⟩,⟨(R Z1116 u24 24),Z4506,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,(R Z5411 u112 112),Z1845,Z1845⟩,⟨(R u113 Z2613 113),Z6680,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z148,Z3618,(R Z7729 u64 64),Z148⟩,⟨(R u93 Z1292 93),(R (R (R (R Z4773 u15 15) u72 72) u79 79) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2016 103),Z5694,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2774,Z6951,Z2774,Z2774⟩⟩,⟨⟨Z512,Z3840,Z512,Z512⟩,⟨(R u60 Z1420 60),(R (R Z5196 u15 15) u79 79),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨Z2884,(R Z7218 u74 74),Z2884,Z2884⟩⟩,⟨⟨Z979,(R (R Z4231 u15 15) u79 79),Z979,Z979⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5273 u15 15) u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2446,(R Z6448 u64 64),Z2446,Z2446⟩,⟨Z3051,(R Z7504 u24 24),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7658 u24 24),(R u65 Z28 65)⟩,⟨Z1140,Z4556,Z1140,Z1140⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨Z2660,(R Z6794 u24 24),Z2660,Z2660⟩⟩,⟨⟨Z194,Z3672,(R (R Z7753 u64 64) u108 108),Z194⟩,⟨Z1342,(R Z4797 u72 72),Z1342,Z1342⟩,⟨Z2044,(R Z5734 u96 96),Z2044,Z2044⟩,⟨Z2796,Z7055,Z2796,Z2796⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z3881,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1473 29),(R (R Z5215 u15 15) u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2247,(R Z6100 u64 64),Z2247,Z2247⟩,⟨(R u113 Z2934 113),(R (R Z7258 u74 74) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1004,Z4276,Z1004,Z1004⟩,⟨Z1750,(R (R Z5301 u15 15) u79 79),Z1750,Z1750⟩,⟨(R u113 Z2510 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7540,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3424,(R (R Z7677 u24 24) u64 64),(R u1 Z45 1)⟩,⟨Z1179,Z4608,Z1179,Z1179⟩,⟨Z1947,(R Z5535 u96 96),Z1947,Z1947⟩,⟨Z2705,(R (R Z6822 u24 24) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u78 Z291 78),Z3758,(R Z7800 u108 108),(R u78 Z291 78)⟩,⟨Z1375,(R Z4834 u72 72),Z1375,Z1375⟩,⟨(R u45 Z2089 45),Z5796,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2827 103),(R Z7107 u24 24),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z900,(R Z4016 u72 72),Z900,Z900⟩,⟨(R u93 (R Z1499 u77 77) 93),(R (R Z5234 u15 15) u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2312 45),(R Z6192 u74 74),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2989,(R Z7335 u24 24),Z2989,Z2989⟩⟩,⟨⟨Z1027,(R Z4352 u112 112),Z1027,Z1027⟩,⟨(R u103 Z1796 103),Z5342,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2527 49),Z6552,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3198,(R Z7576 u24 24),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3528,(R Z7705 u108 108),(R u1 Z102 1)⟩,⟨Z1228,(R Z4695 u112 112),Z1228,Z1228⟩,⟨Z1971,Z5621,Z1971,Z1971⟩,⟨Z2749,(R Z6849 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3801,(R (R Z7829 u64 64) u108 108),(R (R Z377 u16 16) u24 24)⟩,⟨Z1402,(R Z4867 u72 72),Z1402,Z1402⟩,⟨Z2159,(R Z5865 u112 112),Z2159,Z2159⟩,⟨Z2867,(R Z7130 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z932,(R (R Z4206 u15 15) u79 79),Z932,Z932⟩,⟨(R u29 Z1557 29),(R (R (R Z5253 u15 15) u79 79) u112 112),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2334 45),Z6284,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u60 Z3009 60),(R Z7370 u108 108),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u29 Z1044 29),Z4434,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1824,Z5378,Z1824,Z1824⟩,⟨Z2574,Z6616,Z2574,Z2574⟩,⟨Z3254,Z7602,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3325,(R Z7640 u24 24),(R u1 Z10 1)⟩,⟨(R Z1121 u24 24),(R Z4518 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1851,Z5424,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z6688 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z162 u12 12),Z3633,Z7733,(R Z162 u12 12)⟩,⟨Z1307,(R (R (R Z4778 u15 15) u72 72) u79 79),Z1307,Z1307⟩,⟨(R u103 Z2022 103),(R Z5710 u96 96),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2778,(R (R Z6981 u24 24) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),Z3863,(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u60 Z1428 60),(R (R Z5201 u15 15) u79 79),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2233,Z6032,Z2233,Z2233⟩,⟨Z2888,(R (R Z7229 u24 24) u74 74),Z2888,Z2888⟩⟩,⟨⟨Z984,(R (R (R Z4235 u15 15) u79 79) u112 112),Z984,Z984⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5279 u15 15) u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6456 u24 24),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u60 Z3060 60),(R Z7510 u24 24),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3385,(R Z7663 u24 24),(R u65 Z32 65)⟩,⟨Z1145,Z4582,Z1145,Z1145⟩,⟨(R u109 Z1905 109),(R Z5494 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2667,Z6800,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z227 65),Z3689,(R Z7769 u108 108),(R u65 Z227 65)⟩,⟨(R Z1354 u74 74),(R Z4806 u72 72),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2048,Z5754,Z2048,Z2048⟩,⟨(R Z2810 u39 39),Z7060,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u80 (R u78 Z713 78) 80),Z3886,(R u80 (R u78 Z713 78) 80),(R u80 (R u78 Z713 78) 80)⟩,⟨(R u29 Z1477 29),(R (R Z5220 u15 15) u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2254 60),Z6128,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u60 Z2947 60),(R (R Z7272 u74 74) u108 108),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R Z1014 u24 24),Z4292,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1755,(R (R (R Z5306 u15 15) u79 79) u112 112),Z1755,Z1755⟩,⟨(R u113 Z2514 113),(R Z6508 u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7544,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3489,(R (R Z7686 u24 24) u64 64),(R u65 Z67 65)⟩,⟨Z1183,Z4650,Z1183,Z1183⟩,⟨Z1956,(R Z5554 u112 112),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z6829,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z303,Z3762,Z7806,Z303⟩,⟨Z1383,(R Z4840 u72 72),Z1383,Z1383⟩,⟨(R u109 Z2121 109),Z5801,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2831,(R (R Z7111 u24 24) u108 108),Z2831,Z2831⟩⟩,⟨⟨Z907,(R Z4046 u72 72),Z907,Z907⟩,⟨(R u29 Z1505 29),(R (R Z5238 u15 15) u79 79),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2316 109),(R Z6212 u74 74),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2993 u124 124),(R (R Z7342 u24 24) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z1031,Z4374,Z1031,Z1031⟩,⟨Z1800,Z5357,Z1800,Z1800⟩,⟨(R u49 Z2531 49),(R Z6568 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3208,(R Z7581 u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3564,(R Z7711 u64 64),(R u65 Z116 65)⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z4706 u112 112),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨Z1975,(R Z5643 u112 112),Z1975,Z1975⟩,⟨Z2754,Z6857,Z2754,Z2754⟩⟩,⟨⟨(R u1 Z408 1),Z3816,Z7835,(R u1 Z408 1)⟩,⟨Z1406,(R Z4874 u72 72),Z1406,Z1406⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z5964 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2872,Z7139,Z2872,Z2872⟩⟩,⟨⟨Z941,(R (R (R Z4210 u15 15) u79 79) u96 96),Z941,Z941⟩,⟨(R u93 Z1590 93),(R (R (R Z5258 u15 15) u79 79) u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2361 109),(R Z6400 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3037,(R (R Z7382 u64 64) u108 108),Z3037,Z3037⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4450 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1828,Z5384,Z1828,Z1828⟩,⟨(R u49 Z2579 49),(R Z6632 u108 108),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3260,Z7606,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3331,(R Z7644 u24 24),(R u65 Z20 65)⟩,⟨Z1127,(R (R Z4536 u96 96) u112 112),Z1127,Z1127⟩,⟨Z1860,(R Z5443 u96 96),Z1860,Z1860⟩,⟨(R u60 Z2639 60),Z6704,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨(R Z166 u12 12),Z3641,(R Z7740 u64 64),(R Z166 u12 12)⟩,⟨Z1322,(R (R (R Z4783 u15 15) u72 72) u79 79),Z1322,Z1322⟩,⟨(R u103 Z2026 103),(R Z5715 u96 96),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2783,Z6992,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z546 76),Z3873,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1447 76),(R (R Z5206 u15 15) u79 79),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R Z2237 u108 108),Z6064,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2892,(R (R Z7235 u24 24) u74 74),Z2892,Z2892⟩⟩,⟨⟨Z989,(R (R Z4246 u15 15) u79 79),Z989,Z989⟩,⟨Z1723,(R (R Z5284 u15 15) u79 79),Z1723,Z1723⟩,⟨(R u49 Z2493 49),(R (R Z6467 u24 24) u108 108),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u60 Z3067 60),Z7516,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3397,(R (R Z7667 u24 24) u108 108),(R u1 Z37 1)⟩,⟨Z1161,Z4587,Z1161,Z1161⟩,⟨Z1924,(R Z5502 u112 112),Z1924,Z1924⟩,⟨(R Z2676 u124 124),Z6809,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z247,Z3708,(R Z7780 u108 108),Z247⟩,⟨(R Z1358 u74 74),(R (R Z4815 u72 72) u96 96),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2053 u39 39),Z5760,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u103 Z2816 103),Z7087,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z3984 u15 15) u72 72) u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1486 93),(R (R (R Z5224 u15 15) u79 79) u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2297 45),Z6152,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z2958 60),(R (R Z7286 u64 64) u74 74),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z1019,Z4308,Z1019,Z1019⟩,⟨Z1761,(R Z5316 u96 96),Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6524,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3158,Z7559,Z3158,Z3158⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7691,Z88⟩,⟨Z1191,Z4660,Z1191,Z1191⟩,⟨Z1962,Z5588,Z1962,Z1962⟩,⟨Z2736,Z6836,Z2736,Z2736⟩⟩,⟨⟨(R u103 Z342 103),Z3767,(R Z7817 u64 64),(R u103 Z342 103)⟩,⟨Z1390,(R (R (R Z4854 u72 72) u96 96) u112 112),Z1390,Z1390⟩,⟨Z2136,Z5841,Z2136,Z2136⟩,⟨Z2840,(R (R Z7117 u24 24) u64 64),Z2840,Z2840⟩⟩,⟨⟨Z922,(R (R Z4194 u15 15) u79 79),Z922,Z922⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5243 u15 15) u79 79),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u109 Z2322 109),(R Z6228 u74 74),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2997,Z7350,Z2997,Z2997⟩⟩,⟨⟨Z1035,(R Z4402 u112 112),Z1035,Z1035⟩,⟨(R u103 Z1810 103),(R Z5366 u96 96),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R u113 Z2551 113),Z6584,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3234 u64 64),Z7588,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3589,(R Z7716 u108 108),(R u65 Z126 65)⟩,⟨Z1254,Z4718,Z1254,Z1254⟩,⟨(R u103 Z2007 103),(R (R Z5658 u96 96) u112 112),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2762,(R Z6866 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3824,(R Z7847 u64 64),(R (R Z455 u74 74) u77 77)⟩,⟨Z1410,(R Z4887 u72 72),Z1410,Z1410⟩,⟨Z2189,(R Z5984 u24 24),Z2189,Z2189⟩,⟨Z2876,Z7146,Z2876,Z2876⟩⟩,⟨⟨Z959,(R (R Z4216 u15 15) u79 79),Z959,Z959⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R (R Z5263 u15 15) u79 79) u96 96) u112 112),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6416,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3043,Z7490,Z3043,Z3043⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4470 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1832,Z5389,Z1832,Z1832⟩,⟨(R u49 Z2589 49),(R Z6648 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7612 u108 108),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7652 u24 24),(R u65 Z24 65)⟩,⟨Z1134,(R Z4548 u96 96),Z1134,Z1134⟩,⟨Z1867,(R Z5454 u96 96),Z1867,Z1867⟩,⟨(R u60 Z2646 60),(R Z6736 u24 24),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨(R u76 Z181 76),Z3647,(R Z7748 u108 108),(R u76 Z181 76)⟩,⟨Z1329,(R Z4790 u72 72),Z1329,Z1329⟩,⟨Z2030,(R Z5721 u96 96),Z2030,Z2030⟩,⟨Z2787,(R (R Z7021 u64 64) u108 108),Z2787,Z2787⟩⟩,⟨⟨(R Z564 u79 79),Z3877,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1469 29),(R (R Z5210 u15 15) u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z6080,Z2241,Z2241⟩,⟨(R u113 Z2921 113),(R (R Z7247 u64 64) u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z997,(R (R Z4251 u15 15) u79 79),Z997,Z997⟩,⟨Z1735,(R (R Z5296 u15 15) u79 79),Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R Z6480 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7524 u108 108),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3415,(R (R Z7671 u24 24) u108 108),(R u1 Z41 1)⟩,⟨(R Z1170 u24 24),(R Z4602 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1940,(R Z5527 u112 112),Z1940,Z1940⟩,⟨(R Z2680 u124 124),(R Z6818 u24 24),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z270,Z3726,Z7789,Z270⟩,⟨Z1368,(R (R Z4827 u72 72) u96 96),Z1368,Z1368⟩,⟨Z2068,Z5778,Z2068,Z2068⟩,⟨Z2820,Z7099,Z2820,Z2820⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4002 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1492 93),(R (R Z5229 u15 15) u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2303 45),(R Z6184 u74 74),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2965,Z7323,Z2965,Z2965⟩⟩,⟨⟨Z1023,(R Z4326 u96 96),Z1023,Z1023⟩,⟨(R Z1787 u39 39),Z5325,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2523 49),Z6536,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3182 u64 64),(R Z7570 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3505,(R Z7698 u108 108),(R u1 Z92 1)⟩,⟨Z1197,Z4672,Z1197,Z1197⟩,⟨Z1966,(R (R Z5603 u96 96) u112 112),Z1966,Z1966⟩,⟨Z2745,(R Z6841 u108 108),Z2745,Z2745⟩⟩,⟨⟨Z357,Z3793,(R Z7821 u108 108),Z357⟩,⟨Z1395,(R Z4861 u72 72),Z1395,Z1395⟩,⟨Z2152,(R Z5846 u112 112),Z2152,Z2152⟩,⟨Z2852,(R Z7121 u108 108),Z2852,Z2852⟩⟩,⟨⟨Z927,(R (R Z4201 u15 15) u79 79),Z927,Z927⟩,⟨(R u93 (R u78 Z1536 78) 93),(R (R Z5248 u15 15) u79 79),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨Z2329,Z6252,Z2329,Z2329⟩,⟨(R u60 Z3003 60),Z7362,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z1039,Z4422,Z1039,Z1039⟩,⟨Z1820,Z5373,Z1820,Z1820⟩,⟨(R u113 Z2555 113),(R Z6600 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3244,Z7597,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7722 u64 64),(R u65 Z130 65)⟩,⟨(R u29 Z1267 29),(R (R (R Z4769 u15 15) u72 72) u79 79),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2011 103),(R Z5667 u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2769,(R Z6873 u64 64),Z2769,Z2769⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z3829,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1414,(R Z4899 u72 72),Z1414,Z1414⟩,⟨Z2209,Z6000,Z2209,Z2209⟩,⟨Z2880,Z7161,Z2880,Z2880⟩⟩,⟨⟨Z968,(R (R Z4226 u15 15) u79 79),Z968,Z968⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z5268 u15 15) u79 79),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2394 45),Z6432,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3047 u124 124),Z7495,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z1102,(R Z4495 u112 112),Z1102,Z1102⟩,⟨Z1836,Z5401,Z1836,Z1836⟩,⟨(R u113 Z2603 113),Z6664,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7631 u64 64),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3320,(R Z7637 u24 24),(R u1 Z4 1)⟩,⟨(R Z1117 u24 24),Z4510,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1847,Z5417,Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z6681,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z151,Z3619,Z7730,Z151⟩,⟨(R u93 Z1293 93),(R (R (R Z4774 u15 15) u72 72) u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2019 103),Z5697,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2775,(R Z6971 u24 24),Z2775,Z2775⟩⟩,⟨⟨Z528,Z3854,Z528,Z528⟩,⟨(R u60 Z1422 60),(R (R (R Z5197 u15 15) u79 79) u96 96),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2230,Z6020,Z2230,Z2230⟩,⟨Z2885,(R Z7219 u74 74),Z2885,Z2885⟩⟩,⟨⟨Z980,(R (R Z4232 u15 15) u79 79),Z980,Z980⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5275 u15 15) u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2456 u64 64),(R Z6449 u24 24),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u60 Z3054 60),(R (R Z7505 u24 24) u108 108),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3359,(R (R Z7659 u24 24) u64 64),(R u65 Z29 65)⟩,⟨Z1142,Z4562,Z1142,Z1142⟩,⟨(R u45 Z1879 45),(R Z5476 u112 112),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2661,Z6795,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z195 1),Z3675,(R Z7758 u64 64),(R u1 Z195 1)⟩,⟨Z1344,(R Z4798 u72 72),Z1344,Z1344⟩,⟨Z2045,(R Z5736 u96 96),Z2045,Z2045⟩,⟨Z2802,(R Z7056 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3882,(R (R u76 (R Z615 u74 74) 76) u108 108),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨(R u29 Z1474 29),(R (R Z5216 u15 15) u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u60 Z2248 60),(R Z6104 u74 74),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u113 Z2939 113),(R (R Z7264 u64 64) u74 74),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z1005,Z4277,Z1005,Z1005⟩,⟨Z1752,(R (R Z5302 u15 15) u79 79),Z1752,Z1752⟩,⟨(R u113 Z2511 113),Z6496,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7541,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3427,(R Z7680 u24 24),(R u65 Z62 65)⟩,⟨Z1180,Z4614,Z1180,Z1180⟩,⟨Z1948,(R (R Z5537 u96 96) u112 112),Z1948,Z1948⟩,⟨(R u113 Z2708 113),(R Z6823 u24 24),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z293 78),Z3759,(R Z7801 u108 108),(R u78 Z293 78)⟩,⟨Z1377,(R Z4836 u72 72),Z1377,Z1377⟩,⟨(R u109 Z2110 109),(R Z5797 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2828,(R Z7108 u24 24),Z2828,Z2828⟩⟩,⟨⟨Z901,(R Z4024 u72 72),Z901,Z901⟩,⟨(R u29 Z1501 29),(R (R Z5235 u15 15) u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),(R Z6200 u74 74),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2990,(R (R Z7336 u24 24) u108 108),Z2990,Z2990⟩⟩,⟨⟨Z1028,Z4356,Z1028,Z1028⟩,⟨(R u103 Z1797 103),Z5345,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2528 49),Z6556,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3205,(R (R Z7577 u24 24) u64 64),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3531,Z7706,(R u1 Z103 1)⟩,⟨Z1231,(R Z4696 u112 112),Z1231,Z1231⟩,⟨Z1972,(R Z5633 u112 112),Z1972,Z1972⟩,⟨Z2750,Z6850,Z2750,Z2750⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3810,(R Z7830 u108 108),(R (R Z378 u16 16) u24 24)⟩,⟨Z1403,(R Z4869 u72 72),Z1403,Z1403⟩,⟨Z2170,(R Z5868 u112 112),Z2170,Z2170⟩,⟨Z2868,Z7131,Z2868,Z2868⟩⟩,⟨⟨Z933,(R (R Z4207 u15 15) u79 79),Z933,Z933⟩,⟨(R u29 Z1564 29),(R (R Z5254 u15 15) u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2335 45),Z6288,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3012,Z7371,Z3012,Z3012⟩⟩,⟨⟨(R u29 Z1050 29),Z4435,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1825,Z5380,Z1825,Z1825⟩,⟨Z2575,Z6620,Z2575,Z2575⟩,⟨Z3255,Z7603,Z3255,Z3255⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3326,(R Z7641 u24 24),(R u1 Z11 1)⟩,⟨Z1122,(R Z4520 u96 96),Z1122,Z1122⟩,⟨Z1854,(R Z5426 u112 112),Z1854,Z1854⟩,⟨Z2626,Z6692,Z2626,Z2626⟩⟩,⟨⟨(R Z163 u12 12),Z3635,(R Z7734 u108 108),(R Z163 u12 12)⟩,⟨Z1316,(R (R (R (R Z4779 u15 15) u72 72) u79 79) u112 112),Z1316,Z1316⟩,⟨(R u103 Z2023 103),(R Z5711 u96 96),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2780,(R Z6985 u108 108),Z2780,Z2780⟩⟩,⟨⟨(R Z536 u12 12),Z3864,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u60 Z1431 60),(R (R Z5202 u15 15) u79 79),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2234,(R Z6036 u74 74),Z2234,Z2234⟩,⟨Z2889,(R (R Z7230 u24 24) u74 74),Z2889,Z2889⟩⟩,⟨⟨Z985,(R (R (R Z4236 u15 15) u79 79) u112 112),Z985,Z985⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5280 u15 15) u79 79) u112 112),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6460 u24 24),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u60 Z3061 60),(R (R Z7511 u24 24) u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3386,(R Z7664 u24 24),(R u65 Z34 65)⟩,⟨Z1146,Z4583,Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5498,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2670,(R Z6805 u64 64),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z3690,Z7770,(R u65 Z232 65)⟩,⟨Z1355,(R (R Z4808 u72 72) u112 112),Z1355,Z1355⟩,⟨Z2049,(R Z5756 u112 112),Z2049,Z2049⟩,⟨(R Z2811 u39 39),(R Z7061 u108 108),(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨(R u78 (R (R Z722 u74 74) u77 77) 78),Z3959,(R u78 (R (R Z722 u74 74) u77 77) 78),(R u78 (R (R Z722 u74 74) u77 77) 78)⟩,⟨(R u29 Z1483 29),(R (R Z5221 u15 15) u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u60 Z2256 60),Z6132,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R u60 Z2949 60),(R (R Z7273 u74 74) u108 108),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z1015 u24 24),(R Z4295 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1756,(R (R Z5308 u15 15) u79 79),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z6512,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7545 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3493,(R (R Z7687 u24 24) u64 64),(R u65 Z68 65)⟩,⟨Z1184,Z4652,Z1184,Z1184⟩,⟨Z1957,(R Z5567 u112 112),Z1957,Z1957⟩,⟨(R u113 Z2720 113),Z6830,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z306,Z3763,(R Z7807 u64 64),Z306⟩,⟨Z1384,(R (R Z4844 u72 72) u112 112),Z1384,Z1384⟩,⟨(R u109 Z2122 109),Z5806,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u103 Z2832 103),(R Z7112 u24 24),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z908,(R Z4048 u72 72),Z908,Z908⟩,⟨(R u29 Z1507 29),(R (R Z5240 u15 15) u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2318 109),(R Z6216 u74 74),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2994 u124 124),Z7344,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z1032,(R Z4378 u96 96),Z1032,Z1032⟩,⟨Z1801,(R Z5358 u112 112),Z1801,Z1801⟩,⟨(R u49 Z2532 49),Z6572,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3209,Z7582,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3566,(R Z7712 u108 108),(R u65 Z117 65)⟩,⟨(R (R Z1251 u72 72) u96 96),(R Z4708 u112 112),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨Z1976,(R Z5645 u112 112),Z1976,Z1976⟩,⟨Z2755,Z6860,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z446 65),Z3818,(R Z7841 u64 64),(R u65 Z446 65)⟩,⟨Z1407,(R Z4875 u72 72),Z1407,Z1407⟩,⟨(R (R Z2185 u74 74) u108 108),Z5980,(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2873,Z7142,Z2873,Z2873⟩⟩,⟨⟨Z953,(R (R (R Z4211 u15 15) u79 79) u96 96),Z953,Z953⟩,⟨(R u93 Z1592 93),(R (R (R Z5259 u15 15) u79 79) u96 96),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6404 u24 24),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3038,Z7390,Z3038,Z3038⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4451 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1829,(R Z5385 u112 112),Z1829,Z1829⟩,⟨(R u49 Z2586 49),(R Z6636 u108 108),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3261,Z7609,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3333,(R (R Z7645 u24 24) u108 108),(R u65 Z21 65)⟩,⟨Z1131,(R Z4538 u96 96),Z1131,Z1131⟩,⟨Z1863,Z5447,Z1863,Z1863⟩,⟨(R u60 Z2642 60),(R Z6708 u64 64),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z167 u12 12),Z3642,(R Z7741 u108 108),(R Z167 u12 12)⟩,⟨Z1323,(R Z4787 u72 72),Z1323,Z1323⟩,⟨(R u103 Z2027 103),(R Z5716 u96 96),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2784,(R Z6994 u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z547 76),Z3874,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u76 Z1453 76),(R (R Z5207 u15 15) u79 79),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R Z2238 u108 108),Z6068,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2893,(R (R Z7236 u24 24) u74 74),Z2893,Z2893⟩⟩,⟨⟨Z991,(R (R Z4247 u15 15) u79 79),Z991,Z991⟩,⟨Z1730,(R (R Z5292 u15 15) u79 79),Z1730,Z1730⟩,⟨(R u49 Z2494 49),(R (R Z6468 u24 24) u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u60 Z3068 60),Z7519,(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3399,(R (R Z7668 u24 24) u108 108),(R u1 Z38 1)⟩,⟨Z1166,Z4588,Z1166,Z1166⟩,⟨Z1930,(R Z5521 u96 96),Z1930,Z1930⟩,⟨Z2677,(R Z6811 u108 108),Z2677,Z2677⟩⟩,⟨⟨Z250,Z3710,(R (R Z7781 u64 64) u108 108),Z250⟩,⟨(R Z1359 u74 74),(R Z4816 u72 72),(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R u103 Z2057 103),Z5768,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2817,(R Z7095 u24 24),Z2817,Z2817⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z3990 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1488 93),(R (R Z5225 u15 15) u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2298 45),Z6160,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u60 Z2959 60),(R (R Z7291 u64 64) u74 74),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z1020,Z4311,Z1020,Z1020⟩,⟨Z1762,Z5317,Z1762,Z1762⟩,⟨(R u113 Z2519 113),Z6528,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3179 u64 64),(R Z7565 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,Z7694,(R u1 Z89 1)⟩,⟨Z1193,Z4666,Z1193,Z1193⟩,⟨Z1963,(R Z5593 u112 112),Z1963,Z1963⟩,⟨Z2737,(R Z6838 u64 64),Z2737,Z2737⟩⟩,⟨⟨(R u103 Z345 103),Z3769,(R Z7818 u108 108),(R u103 Z345 103)⟩,⟨Z1391,(R (R Z4855 u72 72) u96 96),Z1391,Z1391⟩,⟨Z2149,Z5842,Z2149,Z2149⟩,⟨Z2841,Z7118,Z2841,Z2841⟩⟩,⟨⟨Z923,(R (R Z4196 u15 15) u79 79),Z923,Z923⟩,⟨(R u93 Z1533 93),(R (R Z5245 u15 15) u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2323 109),(R (R Z6232 u64 64) u74 74),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z2998 u124 124),Z7353,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z1036,(R Z4404 u112 112),Z1036,Z1036⟩,⟨Z1815,(R (R Z5368 u96 96) u112 112),Z1815,Z1815⟩,⟨(R u113 Z2552 113),Z6588,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R Z3235 u64 64),Z7589,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R (R Z7717 u64 64) u108 108),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z4730,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2008 103),(R Z5661 u96 96),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2763,(R Z6867 u108 108),Z2763,Z2763⟩⟩,⟨⟨Z469,Z3825,(R Z7848 u64 64),Z469⟩,⟨Z1411,(R (R Z4894 u72 72) u112 112),Z1411,Z1411⟩,⟨Z2197,Z5988,Z2197,Z2197⟩,⟨Z2877,Z7150,Z2877,Z2877⟩⟩,⟨⟨Z960,(R (R Z4218 u15 15) u79 79),Z960,Z960⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R (R Z5264 u15 15) u79 79) u96 96),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨Z2382,Z6420,Z2382,Z2382⟩,⟨Z3044,Z7492,Z3044,Z3044⟩⟩,⟨⟨Z1091,Z4474,Z1091,Z1091⟩,⟨Z1833,Z5397,Z1833,Z1833⟩,⟨(R u49 Z2590 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7617 u64 64) u108 108),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R (R Z7653 u24 24) u108 108),(R u65 Z25 65)⟩,⟨Z1135,(R Z4550 u96 96),Z1135,Z1135⟩,⟨(R Z1868 u108 108),(R (R Z5459 u96 96) u112 112),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2647,Z6766,Z2647,Z2647⟩⟩,⟨⟨(R u76 Z182 76),Z3649,(R Z7749 u108 108),(R u76 Z182 76)⟩,⟨Z1330,(R Z4792 u72 72),Z1330,Z1330⟩,⟨Z2041,(R Z5723 u96 96),Z2041,Z2041⟩,⟨Z2789,Z7028,Z2789,Z2789⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z3878,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1470 29),(R (R (R Z5211 u15 15) u79 79) u96 96),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,Z6084,Z2243,Z2243⟩,⟨(R u113 Z2927 113),(R Z7248 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z998,(R (R Z4252 u15 15) u79 79),Z998,Z998⟩,⟨Z1736,(R (R Z5297 u15 15) u79 79),Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R Z6484 u24 24),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7531,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3417,(R (R (R Z7672 u24 24) u64 64) u108 108),(R u1 Z42 1)⟩,⟨(R Z1172 u24 24),(R Z4604 u112 112),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨Z2681,(R Z6819 u24 24),Z2681,Z2681⟩⟩,⟨⟨(R u78 Z281 78),Z3733,(R Z7797 u108 108),(R u78 Z281 78)⟩,⟨Z1369,(R Z4829 u72 72),Z1369,Z1369⟩,⟨(R (R Z2082 u72 72) u112 112),(R Z5779 u112 112),(R (R Z2082 u72 72) u112 112),(R (R Z2082 u72 72) u112 112)⟩,⟨(R u103 Z2821 103),(R Z7100 u108 108),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4006 u72 72) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1493 93),(R (R (R Z5230 u15 15) u79 79) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2304 45),(R (R Z6185 u24 24) u74 74),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2978,Z7324,Z2978,Z2978⟩⟩,⟨⟨Z1024,Z4330,Z1024,Z1024⟩,⟨(R Z1788 u39 39),(R Z5329 u96 96),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2524 49),Z6540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3183,(R (R Z7571 u24 24) u108 108),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3506,Z7699,(R u1 Z99 1)⟩,⟨Z1198,(R Z4676 u112 112),Z1198,Z1198⟩,⟨Z1967,(R Z5606 u96 96),Z1967,Z1967⟩,⟨Z2746,Z6842,Z2746,Z2746⟩⟩,⟨⟨Z360,Z3794,(R (R Z7822 u64 64) u108 108),Z360⟩,⟨Z1396,(R (R Z4863 u72 72) u112 112),Z1396,Z1396⟩,⟨Z2156,(R Z5853 u112 112),Z2156,Z2156⟩,⟨(R (R Z2864 u24 24) u64 64),Z7122,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z929,(R (R Z4202 u15 15) u79 79),Z929,Z929⟩,⟨Z1553,(R (R Z5249 u15 15) u79 79),Z1553,Z1553⟩,⟨(R u45 Z2330 45),Z6260,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3004 60),(R Z7363 u108 108),(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨Z1040,Z4423,Z1040,Z1040⟩,⟨Z1821,Z5375,Z1821,Z1821⟩,⟨(R u113 Z2556 113),(R Z6604 u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3245,(R Z7598 u108 108),Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7725,Z139⟩,⟨(R u93 Z1281 93),(R (R (R Z4770 u15 15) u72 72) u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2012 103),Z5671,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2771,Z6876,Z2771,Z2771⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z3830,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1415,(R (R Z5193 u15 15) u79 79),Z1415,Z1415⟩,⟨Z2210,(R Z6004 u108 108),Z2210,Z2210⟩,⟨Z2881,Z7165,Z2881,Z2881⟩⟩,⟨⟨Z969,(R (R Z4227 u15 15) u79 79),Z969,Z969⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5270 u15 15) u79 79),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6436,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R Z3048 u124 124),(R Z7500 u64 64),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z1105,(R Z4496 u112 112),Z1105,Z1105⟩,⟨Z1837,(R Z5403 u112 112),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6668,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7633 u24 24),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3323,(R Z7638 u24 24),(R u1 Z5 1)⟩,⟨(R Z1118 u24 24),Z4512,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1848,(R Z5420 u96 96),Z1848,Z1848⟩,⟨(R u113 Z2615 113),Z6683,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z153,Z3620,(R Z7731 u64 64),Z153⟩,⟨(R u93 Z1299 93),(R (R (R Z4775 u15 15) u72 72) u79 79),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2020 103),(R Z5698 u112 112),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2776,(R Z6974 u24 24),Z2776,Z2776⟩⟩,⟨⟨Z532,Z3860,Z532,Z532⟩,⟨Z1424,(R (R Z5198 u15 15) u79 79),Z1424,Z1424⟩,⟨Z2231,Z6024,Z2231,Z2231⟩,⟨Z2886,(R (R Z7226 u64 64) u74 74),Z2886,Z2886⟩⟩,⟨⟨Z981,(R (R (R Z4233 u15 15) u79 79) u112 112),Z981,Z981⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5276 u15 15) u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2457 u16 16),(R Z6451 u24 24),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u60 Z3055 60),(R Z7506 u24 24),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,(R (R Z7660 u24 24) u108 108),(R u65 Z30 65)⟩,⟨Z1143,Z4566,Z1143,Z1143⟩,⟨(R u45 Z1880 45),(R Z5489 u112 112),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2664,Z6798,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z221 65),Z3677,Z7761,(R u65 Z221 65)⟩,⟨Z1346,(R (R Z4802 u72 72) u96 96),Z1346,Z1346⟩,⟨Z2046,(R (R Z5743 u96 96) u112 112),Z2046,Z2046⟩,⟨(R Z2808 u39 39),Z7057,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z3883,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u29 Z1475 29),(R (R (R Z5217 u15 15) u79 79) u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u60 Z2250 60),Z6120,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z2942,(R (R Z7265 u74 74) u108 108),Z2942,Z2942⟩⟩,⟨⟨Z1009,Z4280,Z1009,Z1009⟩,⟨Z1753,(R (R (R Z5303 u15 15) u79 79) u112 112),Z1753,Z1753⟩,⟨(R u113 Z2512 113),Z6500,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7542,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3430,(R (R Z7681 u24 24) u64 64),(R u65 Z64 65)⟩,⟨Z1181,Z4616,Z1181,Z1181⟩,⟨Z1950,(R Z5540 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2713 113),(R Z6826 u24 24),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3760,(R (R Z7802 u64 64) u108 108),(R Z296 u72 72)⟩,⟨Z1380,(R (R Z4838 u72 72) u96 96),Z1380,Z1380⟩,⟨(R u109 Z2115 109),Z5798,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u103 Z2829 103),(R Z7109 u24 24),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z904,(R (R Z4030 u72 72) u112 112),Z904,Z904⟩,⟨(R u29 Z1502 29),(R (R (R Z5236 u15 15) u79 79) u96 96),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),(R Z6204 u74 74),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2991,(R Z7340 u24 24),Z2991,Z2991⟩⟩,⟨⟨Z1029,Z4362,Z1029,Z1029⟩,⟨(R u103 Z1798 103),(R Z5347 u112 112),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2529 49),Z6560,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3206,Z7579,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3534,Z7709,(R u1 Z104 1)⟩,⟨Z1234,(R Z4702 u112 112),Z1234,Z1234⟩,⟨Z1973,(R Z5638 u112 112),Z1973,Z1973⟩,⟨Z2752,(R Z6855 u64 64),Z2752,Z2752⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3811,(R (R Z7831 u64 64) u108 108),(R (R Z379 u16 16) u24 24)⟩,⟨Z1404,(R (R Z4871 u72 72) u112 112),Z1404,Z1404⟩,⟨Z2179,Z5956,Z2179,Z2179⟩,⟨Z2870,Z7137,Z2870,Z2870⟩⟩,⟨⟨Z934,(R (R Z4208 u15 15) u79 79),Z934,Z934⟩,⟨(R u29 Z1566 29),(R (R Z5256 u15 15) u79 79),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2337 45),(R Z6292 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3015,(R Z7376 u64 64),Z3015,Z3015⟩⟩,⟨⟨(R u29 Z1051 29),Z4442,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1826,Z5381,Z1826,Z1826⟩,⟨(R u49 Z2576 49),Z6624,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3258,(R Z7604 u64 64),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3327,(R (R Z7642 u24 24) u64 64),(R u1 Z18 1)⟩,⟨Z1124,(R Z4528 u96 96),Z1124,Z1124⟩,⟨Z1856,(R Z5438 u112 112),Z1856,Z1856⟩,⟨Z2628,Z6696,Z2628,Z2628⟩⟩,⟨⟨Z164,Z3637,Z7735,Z164⟩,⟨Z1317,(R (R (R Z4780 u15 15) u72 72) u79 79),Z1317,Z1317⟩,⟨(R u103 Z2024 103),(R (R Z5712 u96 96) u112 112),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2781,Z6989,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z541 76),Z3866,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1441,(R (R (R Z5203 u15 15) u79 79) u112 112),Z1441,Z1441⟩,⟨Z2235,Z6052,Z2235,Z2235⟩,⟨Z2890,(R (R (R Z7231 u24 24) u74 74) u108 108),Z2890,Z2890⟩⟩,⟨⟨Z986,(R (R Z4238 u15 15) u79 79),Z986,Z986⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5281 u15 15) u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6464 u24 24),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨(R u60 Z3062 60),Z7514,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z35,Z3393,(R Z7665 u24 24),Z35⟩,⟨Z1147,Z4584,Z1147,Z1147⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5499 u112 112),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2673,(R Z6806 u24 24),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R Z7775 u64 64),(R u65 Z233 65)⟩,⟨(R Z1356 u74 74),(R Z4809 u72 72),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2050,Z5757,Z2050,Z2050⟩,⟨(R Z2812 u39 39),Z7062,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z830,(R (R (R Z3982 u15 15) u72 72) u79 79),Z830,Z830⟩,⟨(R u93 Z1484 93),(R (R Z5222 u15 15) u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u60 Z2259 60),Z6136,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z2953,(R (R (R Z7277 u64 64) u74 74) u108 108),Z2953,Z2953⟩⟩,⟨⟨Z1016,(R Z4296 u112 112),Z1016,Z1016⟩,⟨Z1759,(R (R Z5309 u15 15) u79 79),Z1759,Z1759⟩,⟨(R u113 Z2516 113),Z6516,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7546 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7688,(R u65 Z71 65)⟩,⟨Z1186,(R Z4656 u112 112),Z1186,Z1186⟩,⟨Z1960,(R Z5577 u112 112),Z1960,Z1960⟩,⟨Z2731,(R Z6832 u108 108),Z2731,Z2731⟩⟩,⟨⟨(R Z323 u39 39),Z3764,Z7810,(R Z323 u39 39)⟩,⟨Z1385,(R (R Z4849 u72 72) u96 96),Z1385,Z1385⟩,⟨(R u109 Z2128 109),(R Z5807 u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u103 Z2833 103),(R Z7113 u24 24),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z920,(R (R Z4190 u15 15) u79 79),Z920,Z920⟩,⟨(R u29 Z1509 29),(R (R Z5241 u15 15) u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2319 109),(R Z6220 u74 74),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2995 u124 124),Z7345,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z1033,(R Z4380 u96 96),Z1033,Z1033⟩,⟨(R u103 Z1808 103),Z5359,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2549 113),(R Z6576 u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3211,Z7585,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3572,(R Z7714 u108 108),(R u65 Z118 65)⟩,⟨(R (R Z1252 u72 72) u96 96),Z4714,(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u103 Z2004 103),(R Z5653 u96 96),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2756,(R Z6862 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z447 65),Z3820,Z7844,(R u65 Z447 65)⟩,⟨Z1408,(R Z4883 u72 72),Z1408,Z1408⟩,⟨(R Z2187 u74 74),(R Z5981 u24 24),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2874,Z7143,Z2874,Z2874⟩⟩,⟨⟨Z957,(R (R (R Z4212 u15 15) u79 79) u96 96),Z957,Z957⟩,⟨(R u93 Z1594 93),(R (R (R Z5261 u15 15) u79 79) u96 96),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2363 109),Z6408,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3041,(R Z7396 u64 64),Z3041,Z3041⟩⟩,⟨⟨(R u93 Z1077 93),Z4462,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1830,Z5386,Z1830,Z1830⟩,⟨(R u49 Z2587 49),(R Z6640 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3263,Z7610,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3335,(R Z7646 u24 24),(R u65 Z22 65)⟩,⟨Z1132,(R Z4540 u96 96),Z1132,Z1132⟩,⟨(R Z1865 u108 108),(R Z5449 u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u60 Z2643 60),(R Z6712 u64 64),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u76 Z175 76),Z3644,Z7742,(R u76 Z175 76)⟩,⟨Z1327,(R (R Z4788 u72 72) u96 96),Z1327,Z1327⟩,⟨(R u103 Z2028 103),(R Z5718 u96 96),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2785,(R Z7002 u108 108),Z2785,Z2785⟩⟩,⟨⟨(R u76 Z548 76),Z3875,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z5208 u15 15) u79 79),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2239 u108 108),Z6072,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u49 Z2895 49),(R (R (R Z7237 u24 24) u64 64) u74 74),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z992,(R (R Z4248 u15 15) u79 79),Z992,Z992⟩,⟨Z1733,(R (R (R Z5293 u15 15) u79 79) u112 112),Z1733,Z1733⟩,⟨(R u49 Z2495 49),(R Z6472 u24 24),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u60 Z3072 60),(R Z7521 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3412,(R (R Z7669 u24 24) u108 108),(R u1 Z39 1)⟩,⟨Z1167,Z4593,Z1167,Z1167⟩,⟨Z1936,Z5522,Z1936,Z1936⟩,⟨(R Z2678 u124 124),Z6812,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z263,Z3716,Z7785,Z263⟩,⟨Z1360,(R Z4819 u72 72),Z1360,Z1360⟩,⟨(R u103 Z2059 103),(R Z5769 u112 112),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2818,Z7096,Z2818,Z2818⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z3994 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1489 93),(R (R Z5226 u15 15) u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),(R Z6168 u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 Z2962 60),Z7312,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z1021,Z4318,Z1021,Z1021⟩,⟨Z1763,Z5320,Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R Z6529 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3180 u64 64),(R Z7567 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3501,(R Z7696 u64 64),(R u1 Z90 1)⟩,⟨Z1195,Z4668,Z1195,Z1195⟩,⟨Z1964,(R Z5598 u96 96),Z1964,Z1964⟩,⟨Z2742,Z6839,Z2742,Z2742⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3773,(R Z7819 u108 108),(R (R Z347 u72 72) u79 79)⟩,⟨Z1393,(R (R Z4857 u72 72) u96 96),Z1393,Z1393⟩,⟨Z2150,(R Z5843 u112 112),Z2150,Z2150⟩,⟨Z2843,Z7119,Z2843,Z2843⟩⟩,⟨⟨Z924,(R (R Z4198 u15 15) u79 79),Z924,Z924⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5246 u15 15) u79 79),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u109 Z2325 109),Z6244,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2999,(R Z7355 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z1037,Z4414,Z1037,Z1037⟩,⟨Z1818,(R Z5369 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6592,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3242,(R Z7590 u108 108),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7718,(R u65 Z128 65)⟩,⟨(R u29 Z1261 29),Z4732,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2009 103),Z5663,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2764,(R (R Z6868 u64 64) u108 108),Z2764,Z2764⟩⟩,⟨⟨Z479,Z3826,(R Z7850 u64 64),Z479⟩,⟨Z1412,(R (R Z4896 u72 72) u112 112),Z1412,Z1412⟩,⟨Z2198,Z5992,Z2198,Z2198⟩,⟨Z2878,(R Z7152 u108 108),Z2878,Z2878⟩⟩,⟨⟨Z962,(R (R Z4219 u15 15) u79 79),Z962,Z962⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z5266 u15 15) u79 79) u96 96),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),(R Z6424 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3045,Z7493,Z3045,Z3045⟩⟩,⟨⟨Z1095,Z4492,Z1095,Z1095⟩,⟨Z1834,(R Z5398 u112 112),Z1834,Z1834⟩,⟨(R u49 Z2591 49),Z6656,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7622 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R Z7654 u24 24),(R u65 Z26 65)⟩,⟨Z1137,(R Z4552 u96 96),Z1137,Z1137⟩,⟨(R Z1869 u108 108),Z5464,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u60 Z2648 60),Z6770,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u76 Z187 76),Z3651,(R Z7750 u108 108),(R u76 Z187 76)⟩,⟨Z1335,(R Z4793 u72 72),Z1335,Z1335⟩,⟨Z2042,(R Z5732 u96 96),Z2042,Z2042⟩,⟨Z2791,Z7029,Z2791,Z2791⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z3879,(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1471 29),(R (R Z5212 u15 15) u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2244,Z6092,Z2244,Z2244⟩,⟨(R u113 Z2928 113),(R (R Z7250 u74 74) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z999,(R Z4270 u96 96),Z999,Z999⟩,⟨Z1737,(R (R (R Z5298 u15 15) u79 79) u112 112),Z1737,Z1737⟩,⟨(R u113 Z2508 113),(R Z6488 u24 24),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7532 u108 108),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3418,(R Z7675 u24 24),(R u1 Z43 1)⟩,⟨Z1175,Z4606,Z1175,Z1175⟩,⟨Z1945,(R Z5532 u96 96),Z1945,Z1945⟩,⟨(R u49 Z2682 49),(R Z6820 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u78 Z282 78),Z3735,(R Z7798 u108 108),(R u78 Z282 78)⟩,⟨Z1370,(R Z4831 u72 72),Z1370,Z1370⟩,⟨Z2083,(R Z5781 u112 112),Z2083,Z2083⟩,⟨Z2822,Z7101,Z2822,Z2822⟩⟩,⟨⟨Z883,(R (R Z4008 u72 72) u96 96),Z883,Z883⟩,⟨(R u93 Z1495 93),(R (R Z5231 u15 15) u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2305 45),(R (R Z6187 u24 24) u74 74),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2979,(R Z7332 u24 24),Z2979,Z2979⟩⟩,⟨⟨Z1025,Z4336,Z1025,Z1025⟩,⟨Z1789,Z5330,Z1789,Z1789⟩,⟨(R u49 Z2525 49),(R Z6544 u108 108),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3195,(R Z7572 u24 24),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3512,Z7703,(R u1 Z100 1)⟩,⟨Z1199,Z4690,Z1199,Z1199⟩,⟨Z1968,(R Z5612 u112 112),Z1968,Z1968⟩,⟨Z2747,(R Z6847 u64 64),Z2747,Z2747⟩⟩,⟨⟨Z366,Z3799,(R Z7825 u108 108),Z366⟩,⟨Z1400,(R Z4864 u72 72),Z1400,Z1400⟩,⟨Z2157,(R Z5856 u112 112),Z2157,Z2157⟩,⟨(R (R Z2865 u24 24) u64 64),Z7126,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z930,(R (R Z4203 u15 15) u79 79),Z930,Z930⟩,⟨(R u29 Z1554 29),(R (R Z5251 u15 15) u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2331 45),(R Z6268 u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u60 Z3005 60),Z7364,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨Z1041,(R Z4426 u96 96),Z1041,Z1041⟩,⟨Z1822,Z5376,Z1822,Z1822⟩,⟨(R u113 Z2557 113),Z6608,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3246,Z7599,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z141,Z3616,(R Z7726 u64 64),Z141⟩,⟨(R u93 Z1286 93),(R (R (R Z4771 u15 15) u72 72) u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2013 103),(R Z5675 u112 112),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2772,(R Z6882 u64 64),Z2772,Z2772⟩⟩,⟨⟨(R Z483 u12 12),Z3831,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u60 Z1417 60),(R (R Z5194 u15 15) u79 79),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,Z6008,Z2211,Z2211⟩,⟨Z2882,(R Z7171 u64 64),Z2882,Z2882⟩⟩,⟨⟨Z970,(R (R Z4228 u15 15) u79 79),Z970,Z970⟩,⟨Z1659,(R (R Z5271 u15 15) u79 79),Z1659,Z1659⟩,⟨(R u109 Z2420 109),Z6440,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3049 u124 124),(R Z7501 u24 24),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z1112,Z4498,Z1112,Z1112⟩,⟨Z1838,(R Z5408 u112 112),Z1838,Z1838⟩,⟨(R u113 Z2605 113),(R Z6672 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3317,(R Z7634 u24 24),Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3324,(R Z7639 u24 24),(R u1 Z9 1)⟩,⟨(R Z1119 u24 24),(R Z4516 u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1850,Z5421,Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6684,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z160,Z3632,(R Z7732 u64 64),Z160⟩,⟨Z1304,(R (R (R Z4777 u15 15) u72 72) u79 79),Z1304,Z1304⟩,⟨(R u103 Z2021 103),(R Z5701 u112 112),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2777,(R (R Z6975 u24 24) u108 108),Z2777,Z2777⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z3861,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u60 Z1426 60),(R (R Z5199 u15 15) u79 79),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2232,(R Z6028 u64 64),Z2232,Z2232⟩,⟨Z2887,(R (R Z7227 u24 24) u74 74),Z2887,Z2887⟩⟩,⟨⟨Z983,(R (R (R Z4234 u15 15) u79 79) u112 112),Z983,Z983⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5278 u15 15) u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6452 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u60 Z3056 60),(R Z7509 u24 24),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3382,(R Z7661 u24 24),(R u65 Z31 65)⟩,⟨Z1144,(R Z4572 u112 112),Z1144,Z1144⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5492,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2666,(R Z6799 u108 108),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z226 65),Z3679,(R Z7762 u64 64),(R u65 Z226 65)⟩,⟨Z1348,(R Z4804 u72 72),Z1348,Z1348⟩,⟨Z2047,(R (R Z5745 u96 96) u112 112),Z2047,Z2047⟩,⟨Z2809,Z7059,Z2809,Z2809⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z3885,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u29 Z1476 29),(R (R Z5218 u15 15) u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2253,(R Z6124 u24 24),Z2253,Z2253⟩,⟨Z2946,(R (R Z7271 u64 64) u74 74),Z2946,Z2946⟩⟩,⟨⟨(R Z1011 u24 24),Z4288,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1754,(R (R (R Z5305 u15 15) u79 79) u112 112),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z6504,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7543,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3488,(R (R Z7684 u24 24) u64 64),(R u65 Z65 65)⟩,⟨Z1182,Z4618,Z1182,Z1182⟩,⟨Z1954,Z5542,Z1954,Z1954⟩,⟨(R u113 Z2714 113),(R (R Z6828 u24 24) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z300,Z3761,Z7805,Z300⟩,⟨Z1382,(R Z4839 u72 72),Z1382,Z1382⟩,⟨(R u109 Z2116 109),Z5800,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u103 Z2830 103),(R Z7110 u24 24),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z906,(R Z4042 u72 72),Z906,Z906⟩,⟨(R u29 Z1504 29),(R (R Z5237 u15 15) u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2315 109),(R (R Z6208 u74 74) u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2992,(R Z7341 u24 24),Z2992,Z2992⟩⟩,⟨⟨Z1030,Z4370,Z1030,Z1030⟩,⟨Z1799,Z5353,Z1799,Z1799⟩,⟨(R u49 Z2530 49),Z6564,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3207,Z7580,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7710,(R u65 Z115 65)⟩,⟨Z1240,(R Z4704 u112 112),Z1240,Z1240⟩,⟨Z1974,Z5642,Z1974,Z1974⟩,⟨Z2753,(R Z6856 u108 108),Z2753,Z2753⟩⟩,⟨⟨Z406,Z3813,(R (R Z7832 u64 64) u108 108),Z406⟩,⟨Z1405,(R Z4872 u72 72),Z1405,Z1405⟩,⟨(R Z2183 u108 108),Z5960,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2871,(R Z7138 u108 108),Z2871,Z2871⟩⟩,⟨⟨Z936,(R (R (R Z4209 u15 15) u79 79) u96 96),Z936,Z936⟩,⟨(R u29 Z1568 29),(R (R Z5257 u15 15) u79 79),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2360 109),Z6372,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3018,(R Z7377 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u29 Z1057 29),Z4443,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1827,Z5383,Z1827,Z1827⟩,⟨(R u49 Z2578 49),(R Z6628 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3259,(R Z7605 u108 108),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3328,(R Z7643 u24 24),(R u65 Z19 65)⟩,⟨Z1125,(R (R Z4534 u96 96) u112 112),Z1125,Z1125⟩,⟨Z1857,Z5441,Z1857,Z1857⟩,⟨(R u60 Z2633 60),(R Z6700 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R Z165 u12 12),Z3639,Z7737,(R Z165 u12 12)⟩,⟨Z1321,(R (R (R Z4782 u15 15) u72 72) u79 79),Z1321,Z1321⟩,⟨(R u103 Z2025 103),(R Z5713 u96 96),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2782,(R Z6991 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u76 Z542 76),Z3868,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u76 Z1442 76),(R (R Z5204 u15 15) u79 79),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R Z2236 u108 108),(R Z6056 u24 24),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2891,(R (R Z7232 u24 24) u74 74),Z2891,Z2891⟩⟩,⟨⟨Z988,(R (R Z4239 u15 15) u79 79),Z988,Z988⟩,⟨Z1712,(R (R Z5283 u15 15) u79 79),Z1712,Z1712⟩,⟨(R u49 Z2490 49),(R (R Z6465 u24 24) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u60 Z3066 60),(R Z7515 u108 108),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3395,(R (R Z7666 u24 24) u64 64),(R u1 Z36 1)⟩,⟨Z1148,Z4586,Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5501 u112 112),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2675 u124 124),Z6807,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z244 u77 77),Z3694,(R Z7776 u108 108),(R Z244 u77 77)⟩,⟨(R Z1357 u74 74),(R Z4811 u72 72),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2051 u39 39),Z5759,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2815,Z7066,Z2815,Z2815⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z3983 u15 15) u72 72) u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1485 93),(R (R Z5223 u15 15) u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2264 u12 12),Z6148,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u60 Z2957 60),(R Z7285 u74 74),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z1017,Z4300,Z1017,Z1017⟩,⟨Z1760,(R (R Z5312 u15 15) u79 79),Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z6520,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7556 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3496,(R Z7690 u108 108),(R Z87 u74 74)⟩,⟨Z1187,Z4659,Z1187,Z1187⟩,⟨Z1961,(R Z5580 u112 112),Z1961,Z1961⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨(R (R Z326 u15 15) u39 39),Z3765,(R Z7816 u64 64),(R (R Z326 u15 15) u39 39)⟩,⟨Z1388,(R (R Z4852 u72 72) u96 96),Z1388,Z1388⟩,⟨Z2133,(R Z5810 u112 112),Z2133,Z2133⟩,⟨Z2835,(R Z7116 u24 24),Z2835,Z2835⟩⟩,⟨⟨Z921,(R (R Z4192 u15 15) u79 79),Z921,Z921⟩,⟨(R u93 Z1531 93),(R (R (R Z5242 u15 15) u79 79) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),(R Z6224 u74 74),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2996 u124 124),(R Z7346 u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z1034,Z4396,Z1034,Z1034⟩,⟨(R u103 Z1809 103),(R Z5363 u96 96),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2550 113),Z6580,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3233 u64 64),(R Z7587 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3575,(R Z7715 u108 108),(R u65 Z125 65)⟩,⟨(R (R Z1253 u72 72) u96 96),Z4715,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨(R u103 Z2006 103),(R Z5654 u96 96),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2757,(R Z6863 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z452 65),Z3823,Z7846,(R u65 Z452 65)⟩,⟨Z1409,(R (R Z4884 u72 72) u112 112),Z1409,Z1409⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z5983 u24 24),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2875,(R Z7145 u108 108),Z2875,Z2875⟩⟩,⟨⟨Z958,(R (R Z4215 u15 15) u79 79),Z958,Z958⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5262 u15 15) u79 79) u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6412,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3042,(R Z7489 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u93 Z1082 93),Z4466,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1831,Z5388,Z1831,Z1831⟩,⟨(R u49 Z2588 49),(R Z6644 u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3292,(R Z7611 u64 64),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3337,(R (R Z7651 u24 24) u64 64),(R u65 Z23 65)⟩,⟨Z1133,(R Z4546 u96 96),Z1133,Z1133⟩,⟨(R Z1866 u108 108),Z5452,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u60 Z2645 60),(R Z6719 u24 24),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u76 Z176 76),Z3645,(R Z7747 u64 64),(R u76 Z176 76)⟩,⟨Z1328,(R Z4789 u72 72),Z1328,Z1328⟩,⟨(R u103 Z2029 103),(R (R Z5720 u96 96) u112 112),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2786,(R Z7016 u108 108),Z2786,Z2786⟩⟩,⟨⟨Z554,Z3876,Z554,Z554⟩,⟨(R u29 Z1468 29),(R (R Z5209 u15 15) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),(R Z6076 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z2916,(R Z7245 u74 74),Z2916,Z2916⟩⟩,⟨⟨Z993,(R (R Z4250 u15 15) u79 79),Z993,Z993⟩,⟨Z1734,(R (R Z5294 u15 15) u79 79),Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R Z6476 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7523,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3413,(R (R Z7670 u24 24) u108 108),(R u1 Z40 1)⟩,⟨(R Z1169 u24 24),Z4596,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R Z2679 u124 124),(R Z6817 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z268 u14 14),Z3722,(R Z7786 u64 64),(R Z268 u14 14)⟩,⟨Z1362,(R Z4824 u72 72),Z1362,Z1362⟩,⟨(R u103 Z2062 103),Z5770,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2819 103),Z7098,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z3998 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1490 93),(R (R Z5228 u15 15) u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2301 45),(R Z6172 u74 74),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2964,(R Z7320 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z1022,Z4322,Z1022,Z1022⟩,⟨Z1765,(R Z5322 u112 112),Z1765,Z1765⟩,⟨Z2522,(R Z6532 u64 64),Z2522,Z2522⟩,⟨(R Z3181 u64 64),(R Z7569 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3503,Z7697,(R u1 Z91 1)⟩,⟨Z1196,Z4670,Z1196,Z1196⟩,⟨Z1965,(R Z5601 u96 96),Z1965,Z1965⟩,⟨Z2743,Z6840,Z2743,Z2743⟩⟩,⟨⟨Z354,Z3774,(R Z7820 u108 108),Z354⟩,⟨Z1394,(R Z4859 u72 72),Z1394,Z1394⟩,⟨Z2151,(R Z5845 u112 112),Z2151,Z2151⟩,⟨Z2846,Z7120,Z2846,Z2846⟩⟩,⟨⟨Z926,(R (R Z4200 u15 15) u79 79),Z926,Z926⟩,⟨(R u93 Z1535 93),(R (R (R Z5247 u15 15) u79 79) u96 96),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6248 u24 24),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u60 Z3000 60),(R Z7361 u64 64),(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨Z1038,Z4418,Z1038,Z1038⟩,⟨Z1819,(R Z5371 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6596,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3243,(R Z7596 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7720,(R u65 Z129 65)⟩,⟨(R u29 Z1266 29),(R (R (R Z4768 u15 15) u72 72) u79 79),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u103 Z2010 103),Z5666,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2768,Z6871,Z2768,Z2768⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3827,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1413,(R (R Z4897 u72 72) u112 112),Z1413,Z1413⟩,⟨Z2199,Z5996,Z2199,Z2199⟩,⟨Z2879,(R Z7156 u108 108),Z2879,Z2879⟩⟩,⟨⟨Z967,(R (R Z4220 u15 15) u79 79),Z967,Z967⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z5267 u15 15) u79 79) u96 96),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u45 Z2385 45),Z6428,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3046 u124 124),(R Z7494 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z1101,(R Z4494 u112 112),Z1101,Z1101⟩,⟨Z1835,Z5399,Z1835,Z1835⟩,⟨(R u113 Z2602 113),Z6660,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R (R Z3314 u96 96) u112 112),Z7625,(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3355,(R Z7657 u24 24),(R u65 Z27 65)⟩,⟨Z1138,Z4553,Z1138,Z1138⟩,⟨(R Z1870 u108 108),(R Z5468 u112 112),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2651,Z6793,Z2651,Z2651⟩⟩,⟨⟨(R Z190 u72 72),Z3656,(R Z7752 u108 108),(R Z190 u72 72)⟩,⟨Z1337,(R (R Z4794 u72 72) u112 112),Z1337,Z1337⟩,⟨Z2043,(R (R Z5733 u96 96) u112 112),Z2043,Z2043⟩,⟨Z2794,(R (R Z7041 u24 24) u74 74),Z2794,Z2794⟩⟩,⟨⟨(R u76 Z599 76),Z3880,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1472 29),(R (R Z5213 u15 15) u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u60 Z2245 60),Z6096,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u113 Z2933 113),(R (R Z7256 u64 64) u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z1003,Z4274,Z1003,Z1003⟩,⟨Z1749,(R (R Z5299 u15 15) u79 79),Z1749,Z1749⟩,⟨(R u113 Z2509 113),(R (R Z6489 u24 24) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7539 u108 108),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R Z7676 u24 24),(R u1 Z44 1)⟩,⟨Z1177,Z4607,Z1177,Z1177⟩,⟨Z1946,(R Z5533 u96 96),Z1946,Z1946⟩,⟨(R u49 Z2693 49),(R Z6821 u24 24),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u78 Z290 78),Z3756,(R Z7799 u108 108),(R u78 Z290 78)⟩,⟨Z1374,(R (R Z4833 u72 72) u112 112),Z1374,Z1374⟩,⟨(R u45 Z2084 45),(R Z5782 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u103 Z2823 103),Z7105,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z894,(R Z4010 u72 72),Z894,Z894⟩,⟨(R u93 Z1497 93),(R (R Z5233 u15 15) u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2306 45),(R (R Z6188 u24 24) u74 74),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2982,(R Z7334 u24 24),Z2982,Z2982⟩⟩,⟨⟨Z1026,(R Z4350 u112 112),Z1026,Z1026⟩,⟨(R Z1791 u39 39),(R Z5335 u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2526 49),Z6548,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3196,(R Z7575 u24 24),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3515,(R Z7704 u64 64),(R u1 Z101 1)⟩,⟨Z1200,(R Z4694 u112 112),Z1200,Z1200⟩,⟨Z1969,(R Z5620 u112 112),Z1969,Z1969⟩,⟨Z2748,Z6848,Z2748,Z2748⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3800,(R (R Z7826 u64 64) u108 108),(R (R Z374 u16 16) u24 24)⟩,⟨Z1401,(R Z4866 u72 72),Z1401,Z1401⟩,⟨Z2158,(R Z5864 u112 112),Z2158,Z2158⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7127 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z931,(R (R Z4204 u15 15) u79 79),Z931,Z931⟩,⟨(R u29 Z1555 29),(R (R Z5252 u15 15) u79 79),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2332 45),Z6272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u60 Z3006 60),(R Z7369 u64 64),(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨Z1042,Z4430,Z1042,Z1042⟩,⟨Z1823,(R Z5377 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2558 113),Z6612,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3247,Z7600,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z147,Z3617,Z7727,Z147⟩,⟨(R u93 Z1287 93),(R (R (R Z4772 u15 15) u72 72) u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2015 103),(R Z5688 u112 112),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2773,(R Z6889 u24 24),Z2773,Z2773⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z3832,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1418,(R (R Z5195 u15 15) u79 79),Z1418,Z1418⟩,⟨Z2212,Z6012,Z2212,Z2212⟩,⟨Z2883,(R Z7207 u74 74),Z2883,Z2883⟩⟩,⟨⟨Z972,(R (R Z4230 u15 15) u79 79),Z972,Z972⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5272 u15 15) u79 79) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6444,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R Z3050 u124 124),(R Z7503 u24 24),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z1114,Z4499,Z1114,Z1114⟩,⟨Z1839,(R Z5410 u112 112),Z1839,Z1839⟩,⟨(R u113 Z2612 113),Z6676,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3318,(R Z7635 u24 24),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41646 ok41646)
