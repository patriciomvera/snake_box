import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s31391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 8560181054193896308774) (lf 57349)) (node (lf 3154485291) (lf 109964249694280) (lf 3154485291) (lf 3154485291)) (node (lf 12027736550504384708614) (lf 138550545711156) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792478765) (lf 1130480481410842632) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1188959098322862084) (lf 3375485) (lf 9076770969544670511172) (lf 1188959098322862084)) (node (lf 62125695688721) (lf 7526974222785304559632) (lf 62125695688721) (lf 62125695688721)) (node (lf 1679561) (lf 9371810775139363586092) (lf 1679561) (lf 1679561)) (node (lf 16443662547) (lf 1130533259848810532) (lf 16443662547) (lf 16443662547))) (node (node (lf 9346855575561) (lf 819744752848519196) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 900799095949033488) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691792317210438565960) (lf 7527091336166825705524) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 141304224719069) (lf 140754334580840) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14563860629) (lf 1135001675037114412) (lf 14563860629) (lf 14563860629)) (node (lf 12953559213) (lf 7379517370382741323804) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 7896107289032050409536) (lf 1990891) (lf 1990891)) (node (lf 3211543) (lf 8707836057283482812428) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597579) (lf 3391829) (lf 8707746005082144538672) (lf 1597579)) (node (lf 97318390292621) (lf 1080976071694614604) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 139650862661696) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007368016167084) (lf 140754333794312) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 909820592747806859) (lf 702640711203520528) (lf 9076897071433748742214) (lf 909820592747806859)) (node (lf 132504104607917) (lf 131951059927056) (lf 132504104607917) (lf 132504104607917)) (node (lf 16175079569) (lf 9372026947921477763116) (lf 16175079569) (lf 16175079569)) (node (lf 138554908754100) (lf 1130511270421233712) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 11879456911) (lf 1080953531236483100) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651925158) (lf 9371954874934276915216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056413) (lf 9298059832039456702516) (lf 2056413) (lf 2056413)) (node (lf 1153061709118554302) (lf 7305703361494888349704) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 6241361941) (lf 864790095440904244) (lf 6241361941) (lf 6241361941)) (node (lf 12953575607) (lf 8265042150715703230492) (lf 12953575607) (lf 12953575607)) (node (lf 6778560549) (lf 9371909865326282195008) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 8560181040999756775438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 9076861030542101807152) (lf 10000343173)) (node (lf 26941189349415) (lf 139648916504660) (lf 26941189349415) (lf 26941189349415)) (node (lf 15638012041) (lf 123159664394326) (lf 15638012041) (lf 15638012041)) (node (lf 16040943791) (lf 1130522263255973902) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 864770297789153296) (lf 9076870070726705397868) (lf 112710479126669)) (node (lf 16308953267) (lf 7084333429808762830864) (lf 16308953267) (lf 16308953267)) (node (lf 65426915254343) (lf 9371765740242601426990) (lf 65426915254343) (lf 65426915254343)) (node (lf 1144050111280365750) (lf 1130534360702631992) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 29139004465157) (lf 13087801408) (lf 29139004465157) (lf 29139004465157)) (node (lf 516157) (lf 6420241642551826022428) (lf 516157) (lf 516157)) (node (lf 15101305037) (lf 9371954894725486215220) (lf 15101305037) (lf 15101305037)) (node (lf 1157564758318907584) (lf 1153030365385375752) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 6510092305) (lf 900819985864613942) (lf 6510092305) (lf 6510092305)) (node (lf 141300197728441) (lf 9371909845535072895004) (lf 141300197728441) (lf 141300197728441)) (node (lf 7449927719) (lf 9298239987019668127816) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 1153052356423565332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617368583) (lf 3211631) (lf 8560262128882793775160) (lf 2617368583)) (node (lf 131403519221903) (lf 1144037459110920259) (lf 131403519221903) (lf 131403519221903)) (node (lf 112713566560397) (lf 7527082324569524437036) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194345) (lf 1130494776001740822) (lf 16175194345) (lf 16175194345))) (node (node (lf 1215997189231337482) (lf 1134996725959720976) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 101716973625493) (lf 9371756716550672252944) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270019068102) (lf 963865983540953134) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1693418338862694456) (lf 1130533262130511942) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 1252047976952643590) (lf 17046986878) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1466539) (lf 7527055294175667142684) (lf 1466539) (lf 1466539)) (node (lf 17248821465) (lf 8265060179407863906358) (lf 17248821465) (lf 17248821465)) (node (lf 3211529) (lf 7969786150348663422988) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049378) (lf 107215269298240) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1663171) (lf 139649520484396) (lf 1663171) (lf 1663171)) (node (lf 13282160193960349040712) (lf 1135024762163740756) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3350935) (lf 1153018272636338212) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375433) (lf 1153051258119880742) (lf 77978150488493595035746308)) (node (lf 11745452171) (lf 1080973874818842696) (lf 11745452171) (lf 11745452171)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 59930162339885) (lf 1130493675550572552) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 1188989885118226436) (lf 3473789) (lf 9076861041537218084932) (lf 1188989885118226436)) (node (lf 62126769446929) (lf 9297861653864642740240) (lf 62126769446929) (lf 62126769446929)) (node (lf 1843401) (lf 918828887621337132) (lf 1843401) (lf 1843401)) (node (lf 16309182643) (lf 1130500274633703462) (lf 16309182643) (lf 16309182643))) (node (node (lf 26939175854089) (lf 864776894858919964) (lf 26939175854089) (lf 26939175854089)) (node (lf 93696104730989123407855638) (lf 918813494458548240) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 9297978767246163886132) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345000124) (lf 1108015258960576620) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416360585) (lf 819750800632234030) (lf 12416360585) (lf 12416360585)) (node (lf 12685058205) (lf 8264961085922410414108) (lf 12685058205) (lf 12685058205)) (node (lf 1990819) (lf 918839882737614912) (lf 1990819) (lf 1990819)) (node (lf 3440925) (lf 8781713105571002810380) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1089541) (lf 3359063) (lf 7969885249331675054128) (lf 1089541)) (node (lf 130304007577765) (lf 1135019264605519939) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 123158724870216) (lf 13490512009) (lf 13490512009)) (node (lf 9298240007367613317292) (lf 1130512367516958732) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 42333143965709) (lf 774708755769425936) (lf 1153049062452035672) (lf 42333143965709)) (node (lf 1080969475564880044) (lf 6641602564839673528336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14430134419) (lf 810743596075876398) (lf 14430134419) (lf 14430134419)) (node (lf 8523800691) (lf 1130533260654116912) (lf 8523800691) (lf 8523800691))) (node (node (lf 11879456905) (lf 1134992876326379548) (lf 11879456905) (lf 11879456905)) (node (lf 9076653868811560468630) (lf 94568469331996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 137453719142602) (lf 8855355988668131672116) (lf 137453719142602) (lf 137453719142602)) (node (lf 141304359002305) (lf 9002803816279254106120) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 120956816359564) (lf 98961684193332) (lf 120956816359564) (lf 120956816359564)) (node (lf 12819292335) (lf 8265060165114212745244) (lf 12819292335) (lf 12819292335)) (node (lf 15638241445) (lf 9298239982621621616704) (lf 15638241445) (lf 15638241445)) (node (lf 3326247) (lf 9076861011850404134926) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 9076897059339120836656) (lf 11074117765)) (node (lf 25841409253391) (lf 1080981569252753494) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 9372026984762366017710) (lf 140754333843470) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 112711552835717) (lf 918841536031588368) (lf 1153056760375722092) (lf 112711552835717)) (node (lf 31339638579221) (lf 8264925050528321617936) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151174) (lf 7896071250339426730030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372058511608756486326) (lf 891820483057057819) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10182981059645083369476) (lf 13691543628) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 516147) (lf 7379472334386467536924) (lf 516147) (lf 516147)) (node (lf 14832738461) (lf 7527136373262611120182) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 9076842994153359736840) (lf 3195139) (lf 3195139))) (node (node (lf 417827) (lf 1008906378532118582) (lf 417827) (lf 417827)) (node (lf 9445602264933595545776) (lf 9298239962830412316700) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040927463) (lf 1080976068271833164) (lf 16040927463) (lf 16040927463)) (node (lf 3359031) (lf 7969786155846221561878) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 9076843020541638803512) (lf 4765048839)) (node (lf 131404458746023) (lf 1144046257687216240) (lf 131404458746023) (lf 131404458746023)) (node (lf 15906480269) (lf 9297969755648862617644) (lf 15906480269) (lf 15906480269)) (node (lf 16175194289) (lf 1130531059885998102) (lf 16175194289) (lf 16175194289))) (node (node (lf 9731956871) (lf 1143993478645571600) (lf 9731956871) (lf 9731956871)) (node (lf 134702322458773) (lf 819734302656217104) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1144009971320127534) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 140754334302278) (lf 1040507) (lf 1040507))) (node (node (lf 1237127) (lf 864785697394393132) (lf 1237127) (lf 1237127)) (node (lf 1548349) (lf 8855220867485170778140) (lf 1548349) (lf 1548349)) (node (lf 827459) (lf 1080963973643927606) (lf 827459) (lf 827459)) (node (lf 3178765) (lf 1153018271025725452) (lf 3178765) (lf 3178765))) (node (node (lf 1368103) (lf 1008911876090257472) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 109962840309806) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1080992019110461640) (lf 1144046255204073556) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3473729) (lf 8560181053094384680996) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 7305739412282139934768) (lf 1335429)) (node (lf 59926672416805) (lf 1144024269602144328) (lf 59926672416805) (lf 59926672416805)) (node (lf 57730333745223) (lf 139650191573046) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639725) (lf 1130511267736879112) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 13490069641) (lf 3383707) (lf 9002983994349209714758) (lf 13490069641)) (node (lf 11216124835161333678096) (lf 98965710602256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843345) (lf 9371864818334892130348) (lf 1843345) (lf 1843345)) (node (lf 8389566549) (lf 1130522264866586662) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288473613) (lf 918820090991370268) (lf 3288473613) (lf 3288473613)) (node (lf 101717107859607) (lf 9371864802941729341456) (lf 101717107859607) (lf 101717107859607)) (node (lf 761883) (lf 7896071253637961613364) (lf 761883) (lf 761883)) (node (lf 14093884496544902529118) (lf 1130538762373087342) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101165137297544) (lf 900815587818102830) (lf 101165137297544) (lf 101165137297544)) (node (lf 16980091037) (lf 7527136358968959959068) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 9298077853035035983936) (lf 7852597349) (lf 7852597349)) (node (lf 3178785) (lf 1153055654421626892) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 9076689893756261417008) (lf 4630585349)) (node (lf 130303739076749) (lf 117660831105108) (lf 130303739076749) (lf 130303739076749)) (node (lf 14564270277) (lf 13690896460) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291503) (lf 1130534357749841932) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000834017446539126980612) (lf 783705504496336912) (lf 1153055659521900632) (lf 81000834017446539126980612)) (node (lf 1080969475564863632) (lf 7527046280379342618640) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 64327403610133) (lf 9297969756748374245422) (lf 64327403610133) (lf 64327403610133)) (node (lf 8523800631) (lf 1130538758212337712) (lf 8523800631) (lf 8523800631))) (node (node (lf 10134659219) (lf 1144021518205829148) (lf 10134659219) (lf 10134659219)) (node (lf 4362543159) (lf 105563585773596) (lf 4362543159) (lf 4362543159)) (node (lf 8389402717) (lf 1008905279020630068) (lf 8389402717) (lf 8389402717)) (node (lf 141304224686305) (lf 7305793433487435923464) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12751913102) (lf 1008905279020490804) (lf 12751913102) (lf 12751913102)) (node (lf 17114325167) (lf 963856087936303132) (lf 17114325167) (lf 17114325167)) (node (lf 16443547845) (lf 1080973869248577608) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 7969876226739257507860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221798021) (lf 3342691) (lf 7969876246530466807864) (lf 13221798021)) (node (lf 91276186993368266130636814) (lf 1144031964036055126) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 6641611587432091074604) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 1130504671472320532) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046280383705464964) (lf 963859940119330832) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 64325255864357) (lf 6715425569931664982032) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748167) (lf 9371810776238875213870) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 1130531062973005892) (lf 7986815065) (lf 7986815065))) (node (node (lf 99516339626131) (lf 14362632278) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558540946620442) (lf 8264916049926136627228) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 8523620447) (lf 8855301946572114755638) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 1153055654153191432) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1144021519950659638) (lf 1466531) (lf 1466531)) (node (lf 1153027620096901296) (lf 98967589650476) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16577847527) (lf 8855401037858544992332) (lf 16577847527) (lf 16577847527)) (node (lf 3506487) (lf 7969822184643240591382) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1153055657374416952) (lf 13355786375)) (node (lf 8781505959783715651726) (lf 1144052852273938499) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1663175) (lf 7896026213243641315372) (lf 1663175) (lf 1663175)) (node (lf 141303419347121) (lf 140754333909014) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11745222795) (lf 13087506460) (lf 11745222795) (lf 11745222795)) (node (lf 9002839869819446395028) (lf 7379562399781945344016) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973401685) (lf 9371909855430677545006) (lf 5973401685) (lf 5973401685)) (node (lf 2056427) (lf 1130537661385048152) (lf 2056427) (lf 2056427))) (node (node (lf 12282159251) (lf 918828892922937388) (lf 12282159251) (lf 12282159251)) (node (lf 8389140541) (lf 7084360458003596869660) (lf 8389140541) (lf 8389140541)) (node (lf 1925349) (lf 8855401025763917086774) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 7305793435686459179020) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 1135012667535679552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649893058) (lf 138550143057966) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7449976939) (lf 9371954913417183887446) (lf 7449976939) (lf 7449976939)) (node (lf 3178821) (lf 1153055656032239652) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1153022671488221232) (lf 1335431)) (node (lf 90673421238059478307651620) (lf 963882476215304259) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 48933166948361) (lf 117660629778496) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057627309) (lf 1130533257969762312) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 3506559) (lf 9076843028238220197958) (lf 11476770955)) (node (lf 106114751783057) (lf 112159850332176) (lf 106114751783057) (lf 106114751783057)) (node (lf 16175079629) (lf 8265105209906579554348) (lf 16175079629) (lf 16175079629)) (node (lf 139104664576181) (lf 1130537658029604902) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 97316511015053) (lf 963856087936163868) (lf 97316511015053) (lf 97316511015053)) (node (lf 135801968418967) (lf 1134986279256752144) (lf 135801968418967) (lf 135801968418967)) (node (lf 614427) (lf 9371810779537410097204) (lf 614427) (lf 614427)) (node (lf 115457101795695841518534718) (lf 140754334695542) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 118759605043336) (lf 1080959579020197934) (lf 118759605043336) (lf 118759605043336)) (node (lf 8523358271) (lf 8855301932278463594524) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1135012667535818816) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 7305793436785970806798) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 9076770958549554233392) (lf 2483200005)) (node (lf 8707709976289488486540) (lf 131952334995540) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502109321) (lf 15033172052) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175194343) (lf 140746884603916) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093899) (lf 819744752043212816) (lf 1153051262549065832) (lf 112710479093899)) (node (lf 12282405043) (lf 9297933711458680799248) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 819750795330633774) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975031351) (lf 1130512370469748792) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14161207443) (lf 13087653934) (lf 14161207443) (lf 14161207443)) (node (lf 12416639157) (lf 117658213859356) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 8855401024664405458996) (lf 6241820701) (lf 6241820701)) (node (lf 1157564759124345056) (lf 1153029265873731592) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12751913102) (lf 1144013269854871604) (lf 12751913102) (lf 12751913102)) (node (lf 4362543153) (lf 1144000075715477532) (lf 4362543153) (lf 4362543153)) (node (lf 7449944167) (lf 8855401035659521736776) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 1153030366190682132) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543577607) (lf 3342697) (lf 8560181064089500958776) (lf 1543577607)) (node (lf 97318524510351) (lf 1080987068958376032) (lf 97318524510351) (lf 97318524510351)) (node (lf 12249124504285601153036) (lf 8264925065921484406828) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792527921200) (lf 1130533258775068692) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1171471) (lf 1008885487811190800) (lf 1171471) (lf 1171471)) (node (lf 101716973740197) (lf 810727103401459728) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9298059828740921819182) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852597305) (lf 1130538759554515012) (lf 7852597305) (lf 7852597305))) (node (node (lf 99516339626117) (lf 16107462768) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056381) (lf 6641611578635998052380) (lf 2056381) (lf 2056381)) (node (lf 1585320401457348696) (lf 8265042165009354391606) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3514795) (lf 9076464693983683182604) (lf 3514795) (lf 3514795))) (node (node (lf 10773348927598900822020) (lf 918839882200670272) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 614467) (lf 117659287601196) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 9298239989218691383372) (lf 16577781927) (lf 16577781927)) (node (lf 3391803) (lf 8560181045397803286550) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 9076689904751377694788) (lf 11208417415)) (node (lf 26941189365777) (lf 6641530507245635469328) (lf 26941189365777) (lf 26941189365777)) (node (lf 1958031) (lf 7896071249239915102252) (lf 1958031) (lf 1958031)) (node (lf 16175145137) (lf 1130511269615927332) (lf 16175145137) (lf 16175145137))) (node (node (lf 1171591) (lf 783715955829489692) (lf 1171591) (lf 1171591)) (node (lf 31339772796967) (lf 8855301925681393827856) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287332425) (lf 9298239972726016966702) (lf 53332287332425) (lf 53332287332425)) (node (lf 14020088513050675216444) (lf 1130533264412213352) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 14429905047) (lf 1008900880973979692) (lf 14429905047) (lf 14429905047)) (node (lf 4094009373) (lf 8855247889082935050268) (lf 4094009373) (lf 4094009373)) (node (lf 1925351) (lf 9371954895824997842998) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 7969885229540465754124) (lf 3195157) (lf 3195157))) (node (node (lf 1035923583015338118) (lf 1144021520621748288) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 109963242962996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 9298240000213807661152) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 9076590809066900946982) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 8560262118987189125158) (lf 90117)) (node (lf 11745468587) (lf 963880277192015939) (lf 11745468587) (lf 11745468587)) (node (lf 14430052551) (lf 105565330604086) (lf 14430052551) (lf 14430052551)) (node (lf 68727060930637) (lf 1130481580922486792) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9740205138888510980100) (lf 3391869) (lf 1153040265016705092) (lf 9740205138888510980100)) (node (lf 35737416605713) (lf 702640712344371216) (lf 35737416605713) (lf 35737416605713)) (node (lf 1843405) (lf 900814489111822380) (lf 1843405) (lf 1843405)) (node (lf 16443662515) (lf 1130534359360454692) (lf 16443662515) (lf 16443662515))) (node (node (lf 1140973581) (lf 819740898585133084) (lf 1140973581) (lf 1140973581)) (node (lf 65424633159703) (lf 8265042144118633463824) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272279) (lf 819754093865517108) (lf 15101272279) (lf 15101272279)) (node (lf 141304224719037) (lf 1130534364192292972) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12416376969) (lf 1135001672419401772) (lf 12416376969) (lf 12416376969)) (node (lf 12953559197) (lf 7527091322972686172188) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 8265042170506912530496) (lf 1925315) (lf 1925315)) (node (lf 3277079) (lf 9002983962463372509196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3424597) (lf 9002893910262034235440) (lf 1335443)) (node (lf 130304007577771) (lf 1080976068271767619) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147973) (lf 112163608428616) (lf 128106595147973) (lf 128106595147973)) (node (lf 8855504637150434525356) (lf 1130494775330652172) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1155085) (lf 878287698908119056) (lf 1153055658313941062) (lf 1155085)) (node (lf 132503030833297) (lf 138548129792016) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069563076752) (lf 9372080991117006307372) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 134706416615604) (lf 1130512369932877872) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 97316510998665) (lf 1080949679992627228) (lf 97316510998665) (lf 97316510998665)) (node (lf 9076653869361651925142) (lf 9298239956233342550032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728715) (lf 918833285667848244) (lf 1728715) (lf 1728715)) (node (lf 1148555360443678910) (lf 7969786148149640167432) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 6241361933) (lf 864790088998453300) (lf 6241361933) (lf 6241361933)) (node (lf 12953575599) (lf 9371846795140289593372) (lf 12953575599) (lf 12953575599)) (node (lf 15906709733) (lf 8855446067257749012544) (lf 15906709733) (lf 15906709733)) (node (lf 3227943) (lf 1153030365788028942) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3473761) (lf 1153051258790969392) (lf 11074084997)) (node (lf 26941189316623) (lf 139646433132611) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906121) (lf 131955757547606) (lf 128107668906121) (lf 128107668906121)) (node (lf 17114718439) (lf 1130531059349127182) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552868493) (lf 878307490117713936) (lf 1153052362329145452) (lf 112711552868493)) (node (lf 8929043885775664726162) (lf 7379481334988652527632) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106488855) (lf 7379562416274619760686) (lf 48934106488855) (lf 48934106488855)) (node (lf 1144050111280234678) (lf 1130537659237564472) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 46732801187861) (lf 13422362659) (lf 46732801187861) (lf 46732801187861)) (node (lf 499763) (lf 6641602571436743295004) (lf 499763) (lf 499763)) (node (lf 16980386013) (lf 9298239976024551850036) (lf 16980386013) (lf 16980386013)) (node (lf 1157563658807279808) (lf 8560262102494514708488) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 158336117375004) (lf 100061195821110) (lf 158336117375004) (lf 158336117375004)) (node (lf 141300197728433) (lf 8855446047466539712540) (lf 141300197728433) (lf 141300197728433)) (node (lf 7986798663) (lf 9372081006510169096264) (lf 7986798663) (lf 7986798663)) (node (lf 3391797) (lf 6494001593950499291158) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764852231) (lf 3285391) (lf 9002983986652628320312) (lf 4764852231)) (node (lf 96218744414351) (lf 1135039058432458864) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 7896017206044386557996) (lf 14832738501) (lf 14832738501)) (node (lf 132507192074417) (lf 1130500273559961622) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1215997189231337478) (lf 1134986279256612880) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 134702591025317) (lf 7084369458605781860368) (lf 134702591025317) (lf 134702591025317)) (node (lf 972895731106496662) (lf 1008901980485746734) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1693418338057388088) (lf 1130534361642156102) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 10256777044238822162438) (lf 783720904101576748) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056371) (lf 783712102706954268) (lf 2056371) (lf 2056371)) (node (lf 140752589652184) (lf 8855355989767643299894) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260681) (lf 8560081960708442816524) (lf 3260681) (lf 3260681))) (node (node (lf 1026915284114751620) (lf 963875879145463872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1728707) (lf 98967723868206) (lf 1728707) (lf 1728707)) (node (lf 132506789404873) (lf 1080987063388209236) (lf 132506789404873) (lf 132506789404873)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 9076897053841562697766) (lf 1106053)) (node (lf 8633859947400709554314) (lf 1135017065582231619) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964805) (lf 123157516910646) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 1130494775062216712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13490004103) (lf 3506557) (lf 1153055658179723332) (lf 13490004103)) (node (lf 11215908654132681342992) (lf 9371648630159615164432) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1974473) (lf 7896125292435443646508) (lf 1974473) (lf 1974473)) (node (lf 9224480056519836713138) (lf 1130504672680280102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3288473615) (lf 878307490923020316) (lf 3288473615) (lf 3288473615)) (node (lf 93696104730988573316399126) (lf 8265060158517142978576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778333) (lf 9371765743541136310324) (lf 778333) (lf 778333)) (node (lf 9445872513899808129212) (lf 1130538762238869612) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14563844233) (lf 864786796906020910) (lf 14563844233) (lf 14563844233)) (node (lf 16980091061) (lf 9297978754052024352796) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 7896125303430559924288) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 9003074034455920082956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 872488965) (lf 3408215) (lf 8560181059691454447664) (lf 872488965)) (node (lf 103915728511117) (lf 1135019269370642508) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107668906183) (lf 131954818023496) (lf 128107668906183) (lf 128107668906183)) (node (lf 1957999) (lf 1130522263121756172) (lf 1957999) (lf 1957999))) (node (node (lf 42334217707533) (lf 774698305241579536) (lf 9003074076237361938520) (lf 42334217707533)) (node (lf 1080961229026328720) (lf 6715389541134645952528) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1089988771729391762) (lf 7896017207143898185774) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896983) (lf 1130534360165761072) (lf 7986896983) (lf 7986896983))) (node (node (lf 792713258540826760) (lf 1135014318951071772) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1515577) (lf 95667980976156) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 9298077846437966217268) (lf 1810525) (lf 1810525)) (node (lf 141304358904033) (lf 9076590792574226530312) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 120958896808084) (lf 107214463991860) (lf 120958896808084) (lf 120958896808084)) (node (lf 1564855) (lf 8855355975473992138780) (lf 1564855) (lf 1564855)) (node (lf 16443613413) (lf 9372026958916594040896) (lf 16443613413) (lf 16443613413)) (node (lf 3375405) (lf 1153051256509267982) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3162467) (lf 1153055656837546032) (lf 13221601413)) (node (lf 61026049810471) (lf 1080981565829988419) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663115) (lf 138553498501216) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 1130493676355878932) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 89619862028304) (lf 9076897093423981297774) (lf 112711552966797)) (node (lf 29140480991253) (lf 8855220860888101011472) (lf 29140480991253) (lf 29140480991253)) (node (lf 103366625961301253300994070) (lf 8265006131814288850990) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913385) (lf 1130512371275055172) (lf 7986913385) (lf 7986913385))) (node (node (lf 10182981059645553156100) (lf 13691805772) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 516139) (lf 7527046286976412385308) (lf 516139) (lf 516139)) (node (lf 16980353181) (lf 864791189650931766) (lf 16980353181) (lf 16980353181)) (node (lf 3219847) (lf 1153049057083326472) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 1080963977066709046) (lf 1351843) (lf 1351843)) (node (lf 1153027620231151800) (lf 9372026939125384740892) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16577798375) (lf 1135019264605585484) (lf 16577798375) (lf 16577798375)) (node (lf 3408183) (lf 9076590800270807924758) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9003074058645175894072) (lf 9597689991)) (node (lf 131403384938639) (lf 1144046255204073539) (lf 131403384938639) (lf 131403384938639)) (node (lf 121509793800333) (lf 7084369473998944649260) (lf 121509793800333) (lf 121509793800333)) (node (lf 141303419347177) (lf 1130533258909286422) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11745239183) (lf 1144021517400522768) (lf 11745239183) (lf 11745239183)) (node (lf 6936804533563976614036) (lf 8264961079325340647440) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 8265105211006091182126) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1130531064315183192) (lf 2072827) (lf 2072827))) (node (node (lf 1499287) (lf 864785690951942188) (lf 1499287) (lf 1499287)) (node (lf 4362575925) (lf 9297942725255005323292) (lf 4362575925) (lf 4362575925)) (node (lf 843843) (lf 1135007169977679926) (lf 843843) (lf 843843)) (node (lf 3195149) (lf 7969822179145682452492) (lf 3195149) (lf 3195149))) (node (node (lf 10847144912193109418018) (lf 1008913531800387648) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 97926681079912863791333380) (lf 117659421818926) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542600) (lf 1144052852273938516) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506497) (lf 1153030367264423972) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 7969822198936891752496) (lf 1597573)) (node (lf 59926672416781) (lf 112155823800355) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933166964745) (lf 109964048269376) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104396091621) (lf 1130512367248523272) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900799099506311300) (lf 3408255) (lf 9076770970644182138950) (lf 900799099506311300)) (node (lf 11216124835161333661712) (lf 100065222246416) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1974417) (lf 963864884029325356) (lf 1974417) (lf 1974417)) (node (lf 8389566517) (lf 1130531060959739942) (lf 8389566517) (lf 8389566517))) (node (node (lf 3288473609) (lf 918841536836894748) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 963849490866536464) (lf 135802102669479) (lf 135802102669479)) (node (lf 778315) (lf 8265006135112823734324) (lf 778315) (lf 778315)) (node (lf 14093884496544902529086) (lf 140754334629998) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118757323341960) (lf 900827139535339566) (lf 118757323341960) (lf 118757323341960)) (node (lf 1564735) (lf 864776895999770652) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 9371864829330008408128) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1153056753933271052) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 1153030368069730352) (lf 1409392645)) (node (lf 6936768500368374268044) (lf 123156241842260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15638012101) (lf 117661435084876) (lf 15638012101) (lf 15638012101)) (node (lf 13503521126143666995246) (lf 1130537656284774412) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 86321394720907) (lf 878297594512916496) (lf 1153056759033544792) (lf 86321394720907)) (node (lf 1466419) (lf 774698306382430224) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 9371756733043346669614) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 140749300523056) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 11544059948) (lf 12013707411) (lf 12013707411)) (node (lf 4362543157) (lf 109961632350236) (lf 4362543157) (lf 4362543157)) (node (lf 6510321693) (lf 1080962874132299828) (lf 6510321693) (lf 6510321693)) (node (lf 141304224686273) (lf 7969876220142187741192) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1228942) (lf 1080962877555081268) (lf 1228942) (lf 1228942)) (node (lf 2089151) (lf 1008892084881096732) (lf 2089151) (lf 2089151)) (node (lf 16443547813) (lf 1135017065582329928) (lf 16443547813) (lf 16443547813)) (node (lf 3506477) (lf 9076680871163843870740) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 8560172056890246201400) (lf 7231862348606289805445)) (node (lf 91277957943850287122169894) (lf 1144031961552699459) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12249124504285601153092) (lf 7084333445201925619756) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722695729) (lf 1130512368053829652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7527046286980976582794) (lf 963849490866397200) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 64325255864341) (lf 7084360451406527102992) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748119) (lf 900815588623450158) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 1130533261996294212) (lf 7986815033) (lf 7986815033))) (node (node (lf 10537312389) (lf 15033720928) (lf 10537312389) (lf 10537312389)) (node (lf 1564861) (lf 8855211860285916020764) (lf 1564861) (lf 1564861)) (node (lf 8523604055) (lf 9298023804341949300790) (lf 8523604055) (lf 8523604055)) (node (lf 3350935) (lf 8707502790911056789516) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 16040911047) (lf 9371909871923351961676) (lf 16040911047) (lf 16040911047)) (node (lf 3522871) (lf 9076626829067826954262) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3375481) (lf 1153056756886061112) (lf 10134610055)) (node (lf 8781505959233624260750) (lf 85771570872336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1663119) (lf 8264961094718503436332) (lf 1663119) (lf 1663119)) (node (lf 16175177905) (lf 1130494776941264932) (lf 16175177905) (lf 16175177905))) (node (node (lf 1171595) (lf 774708756574732316) (lf 1171595) (lf 1171595)) (node (lf 9002857884217955877012) (lf 7527136352371890192400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 8855446057362144362542) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072701) (lf 1130538760896692312) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 918828887084392492) (lf 14429642899) (lf 14429642899)) (node (lf 4094074925) (lf 7527082315773431414812) (lf 4094074925) (lf 4094074925)) (node (lf 1990885) (lf 9298122883533751631926) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 7969876222341210996748) (lf 3244303) (lf 3244303))) (node (node (lf 100617059360903) (lf 1135014321366990912) (lf 100617059360903) (lf 100617059360903)) (node (lf 918844288368394372) (lf 139649654702126) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040960235) (lf 9298239994716249522262) (lf 16040960235) (lf 16040960235)) (node (lf 3195205) (lf 6789194543922755797030) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 7305793455477668479024) (lf 1597575)) (node (lf 90673421238059478307651596) (lf 1008918477656555596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 123158187999296) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127590573) (lf 1130534357481406472) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13624254603) (lf 3539327) (lf 1153049061244076102) (lf 13624254603)) (node (lf 132504104607919) (lf 9664364560) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174915729) (lf 9371909854331165917228) (lf 16174915729) (lf 16174915729)) (node (lf 139104664461493) (lf 1130538757541249062) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731956877) (lf 963877533110681628) (lf 9731956877) (lf 9731956877)) (node (lf 105015642742935) (lf 1143993478645710864) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608356753915930) (lf 900818887158333492) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 9076428662987640897544) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 237595) (lf 1135002774548742190) (lf 237595) (lf 237595)) (node (lf 4228309039) (lf 9298023790048298139676) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1144019866924777536) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 7969876223440722624526) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1153040263674527792) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 131948912214083) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595131529) (lf 16107044948) (lf 128106595131529) (lf 128106595131529)) (node (lf 17114734831) (lf 140754333827084) (lf 17114734831) (lf 17114734831))) (node (node (lf 86321394720901) (lf 819734301515366416) (lf 9076897090125446414440) (lf 86321394720901)) (node (lf 12148170899) (lf 9371720687753653223440) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 7896026214343152943150) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310421719) (lf 1130522266074546232) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 945853788350218387) (lf 12080930868) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 12953526455) (lf 123155772080156) (lf 12953526455) (lf 12953526455)) (node (lf 8389369933) (lf 9371909858729212428340) (lf 8389369933) (lf 8389369933)) (node (lf 1157564759124345024) (lf 7969885227341442498568) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 4362313745) (lf 864791194952532022) (lf 4362313745) (lf 4362313745)) (node (lf 11806208975238779568176) (lf 8265105201110486532124) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274567) (lf 8855446071655795523656) (lf 7047274567) (lf 7047274567)) (node (lf 3178801) (lf 8560262109091584475156) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617319431) (lf 3244397) (lf 9002902921859335503928) (lf 2617319431)) (node (lf 105015240155303) (lf 1135030259721961539) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939107644646129676) (lf 8855220876281263800364) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 141303419363565) (lf 1130534358286712852) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9961448974183116652550) (lf 1080953530431176720) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702322573477) (lf 8264952072126085890064) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 918829987132964910) (lf 135804116164807) (lf 135804116164807)) (node (lf 7852466233) (lf 140754334285892) (lf 7852466233) (lf 7852466233))) (node (node (lf 810733704834072708) (lf 16107724912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564851) (lf 6715398554930970476572) (lf 1564851) (lf 1564851)) (node (lf 15101305049) (lf 9298059833138968330294) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 8707610877302113878028) (lf 3547567) (lf 3547567))) (node (node (lf 99517413499013) (lf 918841539252813888) (lf 99517413499013) (lf 99517413499013)) (node (lf 680003) (lf 123156845821996) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 9372026965513663807564) (lf 15503777959) (lf 15503777959)) (node (lf 3473723) (lf 9076861016248450646038) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 1153030369411907652) (lf 13355901063)) (node (lf 62125695688749) (lf 6715317483540607893520) (lf 62125695688749) (lf 62125695688749)) (node (lf 16040681615) (lf 8265006130714777223212) (lf 16040681615) (lf 16040681615)) (node (lf 17248952497) (lf 1130512369127571492) (lf 17248952497) (lf 17248952497))) (node (node (lf 11745222791) (lf 783712101566103580) (lf 11745222791) (lf 11745222791)) (node (lf 31339772698647) (lf 9298023783451228373008) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288981) (lf 9372026949020989390894) (lf 6510288981) (lf 6510288981)) (node (lf 14020088513050138345532) (lf 1130534363923857512) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782145159) (lf 1080958479508570156) (lf 118209782145159) (lf 118209782145159)) (node (lf 8389107757) (lf 9297969746852769595420) (lf 8389107757) (lf 8389107757)) (node (lf 1990887) (lf 9298239977124063477814) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 8560181039900245147660) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981061849222) (lf 918844280247222339) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 15772246187) (lf 9372026976508780085344) (lf 15772246187) (lf 15772246187)) (node (lf 3342661) (lf 7305793449980110340134) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 1153049059096592422) (lf 90119)) (node (lf 11611234443) (lf 963880284506996808) (lf 11611234443) (lf 11611234443)) (node (lf 15503909063) (lf 109963377180726) (lf 15503909063) (lf 15503909063)) (node (lf 68727060930605) (lf 1130484879457419272) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1188989884648439812) (lf 3416479) (lf 9076843027138708570180) (lf 1188989884648439812)) (node (lf 62126769446957) (lf 8264843985735028801552) (lf 62126769446957) (lf 62126769446957)) (node (lf 1974477) (lf 8265042159511796252716) (lf 1974477) (lf 1974477)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275))) (node (node (lf 26939175854093) (lf 878301993364799516) (lf 26939175854093) (lf 26939175854093)) (node (lf 93694038668630720082395158) (lf 9298059812248247402512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564384969) (lf 8264961099116549947444) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345131228) (lf 1130537662727225452) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14563860617) (lf 1135014320024813612) (lf 14563860617) (lf 14563860617)) (node (lf 16980123837) (lf 819740899725983772) (lf 16980123837) (lf 16980123837)) (node (lf 1925283) (lf 8855337980866691924032) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597587) (lf 3473749) (lf 9076680886557006659632) (lf 1597587)) (node (lf 103915728511141) (lf 1080976073842098252) (lf 103915728511141) (lf 103915728511141)) (node (lf 14564270279) (lf 13422461000) (lf 14564270279) (lf 14564270279)) (node (lf 9298240007368015970476) (lf 1130500272888872972) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 42334217674763) (lf 10939924496) (lf 9003056061838852423768) (lf 42334217674763)) (node (lf 132504104607889) (lf 139647641436176) (lf 132504104607889) (lf 132504104607889)) (node (lf 5839167571) (lf 6715425586424339398702) (lf 5839167571) (lf 5839167571)) (node (lf 138554908639412) (lf 1130522265537675312) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 9731940489) (lf 1080971123422527516) (lf 9731940489) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 9372026932528314974224) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056403) (lf 7896125296833490157620) (lf 2056403) (lf 2056403)) (node (lf 141304359002353) (lf 8560081958509419560968) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 85837127663780156267462668) (lf 878307492533633076) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 918820091528314908) (lf 1581247) (lf 1581247)) (node (lf 16443580645) (lf 9298167925027583557696) (lf 16443580645) (lf 16443580645)) (node (lf 3260711) (lf 8560262105793049591822) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3490145) (lf 9076870037741356564528) (lf 13221568645)) (node (lf 61026184060967) (lf 1008923970718318659) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262138234951729288) (lf 138552827412566) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040911023) (lf 1130534357884059662) (lf 16040911023) (lf 16040911023))) (node (node (lf 95118293049477) (lf 900799095143686160) (lf 9076897092324469669996) (lf 95118293049477)) (node (lf 1482805) (lf 7527055287578597376016) (lf 1482805) (lf 1482805)) (node (lf 65426915254295) (lf 7527136368864564609070) (lf 65426915254295) (lf 65426915254295)) (node (lf 1112522164304265398) (lf 1130538758749208632) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10182836931262867980292) (lf 13423108168) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 499755) (lf 6715389547731715719196) (lf 499755) (lf 499755)) (node (lf 15101304989) (lf 9372026952319524274228) (lf 15101304989) (lf 15101304989)) (node (lf 3162371) (lf 9076770936559321677832) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 963877534855512118) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 9298167905236374257692) (lf 141300197695665) (lf 141300197695665)) (node (lf 7986798631) (lf 963882476215369804) (lf 7986798631) (lf 7986798631)) (node (lf 3424565) (lf 6789194535126662774806) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617434119) (lf 3375473) (lf 9076770962947600744504) (lf 2617434119)) (node (lf 131403384971431) (lf 1135039055815114819) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480325) (lf 8264952087519248678956) (lf 15906480325) (lf 15906480325)) (node (lf 17248952559) (lf 1130504671606538262) (lf 17248952559) (lf 17248952559))) (node (node (lf 9731956875) (lf 1135014318145765392) (lf 9731956875) (lf 9731956875)) (node (lf 134702591025301) (lf 7379517363785671557136) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108004270019068054) (lf 1080959575597416494) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056315) (lf 1130537660177088582) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 783720897659125804) (lf 1237139) (lf 1237139)) (node (lf 2056363) (lf 7895990175650529263644) (lf 2056363) (lf 2056363)) (node (lf 843877) (lf 9298077847537477845046) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 8707655913298387664908) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682161262724) (lf 963877535526600768) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1613893) (lf 100067235512366) (lf 1613893) (lf 1613893)) (node (lf 1080992019110461640) (lf 1135030259721961556) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3408193) (lf 7969876235535350530084) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1153055656166457382) (lf 1138821)) (node (lf 1417261) (lf 1135017070347386952) (lf 1417261) (lf 1417261)) (node (lf 57729259987013) (lf 131953610063926) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016382146554406048989228) (lf 1130500272620437512) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731907717) (lf 3539325) (lf 8560262136579375169606) (lf 9731907717)) (node (lf 11216124835161333678124) (lf 94567664025616) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1646737) (lf 8265060173910305767468) (lf 1646737) (lf 1646737)) (node (lf 2007157) (lf 1130511269750145062) (lf 2007157) (lf 2007157))) (node (node (lf 1140957193) (lf 900805692213452828) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 8855355968876922372112) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 7527136372163099492404) (lf 761939) (lf 761939)) (node (lf 9335178535360133824700) (lf 140754334613612) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14564139157) (lf 864786790463569966) (lf 14564139157) (lf 14564139157)) (node (lf 12684992669) (lf 9371765730346996776988) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 8265060184905422045248) (lf 1876069) (lf 1876069)) (node (lf 3490077) (lf 9076861010750892507148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 8707755012281399296048) (lf 1409359877)) (node (lf 130304007577741) (lf 1144026463994478659) (lf 130304007577741) (lf 130304007577741)) (node (lf 119310502125705) (lf 138551887888456) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826572574767) (lf 1130531059214909452) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 42334217805837) (lf 878296495001272336) (lf 9076861052532334362712) (lf 42334217805837)) (node (lf 8855301943827497320592) (lf 7084324422609508073488) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 64327403610181) (lf 8264952088618760306734) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896951) (lf 1130537658700693552) (lf 7986896951) (lf 7986896951))) (node (node (lf 1204243) (lf 1144003926019784732) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 98966515908636) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 9371864822732938641460) (lf 6510321749) (lf 6510321749)) (node (lf 141304358904001) (lf 1153018270757289992) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 120958896808076) (lf 963869282075697204) (lf 120958896808076) (lf 120958896808076)) (node (lf 17114325175) (lf 9298077833243826683932) (lf 17114325175) (lf 17114325175)) (node (lf 15906676933) (lf 9372081002112122585152) (lf 15906676933) (lf 15906676933)) (node (lf 3391789) (lf 8560081965106489327636) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3195235) (lf 1153056756349190192) (lf 11074183301)) (node (lf 34637770711055) (lf 1080981571400237142) (lf 34637770711055) (lf 34637770711055)) (node (lf 1679437) (lf 139653010145376) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 1130494775867523092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 6346382602072256233604) (lf 79170474893328) (lf 1153056760509939822) (lf 6346382602072256233604)) (node (lf 64324987412517) (lf 9297942718657935556624) (lf 64324987412517) (lf 64324987412517)) (node (lf 103367511432038939215151126) (lf 8855301942174068244526) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913369) (lf 972885277557686299) (lf 7986913369) (lf 7986913369))) (node (node (lf 10537312403) (lf 1335380) (lf 10537312403) (lf 10537312403)) (node (lf 516123) (lf 774704903452196892) (lf 516123) (lf 516123)) (node (lf 1135030266232406172) (lf 7896071254737473241142) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3260675) (lf 9076861008551869251592) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 1135007169977540662) (lf 1368227) (lf 1368227)) (node (lf 1153027620231151792) (lf 9372080982320913285148) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15638257863) (lf 1144026463994544204) (lf 15638257863) (lf 15638257863)) (node (lf 3424567) (lf 1153018271696814102) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3482023) (lf 9076861034940148318264) (lf 10134560903)) (node (lf 7010555477762724118670) (lf 1144046259834699888) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 7527091331768779194412) (lf 130305886822541) (lf 130305886822541)) (node (lf 16175177961) (lf 1130534358420930582) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187983) (lf 10940022812) (lf 1187983) (lf 1187983)) (node (lf 9002857885867424759972) (lf 9297978747454954586128) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 8855401021365870575662) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 1130533263338471512) (lf 2089211) (lf 2089211))) (node (node (lf 1761431) (lf 878307491996762156) (lf 1761431) (lf 1761431)) (node (lf 4362575917) (lf 9371729701549977747484) (lf 4362575917) (lf 4362575917)) (node (lf 106994141370981130044981282) (lf 1144014369366638646) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 8560117989505461846028) (lf 3244301) (lf 3244301))) (node (node (lf 10847144907794593103878) (lf 1080969474624847936) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 97926681115941660810297348) (lf 123156980039726) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131957033582792) (lf 8855446079352376918102) (lf 131957033582792) (lf 131957033582792)) (node (lf 3522881) (lf 8560262117887677497380) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 9002839867066505691184) (lf 1138823)) (node (lf 59926403915789) (lf 112161125466188) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091597) (lf 1130522262853320712) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1006739467) (lf 3441023) (lf 1153040265150922822) (lf 1006739467)) (node (lf 106114751783085) (lf 105562780467216) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101173961) (lf 1008900880974118956) (lf 15101173961) (lf 15101173961)) (node (lf 7852433461) (lf 1130533259983028262) (lf 7852433461) (lf 7852433461))) (node (node (lf 10035244958226898321416) (lf 85767544659996) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 135802102669463) (lf 1008885487811330064) (lf 135802102669463) (lf 135802102669463)) (node (lf 778267) (lf 8855301945472603127860) (lf 778267) (lf 778267)) (node (lf 14093884496544902398014) (lf 1130538762775740532) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 118759605059732) (lf 1008901984982138926) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362592311) (lf 7896071240443822080028) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 963875879145603136) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 7969786151448175050766) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 8560262124484747264048) (lf 2483134469)) (node (lf 8707709976289488486564) (lf 123151745450051) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13490495625) (lf 123158993305676) (lf 13490495625) (lf 13490495625)) (node (lf 140203907735787) (lf 1107962482402443276) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 95117487743115) (lf 810737552788455440) (lf 9003074085033454960744) (lf 95117487743115)) (node (lf 3691421747) (lf 8264916043329066860560) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726248130400632900) (lf 7084369475098456277038) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975260759) (lf 140754334122032) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14161191059) (lf 13087637548) (lf 14161191059) (lf 14161191059)) (node (lf 1405158271937331252) (lf 112160655638556) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 6241820749) (lf 1144013269855010868) (lf 6241820749) (lf 6241820749)) (node (lf 141304224555201) (lf 8560172030501967134728) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1556630) (lf 1080962874132160564) (lf 1556630) (lf 1556630)) (node (lf 1581121) (lf 1080949679992766492) (lf 1581121) (lf 1581121)) (node (lf 15369543845) (lf 1144024264971288648) (lf 15369543845) (lf 15369543845)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3211625) (lf 1153029269094957112) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 1144031966183538774) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12249052438445024641036) (lf 783720898799976492) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171696) (lf 1130522263658627092) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 7527046286980775231620) (lf 963877532305375248) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 64324987297813) (lf 7379508356586416799760) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 7896107279136445759534) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986683961) (lf 1130534361507938372) (lf 7986683961) (lf 7986683961))) (node (node (lf 12147990677) (lf 15033172035) (lf 12147990677) (lf 12147990677)) (node (lf 1548467) (lf 9297933718055750565916) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 9371810780636921724982) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 10773132750418740527108) (lf 900827140743299136) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 565315) (lf 109962706092076) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 8855446073854818779212) (lf 16040911015) (lf 16040911015)) (node (lf 3277113) (lf 7969876227838769135638) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 7969885260326791331908) (lf 11208351879)) (node (lf 1450033) (lf 6346382602065745772560) (lf 1450033) (lf 1450033)) (node (lf 1958087) (lf 9297978762848117375020) (lf 1958087) (lf 1958087)) (node (lf 17248952553) (lf 1130500274499485732) (lf 17248952553) (lf 17248952553))) (node (node (lf 11745222795) (lf 774704902311346204) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424645268) (lf 864770298930003984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510288983) (lf 9298167915131978907694) (lf 6510288983) (lf 6510288983)) (node (lf 14020088513050675347548) (lf 140751984877656) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282159239) (lf 918841537910636588) (lf 12282159239) (lf 12282159239)) (node (lf 4094074909) (lf 810733700471226396) (lf 4094074909) (lf 4094074909)) (node (lf 1876163) (lf 8855446061760190873654) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 8560172032700990390284) (lf 3522833) (lf 3522833))) (node (node (lf 819750800901554310) (lf 1144019869408149568) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8412634141899923931268) (lf 100067638165556) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 9372026971011221946454) (lf 15906726091) (lf 15906726091)) (node (lf 3227973) (lf 8707655927592038826022) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204363) (lf 3539277) (lf 7969876242132420296752) (lf 1204363)) (node (lf 90673421238057828838834188) (lf 1008918473160097859) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 57730333745161) (lf 131954281152576) (lf 57730333745161) (lf 57730333745161)) (node (lf 139104127393965) (lf 1130537656016338952) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 107212852977692) (lf 9076861042636729712710) (lf 11476787339)) (node (lf 132503030849681) (lf 117657408552976) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101141137) (lf 8855446056262632734764) (lf 15101141137) (lf 15101141137)) (node (lf 138554908754148) (lf 140754334040102) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 97316511015049) (lf 1008895937198424092) (lf 97316511015049) (lf 97316511015049)) (node (lf 135801968320663) (lf 8855446040869469945872) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810643) (lf 7896107282434980642868) (lf 1810643) (lf 1810643)) (node (lf 1153061709118619886) (lf 7969633025762309292040) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1286173) (lf 1135002771931029550) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 9371810766343270563868) (lf 8523341879) (lf 8523341879)) (node (lf 7852564549) (lf 8265105220901695832128) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 8560172033800502018062) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 1153049059767681072) (lf 4630814725)) (node (lf 8707709976289488437388) (lf 138546787287107) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15638143177) (lf 16912449620) (lf 15638143177) (lf 15638143177)) (node (lf 16175194287) (lf 1130494775464869902) (lf 16175194287) (lf 16175194287))) (node (node (lf 95117487743109) (lf 878301992559493136) (lf 1153055660595642472) (lf 95117487743109)) (node (lf 16308936883) (lf 6641611572038928285712) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 8264961095818015064110) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310323415) (lf 1130531062167699512) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 12953526453) (lf 138548935098396) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 8855446060660679245876) (lf 6241755165) (lf 6241755165)) (node (lf 1157564759124213952) (lf 8560181037701221892104) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 6509797393) (lf 864791188510081078) (lf 6509797393) (lf 6509797393)) (node (lf 141300197744825) (lf 8855401011470265925660) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 9298167929425630068808) (lf 7047274535) (lf 7047274535)) (node (lf 3211569) (lf 1153049057888632852) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4764803079) (lf 3309933) (lf 9076689898154307928120) (lf 4764803079)) (node (lf 97318524477583) (lf 1135030264486920288) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285601103884) (lf 9371729710346070769708) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194349) (lf 1130537656821645332) (lf 16175194349) (lf 16175194349))) (node (node (lf 1215980696489771014) (lf 1080943082922860560) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 134702322573461) (lf 8855247882485865283600) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 7896125293534955274286) (lf 135804116164759) (lf 135804116164759)) (node (lf 7047159865) (lf 1130522267014070342) (lf 7047159865) (lf 7047159865))) (node (node (lf 1237015) (lf 16912769148) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 7084333436405832597532) (lf 1564843) (lf 1564843)) (node (lf 141302345474265) (lf 9371846809433940754486) (lf 141302345474265) (lf 141302345474265)) (node (lf 3383707) (lf 6789194529629104635916) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436549) (lf 105564055699520) (lf 125906229436549) (lf 125906229436549)) (node (lf 1614019) (lf 131952938975276) (lf 1614019) (lf 1614019)) (node (lf 1908841) (lf 9372081008709192351820) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 7969786163542802956324) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8560262135479863541828) (lf 13356032135)) (node (lf 35737416622097) (lf 7084252365015470014480) (lf 35737416622097) (lf 35737416622097)) (node (lf 16040648847) (lf 8855301941074556616748) (lf 16040648847) (lf 16040648847)) (node (lf 7986913395) (lf 1130522264732368932) (lf 7986913395) (lf 7986913395))) (node (node (lf 1433743) (lf 810737553593761820) (lf 1433743) (lf 1433743)) (node (lf 65424767508519) (lf 9371810759746200797200) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973385289) (lf 9372080992216517935150) (lf 5973385289) (lf 5973385289)) (node (lf 114852565098911132447113276) (lf 1130537662458789992) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10134659209) (lf 1080958476085649452) (lf 10134659209) (lf 10134659209)) (node (lf 8389107741) (lf 9371756723147742019612) (lf 8389107741) (lf 8389107741)) (node (lf 1892547) (lf 9372026953419035902006) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 1153030365653811212) (lf 3293461) (lf 3293461))) (node (node (lf 8486322024707295297670) (lf 918844288233209928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 12080283700) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9224444023324234301610) (lf 9372081028500401651824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162439) (lf 7969876236634862157862) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3342663) (lf 9076861025044543668262) (lf 155659)) (node (lf 15772000427) (lf 1080973869248479299) (lf 15772000427) (lf 15772000427)) (node (lf 8486466154191170060422) (lf 12214501430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722466349) (lf 1130485978969063432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1188989885118226438) (lf 3441021) (lf 1153049061109858372) (lf 1188989885118226438)) (node (lf 62125695672337) (lf 8855139796094808195088) (lf 62125695672337) (lf 62125695672337)) (node (lf 1679505) (lf 9298059827641410191404) (lf 1679505) (lf 1679505)) (node (lf 16577880243) (lf 140754334023716) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 864780749122306076) (lf 1140973577) (lf 1140973577)) (node (lf 93696104730989123407855654) (lf 9371846788543219826704) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 8855256909476329340980) (lf 15101272265) (lf 15101272265)) (node (lf 9445872513900345131196) (lf 1108015258624950299) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14564139159) (lf 810743601377476654) (lf 14564139159) (lf 14564139159)) (node (lf 12685058221) (lf 7896026204447548293148) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 9371846814931498893376) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 1153049057351761932) (lf 3391773) (lf 3391773)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 1153029268558086192) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 1135019267223158860) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638012103) (lf 117661166649416) (lf 15638012103) (lf 15638012103)) (node (lf 9298226494919463764140) (lf 1130511268005314572) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 24740957921293) (lf 13087408144) (lf 9076843038133824847960) (lf 24740957921293)) (node (lf 864788446912544912) (lf 6420241635954756255760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 7084360467899201519662) (lf 16309215443) (lf 16309215443)) (node (lf 2023543) (lf 1130531061630828592) (lf 2023543) (lf 2023543))) (node (node (lf 11879456909) (lf 1134996726765027356) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651826838) (lf 9372080975723843518480) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056395) (lf 8265060178308352278580) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 8707655911099364409352) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 103364630315148) (lf 918833290969448500) (lf 103364630315148) (lf 103364630315148)) (node (lf 17114341567) (lf 7896125283639350624284) (lf 17114341567) (lf 17114341567)) (node (lf 15638241477) (lf 9371954901322555981888) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 1153049057485979662) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 1153052358302613552) (lf 10000375941)) (node (lf 61026184060943) (lf 1008923977362178134) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679563) (lf 139652339056726) (lf 1679563) (lf 1679563)) (node (lf 17114718383) (lf 1130537656418992142) (lf 17114718383) (lf 17114718383))) (node (node (lf 112710479093893) (lf 918813493921603600) (lf 1153055660864077932) (lf 112710479093893)) (node (lf 31339638579237) (lf 783705505637187600) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 864786791604420654) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144050110474928310) (lf 140754334187576) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10182981046450943836164) (lf 13423370312) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 499739) (lf 7084324429206577840156) (lf 499739) (lf 499739)) (node (lf 16980353229) (lf 9372080995515052818484) (lf 16980353229) (lf 16980353229)) (node (lf 3187075) (lf 1153040260990173192) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1008906383028650038) (lf 319523) (lf 319523)) (node (lf 869299194305118384) (lf 9371954881531346681884) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 1008918473160163404) (lf 6912794663) (lf 6912794663)) (node (lf 3522869) (lf 7305703369191469744150) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4764917767) (lf 3408241) (lf 9003056044246666379320) (lf 4764917767)) (node (lf 131403384971407) (lf 1135039060579942512) (lf 131403384971407) (lf 131403384971407)) (node (lf 13758931085) (lf 8855247897879028072492) (lf 13758931085) (lf 13758931085)) (node (lf 141303419363505) (lf 1130522263792844822) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731956875) (lf 1144003925214478352) (lf 9731956875) (lf 9731956875)) (node (lf 134702859460773) (lf 7527091316375616405520) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108004270018969750) (lf 1135002771931168814) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1024123) (lf 1130538759688732742) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 810742501865848876) (lf 14429642899) (lf 14429642899)) (node (lf 1126004373065187498) (lf 8264925057125391384604) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 876645) (lf 1008906378532257846) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 9076590794773249785868) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 1008911880586788928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 105564793733166) (lf 46734412161093) (lf 46734412161093)) (node (lf 131957033582820) (lf 1144037459110920276) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440961) (lf 7969885242734605287460) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 7231952435987167510576) (lf 1204357)) (node (lf 26941055082509) (lf 1144024264971190339) (lf 26941055082509) (lf 26941055082509)) (node (lf 40136939708425) (lf 138550679928886) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104396091627) (lf 1130504670667014152) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 3359103) (lf 8781623065464292442182) (lf 13490004101)) (node (lf 11216124826914795126800) (lf 95667175669776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1974497) (lf 9298077842039919706156) (lf 1974497) (lf 1974497)) (node (lf 7852679253) (lf 1130512369261789222) (lf 7852679253) (lf 7852679253))) (node (node (lf 26939175837705) (lf 918823944650850332) (lf 26939175837705) (lf 26939175837705)) (node (lf 105015777091751) (lf 9298077826646756917264) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 864790090139303988) (lf 761931) (lf 761931)) (node (lf 2089087) (lf 1130537662861443182) (lf 2089087) (lf 2089087))) (node (node (lf 14564139145) (lf 878307492130979886) (lf 14564139145) (lf 14564139145)) (node (lf 16980091053) (lf 7379562406379015110684) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 8855355995265201438784) (lf 7315726437) (lf 7315726437)) (node (lf 3522845) (lf 1153051256375050252) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483101701) (lf 3490135) (lf 9002902917461288992816) (lf 2483101701)) (node (lf 103915460010125) (lf 117653516222531) (lf 103915460010125) (lf 103915460010125)) (node (lf 128106595147913) (lf 139651399532616) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826438324271) (lf 1130533258238197772) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 80999653353768227677749252) (lf 783715955024183312) (lf 9076897081329353392216) (lf 80999653353768227677749252)) (node (lf 1080969475564880016) (lf 7379472327789397770256) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972254741) (lf 8855247898978539700270) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800663) (lf 1107982273275625499) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 1144000075715338268) (lf 1543675923) (lf 1543675923)) (node (lf 3825655861) (lf 100066027552796) (lf 3825655861) (lf 3825655861)) (node (lf 6510321741) (lf 963869282075836468) (lf 6510321741) (lf 6510321741)) (node (lf 141304358772929) (lf 1153022668803866632) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 990895282651824268) (lf 1008905283517022260) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1564847) (lf 9371864809538799108124) (lf 1564847) (lf 1564847)) (node (lf 15906676901) (lf 1008916274136907848) (lf 15906676901) (lf 15906676901)) (node (lf 3440941) (lf 1153018271562596372) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 7305793459875714990136) (lf 13221666949)) (node (lf 61026049777679) (lf 1135024762163740739) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928551710789) (lf 139654083887216) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946225) (lf 1130500273425743892) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7526974222789667537028) (lf 107212048072720) (lf 1153056760912593012) (lf 7526974222789667537028)) (node (lf 31339638464533) (lf 9371729694952907980816) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 9298023799943902789678) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986913337) (lf 1130522266879852612) (lf 7986913337) (lf 7986913337))) (node (node (lf 12147925139) (lf 1597524) (lf 12147925139) (lf 12147925139)) (node (lf 417835) (lf 7895981168451274506268) (lf 417835) (lf 417835)) (node (lf 6510338135) (lf 8265006136212335362102) (lf 6510338135) (lf 6510338135)) (node (lf 3318163) (lf 9076897037348888281096) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 1400995) (lf 1400995)) (node (lf 1153027620231119024) (lf 95669054717996) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15638257831) (lf 8265105227498765598796) (lf 15638257831) (lf 15638257831)) (node (lf 3473719) (lf 7305739397988488773654) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3506545) (lf 9076897063737167347768) (lf 11208302727)) (node (lf 8781505959783715651750) (lf 1144052854756982908) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854107422429315212) (lf 819749695819005996) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17248952557) (lf 1130537656955863062) (lf 17248952557) (lf 17248952557))) (node (node (lf 11745239183) (lf 10469531676) (lf 11745239183) (lf 11745239183)) (node (lf 9002857885867424759956) (lf 9371765723749927010320) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106603593) (lf 9298122879135705120814) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 1130534362850115672) (lf 2056435) (lf 2056435))) (node (node (lf 14429905047) (lf 900827139401121836) (lf 14429905047) (lf 14429905047)) (node (lf 4362575901) (lf 6715425576528734748700) (lf 4362575901) (lf 4362575901)) (node (lf 1892581) (lf 8265105215404137693238) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 9002839847275296391180) (lf 3293453) (lf 3293453))) (node (node (lf 10847144912192639614982) (lf 1080969471201927232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 97926681115943859833552900) (lf 131953073193006) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131957033566408) (lf 9298167937122211463254) (lf 131957033566408) (lf 131957033566408)) (node (lf 3547567) (lf 9076861023945032040484) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 9076626843361478115376) (lf 1204359)) (node (lf 90671650296583557193433100) (lf 112155823800387) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745221) (lf 12885590080) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091565) (lf 1130531058946473992) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 9597722763) (lf 3473791) (lf 9003056051943247773766) (lf 9597722763)) (node (lf 97318524526737) (lf 109960827043856) (lf 97318524526737) (lf 97318524526737)) (node (lf 16174915785) (lf 1144008871808499756) (lf 16174915785) (lf 16174915785)) (node (lf 68727329169461) (lf 1130534359494672422) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 79724190736521) (lf 107212853379100) (lf 79724190736521) (lf 79724190736521)) (node (lf 100617327796375) (lf 1080943082922999824) (lf 100617327796375) (lf 100617327796375)) (node (lf 679963) (lf 9298023803242437673012) (lf 679963) (lf 679963)) (node (lf 14093884496544365527102) (lf 140754334679156) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118759605059720) (lf 1008901980485607470) (lf 118759605059720) (lf 118759605059720)) (node (lf 4362592303) (lf 8265006121918684200988) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 1008911876090396736) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 9076590795872761413646) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3440987) (lf 8707836077074692112432) (lf 4630618117)) (node (lf 8707655931444491223180) (lf 123158389325908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 128107668906181) (lf 14362001492) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194347) (lf 1130538755796418572) (lf 16175194347) (lf 16175194347))) (node (node (lf 95118293049483) (lf 810727102260609040) (lf 9076861061328427384936) (lf 95118293049483)) (node (lf 7717969971) (lf 8855211853688846254096) (lf 7717969971) (lf 7717969971)) (node (lf 102762089264516544363790356) (lf 7379517380278345973806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975260727) (lf 1130511270958104632) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12013723795) (lf 11678277678) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719541) (lf 10469670940) (lf 106115288719541) (lf 106115288719541)) (node (lf 8389369941) (lf 8265105214304626065460) (lf 8389369941) (lf 8389369941)) (node (lf 141303419248833) (lf 9076680864566774104072) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1556622) (lf 1135014320561684532) (lf 1556622) (lf 1556622)) (node (lf 4362575921) (lf 1134992876326518812) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 8265105225299742343240) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 8560181044298291658772) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3309929) (lf 7969885253729721565240) (lf 1006706695)) (node (lf 97318524510375) (lf 1080987066810892384) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124496039062568972) (lf 7895990184446622285868) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662138928) (lf 1130531059751780372) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 7527046286980976582788) (lf 1008895936393117712) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 93091568025198314593337364) (lf 7527082309176361648144) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 8265042160611307880494) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852597337) (lf 1130537660042870852) (lf 7852597337) (lf 7852597337))) (node (node (lf 12147925125) (lf 15033983072) (lf 12147925125) (lf 12147925125)) (node (lf 1548459) (lf 9371720694350722990108) (lf 1548459) (lf 1548459)) (node (lf 6510338137) (lf 7896107283534492270646) (lf 6510338137) (lf 6510338137)) (node (lf 3482023) (lf 8559955859918876213260) (lf 3482023) (lf 3482023))) (node (node (lf 10773348923200854310916) (lf 918839888039215168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 581699) (lf 112161729380396) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 9298167931624653324364) (lf 16577781959) (lf 16577781959)) (node (lf 3359035) (lf 7969885235038023893014) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 8560181070686570725444) (lf 13355835527)) (node (lf 35737416622125) (lf 6420169578360718196752) (lf 35737416622125) (lf 35737416622125)) (node (lf 1630351) (lf 864785692092792876) (lf 1630351) (lf 1630351)) (node (lf 141303419314353) (lf 1130504672546062372) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 11745222791) (lf 878296495806578716) (lf 11745222791) (lf 11745222791)) (node (lf 1499191) (lf 8265006115321614434320) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 9371954891426951331886) (lf 5973401673) (lf 5973401673)) (node (lf 14020088513050675347516) (lf 140754334449752) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 14429642887) (lf 963864884029186092) (lf 14429642887) (lf 14429642887)) (node (lf 8389107765) (lf 7896017197248293535772) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 9298167919530025418806) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 1153029266142167052) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981531652258) (lf 1144019866924638272) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1026930679425286276) (lf 105565196386356) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 9372081014206750490710) (lf 15906726059) (lf 15906726059)) (node (lf 3260741) (lf 9002803832771928522790) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 8560172052492199690288) (lf 1335435)) (node (lf 97318390292645) (lf 1008918479804039244) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123534404) (lf 138551351017536) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9298240007368016167116) (lf 1130538755527983112) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13624270987) (lf 734172510832263184) (lf 1153051260267364422) (lf 13624270987)) (node (lf 106114751766673) (lf 123154966773776) (lf 106114751766673) (lf 106114751766673)) (node (lf 16174882961) (lf 9298167914032467279916) (lf 16174882961) (lf 16174882961)) (node (lf 1135041812513980596) (lf 1130504673351368752) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 9731956873) (lf 1008892084880957468) (lf 9731956873) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 9298167898639304491024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810635) (lf 8265042163909842763828) (lf 1810635) (lf 1810635)) (node (lf 1153061709118619838) (lf 7231916385199915925512) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1946329101) (lf 819754099167117364) (lf 1946329101) (lf 1946329101)) (node (lf 8523341871) (lf 7896107269240841109532) (lf 8523341871) (lf 8523341871)) (node (lf 7852564517) (lf 8855401031261475225664) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 7969885230639977381902) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9003074054247129382960) (lf 9463472261)) (node (lf 1433647) (lf 138551552344148) (lf 1433647) (lf 1433647)) (node (lf 14564270217) (lf 17046683732) (lf 14564270217) (lf 14564270217)) (node (lf 17114718443) (lf 1130512367651176462) (lf 17114718443) (lf 17114718443))) (node (node (lf 95118293082253) (lf 864780748316999696) (lf 1153056760107286632) (lf 95118293082253)) (node (lf 12282388627) (lf 6715398548333900709904) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 9297978763947629002798) (lf 1761367) (lf 1761367)) (node (lf 1144050111280365782) (lf 1130533261190987832) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 29139004465171) (lf 12886237248) (lf 29139004465171) (lf 29139004465171)) (node (lf 105565532897460) (lf 139648446742556) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 9298167918430513791028) (lf 8389369885) (lf 8389369885)) (node (lf 9482770506746634698944) (lf 9076689871766028861448) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 6510092317) (lf 878307492667850806) (lf 6510092317) (lf 6510092317)) (node (lf 141300197744817) (lf 9298122869240100470812) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927751) (lf 9371954905720602493000) (lf 7449927751) (lf 7449927751)) (node (lf 3244337) (lf 9076861015148939018260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1153030368606601272) (lf 1543626759)) (node (lf 131403519221927) (lf 1144037461594194016) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758980237) (lf 7084360466799689891884) (lf 13758980237) (lf 13758980237)) (node (lf 141303419363561) (lf 140754333892628) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 9961448974183116652550) (lf 1080971122617221136) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103916265447589) (lf 9297969740255699828752) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804116066455) (lf 8265060175009817395246) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338862825528) (lf 1130531063107223622) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1252030384766599174) (lf 16913031292) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 2056383) (lf 7379481341585722294300) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 7896125297933001785398) (lf 17248821469) (lf 17248821469)) (node (lf 3178761) (lf 7231916387398939181068) (lf 3178761) (lf 3178761))) (node (node (lf 810742502000967812) (lf 105558753960000) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1630403) (lf 138550008840236) (lf 1630403) (lf 1630403)) (node (lf 7584161865) (lf 1008923970718318676) (lf 7584161865) (lf 7584161865)) (node (lf 3522875) (lf 9076590807967389319204) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1122313) (lf 3219847) (lf 9002983993249698086980) (lf 1122313)) (node (lf 62126769446959) (lf 7379400270195359711248) (lf 62126769446959) (lf 62126769446959)) (node (lf 130855441318030) (lf 9298023798844391161900) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577896691) (lf 1130531060825522212) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 810733699330375708) (lf 1187857) (lf 1187857)) (node (lf 65424767508503) (lf 7527172381168909221904) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510288969) (lf 7084369478396991160372) (lf 6510288969) (lf 6510288969)) (node (lf 141304224719085) (lf 1130538761970434152) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12416376981) (lf 1080971124496269356) (lf 12416376981) (lf 12416376981)) (node (lf 12953559221) (lf 7084369465202851627036) (lf 12953559221) (lf 12953559221)) (node (lf 1892515) (lf 9372080996614564446262) (lf 1892515) (lf 1892515)) (node (lf 3162391) (lf 8560262104693537964044) (lf 3162391) (lf 3162391))) (node (node (lf 1400875) (lf 109956800512067) (lf 1400875) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 123157382692916) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941613) (lf 138000520839195) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p31391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ea914c43707ed489e12181eca44b1d9c911c7e1100e4712910c3d70b8613041ff521f84be459a90ec3b3036943b6005801b21d9486e43e822b8ebe0212110c22b04420d9a90cd1490ffd485e36186c50ba245f290ac83b0f4d484e2c08648a423463c429520f848a07b2906c5810d39482e1ea859d095a0fb2904c67f0b62162a903c4af07d948162d891a2a4070f74876480387ae0ffc0b082f5100548062e184c707fd47fe042876590761d92193c5d700e2101a192c32506b60c9a8fec03f022e477a8fdc5a50bd543be0e290eea3f3071c12181ed23ef036c3d188710ee547d62c3857b09ae101a3d2c1c703da46f40424355838e04bc17d81ef02c61e9417ac8630f050bc617a835505e1451e03e91468c8f05b427243b18762191a8f9c4330b4e17928f8c6a51a2e0dec62f46a586e20dac1b68c688d43072c02481de8c531a942b986a08c4b18a42b88624a3df10fc2b151ed8dce14ec055850f0c1647ae10d91e991121ec643687b0a3cf1a4c34a8d988f6b1fbc3da51e5840209528f1c09701993e1633f85b10d3d3dbe1a981b69edb03cc0134f6b9f0a3dac7b78f6ca3c315bc2b8864890b31f8442c4f859f0a3e0c36c8f7e9f0b1b7436d8f849edf1b5c7b747478e8e214a0ebc1c5006a08540eb51df812e03428eec6ed0dd61cf2363c67f0d451b0e361857b0d8d46661a891991101444688885288fbf226c1a887ef0fbd476e18488950f9b21dc3e651d987ba16c41fc4205846a08f410280cea29f0ebc8a751d78d821afc18e84e2a3ab0c5427151d3812e033a8e8c47b0a51473e0e78205004d46be1fe91af010d46ce02e91b2a39b0bf40f751cb87460f1a8e4c05d005e46ca8e3c75f0e8f1d1c3fe83fca38b171c1fec3d707f90fc61ee83f0a15f42bc36c86d720c942be83786dd215d470e1eb806907fd470636786cd20c146fe0e685d50b1546f6874875e89a704e426984aaa37746ec56f869115b146ee349869516311e563ca91b990fe1d823dfc8710f7d46de2f081ed236b43a442947bb90fa1eea8d9c3d707fa46c604191af8ffa21f43af488f911e224440f51ad840609b28d5cec3059e39728d4c69117f9469e25a91a5910e208e43b8822a1bf1b9c86f51a387ba10e402283f6a343162c37786850a51467e02783f6a33b17242f3519b8d061a728ccc8910fad465e1cb83ba90eb221c37087558eaa21d28cac3710ded464e29886f487d70f541f551918f26463e43e87fca31b0bf4602518b838a075a37bc6e70ded46260cf8a728deb1b9c37a51878dce0ddc37b51818dde46028c2c5ab0d39460e1118366a3031a0429450ef859e165401c81d881af0ecc39040d381a6003406b470b875643ba287c37b0c161bea22ec6ed074e1cbc38f85d1070a150c38585f322ed115e22b850f08b945fe29d860321bd45f6376872f22f70e9c39051798a8e1c2a8bbc6eb0e121c2c33f85ab0b150f460e580430b660b8c0f243cf87a20d4c1e75175809e0fca3a5c4a908ee138a3a4c0090e961d2222fc09b08be03428b9d0db1079448614a9120a2e3169c1f8516f8b5217a28b6c59503ad1df60e6877c8ea70f7c3a9477d862207ea0a2c79b028a1d3e3a7877ca2d719e421385eca2d313542035167839a173c0fc51658cfe0c54362516385820d9a391c6ed0e451f5643187d4a2c30f741fc848107ed1de643f877890bf21f442f515f9c8a14a28aec5b500a20fd23fcc83b0ff1456e43f87948f3b19fc362475389ae1094203425b8ea61e7212bc25b04ae0d9a8acc47708ea09c20fec6ed03fa17542ec8722a2af17640fd5155839a07f2869c54521a5454e07e8270a2a3160434f514f81fa06da323c6ed0c8e1c828a6c38307991db6438876c8f8f0e141e6477b90c61dea3adc75b0f8d452e375870aa29321fc3f951478bb607ea42dc85b10e21fd2414c89110511eb644287aca28b20a44488880905f211c41751438eaa20b28a0c549227f0e0c0d6513d8ff220ec3cd48318fe621fc41840cb8a92032a3c4c7c510ee1e2289bc54b226d44ee3f9887f10a944e6144827f158544de1c881aca26b1a4c1bb86f8a26717cc3105127a24e1952898c7c510ee221a897c20304dd44b635890ca8bdf15bc36045ed8bda15bc2f7512b8ba21b02894c657224f223c448886490d7440430288890caa1d5e3ab886aa2030de48805125a1b62202891c89311064452890c381078d44561ba9114a1af0cf486b511f86c209ca88ec0c70359446e0e781d106cd44661018238a22f1bac1c7861d0e1943c637390f08ebb1d743e48308a22b1b9c29f86930df143ce1ca90f28f0f22143c35113a1f20eea888c1390369443e3f287c3910a1f0a886c3e107c614a2885c2b505ad442627884a50971441e25284cca20b03240ed823aa1bb437432c51038c0a086a880c53f0c0a1bea87fc2b921fb080c1c38366a1f71b9c199869307761bdc87cc8830fc943de1c48155035543d612a834f061143ce15a8308a1e314fc37c50ef82d606d2876c5b107ed43ae3c990e990fa1e7a873c89b21cb0eec3f6c75b0fd9212e3a3884b0ad91ee643687b8a1c7095443287b791221eda870c131004d437e32a86fb21bb219c441c8851105436e448888ea1b30d5419050d786fe0f1a86ac88f11221f8a065c0cb21a70e340d647598eb21e32868c5810af206d40b6816b0d89) (ReplayFast.packedGroup 6 0x17548aa524584d64912963c1f5075606d20b8c171004d057e097815ea4e3019c93852c586760f1a071c7b106a103862ec81f8800b038c00280e0a587091c31952c18af2187a95fc3a507992c4e27a84fb16254af62d2919ca57704bc40152b98cc6467295bc23f05554ad61d68366a5670f14158524980ca4922958d18f23894abe2ce83eca55b01142d383f4a557172c2f552a983620eac1d781f4a54f18f40fc52a5870606aa951c2bb02754a8601f8092a53f01bc04952598b96496206ec77101b94a7690c83fea4a701bc929529b85f6301294cc6770bd9470603891c08893169c1fb42f588920282004c2f500114a5e9498593007621548a483eca4db018493652958b7a07b2949c5930bc14a462e984068ee71dcc0f65289a42a48ba031c0632511499693291c4a51f16b41fa528d8166009a944d1c50b8e090c93252838e6e0f3a93fc5450351499640387a903d9494e12f92458baa07e2904c3b3036d48063bd8008a3db0eac0db51d78bb6101a8e0c5cd080d46de886927ea33f0f748cf517f8bb2475a401c067100545b603091f88f4b016c3d251358dce45fa435c6e710d544762de91b6a207163c932510186f647b20fec1cd03f943ce1bd910291230f74944488580ea4a0a43fc05724d921f6327924490ef016c913486d87ba4822428c3d72401213e0349252908f1b2c8e04845838a45b2287c6e70a1d117622e917c9077152488e46fd8dce1bf20eac1c503a907660e281d8834b066c0d243e987aa0fa21f7c3d507dd20e619690f283e3071c0f843ff87ae0ffa0f6c1c703d907ae0e381ea8e271ba438947198dd21c6238ac6e90e291c463748710906f1b9c88047ef8dce44d237cc6e70df110061eb84008df71b9c37d47178dd21c5a216c41708591f4e3f787d28f1f1fbc3c747758fde1dd23edc8470fb5206e42388448fc3211c40d47518fc21d423b3c7e10ecd201641d88048edf20ec3b7481990da2062407c86d101d203643b880c8f8b21dc3e247d9910a1f623a6c8850e99205644288149067224441947c991221f223b5c87f0ed51d1643e87448adb21442b64835909e15b228dc8370a3520ce419851a8fb720e428d47d9906a146a1a8c7db06a11d363ec835080131d3400447458e8a00223a8c75100114a2e2c08620a483018c92051f580f647d2917c069245d4886209922083af166c0eb44d387c6134a8e2c069238945e63759178a2eb0f748ba5121874644828bdc6ed22f545c61ee91708efb01e43be475380f61d4a8b7c5cf22dd1a2e377868a8417073c105471d8dda1c7238fc6ed0e3d1c86376872083f307340fc41f7839a07da0f3c1cb03cd07960e581e483c3072c0f041e38396078a0fac1cd03e90fce1ee83f287f30f741fc45fd8de217f2384c6eb0e111c1e37587068e0b1bac382440787be101a161c1d1058512ae1f184aa83bf072c0ef470d8dd61c32878c37d21e10fd61ee83f4a2af01e48ab44df8bae137a916c079245909660e78258a2cf01d48b340d78dda035a8aec3dd22b9445e2a39116a513119c1fa5287804e15f40fc528582ca009a941c11d012508f603781cd04ba07e211bc23706ae08f2912c13d0329481e20b9206885b00ec9034327885a0f7c26a8326a1ff16b491247dd875243fa3c6c78d06a2211c3ee47a98fc21ea293dc09501b948462e8927aa36f071c1228651236d46d68da85e08e8f16ec3a35157839a0c748ab430da42217820fdc1cd03f607e4186825690432214410520787aa164c903528180620212938c3d724e149fe8c08529027212aa381c7030c5149f625983ed87aa0fb20f7c1c703dd49260e385bd249109662fb8258a4f71c6c35f52798202020a93bc5bb07f949d60018082a28f07348a3527381ea009a938c4c307fd483e0e3920ea4df1324416c51b105a21dc41b51478622451a936c5bd244d49ae2c985b90ca21782934c073036d499e2d882e490b31d9c42c85e0a4cb194c2f05263a3720212930d1bd0101497e3d4856d0fc2214226fc3df00f6137c20348718cee17a21aac06506a91dce3d188710ee6038a06fc0df0ee321f43b85245842616642289244851f1e7c1474291838e0a42914c5a72451001e003815e90c707340fc81fb075206c23ebc8910fae0d423c1c78310c61d8a92ec3a70e5a0f3292dc12f095e00ec0a45227838e489a92cc67f0d7d495e1d281b0a4ab0b4c2598bfca4a70bec917522380d2488c9175251839a451a911d2230f51493e1c08232828f00dc09784af033e051a926c3a5036d492e00380da9003018c1eb84c307fe200c400800710e21dcc06d43f787ba0fda91cc5cb0bcd1fce1c181a68f771fcc43f806924710a460f682910f3f1eec3cf5233887648ca3bfc87d0efd492617d81eea44b0f740259224a48f08fc3194089838e0222922c5f10c19490e3438366a2cf09748b35215a42a2012912c46d07e9136e26d8528a437489404247fda4361ff28b4c3df0b9610ac8b452418b7e0ff212cc25904460274105522180ba488291fc68306cd48f61da8334909b21fc426856ca4771734211923285cb0b9435152398ffe471291bc5a30bcd47360e3805b011317148e640878be6188a000c08700020222914c3dd245148d6906861ea467169c2f551b9a3721fca918c031241548a60279228a45f071c2e381eea45b173c3be522b839a)) (q (ReplayFast.packedGroup 6 0x254107918b01ba1e4a08ed08904b604740928f8c823b0024820803d0b4242b4107918b0f261e6c3b887f925ca096c07f90ad00124104205811d213a3ea423a90c1048e001212dd0ad00124104929909d25763fbc12d8029008a010401f90891f7e3e3420584af041e4b8a12dd0ad04c6494c84e92e1216e096c204840b0892422212dd0ad04c64aec97090b71fde096c2d0859f2112431421d920284b74b8485b825b1fdd4b7625783ec84b74b74844803d25ce1fec12d81d925a305f40c192d0a5cf00f4972c3ed095e05f47df52dd80da4bb2968d06d059e3efa95dc263215a4aec97090b6a577010c131806d25c9494e85680092082494c01480450086010401f90891fde3efc7c68237095e083c971811d1f520414559525384c610a43c0474f8ca21d3a3c0c06d012508be11781de84c7098c3c05245a112169c448478182e23f6a131c7811f1a00fc7ed90ad00d6024c2048263200e0194214909d0986171c1ff88070f52213c836818925763efa131c06b0f023e3401f809325a201ac92290c10f023e3401f80930812025c7ed90ad00123c2c03384c30b7e0ffc3ff88052292215c92990b70876481c2e790891fde07e42d0803d07d6098c22680d123a60e3411a5253a18201ac00490410ca24a4c9754781a15a1e047d4925325b94b8e2d0918b227a0fb296ec06b014600248208093008a010c8448fef046e083c08e8111155d494e92992d188524272929d0ad1fb6494c1fd84c309ce2a72929c00902224102903c5cf0b5245ae91581f903ca1f740f1478181b206ca1f7c381078e058e1ae8238828b1f7c3894009828a401c0378009025208f48448781215a105c20590b7014b45ac84e4009828a401c03780a5001242b40c292a880130514803806f025208f484483ef1f7e058c7c68033014a3ea492990c10012427492087ff229212bc90383ed216e16342e792cf8882468e33c85e882c702947d48145200e494c8608009213a49043ff914900de0fbc7df803f0246024c220843f086a42dc856842d211100260a2900700de00247c6803f02464b8a004c145200e494417b806f07de3efc0528fa9012a00cc094842923ae024c25f8045008605bc8448fef1fb60f540e2805f025e00240b1414582520512333c04507e5051633390b708820512401c22703c50516401806d028a02947d48093007e3e340818a969007199c85b8781215a05141f78fbf1fb6200c84e8071085e4bb484484af1849200e1f78fbf0f0242b409781450b8e130c40146678f0242b433392d0910b3e347df81a702064622333c0a51f520fbc7df81450f02199c7f792cf2159199e2de90ad00c200e42ca91a321de2114836820d110a214c87481ed047e093c15590c10cce4322442c5e10c96221415851a38b7a1e4c8ad90e910aa07b42f0823f0c961b74157906d110b0f148644799831e41b23c0c0a5080306140d941458f023fbc0a290890b4210040c7906d07de3efc01d82cf03b21e4c3bf80a51f5201840c28fdb02bf0bec0af478187de3efc0a2908900760f5420481290802063c83680a51f5201840e38043012606140388fdb213a04bc17d840d02be42dc3c085a90e92078c04a82271f19051620081451fde16d48d1414587de3efc2048401031e41b490290c5008a00e42cf92dd216e169c0a288911f1910060948409215a100485b8411082e42748448071008a024a3a7c475218110068568129081202947d48061038e0fbc7df86790802422420584af213a01c42e680930bd2010c01f85a51fde3e3486282d5012a1d3c7ed818305e2040c56c474f80760f54097920124b5100633c8129081202947d48061038e0fbc7df80450b4e4bb444885e900e201b47c685b7213a3f6c04a803307ae04bc2618751100e100221cd29921910fbe1f7817d1fb50fbe052817182ba06ca08ec40b2561029608e806b014a05c484480450872024a0b8c0a5110a00a40218041007e3fbc7df8f8d0b4205160c7818520da3f6c167819f025e05140ec40a5823a01ac85692e71f7e05c485b9167200e4bb4844803b095e2214021803f1fde3e342d080a520da0b3c0ec87990ef6067c0a540a58b4212bc01d83d5038e060c7ed812f00ca051c3bb874f0ef61d143cd87f7231602941f74885823a01ac049840911094bb6022843b012505c6856811d00d64b7c836817125d7422411ec045086a024a0b8d2e71f7e05c47c68033047a047420b84af0b2610b444292970ff6010c325825b21923fbc8c592e9878a083415852e7823a01ac020809308120624442906d211210ec36e90b6910b04740358885216e4b962208092a5a70cac19282fb1811221696990ad031e06148368fdb110a401c192843f2535221696990ad087e221211ec5b70b7a08f480352d3a5a6427408e806b25c710a404952d38b764b4c8c792711fb64b860c192d0a5bf1b7485652dda40a4b6e36c90c4a5b305541c492d78a9206aa0b8c11d00d600fc0b88092a5ab119c1f952b188ee42720b8c06b007e10242148435087e427484490ad25a64ac4803823d04ba15f40b852d38fe210b47df86dd031241b2968c6dd20d94b3e1e892cd8dae4312965c7610ebe456c87481d9231607b40f78373059608041cd874d25931f2c18443bd8e861ce41de8722a58f171c034824524c905c60fa81cd012e05c4963426b84d6) (ReplayFast.packedGroup 6 0x4acc83682cf084e1b747df90c5215a011c90384250ac24224251844d07d5159e8608003216e16e494a81ef047e0cbc15683c520d903768e480091e9a4ac47d48057010a4ac47d490c1000642dc2dc875f0eca037442f8857208219442f0856725854b6e7d492b1861a4ac2968c107010503760048f4d00ae012400190b721821d7c87480dd200e47fe1279294a3930c3484e80091e9a00bc0188fef211216d4219c42125cd0c368608003216e16e40048f4d061a03fc8d9802908650c360048f4d00ba430400190b70b724724014804b0092011c8448fef1f7e164c18680091e9a01748ff8003216e430486486512082192c2c9879b24a62114974906c81bb000c85b8f0b044e078c06e85b325b641b28e4d0c100123d3402e8003216e16e48e483fca40f10c490151c980123d3402e88070ece0214219c0091e9a00bc0188fef014b42242da846707f1000e0048f4d014a41040898002845f169c21992e68007000c0529041218200247a68f0b25a2427402e91c9081208bc2078f8d21124b943b0875f22b643a420090070b9e01d49038fef2576167c8fd90c4a5cb00247a68f8d005602028e4d0c125a24274052904123924b1c80351c9a5ca422486092d1213a16fc0048f4d00063c2c03a920723923fba903c051240d4bae0279202a5cf012c44852e5a1824b4484e85bf00123d3401891b2a5a311dc001520f88460fda200c5c1241d091e0a680268007000c7d440df8b52001617081e4800700247a680a52082042486084011f1a00140148003005e00c47f790890b52037c3af80010812224206fc0091e9a0424123805701bd109e1688426a48b16942f24005814a4104860824700123d34084805722ce1d7c3b88004880300247a680a520820424860824700ae00ac04a840122cf00240408f4c90c716841f544398b8200ac0808862884f167c0ec40a588720c3c0048f4d014a3e34213909d021a43042df80091e9a02947c6802b23651c0615c832283f71c0484e40a580123d340528029005e07ec7f740a58cf24b4486080091e9a029480385c122ce1d7c0428409045e42742e684770bd23ea42d4824f1fde49140f65167a182170496890e9231e07b41278fa908ee427411783fc814b19e496890c100123d348b38fa925c602143af918f24820292971c4090bd94b460048f4d00b6015c80391671f5149f609881b4a48b00247a6802f0f4e1d940428081045e491484e422f80123d34117840f00964222922c0091e9a11dc0838fa8886f169c21b85eaa433173421191faa3f300247a68029005e078c7f751bd8b4e4222431c24f0f33020c8de81ec8edf10f42f6474f801204347a6470188ee3ea2221c5cd085617aa200c0df0ebd0d5693e90c4861f102416fc6790bd90b662ed81f884b7087c1b3422f80123d34204840f248907ee113876881bb08bc11381e30d4215bc2b882d903f6095c00a81f704160c3c1b3400981ba00243cc422f85be08ba004c0dd0802037412d844300d6002401f8117012500267c680dd001241040c58fbf06aa067c7f78237041e0b3c5948bd10712069a1aacf8d1f7e067c12d832b01ba3c2c021876f0b5206140f281e3200e3f6c192838705f6069c597425b81ba42dc36c90c5240a422412d909d081a4b443a7425b86aa401c03790b72192037421f86d9218a0cac78591d709a211c4294870104b618a23a7d0b7219203742b0843f0db24314902908923f2002482088632432047c0c58fbf08ee00ec84e874f061b0c341fe5219880203723a7c64b0e9e128c84e844d07fa48641f552e187d644ec2f0444980c211221aac0dd087e062c7df90c90ac2218c0c28fdb06aa12fc28452d180ce06147ed486381ba16dc96890b70b7a16e42dd900721824274037847d030a218a968c0dd088617b433a90c8a57700d4107918aa4a700ec16781d880cb019417d81eea3f303742c98591211248148624449812a47e2131c5b303c9096e03785db24a206140fc82b907520c8a06ec26308520024820826301ba42dc3a7844904b6124c61540dd84c603747f785a9085e17342f5444984c603747f7825b0812112485b85a90b9a15a624985e8889303747f7840904b642b420b925282cf059c09d426384c6112484e80dd1fde096c85685690816494e844848722b915a606e8fef0ad2010c2d481e5070e112412d80092082494c7d4811704720d7486b92bb20da4b361dc8c12a5773e342b483870892427406e8fef215a0b840c18fbf034e3f6c273819f09862e7a929cf0b01ba3fbc3b790070ad2010c2d481e5070e112412d80092082090c092911917d11dbe021806f240d1da62d481e28ad303747f78043215a078c2d485b3259a42da224c09104b5098e85b80dd1fde42b436b90c50dba0f4483640dd84b6047c06e41d3a2b6047642a85e081bb037412d80ff001241047d481711fb604947c68035041e074c84e8263216e1d3c42287930f2e43a43df926d0526401c1dc811c84c710d424392ac83a73ea412d81251f1a02540049041041e00d40e9823701ba10d40b88fdb01fe42b413190b7255a1134058876f0f364b440ea426388222f5208ed14720d9036e04a820f006a017c0e2812f033e02bc3b4876f0e8a1e6c2b4918a800f017c3b8877f000e036a06ec11d1fb6422401e85a104b603fc0049041023e04947d48f8d00be))) (q (q (ReplayFast.packedGroup 6 0x15c06f8081010a0424187904081bf1d7c87487612292000480380091e9a096c7f780030b9200b47d4805703ee4104084922701be15942e390c5213a169490c91fb0886422420492dd215907de001866325c6000c331875f231e1d848a48001200e07dc19ad1c5213907de0fb90ad085617b20fbc0091e9a00b40fb858d0b4e0cd212dc0030b52096c95c9040896300240838f4c84b73ea40009007048600247a681090b5200b402b80810ec21d7c8748771244e15ac2e3909d088642b4925825a866b4b74844425b8ef200247a6802d0002401c0e38fa900ae1d2404a8f8d0092079416282e3029212c486240df8b3e0b54040879503b1037602680de8003000485b825b01ba42242d381f681bb000485b825b00123d347d480dd2082042402b80030062197c862859d066a41b418b8fef01021d848a4915b03b20b547df818d215a1064905433580123d34018800322ce1d848ad84270669197e00090b704b64af400144338d060b0a211c5e504d300247a6805704d10cd67f783178b524672134c4230812471a132d19d0b4a4312000c0091e9a3ea406e90410212000c2ea8f0b0bf200043b0875f0ec645243ea874f03f248ac11f826904ca0bdc32f84332112164c1f680071fb61df418b906d06ce0ee419a82c50d2a432438190c486ab0d549298fee8867197c00185d503f208fc2fc80091e9a0424000876122b63c2c3ee8fef0b2a07642318f8d086616c486286d905aa1b5c8368fbf031a42b2219c04b0bf2000c2ea84331122427421885bb215a1b74400906d0efa3f6a3eec5b500a245aa32fc0030baa00247a68f0b005200bc0188fef211216d48fc865f03c91d3e2fc80091e9a03748208fa9021200043af918f00ae01f493b909c8cbf07e43ee922a86ab16342da85b306aa42222fcc0091e9a1054268c4d1213915c641584c88acf00b48d944d188ea000a231c595257510e62da805107f10c6e1d090d684b73ea406e90410006096c85b865f2191096e0048f4d0212000c2ea92a700123d3402b807d213a10542dd91ae83f717e410541f7a33a000a06ec00304be17547d480dd216e487c331807d03ee427412d81fb0ec2456c8ce80030cc600247a6858d0ae216a42d286491fde43141d6802f23160764168871f041a41b41e282a884b700247a68409081e46f42f440dd80063ea40048f4d01ba07ec12bc415044b11d484e41fb80123d3402b82251f1a07ec7f7802f25a107ee0048f4d044e01240f185b52502422206ec0091e9a3ea402b80dc83c316042b886a281bb00247a6875f231e000c12f85d503f201f484e841524ed000e0048f4d2182000c85b80dd1f1a118c2688fdb03c23fbc16d90410636096c80381fb1f52089412b875f20da463c8a392d483f707ec90391f683f700247a6805700ba07ea18dc46301ba3e340048f4d05cf215c3b292b285b716542dc865103a64aea12dc0091e9a430402d846301ba3e3421c8fa9000642dc0f08fef0b2a048401585b90bc2192c86491f70ec21d7c8ad90e9108a0764106856684af000c85b84d11fb6118c06e8f8d218200247a682250ebe463c920909d0dba176c3a990ac844b00ac02b927883c313447ed846300123d3406e8f8d0056430400190b71e164b0c3b0876322921f5493d864b0ca241043a790890b260fb4972900700f2096c0268fbf096643142d982db03c21a8c112857b0d06095c0fc42db9e160b140ed82e305ce0b6c836825703ea0aa417b923c84b74ac486285b32562431400190b7218249ec328904125ca401c2688fdb00f23c2c0f282e705b6095c0fa81e30636096a972d0c12586118c06e8f8d00123d3402d8439240e3ea2958c003216e1d3c844859308c600247a680dd1f1a00ac961876122920fb495890ad09661b647df92db831a41b23a7d2b1215a16d43a7527ba56242b4961876510ae49ea958d2b125854b56920909ca587118c06e8f8d00123d34959c10d000147de23180091e9a03748fb8f8ca5634acc9589088a5671d848a4846300123d3406e8f8d0056000c85b859325ba482c7df90c505d301341748262a563000c85b85b500a21b7436b906d218a0b8c0f2527b88c6430400190b70b721784949858d21121d3e218874ea40f1d7c8c784632182000c85b85b908ee471e1fe909c89a300247a6805908c6430400190b70b72134484e91c708c600247a680dd1f1a01648fbc02b0109216642c808289a300247a680dd1f1a04340048f4d00b2118c06e8f8d0056020c3af877108ee49ec7d44463800642dc2688fdb23ee3fbc2ca8462a3ef00247a68409000642dc20d9089239316d43a7c05107ed134606e8f8d000642dc0048f4d082a427420e90ad0e9e43043a985db08ee401c7d4805b049e02548fb91fe88c703747c680091e9a1d3c0158059010200247a68003216e106c844841d215a105484e840901ba3e340158f0b0ec21d7c8ad90e903b24724903846308e21342231c46307e245d42d88fbf05aa43128e4c003216e430403e80772391481e0048f4d000642dc20a909d081243048eb84772393401c8ff8fa889a3134429440dd800642dc0048f4d01ba102420d9089061b012c96a40dd80123d3406e805725b5037600190b701ba3fbc2ca91c9061a427486085b900123d3404287610eca45248ad8857108a07642f0820d0c96194482090c9024e) (ReplayFast.packedGroup 6 0x137c8eb8320a35f46bc44352af874e1ca41e552a78896028293dc155034d49e62d781e285330e8c14c40098b56002431152678e6a452a909c57b2425498e29d86faa4bb1a14255525384f621fa925c87521e148f634990cea45301e40fa52258596069290fc4590a26156290cc383027a069a907c62d0e25481e29684fb0ab1480e2d985af0e1947e6060914085370e8c14d83cc85330a6486b51f7840209ec10d51f38c1614ec37e51c78722452a8d9c53b0a1d117e309845f0ec50d2e1b691b30fca0eec1a5834904360b5c3e287aea3671eb43e191b2a38313c434886e0a37b129427884cca367086c1a782d6a35f208c25c40e78896039a8cfc3991fb7154c7ed516787321c52433c3a1258903be077826c8ee31de432a85130ee2219a8a3c559227f206c43c51318c5a44d2893c195007e1e02877c55108d54386150925c911f129427886af0972223c38a47db871e1f6a05ec15d244902d605e80b4a19318b438b40b5816a009a073c0e7014143162d683f6a1831f2485bc6b31071209e88986f88eb71d6c4134f8d8d2e3e32856c3bb21f21bea1a8c35108a5091e2a28246a13b1c9c2b14247a1a606ac02380b7048d42260c685629f1b0ddc7c647db8a861f6a836c84d0ffd410635887150cbe1b7a7dfc38d1f7d401e31e826e9fdf1e3c413487b8fda21ea3edc7310fb53f6e35787149f7f151418b4fa991021fba7c6c2d70f8a3d3644386f89e1744dc2a5822d229515961c082950ac93c2605f91369e0f1a5437048918a06158a442c075004d21fe316877890031a443498d1a8fbb090418347db8c2e452a3eac88b0f2b206c2ac477f88d61a44449888323251df629b87ee8ef3449c38b4771902a11622b5c6e90d720ad42b5442f875e10ba3b1d1810d451d3e89882d68e93224c44187ee8e330e9c39783cc8e0714dc34886f88d071a4487846638dc2197e3aa88948bf31f6c44c459f904612d22b5c7df0e31159e14c856587460f32268c545254912c635c871488d70e74358871488c30ad43eb444386e614d4056843982860692217c0eb036d10ae892871488471d54443442190321e2a1aac82f11310d463f0888a866b222440c8458862f02fc0d6430f809e4a3a135c19f1f6109a62d5869f0b02187a132c545227d096e2a281ac84af0e8419d83ca849b16a4112c04303c5075621791c082bf01cc870414b8b8e07b2080c1330585029603a826a800709543dc83508003000c23c8000810319842f4402d8062498c905402b89664aba004c5810d4500060048f4d00564224018802d1f52015c18780830ebe463c0009007000611d419a402d800600247a6802b2112103c112402b805a000480380091e9a3ea402b8f071e1200ac7c68081215a48a485b80a51fde00bc08084b10106102423391748203165401785bd00ae1d843af915b21d221140ec887f252a07bc15a83730492093406fc7d70f56086a052c02b1f1a119c21c408180563e34040822f216d02060158f8d005a013c36e86d720da43142d8926707f211ac2309180805700b40278081216e029490190c500561b5c856402b810242dc016804f014a480c86280091e9a3ea4080802b00ae000c1fb85b51fde037c3b082570105037e0048f4d0056456c21392da814b000480380091e9a020485b85bd1f521024080802b08421342040cfa900123d34080802b005a00048038057245242b4040909d0b8e104c05291b104d1029601685a7233d020601685a7009e483a016c001200e000c2158fa900123d3402b8001200e3efc01680df20da029407f80810ebe43a43b08779244e41040af90b703aa4224001866300123d3401681271f1a067c13284b305a6052a0eacfbf0002401c0048f4d005a3ea4052805701fe02043af90e9244e41040af90b70006198c2d380030b921d7c8c7842282bf000480380df20da00247a68fa900ae3efc01680a501fe02043af90e9244e41043b0915b21de3fbc0af908900123d34016805701fe02043b0876b024e3e340cf8095015e0834221415f8002401c0048f4d01be41b47df802d1f52015c05280ff0102057c2b28fda82bf1d7c3bf815e814b00247a68fa9020e3efc12d81d500123d3406f906d0002401c01681c71f52015c040875f014a3e3404a83551fde110c84483d50e8a04bc7ed80030ace0c5c85b456780123d3401685bd0acb106c2b284d1a3664272221c5b500a2078a1aac76122b600247a6802d00060b3c87781d9216e16842e491f3211102963b0915b00123d3401680a51fde0b3c87781d9216e16841179088814b0124052876122b645240048f4d005a110c2c685a906aa106c85b44438092078a0eac4d11f7e00247a680df20da00b47d48057041a0e042219041096202043b0915b03aa159c7f7428b84860a2a2b3c2271109075616781d48acb000c2e9875325bd134622190411f7e096c0048f4d005a3ea42b2875f21d20abc11f84d08acb00247a68057020e459a268c001200e00247a68fa900ae000c21581ec88873efc0048f4d0002401c0168fa900ae000c08480810ebe43a4913842b8b8e089212dc0030cd21984820825b216d037e06f8fbe861f12c47d440df80123d347d4810701be42dc00090070b7a00247a685f90ace134212dc001200e00247a6802d1f52015c084926124d907de33091f281bf00247a6802d1f52)) (q (ReplayFast.packedGroup 6 0x6dc3db93ec84931f243c2414587360bf41248144a7f70ae40b593fb27014f7e0da93df036d4fee19185d903f201d40d853f98ba2484c36053f7807e08ca9fac3a707954fce1d283c6a7e3154c86450fd875e43f28a9c3af22a54fbe0ae81b483fb0ecc0fe50f581ae4e0c0da81b70c561a9c0ae80d921e94fb606c8254a7d70dc437c53e98a2a1c529f3c6b118e5454e31e9152a7cb0dbc1b68b50a7c703e40db520f8d62483a183c3070e254f860b68194a7bf059407c53dd8bfe086a9edd10d22ed4f661d693d78c761c82128c0d904a145e630a9178a7ab01ac0398192a7a7061c0da52858a3a148c237425382da4e32103c6f1040e0d9a0a4c14904a549ce0b492849edb01ac04940f981f23db23c0c1990f020652183c34f04960c1a07bc0f724e54f460ed815705e11f4e3e9888ca79f0cc45c453cd8d3a0bb242dc69d05dd183642d860ca7970cc460553c98b661a7294bc4b3252d4f1e9be8dc683fb07f49e2c075036d4f0e13e828919e54f060a78026a65b0f84996468b857a1a2a9dfc60519194ef629d853f17514eee35991c0a76b09bc9da8270a76706ac9d981aca77309f41418c588ed301243b453af872e4eba9dbc88326f94ed603a922aa767011c06853b1835a06ac02391dea75f0e5465e53ad857a0d9a9d5c5730ade1b129d4c27d17d94e9e03781f4a74b057418453a38fca4e76441939ca7430274105539f85120a0c64e539d86e21c0c6f1539b87661c8a9ccc28918914e5e18a81b4a72b03640db539387560d9a401c0491005437630190dd24c7180c93146398c0a410a31bc6370c72162a929c39f24a541061ce9040a6ef4e449c95375881a4dda90ac5c724294d863389360a6a316f49a8537380b6021299ac413266946c620991b08eff15443bf53118b624c42864c39f2191441e2a79106a69309f49a4535780ba4d5a785c38f1e1547fe02d91fea5bb00ec96e522780c2489a258c39d09614abe038937490c700f4431471b8ba21c6a0a5c069029548c61c292aea3e71064918402b807600aa87dc37b23e50c5e1c68316a13b150c84e485180ce2142857c37121f5418e2f8863285bb42bc36586d30da2418a099c2dd02654c262d89372a4cf0e1493352ad8a964c2221dc43b2559475e03e91d6a727035c9c1870b0ba21b129c8c3a526294e3e0d6932501a112c62a984b0a6230fc42a49310a71b0ebc07e81b8848f0e341234e2b817e49ea180ce2b0a51052686d87170e26145418087d6806702540198148a71709fc8cb53898e661f1a9c3c0ed036d441e2769106a70b0e64316827f0ef14e0e1d9871ea70305ac1d5831ea6ff18ec06b488584de09c404b8884a6fb0dc4381537b8a9206b29bcc61d22f14dde01885930b7602143b0875f2292463c1f684f1267904ce0998432a52b016c94a537588524a829b9c04f07f14856938921500c948d62d59234a6e31bfc9b7c5610e714db61628628a36b46d40f6511d8b26105c88e513d8b4244f2061c0c30c3d49960349264a27b00f489e536b807a16848c553698c32033a89ec3eb227a462a932c5c724c94d9e2d6804b08da0fe29b2c44d26c7164c1f5471b8be61c6c32d8648a6b301249ac53618dfe4d7e1e2873aa6bb12042f6427388ee09ca9adc5ad07e14d662d7823103c548ce2e59232a34716a48d1534b8b624d2a9abc40f07f94d5633c876ea54304949505353809e056a9a8c58f0bc14cde29f837d0df50b6603e82d88fd31ec43f4428f848a0a3c200520185f62f920a4d201029110d62d68045086a4cda9a7c04103292bfe57f8a7f015a2aba9a6ca73153202b4546526180b64984200534b88620fc29a3d34726922ab413d8af8a69309dc13f8ab6a68f2a9c565828515814d162e785e6a36301748d89220a687235427688cea67316b499c5341815a2a9a99fc06922394cf602e83fea37f17cc8df533b8256229299cc46507e14cde23283f4a66b017404253338cda1792998c66d0edd041617e8bf481b7044406d40b1812a0414058485980ba194c2c784150b76216242ec85d0ff20faa3ded15b0f794cbe26a8322a50f0734943532d87be11fa8afc24522bd074e0e98844a6570f8c1ef84e2a6531f343f35327839e07341365325a26e011c977532382e605dc0135321841209c298fc6130c1e162a98ec6990d36162a0bcc3ab02f206d298dc54f0aa2368298cc57b0ade1a8a8ecd1370a960e440d5804707f24764309870ca62f05b40d9531582da06d2989c391035644dc023814d13ba27846c480b9004d05d61d5817503614c462d892eb07ee031c0d7530f8a461392986c3a507661d02985c907037a22fa043c65d010d4c261c88708866b14ec19a91f2a38f152c8e353078fca0eea977c54b25dd4c161b68277260945462d591510c414bce2a592f2a4f70e2493d450f8a5e1f5428753058402086a981c48f0e754c06314904aa5ff1c5432f8f0786663c1a97ec6af23794bee21191c0a5f320ac4418682a5ef151487b52f5912a1c52979c15525dd4bc60609136a5df0e440d552ed872244dc2349178a5d303040d452e5874e1cbc95e52678a86499a971c0a3034d4b7e29887eea203080413c9100a5b712a409d52d5832a4b460208092a58b0e148a552c38a8a0e0c0d583a70e5e42241e552bd86fe0cf41e552bb80ea07d295cc27b0402181c056821aa563) (ReplayFast.packedGroup 6 0x10e40dd820701fe1c2c15793f88873081c60d422386ea088a12ad2ef029a523c8f642238a7210e2103c267070a095c31c85650ea24de462486eb074a4e4478583cb079a0cac10385ff04460d9c159825528ba06d40ae83090f9a2254a3b8bec84ab32f45c494311ac1081e1c283a5079a09d41e5832b04ae4e4436192bd1e1615943758707263206d40db815d02fe059406c843306ce081c0ff864904aa32b4682862d28ba433212ac7511f820ad4a2e83090f9e1ee412a8bec9f8332f45c48d670c5a050c7e051238d62302a7d4c2ab059918e68a78267070a0e941e6856b81fe0aaa133cc4b229e448c133856b065603fc89981bb07320dc414483bb0fc61f9486d888324c63ea431c80cb278d18e61b8832b07320eec3f2888324c61f8c15691310c723232898c70b25b24fa45f64fa9a82a1c4c38594408a2b14547d4456b9b460e6489883af262a15ac9ce8892a2630dc41cc832b27864e8c1dd42679896453c1338c4922461c2c89981bb05120dc407f82af28924f3c0659130a267448c60d41a98a92054c0d44267a29e099a163d0e70961099e891939f189203fc8f082ad03760dc4a24870b058e099c821862522664b64823862d28f1099e30293bf04ce4b6463242c796a22e241638b66a74b0dc4196877d247b43e48cb512398963124a4d94950aca0e041d283cd04ea0cec3a8912301960cf49c88629247a32b49f68d26a47b1b0c1bb949928ba48f232fd41b0cbe1b8a891c3a506560cf49c88bff17da1d44891945d056a51dc44a87cd2749448e5c491231add526ea4a8381283144c65f691311869526665e91311ac1525662483a5257a1c2c6258bdb283a0deca4a8d05058e453c65654958c0a507407f914f05565254821434f84020d3a891d12327e10b1e31686e90c0a08040a488650ca9038e0cd82c701c60692785cf0b0599525e1d281b485af0dac16b5495a2a244cc82590470d2618b467a549382ba20e2a48c605215d06a606381a8a91f4c9407b525f838e497c0f55479995a0cb465e547586e244d2a39d4731a794fa631690470d4a44cc82194750c0a4fa463254758dd235dc64f820102914fa6302877d19290c1e86d86e927d20c1aa27c3710df54c8689b9325271e477c990451586ee0c1686d94750a2a11aa120c2410609507e07c941f004d46862eb91a08e9b08041b9874c859b0e0c95f42198f5a1d341668218a26744cc2f99478a3c331ec6d28da31b4e332c15691e09baf4efc6eb8c9f0c0e37e29dfd44f0c064efaa27d44f1939523688d85491076111c88893e2a6f30e3c9bc548b871e0d9aa44c4790e411f763ee87d6a90f11e490454858b5e187a370c6b309e21b82230c39b08c1520e34a8de4a9031a44698547f8c2e518c38342c9a8fe0b24689547f86660cbc6a75327a62a1b0a07ec3af01fa4c9aa3ec7390ac951d615a9474a7f351045e38b671786505414093f8a8f700fc06754798ade1922a3bc39f0e2a1c4c2a9862d1bd951d637486b1060d4fe682393f9209951ce1968d74a8e3050c34a82d6a8df17342c5546d8e4a4dfa783c4f11e0d0b261988d0481c70b3c16480e3042d0b1e1b982c68f1719fc98c86c08ea3509465e839d19ed15ae7ed8dec85970b2c10b426798e60cb463d426184c20ab204ec26701390d3e1cd862d0aa615aa163c7850f161f5c3d8834f058e085a0a0c39d0d72476c258413f827e05043a8475d8eba2202a35c5af00860792a34d11528cf44947ed4f8d8a7e050c7c654658b4a1a7aa31c239046a098e0248262a8c3007c00880cea8bf012402382eaa81f5174a078d78a8bb1ac43598df0a8b71ac433154598b2a0762a2bc5f508fd515600a800b01a1514e01080130199514601f929ea89f182c6ea42f5841202e417a544d88d2189231cc6250c7237529cfd39f18f60a1c6d1544b8b0215e436254498e7e4062a23c1cf039a09baa22c37b050e181487991e90ded08768f4821c8c8b16bc31046418c8219142c541fb83f601e413653ad8dde4eb2a21c04700920bc2a20cb890d622f1aa0ecbdb050e31220fdd41d04e1027604e81faa7b7152c8e393db0be6035aa1fc67f0bde1a72a1ec35509914f8e88693e2a87702ac30394398a6a1dc237ec6910df9287e8868549143d50de17585b305dd50d61c4815905e201240d351e18c5a50d48f09046a86b181431690432266411a37ec37b043647a437e539385724e4a9dcd3b9286a332a28cc37b0e051166051914081bf086c06f87b30a321f8422c54338a8e50caa1ac27d04f231eaa19c6150e1950c629e80a90ee105261cf87b702910c1e1cd90db0f920c1c3eb53d7874e4f5aa17c3a70e5a4af2a16c39f04ab18b412a542b8d8a4e6aa14c5df0cb14e561d29394a84f175c360542587360e7c6bc54238bb21b02a10c3a521ad4f5e39693d6a74b4e940da477185020e7c3168770a7334e6460d541f82d206ca116c54b226e08b4386541d8c8a48ac13653db8dd64e0c06b85d127b54ea69d48c1aa8370e6c9075419874a0f2a2eac5d50c91505e39983cea82b2f0c3168b66a82702dc050541181f206caa07c6af1add4da69b48232a4d349a40da540d870e056406281a6a8172204a04d0db0961051617c8144a80f224c25854058b961b02a01c4410bd950062ef8656a7ff12ac29453fd873e3f6a9f6c62d0c0644d432a834510ca)))) (q (q (q (ReplayFast.packedGroup 6 0x21e619683ba905f20bc43c549d8666286a3efc6e904021f7c86451af8efa1a5c8d75451a93a106c20a901a845b0e3c11653718cde4dc29bac05d26e94cd601793348247048ca285447870650629dec53127794b2e01c92ca910b511c44253138a964c4a447c553111d4b4e0ae92d2a56301ec95852ff87324bfaa55c5750bd552a61ce8cb4a943135ca5054a787320e5c1ca8cc0a94b0bb497582eaa9470dec37c5431925628142768a00925713cc27c8a3082cf124ca18414f829e059a48bc9170d2224aaa50c07b080d527e2ed858aa93b407c207902aa937517479dcf331e763d0a78fcf251e3e103479054998ade101aa4ac38b0e19007600e800f01a151d60e59474a91f152c386470180ea1c028e5c37f2395520e4a0893904fa229aa40c3e30b0e15f436084e0a8f313fc617547787c6161c2be86c109d15176a2e907d081e4232a3ac1cf046951cea2e8f331e77103479d545d882a106c83a54498a5e14b46c454438b5e189aa20d44323bd1e0e2d8919a82cf12a40b341618f060582a1cd439168e09f45a05439850609e45ae543194ba19eca10855528621cf2380d2bb01c21c02a1bc52f0a5a2c22a18d2f322c950768ae83f122ea16c417854158a9644dc04b938ea41b16ac9068626a7ff16942d482eca7f32aec567827715f94fb6299852f0a5a2e929f4c6b1170d4f6e4998283127d4f0638586c282b30e240ac804b034d0af6299852d15050aee15d8363057a4ffa60fc3b3036a0ecc9cd93150e164f0460f53cda79a22bc13b88a8a79b0a0c13e8962a78f13fc6c04b8f8aee161431342258b5e08920b3c2bb02cd2bc6298852f161d29fe53f8af1037a2e3a53fc1c1037e29fa9e1d39b0766137c0da53c18b1215fc36253bf8a6214cc2968bb694bb21ac52e53bb808e4f029d1c04127814e7e0ab8052a73b01c40218092a733010c7b652b58dda0ae495a537b95c606f45bf51e182ae053c07c51838b621a7252eca5d0e5a45968b281bd03822cc28b2ca73037e2a52899cb13038244c627a84fb1b2915ee203857b0955442e0df81c114e5439e1b683711301433613c8cc897a72a345e94f0b8a6214bc6c84cf389f613fc5804bd397ce3c2c5e94a8d99e62a32821c57b0ade1a727eec1cb03a23f7280cc0c126f53f762c4857727993f0681b8f61042a3f72785c2791529372e298852f0a5a372a6bac51d0275148e291847e951b2a345474cf3850609f45e74c9d86da0dc455c485ba86e216a5efc54f09910cd6305837b0669297631d939b07121bb41d9911b036a1c2c52e81c124f6307c062886b07121bb41d9948d241203cc9d9852b036a057431d939b229e1a9c88d872502da49ec8688c1f2756028c10593ad06ce1a74159943506562f7c5738aed157e2aac3738371072e2a34305820101bd2f7e1ca83090f961f3444187e7193a2a341dd836d06e22f7a64ecacd26fa2b1a546c27715192976385920901e60e2437683b3291a06d48a7863b2736446c4358a5d281a307e0b693df0b0e15f43624a5d876606d40ae939b0d4e0e2437687250e5a29740b6927b21a24eac068820b275a0d9c34e82b3286a0cac6798c9d06820c243e48873183e305c9dd8c1899e7220444387c90eaa0c241cd8ccf198e4eec6644c9d982e1c0c60f4a5d996a354c5718d49220231aa52cd145220d28ce0769316943f005c005815a94370e648738fda93d7161c2ba86a2923b0eac9c3486b81da48223d7c56500062a7a343d0c9224a498a2b2c3a5270d11a615a874c859b18a4110904a84cf16cc34f42218442520c69f42218d265202103c13706cd000e00182070dda4e0c06b83b30c56174411082cd069648240da939904ce1c2c98a81650d8a1a1c234838905920cfc80c4469a2360d9c234809c86970ecc376839122364f6a110c20701fe08841a5446981f20ec6062831982a6069a133ca1f14ba2964a3a89ea826f0c6409b4221840e000c1c19419067a4e0c1c19419076606d418a920901ae1bb409b8367013a08840bf81a68007000c3d741ff923a06ec4f34003840e099c9c18381074e0f2c0da83152412036406b862b0aca0f3413a8c0b16762fb41d892bd08d2066c1cd8c4b17fe07fc373837d056a000a31cc183036911a61d386ed24864dda1d8c3a70e3e45ec2e883810dda06d49c8937722ca1a1c8c1870686970ec415742678f5e0d2c10380ff070a0e9c13383cc826f04dc21c434b86961d44103834b2706035c38583b3262a18e423485d101fe0ac49cf860521a21b1482185730c411ebe60d81bb16751d465e281bb1b4918e663d81bb16a111a66d181bb178510e634382c28697081c1d392bd087231941a58d3e8873312c10383a701fe50749c180d72722099c2e881b5079e4594349904a8697507410380d70c5631244358b3a84cf0ec41554207989a099c37586390a96471c99292ef226e17fc0a680a3040e4de405b834b229e4434a0f8995143650e4519434ba26e02dc977814d264a295c52c941e840f099c31c913725de04f48e385ff255a16ac34692f30872081c07f939f0ea2453c15680a30bfe1c2c23490470c5a31646569479069511a62f984690c451d4689b80a325de053409e868d25e64c941c886eb14ae296464e875119e609541d7948f026606c41b3820924e51d4669e836b260a1ebc3e2870b1aea51cc8854639a29e) (ReplayFast.packedGroup 6 0x114418043fd87fa0b7c8d185eca6bb30bc615862d17d1468e2d480810ed21bc41b286ef06be072c33a89470b163ad42e7826f22ba3a721feca130b52020476a803126ba01743b494e31d5608a433c91a31e0616dc2cc914f07fa0aac3ff8227229253bc71854e382262a5a9aec35f270d45761228be8942716a4509952d0cda4d72509ca130b520fec2938441049a0204701939908fd380e1b283591c05284e2d494fd142638742f685e7087a172c70a86cd1c3d284e2d494f48ed31024a918a1329d21da48ae94e32a56542c4e8552d8de21bac336861eaa57284c204876922ba548ca7494e30edf542c774476988124724a748a132a460d641af94e30ed21dbca9583cd2a171584a85552b8dd61bb477495298cea1cea3b7d4e91426548ca71952909321dbaa94ca1329d2542c4e840818b920202a93ce131dc63a8c770805b0c9e044c14747698a4e1484114876908dd542e37586ed0cea1ce2a74d50b1426548ca74550b9426548c20491c929d753ac709840d1c2153b637586ed0e714e8e33783cc9c070494094823894270d7c5098d2380d601b40dc4a1380861024049811f29d90ef637583bd1e010f968e483e4877b158433d83bc87cb1bbc3768ecf03e2542c76c41f18da61b2c75b82671dad077e3658f0e83bb1b2c70e413f8b6616bc2c983d508ee04fc02a807b00fa01c47038e0b1c2a386470e8e030b7a11d470d85f1049e0774a888e1e83bb071c33e83030ada1ea40f8413f8ade11dc2d985af0b260f541f2852706b21484203847503be010c026804903ba385470c8e1d1c06386c70281af1c0211bca5084d50b7217c42598451012a381c70f8ba51a46284c02f867d027e15b20efc56f080e11dc2d985af025a385470e84d50d96387a096c3df06ca149c1ac81cb273a4abc09480a10472009c0a781de8067071c16283d506ca149c1b18525023e04947218e2d0142018401393a3025a04ec72b8033030a12bc775546f839616a4a375525848a2f92a91c47729db0d7c0db54dd9d7a1bbc1af86eb06c64cbc18f94dd0dde1bb42eb94eca65f494499791d6aa431994774551f93aa127c461551d80b24a02a7bd4f71d861b5c75d549f8de21bbc1ef949e84631bc437586450c3e08c42268e01006e4d8aa8dc6d51dd554662b083c723b9545e37786eb2791545637786ed0bb20c7436455138dde1bb42ec86beaa231bbc376950aaa1f1b2c74c54278dde1bb4a13550d881a00aaa85c5d709aa1afaa84ced70dae3b3aa82cee5258f1b5c76e52758d963c428b6c5bd00b63a841338ead22da215c3b2928084cf1bbc3758266a2db1bac37685910dae1784752864b26de3ad2133c2e304cd018e02d80631dbe11d423b8efb1c86170420081090f4e45b43b2927480c74b1c03195051df5541e327828eaa0b11e472155038dde1bb435f86c1097e0bdc94454e9881253a2a80c6af1e3153fe33a8ee8a5134a2443e54fd8cea3882a37c6f10dde0f7ca3754fb8092089c08c91de845319cc11454f98de2149c2908ed91d960f7c8d054f78dba1b6477854f58dde1bac34e54f38ba2386aa78c6eb0dda4dbca6b54ef88a20faa114c6f10dd608a432254e188ea386a940c41b2501535602d83df0de21bbc37681cb29aa162c2d994ef29c21b2426a86ef0dda149436084e4a9df53bc37786ed1dfe3b4477e86c90062021426a87611dd645248f954ef8dde1bb4a778eff1da21b2420c84d51dd553be37786ed083a106c76c8ecf29db135436454eb882a106c76554e9a392530aa73ceeb082a38524e8cedb081e38824e2c9d10d5e2712a72c3c70e75538ea718e151dba103c76754e3a9c638442098ecaa9c7102c20c8e12a80b1bbc3769404a9933aec2088eb89d8b532476294e18db23c52a64c6d32991532e76386d31e31531ea6594c71d75537ea6f840d08223b3aa6fcedd082e3b2aa6eceff0d9e536e9e48efca9b31b7476e54d78da61b4475d54d58de21bbc0e583dd0b6a162aa67c6f106ca0d7c37694cf1d163adc2de926b25263b0432585d322b21922a67c3df0de2149c37785210396533c8d0858b0ba653543698ed8a9ab49aca69c6d31e215346781926b1da5533e2d785b3299e16f436c8e98a99f440c36c8f04a99b16ec2de8e8ea9971b743688ec4a9931b2c76154c78da63bcaa62c4351dd949069208e3f1c7a4cfc7225241a31e43a49368e9724823a3aa61cedf1da2103c70b54c18b26164476b50eb8b8e489c875936a8deb0e1437a4f779efa10347bb4b0d8422462a3dec7bd081a10447b947bd9ee2105c7bc4293a3161ef414946a18d422c8c3058b0c8d43181c3028b0e85c30b8435051b58b7a46d2a5fc38105420f3284ac0310b320fb27a3c43f2541098e17182628f3f1e7c7a38f408f47489c058876d0f45420e81d90330816409a7a3d07b083242523cfc79f1e8e103c841479f8816104c79c428d80d20914200879f051952f649e893f065a24eaa5dc05b01051da61138768a38720b4267487d8b8e470a42ec451006e217443e54b9a0be102c82a500fa02a12b480754b7a8320f3c1c082aa943f287c96854b59eda11fa9f5c3850e0d1bd639a8708889f21d49f5434789f61a4429d86e7094a153c903883d107e208444184b50df21bd41a3844f106552ce1c08866a9630ebc90481b502ca03daa57c285077552b61c2873322f1)) (q (ReplayFast.packedGroup 6 0x1427583e907f61da42928ed12a2e3bf42568c25088a1674177817d09c639a42618c3685df3af477e835906c6395c17782d317f91676256859d09d60fec3b486eb0a4a062472b92dd0fee1dec0c184e31cd2130c92d86931bc1170e08f81b6845708ac00283fd8dba3b0a115c6d7000b00142e1822b07fa1b6475d43fd8456170c00283fd000a15841ac835f0dd61bb439c91dd0cf60f1a1fec6d91d8d08ae1fe83e91dfe3bac377835f0dda08ac2b786bf09b206d241ac66904bd08ae1fe83e91dfe00147758ed10b861da437886ef039620d411585d92a26162c42cc505128d08ae75e87691d2608ac0c58e16845701a4018822b21d2213c0c08e68906b3af4768868d06b20d8c17792551cad170e1f486ef0dd6170ca6d47bb8cf6178a2e1c6ed0b86164c2c794c11d9e3b4c9b88eda8b870d7c2e18853231e20d4a8b8ed70f7638dc70e47bb8b764d5a35bc5270a4214941148a6c8b8720d42dd86ef0dd64f243b487ba800b0ff41f487690d6e099c0028efd1e2a16eca6085c310a61eee2f0864b0bc63c5a2e1c7fb1d3201a42dd86ed21d2463c1ff84bf0d860bdc91740058d6e0ff41f480051dfe3b643a38e1f00623c642f1867b0cde3ac42e180008e8f0d7c71b40058d6e0fa43b487bb000a1d1c0c68e568e8f1d1c76840058ff6192c3b485bb000a3a340c692971c991fee37786ed0bb20c4c360400584ce53043b487fb0cf6199442c8e61267e540c76a856f2a1a001472d4e619d4254340c68e4e90b30d7c37687f1231e21f4428c4bf272e1b0a3fdc2670ed21bb40c687fb10fa12fc36182f710a248ba3ddc6b707d21da437786ed031a1eec2dd8e650d7e1b0425f84d9062621647468e4d1cc200ac033929c9ccb1adc2f185d91d3a1adc3b483e9031a1eec42cc6b704ce178c034876924ee1fee3fd87fe90a31e843fdd14920d91eee7688e570e8f00ac3f8918f0e8e17648e28e928e8f1bbc37686bf0d8212fc189887d1d251ade1fe83fb0ed21bbc37685251d9e3bcc1338ef10d6e3954002856f0d7e475436046b787f61bbc29286ed22fe3a443dd802a8b2f200461643fd87d20fec35b8e6507fa3bac2cb844487fb399435b83e904ce10fc1fe81dd1c2d0ff635b818d07f9170e089885887fb0ff435b87fb04ce0fa43b485c31dfa395c01587f1231e21440c38e688b8701742e187690b261d1c9954e658d6e4884732532b8c961da42f05221830e468e1af81b49ccb1a9c1fd87690a4a13847328e67231b131c6134e659d9e0ff432583e91dd61adc3b483fb0d4e149427085c30dda4a4c6178c2710a61ae4874922f180a0c447484a6d9dda200c8d146b787d21adca6b8eea906b545c77846b787d229b41fe86b70cca3c0235bca6d07d20ff43fd9221030a385c73287691df63a9c780866f1df216648c685f12442170c1eb848b128620d499e932b0ffe301435b884c906b170c1eb86b5106a20149ab532b82de309a910cebd0d4e0fec1af83630a4a39a42748323233b131c17f8c08a31b1bb4617849f087e2a940898e169ccb19ec7804e37830a06d2536c7fb07fa192c2e187692526214c8c788510da639940c293571c1d1fee1f481f11da10ff63fd83fd14d930fe36585e31c6d29b61af81b729da158423c8eee949b0c848c6459787a2165a2eace930d4e0d7c1b18ebd06420bf4606425f8de21bb412f85d48ff70fa478086a70ece099ca6543fd87fa15bc5368c3f149a1fea836cf171db6543472f4005809a001271bc2671de130fe36594f51de129b61f48a6d1dd50ff61f483fd0ff62934536c5e31e0129361338a138d4e53c4a6547fb87d21fea4a7c5e31e191fee2f187679e021b2c78b45e38dd61bb49b743fd8d4e0fa41fd85251dd613841fe85b30b2f1b2c77843fd8de21bbc37681cb0b16165c77682291d4a19441fe45978c9a0ff653686af14990fa61fe848d07fa10f450985a90ed2165ca7a83e91d9e3bc42f18e5501ba1b3c75d45e38b86017437684b300561fc48c783ff0d5e30fa1f4c5970d9a284c2cb83fd087a1a9c2d494f50daa48843ff91490ed23b5c76183e901ba12bc72e43e9806242541f4906d089a54b22cbc59707fa10f450985a90ed2072ca7a919d0062178c4a78eb100023bcc78a93590cda47cc71b93450ff6043c74d87672975253e37886ef0b96162c2f3866d1dda253c782519d87f61bbc37685251db2172c8bf95031d19178e1fe843d0a4a16a4a7a859707f61da437883650dde0d641af86ed0396178c2e586c10d7e45fc2c585e72656198433a831504de0f248ce894f2a063a628ced4831d49253e256894e8bc717fc1fe843d0b5253d45098eb11de63c54256919d0b92178c32794e8a33b179c33a8f188bc7178c61d459787fa10f42d482290cf2179c2e594f50b2e41b67828eed0d9a00022cbc3fd087a16a4a7a8a13045219e48ce85e70b9653a42db934507ae17c4a7e8ed71d9e3a3476c8597038e488433e906ca9fb17c42d486790bce172c2db934507ae1bac376859929fa3bc47798ef71d2219f439d81c7109a0f143d091cd1d7553f62d486790bce172c2db93452a5e3c5474c94fd244203744038ec30f524732a97d1f30fe254ae8c79356a9fb01fc37586ed1e2e1cec1e28198a9d31da476a8eef1e063c44018859924421ffc8a4920b25ba3c3c1748e5a9cb339641748f04a347) (ReplayFast.packedGroup 6 0x30aa0f1cee32a42178c77441df806200cc00287690de21bb432586531dd23a8c41a8e8f299a077c75c86d31dce1744324823f0f49077e00282670bc6541208ec08300661da408e826708ea3c3c0ef864b1e26178c36b8eee83bf1bac0ef8e9726a21b5c42a8eef22921094177909483bf49441899274825b016c8da411d810604b423a84250bba1da41af83631d8204743a9932f063e39b474b8c0505fe5352096c08308ea3bbc36e8ec0823b175ca6940838066163c3b485f10c9a16e4041812d03be078c7508e0d07aa00c408e85e12292215c3b2951d1cc607bc75286d7085a4dcc1148eac83df1bb421284d7185e250c26f8c27109a1ad475841e38106078c0ef812d0b7200cc326858f0ed21bac0f7811d229207c411284eb084a30b4615867b07ca00c411593630c162f541138e3a844b00cc2c780050ed2072c11285e110a6215c874876504623b5c2d9949f29f2473474642318b1e1da4018822b26c608c477885b30d6d08c63b4803126c6113421693732502015c1148e3329f6391a114c1cb0b660ba411442259d6e3aec761842d05d239420f8c0330106078c09681ef023a45240f886d91d6e47cc75d41f18106078c36c87bb1d8d04762dc864d0b1e1da408e41ef9c1e1b64a8b8e1c83c7077c09685b9006619342f8858f0ed2078c42a8853229243a442f822504ce08c40f78e111c3a08ac0158e0103e23812118d24705b107be13391490066163c3b481ef23fe3a3474c822b0056388c72681f1844e0b820f7c0330b7217c411881c700b607bc17b91490066163c3b481f104ce509c76c8f1507aa4254347884c844b1da47068a6d22da3a220f1c0330ed2078c53693511d11078e13380330ed207c411286d703c654443fd93511d21089678a93510ff63a620f8c2670bba1d9c368867b187d078e77987bb1e31077e0968033000a3b2c7518e13006216e4326858f0ed24a4c42a885722921d9411593631c521134a7d8e3f00ae4a02096c00501623a8c0948109087e3b7409686dd1d7104b600283d10dae3b92084c0430c56149ca5a40b186be077a041c0330bfe02c4041804300e210a49ce811f1c0604b4a4c81e2810702c413a85b9006619342c7876906ca0d7c0418e110bc2214c87481090fee3a32084c2452529020e01987690b1e2174058926b10a6217c0418109047e091416c8e22821316e4019864d20c5020e3b4926b10a6217c05885b9006619342f880830c6608fc12282d91c15020e3b480330c9a49ac018862b0162215c3b28083044a0424429885f0b7217c40f8423188ee38f2114d49f1c9907c613a836506be18cc23b9159048a07c2112caa109162a5a041c27506ca0d7c07f811b2976020c138805703e30b6471e40b1806618ac2c780050ed23b2c42e8e2924d62154429885722921d940588e13006208940f880ff0236020c02b8e3e844b1da41318ee50dae00ac76e818d1ca507c613a835906be3ae41e383b902262a52058c0051d9600cc2c78769016207c47a38edd044a10b41748e52844b3b7475c8ecb04ea0d641af8ee5078e12b41dc8c1683e301ac037924081630014765876907a23b9401581891ca500ce00280331d9602c4770413f8d963b92058d3591c5200dc09f8edf04523a8c0588ee30ed249ac42a914926c611341f4866f1dd102c60f88e13044a08349ac8e29006e04fc76f82291d461da437586ed0cba0fa422693630fea1db40588e3f023e4e6424a87391dd107c69ac8e29006e04fc76f82291d4616bc3b486ef021e07c49358ee30cba0fa4118844d1d1e4d8c8dc94ba846346fc240894683e34d64714876905cd04fe1148ea326b238a42d787690de21baca96866d089a191410694031c2604fc747848122dd04fe087805b29761d843af876b21d202c42008e3f08f23b8a019c7690de21bbc0e583df28de04fc7688ef926b216bc1148e2d293e162c75380371d2616dc2e98efb048a07c470b804300e210a49ce803303c907c6087805b0f3104fe23a813f045207c411487bb1e1907c677686d72a2e3c120efc4290b864e7209fc1f103be04fc754877b227608c209fc7690de21bac09f8f0326b21914112859d1c62386c24b849b021e2a5a09fc76924d6215442b91490eca08c409f8031006e38649578e2e827f08c43b48a1303c615bc2d98f0524163bb42128753027e54747354a138ed2010c0248e19256638ba118c76924f21674014936483e300140e58ed30b5e07c4a7c41df87be1da437885270a42072c118877b29a249ac2d7949f2342533c788826703bd1dee1ef87690de2149c29081cb1d563aa42dc85af252646843258eb114263ad43688c3e84631da442a914904623aa49ac8e25006e4d8c22683e90cde3ad2118c85321d2072c1188f030b5e527c74b926d08ee3912118c8552292164c3b486510ef630ac2128429186e16bc1f48231089a00c41f54c379dda10b436b8e588ef7214c874877b14db0d941af87f7a2b20b623bdc36506b20d7c137877b0cde08e474a92af048a4a5470c477b8ed23a74122929517d210a4710459d8de21baca2143e98de21baca4242ef8d2230b2115c03729dd0016a8b82ef000a13aca84800509d60bbc1f483fb0ed24dd4115859d184a11140c486d70b76397421687f1231e49c40c18e6e8b3b12b42578e1d03123972115c22b05dd0ff636b83fc85df))) (q (q (ReplayFast.packedGroup 6 0x15d400d8013006e3fa40f78129023e40ac7d0894103ca45ac14c9001048624e206dc3a3235900de1ef8007082e0fa401b905901b6400401a814703df0fa420480130036024a0a3c57d07be006c094812520563dec4a081f9041e448449a4037800e105c1f4840907be006c0098093025240ac1ef811f024a00da06dc007082e00d41f4840907be006c00980db0f2e1efc0a3902b01264a8407f811f1ef63e84107828a828f0fa4204801b002604a404940db807a16841ef8007082e109c0ec9097058a27aa02fd2830bc900d600381470822017c0f783dd006a3b4406d4035881200d40f7414787ba017c1ef81ef1d96036e1778095800e13fc27e8a3680bf017c0038417081607bc1da83e908120f7c04a8edf025219ec17784a307c20f8c3a185470a5102562be857510e1017e1f484090036004c04981ef000e102c20b84090afa15d41ef805f07720ba4815405f80be001c20b840b07be4044212902a80bf0fa4092811f000e105c20581ef07be08dc21280379f420f7c7bd8095006e15d41e98013030606247ec8fb7028e017c097819f01b61ddc7f4874503ca49ec44e4237882e102c204857d0aea0f7c174905883df001c1f48013003610240498449084a08dc0f7442588120fa400d80130306024c003857d0aea0f7c2f492ab0942139c212444987ba11242058411210d11261ef83dd20f6105c84d423787d20f7c1ee81290772420a0f7c3df07ba52e2057c5450ac500d62be857505d1001e204857d0aea17ac009801b08120fa404983dd015e001c0f7907c800f0fa4009801b0812024c057811f2542001c00285750afa45ac01a80ff081a400c7bf85c708923e92057c013000e001400d85750afa0f7c8b5803507d2102404980ff211a3ffc2de92a1023e3de42248f9e806b004c00d840907d2024c1ef83dd006a11440949028806b004c2ba801b07d21024049857d0ad1001e204857d0aea0f7c01a80070bd64232003c3df006a3f9c1ee9075007a004c00d83e90812024c07f857d254204a408f8f7920523e7c1078463012a1e4c3cb90e90eda49b40578fff033e48ac0fc8fb505ee08fc0be80071fad00d6009801b08120fa404983dd006a08dc228c129206a103480e4237806a16a420485750afa17a4009801b07d2024c1ee92a102524ccc24d82371ec2407422890368b5310242ba857d006a004c00d83e901264a8409493331f8100d6204857d0aea17ac01a459d8702438201ac01300360fa4204809301fe15f41ef83dd2542047c2ce840d0f7a3f947cd8035012a083c23187930f2e43a43b6926d015e3ff4135922b03f205f417b823f000e3f522cec57d00360f7483e8fed1efe3e9410790eb200647b4915445188a225d2220c4090afa52aa1f4c3dd07be0fa41fe84090afa15d42f283dd07be0fa41fe86750f3d0ff6a2e8413083a106483b43e987d2167433a83fd088116761ee83df0f3d0ff61ef83dd07fa12ce20584111e69119651f8695136d11061ef83dd1e7510fe25982d513550fa62ba857d08120fa41ee83df28e617947a143e98aea15f420483df087e102c1f4443f87ba0f7c204857d0aea3cc479984110bca3cd2212c92b148e13bc51b43fd9e620fb620b8f3c87d3105c2f28f3c87cb516c23543d1a20e450c4208558877b0ebc0db43138be21832177c3e107c6157c29442e98cea1792173c57d0aea1792170c53f06a24cda16cc4fb053713d4518428f8dda4432133c651051d098e81c84c71f91097622082de83d70bf412281ea8463016411841ef8b7603fc0928129023e3dcc80e8f9b08923ff40f7825d20a107be03781ee84bb01bc95491570da64202126c5950bc108c6017808484570e0c14d42298452044c0858f1c84533e540838f22844f514478f422586f6181429886fa84271c2c99341f18426541a0f7c1832551078e1e783c7070a1ce20efc4650b560fc20e3cc490bbe30a2084c03d07d903762a186f48163175c4364083898639c2028cec70dba3c02002c00500a216d48b040818db20ff47784033831e3882016ceed0dba3afa015d4cb1e01001600280330bfe020c015802d1dbe02c470b402d8b5251bc7098441049a020470181091dc500ae0418033000a1da40168ecb1dbe0f542cc85a903be03741338e531dca00ac3f881c71dd219d42f341c78b6e17242e585cf1dc63b9c74785f10cfa071c42541df800a3ae43b78edd03be172c36a8ee683bf00140ef85a900661bc437786eb0396162c4af94ff12b6180c240894a83bf16a43b486f10dde072c0ef89470b15077e75c835f06c6172c2e78ee7149a3a3a08ec6eb0dda015e33d935e805b047423a808328de3b440198769005a099c02b95110779015e77e8ed10dd61bb477584ad184a30f4780867b078a30ec39f8603092a30c2016c0310b3251bc3b480571d26016c0ef8eeb26e600b43b08efd229216cc174822b25ba200c7ab41dfa8de1da41af86ed06c61094a6e8c2f09ae137c61392b11dfe1ae46024057a8de1da40e582d90bb6527c12e85b31c863bf402b802d1dd610943a994dc823b51bc041876906ca0d7c3fb8ea700c63a4a041c0050106047476584751da90476041811d000a077c0f18e131d721d1ca6c41df83be078e05894e083bf099c0028e131dca1d1c963411d8106001408e8ee303be0014771807f0bba1da40f184452a42) (ReplayFast.packedGroup 6 0x48aa24bc3a52722435c3b689eb05d200c4150864b041a0ed406a83df2142432c805828d20910f7605f823285cb0a3c877420580620a8400982e50c2e52b439993eb0ce2124c1c0820505c60f3a01dc72922f500d61d286fa80631c2c177857d0b0e4e4436482db0eda00c42848034806300842c1914f04160e94177856500620b6c4ab85750902122c31182ab007600040de83dd0ef623da237c8a7037a23c221ed0ef22e6481a192c33b02d60c921eec3830eee0d9a189c39f0fbd0bbe06a868e85cf15442a78a54853714c411bc7ef09ea1f52112c53102371f5411240958706219a01dc8c911d622b446f88b30aa2181c92940318dd61bb416d803b0062001c4ab8095090225bc5068a11141215443029253229e264a04ac6eb0dda0b6c01d85830aea188404a811a8077122c2428031000e1bac506896f0f7a00ec2c185750c4e1f1c4fe860b046d00ee01d86eb05b6160c2ba87f10c420a6c240809485371bac376811b8e723c3201dc031000e00144b782e70cea19e43368e871e1a084475a40318a4215f4018843d2a161fc4922829a80630d641af86eb0b0615d4177803127461882018c2ef093e11343de852107be006c00983e107ba11bc08d8673006210243d24031889a001406a83dd00623b547508e791da21934108897f092e25ba018c00501aa0f7c01d80311dc639ec32685b90b2500ee2cc80051df639fc753864f10c6084418940318b32001406a85bb006239d4755803d0c9a4b82018c5990ca6164c9708005006200ec704818b1c9519ce00280d507be0f747548ee11e063a047698ef90ca216fc01e85a1081a4b82177c49f0f7a148437583e107ba0484339846f05de514a339c5830aea19cc31042ef86b20d7c29082ef0355127e3de86eb0b0615d41ef801307ba189c3df87c70fba1fc424f848b1eda1fd224fc6eb07be0f7408f849f0feb1da44fe896f0c1628323f8c35906be19d433c83cc8fbb08dc33a8f0c846f0f7476983df1dc2035477c840d046e19ec78647c78026008408d80d08f7f160c37585750c4e02544a747bd81aa4cb23d2c0930ed10b6e02f856105b51dae1b2876a85b7017c2ad81e505b51e6689291b285b715d42c3869d05370a6c16d4747874a52fa06ac74701aa123c4ab4717800a08ca330c1e500be13ac47285030e16235446788bd0aa61a4432ec33107c918f615283a52711183619d912081ab1d1c35a80d50c1a27e424981c111d518362a880d50f321d1c332865d0c1a1ad431583df0c7a05e432287171132206c2ac84eb290119161cc839d137d18f62a880d50f321d1c332865d0c1a18f42ac864503824d0c24f94308c8b13d44f2463d8e8e18ac41e90db0c79035606a837f0cc1183632291c70c1919863a386690cca4afa06ac7470cd2197433086650d6a03543d289eb27d51e962ba85870d3e0f3c19d82e90afa161c36083df07ba42f484590a3219e10343b686d110b242c206ac7470cba198433287990d6a18ac2ba858701aa191434f87a513f226944f985510fde1a4c440888b217a436c40d87110da215623d2c6b503821e942f587bd093e28344fe8a01068e28123dec8cf11ca23541a388c88f4b155420480070f3f17ac28440d5a38e19c406a81c1037e124c45140d58026008406a83df07ba276c485896d037a02b4a8f8f771f0d1e5e79c87971e81164e2c9803d25c11e6624287468c7b1c5c1cc839f0c7a263a232c7290f8d0ba617484648f2f10347a5477b924a181c4894095812a299c4c2860714551dde012858710ce435c161476f837a06fc461471987021c623b6c9c50d621acc52a476b800a08d23b4d4eb29851d4e002836506b20a5411a4747a90e160c2be914f0c911d1614a80da8df70e0c1e346f581d64822369c37124c51ade40c88428d6b18ec347c013183d19f639293d88ce327ac2da46158c2a471a322c5310a5e28aa19bc33707951836299852f12250b9639992ad238e185ca56854b072215d42c3802125de4e3c15282e5079d128e80c8f09094517ae1ef816d02f251da2f4d2ad0ce21c322f2c5390b871a5488445b78a960e448e391790b5116d61c786170e0d16a630b938e8ad30ad43ee44ad8e66185c96244a38c46471a231c391035d11461d993148893152497444418d22109221fc741000510961b8882687d3403c80943e386ee444c3be43d38dd6152c88642e98d220ba214dc29b22190ba634989aa85370d8c1ac800505360ba41e980051d0e0f7476d843f1cbd0f4e1af82ef830206d2174c2f3031a0bb214dc3dd1db63bdc2568ef70dda017c51b83df07c60a6ca40816f09c50b6e1f083e31e2e14a214cc8830ef90a3e8b98558851723ac0dd893084c715141474237800a3a0477c8f031c5e0b6c75441e58a861bac8864147a0d642d436e90aa812b0254512860b12fd0256301860512e9017e2448034806f098c8144035928e001e04a803507d210242be8575000e4b3c212805e800f001c01b840b07ba104404a8ed105de112201ac035000e13f44f0412586ba0f1a01bc441006e004c204801b07d200d404983dd07be41dc765857d0aea006c0098129023e049480d8f991ee2051c7f181e522d63fec1218941127207be19e91ca828f0f741ef901b0afa006c231820f12821e4c49a90e9070249b4433922b1ff500de1ef8007082e3b7c01a83e90afa)) (q (ReplayFast.packedGroup 6 0x71437586ed01c23a743b381d505ee05ec91792891e1a1e843d486af0d56456c2b68dc30c0221120eac0511dd210540028e87005e16ec2ca86ed03aa0bbc35981eb267a46448c542efa5121abc6ae41eb841a17743b38415000a3a1c01785bb0b2a0f5c0e286eb0d661ab499e87ff100a456c426885703b2180412682c51e1a192c8a841d58dd61bb46e186b11ab505ee37786eb230903860288ee900561bb4188841500fb30bc3588c0480f7063c01540739d3a0ca41818c0880ab16c4a4f405180a23bdc910802a80a3014478c835f06c6149427580551db601cc73884e5098a475c74e83290606355c20b84191e020754710407380aa3b6c01580730832060c7104073800e014478c86d11e02173437886ef00e625142c540738b4a1b3478b40658da23c6202ac0511e3248ec3688f0080a3137c8d1402b80563b1c02894051e321b3c0f58f1680a33b1c37586ed1e021b64a65943f1e2d00ae03280731dd2475c0158f0100a2532c26a8ef6805701940e680731dd2527c2ed80551d8e0014743802b1c4200bc1af83630b4a169c78b8edb084e1e6c3fc91f31dee45a4a50832280e7001c03281cd0de21bbc03d8f010b9e01cc2c5407b9d8e0014743802b1c4200bc20a859500f639c4118876122b603840ec407b80ca0c74a65406585ee3b1c0028e8700563884017835f0dda0d8c74e8321063e137c774922f0f421e9c8ad8765084e4cd478b8ef701c213640ec92590b2a3c0202acec7000a3a1c0158e21005e0d7c376836300aa0bdc032807d1d3a0c7c0bd807b1dd248bc3d0915b084e3c5c92c80e128b23c0203ec35f278901ce76380051d0e00ac1ac83630b4a169c9ff8f1713a20b445fc406586be0d8c190807906450156763852500aa01f403c8ee91ce2019478c84e92339019637786ed2845015602a8f1900ca509c774406580aa3c6474e8ec70056388437886ed0b8e0bbc3d3814b00ca08fc73880731c9221dc1278eb51e261744334864885df3a742e380551e323b1c0028e870056388401786ef0dda1d9499a8ef705de3c5c213879321d2052c0328e7100e6136472486c9049e174478942ef8dd61bb4a1f40559d3a015476380051d0e00ac710802f05fa02243d0915b084e3c5c177807b1dd20c9c91142ef9d8e0014743802b1c4200bc74e805501121e848ad84271e2e1e9c3b28e7104620c9c1778ee8864f43b44e842ef86be01dc0dc402b9d8e0d941af836305de3ad4015806b00de01b4724826d1d3a39c418f8243240100ae763802b064e00141ac86eb06c607ac78b82ed235230020f5c6ef0dd607aa193c0051d0e1bbc37582c505a2519478b41eb8b4a1a72015cec7005603860028e870dd60b1416886291e2d00ae78080e100560c9c77485bb000a3a1c2ca82ef1d6a1bac0f592051db600f420681d90f36456c3fc885507d61784881844d0c9648d478641eb9e023b1c36c8f1681c33b1c77b835703d63a741b082ef06ca0d7c8ac80e086c31bbc376852506c245fc27043619dee468c763951506ad07de00381cd0de21bbc208840b1e023b6c2e785a70b1507ae77b8ec703d639c40fb8ee9109e48543d0915b07bd07de1af836303d20c7ca138e7103d23bdc76385251e32139426292d283d73bdc76381eb09be0d5a0f5cec705de3ad477b81eb0f42456c0f4835906be0f241b28ee906c207dc789826f048a0f7c1dc8cc287bf0014743841108163c0476d822f086a38ec0eb8f0c86c33bdc76383578daa3c620fbc5d12a061744208840b1e0207dc76d41eb83d63ba42e38069244e100472484791e2507ae26f8f190b8a07ac9138f1308fa3922177c35f1a4604a476380051d0e0d6429083632542024c71d80411cbe0bac0d782cf033e2cb2174c56f0d7d0b9e2e8950285170d7c1b186a71499098e09a911106a606aa0f2c36106ae0baa02fc00701764a32009c0070b5e46fa003c57d0b0e004c003805f0a06098c2a292f713d61afc38581e50eda44341748f1481ab1abc97f4007800e255a00dc691218d001e06a800703820bbc47583990bd623549a182e7119e14b41478fda8027001c00980d50036255c3b781c11145006e00380d500be140c38581e509d60bbc14586610376246c48289170aa61972003c01b091a006c003849112ad001e00982ef13aa001c2aa879e87a703ac8f643259046205a00dc01305de27e400d805f12ae15444f085eb0a5a27942768559107a436c192401b8e1e17ac3858013137e27942a984b111262264441881b09d60f4c009801b07be255c2ac85310a5e14b498989f287bf004c97b81e5134a27843be89f287a7004c48582ef13f21dbc4ab805f0a061c2c0f289e50eda19144f989e10d06154c215432589621c2c4df42db8d2214dc44742d98e824de206ac0d507be0f84076847e840b0a3c86440138aca004a018d39116250086140839f10fd004e23780d50062004c24f820505b6255c1e983a527220bbc0108509036a0b6439c90b3030e52da012c55121910086353939105de0c943b64013806203542be801307460a54101860d2769004e012801b0026008494345098afa161c9c882ef0d7d127e1d18295225d11be16d846f12ad125e865900b048a4122102c0310afa006c2c382a10d6a081424f85090d82455424b450980620a84a59449f80620a841c080d50afa006c1d1912f10ce) (q (ReplayFast.packedGroup 6 0x468c0be82eb1cae06ac16780571da2102c2578d1a80af395c0028e7f06ca0d64022843507e63be42338e2d0476067c10a8b42806700ac019807300ae019c70b40578dd61bb403180571d4d018e0028e7f005e09d403187fb1dfe29b476f807d1dd6178c2b0864b0cde47740898ef9076a08442cd829280fb001473f802f022646c203dce2d21fe3be2031ce93000a39fc017811300c6498477d40639d2611d43328edf0bc63bac209806280e700ac37586ed01c201f4039807b021e199439c849129c5043e13a836506be09bc5f4810f1826044c2b28a9680f701fc13a800506ca0d6420a841b027e178c2b0864b0cca19bc8ee8235076a01ec74781d32a4d01eea88807b023a3a6a03dc5bd02f611dc03d417b80b6044c148413f882a107413a800506ca0d7c73e8e911dba016c089847504de3bbc328824504ce2fbc108866f1dd9043e13a835904ee09fc5ea8c2b0cde1daa039d52300e5020e29385210a4a0c0420b8e2680e700ac07082750106075403e810f02f610440398e1f031e3bca039c02b021e020c070807d04ea07540bd841103ba00cc376813f0d8601cc26c818329cd01ce29284e30bc61584325866f23ba0ed40c78072827f00ac087808301c201f413a81d502f610440ee803306b204fc2b0886723b901ce7058e1b00e60a3209fc27506ca0d7c137841129ce3a440e2813f1ddd077637786ed0a4a19942f18ef322564754908417b8dde1bb42928ee702f6199489592110bc647520bdc1d31d1e09d41b2835f04de3b8c09fc245179d043e01580e104ea020c0ea807d299a00141b2835f0dda043c09f817b1cf616540e981dd0cca19bc1378ee31dc217c41228c5d12ca1ac4354925e83bb178c3688edc83a7001473d86eb0422083c7708e290cde51320bdc0e1082205ec0c781c5800a39f410881d282f7104401580e100fa04fc13a81d5299a00140e28e7d0d9605ea0e2c02b01c201f409f827503aa00142f185610c9619948ee81c5076a0a3474141d586b21dac034866f0bc6537a0e9d4c529bd071620684110056038403e813f299a177c365817b0bc6158433291dd076a0a3478781091da905ee29383590a421494a6f8ef1008a16c497583f325ce06ac72a844d060200e43d18111033e390408f8a74827f3a3c206811d9d1a0424a87408381c201f404180670dda382c7098c2f0d5e1ac49444083800a019c7058e091c3e384c2ca9503267e53ca03ec0e100ce0d7c04187fb06be494403e8113023a06dc54b80eb2575047620a94eb1dce042409f407da4a21fec70f807d021f53ac08481dc80fb1bb403e40e1805604740708e890ff6488475886d11d49038608780671c1a00bc02d85bd1bfe038419586e506be4884752841d036a0214368815d02fe4b2c727411d823a00aa087c0050dd61bb402b8e7481c3001437685950b1e038473a93611d01042637786eb2305038600285950b223a12041c311036901ee29385210a4a090c8af4073800a38241088e1880d300141b28359046643fc3b5406786be18e2032c6530b3200f410881d280a34db40ec4033805619d42f6402b80ca00cc78080511dd21bb4292802b00ce01a477b84131c4210ec91985ed28f2126427084f71be101a60198f0100a23ba403280670b4e1bb429284372556173c78c8e9d00d239c427484c7188d019e0028e8706ca0d643768edb08163bdc9aa93311d6a08d4786821117c100ae03280331e020144774802b0a4a01cc2e5940500ce0c540bd84e280e701940198f0100a23ba4015852500e601ec27084e91d3a0424034c069086e06142e48e211e264d54998822f1d6a3c3471d810f03e101ce01580511dd200cc780806501063c6407080731dee0d7c1b186b118120ca42e7817b886e04260c789d080e739c478c835f06c607dc03940e180ca00cc78080511dd200ac9168e9d0d6248bc3d0915b01c23bdc20983df1c4103860c3802a810700cc78080511dd200ac25f80671e3213042638ef7030e39c2033c6ef0dda172c35f40658dda019c25f80651d3a544ca808c2e80cb001c0198f0101063c4c2e48067097e014477480051d0e1bc437786eb0dda25146168c2f23f6162c78b858d0b4e3b6c03287a1245e0bdc35c86c91e31020e0198f0100a23ba404180e124c9020e31581e906ca0d7c75a826f22b9019e0198f0100a23ba40158c2701063c4c2df8067100e1ea403d8e9d00d207b42008eb501c308fc376867926b901ee292807a80cf21f41ff8e9d00ce48b47384083800e309c0198f0100a23ba401580051d0e1bc437786eb0a4a17244a28c2d23f6162c78b858d0b4e3b6c03287ff10fa3a7403dd22d0ff613a2032c03d2292456c084869703b100ce0198ef700ca014477480331dee104401586ed0ff63a74a81856f00f61b0c17b831501064a2203dc0511dd201ec78980331dee10440028e870b7600ac29284bf09c621f40c180e1005e388203dc0511dd200cc77b86ef0dda149403d8e9d22fe00cc0328ef680f7019420882e6806700ac019802b00f61fec74e80511dd216ec0028e8706be1bb401784152a0615bc2e88f1301c2214499e40e1800a3a1c37886eb0ffe20148ad8857108a0934106864b0c9a1884786407b80a23ba42928f1900f6388420a80e11ce213a48c640e180a23ba403d8e21082a0014743802f1e3216ec2ca85dd07ae) (ReplayFast.packedGroup 6 0x1aec02c41dda92e011c92641d7874a52320eac40309c5004e101826d2232004c11940f5840602dc07a92a683a711e406b41c58e5e0e9c38f41ad836e001c0da417b87161c220b7c5430e3e04bc390416185fe0bec7fc415f9f960bf47e1408b811e022c0134047812e011c003414b836e0d4c0d6413f8a860e440d5825b264a06dc0da8097000d04be2e8914b0be6016a096c4a50a9e132a094c6c5256a1afa091c04b26ce0fe408ec5b10e19001e003815e821f001ca584109800e4782082c007277503e6003941e81ef001c93940e1800e504205ac00704a902c600386408113001c31b4085800e4f7a041c00701f1020600380f680fb001c442407b800e091a039c007264501c6003931e80df001c98e4067800e02d2032c007239d018e003845c80b7001c8bb4059800e162a013c007004d015602c812f02c208c2028c739000500f608f8f6c806754ac3af402b80660144015835f036a00141ac86eb0dda0d8c0c0821305d618a4762402fa8ce4df2016c537235d00ae02880330de200b40e6802b298e53dc0588064805700bc01681cd00a200cc015800500b639f47678065293e00f43b08855298e137c73382311c2a0154752926b08ea3bba01ec0051cfa00f42ca86eb2292456c431936b03b201ec2d58eed0422181c30580631d49016e01680510066016c032c6ef0dda14948bf94c680c719ec6e0405b80a200cc002805b0dba39da02dc02d005e0144019802b00b60734a4f86dd1d6e19ec01e80630b1a1bac6e0825f1d8216e436b929325c23b0c42a85ab22b63afc305936a80c7192c12f8ec10c9a1b5c75f85ab1d85016e536802c805f00cc028802d005e1a34a7b402f839a00bc75d94c91d86105ca4f85b11d6d00be36e802e80ab475c928812902de4d3c94f402f80aa00bc0e680051cfa3bc42ca805b29be3b3c2ed949f08ea00f42d58eef1dda16e432685f100c621848ad81d7161a020c0918ea480c701bc319823f03f1016e00381cd0de21bbc2d8858b0bb2531a02ac1cd083a105420d8ef11dba0154767402f839a385470e8411082e384c02a8e10805b0144019800506ca0d641b1807d005a016c031802f00ce382470a8e1d082e38442d892eb03be4b9c1758e051c32380411d806480cf00141b2852706b214841b18525083a106c73e8ef11d9e16c497581df25ce0bac72a8eed04760c04032c2cf042a2f42031cebb083a383a02dce0b083a3a42017c00506c60d6434682ed06be00bc7048e1505a210440338e1309be0c7c70382fb17e900be002836306b21a34176841d082a39f476e802f00f6109c039879309be43a49248e66805b018c0288033000a01f437686eb00560d641af8363298e53dc02d802d29c9016e97582eb1f0900b6325800500b61b747528e7d1d223b3c2de80650cde00b202dd4c7000a3aec73b8e9f1c1e3a2c75b8595025a16f402d911d00ca08fc760871b0059018e015867b00561bac376873900a200cc002807d1856018c3758c2d0de20d641b184831846180c016861f061e16ac176808100e1018e019800506b20d8c1758bf9010a018a03ec033000a0d64375836300fa468c0be82eb0c510216375862880fb00cca7b805080f73aec1688ef080e70d8c1af83211d763a440828ef280d301a40398c610c06319a039c60b0c0a34a2034cd2b18d2181c6a140679c3e383c1af836300ce382a028c05100564a6403440718dd63b0c2cb8ebb1d6e10647074069805600cc028835f06b20f1c37586ed2a51018e00280631cee3a141698e4a80c746ac16882d51ca1015e2d1866b0c410146019802b00a2018c0028e7f1d7a0d7c0348ed100ae01cc5fc82cf00e2395a039c063000a0d641af836305d601c60be81b480d3001475e835906c601c4a52806880e3001473f82d1059e3bf49758e5680af015c76f835906be102ca8c8eea80cf0c840824063800a39fc75e8ea706b20d8c70b802f00c60bb477e82d1084e2fe43c990e900ce01a4536876880d33a9c0028e7f00d22f44108820f00f5019e70b8ebd0de21bb4749805b0112100477f8efb00e2174476f814b0cca08fc324406380ae3af4753835906be018c1e392cc80af0d7c1b1805714da01c419040579d7a49440388e931dfe0bf402b406382121da202bcea706ca0d7c0f480570cca3bec137952480af3af42f1951a80a3001c0028e7f00663af401586f106ca1bbc1af86ed06c6015c70b802f00a23a4c02d806700c601c477f832105fa022449e8c110f42456c2138efd00e6162c2e98efb0cf61754316827317c901ce3758c0f000a39fc017858d0b56462c77c86050cf63032038c6ef06be1bb41b184df0bae0c7c3604067805600cc02b80511d263af41af836305163bfc03384df1cd20c7c94d4067806600ac02b80511d26001473f8e1700b600bc90d8ede80a30d7c0da8ebd00a2137c8eb84d72a363bfa028c0051cfe385c0178ebd0dd63b7c02e8063010a1d848ad84271dfa019c76885a100a1019e00286ef06b21bac1b192eb0b620bac34f40639dbe385c20987bb1dd5015e0158033000a0d641b1867b0252018c23a80711df6178c033805705d6055c049406780e204a40028e7f1d7a0b3c9688e5680af3bac09483590a421bb496a817d1cae06ac02b8ed1095e34cc69a862d229e32a2031c67b0bc63b7c0028e7f1d7a0d6429083631dd6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbb4907440780320bfc45f822d113e0dbc13693150e16234445c82c18662286a116c2ff003222fc14888db0b0a15fc2c483af07560ecc45788b90c92239c13f862d05821b04358904507c208b2160c01911b622fc14883b311ce0ebc45788d7058217fc3a091c6858315449c2401980320b0497984068033101c1c8854b01fe007c3868019286616a200cc4070a960e4438685ff00320bfc21389e705220fae1d783b307d5109e2038291072600640e083af07560ecc97989af132a271c52f836b04fa0cb415a91970fc60c1e358830685af0cb415a82d68833185ca3a440780320bfc0ffc1ff01fe0704985440387460c721f5c9f5131627b4010c551004109161c8854b0bd1006607f801f0a8600641c882450fb61cc48bc938e848b0fac1da8019052203fc2c2857f039a162497b83e106461c2c1d786c10c9208b449d894d127a24dc4b0869504890ffe385833e845b08b415643eb80320a441f587310e6a1c9c97b83e11342277434a89f50b0a15fc2c4870b075e26ec3608649044e44b21f5c019255a0f862bb858925ee1a8a187c6af1f250a4e1878292860302ac982426d8022007c13a83eb04da0c04067422793da262c31689f480330ffc393873501fe0f8424783eb0afe15dc2c4914f0e161b0420182af0bce15fc2bb80110032122424183f5080e024c11344038a0605b498b847709cd100628193e087ff150c3758577004616240e881cb0ac6140c255852908e63dbc0d987090302061c17586a287d7073c0e5827507d609b41c7823287d7073c0e583850466015a17fc6eb05fd0f8607f8011003e120c06743c986a6073c0e583c9024e08ea1efc8f9124218b449643c9876617fc14b83bf079224fc24883df07d60f8449681bf14bd0fae49081bf14ad0f869c2855112a50f7e47c81bf13290f262c285771e12032c30f43c186660cc44cf430f814e02a44b84161861e058428183b50afe1624385816d0d82139428e8361a606158a187c45102c30584187872b07910c3e18788ed03760f040b085850aee18842bf85890e161b1443583611152236c46886b30c0a0002187c8ed02c206ec1e0830307661c2c0da838702ba21ac1b088d1061e22d435990f10fa620e21e4c57f0b121c2c36293828783058447681bb10d623820b0c70b02c20cc449e416182c229bc52889cf0d660d8c520416191da06ec1cc81611fb61244468416191da0dbc1cc889b0fda0eec44988830376058407688e10d06232a0b0c2751126220c4768f6f02c251d42ff933712b905861de83b5279a12840b043658e564dfa1b1c5370d2213c42274361917206ec48040ef839a073c1d780ee86af0dac1b68966864f1ba4100862d02910c8e39392ac86071bb41d9911a859f152c231426d84da0b3c454828511b509b645f89ed050e25a20b0c16112c6262c142899882c305844b4827f12f5058613b827b13d9057e136816102be3f120b0c30302c23fca136d01702c23f2a122c6b1092d08461009198841f1e342214057874a15dc2c482450dda1bac1ac83230d3e24cc13683cd0e72192c139802b08121bac2c281cd03963a1474c8ead041e08447198f05171e015c226846d1dfa3b5c2de859284db09141ac83cd12660c8c2bb82450dd6161439b8621064e120c13643278aee1624375869f04e63c12191c24506b21bac190c33d1fb90c7e136898112f6180c4b84245839e0744122838506cd0b062bb85890d4509be0de82c084db09b45318607144d09b6305860514410916122826d04de0dfc13985770b12072c34f8933209608447f8426f879a09b612281cf03a20d9c1e0838306fe07340e888ed12762574499860512b24a0c396895312c244542a8888121b611ac9c0893c848b09142b288a4844f089c4a24245a2360e0c008801f01fe0334122826f04da3d92137c5850aee09ba122d11b06fe0e0c18f8011003e03fc06685850aee0914137c621090a2e3a122c10b02223d4c23c81cd02223d6c0e7826f1f1209144ca81bd11f10c7e008801f01fe03342bb85890d3e0c7c191832102223e2c2478310864716142bb848f0c410c8618f85770b121a7c008801f01fe03347b2903f06220a2c05580a70932243a18fc5770b121a7c008801f01fe03342c2864b0c420c7c7b2903f0516029c47e8693124d0c7e2c285770c9618842c4869f02220a1c1458f8a863b073c0e8838106cd0c464d9869314c50c3e470869311690c0630e838f28e90bfe1d2838522350bf60c3824685f716142bb81cf0396518430f823a85df0e0400881cf0396007c150936928e90bb686a919685cf0e3406842d382ba0502168c5850aee032c1c6861f28e90b3e141828912f50b06493860511e50a4e47980ab121d0a46375839122350a36008801f019a4b5c068428b92ce1a4c4c0427392761a4c4ae4271934e1a5c50a426d9266029c47642678c1e1c841a9835d2296147c2fe425f8d7a1c72009c3a9040609c41c68367057e0b0400980b7018a009a12ac0ab01522d5a126c6a115622adc3018ab883d7206c3e8407d89663cc2002c00506ca1dac119865b00f9002e00a800b03d5091e07681b283630ebc07581b084870ecc9048083088e4442117c3af035907de1b5949c83e309dc8cb41ed8d2a223a0f5c0f701d206ca097c12f0e3d07761c1854504b607740d541e9895205cc27241df8d7a) (ReplayFast.packedGroup 6 0x4652e937e800b007c00d800500322294250815b270d001600f8057127e05840028061003615dc2c48011071224ec34f827306660ffc80a4061926624fc00d93db04ee09b44524011803e015c49f816104b6028c4ae800512660db400d801101de406449b89490402089a008c01f00ae24fc0b0800500360a3438583e1297a09cc19f9014800b015c49f801f0036073c0e5820d018625740b08fbf01960e340088235027a17fc97b800504e60a2c49d4057803e006c2c2857f00ae08341c0871912c20e9413083cd0e6e001407e89590c9224dc3168eaa803f254c030801f127e070407688a4803f254c00d8057074a0e041e3801f036a159445281bd11da05fc952406180c2493449f406180c248244b086e912a6006c2bf81cd0b120ed40e08399080e229405f80ef05da47b498b8933126e24f4364895104ee1ae42588f971d5e3fe444d814521c901864a9801b019a24fc0e080612675033600d81cf0396493c02b4061876a101c0db81b306a605f40d3401b80c2120c138801b080e03042a480ed0295018600d80cd04de0a4c07f85850afe15dc0e681cf039603b48a7886b270e19241a9822d0c3e018418f80bf047501868048fab218601842e0824f0ee50a4e138801b0922101a138c565003509be00d8565019a006c8a7938707920aa2113c60b23d646ca066c4930035007e290911a8037006c33d80cd074a22940da801f037a23b41d28383288e446c290817f035507fe29887d50ef90336452801f038224fa00fc953091e006a008c5450022007c0d582e724fd006e452841904ea006c53180cd13da07040dd8a5712424bdc38589b313960f041ca83e31471033620c801b14c622942c481ff14ae033449094970e1605b44e58a49242e071453484b11126220c87884350621033600d88a50832298c0ff8a57019a134409e92f7147226cc29b86930e06221c4119109272229220ffc1bd12420e0c9c883a5149228e488d84ed094a148495290f7027a00b44d940cd8832006c531836906ee0c844d9401b803610644ae401b803609bc06688a5083207fc0dd88ed071a0c0c39d41ff84de033445284190b0a15dc8a7898b03fe0e34065861f13ae109c301853b01461dc418189f483ff03348a7898b04de229420c81ff120e0df41388483120e14fc38582fb13ae0d4c30180a90ee24c5411389f484e309d413842278afe1624a15401b819a229420c8275003607fc0b0890706fa453c11382718c5609c2113c0d7044e09c689a848313ad006e20c88a5019a09bc2c28577071a032c30f801b0006070400189d70c063c341f5911a803715dc2c2861f25ee006c2a281ab0aee162434f82930c06269c1388333211241c2149c5770b120a4a00dc9d70c0615dc2c489dd0d3a006a149c69f04e6431a145c33306e242bc8c383490e9d09be15880cd914a10641ee83c3229e03342c49376819b0e04008801f070603341bf85770b0a1884145826f00050a2e2bb858909061a7c1498f911f1e1814145426f8b0a15fc32485770c4209bc86181bd07bd0f761d2911b005616142bf914f07ba192420c857712c224dc31684371e06120430f44378c0612044a4443586fe0c82146c38902aa0a3493d442b86661092213c1cf03960e3411d441980322292201c66f076f1bfc91a43578b02188a1a7c5310d2621d43f742ff8722523a096c4ed02590b460a185e48523104c25942678e4a099a09fc291027d08ae1cd90f484330dcc10c40e386f2038a0a2c24f02890526374814883a30dcc1a7416f850a5242097c729025e00ea06dc72522f1033e393816e800b09d4499800501870d5c0e8400585fe24cc0e681cf04ea030c002835307020e34803841880470cbc18e400584ea001401181cf039608cc05f822b126d008e13a81cf039608cc00280bf28ea17fc067899b131622bc0e089950e16151497b89890356261c09e86930045033e13a81cf22a5008e1db86f7110e1f1416b4005a8ea18640e781cb0466004400f80cf000a03bc20c4005839e072c1198011003e51d430c80cf004624dc2b383a3000a100a061c2ff126609d41688427018610ac49b82d101b510ae07e8418884f09d41688381083209d407e441991f2262c0df816113290d5e1c7841885ff24cc17f8357127e09f4452435784ea0d5c0e88409018507460e781d102b60bba1abc35708130d4c9c3435784ea072c0e7835705fe10642044407927e101c4764409927e23b40b08407837e254a17fc275070251d417f83a504ea4e8a17fc38104ea0bfc06188a5050225621eec1cf03a21bb41d3836685df1baca45422b88061d4c0e6849f05de196c11540db847e073400881cf0396127c201838101b61d4c015823323a61024226846d08fa07340e583dd24ca39cc89e8e8c87bb39ec89e8eca86af0e341ee42eda1ce0bb49798356863b0ad40a040c38b0a15dc0e781cb0466030ca3a42ed86da0dbc479415b85da056c1d980ef126e16142bf86490afe16244ac89610c5a0eac360893d0d624112176c15b05fe24fc4ac827f04db03bc49b4261863a015a116c15b0b0a15dc251415b80320bb4473822d05fe09b445f889f06060e3c1c5815b0e4e06fc46b415b8022007c0669209113e008c06b82611ed2067c0ad8fae85db0064116889f05fe22fc13688db080e0e641b78019075e0eac45788b90662)) (q (ReplayFast.packedGroup 6 0x1fc07e848913a6278c27b8350880f1ba41ed83d90aa620b4173436980fe28ba1a8c6e907b60f5c1ec85530d5e49ba192c6e90aa604ba191c53508aa0c9425b430387aa0f5c203427387aa0f64054853d08a909be1ea83db04dd01fe281807e84b74ce49a58704822b11cc294407f80fe03e407e8463091e03f424189d90912274c03f89ef229e2634140811513e24bbc09e832313bd045607e914f131a151429d8351220204541b4896b1346096c0d5940d016e054403880b4822b0ddc1a8407f890603f41ea83d9056211f424b939112122764054845502da4c5498b8813103a20641d780d90f6e1dd43c78889131a01fc4f7845d060627c203fc281285a04541a2807f04e6069224bc0fd272211444fb44818e6e1cbc535432189fa0c8223ec0fd2722118e24888c0883f150c39a8562878722842b28908856314ac2b180fd05621cd4484853d13b10ac615889290a7a28a2097c3db07ae0f0a07ec12f01fa120c488849108f904be23180fd090604bc24f8a28825f03f4241848108c64bbc09e812f1f7e231c1448a170647177c1ea83d709fa107c405880d104221a413083230cb104be07e8483025e28b4240846312e64bbc09e83990bbe0f541ed83d7142e13f420f88091016204486d88210fda12dc13081d70a161b3c38a448188c6120424b80fd1476126450b44818902126425984a3147512ce19992f71369128e23184fd0902032c24c897d14ca4bc446e828325de04f41b6812f14d60e641ea83bb0fca4bdc41089b50d2a0982240c0fd091e288a097c0fd09061204251812f1451128e24180fd08c6127e50b849789fa0a2a240c48301fa2444435847d8376231a237d20908fa4f0a231c48901fa120c4fd4437805614a21f0c1a90766020a07ec0fd091e28ec244846f086e118c84e83e088bb150c22e446f88de10dc07e849709021cc453583df14964c5c0b6874b093e248c0dd849111b9127e89b9325012e0332240c46f01fa120224bc43701fa158c2a18481891e0f8223fc3d507b61df434b91a688df11bc27e848901fa123c503446f81fa123c51d446389fa281a22ec7310ac510de21b80fd08ba123c535445d88ba118c9bf446b846215c2231c4eb01fa1cac39383e088bb13ac07e81d307c1115e34983330a761092227c8cd0516238a21dc821101510de28184eb01fa0f7c21ac48f1495109e9c388d287c328ec1458a64864717fc34682fe825f0e44375854509120f541eb83230e4e09b498891c720f611d438e85d70cfe1b1409784da851b0f541ed83d90a6a13bc2298325096903f607e828d09120f8448681d3125e453c47d827f0c5a177c32b886521b6506c9f8890302f2246220cc5df2252506a0e9c1d324110f8607e9137014604fc1d785430c9611341da848907c2106413f932525de44dc1c886eb07aa0f5c0a68105024602d400a80b3089605b415685290af6406a20cc3d5132210644b243e181fa0c0689b932525de02dc082c14d019903f61f0828d125203f42138535147903f61f0828d12521514409881d21b61ed407e89830c0e0db4082814b229e03b44ce830111c504164c180a323ee453c4ce40fd8a8a0e3486980b70356031408280fd133a0ecc1d58a7128362732213c3d507b2114c22a86070146434c4c144198c0e0a1422b94290fc221ba146c1bb08324824435828d11c6074e39381d2883306ec20c849111d110668a781bb0a7a066c1ed83d90dd21244458870b0c5a22ec20c88d30aa617e42584419891223141eb8503262e11dc23c908f09fa2332203c5df083d0a361ea83d905190fae2a2838d21a6011c0d543e186e214ec1a843df87320f361ed83d707990f76a1e8fda879b1abc7ed855328790d461ea83d90c060d4493143c984fa465a1e1c2311056132a1e0ca1921f625da1d6d1b30c16222440c845a86b328cc4f1434982ba4872190c53f07aa0f6c3418691234d0c7e9c8891886231cdca5f43038d06277a17dc735070a150c1d294970796061c2b142ed8bfe0bfa173c3db07ae1abc26742e187b60f5c35c84ce856314fc29d89108527180c99b428d8c060b82145c3d507b61a4429b91a726f909ce09e819284e31cbc2b1426f8d2214dc25a426d875a033a131c59f0a35098625d850d097906e603981b88487090c843840f2135090e20d841520f508c61ec83db0fb108be286850b0d5e1322116c3910a964c82113c5430e19077e0a6805e8067171c019823083bb150c99c914b0e0a0d4c1c585b10d8e1c7a0ebc36d295d073e298874921dd001e223854900f6073c1af8359036a001c0d541cf84c614a20e6c38303ad072e1c89414800b0e9c1c28547000906b626284c11f9d05861ad911e82b73f3c7e984c11fa105162f99456825f16ac2fa8056800b00140974047800a011a005c0050015022e002808a821f00140ef4109800a090a082c005045d03f600281ac819f00140674013800a004a07cc00503b9017e002805e800f001400340f7800a043a077c005021103860028104819b001407c40c3800a03da05ac00501c102c600280b4811300140584085800a0222041c0050109020600293e280f700140414073800a0202038c00500e501be002807080cf00140374063800a019a030c00500f5016e002806280b3001402d4057800a0162013c005004d007e91f87088037069c00cc3530369) (ReplayFast.packedGroup 6 0x5ce1458a2e82a311440a8939113ed05461458a42825f1c7c391863b0e8504b68d982772479048e254817302a24a8a06dc12301b60f0a091c07f123e048c0e088a082470304519891881b7048c06d890882470c7c060c0c111dd036e03f81c1123d030603f80c101b604bc13188d9025a01fc50e83d504e64bbc0a9814d02460b9c766818101690b9e0a6815300fe0da4530807b241109ce2a583d507b2204c40f827305ce1152139c07f07aa0f6c09e84b71469098e06080db025e09cc977854f07aa0f6c1eb813d02a605340968263142d09ce06080db0a9e04bc1ea83d90a5e44dc05181a084c712dc40f8829099608c60ae80b4825f098c1188273025e0c0c2a783ad118e0f541ec85590a1e20fc19088aa875b153c11883d507b207044ec85590a1e20fc4b58321902a0e349718454860704bc13180fd80fe03f451a42e780fe028c05581af071a25e2097c27304c608c403f83d507b21fcc051812f143a0b9c22d860b12f2031405b830285cf01fc1908a34825f09cc13182310dce153c3f983d507ae525c1d281b724d205740b28097025e009c02584771d9109ce13182e702aa01fc139813d04620eb446681c113bd0eb62a783d507b612dc4108325907e1562173c1530561098e03f83d507b60f5c4718a2914b6153c29782e7027a28f425b8263103d0b9e03f8a5b064a1fcc173432580fe296c297854f07aa0f6c1eb83d90146115440982639052132c0ae81c1292e27c2118c07f0a6214ec50e40db8182036c0bad2ef226e02cc9928104825b01fc1318a350a6a287206dc07f025a14ac28585111b9643dc06d8a5a825b01fc1ea83db07ae0c9409e8153029a04b452d8a3d01ca05d425b9209139a207c53888290d722f7a096c325029a054c09e83d507b61b9c11884b7103e20a40aa807f025a09944d8412d829a054c1eb812d02ba0d3607281b2846301fc51a80e502ea48244e18a430d7208c2192c3250812069a192c0bb0166030c123432387aa0f641d64321902e208c13743038186525a131c52d0a5e285a06dc07f146a098c4d840c18a92036c060844903520534146c14b01cb03a40724175a3da05d4072c0e5004d036e06d828d06060c8446692d904ca22da190c28d064206a40e082b113bd0c86146830325b206a40e082650562268a181c8e305c20b9e0e089f085c306a4158c3a501050a3603f8a5b00fe4b64139c9b104ca28d20dcc3af0371099629b847e84c71b9c1ea83db07b214dc34b826281b7036c37581cc81b701fc06d89e904ca0f7c5304261a5de44dc992826084cb1bac2a493250211036e13288c113be14b406d83cd13ed036e296854f07220f541ed83d701b627bc2ac883d107e210c41488210eae2f7c25a868d05fe445c2ff896b050e1b2c32c426587be070489b932511d202e4061921c84c302e4082417581d205d2118c54f07b60f5c5ef81a322860d3497a41a18ab21adc22a41238722152c09182cf009e4c241fc85ad05fd03f603f828b13d1037603f8a61015f487489b92ef008e482203fc0fd00fe037411880af14a64b0c48c40af815e08c406e80fd03420984497854504ca4a94051813d05620f541ed83d90645098607e92c301fa016c11881a109122434494848327ae24444918603051a1a5c97288fe815f08c417381a1091213ac13084ef015e2432130c23105ce01fc05789188463037417380fd03420e9411884830aca4af451688e9137202a41398421044508c607e822fa49a11e48be40dd81fa068418180dd033614e411784ef08fa0c92117c5530dd208c441580fd0912525c0ae82e10e16270206ec483045e03f406e832104c203e44884261845e0c0c2a980fd07ba204c41480f901fa068424483db07ae2434277826087bb0b9c07e83d507b2114c22a86030bfe182c0518265124623d41c082a102c652fa190c40701f9037618182e70a860374275856281bb03f406e868d0aa606841ea83db07ae12d440f882904c311f4265422f860603f40d083d507ae14ac29a85370642120c4888a29254a037409e868d04c2207c414822e8643068429b853505ce12242778a0b121a4bb44fd430380fe0c0c21d89188607068429c807f0912280c07e83d507b613f41908a4f01ba1a3425a8825101e0c0c21a42e781fa068403f84890e6a10ec17383dd14050b9e21d82e701fa1cd40d0848908c6243449484ef0a6e0d42231c43b05ce068429c83cc85cf03f43978735034201fc2448a53141e29c4497848109de1a0c1738302887703e407e440781f224a21e6c4f106a30d441a683cc87bb24641908a4e81fb068403f80fd09120f6c1eb89d313c613bc20389f70aa61c2c4de839d0d720f72203c0fd080e074c4f84407834203f403f89e30912274c277836513de09bc21d830286d30f6c1ec86e90aa620ca173c8831015068607e81a113bd0ac62418a2c83470f6c1eb846a83430684521805b074e4b944d48a3d0c521a4c03f8a2f091227fc27b81a114860f5c237870b2122270c9e9832f20b506860d082b1034601fca4b80f902ba24641739143112a453c9fe88fa856303f44ef41a380fe154c07c8918834303f44ef83690d5e118c0ce819b0e1e525c0ae8407056214fc1d2949707aa084c0d181a1030228f450b8f591f6611b493342b189060ac2231c19b00fe14f45178463080e11f60ae949688c7))) (q (q (ReplayFast.packedGroup 6 0xbd454e8c1904fa2faa1a8ca9d05ea10848a7835088b72f641438c42884310846204455a29e33aa210c421153a114e0de8b38889f30243588c46887b2fac1408c4288430f6c54e8421087a112e0e081bb1775112662b827d18f110f66ce81bd172910868a7842086470ebc1d88322886b05940da442185ea2a74210827d038233aa210ca9d05ea0d642108c78880f101c664828919d9101e13e82811b3d0f7e39b874685eb0bd462243358ae64a2a17ad14f05e909a6134946285eb0cd424182f487af0ad47c642f5880e0cd417a873707ae067454e83a50e8e4af406983df07ba18a47c8440798862a7419a82f5249a03641178c4717d60f3461943d7866a0bd407c8b3885eb453c54e8c19037630641b88407066a10f417a83d705ea2a7497b8007089201840fa8434889314dc29d8dc4887b0d9419a4407880e30641b88a9d03762d941cb83d78e162e1c19883d7077510ee198938a880f10f419a92f7153a112420382f5090610ea224c33500c315141d8838d00c206ac00a8104887b0cd454e842b080e4bdc38583c107c210ee21a843b03ea05bc29d8dd08877115c6454435995634948808c62880f120c97b8d9f1a22362c1bb90dd0bbe12246c043dd8d261a44697433587ba0ed48a7833487bb453c21a8407153a06ec5dd8ceb07ba377c173870b1a6e4e946b743dd993244041ee4435880e070454e42f587320bd21e0c397078110ae1d9808307630e341d84335880e0cd46204427906e47a487943dd800e373a19aca9d037a2ce41ed833527ae001c54e870b07ba0dec213860b22023384678877f1975109e6e28dd304ce357a1eecc93193631c42a8843c866b0e9419a87390556453219ac3a5243a49a40b28335018e450219aca9d074a020c29881530fe6028c1ee8ce119ba315c27d86910a1e144c19a43dd884e37446458dc507ba080437e4427a2022f62203ca9d1b3a33240de8b95084e31e48808406821315243768108884f2a746ce81bd172a10866ce91310e160b9c6a68d11039e0cbc6d0834f07661a9c0974409816e147406680c30275101e0038d8a87f3497429441ef852a07ba0d0d3e91781001e0d48549000e06cc0d0814a87bf0f7c05580a9169d0f7e64580a7174d0f6e1d283db01050f76301860519150f6e0a980c50fe50f66377916287af1f949db8bb080ff01fc425417181b205c21eac5df0dc50f3631683c38c060a0489a8655068a0d04871421991061b9ca2791950a2208621e0c39519750bd61cb8cf080e701cc17a43ad8896504a1b4d14f16c904a69d6812886b30a0c866435197d609e45ec434b87661bac1c2803b0e524ddc04e9243270507d6349842a80f34aec0fa807924ad0c8e1de81b502ca01ca190c83721f2075a18fc0ad26090c66a06927b012e030a181c3a708c90b9ea0690f724f6055428e80b7018606d41ad813b01990a2e2a584ac84cf1c0c89290ee84cb0e3c06742638a8e445c223861d0a521a0494285b122c2003c25541cd874a1bac0e681cb036d068e392834a834302e406140db80be0c62060c5b107e101fe060807f037e06f406d81a3118227dc0d083588347036c060807f037a0e940d1938711d1068e060807f037a068498a84268343030403f853309ea0d4206dc86b243a0574060807f037a06fc299819b11821c2c9c888bb11a61acc27a854f01b6068c47187292462061c77a407f80fe25520b9c63504cd036e060853f0dce066c1ed83d707b2470a060c07f01b628d40b98a61018213c42288a4482e7068403f80db123e05cc95691c70b561c3c06084eb146a13c452292f302f21a8c3c586810c8d05ce03f80db123e030452d8a350d2213c429b8a45262a09cc0b9817907260ebc46c89e91392265c198827d0849068606d807f0342296c48f80c1146a13c4522830325dd0686387807f0de61cf40b9c0db00fe030451a84f104c5054688782d681b7036c06084fb122903f61c882e72622054416740c78172031c01340db8182036c27a84fb145d036e06084fb01b5037604b819327aa00fc01340db81b64e444ef40db838209cc466400781e6001a060c0c101b6037407e828b02e609cc2a89391063e14c41ea83d913be09944d1927b25b2028c0d089d8863f1bcc0e0844e84e709cc0b69315262e006c1ad835301d206ac6ba805e84e7054c0a680e5262d05ce18f855106422864517853107aa0f641918559107e2054410845504e605ca191c53113c60704469927b1c56028c191897686434b6418fc9ad04ca28ba173c04f25d6431417f428b8516036c06082e7149e09bc4f142e785ce0c0e0a9814d02da02d2173d2ef272227c2145c0fd01b603040e0828b149e05d4469428b82da4c5498b835b06a60a2c977801b0356238c05d851d02760392145c15305cd03f606d80c100fe2914145931701fa296c977932505cf053403d428b80fe0304131d391148905ce1ea83db0a6e12da0a8d36705fd037606d80c100fe05440b980dd14b505ce0b980c101b60544131845114e109ce051921884c705cc9c8826284df49341d2913725de011c0da426382e6036c13181c104de1144474426fa26e02cc99292ef00e206cc07481de84c7036c05789f682e7030406d815114a602bc527415180fe05445228a530a6205cc4f18a2f04de1a4423f8823135a221c96c919307822864301859d1495) (ReplayFast.packedGroup 6 0x148c0738c4b0a76120444090db123a159c2588548804f0c5c1c683b1017e147c0d3814d01ca0d340b4802681cf039c60d41758aa628cc6ce40e78a4631248a7817480c74e1c123835d02ca05a4061806301cd15265198c4082eb05d4784891d0a91159e65e93f1063d152659d8bed18160dbca0d90d508750b1e1cc82c682eb05d462441d787564fea0bad14f02ea24749e581d6863f28cc6b741d7a7ca0e640eb831f18b20a1450d8a3319d50c7e3f287ad0fc6436c1cc862d27e21c4c29393e70c0e0c7a293ca33177500263a080088257091c076816502d2018c09545258c5a09fc823437586ea51c2111c2231fde0b42075c203052e0f4c1d780ea83af075c1dd827f18b1148e4358c4c8a43146c3c482228a37050c28445178f86133a289c7c91071143e1c581288a1b0db430393050f5a1f94285c3332715142634a82d689df152c87b8009a38e002495644e798f602b45cb44e5865e1452270d49702ba137e2a986af237a451438144db8aa61abc97c91bc89b30b447f7844289af17b485c43df894a0f7a26ac7991fb500be1cc802e868b502c8d9422ba32e1f8c3db87c9045505c6198941b11361fb444b87b9112a1f34358938b068a0d0ca1681710611133626691f683db14d40f644cf8fca07c2266c7e903e1033e1c580ce879b14ec30183cd02061dc2210c43f0842000a265c3050fc50afe10183a9057d01f6a4d83fd00f90d3e359834e89932b9c0538c6c897b145c266421f84fe09f459141e783ce4d1a0f2c21f03c9019e39285b502e64e0c06b85d100cd12ee2e8812889730e1c101871721f912de8a78ac089670eac04c43a38d1a0e8a04cc6eb0a964c9404c92ee861f1ccc361830e83f7453c5ae40eb81d607ec0d844ad8aaa51f224bca7b01562d12202c379015a181c20287b323ed1016297881b0fc2487a042c6eb0ec646042948497010a101429144a389f60b9224fc551051e1c42234c60b1bf911961cf86e908d10d461be846484ab095405480ab168109569a08a7680cb095454580ad1575009e032802684d30e741344283850e0d4206dc00f01b504160a9810483cf0a0c07f81e6839b15940e6422b876608aa183c39b060d043e39281730716125c033851d0e0e184c037810f0d15125e1c580670e111206301944e88ff14cc2978b6088fb354c8d98c6a841f0804107446b866243bc86a81f186da07c219bc331025b0dc4096420f86f2066c15a820e85cb154417242cf9942180c6514283850633341438c5285070a0413c8c7c82970e541cb8cbe818b06dc1ae80c50295079e14493490506316a026c1e7009a0124167429585ba42920eac3a1066d007e37591c70a96007a038c46b09cd015e03881d4803f007c02b4013852a1d140f9801288db15cc2f7446b894e1b02232c37716f108e62b792c0814308e42d78232804f009c05b80a083ab14140ea425f8c86097a231c3872209116e9cc82ea88ab0e541cb8abe88a70a2413e8bee88970114947444986e20dbc544443d808a013c0c941af871a009c05b8153035d10860578742883332d41978ca6880f479c68b86911a1d0ca657a8afb0efa2b4a15cc2b906510fa6298852d16310f7e34884b887bb0e641cf94a8875b4154797840f20bd090e1218796818b147c05040b7816e031215fc2bf05dd0e8e95682ff0c2e1d021acc35d24d201921abc2a1282d05de87786b1065e198a091c123281a02d403d817700e201941d6426184c20ec4176d31506b64c5c0b680f3019a041496d42698d62476c8774261a7224592099c0f1003a1cd40688a9d08a63102080c13302020bfc06fc57306ad0346078854b003a1bac1d292a5264a026693e8080803b026454e801d01e2123c134401d81e2026406f80d1015e44dc1c885430dd6123c13081cb27660074a2a809b0a521224255857b2426148a06fc09901e22a7406f87db04d3453c203826903762ef45b281d30e1612245e08b8703722e7a134d14f080e367c66481d30e1612246d08d4d1b0206e6316841881bf0c0407840d1875e04fa04cc0f1153a0d6406f8d9d0896098407892f31a6e377c977814d07224c9489b86eb153a47641768ceb075e0c8c05881b9193203446b7817f03020a0c04c832d06ce10cc13442eda3b24bcc69b8ddf25de05342a59325226e1bac13e870b020a02d46b7809b02fe060419691b704d309141f440df86b22a740e081bd172a12140788d950a5a068c6d086e9153a037c6c5422d848a4ab417f865b0459037e9798d11226e028c977814d264a152c37583010e16453c0418105016a31e46a6826919920e4c04d8373056a08048db82ed01bd05ae15c833921fa47b40b583ab0e024e021acc0f1153a0e8c6ce8ded08964bbc89b9325029a377c0578df106b232641308dcf28761152165c7ad06d60e5c10082cb0e9903160628026874703c454e81c1037a367c5ca83a3229e33221d1cd9525de05340578da1264a44dc1ac8c79287609846c54359816e03321a8c0ab0c0e086a17ac685027212aa02bc61b0c22015a131c0c904c503c66228351091e2a7417a80f108b50c466d086b11a9909a61ac844881e30d4417a8275153a10841c0871910ce0f7c227811102260e8c1888381224207bc101871910ce1b0c92694970c7203c478d80c3019209a41ee8f4e87bf0d4417a8421153a0f7c21e4421a29e)) (q (ReplayFast.packedGroup 6 0x1c2c86b920924620b9c0f2430b91021f2418541e5856203bc0ed93d103ca0bac8cd93ab0b564e6c231847b06210fa61a38067152a06f41738b30868f05541d983470693435c95e872d05550d1e0aa806708d60fa42aa845107ea00745c983470a9e481c41e88290d660d248de43f587664bcc1c4870b07e911ae008815487d306f454a43d594b21a0a188c54d0575055603381550aca0c44610434d89ea4f1a188c0e31466091c0ae82fd073e154438a8895228630648838c1685fb1abc1884267873e2e645a38b9104f60bf20aac06702aa099c0de834d15490dd63598aee869b0e9495e93910266153c29984f5051e4ff2133ca95037a05560aa8167167e059c1d292bd272204cc2a793fd112a450c0da815d04cd059e1d292bd0aaa4bcc0b3873882ab055459843478e162dfa0aad2f325b2055457e8dad1b26366c880834719020984078415585ce01562a8870b25e64b6478585550e7a015400e9131069a156202ad27b25b2055425f816d262e0bb48fe815900920a9c5e98fe11e5a3ebc7e6902700aa305c1f38c14869b20f441f90db110612c423e8d4884cf4bf459b40ed8a5a0b92066c13d05b50086302802080cf099c0668067037e017c5ac40cd80ce21ac076826700ce06fc1a680cc86970d2c5b940cd9466033402f834b8a5e2df45bc834b16ed0d362438066869713d4115c6af045505ae198816a81db124c03340db89ea1abc24f40cd96e6017e0769387048e0d4c0b2816900be036c06280cc85fb154431686070ef1099e0338267037e0384595426780ce21ac1da855501c2038c1338741037e0d2c5c6833114662f0436184f50d6642cc17e9072869703840718267037e28cc096889910361544243834327da1562133c0e301c206fc59f81bf01c2099c08c8b28868713d427d8bb084cf11ac597422b8c5a127a096c025181a12c45de40e1a1ee49ec05d80b301c10396072815701ca05b4046819280cf019c09681c1157904b603381c1025a4bcc115412d80ce070409682e7045706fc53b412d8382019c566812d159e0dc41da8aa7159a14c42aa80110e862b2c0f380d70c0a18ac86f412d86e22b1c3858267157d019e0e08067025a08ac05783010e162b84554846b15a108ae0df8a78825b019c0e081bf14f22b7c003870b15ae2b44198812d155209840788ad902d71acc1b14067838208ac1cb83b50aaa4bcc15e834b04c200742a78067037e1c2c5438a7b09ea09fc19886b302d648740ae8559107a21243e487ed06120d0c21d42638dd6098a0b5c7410d860abc8264067a5e60af4375806702d60dd40df8a7b05ca2a2a1a5d2f3057a0ed41a581bf0e1629d45438a7b06da0d3421d801d0fd6153c27a879486974bcc00881bf0e160d2c53a4375891633ca19bc03f23c508ae88581c105ce3274385822b066e4d2413b801115662aac1338aba866f1c2c1da92d9045632741f48389072e15541ba80f107aa0cdc1d9801107eb04bc3a1944b04310cde55d8aef066e2c421eac02f14360cc45744375a4f6055496c8389262e0bb498a816d23fa01241ad819105e60cac3468424845732741da855515722bb413b833108d608ac593434d88a205e41a5ca8b067311ac53d422b80221d0c115431f8d7212c41aa9106862f2c6c2588ae8860f4b64a20927a83b31bb41d980d7270648240ec921c840f14fc3738373015a081c8d9888111161f5c3ac9224843b0ad41cd874d2591081e30580ad043a46ca05fc4870aca02fc15182a5053a00e4103891d0591081e6258bdb183630d40968bec83b30274103413b809e0fd2074c22120e100e601c811903b1039698b814f01c90386061851d036a06cc1ad80e901ca038409d403983b2126c0ec863d183600e461a42cb86e6132c0f842b784ee2fb212fcbff056a302a0ecc56503b10926232889283b3121c05f41d786f24ae20e4c34b2411039e19380e683470b443ad837482e713dc1ea414986662ffa095c36d099901361c8854b2406013208cc2a3021f018c046812a81c70ce40eb407f8d5e198c9fe4039a29e2fb45ed80bf123a038c0878c4d023205cc9e58277015a08041b7853d03e21f8c3f2830702921e1c3d681c9056e18c431781a5260a085c304803900fe1e4c0ec417386de4f2c13b8a1b063d046608c810f189a05cc13b836d279e286c2934173a5e60b2413b836d143609cc69b40e397b624741cb80bf021e09dc10081730a7a02b40718d79015a14846f3417382e609dc1b5833303ee07c43f18305063d05ce5e38d790a960e440d5832d1bce04f428b850881c71ba407184cf04ee0dbc0cd87870596069208ccb5125e63192087c1730e4a19f40878cbd18b2068c2289209243a0ecc9c180d716ce4e840ae86a70ba2338c08c850f1959046641c82490885043e0b9872502320e2c0878219a4120ecc9c180d7274212ea08cc7250cfa02bc9f2811918ca341413b82c904550466392867d015e4f9408c8b5118e648749c1815d0d4e20e43e587c30a36325208cc277043214f405681190fca0b240f84119833609dc3c381a505963acc71c8119241108665c4832d0455043e392825f021d05d61b8832d04324c1a05fc0bf1869039e3f1843a817f148c07380bf1b46369418b92631102436c0ba86871996094c1e98d9d0962353a18bc37706fa0dec6898b971c5631ea05fd14f1892) (q (ReplayFast.packedGroup 6 0xc7c6a48c6b08861e1c192412d87aa364c64084d91a3100862b2802080cf13b42ac883d1052441c018c6af0d662e32010c91d229e00845198b3880430d1c123815d00420c7c597402196ae2e345ce8b6d065a07c4006d0c10fc500161ea80050a2214cc29693bf16ea2d3424382bd07ea4e440e494ad17622ee4033914f004207443858b84800b0f542438005037a06fc006870b08a22a740188ad915ea2ba40e48b1900aa0d3a018c487000a06f400681bf08a22a7425284ed0e160f5401881c9229e00440a1802d08c60792018ca9d15a6118c571400d800a06fc0de8487001a04b40188af4825b155c0df81bd03360f5427684f9153a05e49c8825315c60f6c5568ad314fe2b0415a83790626122c57c411b958e1c2c58d8ae904920c5a006c485000a06fc0de819b090e0f54006838715b22c6c57a8b1727222a748a7870b158e0744574400d800a06fc0de819b090e0f54006811b27222a74252914f0e1600440a1802d066a2c8c5938acd03a2079208dc3db06522be42a8888121b6046a006c70b090e001400681bf037a0f6c57c8551051e046e86484b6800b121c0968451000a2a0c5d883f50a9e07245db84f5169a046c9eb8bb4800b04b4228870b090e0d0c002946d27ae0f54240801d07da0d3c23f4005a43a0574228870b000a03c4112c54f07aa156441e8829220e08940ff86b31715001690e815d000a08ae00e854f07da1acc1e8412d890e04b45dc8a8307ea4e445d884f5169a4e445d883a50aa20f545ba914f0e1606d45b18b8502ba12c435c8893112a11948a184bc82ef4e445d884f527222ec4115914f16c504b6243817727220d0c096870b272252b407883a504ae453c00881b502ba1abc883882b2286220c44a877d07fa2e2a12bd391295a0f545ab846b16f904b60bb9391090e04b4105c13301e22f041c2825705ca2e1a096c70b0a9e05dc9c8820b229e0044223849f0efa220486d812d09622d6a24fcbc904562daa223c1ff1799082e0bb800da7220e941ea86eb0a8e0e148a782b1088e4444294800d041505de24383db093e007425184fb262a0d4c0bc83d509020fb40bb81cf08fd05dea19868d02ed128e243849f003a094c1ea84810aaa0ab40f384a30e7e11fc34b93008947111c98a835307aa15542a387410e12452c2d58762893f121c076448194f207045b8447f97360704544447d865e1b82076c4ed07b61c2c076434f865e0d3a231c2b508c511ee197807e88d72f045e68b8d0d2e0cbc35982e088c70cbc0d14435856a068a215cc7708ca352a1fecbbf09622f321fac1bd03822e4a076c54f01da0fb69bd81bf038229ea1edc3db151606fc57e43db837a07045ce43d5858a0d1a1c3cb4d037a2aca1a3d14f00210cd65aa81bd15710b8643a94a2859f0b3c648405d80ba1ff49ab42c3830a4872149cfcd207613148264291815213220f2c1bd15d907563578c1080fb526c03e83fd05220fb20b3c54b236e0bfa038c07109c505561bf81d480cf14cc2968bb480ab13d407840218a660f52008c0670042004402a815481db0a3c25840558aca038c65a80e116ba14cc4358cd11466079466440118042019c0088abd01da00840338011194e0f6c033802100222af402a80ed837a2d6202ac067004200446539391195632a46288055196603b40b38cb106f613820b3c383074a11aa076c06700420044653847d00ab0e0c1d2843518a24e4465586ed0e16487404e81c927ae32941b38cb1195e1acc09b82c30c0a0cd4000401181da00441d292bd21ae4e44099833d00aa0b9c15093fb08fe2cac0b381bd158e2b3c2518abe82cf153c91881bd15962b3456284f50faa0a4a02ac16700aa14cc1d292bd272204cc38581bd159e2afc0f2c4f505c9059e02a83a5257a4e44099833d0e164874918834680ab0e9495e9391026601540b38b6d08fe13d41c34055874a0d22008cac100220b9c0f240118022334456081bd00aa2d72008cac103ca1554228801105ce0fd2076c0ed05c10d2e2588cb881db0d2c1d29391067a4b649fd80ed037a2a3a076cb6d06862d6c0768b6287ab14b45b1438785ca1c2c5ad434b874a4af49c88133000a1c2c96c8b2b243a0d1e0ae81bd159a2afc35983d5158d0b8656092d903cb06f45ae41558aca329a010c0210aca05540338bf680430554548802102aa0794215847a83cb0084130815500ce07941ed847a83cb3464688931b03ca032ca248d0f09da1564385883d281233fa010c15515220554033802106960b840f29391039203c40de82258a9e2d0c5bc8b7b09ea0892170c02102aa019c057834705c20e1a1a5c15500420d2c03393d703c90d2e010815500ce02bc9eb83479a2e317c88080071a1900860aa834708c611f4010838527220e940aa82b10e1600340078481037a0d2a240c6eb088e151c294820b89020d9c10585810955120634482c2804306f4010447d8aaa3ea40e6873888c70554231847b837a2cb2231c347074a0e0c231846ba5de1ccca0c817f0369118e0aa8007070d0fa60c19496870f2f44600910117f500865a18b7d16f600845bc434782aa019c68c83471a1a14bc3858d0f094633fa1a3c00703c904261c1883b021107960de8b7082ab05541d9938703c90c461788783273d027690483b327420274868939a83cb05541d9855508a20d1c1c383e9067a) (ReplayFast.packedGroup 6 0xc5409b82610f3a0bbc12c93ea818b001400a801100121c2c9c880f10a9e03140de829b167903160048aa303ca2a4a05bc747000900560d3814d020a031400a80b6834f0ec4041835b071a069c20481aa818b054c0a6810500f603120d0d4bf05420d740f54177a62e0bb40b68176806300c40d0417385020a1c5e741518456046a096c6af0d66355208cc0c3036503ae1ee8cd107363552004c48d10d600140758565025a002408c81bf1b0d046608c812d02a2154409680090a6606fc66180251132206c519834d0ab1054600481bf1b0904b600280eb0aca04b408c8172825b04640048533000a06fc6d58151123a355409681d082e713fc2a880090a6606740e681bf02e624746a882051969046608c80048013001408c800882e714bc27f82e480af12a402b4009800a002414f810e801300140138b31000a1234087827514662474435802702a208b40b98bcb177a00246064173800a054401380eb035214bc59c854f046e13cc2ac883d1092436c3f6817321922caa0d4c005004e05445d381a9175e12c45c1423797022e8c5af827f001108b6002844d0196073206ac4f101a908ae07f829084531c3c17e422586660b2a107c53707bd007e1c6801e81db0dac076420b8aa64bf2104c36b0a15081e1e980e283ff00446564033881e00ca0f5c38f28fd0776218825a839f1c9c0ee41cd839a06fc2438c14839b00140a8848717222eac0758b61035200944358bae835300140758b6104fe0dac44d87ed01da24745c14173973a0dac5b68b8d04fe03b20a8c0eb0021050e2a78236825b13fc2a7914700a9046e24b8b8282030544076c39510f102c63028ddc80cf01945884055865e1acc0b94023865e0ad4134401b82ba144a004c36b025900160028009015e114490e870b02ba001c00d80ed01a2153c1a3914f00464b7c445881b1b9601542ac40238a9e372c6738d6b056a0e6c0f5401b800a002490e815d24120ecc22880af0dda0f548a7809d01da034400d84ed0a9e14b42aa812f0d4e0f4200dc38306ce04dc23c939a801300140768067229e00440a180091b960734058855100360e949c880d10e1606d40ae8237004635aa00dc0670286453c004800501da073405881011b96004408d80d102da05e41768153003600fc0c881c10656366428a8d4a8203019c8a781430012001407681cd016204040d4939101a107360088b1b15662c245638b19073e073c26a8ae902f203420d4cc5519b6339c8d988810e16436c1a5411b80ce050c8a780090162040400883d50e16046c63b8c6f0d4a09f4096411b838236248808d988203070466340b19bd6325c6e6910119d101ce03983af0dd64bbc2a580b1072205349d9820906ce10cc116810080cf03b400283d500ce453c004811b01a24e440b6817905da054c00d803f067e06420bbc00f02a6037400d411b80221c2c27685510a5a15640ff883d21b612c49fe8cbe816b12c444a87550059002600280ed0286072c98b91370722152c9d9809b25de053499286eb07aa15540e680b5236e059c004866f255901ce0d4938d02ca01cc061406781da00140a1806702364e4498b82531b262bf46408cd1039644046d6411b81da0014068854f09da453c008811b0e1607fc2a78d7f005a44fc903411b800a03b40a1806701a2453c27686eb25de152c992913703960e440a693b30136073405a8afd030205f48db8229048a0ab2033c14301da00148a783b50022019c385811b03822b3c9fc93a515dd019e00892ef226e072c09e80a323da07040334143800e0012033cabb159e019c577411b83822c9a076c05f0009019e100827706d60cb428b81f105ae1f9434687ad27ba0bfa016c69508f900865ce84b116fd0016002802100ce1c2c0168387229e0044076819b037a06fc5848ae9158e2bd4100839b0392081c58c40eda29e0084016838700ce00145d28a8316c60fd488081c9176d00b60338451004200148a7801101da06f40df8143153a13b4252802d023607245668b0f066a10149eb8b22823713b40088143094a00b45568af315f62b04a36840515f103b6033921d02ba11443858021000a4fb41a180ed039203c49eb822481db48740ae84510e1608aa033c0050042034c1ea8067070e03b40cd81bd037e2b6457a9391153a453c08d40eda7da2e945dc8a8307ea02ac9c8817717622ed48a78b6322022edc385830e80cf00840028067229e1c2c0de80ed00224e4454e83a50416083c0da815d063e1364555420f80ca088a105c46315cd03b60df81bd07aa0f6c5568ad315e61ba48a7870b15822b8c1ee820e80cf008400293ed0492453c03380ed27220d0c10540ed87b62d7400e826702f22dfc17284f9091629fa033c021000a4fb4076870b074a153c0da815d00cd092601083b503820f6c53a914f14ee1c2c19c402190d600820f5c4f5065e1acc2ac81eb0611079627a834e804300840f281bf049215945198d94849307940df8021049215940cd83d51a1e453c48e8cc71a9610aca0342498aca366a0f2c021177228cc5d881e50aca2e4a0f2c3d516ea2d341b9914f123a2d8c5c28277025b0cb41634021800a4fb401081bf0aca0f5409681e50dd209248a79387146624741c98d8b18f233241078d4c849300441298d1083cb04b40e8ca331b4104b62a784ed025a0d1c48e824702ba))))) (q (q (q (ReplayFast.packedGroup 6 0x14590801b27f9008e0028013001a0b14385921d27ae353c0ae82c907360ad435983090f9221cc00291c11b2d006e44982991629004e0068013072e036a009c005001a1bcc00980510e721ebc57b4013800a003437982c50dda1c2c90e83b302ca004c07d81090706006c00a809d1bae18941b384390d66000200dc0051ac2440400a8c72802700143858af715d61acc084832f00764bec58a400d804a03e4385800d0046004c65f8ccf003633e41b28cfd0aa60354673401b8d660dac1968395051207dc1dd8cfd0fc6006c90e4013804a03e4385800d00460b1409f80af25de01341c9813d002600cc0fb855305120354672403386d633a467d8cc10d2a0a240804013858a331c6688cb50832333434a85532082177c009849519850096002800d19ea4c940578cf70aa6338c06a82b119950036012848f00460094006803300ea0184003827d03ee37f46518ddd0666181c055812a80eb001c03a40b981f20ffa03ad2ef029a0b14026913707221bac2a284bf00c2072c9d981b3013614a40b380df095500ce012848f006501362a29137264a1cc43ed92ad08be471a019c0250e1603e4006812d097e1b0c01182c502c24bbc89b93250286053405c80cb092a031c0618119009a0ab40f380fd1f9601d403b806b1fbe40947fc903100663caa0b0c73b0c52101c86741438e1612fc36180f9025a4bbc03082ad03ce072c06cc1b31f2e05f40838f2a801b00941b28023004a036413e8007243a48241f5816502ba02bc385807b02a649fc051800d1af631d42868d6481b3487490483eb01b2057405780f90e16354c63f839b056a0cbc359837304f2080418487cb0f9e1eb43dc91e50c56035c3958da905060f846c84137800e3632012c023004a04dc00283b506d60b1425f870b00fe0b241e487e30fce436c3aa81430aa6459a0a1c0051e0e379a09bc00506d60ed4162870b015e48746bb82c902ba1acc41c81058f9a1f9c1e440fb800a1082012c025000a03ec6258015000e0014977813d0722152c9d891ed284a04141d2873324ae05fc1e54105800a369c6cb81ed1b1903ee00280af27ae3692012c0050046000c986802501320142012c0050e1602bc90e8d7702ba0e6c15a832f0d660c246f287c910e600b2011c00500462b3456480af01f22b3c56380f51581008e012848f01f60094385810500c21c2c06284bf0d8603e40f382ad209a1cec0fb8022820b02bc90e8aed043e0574006c00d01d903ee01280f90e162b8c57d80af15fa2bd434a84f108f500960028b1f015e2c842a9826f004a2bda07ac55301a9036e00283b50de61d0c0018ac9163a09fc19983e3162903163578374816f0014605407f800a503a01dc0050fde1df429d8dc6804b001406a8b1480471c9c5928b1b25de04f410487e51042170c29a84831621007e81c818d202d004e66281ed198d0046002800315ed00261d1807e800b453c00f801100260704004800504c22a742a781bf02860354541401f8012001400981c1037e00ec00a8a8a80270d1c8a78013003e06f401283a50e1606d40ae800900462a4a012c1bd001200141308a9d09ea153c299803b0ab220fc41082d11635007e0028009002606f4560819d00760f6c1308a9d27fa224c41082d115e9004e8a780130022001400486f304c20314078401382862cf400f80050026008639980f480270014012801f0286004c2428b908027004c07f800504c2007407d81430aa200ec2978559107a436c3858020804b004c07f82612265007e00f81431679007e00980fb003e02dc8a7800501fe09840e880ff000a09842a8802516d22ef45d593fd09ea14bc1474025800a03fc1308011074a1c2c0da815d00462d6c5c38025170502de137801e804b18b429780da803f050c5cc8005004a007c0fd40258a5e07645c8401f802603ec31680ff000a098406d801c802703ec009802502c2004c05b801e81eb068419e8356803f03ec009801f004b073401280f5020a0c8c00241058012041409b8a9c820b002400892ef027a12cc57184b1112604144108af5286e170a0b0ca890aca2e6a009c0fb002605842b28a7282c303ec009801f801229f2009c01302c200245918551000a041400f826115e22c6456680d109da08120b0c013004b002457d401384de002457c8551000a032c1308af5286e03442768559107a436c01284b11582004c57140b78e6602da07dc1a900762cfa07ac28b000902261c28866803f001401d84ac8027001407a854b0dd6080c01d855507520afc04481af0ade03ec00f80130e81022607a854b04060e341d482bf07b20bbc0d7808903e603ec0b041d98076155416c41d184c60ac20d4c1a9039b0e9492681b501e6030c1d88004835300ec6d68301000900ee01d8346834f2bb43698ae68287005400241058196001201dc86b020a00ec3858451243a00740ae854f028607040df8a7b034e2a0a0a1c03b020a114400e854f243a0574385937b034e050c1fa8a82834f1acc8de882f0059050e0de846315e904160578104826f09840024105807600240028261020a007400a803b00121c2c09b81c1037e079453d413783ca4dea082c005026e00ec00481bf020904de01d800915f606f4082c01508fd031629881428077453c00880c50e520e9c1c282c500764e0c00485d124620c0c90e920903b2) (ReplayFast.packedGroup 6 0x1c2c435805c8173015406380b90732032c066870b085e35cc03c8cee819b032c1998399019a14fc0fa827f0e1610bc04e40cd819a22343f6820906d103363be8bb081970ccc1b583990d5e07dc7ed827f1126225444187550196154c06a842f19cd032e34986f70ca61b7a05cc005092202e2063c0550922031c00280bf0196043c64c40cb800a0e642a98fdb01aa224c44180cb28d23792065c005178a2f0c3f7849b2779031e00280b9817e043c632409d99c233bc1eb8cba80ab00142488038803f01545c68b6d177209fc00f405580aa082404dccc108c633a202ac7e50fce20843aa82d11ada01546da40939bea35f46f48463179500ee00480d1262e00ec98a4075802a002406880590a0615142b1807508a24c5c98a873b06a612649d8408580ee021203ac059090601d2042c29505ba419c36a90ba80ef1a3442382dd214e1b6c8344075802a016403a913728aa4c94244809280eb002406880590a0605b405c819680e705e40b68071867e065a02cc059001203440bc833e80b301c402c8075013901c602c800901a2114439e4059801203442a5839125de01cc0c6817f00e24ab48e3931903c216ac02c4071a5de01cc0bf818d226e05341c8800901a2032c3a080852866031c98c8179262e01dc0384085802a002406881cb262d01ce00480d1002a01cc95691c70b56078489b854b019a18542db81cb01360212066d2ed09dd01ce002801507220024068807308a205e498b80690e820b240e594330f1619ec04c40cb80121144068405980b24c3c3b1409d800a18a4074406980d200149dc4099809a405a040c005183501d60028149183501a60028af7156a09dc5644061800a360c581827d19ad01460288c3d0d262ff2028c6910d2a3002026c00522463132019c5df154100b600282cc803f00b443d80ec802300146058c4d068a30d2004d14f001100363a180108013002407c800d00124bdc0198ca700d232cc00f8cb1005e32a200fc03300124bdc0068ca7157a0134657828900c2007a019c00901f2002497b800d0e1601a403a86f300a20dc4019827d06e201740178a1b0662340a02ecd3502d6342a028c075001a0024034870b0a8a4bdc0758d191fb601744498c5f11061464028407580ea00340048069010209f438592f70132007c6a38d0923e20b0200fc4bf00121c2c00680690d864bdc977804d264a0534156801f0d5e01ec06c401f9a6a342c27886b30662007a04cc061001102061cb870b25ee2b7c5708ad1009a2b7403cc27f02e101d6004870b001a01a497b8d191a2e33fc977804d264a05346878d15283622548a18231041501a6385854525ee1bb4057921d24120ecc1b281fd002a05940f382ad0102001c244802902a61894034846f24fe3fd481691fd0096171c793801b204100ce00492f7001a2b84568803306622aa413b82c680bb0e340d580cd1a1d00ce00492f7001a2b7c2a2838d019606ac56b91bb15b204f429d86f909e246941074013a8161be2004c005001a12fc00481ff07124bcc93d92d919ea337c671870b197a1acc0b58ccb074a0cf4926808305ce0c1ca2f8c592336483430593ab00010026002800d0e160024009942500464b641738c35189a13545ed4023800a2ffa009c009001a487490483b300264f5c01190d706320aaa011d3d7002a008a009c0050766482490e80090de612fc009838925b249ec18c91fd23be027409781590252434482185cb0bae0864a1a874327a6122c03e8c2880270014004800d15b600546329101000e349a004c005001a00241d2801325e6312a009c005013234fa004c005097e003438580330d8601fc009800925e62c7c39e827d209a00541534009800a004c56d8d051a8234fc164827d058e34c41b684f100123192019c005001a1c2c37680af243a48241d98d3f1aee0c641c486b3013a0d9c1598349000a02bc69f921d24120c6464f839b02ba2c7c009833106da04141844025800a365a011c0050de6319456d82211a7a0804880944508b2349a009c0051b4a4bcc689400d80ba0094009854501f21c2c00686f300460d842758ce9198e32e42a9869306660f92012c00d0026008c019805d000e0e5c385802504fa07dc22b8dcc80bb003400a8013004603e416286f30c521a5c247873b055a079c8254033801a004c011870b01f203ac00a803300a303e40038d9b18ee13546c4403380261c2c07c84bf001a008c09686c3002a00ca01dc353276100ce16286f30c521a5c07c80332092123c0f34035865e0c12019c0f9091e0ab2012cb0915d22c6c29d832d0a29008e07c870b0de60b1490483b303fa0d9400a82ad03ce001c244808308de00a40a9927f23fa012c31486931e523fdc81790230b8e006e207805c80270014006801319c614dc34b870b197a0054359832f09e20b8462c4013800a003437982c5097e004c1da801b0e7a1c2c361807f05920cfc839401b80260034385801b000a09f490e815d076a0b1438582c907660e5c1bb86f307921f8c3e48007025e1a9c41c84571ac1006e00283b5058a0b2457586b306c62c52009c005001a008c00d801306ee1bcc16284bf033a009431482210e161b0c03f90cf03861e4487480330cee0f1403c90bb20de402c9248c4d09be30e2019c03520920fa40898f4e804b00146d38015073e31ec26a81368037)) (q (ReplayFast.packedGroup 6 0x2d141ce808708ba01e45a9401f969e005c3858b45056a0b1406c8b57039e05040ae9497036a2d1c1d7801f03ee50e453a4087802e03645ab817f169a1c2c2818b45016a2d3a00bc155229e098453a9439002e2d545a6853704c5005e5a0808701b22d5c0aa8b4707322d0c0bf86eb07161cc45a98079168a0eac0bc9393002e4e840db4261892205fa043c17f010e124453a408781fe05545a1817f04ce09845aa854307161c248a5869b16a62d1c06c8b5702fe120c8a7808716820ab4292426184ce2d4c06c8b5702fe120c8a782611695099e247817e84c705545a380d916ae0e640178691169e10941988179168909861e68b4082ab05fc5a1939101b22d5c5a78553292e05743578267168a055439b8b5304c603645ab90c904c1099e9c880d916ae2d3c3578553292e05742588263912a450c8de8b4c84c3453c5a040d982fe036413092e51685098606c9391169e073c0bf80d900b62d540e286a7169a14dc8e084230fdd073e197870b168903665a383b302fe49a43858b45262a0cc406c8b550e4e427406b850727a60b0c0e79291075a2d2206cc3b3262a2d3c38580d884bf0d54105419d833a096e0ab80cc84ab453c0d4424f874a4af2126c255014e2d82110c065014e2eba058c2cf0442181c058422188d2376a0e1c24d24ce08640e186070441055e9c8815684871d1c0014171848604fa0abc565026f0024068412981021c2c1204127810204860dd80cc821f0cc48324063821e02fc715829705461594243891d048e018c914815700721d0c13a8127091a04842f681c71f0e3ef48028fa7033e06340b8812902c604dc1b8824f226908261b890ac83f3105c21688310411005e375838b27260eac13685430b0215e42fb85fb0d7e525429491b709560ae400b81f88397072c12d8d4304be0bec68a425f876a097c5bc805f00e9097e12f8d39037628cc56e425f833a0ed425f801f03762b7212dc1cb04b62b7407c8b7904be06ec68a425f84be072c12d80f906a234cc9c894970e5e34e40ae826084bf34cc12f8d15272234e40e5949702ba493412d80f906a211e406b826189be351212fc1cb04b62b7407c81bb16f103e607c80da84b734cc12d8d150e16341c12f8b7904e605ac69c425f84b634540ce8a33003d096e0e59391292e03e469c815d16f234cc26d886b1a890016002825e817f001405f4039800a00e212cc00509cd095e002843e838f00140e34003800a000a124c0051bad091600293a8848300149e54237800a4eba118c00515d508b60028ac88457001462c4221800a2c7210fc0051bf108660028b0a841300142804205800a3562101c0051a9d07f60028d7683f700146d741f5800a359a0f9c0051bc907b60028de683d700146db41e5800a36720f0c0051b4907660028d8c83af00146c141d1800a31920e6c0051a25072e0028d3c8387001455a41c1800a31ca0dfc005191906f60028c7a8363001464a41af800a31020d4c00517d906860028bda831b0014625417f800a2d420b8c005172d059e0028ba082c700145d44161800a2eca0acc005150905460028c4c8297001461a4149800a31220a1c005153d04fe0028c28826f00145b3412f800a332a095c0051ba904a60028bc2823300146f14113800a36f2084c0051bf504160028b20820300146dd40fd800a36fa07dc005160503b60028d1e81d7001466b40e9800a321204bc097022e51ea06dc54521ee01d206ac6b10bbe197a065c48322e9031e12a8ac4817302e459480ab166902e605380a917ad027607f815081370d4c0b14093800a332c0dd8b6680bb00145c481bb1a9d01560028750805b00145e381bb1b4d007e0028055003e124401c8d37177637bc1999115110222343e487ed03e233ac1e986f5036235bc03f9492803f21ac002801f0072015439e842f000a02fc01c82b70059007e435842f0e16015402e8093050a07dc24e801e81271c2c04e809b03ee1284049409b885e09dc04d842f0aa603542508ce4813b10bc04e827703ee12845e5409d96da03d45b1405d8e1610bc02a836d00ba0a1404e8487294e0db405c8d0b196634b421d87e903ad02e6142836d1fb6286c44983310f5a32940eb8d00813b2df41608b6e80bb10bc38584a106da341c6578d4504ee0b0202ac0c70172015402e886b1bed017602a805d0196031c217870b07820ccc06d853f03ea09fc04e40db96ca09fc19983e31761031e06380cb00ba02e402a870b085e03a443580da81d3052c199836b179a2e2c5b5921d0d660ad421d815d26520c22063c86b018d03665a6816b1689031e373805d0172031c0cd91151102221c44688230fda0b44385842f01b1031e05c870b018d032e02e80b900aa032c00280e91be612846f740e9800a3104373833306d603a40cd9115110222343e487ed094237d4385842f243a35c41e08ced02ba0ad4230824101d903a62508bbc8197001402a80cb1896032c05c8055094221ac6fe40db9afe118c6f540cb80ba02e40659115110e208c16880db01bf001461c40db81964454443882305a222343f688810f92066c373870b085e128406c8d69243a1acca4940d98f920ccc1b58ce91ada529c8cb86b30ad1032e06580cd800a2cea065c70b09422ed40b58c0c818f2ee40b58b8c80bb02e402a805d10d6351a02ec0b900ba21ac69d405d8172) (ReplayFast.packedGroup 6 0x18425080f2810f017c043806180c203ec0dd8b330012005c0f5406180722474602803510d603f201ac399076a0cc401a80b5022603ec0dd8b33023a002487b801d03f614ac1298061088102d601a80b5166606ec5828b01076a00bc04e40b5806a021e97b811c806b0bdc1cc83b5027e10bc043803502122ccc7df80b5044a139429b8c82816b10bc13980b4821314fca3484e51466335201ac36b085e336411280351b66321c3e080150a362cca043c0871a42346c0178a331a39021e043870f021104761da80748237047485e811b219d047608e86cb0dae42ca08ed0bf0d9a42a208dc6d1216102d666c8cd3016a3352084cc2d184a30bc0178c2681e7009c5198108818f015c5d280a71911018e1ca83991ab90016064801500c6031c0668023272204cc002870b0e52487405b818d02ba1acc197817507360952002d14f00c606a40a880c900461c2c002839f018e4e4409980b7096222543e686b9074a06d40ae832f061103be8a781fe819307bc07193950192031c03193910266508412a80f3054205249f88150819302dc00a80630286508412a839b2412031c39482a1029209d49c88133067a0e0435980cd031a066c373837d02360ac407781db27a20bac34682b321e2220444487d70eae092ca0083c3027e052c04780c90621046e00a80c70e5206340668255073648740ae9209067a0e0415880ef03b64f44175868d05660c2c87840f383de038c00a80c701e61ca44498883019a063434180de81e74e44031807f2842031c0a883bf0266154c44a914301be4fbc8de40e7811e0ac2063c24300c6050a055c25903b101be1b8837b037900860c680c70292039c03780210292031c0c680e700de0054093406f81e6008c037873304aa06740d08385029602ac05b80ff01a603340cd941927220e940e4832b00fe1b0c71a93ef0439037606e81bc820b085c23087aa81e703cc399824e81e74bcc09340e7890a0522072c1610376009206ec1bb003d01a607f806881ab07640dd8162818f063401c814280d3015c03481be8153005c54e409d802e007204cd2b704a9022e34884f1249501ce2b982e880e3150c01c406f81fe01d4093406980d20864056815880d302ac053816280cf0834110806680b30fc49ad811c80af02a4055801e809309e40d04017a72228cc00b85030092014e02c817e809301a49c882531466005c27585030a0a11440bc805700a64c541a9835b262e053c07782f300f6012493d812680d3005c2818a330285015e0948257045a041411880fb01aa2a82029d31506ba0d4c98b817908a24e4451980170a0604a4129816d08e611dc02b805326321e2c274851d094e1d8c03785b3229619ec11a8069067e0262029c057090a005c9a5931506a60d6c98b85050a0628cc0b69391029e03bc979807b0066063c171805301a6048c0a14057890a005c9a5931708ee4c541a9835b02f21144282850302da4e4439e943f0c5213a407784a710b61a740c785a502e100ce22d8190802f005c2448056802f01cc02b8177262e120c38581ad1466094c0b69391091e1d2c03d803301ba005a019c0ef008201c200bc5ed27220abc98b931506ba0d4c228870b02da12fc0c9840127320cfc11982c517a600cc04580171ec63d547b08f5f095e07e200bc01715fd022e045801700ce2a840dc80c6802f06ec00b82210156093407380e4806717b40198b8103762b92019c08b023602740cf80331f59022e7b18f61082e3d7a039c16d00ae4c5c079931506b605dc24181ad272201cc0c992db012e022c0e3cc13038e305460b84fd07ce09ac59841c7982a305c1f384fd1ee501ce3859391262e03bc0b68071262e05b4020874b00f5015e5199391038e016498b80f300e6073c020807b00ae287a0e7c179038e05b49c8833f032901ce9c88073038f071c0b6931701de064a0e3d317029e01ec01f927b272228cc0bf41ad88a205b421e931701e601ec02b817903d211b41fb417f824e050a091c123024d04b6246812c82f708cca35809a81cf0db40734175816e008c002875d22290406013810082cf06b482e4155889e1acc0ea412b8922018a084c1091b7103960b381cb02aa363c0bd812b01ca05d2095c15502f6363c095850302e90556095816703964bdc0aa8baa82f72a84095816703964bdc5d581bb1b1d059e0958167076a05fc55080db02f505fe51981671ba204240b38aa1001205ee0dd8baa82eb04246e841679b1e4e446c781670e16358a0b3cdd102ae2eac2318dc882ab04ac19e92e506fe376ca4b94192722057439a8dd11bb2136c6e441098922042208cc25f1fb5042601c8119043e21ac017810882a7150c0bd412d8c96124401c856510d6018c243873f049218940e384d681d708a40968da0804f1244013914f01d5009e01c8113123a08141cd815302ce055c0eb827f004e03a4100860502ea0384076402782a6009c0b341538aca00e4089837d03362474102839b0dce075c13f806301d20804190883711021edc19387d701fa0be412892088017002c2a281df02a60a3206cc3f9273502d6661816b196d021e28180e4803f005c06c8b5702fe1c2c5a2801f04a62d040438b55016a2d4c24c8b4b0a76139205ac01f27222d1c3858b4504a62d0406c8b5700f30e7403c4087803e4e445a38253168203645ab817f0e16))) (q (q (ReplayFast.packedGroup 6 0xdf4008802d01ca017400b801300390046228886b028600449eb80750c961c2c01080cd025206ec0128203006e0792008c3b3013e4f5c0a1921d241200ec18c8010807704a40a180cd0e16114407280550376080c07880378d66022a01ac72f27e9000606e862500010066283941c801700dc01a4007800e017c00a85450076002c93f81ab017602cc061801880bf017c0ab80150022050a098d24d24123dbc113873a825f157c21b412b9e7e006c83c4127a13242140798f48824704c49a9406f892201ba08fd14f010d04661b7836d003d045e03381010dc502de07f8099816e0262026c0a7040209ec2134039809a00e4076811320510456361807f1ecd04160828f9b1f3e03b47d24105820a3e640898fa0820b03a407c8f9c81d7024489340e181c23dfc7bd80e91ee903860708f7301da3de2070c0f902263dc2025c04b08ce474a008c07525b2004206fc27517a63db49cc93f6811b023407c80e92109023685380ed21010126024848f011a453c064c0ff08a60112046d14f011a05cc5f7827917b90236024949702ba03fc17d939101e20e9413a94210e1603248a783810e320f1c19580df17c62cac5f88bf3011a2f9206fc2810396303418e8c4e8093453c0248005048901268a7804904f206a2024d14f009208aa018c0eb037600c2068cfdb0052224c09e888309a2035c38140bf82b602fc82b84c720c902fe2618166816f0a9405b848f028502de247807d81a201f405f83770dce0954150827503420804385825b016e066c053810481a3095415081a1040201f405f83770dce1c2c12d80b7033614fc05384610f0a22040d282d5294502fe01183a50cf64af203ec64b00f902ae2a2800911220342037c06f040e02fa037c487017e04ac13a8115022e01bc06f81d9037a182c8d9914f111204bc3d882010436038405540df8482045c13a80df0a6e04b40a4829d046e110208bc12d00410456152812d0291035e1be837b003d033e90e80d72706482405a91d081230fa4007408180ce2a82038c35d02f5013680f902b01d240d201cd01d01f2406a007c0390306013406d8183007201340d9800f0101011660e8a9505022f9a007c189031e060c01c81b5075e0114047803f090601c400781c680e3123c043400f8312063c0c18039009a06d41d781b3002e007401f8043001e1c2c1af835d06a60d6c90e8233151a0ffc17986c301221a6403884ab02290246247873b052502062448f6c809b047c0d940398e16060c01c833f0656020405b8395048e045a01cc183000a0cf40d080230072050c0ce80cd014e02440c680210c960a1c0018729078a01349c892570d86033c7b34091819a02dc9c8921d035e0544046c39d28d100e619e8023031e02440468039031a1a4c08c80cd23f20fcc0a5862901be009c084907e823300e40c6853f067a008c3498005034202dc0c194a31102436c9c8921d035e12c40a8411780ee06341da8143024e4e3487b82450a56110406f401b8836006a089c4170035042627e801a820313dc00d40fd882a006a07dc413003503e6208801a81e7103c00d40ed881a006a074c40b0035038e20e801a80cf177c00d402989e200a2032c06500cd004e29b801281bb17fc0e140d587320462005c14d0015033e08b8336819303fc07c407581fe01d205ac4dd05e902960a98076813f033c03b405b803a016c078409386fa1b9c1088836810f0aa409582ae806f00dc26184c11f9500d67e38037098a40c2014c2db041e1a4429b834110463d32008c0ff002200a4004801701e1004600880dd002200d407f80290022015488080d48023068407f8029272203c412a823f010e192ca17807d01c60042043d42104aa08fc2b5407d8e160082033c067192101ee09a8139032501de01c802880e301c42a1802880c7031454e406180fa006a014c70b0052095201ad14f012500a6979817f047e1bcc010864b01920aaca10402787ce006e00d80351825004e348801280374e44385813f045e006c60282b5065e01dc09f8c2f05f6525c1698026803701dc09f806300c22ccc1d282fb0e16525c92692bd004e05740b28d1b1a4218a42cb84db0a7213c42528c2f21e242c48be846f110e0b0c05290a3104601ec7a8900d0b8e12d4014801a80ef123c09f40638e16301403187350e5203f4030939103d612c44498821166601dc07682d103f501de03187350072001439980992841018e0308b330e16018c39b864b004214fc1be872d01fa30149c881eb00261a440fd40638e1630149c8802700c6044c39794971b86057425888952286082c6d94063a722009c3858c0500c22ccc1be853f00c61cbca4b8c2f02ba0e7400984db010e320c400833d06fe1a34a4b81650e5e0e94109924d272200ac9e885ed01860d6403b809f06ce157415d402781e2009c6dc408780c22ccc7ed84db1126220c41b8db080c70184599837d0292018c0808605106e050c44480a70f6247dc12a4063800a03a2030c06102ae017c06d4061806a055c0eb4035806a21ac030870b180a00d422883b501b6007459981bb00c62c140b58b0080c71c2c60283b3019e2b542318b00806b005c3858c05010e2ccc0dd80b5160e00d4358833100c60dbc1da801d0d863f6c50d889b0fda03cc550914f227103ce030845d0fb61cc4557907303e24f4c1d78ac2816b) (ReplayFast.packedGroup 6 0x3d9c0528f64800b005c006802301220f3c099805b00ba04dc012807f07020fbc4338005076e1b0c042407f805a019406380d70052137c09e815d015901ce0068017004602441e7805b026e01cc024804301620e0409280a080873d9c7b086d51eb90036055807f001a0cec18d80950332048c0cb400d801a00bc0558017275601541f8400d811a01fc00b8077014e0154011800d0086012403140ab811a029c010407f80aa01fc053c477249901fe00b802f011a0084053804d01820fc403f819906764eac08d40a7805e023401080170106014c1e2819902764bac0398084811b015402fc0250bd9015e2788b1a8003017402f8077000100b6016808d00ae029c5d6408d805a015c6474071811a02ac83c81132131010e03880428167040c08240b181724d3204fc09f024d02be02591f508e2134c21b40ad804e0652055c08d2125027e09580ed01fa3cda038c0711e7e03e47a4407181f6038c84c400d80e2027c07d800c813f3c8407c8f248037006c04f80ed01fa3ce204fcf4b01e6421a049c70b02a9022e09b870b0061007e337801e80e340d479180fd2051010e7a290a701fa424a020c101214d00f6049809e803f007c99c80170bda013c010847708e206cc045816502d215ea00fc0230bda013c00f803d0122100c05a8084803f007c239808a803f17b4225804f007a01040be80910806051400f8085002e02aa020c4710115007e048878100860bc407585ed229e06dc0438071003d00f6048804f032a010401e81b28157016c02e80730c3d02a613f8a8e80e30d4c03840318062018a052c6af0161028e31491bb028d024e049906101d2414a049c3fb01da024a04fd059209e044c82b40999f6a3ec40768fba8127414407c904e800b19ac002400383a6000a00dc01b000500d601a8002811704bc00140898262000a00cc0190005020e13880028103036c001407f8196000a03ec41f000501de0e2800280eb4b94001406fa3de000a034d17d00050186281800280bf1cdc001405d8e6a000a02dc72f00050156244800280a7158c001404f8ac2000a026c55f0005012e2ad8002807f1514001403b8a86000a01bc541000500be24180028003018c00040278a0e000a012c48f0005008e2488002804311140304007874243644334005847248da001c003028604b424981488007000c003807d00420014024870b27220e94012807f0d86008c0418485007e01a47b3402580064f5c0034023800e4e4438580050092000c03e80ff00fe1b0c795810d1ece1214069402182ae001a006c0e32055001e00180ff000d000e01181570046001405b80030046022401040038046000c0108729000a03fc00680d300d20124013939102290086011800501fe003406980690092189412480271ec90036011802f006e003419d83a1004900360668023000a003400180ff038207d40109391044604ca01bc0cd0046003400180ff056a0cbc1d29391036a04cc0ae81a3028207b2017c0cd004600140068003029203fc394870b2722453c09981a9005e05240fe804d038100be0cd82b508c60e6c0f98093036100960118005016e078a011c2570e1600bc101800d058a01d4066802508c611440f2400d805e03fc01186f3001a00dc011802f0292073400281d10076033402680ee807700bc0ab81cc804700bc011807703c200de0028027284100be00183b50e8601dc07f811d0241009e0378098803f079c01c40138286007c57982fb161e055c540837d0e16014c9c88ae716222a740098b08803f0ed40138b11003e2b5c00b801d005e2c3c3858ae7065a0ad40258141006e2b12017c02716220ed400b802f0039007e0138b1102861c2c573803b009e2a74281825308ba007a027cb09028600ec0138b11233e22543aa870b15ce0cc406a86e102ba1a340da80a5075e1cc400fc01f158900ee58780271622005c078802f805e2c22013c0270075012e0138b11028601e41128aa10fb62ac2013c3b30286009c5588265161e4c5402a805a804f012c55083b3004e2b5c04f804e80ab05ac58440538286074c0278ab107664c5409b8a810e162b9c02d838125ca00d456b832b086a2c22027c14307664c5409b8a810e162b9c02d804f15e64b9456b84631611013e1d99315026e2a04587870b15ce0e540258aa106620c82025c3650285009e02580271502013c5878321065a00ea027c1d30285012e1ca803b8e162b9a013c0af02de2c3a00dc4911e8202ac025803b20f6006c84d80270bd9012e0248107021a40cc7d18f7d009641ec00d82df2135009e01d907b09322a640138a9a807700ec84d848322e100ee186933923923fac7be909f042a0024869803b009e46247dc403b87e612640404009801202a200fc0791541002600f8aad156600ec1d28008807700ec55d81430e6a2ae4068834109c1002600492bd155100ee0048aa925ca050a00fc01f15721c2c555816b1565007e00f870b1555007e00f8aa9066200ec55d919f112a450c02a8053075e06d40ae820b156501561da80db0285014e1da811917a6286a01dc3b3013d007e004814301b6007c3858aab08c62aca01bc15d27190026004801f006e2ae488a888710460b44559403785f6050a016cb0f151202b455c40218286028c05391410199004681980ed204d001e029870b0286001c066807700aa)) (q (ReplayFast.packedGroup 5 0x3c8a78aa5004a008c22a802f00262a84001802907761f94441926300462a940018aa2801f0ed4007402d805a00ca007d14f001d00ce0128023076a0204550801100f2453c563402d805a008c1da887321b6467c04e402d804a008c550802d00aa019a016c02315261ac43718055021100a60118448804f05b400a4021804a022200dc03b00b100660028198801f00940074015800a001c0cb401180462ba46a581bb1709003e0648023154202a4022400b800a008c00580010039002e080800b013200340118137002200340108091007a0ee40118001026e001c036800e802300840858111020a03840178096801f29f40cf92a101c1002e0058020801b00040068025023d003601c804f207a00e40278010801705f400340058046013c0178005001a060400792ef0076009c000802b001601840ee870b019e02bc01886c3013d003e027870b0046009c01780010102012c007800d030e00ac030801501820fc400c93ab00a2033c01890ce802b002c01380250bda006a007c00d004e02ba006c027004a17b400080610046002c013870b243a06cc9c681b501161b0c23b835306ba027c0278023004e000401291c926720c3411d82ad03ce4132005c185000f091c01781b3036a0d4c003803f002a4ec2003d38d036606d490e870b000e000402a809d003e000425f808b0d86025c1ae83530002009404380df013602c47b34007a71a008c0008025010e003c00b801d0e1648740da81b3274e0d6c1a9835d000e014c037818b01be1b0c019815f17ea300c60880f5180d001e0d9806b0e164874000800f002e0074025819525a210a43618001004a021c05f800b07720112000c001009e00948a780070aca52da003c001030e525a002c02700bd000602a800505be0002002c017000a49349e0800d004611dc0358017000a08f40498070800b00140008017001a008c09b809100d2020c01a847504ba00dc1c080d3000e199c07084790165001e0118025011e03dc15540058e16000400b800d00460244012802f00fa0014034807700ea00d431f825d27560e0431080dd014500163858017001a008c54e802515420004361806304ba039c00340018e1600340118005002e02441e7802f00020e049f9400180b61b0c000400780ce0102002c02f000a005c0068023026e025c9264005802e00340118091079e04cc002801f07de001c385807e800f005c006802301220f3c099805b00ba04dc016806501ae031c01480bd09bd0016006801701220f3c02d8073000a001c36180490085001e0068091079e0174012831b0c523dac91c9345000d01fe02e80250c4a016c00b86c30092) (q (ReplayFast.packedGroup 4 0x1340008055001100060018001005e00140268055000d0016000870b0d86002c0068005002242ca006c0230115000e02480028017008c00e4007804a001402980090e76001c23984711ede006c02f800c800f00140158529001612ac0b2800700f5002e012800500a6007c2b9918107e217b40108477001500260159209243a11cc23c816501b1000e0008023152a008c0128aa100060e6400483310d62005c54e8fdb004e2252004c0230e162a4a001c0230e16000c8a784548007008c385800915de000c2288a9d004a008c385802f1542069c443882300262bb430180150a7a003c0028ae90d220062004c00900460ed404e802500460cc400a836f0e162a84062914f00522b3a004c0230012114454e8003229e009401186b3066200541b78aa1159a00a621d87e7004f1d5402a8116801300940118451153a1acc90e815d066200bc00980150a7a003c55086030da60c84104816b1102002413a827f0f920c2485b82b3004e12e4563402780462b6200cc025221213c40cf8f83246a3e0200ac023076a0204539401180aa0402007c02500460ed4040802f15421c2c0078015004e057454e8019077a482401480d5002201e45634019808e025c00c402980462a741da8081000a2bbc01886c300ae043a007c0230e160ed4040832b005a) (ReplayFast.packedGroup 0 0x2e000490483b32912)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31391 : (runProg 6 (evenMask 217) (s31391,get4 s31391 0) p31391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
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
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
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
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 58] [60] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 58] [12] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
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
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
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
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h60 h64 h76 h79 h80 h84 h103 h104 h106 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s31391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z7599,(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R Z4564 u106 106),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1791 u39 39),(R (R Z5350 u20 20) u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2743,Z5956,Z2743,Z2743⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),Z3873,Z7752,(R (R Z162 u12 12) u20 20)⟩,⟨Z1211,Z4759,Z1211,Z1211⟩,⟨(R u104 (R u103 Z2057 103) 104),Z5463,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u113 Z2927 113),Z6384,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z354,Z4142,Z354,Z354⟩,⟨Z1375,(R Z4861 u106 106),Z1375,Z1375⟩,⟨(R Z2264 u12 12),Z5589,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3196,(R Z6672 u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z595 76),Z4362,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1528 93),Z5128,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),Z5711,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3424,Z7017,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,Z7647,(R u65 Z30 65)⟩,⟨Z1124,Z4606,Z1124,Z1124⟩,⟨(R u104 Z1845 104),(R (R Z5372 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2782,(R Z6028 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R Z244 u77 77),Z3979,Z7794,(R Z244 u77 77)⟩,⟨Z1242,(R (R Z4795 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u104 Z2076 104),Z5505,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6456,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u104 Z389 104),Z4174,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1408,Z4897,Z1408,Z1408⟩,⟨(R u109 Z2316 109),Z5615,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3261 u111 111),Z6820,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u16 Z684 16),Z4426,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u93 Z1580 93),Z5152,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2532 49),Z5742,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,Z7139,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,Z7680,(R u65 Z63 65)⟩,⟨Z1149,(R Z4670 u106 106),Z1149,Z1149⟩,⟨(R u104 Z1863 104),(R (R Z5403 u20 20) u84 84),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u103 Z2829 103),Z6144,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z288,Z4007,Z7844,Z288⟩,⟨(R u93 Z1293 93),Z4815,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2197,Z5531,Z2197,Z2197⟩,⟨(R Z3047 u124 124),Z6520,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z476,(R (R Z4272 u20 20) u84 84),Z476,Z476⟩,⟨(R u29 Z1468 29),Z5088,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2357 109),Z5646,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3315 u124 124),(R Z6855 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u16 Z797 16),Z4475,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1645,Z5182,Z1645,Z1645⟩,⟨(R u49 Z2588 49),Z5784,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3563,(R Z7289 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,Z7712,(R u1 Z100 1)⟩,⟨Z1184,Z4707,Z1184,Z1184⟩,⟨Z1957,Z5434,Z1957,Z1957⟩,⟨(R u104 Z2872 104),Z6244,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R (R Z324 u15 15) u39 39),Z4042,(R (R Z324 u15 15) u39 39),(R (R Z324 u15 15) u39 39)⟩,⟨Z1347,Z4837,Z1347,Z1347⟩,⟨(R Z2236 u111 111),(R Z5566 u106 106),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R u60 Z3075 60) u64 64),Z6584,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R (R Z4310 u20 20) u84 84),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,⟨(R u93 Z1493 93),Z5106,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u104 Z2478 104),Z5675,(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3352,Z6975,Z3352,Z3352⟩⟩,⟨⟨(R Z931 u84 84),(R Z4528 u106 106),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5326 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2651 u20 20),(R Z5841 u106 106),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3613,(R Z7511 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3652,(R Z7626 u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1082 93),Z4576,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1818,(R (R Z5357 u20 20) u84 84),Z1818,Z1818⟩,⟨Z2753,Z5976,Z2753,Z2753⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3877,Z7761,(R (R Z167 u12 12) u20 20)⟩,⟨Z1221,Z4766,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5474 u106 106),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2939 113),Z6404,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z359,Z4147,Z359,Z359⟩,⟨Z1383,(R Z4869 u106 106),Z1383,Z1383⟩,⟨(R (R Z2289 u106 106) u124 124),Z5596,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3207,Z6683,Z3207,Z3207⟩⟩,⟨⟨(R u76 Z605 76),Z4374,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1532 93),Z5133,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2519 113),(R Z5718 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3454,Z7027,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7653,Z35⟩,⟨Z1134,Z4615,Z1134,Z1134⟩,⟨(R u104 Z1851 104),(R (R Z5377 u20 20) u84 84),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2786,Z6068,Z2786,Z2786⟩⟩,⟨⟨Z262,Z3990,(R Z7822 u64 64),Z262⟩,⟨(R Z1249 u84 84),Z4800,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u109 Z2122 109),(R Z5514 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3000 60),Z6476,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u104 Z398 104),Z4183,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1412,(R (R Z5073 u20 20) u84 84),Z1412,Z1412⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),Z5621,(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,⟨Z3294,Z6826,Z3294,Z3294⟩⟩,⟨⟨(R (R Z719 u77 77) u80 80),(R Z4443 u106 106),(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5160,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2552 113),Z5748,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3506,Z7165,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,Z7685,(R u65 Z67 65)⟩,⟨Z1160,Z4678,Z1160,Z1160⟩,⟨(R u109 Z1906 109),(R (R Z5408 u20 20) u84 84),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2835,(R Z6168 u64 64),Z2835,Z2835⟩⟩,⟨⟨Z292,Z4016,(R Z7848 u64 64),Z292⟩,⟨Z1310,Z4821,Z1310,Z1310⟩,⟨Z2210,Z5536,Z2210,Z2210⟩,⟨Z3051,Z6533,Z3051,Z3051⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4278 u20 20) u84 84),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1473 29),Z5092,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2364 109),Z5654,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3319,Z6872,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4495,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1654,Z5188,Z1654,Z1654⟩,⟨(R u113 Z2602 113),(R Z5798 u106 106),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3572,Z7336,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,Z7721,(R u1 Z104 1)⟩,⟨Z1192,Z4718,Z1192,Z1192⟩,⟨(R u104 Z1966 104),Z5441,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2876 104),Z6272,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R u79 Z331 79),Z4047,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1353,(R Z4842 u106 106),Z1353,Z1353⟩,⟨(R Z2241 u111 111),(R Z5571 u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6600 u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4326,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1500,Z5111,Z1500,Z1500⟩,⟨(R u49 Z2493 49),(R Z5689 u106 106),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3372,(R Z6981 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z936,Z4535,Z936,Z936⟩,⟨Z1734,(R (R Z5330 u20 20) u84 84),Z1734,Z1734⟩,⟨(R Z2677 u84 84),(R Z5849 u106 106),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3617,Z7533,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,Z7634,(R u65 Z22 65)⟩,⟨Z1108,Z4588,Z1108,Z1108⟩,⟨Z1826,(R (R Z5362 u20 20) u84 84),Z1826,Z1826⟩,⟨Z2769,Z5992,Z2769,Z2769⟩⟩,⟨⟨(R u76 Z185 76),Z3881,Z7779,(R u76 Z185 76)⟩,⟨(R Z1226 u20 20),(R (R Z4786 u20 20) u84 84),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5480,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u60 Z2958 60),Z6424,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u16 Z367 16),Z4155,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1394,Z4875,Z1394,Z1394⟩,⟨(R u45 Z2301 45),Z5602,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3232 u64 64),Z6696,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4383,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1536 93),Z5139,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2524 49),Z5723,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3469,(R Z7035 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,Z7658,(R u1 Z39 1)⟩,⟨Z1140,(R Z4652 u106 106),Z1140,Z1140⟩,⟨(R u104 Z1855 104),(R (R (R Z5383 u20 20) u84 84) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2805,Z6088,Z2805,Z2805⟩⟩,⟨⟨Z270,Z3995,(R Z7831 u64 64),Z270⟩,⟨(R Z1253 u84 84),Z4804,(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2152,Z5519,Z2152,Z2152⟩,⟨(R u60 Z3006 60),Z6488,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4188,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u60 Z1420 60),(R (R Z5077 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u45 Z2332 45),(R Z5633 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3304,Z6839,Z3304,Z3304⟩⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z4451,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u93 Z1594 93),(R Z5172 u106 106),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2556 113),(R Z5770 u106 106),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7250,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,Z7690,(R u65 Z71 65)⟩,⟨Z1169,Z4690,Z1169,Z1169⟩,⟨Z1943,Z5418,Z1943,Z1943⟩,⟨Z2847,Z6192,Z2847,Z2847⟩⟩,⟨⟨Z296,Z4026,Z296,Z296⟩,⟨Z1322,Z4826,Z1322,Z1322⟩,⟨Z2217,Z5541,Z2217,Z2217⟩,⟨(R u60 Z3060 60),Z6548,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z491,(R (R Z4290 u20 20) u84 84),Z491,Z491⟩,⟨(R u29 Z1483 29),Z5097,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2385 45),Z5659,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R Z6882 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4512,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1658 u80 80),(R (R Z5314 u20 20) u84 84),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u113 Z2612 113),Z5803,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3578,Z7346,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7731 u64 64),(R u65 Z118 65)⟩,⟨Z1198,Z4731,Z1198,Z1198⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5448,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2881,(R Z6292 u64 64),Z2881,Z2881⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4128 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1357,Z4849,Z1357,Z1357⟩,⟨(R u60 Z2245 60),Z5576,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6644,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u79 Z550 79),Z4334,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1504 29),Z5116,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2507 113),Z5694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,Z6992,Z3382,Z3382⟩⟩,⟨⟨Z962,Z4547,Z962,Z962⟩,⟨(R Z1759 u106 106),(R (R Z5338 u20 20) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2682 49),Z5856,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3632,(R Z7565 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R Z7642 u64 64),(R u65 Z26 65)⟩,⟨Z1117,Z4599,Z1117,Z1117⟩,⟨Z1833,(R (R Z5367 u20 20) u84 84),Z1833,Z1833⟩,⟨Z2776,Z6012,Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7785,(R u65 Z226 65)⟩,⟨Z1235,(R (R Z4790 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u104 Z2070 104),Z5494,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2979,Z6440,Z2979,Z2979⟩⟩,⟨⟨Z382,Z4167,Z382,Z382⟩,⟨Z1402,(R Z4887 u106 106),Z1402,Z1402⟩,⟨(R u45 Z2310 45),Z5607,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3237,(R Z6712 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z4406,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1557 29),Z5144,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),(R Z5736 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3493,Z7128,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,Z7671,(R u1 Z43 1)⟩,⟨Z1145,(R Z4658 u106 106),Z1145,Z1145⟩,⟨Z1859,(R (R (R Z5398 u20 20) u84 84) u106 106),Z1859,Z1859⟩,⟨(R u103 Z2819 103),(R Z6099 u64 64),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z282,Z4002,(R Z7836 u64 64),Z282⟩,⟨(R u93 Z1281 93),Z4811,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R Z5525 u106 106),Z2159,Z2159⟩,⟨Z3018,Z6500,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4260 u20 20) u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u76 Z1442 76),(R (R Z5082 u20 20) u84 84),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2336 45),Z5639,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3311 u124 124),(R Z6847 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z4467,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨(R u16 Z1623 16),(R Z5177 u106 106),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2576 49),Z5775,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3540,(R Z7264 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3800,Z7699,(R u1 Z90 1)⟩,⟨Z1177,Z4696,Z1177,Z1177⟩,⟨(R Z1948 u40 40),Z5426,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),Z6216,(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z300,Z4031,Z300,Z300⟩,⟨Z1335,(R Z4831 u106 106),Z1335,Z1335⟩,⟨Z2225,Z5549,Z2225,Z2225⟩,⟨(R u60 Z3067 60),Z6564,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z502,(R (R Z4298 u20 20) u84 84),Z502,Z502⟩,⟨(R u93 Z1488 93),Z5102,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R (R Z2456 u40 40) u64 64),Z5667,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3337,Z6915,Z3337,Z3337⟩⟩,⟨⟨(R Z907 u20 20),Z4519,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5321 u20 20) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z5812,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3591,Z7364,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,Z7739,(R u65 Z128 65)⟩,⟨Z1204,Z4755,Z1204,Z1204⟩,⟨(R u104 (R u103 Z2013 103) 104),Z5458,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2885 104),Z6364,(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4134,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,⟨Z1362,Z4855,Z1362,Z1362⟩,⟨Z2253,Z5582,Z2253,Z2253⟩,⟨(R Z3181 u64 64),Z6656,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u79 Z557 79),Z4351,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u29 Z1508 29),Z5123,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2511 113),Z5701,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,Z7002,Z3413,Z3413⟩⟩,⟨⟨(R Z985 u84 84),Z4552,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1763 u106 106),(R (R Z5342 u20 20) u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2720 113),Z5864,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3639,Z7576,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,Z7612,(R u1 Z4 1)⟩,⟨(R u93 Z1070 93),Z4567,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z1796 103),(R (R Z5352 u20 20) u84 84),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2748,Z5960,Z2748,Z2748⟩⟩,⟨⟨(R Z164 u20 20),Z3874,(R Z7753 u64 64),(R Z164 u20 20)⟩,⟨Z1215,(R Z4761 u106 106),Z1215,Z1215⟩,⟨(R u104 (R u103 Z2058 103) 104),(R Z5466 u106 106),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u113 Z2928 113),Z6388,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z355 16),Z4143,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1380,Z4863,Z1380,Z1380⟩,⟨(R u76 Z2275 76),(R Z5591 u106 106),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3197,Z6676,Z3197,Z3197⟩⟩,⟨⟨(R u76 Z599 76),Z4363,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1529 93),Z5129,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2516 113),Z5712,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3427,Z7019,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,Z7649,(R u65 Z31 65)⟩,⟨Z1125,Z4607,Z1125,Z1125⟩,⟨Z1847,(R (R Z5373 u20 20) u84 84),Z1847,Z1847⟩,⟨Z2783,Z6052,Z2783,Z2783⟩⟩,⟨⟨Z247,Z3980,(R Z7795 u64 64),Z247⟩,⟨Z1243,(R (R Z4797 u20 20) u84 84),Z1243,Z1243⟩,⟨(R u104 Z2082 104),Z5508,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6460,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z391,Z4175,Z391,Z391⟩,⟨Z1409,Z4899,Z1409,Z1409⟩,⟨(R u109 Z2322 109),(R Z5618 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3263 u111 111),Z6822,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u16 Z686 16),Z4427,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u93 Z1581 93),Z5156,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2549 113),Z5743,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3501,(R Z7144 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3761,(R Z7681 u64 64),(R u65 Z64 65)⟩,⟨Z1154,(R Z4671 u106 106),Z1154,Z1154⟩,⟨Z1864,(R (R Z5404 u20 20) u84 84),Z1864,Z1864⟩,⟨(R u103 Z2830 103),Z6148,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z289,Z4008,(R Z7845 u64 64),Z289⟩,⟨Z1304,Z4816,Z1304,Z1304⟩,⟨Z2198,Z5532,Z2198,Z2198⟩,⟨(R Z3048 u124 124),Z6524,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z478,(R (R Z4273 u20 20) u84 84),Z478,Z478⟩,⟨(R u29 Z1469 29),Z5089,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2358 109),Z5648,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3316 u124 124),Z6863,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z800 u12 12) u15 15) 16),(R Z4487 u106 106),(R u16 (R (R Z800 u12 12) u15 15) 16),(R u16 (R (R Z800 u12 12) u15 15) 16)⟩,⟨Z1647,Z5183,Z1647,Z1647⟩,⟨(R u49 Z2589 49),Z5788,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3564,Z7320,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3823,Z7715,(R u1 Z101 1)⟩,⟨Z1186,Z4714,Z1186,Z1186⟩,⟨(R u104 Z1961 104),Z5437,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2873,Z6248,Z2873,Z2873⟩⟩,⟨⟨(R (R Z325 u15 15) u39 39),Z4043,(R (R Z325 u15 15) u39 39),(R (R Z325 u15 15) u39 39)⟩,⟨Z1348,Z4838,Z1348,Z1348⟩,⟨(R Z2237 u111 111),(R Z5567 u106 106),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R u60 Z3077 60) u64 64),Z6588,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R Z536 u12 12),Z4314,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1495 93),(R Z5108 u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2484 u80 80) u111 111),Z5676,(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,⟨Z3355,Z6976,Z3355,Z3355⟩⟩,⟨⟨(R Z932 u84 84),Z4531,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5327 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z5843 u106 106),Z2660,Z2660⟩,⟨Z3614,Z7522,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,Z7630,(R u65 Z19 65)⟩,⟨Z1091,Z4583,Z1091,Z1091⟩,⟨Z1820,(R (R Z5358 u20 20) u84 84),Z1820,Z1820⟩,⟨Z2754,Z5980,Z2754,Z2754⟩⟩,⟨⟨(R u76 Z176 76),Z3878,(R Z7767 u64 64),(R u76 Z176 76)⟩,⟨(R Z1222 u20 20),Z4767,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2062 103) 104),Z5475,(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨Z2942,Z6408,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z361 16),Z4148,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1386,Z4871,Z1386,Z1386⟩,⟨(R u45 Z2297 45),Z5597,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3208,Z6684,Z3208,Z3208⟩⟩,⟨⟨(R u76 Z606 76),Z4378,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u93 Z1533 93),Z5136,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),Z5719,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3455,Z7028,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z7654,(R u1 Z36 1)⟩,⟨Z1135,Z4616,Z1135,Z1135⟩,⟨Z1852,(R (R Z5378 u20 20) u84 84),Z1852,Z1852⟩,⟨Z2787,Z6076,Z2787,Z2787⟩⟩,⟨⟨Z263,Z3991,Z7824,Z263⟩,⟨(R Z1250 u84 84),Z4801,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R Z2133 u106 106),Z5515,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u60 Z3002 60),Z6480,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R Z400 u80 80),Z4184,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1413,(R (R Z5074 u20 20) u84 84),Z1413,Z1413⟩,⟨Z2329,Z5623,Z2329,Z2329⟩,⟨Z3298,Z6827,Z3298,Z3298⟩⟩,⟨⟨(R (R Z720 u77 77) u80 80),(R Z4444 u106 106),(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z5161,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,⟨(R u113 Z2553 113),Z5749,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3527,(R Z7166 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3765,(R Z7686 u64 64),(R u65 Z68 65)⟩,⟨Z1161,Z4679,Z1161,Z1161⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5410 u20 20) u84 84),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2840,Z6180,Z2840,Z2840⟩⟩,⟨⟨Z293,(R Z4022 u106 106),Z7849,Z293⟩,⟨Z1315,Z4822,Z1315,Z1315⟩,⟨Z2211,Z5537,Z2211,Z2211⟩,⟨(R u60 Z3054 60),Z6536,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z485 u12 12),(R (R Z4280 u20 20) u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u29 Z1474 29),Z5093,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2365 109),(R Z5656 u106 106),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3320,(R Z6873 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4498,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1655 u80 80),Z5189,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2603 113),(R Z5800 u106 106),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3574,Z7341,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,Z7724,(R u65 Z115 65)⟩,⟨Z1193,Z4719,Z1193,Z1193⟩,⟨Z1968,Z5443,Z1968,Z1968⟩,⟨Z2877,Z6276,Z2877,Z2877⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1354,Z4844,Z1354,Z1354⟩,⟨Z2242,Z5572,Z2242,Z2242⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6632,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4327,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u29 Z1501 29),Z5113,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2497 49),(R Z5691 u106 106),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3373,Z6985,Z3373,Z3373⟩⟩,⟨⟨(R Z958 u20 20),Z4536,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1735,(R (R Z5334 u20 20) u84 84),Z1735,Z1735⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z5852 u106 106),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,⟨Z3618,(R Z7538 u64 64),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,Z7636,(R u65 Z23 65)⟩,⟨Z1111,(R Z4593 u106 106),Z1111,Z1111⟩,⟨Z1827,(R (R Z5363 u20 20) u84 84),Z1827,Z1827⟩,⟨Z2771,Z5996,Z2771,Z2771⟩⟩,⟨⟨(R Z190 u84 84),Z3882,Z7780,(R Z190 u84 84)⟩,⟨(R Z1227 u20 20),(R (R Z4787 u20 20) u84 84),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R Z5488 u106 106),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R u60 Z2959 60),Z6428,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u16 Z370 16),Z4156,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1395,(R Z4883 u106 106),Z1395,Z1395⟩,⟨(R u45 Z2303 45),Z5603,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3233 u64 64),(R Z6700 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4384,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1553,(R Z5141 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2525 49),Z5724,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3488,(R Z7036 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7659 u64 64),(R u1 Z40 1)⟩,⟨Z1142,(R Z4654 u106 106),Z1142,Z1142⟩,⟨(R u104 Z1856 104),(R (R Z5384 u20 20) u84 84),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2810 u39 39),Z6092,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z275,Z3996,(R Z7832 u64 64),Z275⟩,⟨Z1254,(R Z4806 u106 106),Z1254,Z1254⟩,⟨Z2156,Z5520,Z2156,Z2156⟩,⟨(R u60 Z3009 60),(R Z6491 u64 64),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4254 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u60 Z1426 60),(R (R Z5078 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2333 45),(R Z5634 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3305,Z6841,Z3305,Z3305⟩⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4454,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u93 (R u79 Z1595 79) 93),(R Z5173 u106 106),(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,⟨(R u113 Z2557 113),(R Z5772 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3533,Z7255,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z87,Z3793,Z7691,Z87⟩,⟨Z1170,Z4691,Z1170,Z1170⟩,⟨(R Z1945 u40 40),Z5420,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2853,Z6200,Z2853,Z2853⟩⟩,⟨⟨Z297,Z4027,Z297,Z297⟩,⟨Z1323,Z4827,Z1323,Z1323⟩,⟨Z2219,(R Z5544 u106 106),Z2219,Z2219⟩,⟨(R u60 Z3061 60),Z6552,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4294 u20 20) u84 84),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1484 93),Z5098,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2394 45),Z5661,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3328,Z6896,Z3328,Z3328⟩⟩,⟨⟨Z883,Z4515,Z883,Z883⟩,⟨Z1659,(R (R Z5316 u20 20) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2613 113),Z5806,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3579,Z7351,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3858,(R Z7732 u64 64),(R u65 Z125 65)⟩,⟨Z1200,(R (R Z4752 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u104 (R u103 Z2007 103) 104),Z5449,(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u104 Z2882 104),Z6352,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4130,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,⟨Z1358,Z4850,Z1358,Z1358⟩,⟨Z2247,Z5577,Z2247,Z2247⟩,⟨Z3158,Z6648,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z551 79),Z4335,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1505 29),Z5118,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2508 113),Z5696,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,Z6994,Z3385,Z3385⟩⟩,⟨⟨Z979,Z4548,Z979,Z979⟩,⟨(R Z1760 u106 106),(R (R Z5339 u20 20) u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2708 113),Z5858,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3633,Z7567,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,Z7643,(R u65 Z27 65)⟩,⟨Z1119,Z4602,Z1119,Z1119⟩,⟨Z1834,(R (R Z5368 u20 20) u84 84),Z1834,Z1834⟩,⟨Z2778,Z6016,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z227 65),Z3886,(R Z7786 u64 64),(R u65 Z227 65)⟩,⟨Z1236,(R (R (R Z4792 u20 20) u84 84) u106 106),Z1236,Z1236⟩,⟨(R u104 Z2072 104),Z5498,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z2990,Z6444,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z383 104),Z4168,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1403,(R Z4888 u106 106),Z1403,Z1403⟩,⟨(R u45 Z2312 45),(R Z5610 u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,Z6729,Z3242,Z3242⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4414,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1564 29),Z5146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),(R Z5737 u106 106),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3495,Z7130,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7672 u64 64),(R u1 Z44 1)⟩,⟨Z1146,(R Z4659 u106 106),Z1146,Z1146⟩,⟨Z1860,(R (R (R Z5399 u20 20) u84 84) u106 106),Z1860,Z1860⟩,⟨(R u103 Z2821 103),(R Z6100 u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z284,Z4003,Z7840,Z284⟩,⟨(R u93 Z1286 93),Z4812,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,Z5526,Z2160,Z2160⟩,⟨Z3037,Z6508,Z3037,Z3037⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4262 u20 20) u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u76 Z1445 76),(R (R Z5083 u20 20) u84 84),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u45 Z2337 45),Z5642,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3312 u124 124),Z6849,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨(R u16 Z791 16),Z4470,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨(R Z1628 u64 64),Z5178,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2578 49),Z5779,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3545,Z7272,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3813,Z7702,(R u1 Z91 1)⟩,⟨Z1179,Z4703,Z1179,Z1179⟩,⟨Z1949,Z5427,Z1949,Z1949⟩,⟨Z2868,Z6220,Z2868,Z2868⟩⟩,⟨⟨(R Z321 u15 15),Z4034,(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1342,Z4833,Z1342,Z1342⟩,⟨Z2229,(R Z5552 u106 106),Z2229,Z2229⟩,⟨(R u60 Z3068 60),(R Z6568 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4300 u20 20) u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1489 93),Z5103,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u104 Z2472 104),Z5670,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3339,Z6966,Z3339,Z3339⟩⟩,⟨⟨Z926,Z4520,Z926,Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5322 u20 20) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z5813,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3594,Z7390,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R Z7740 u64 64),(R u65 Z129 65)⟩,⟨Z1205,Z4756,Z1205,Z1205⟩,⟨(R u103 Z2019 103),Z5459,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u104 Z2886 104),Z6368,(R u104 Z2886 104),(R u104 Z2886 104)⟩⟩,⟨⟨(R u103 Z345 103),Z4135,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1368,Z4857,Z1368,Z1368⟩,⟨(R u60 Z2254 60),Z5583,(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R Z3182 u64 64),Z6660,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z558,Z4354,Z558,Z558⟩,⟨(R u29 Z1509 29),Z5125,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2512 113),Z5703,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,Z7003,Z3417,Z3417⟩⟩,⟨⟨(R Z986 u84 84),Z4555,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1765,(R (R Z5343 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u113 Z2726 113),Z5865,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3641,Z7588,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7622 u64 64),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z4568,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z1808 103),(R (R Z5353 u20 20) u84 84),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2749,Z5964,Z2749,Z2749⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3875,Z7757,(R (R Z165 u12 12) u20 20)⟩,⟨Z1216,Z4763,Z1216,Z1216⟩,⟨(R u104 (R u103 Z2059 103) 104),Z5468,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z356,Z4144,Z356,Z356⟩,⟨Z1381,Z4866,Z1381,Z1381⟩,⟨(R u76 Z2277 76),Z5593,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3205,Z6680,Z3205,Z3205⟩⟩,⟨⟨(R u76 Z600 76),Z4364,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u93 Z1530 93),(R Z5131 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2517 113),Z5713,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3451,Z7024,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,Z7650,(R u65 Z32 65)⟩,⟨Z1132,Z4608,Z1132,Z1132⟩,⟨(R u104 Z1849 104),(R (R (R Z5375 u20 20) u84 84) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2784,Z6056,Z2784,Z2784⟩⟩,⟨⟨Z257,(R (R Z3986 u20 20) u84 84),Z7820,Z257⟩,⟨Z1247,(R (R Z4798 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u45 Z2084 45),Z5509,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6468,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u104 Z392 104),Z4176,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1410,Z4900,Z1410,Z1410⟩,⟨(R u109 Z2323 109),Z5619,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3292,Z6823,Z3292,Z3292⟩⟩,⟨⟨Z696,Z4428,Z696,Z696⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z5158 u106 106),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,⟨(R u113 Z2550 113),Z5745,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3503,Z7152,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3762,Z7683,(R u65 Z65 65)⟩,⟨Z1155,Z4675,Z1155,Z1155⟩,⟨Z1868,(R (R Z5406 u20 20) u84 84),Z1868,Z1868⟩,⟨(R u103 Z2832 103),Z6156,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z290,Z4011,Z7846,Z290⟩,⟨Z1307,Z4817,Z1307,Z1307⟩,⟨Z2199,Z5533,Z2199,Z2199⟩,⟨(R Z3049 u124 124),Z6528,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4274 u20 20) u84 84),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u29 Z1470 29),Z5090,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2359 109),Z5649,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3317,Z6867,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4492,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1650,Z5185,Z1650,Z1650⟩,⟨(R u49 Z2590 49),(R Z5796 u106 106),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3566,Z7332,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3826,Z7716,(R u1 Z102 1)⟩,⟨Z1187,Z4715,Z1187,Z1187⟩,⟨(R u104 Z1962 104),Z5438,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2874 104),Z6252,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u79 Z328 79),Z4044,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1349,Z4839,Z1349,Z1349⟩,⟨(R Z2238 u111 111),(R Z5568 u106 106),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3105,Z6592,Z3105,Z3105⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4315,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u93 Z1497 93),Z5109,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2490 49),Z5678,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z6977,Z3357,Z3357⟩⟩,⟨⟨(R Z933 u84 84),Z4532,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1712,(R (R Z5328 u20 20) u84 84),Z1712,Z1712⟩,⟨(R Z2675 u124 124),(R Z5845 u106 106),(R Z2675 u124 124),(R Z2675 u124 124)⟩,⟨Z3615,Z7524,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R Z7631 u64 64),(R u65 Z20 65)⟩,⟨Z1095,Z4584,Z1095,Z1095⟩,⟨Z1821,(R (R Z5359 u20 20) u84 84),Z1821,Z1821⟩,⟨Z2757,Z5984,Z2757,Z2757⟩⟩,⟨⟨(R u76 Z178 76),Z3879,Z7776,(R u76 Z178 76)⟩,⟨(R Z1223 u20 20),(R (R Z4784 u20 20) u84 84),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5476,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨Z2946,Z6412,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z364 16),Z4151,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1388,Z4872,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5599,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3209,(R Z6688 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R u76 Z607 76),Z4379,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u93 Z1534 93),Z5137,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2522,Z5720,Z2522,Z2522⟩,⟨Z3456,Z7029,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z7655,(R u1 Z37 1)⟩,⟨Z1137,Z4619,Z1137,Z1137⟩,⟨Z1853,(R (R Z5380 u20 20) u84 84),Z1853,Z1853⟩,⟨Z2796,Z6080,Z2796,Z2796⟩⟩,⟨⟨Z267,Z3992,Z7825,Z267⟩,⟨Z1251,Z4802,Z1251,Z1251⟩,⟨Z2150,Z5516,Z2150,Z2150⟩,⟨(R u60 Z3003 60),Z6484,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨Z1414,(R (R Z5075 u20 20) u84 84),Z1414,Z1414⟩,⟨(R u45 Z2330 45),Z5624,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3299,(R Z6828 u64 64),Z3299,Z3299⟩⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z4447,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1592 93),Z5163,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2554 113),Z5752,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3528,Z7232,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3767,(R Z7687 u64 64),(R u65 Z69 65)⟩,⟨Z1165,Z4680,Z1165,Z1165⟩,⟨Z1924,(R (R Z5411 u20 20) u84 84),Z1924,Z1924⟩,⟨Z2841,Z6184,Z2841,Z2841⟩⟩,⟨⟨Z294,(R Z4023 u106 106),(R Z7851 u64 64),Z294⟩,⟨Z1316,Z4824,Z1316,Z1316⟩,⟨Z2212,Z5538,Z2212,Z2212⟩,⟨(R u60 Z3055 60),Z6541,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4286 u20 20) u84 84) u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u29 Z1475 29),(R Z5095 u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2381 u106 106),Z5657,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3323,Z6876,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4507,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1656 u80 80),Z5192,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2604 113),(R Z5801 u106 106),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3575,(R Z7342 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,Z7725,(R u65 Z116 65)⟩,⟨Z1195,Z4720,Z1195,Z1195⟩,⟨Z1969,Z5445,Z1969,Z1969⟩,⟨(R u104 Z2878 104),Z6280,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R (R Z4126 u20 20) u84 84),(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,⟨Z1355,Z4847,Z1355,Z1355⟩,⟨Z2243,Z5573,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6636,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4328,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u29 Z1502 29),Z5114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2505 49),(R Z5692 u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3375,Z6986,Z3375,Z3375⟩⟩,⟨⟨(R Z959 u20 20),Z4538,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1736,(R (R Z5335 u20 20) u84 84),Z1736,Z1736⟩,⟨(R (R Z2679 u84 84) u124 124),Z5853,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,⟨Z3619,Z7546,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,Z7640,(R u65 Z24 65)⟩,⟨Z1114,(R Z4594 u106 106),Z1114,Z1114⟩,⟨Z1828,(R (R Z5364 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2774,Z6004,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R Z7781 u64 64),(R u1 Z195 1)⟩,⟨Z1229,(R (R Z4788 u20 20) u84 84),Z1229,Z1229⟩,⟨(R u104 Z2067 104),(R Z5489 u106 106),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 Z2962 60),Z6432,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4163 u106 106),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1396,(R Z4884 u106 106),Z1396,Z1396⟩,⟨(R u45 Z2305 45),Z5604,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z3234 u64 64),Z6704,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z4402,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1554 29),Z5142,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z5732 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3489,Z7111,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,Z7667,(R u1 Z41 1)⟩,⟨Z1143,(R Z4655 u106 106),Z1143,Z1143⟩,⟨(R u104 Z1857 104),(R (R Z5385 u20 20) u84 84),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2815,Z6095,Z2815,Z2815⟩⟩,⟨⟨Z276,Z3998,Z7834,Z276⟩,⟨(R u29 Z1255 29),Z4808,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2157,Z5521,Z2157,Z2157⟩,⟨Z3011,(R Z6492 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4256 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1434 u12 12) u20 20),(R (R Z5079 u20 20) u84 84),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u45 Z2334 45),(R Z5637 u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3306,Z6842,Z3306,Z3306⟩⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4455,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1606,(R Z5174 u106 106),Z1606,Z1606⟩,⟨(R u113 Z2558 113),(R Z5773 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3534,Z7258,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3794,(R Z7696 u64 64),Z88⟩,⟨Z1172,Z4692,Z1172,Z1172⟩,⟨(R Z1946 u40 40),(R Z5424 u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),Z6208,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z298,Z4028,Z298,Z298⟩,⟨Z1327,Z4828,Z1327,Z1327⟩,⟨Z2223,Z5545,Z2223,Z2223⟩,⟨(R u60 Z3062 60),Z6556,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4295 u20 20) u84 84),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1485 93),Z5100,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z5662,Z2435,Z2435⟩,⟨Z3333,Z6905,Z3333,Z3333⟩⟩,⟨⟨(R Z904 u20 20),Z4516,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5317 u20 20) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),Z5807,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3585,Z7355,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,Z7734,(R u65 Z126 65)⟩,⟨Z1201,Z4753,Z1201,Z1201⟩,⟨(R u104 (R u103 Z2009 103) 104),Z5452,(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u104 Z2883 104),Z6356,(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u103 Z342 103),Z4131,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1359,(R Z4852 u106 106),Z1359,Z1359⟩,⟨(R u60 Z2248 60),Z5579,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R Z3179 u64 64),(R Z6651 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u79 Z555 79),Z4336,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 Z1506 29),(R Z5120 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2509 113),Z5698,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3399,Z6995,Z3399,Z3399⟩⟩,⟨⟨(R Z983 u84 84),Z4550,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1761,(R (R Z5340 u20 20) u84 84),Z1761,Z1761⟩,⟨(R u113 Z2713 113),Z5859,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3635,Z7573,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3679,Z7645,(R u65 Z28 65)⟩,⟨Z1120,Z4603,Z1120,Z1120⟩,⟨Z1838,(R (R Z5369 u20 20) u84 84),Z1838,Z1838⟩,⟨Z2780,Z6020,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),Z3902,Z7789,(R u65 Z232 65)⟩,⟨Z1237,(R (R Z4793 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u104 Z2074 104),Z5499,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6448 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨Z385,Z4170,Z385,Z385⟩,⟨Z1406,Z4894,Z1406,Z1406⟩,⟨(R u109 Z2314 109),Z5611,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3258 u111 111),Z6741,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z671,Z4415,Z671,Z671⟩,⟨(R u29 Z1566 29),Z5147,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2530 49),Z5738,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,Z7131,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,(R Z7677 u64 64),(R u1 Z45 1)⟩,⟨Z1147,(R Z4667 u106 106),Z1147,Z1147⟩,⟨(R u104 Z1861 104),(R (R (R Z5401 u20 20) u84 84) u106 106),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u103 Z2823 103),Z6120,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z285,Z4004,(R Z7841 u64 64),Z285⟩,⟨(R u93 Z1287 93),Z4813,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,Z5527,Z2162,Z2162⟩,⟨Z3042,Z6512,Z3042,Z3042⟩⟩,⟨⟨Z459,(R (R Z4266 u20 20) u84 84),Z459,Z459⟩,⟨(R u76 Z1451 76),(R (R Z5086 u20 20) u84 84),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u45 Z2338 45),Z5643,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3313 u124 124),Z6850,(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨(R u16 Z792 16),Z4471,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1639,Z5179,Z1639,Z1639⟩,⟨(R u49 Z2579 49),Z5781,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3546,(R Z7282 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3816,Z7703,(R u1 Z92 1)⟩,⟨Z1180,Z4704,Z1180,Z1180⟩,⟨(R Z1950 u40 40),Z5430,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2869 104),Z6224,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R Z322 u15 15) u39 39),Z4035,(R (R Z322 u15 15) u39 39),(R (R Z322 u15 15) u39 39)⟩,⟨Z1343,Z4834,Z1343,Z1343⟩,⟨Z2231,Z5553,Z2231,Z2231⟩,⟨(R u60 Z3072 60),Z6576,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z512,(R (R Z4306 u20 20) u84 84),Z512,Z512⟩,⟨(R u93 Z1490 93),Z5104,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2473,Z5671,Z2473,Z2473⟩,⟨Z3341,Z6971,Z3341,Z3341⟩⟩,⟨⟨Z929,(R Z4526 u106 106),Z929,Z929⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5323 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2628,Z5816,Z2628,Z2628⟩,⟨Z3595,Z7505,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,Z7748,(R u65 Z130 65)⟩,⟨Z1209,Z4757,Z1209,Z1209⟩,⟨(R u103 Z2022 103),Z5460,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2895 49),Z6376,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4138,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,⟨Z1369,Z4858,Z1369,Z1369⟩,⟨(R u60 Z2256 60),Z5586,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3183,Z6664,Z3183,Z3183⟩⟩,⟨⟨(R u76 Z593 76),Z4355,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1510 29),Z5126,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2513 113),Z5704,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3418,(R Z7008 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z988,Z4556,Z988,Z988⟩,⟨(R Z1788 u39 39),(R (R (R Z5345 u20 20) u84 84) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2731,Z5871,Z2731,Z2731⟩,⟨Z3642,Z7590,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3651,Z7625,(R u1 Z12 1)⟩,⟨(R u93 Z1077 93),Z4575,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1815,(R (R (R Z5356 u20 20) u84 84) u106 106),Z1815,Z1815⟩,⟨Z2750,Z5968,Z2750,Z2750⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3876,(R Z7758 u64 64),(R (R Z166 u12 12) u20 20)⟩,⟨Z1217,Z4764,Z1217,Z1217⟩,⟨(R u104 (R u103 Z2060 103) 104),Z5471,(R u104 (R u103 Z2060 103) 104),(R u104 (R u103 Z2060 103) 104)⟩,⟨(R u113 Z2934 113),(R Z6400 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u16 Z358 16),Z4146,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1382,Z4867,Z1382,Z1382⟩,⟨(R u76 Z2286 76),Z5594,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3206,Z6681,Z3206,Z3206⟩⟩,⟨⟨(R u76 Z601 76),Z4370,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u93 Z1531 93),Z5132,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),Z5716,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3452,(R Z7026 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R Z7651 u64 64),(R u65 Z34 65)⟩,⟨Z1133,Z4614,Z1133,Z1133⟩,⟨(R u104 Z1850 104),(R (R Z5376 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2785,Z6064,Z2785,Z2785⟩⟩,⟨⟨Z261,(R (R Z3988 u20 20) u84 84),Z7821,Z261⟩,⟨(R Z1248 u84 84),Z4799,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2121 109),Z5510,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2999,Z6472,Z2999,Z2999⟩⟩,⟨⟨(R u104 Z395 104),Z4182,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1411,Z4903,Z1411,Z1411⟩,⟨(R u109 Z2325 109),Z5620,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,Z6824,Z3293,Z3293⟩⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z4434,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),Z5159,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2551 113),Z5746,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3505,(R Z7162 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R Z7684 u64 64),(R u65 Z66 65)⟩,⟨Z1158,Z4676,Z1158,Z1158⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5407 u20 20) u84 84),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2833 103),Z6160,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z291,Z4015,(R Z7847 u64 64),Z291⟩,⟨Z1309,(R Z4819 u106 106),Z1309,Z1309⟩,⟨Z2209,(R Z5535 u106 106),Z2209,Z2209⟩,⟨(R Z3050 u124 124),(R Z6532 u64 64),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4276 u20 20) u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1471 29),Z5091,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2363 109),Z5652,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3318,(R Z6868 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4494,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1653 u80 80),Z5186,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u49 Z2591 49),(R Z5797 u106 106),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3570,Z7334,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3827,Z7720,(R u1 Z103 1)⟩,⟨Z1190,Z4716,Z1190,Z1190⟩,⟨(R u104 Z1963 104),Z5439,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2875,Z6268,Z2875,Z2875⟩⟩,⟨⟨(R u103 Z330 103),Z4046,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1351,Z4840,Z1351,Z1351⟩,⟨(R Z2240 u111 111),(R Z5570 u106 106),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6596,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u76 Z542 76),Z4318,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5110,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u49 Z2491 49),(R Z5688 u106 106),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3359,Z6980,Z3359,Z3359⟩⟩,⟨⟨Z934,Z4534,Z934,Z934⟩,⟨Z1723,(R (R Z5329 u20 20) u84 84),Z1723,Z1723⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z5846 u106 106),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,⟨Z3616,Z7532,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,Z7633,(R u65 Z21 65)⟩,⟨Z1107,Z4587,Z1107,Z1107⟩,⟨Z1822,(R (R Z5361 u20 20) u84 84),Z1822,Z1822⟩,⟨Z2762,Z5988,Z2762,Z2762⟩⟩,⟨⟨(R u76 Z182 76),Z3880,Z7778,(R u76 Z182 76)⟩,⟨(R Z1224 u20 20),(R (R Z4785 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5479,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u60 Z2949 60),Z6416,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z365,Z4154,Z365,Z365⟩,⟨Z1391,Z4874,Z1391,Z1391⟩,⟨(R u45 Z2299 45),(R Z5601 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3211,Z6692,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z611 76),Z4380,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u93 Z1535 93),Z5138,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),Z5721,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3458,(R Z7030 u64 64),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3722,Z7657,(R u1 Z38 1)⟩,⟨Z1138,(R Z4651 u106 106),Z1138,Z1138⟩,⟨Z1854,(R (R Z5381 u20 20) u84 84),Z1854,Z1854⟩,⟨Z2802,Z6084,Z2802,Z2802⟩⟩,⟨⟨Z268,Z3994,Z7830,Z268⟩,⟨(R Z1252 u84 84),Z4803,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2151,Z5517,Z2151,Z2151⟩,⟨(R u60 Z3005 60),Z6485,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4187,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u60 Z1417 60),(R (R Z5076 u20 20) u84 84),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2331 45),(R Z5632 u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3300,(R Z6838 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R Z722 u77 77),Z4450,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z5164,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,⟨(R u113 Z2555 113),(R Z5769 u106 106),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3530,(R Z7237 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,Z7688,(R u65 Z70 65)⟩,⟨Z1167,Z4687,Z1167,Z1167⟩,⟨Z1930,(R (R Z5414 u20 20) u84 84),Z1930,Z1930⟩,⟨Z2844,Z6188,Z2844,Z2844⟩⟩,⟨⟨Z295,(R Z4024 u106 106),(R Z7852 u64 64),Z295⟩,⟨Z1321,Z4825,Z1321,Z1321⟩,⟨Z2215,Z5540,Z2215,Z2215⟩,⟨(R u60 Z3056 60),Z6544,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u76 Z488 76),(R (R (R Z4288 u20 20) u84 84) u106 106),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1477 29),Z5096,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2383 45),Z5658,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3326,Z6881,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1657 u80 80),(R (R Z5313 u20 20) u84 84),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 Z2605 113),Z5802,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3577,Z7344,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,Z7730,(R u65 Z117 65)⟩,⟨Z1196,Z4730,Z1196,Z1196⟩,⟨Z1975,(R Z5447 u106 106),Z1975,Z1975⟩,⟨(R u104 Z2880 104),Z6284,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u103 Z336 103),(R (R Z4127 u20 20) u84 84),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1356,Z4848,Z1356,Z1356⟩,⟨Z2244,Z5575,Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6640,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u76 Z548 76),Z4332,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1503 29),Z5115,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2506 113),Z5693,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3378,Z6989,Z3378,Z3378⟩⟩,⟨⟨(R Z960 u20 20),Z4539,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1737,(R (R Z5336 u20 20) u84 84),Z1737,Z1737⟩,⟨(R (R Z2680 u84 84) u124 124),Z5855,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,⟨Z3620,Z7559,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,Z7641,(R u65 Z25 65)⟩,⟨Z1116,(R Z4595 u106 106),Z1116,Z1116⟩,⟨Z1832,(R (R (R Z5366 u20 20) u84 84) u106 106),Z1832,Z1832⟩,⟨Z2775,Z6008,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z221 65),Z3884,Z7784,(R u65 Z221 65)⟩,⟨Z1230,(R (R Z4789 u20 20) u84 84),Z1230,Z1230⟩,⟨(R u104 Z2068 104),(R Z5493 u106 106),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨Z2965,Z6436,Z2965,Z2965⟩⟩,⟨⟨Z380,(R Z4164 u106 106),Z380,Z380⟩,⟨Z1400,(R Z4885 u106 106),Z1400,Z1400⟩,⟨(R u45 Z2308 45),Z5606,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3235 u64 64),(R Z6708 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4403,(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1555 29),Z5143,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R Z5733 u106 106),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3491,Z7116,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3737,Z7668,(R u1 Z42 1)⟩,⟨Z1144,(R Z4656 u106 106),Z1144,Z1144⟩,⟨Z1858,(R (R (R Z5397 u20 20) u84 84) u106 106),Z1858,Z1858⟩,⟨(R u103 Z2816 103),Z6096,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z281,Z3999,Z7835,Z281⟩,⟨(R u29 Z1267 29),Z4809,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2158,Z5522,Z2158,Z2158⟩,⟨Z3012,Z6496,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4258 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1440,(R (R (R Z5081 u20 20) u84 84) u106 106),Z1440,Z1440⟩,⟨(R u45 Z2335 45),Z5638,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3310,Z6846,Z3310,Z3310⟩⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4464,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨(R u16 Z1620 16),(R Z5176 u106 106),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2575,Z5774,Z2575,Z2575⟩,⟨Z3536,Z7259,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3799,Z7698,(R u1 Z89 1)⟩,⟨Z1175,Z4694,Z1175,Z1175⟩,⟨(R Z1947 u40 40),Z5425,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),Z6212,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z299,Z4030,Z299,Z299⟩,⟨Z1330,Z4829,Z1330,Z1330⟩,⟨Z2224,Z5546,Z2224,Z2224⟩,⟨(R u60 Z3066 60),Z6560,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4296 u20 20) u84 84),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u93 Z1486 93),Z5101,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u16 Z2442 16),Z5666,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3335,Z6911,Z3335,Z3335⟩⟩,⟨⟨(R Z906 u20 20),Z4518,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5318 u20 20) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z5809,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3589,Z7363,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7735,(R u65 Z127 65)⟩,⟨Z1203,Z4754,Z1203,Z1203⟩,⟨(R u104 (R u103 Z2010 103) 104),(R Z5457 u106 106),(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨Z2884,Z6360,Z2884,Z2884⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1360,Z4854,Z1360,Z1360⟩,⟨(R u60 Z2250 60),Z5580,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3180 u64 64),(R Z6652 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u79 Z556 79),Z4347,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u29 Z1507 29),Z5121,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),Z5700,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3412,(R Z7000 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R Z984 u84 84),Z4551,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1762 u106 106),(R (R Z5341 u20 20) u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2714 113),Z5862,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3637,Z7575,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,Z7646,(R u65 Z29 65)⟩,⟨Z1122,Z4604,Z1122,Z1122⟩,⟨(R Z1839 u40 40),(R (R Z5371 u20 20) u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2781,Z6024,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3978,(R Z7790 u64 64),(R u65 Z233 65)⟩,⟨Z1241,(R (R Z4794 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u104 Z2075 104),Z5501,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R Z2994 u124 124),Z6452,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z4171,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1407,Z4896,Z1407,Z1407⟩,⟨(R u109 Z2315 109),Z5612,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3260 u111 111),Z6819,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u16 Z682 16),Z4422,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1568 29),Z5151,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2531 49),Z5739,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,Z7138,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,Z7679,(R u65 Z62 65)⟩,⟨Z1148,(R Z4668 u106 106),Z1148,Z1148⟩,⟨(R u104 Z1862 104),(R (R (R Z5402 u20 20) u84 84) u106 106),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u103 Z2827 103),Z6136,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z287,Z4006,(R Z7842 u64 64),Z287⟩,⟨(R u93 Z1292 93),Z4814,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2189,Z5530,Z2189,Z2189⟩,⟨(R Z3046 u124 124),Z6516,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z465,(R (R Z4270 u20 20) u84 84),Z465,Z465⟩,⟨(R (R Z1461 u84 84) u124 124),(R (R Z5087 u20 20) u84 84),(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨(R u45 Z2339 45),Z5645,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3314,Z6854,Z3314,Z3314⟩⟩,⟨⟨(R u16 Z793 16),Z4472,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1641,Z5181,Z1641,Z1641⟩,⟨(R u49 Z2587 49),Z5782,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3547,Z7285,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R Z7704 u64 64),(R u1 Z99 1)⟩,⟨Z1181,Z4706,Z1181,Z1181⟩,⟨(R u104 Z1954 104),Z5432,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2871,(R Z6232 u64 64),Z2871,Z2871⟩⟩,⟨⟨(R Z323 u39 39),Z4036,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1344,Z4836,Z1344,Z1344⟩,⟨Z2235,Z5554,Z2235,Z2235⟩,⟨(R (R u60 Z3074 60) u64 64),Z6580,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R (R Z4308 u20 20) u84 84),(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,⟨(R u93 Z1492 93),Z5105,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2475 104),Z5674,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3351,Z6972,Z3351,Z3351⟩⟩,⟨⟨(R Z930 u84 84),(R Z4527 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5325 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u60 Z2645 60),(R Z5838 u106 106),(R u60 Z2645 60),(R u60 Z2645 60)⟩,⟨Z3596,Z7510,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z141,Z3868,Z7751,Z141⟩,⟨Z1210,Z4758,Z1210,Z1210⟩,⟨(R (R u103 Z2029 103) u111 111),Z5462,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u113 Z2921 113),Z6380,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z353,Z4139,Z353,Z353⟩,⟨Z1370,Z4859,Z1370,Z1370⟩,⟨(R u60 Z2259 60),Z5587,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3195,Z6668,Z3195,Z3195⟩⟩,⟨⟨(R u76 Z594 76),Z4356,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1527 93),Z5127,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2514 113),Z5707,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3422,Z7016,Z3422,Z3422⟩⟩,⟨⟨Z1042,(R Z4563 u106 106),Z1042,Z1042⟩,⟨Z1789,(R (R Z5347 u20 20) u84 84),Z1789,Z1789⟩,⟨Z2734,Z5906,Z2734,Z2734⟩,⟨Z3644,Z7598,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31391 ok31391)
