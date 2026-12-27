import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s34240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522881) (lf 57349) (lf 57349)) (node (lf 1062952877763674276) (lf 7527082309176361648144) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 9371864819434403758126) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307900154029) (lf 140754334302278) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3020005387) (lf 3219847) (lf 3020005387) (lf 3020005387)) (node (lf 104465887019174) (lf 6715389548831227346974) (lf 104465887019174) (lf 104465887019174)) (node (lf 1761493) (lf 136351656640566) (lf 1761493) (lf 1761493)) (node (lf 16577896691) (lf 1107999865461932040) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 918828892922937388) (lf 5704687637) (lf 5704687637)) (node (lf 175926223011896) (lf 9150666011339979096094) (lf 175926223011896) (lf 175926223011896)) (node (lf 17114587295) (lf 139652204838996) (lf 17114587295) (lf 17114587295)) (node (lf 136905775554793) (lf 1098992666072973334) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 30239724199943) (lf 14228676692) (lf 30239724199943) (lf 30239724199943)) (node (lf 128107132035269) (lf 8264925065921484406828) (lf 128107132035269) (lf 128107132035269)) (node (lf 6912794663) (lf 747687708499165220) (lf 6912794663) (lf 6912794663)) (node (lf 3391755) (lf 1062963868517138488) (lf 3391755) (lf 3391755)))) (node (node (node (lf 1089541) (lf 3391821) (lf 1089541) (lf 1089541)) (node (lf 131403384938639) (lf 7527136352371890192400) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 100067638165556) (lf 15101206733) (lf 15101206733)) (node (lf 69826438324271) (lf 1130538762373087342) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 783705503086960656) (lf 112711552835717) (lf 112711552835717)) (node (lf 11511056563710617616424) (lf 7084360459103108497438) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 1117015867253227720) (lf 116561118134336) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 136905641074869) (lf 130851279847436) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 156136825651220) (lf 11678277678) (lf 156136825651220) (lf 156136825651220)) (node (lf 55530505150469) (lf 7379481348182792060968) (lf 55530505150469) (lf 55530505150469)) (node (lf 876647) (lf 137999849668616) (lf 876647) (lf 876647)) (node (lf 2089087) (lf 1044925280483213348) (lf 2089087) (lf 2089087))) (node (node (lf 8486322024707295297670) (lf 16643981379) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928820162573) (lf 8855301941074556616748) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 1130538757541249062) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375389) (lf 1153035866970128452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 1006706695) (lf 1006706695)) (node (lf 16308936883) (lf 9150503874056812068880) (lf 16308936883) (lf 16308936883)) (node (lf 102158438002440724053245970) (lf 117659824472116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17114718383) (lf 11006148616) (lf 17114718383) (lf 17114718383))) (node (node (lf 96216999387275) (lf 1143993478645309456) (lf 96216999387275) (lf 96216999387275)) (node (lf 1466539) (lf 7527136360068471586846) (lf 1466539) (lf 1466539)) (node (lf 2056415) (lf 9371864833728054919240) (lf 2056415) (lf 2056415)) (node (lf 113038991888536552793096246) (lf 108861181181966) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 15101075601) (lf 963877534855512118) (lf 15101075601) (lf 15101075601)) (node (lf 8412670172895966150788) (lf 9150404808059149271080) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 16845471756) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304358969537) (lf 15570108472) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342758052) (lf 6346436645261274316816) (lf 11342758052) (lf 11342758052)) (node (lf 121510062301325) (lf 117659287601196) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 16846274670) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 1153049061915164752) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205138888510980100) (lf 3178861) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 134153036538034) (lf 136349106503696) (lf 134153036538034) (lf 134153036538034)) (node (lf 16443416773) (lf 9371846809433940754486) (lf 16443416773) (lf 16443416773)) (node (lf 141303419363537) (lf 127550328602632) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1224988445433233416) (lf 900812295390167080) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12685058221) (lf 8855355976573503766558) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 117661435084876) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363734) (lf 1098992666072973332) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 88255274378863047984037892) (lf 12885450816) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 40136939708425) (lf 7822338313941447966760) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443613413) (lf 16844783636) (lf 16443613413) (lf 16443613413)) (node (lf 3227907) (lf 134154378182736) (lf 3227907) (lf 3227907))) (node (node (lf 1417261) (lf 8264916043329066860560) (lf 1417261) (lf 1417261)) (node (lf 14027382927) (lf 9150404811357684154414) (lf 14027382927) (lf 14027382927)) (node (lf 15906726091) (lf 1130512371275055172) (lf 15906726091) (lf 15906726091)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1062952877763625100) (lf 98965710602256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750395921) (lf 117659421818926) (lf 53331750395921) (lf 53331750395921)) (node (lf 130307497500845) (lf 1130537660848177232) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 5167521805) (lf 3408255) (lf 5167521805) (lf 5167521805)) (node (lf 135252682399910) (lf 7895981169550786134046) (lf 135252682399910) (lf 135252682399910)) (node (lf 1761481) (lf 9150485886046581620800) (lf 1761481) (lf 1761481)) (node (lf 16577880243) (lf 140753058463752) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832446984211) (lf 1008913530458210348) (lf 47832446984211) (lf 47832446984211)) (node (lf 17248559293) (lf 9372062969021915398174) (lf 17248559293) (lf 17248559293)) (node (lf 193520556818524) (lf 136353804124246) (lf 193520556818524) (lf 193520556818524)) (node (lf 16712130793) (lf 91270471270436) (lf 16712130793) (lf 16712130793))) (node (node (lf 96218610196615) (lf 14362001475) (lf 96218610196615) (lf 96218610196615)) (node (lf 1663051) (lf 8264952087519248678956) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 137999715598372) (lf 15638257831) (lf 15638257831)) (node (lf 3211535) (lf 140753058463800) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 1071952929991475342) (lf 9150449830861283524624) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027399313) (lf 7822284277342989189172) (lf 14027399313) (lf 14027399313)) (node (lf 132507192090799) (lf 140754334695542) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 918828891648401546) (lf 918813493921603600) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1007677) (lf 8855247890182446678046) (lf 1007677) (lf 1007677)) (node (lf 1007709) (lf 117660629778496) (lf 1007709) (lf 1007709)) (node (lf 1117027414004367540) (lf 936825693676175372) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 157236471259158) (lf 819754099167117364) (lf 157236471259158) (lf 157236471259158)) (node (lf 117111747322053) (lf 95668786282536) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990885) (lf 138001863180296) (lf 1990885) (lf 1990885)) (node (lf 1720444884832075870) (lf 107763280150566) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 57727112241189) (lf 17046683715) (lf 57727112241189) (lf 57727112241189)) (node (lf 100344827885064449117683724) (lf 7527172396562072010796) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807456308923179341512744) (lf 2056248) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3490077) (lf 1153056757691367492) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (node (lf 8929043885775664726162) (lf 8855391997673941401616) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16309215443) (lf 136351522422836) (lf 16309215443) (lf 16309215443)) (node (lf 62129856946257) (lf 140748628738056) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 11745239183) (lf 900827138461597726) (lf 11745239183) (lf 11745239183)) (node (lf 2056363) (lf 9150449838557864919070) (lf 2056363) (lf 2056363)) (node (lf 1728667) (lf 117661166649416) (lf 1728667) (lf 1728667)) (node (lf 140204444672231) (lf 134149948997646) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 319523) (lf 12215148598) (lf 319523) (lf 319523)) (node (lf 12027736542807803314182) (lf 7896071247040891846696) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7047258181) (lf 936833944040112140) (lf 7047258181) (lf 7047258181)) (node (lf 141303956250849) (lf 16509747256) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15570641062) (lf 7527028265980833103888) (lf 15570641062) (lf 15570641062)) (node (lf 130305886822541) (lf 131952938975276) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789159081) (lf 16846340214) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227943) (lf 1153056758496673872) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9740205152083120300036) (lf 3285391) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1499191) (lf 6420223629252828135454) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 8265096208204882935862) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303419314385) (lf 936856480001851400) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1225023080250834952) (lf 954870334661230632) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12953575583) (lf 7896161313535881281566) (lf 12953575583) (lf 12953575583)) (node (lf 8523620447) (lf 9372026965513663807564) (lf 8523620447) (lf 8523620447)) (node (lf 9372063017957162926262) (lf 11140382742) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 125905692598437) (lf 1080973874818842696) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 112161460944936) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 138005084798996) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 135255500439656) (lf 3350935) (lf 3350935))) (node (node (lf 11068316684945203691532) (lf 6715398548333900709904) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 13624729743) (lf 7822284274044454305838) (lf 13624729743) (lf 13624729743)) (node (lf 9224444023324234301610) (lf 1130531062973005892) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3211591) (lf 1138823) (lf 1138823)) (node (lf 61026049777679) (lf 7527091316375616405520) (lf 61026049777679) (lf 61026049777679)) (node (lf 62127843385361) (lf 131953073193006) (lf 62127843385361) (lf 62127843385361)) (node (lf 1080994218401956012) (lf 1130533264412213352) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 5167751181) (lf 3539327) (lf 5167751181) (lf 5167751181)) (node (lf 66524279136309) (lf 9371720695450234617886) (lf 66524279136309) (lf 66524279136309)) (node (lf 1843413) (lf 7896125303430559924288) (lf 1843413) (lf 1843413)) (node (lf 66528306159701) (lf 78074720927756) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10256777031044682629126) (lf 13087637548) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 614467) (lf 6715389554328785485864) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 136354475212896) (lf 1843423) (lf 1843423)) (node (lf 17249018089) (lf 108862657576996) (lf 17249018089) (lf 17249018089))) (node (node (lf 127004935774343) (lf 15033172003) (lf 127004935774343) (lf 127004935774343)) (node (lf 1679563) (lf 9371756731943835041836) (lf 1679563) (lf 1679563)) (node (lf 16577781959) (lf 16845684774) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 7674737355146901635140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 2483200005) (lf 2483200005)) (node (lf 3691421747) (lf 7822320286348798918672) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556937) (lf 9150449850652492824628) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735727) (lf 9529573384) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 17043571204107) (lf 963877532305375248) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548467) (lf 7084369466302363254814) (lf 1548467) (lf 1548467)) (node (lf 12765696389844770111562) (lf 9150666030031676768320) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 2023543) (lf 1153056753933271052) (lf 2023543) (lf 2023543))) (node (node (lf 999903581552459918) (lf 1080971125033140276) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125908377247941) (lf 7527082322370501181480) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 138004682096648) (lf 1990887) (lf 1990887)) (node (lf 141304358887647) (lf 135251071254566) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 31338833158153) (lf 6641539514444890226704) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912724082829) (lf 7822338316140471222316) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 16845946950) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440927) (lf 1153035867104346182) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 4765048839) (lf 4765048839)) (node (lf 64325255864357) (lf 117657408552976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 7822284278442500816950) (lf 1744981) (lf 1744981)) (node (lf 1657386792662171728) (lf 13959299080) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11745222791) (lf 1116979577060089886) (lf 11745222791) (lf 11745222791)) (node (lf 4362575925) (lf 7822320294045380313118) (lf 4362575925) (lf 4362575925)) (node (lf 1810525) (lf 131954818023496) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 140747018272782) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1368227) (lf 900827140743299136) (lf 1368227) (lf 1368227)) (node (lf 15503794375) (lf 105564391079976) (lf 15503794375) (lf 15503794375)) (node (lf 7315693605) (lf 1130537656284774412) (lf 7315693605) (lf 7315693605)) (node (lf 1157564758855778496) (lf 127556503011396) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 3154468875) (lf 9371702673355143708688) (lf 3154468875) (lf 3154468875)) (node (lf 8707800064226900869260) (lf 139649520484396) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 138001997414456) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457321))) (node (node (node (lf 11476770955) (lf 3506545) (lf 11476770955) (lf 11476770955)) (node (lf 65424767508503) (lf 7527028273677414498334) (lf 65424767508503) (lf 65424767508503)) (node (lf 14430134471) (lf 117659958689846) (lf 14430134471) (lf 14430134471)) (node (lf 1153054011731837136) (lf 140750642249736) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 114358941237388) (lf 1144021519011135528) (lf 114358941237388) (lf 114358941237388)) (node (lf 17114325175) (lf 9371900839435329765406) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 117661971955796) (lf 8523603999) (lf 8523603999)) (node (lf 66528440393785) (lf 13959299094) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532530700077023300) (lf 117659019165736) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7449944167) (lf 2056214) (lf 7449944167) (lf 7449944167)) (node (lf 3547567) (lf 135255903092846) (lf 3547567) (lf 3547567))) (node (node (lf 11068532865973856010252) (lf 7895990169053459496976) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 16040845455) (lf 105564793733166) (lf 16040845455) (lf 16040845455)) (node (lf 62129722662989) (lf 140750642962500) (lf 62129722662989) (lf 62129722662989)) (lf 3473723)))) (node (node (node (node (lf 1204363) (lf 3342663) (lf 1204363) (lf 1204363)) (node (lf 1360147563759845390) (lf 9150404794865009737744) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 12396716473473078755344) (lf 139649654702126) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 69826572574827) (lf 140753058881640) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112711552835723) (lf 756683906732064784) (lf 112711552835723) (lf 112711552835723)) (node (lf 35737953542185) (lf 7822203200455068467230) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950537) (lf 9371864829330008408128) (lf 16711950537) (lf 16711950537)) (node (lf 136905641320661) (lf 91268860657676) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1269907) (lf 963877534318641198) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 8264916056523206393896) (lf 1663171) (lf 1663171)) (node (lf 1843409) (lf 139654083887216) (lf 1843409) (lf 1843409)) (node (lf 1007723) (lf 130852890460196) (lf 1007723) (lf 1007723))) (node (node (lf 6715398561535624495238) (lf 16107044931) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663115) (lf 100067101294636) (lf 1663115) (lf 1663115)) (node (lf 1908841) (lf 1130512369261789222) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 1153030369411907652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 13221601413) (lf 13221601413)) (node (lf 7717969971) (lf 9371846788543219826704) (lf 7717969971) (lf 7717969971)) (node (lf 132505178579089) (lf 109963242962996) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040943791) (lf 107756703105032) (lf 16040943791) (lf 16040943791))) (node (node (lf 25840603766799) (lf 9663963152) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564851) (lf 8264961087021922041886) (lf 1564851) (lf 1564851)) (node (lf 2056413) (lf 9372062987713613070400) (lf 2056413) (lf 2056413)) (node (lf 66528440148023) (lf 90169483231246) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 15100797073) (lf 13087703092) (lf 15100797073) (lf 15100797073)) (node (lf 8412670172896167502018) (lf 7379517376979811090472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 17181925384) (lf 1925315) (lf 1925315)) (node (lf 9445881521099197104318) (lf 9002947947960004640806) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10920724715757726105608) (lf 8855148803294062952464) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 121510062301381) (lf 9371864818334892130348) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 16846225512) (lf 128108608430249) (lf 128108608430249)) (node (lf 3178789) (lf 1153051260267364422) (lf 3178789) (lf 3178789)))) (node (node (node (lf 108862792384647) (lf 3211625) (lf 108862792384647) (lf 108862792384647)) (node (lf 93091568025198314593337364) (lf 9371954874934276915216) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 105565330604086) (lf 14295916741) (lf 14295916741)) (node (lf 141303419363565) (lf 16509747208) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 9346855575561) (lf 13087522846) (lf 9346855575561) (lf 9346855575561)) (node (lf 499765) (lf 109961766567966) (lf 499765) (lf 499765)) (node (lf 6241820749) (lf 139651399532616) (lf 6241820749) (lf 6241820749)) (node (lf 140204310323415) (lf 16375513108) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 29140078370853) (lf 1116998268757737507) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 8855337967672552390696) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906709733) (lf 16845488142) (lf 15906709733) (lf 15906709733)) (node (lf 3162371) (lf 17181491270) (lf 3162371) (lf 3162371))) (node (node (lf 15772000427) (lf 7084324422609508073488) (lf 15772000427) (lf 15772000427)) (node (lf 14027415751) (lf 9371756733043346669614) (lf 14027415751) (lf 14027415751)) (node (lf 7449976939) (lf 138005084799032) (lf 7449976939) (lf 7449976939)) (lf 3359023))) (node (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 11437512781245968695334) (lf 92369580261406) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 135804116164807) (lf 9371954895824997842998) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986913395) (lf 1107994367903711240) (lf 7986913395) (lf 7986913395))) (node (node (lf 3556941843) (lf 810742501865848876) (lf 3556941843) (lf 3556941843)) (node (lf 9371810785588483047582) (lf 9371909846634584522782) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587351) (lf 9150666041026793046100) (lf 17114587351) (lf 17114587351)) (node (lf 13872496543863466164280) (lf 134148203675670) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526037914533249156) (lf 13691805772) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 128106595147973) (lf 9372026945722454507560) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927751) (lf 138004547862550) (lf 7449927751) (lf 7449927751)) (node (lf 3227913) (lf 1044942872669356088) (lf 3227913) (lf 3227913))) (node (node (lf 103915460010125) (lf 95667175669776) (lf 103915460010125) (lf 103915460010125)) (node (lf 1071978771065159822) (lf 9371846805035894243374) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13429734148749317144652) (lf 1044943975603830854) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 1062944631225090188) (lf 8264952072126085890064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62127843418185) (lf 8265096203806836424750) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057823949) (lf 1044949473161969744) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5167489035) (lf 3416479) (lf 5167489035) (lf 5167489035)) (node (lf 1107989974220161190) (lf 7084324430306089467934) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950551) (lf 139650191573046) (lf 16711950551) (lf 16711950551)) (node (lf 16443662547) (lf 140751447654408) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 918841537910636588) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 21475369020) (lf 131951999451166) (lf 21475369020) (lf 21475369020)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 16712130805) (lf 140751447654422) (lf 16712130805) (lf 16712130805))) (node (node (lf 88859811084653856798556166) (lf 1080981571400237142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 95669054717996) (lf 15638012101) (lf 15638012101)) (node (lf 16040927463) (lf 1130494776941264932) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 1071971067906097208) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3457357) (lf 872488965) (lf 872488965)) (node (lf 131404458745999) (lf 7822284257551779889168) (lf 131404458745999) (lf 131404458745999)) (node (lf 16174948557) (lf 9371765743541136310324) (lf 16174948557) (lf 16174948557)) (node (lf 69826438291503) (lf 1130538762775740532) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774698310208405636) (lf 810737552788455440) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11511308765289750364200) (lf 7379508364282998194206) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 778333) (lf 9371900858127027437632) (lf 778333) (lf 778333)) (node (lf 134705544077493) (lf 134149814779916) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 156136825651212) (lf 11677491246) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926090784102505085681668) (lf 8264925063722461151272) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 106994141370981130044981282) (lf 1269768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093884496544902529118) (lf 140748494667812) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1384489) (lf 16644595832) (lf 1384489) (lf 1384489)) (node (lf 59928551661581) (lf 9150449846254446313516) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 140754334040102) (lf 66528037642281) (lf 66528037642281)) (node (lf 3391773) (lf 9076843027138708570180) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 1543577607) (lf 1543577607)) (node (lf 12282388627) (lf 112159850332176) (lf 12282388627) (lf 12282388627)) (node (lf 14430150867) (lf 9150593965840568942644) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 140748494503944) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9731956875) (lf 1144021517400522768) (lf 9731956875) (lf 9731956875)) (node (lf 1466523) (lf 7822284265248361283614) (lf 1466523) (lf 1466523)) (node (lf 1826971) (lf 8855392028460266979400) (lf 1826971) (lf 1826971)) (node (lf 140204444672243) (lf 114358739402766) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 123158188507280) (lf 1080971125167358006) (lf 123158188507280) (lf 123158188507280)) (node (lf 1630279) (lf 100066832859176) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 85221546852364) (lf 1876069) (lf 1876069)) (node (lf 141304358904033) (lf 15838576696) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 127554691580068) (lf 6715371526736136437776) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306155323533) (lf 9150593961442522431532) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108474212521) (lf 16375832692) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326245) (lf 9003083079038570184784) (lf 3326245) (lf 3326245)))) (node (node (node (lf 79791760605864921497911300) (lf 3244397) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134152566751396) (lf 9372062961325334003728) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098999269653364932) (lf 7896125297933001785398) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 141303419347177) (lf 134148203675656) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035389073414974177288) (lf 900827139132686376) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105565801316524) (lf 9150503881753393463326) (lf 105565801316524) (lf 105565801316524)) (node (lf 123160135106764) (lf 9371909871923351961676) (lf 123160135106764) (lf 123160135106764)) (node (lf 9372063017957968363702) (lf 140751447654420) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 88255274414891845003001860) (lf 13087801408) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57729796874311) (lf 7896125290236420390952) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676933) (lf 138001863180308) (lf 15906676933) (lf 15906676933)) (node (lf 3260675) (lf 135253889826896) (lf 3260675) (lf 3260675))) (node (node (lf 24741897609229) (lf 9150359758868735950864) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966988943) (lf 100067235512366) (lf 14966988943) (lf 14966988943)) (node (lf 15906726059) (lf 936856485035114564) (lf 15906726059) (lf 15906726059)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 9371756716550672252944) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 9150593962542034059310) (lf 62127843418129) (lf 62127843418129)) (node (lf 1080994218402152652) (lf 1107999867945271376) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42334217707533) (lf 3441023) (lf 42334217707533) (lf 42334217707533)) (node (lf 1107989974220161190) (lf 8855211861385427648542) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2040023) (lf 109964048269376) (lf 2040023) (lf 2040023)) (node (lf 16309182643) (lf 140753326931976) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371463) (lf 11543085091) (lf 47830836371463) (lf 47830836371463)) (node (lf 140750441922748) (lf 139648580960286) (lf 140750441922748) (lf 140750441922748)) (node (lf 1585320401457348688) (lf 9372062999808240975958) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956283625) (lf 1153012775078117412) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 127005338443943) (lf 14362894422) (lf 127005338443943) (lf 127005338443943)) (node (lf 7181279307) (lf 8855247897879028072492) (lf 7181279307) (lf 7181279307)) (node (lf 16577847527) (lf 1098968479434702884) (lf 16577847527) (lf 16577847527)) (node (lf 3244303) (lf 1099009158747635768) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409392645) (lf 3277139) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260750) (lf 105562780467216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16175079633) (lf 7896071253637961613364) (lf 16175079633) (lf 16175079633)) (node (lf 16175194343) (lf 9395339272) (lf 16175194343) (lf 16175194343))) (node (node (lf 918828891447050372) (lf 918841536031588368) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 417835) (lf 9150395795362336374814) (lf 417835) (lf 417835)) (node (lf 778323) (lf 9150593972437638709312) (lf 778323) (lf 778323)) (node (lf 9150688575524852891828) (lf 140746884055052) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 157236471259150) (lf 864790088797028387) (lf 157236471259150) (lf 157236471259150)) (node (lf 125907840344261) (lf 9371729708147047514152) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876163) (lf 138001997414408) (lf 1876163) (lf 1876163)) (node (lf 141304358953199) (lf 114360350015526) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 31338833174537) (lf 17047249022) (lf 31338833174537) (lf 31338833174537)) (node (lf 100344827939109294114947084) (lf 9150485875051465343020) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 13154607172) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 1482805) (lf 9150539902853831098384) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 139650057355316) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913489) (lf 458760) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10671480971) (lf 918841536971112478) (lf 10671480971) (lf 10671480971)) (node (lf 2056347) (lf 105563719991326) (lf 2056347) (lf 2056347)) (node (lf 2056395) (lf 9371909869724328706120) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 135249460641806) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 352291) (lf 12214362166) (lf 352291) (lf 352291)) (node (lf 98531217821732469624815622) (lf 8265006128515753967656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258149) (lf 1130517865075179532) (lf 7047258149) (lf 7047258149)) (node (lf 141303956250817) (lf 2097208) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 15570641060) (lf 8264898028930557345808) (lf 15570641060) (lf 15570641060)) (node (lf 130306960629901) (lf 9372026947921477763116) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835670185) (lf 2097307) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260711) (lf 1153055660595642472) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 31339772796967) (lf 6715371534432717832222) (lf 31339772796967) (lf 31339772796967)) (node (lf 12618104422856248672326) (lf 8855392018564662329398) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9445818464107210014928) (lf 1044942872669356040) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731956877) (lf 963877533915988008) (lf 9731956877) (lf 9731956877)) (node (lf 17114341567) (lf 8855392005370522796062) (lf 17114341567) (lf 17114341567)) (node (lf 6510338079) (lf 136353133035596) (lf 6510338079) (lf 6510338079)) (node (lf 9372058511608756486326) (lf 891803990382395414) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99517145063557) (lf 13422362691) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535120437257) (lf 8265096200508301541416) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 17181925396) (lf 15369543845) (lf 15369543845)) (node (lf 3449251) (lf 17181769832) (lf 3449251) (lf 3449251))) (node (node (lf 11068532865973856059428) (lf 7084333429808762830864) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 16040681615) (lf 7896071250339426730030) (lf 16040681615) (lf 16040681615)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613)) (lf 3309881)))) (node (node (node (node (lf 1204359) (lf 3227975) (lf 1204359) (lf 1204359)) (node (lf 1360112928808026126) (lf 7822239221555506102288) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 62128917192721) (lf 9372026949020989390894) (lf 62128917192721) (lf 62128917192721)) (node (lf 1067481769849749676) (lf 1130537662458789992) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 81000834017446539126980612) (lf 94568939282476) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953558569) (lf 6715398556030482104350) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711852233) (lf 8855355995265201438784) (lf 16711852233) (lf 16711852233)) (node (lf 66528306159669) (lf 639588116658765836) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777044238822162438) (lf 1144021519279570988) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 680003) (lf 7084324435803647606824) (lf 680003) (lf 680003)) (node (lf 15101305041) (lf 9372063005305799114848) (lf 15101305041) (lf 15101305041)) (node (lf 1153058410315284712) (lf 114360215797796) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100617059360903) (lf 15033720928) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772262603) (lf 7084369473998944649260) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 91269867438118) (lf 16577781927) (lf 16577781927)) (node (lf 3490065) (lf 8560181070686570725444) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 8855337954478412857360) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579145) (lf 105565196386356) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194287) (lf 78069083783176) (lf 16175194287) (lf 16175194287))) (node (node (lf 25839664226315) (lf 1080971122617221136) (lf 25839664226315) (lf 25839664226315)) (node (lf 1548459) (lf 7379517371482252951582) (lf 1548459) (lf 1548459)) (node (lf 1827037) (lf 131954281152576) (lf 1827037) (lf 1827037)) (node (lf 66528440377399) (lf 9529638926) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1302673) (lf 1116991674574110772) (lf 1302673) (lf 1302673)) (node (lf 117111747289221) (lf 7822230227550390878248) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 138005084798984) (lf 1892547) (lf 1892547)) (node (lf 9445881521099734106334) (lf 17181229094) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 57728185999397) (lf 6715326490739862650896) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871749) (lf 8265060173910305767468) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789404873) (lf 13959913552) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 9003056051943247773766) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864341) (lf 9371909838938003128336) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 8265006136212335362102) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662138960) (lf 15570108424) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11745353871) (lf 10603487262) (lf 11745353871) (lf 11745353871)) (node (lf 4362575917) (lf 7896107270340352737310) (lf 4362575917) (lf 4362575917)) (node (lf 6510321749) (lf 9372026963314640552008) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421719) (lf 9076734911060837531662) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1400995) (lf 963875879145439267) (lf 1400995) (lf 1400995)) (node (lf 13490512007) (lf 7527172394363048755240) (lf 13490512007) (lf 13490512007)) (node (lf 7852564549) (lf 140754333827084) (lf 7852564549) (lf 7852564549)) (node (lf 1157564758318907584) (lf 17181474884) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 7181033515) (lf 6420241635954756255760) (lf 7181033515) (lf 7181033515)) (node (lf 8707854109071898132620) (lf 8264952088618760306734) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150634525732254580904) (lf 138004279394360) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375405))) (node (node (node (lf 13624254603) (lf 3506547) (lf 13624254603) (lf 13624254603)) (node (lf 30239992635415) (lf 8264898036627138740254) (lf 30239992635415) (lf 30239992635415)) (node (lf 16577650899) (lf 9371909859828724056118) (lf 16577650899) (lf 16577650899)) (node (lf 1153054011731804368) (lf 936857579513495560) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1543675923) (lf 783720904101576748) (lf 1543675923) (lf 1543675923)) (node (lf 12819226783) (lf 8855401012569777553438) (lf 12819226783) (lf 12819226783)) (node (lf 1843423) (lf 9150593983432754987092) (lf 1843423) (lf 1843423)) (node (lf 66528440295481) (lf 16375513110) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6641602578041397330052) (lf 1080976073842098252) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12101532530700077006856) (lf 9371909852132142661672) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7986815079) (lf 16844783638) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 17181818990) (lf 3383707) (lf 3383707))) (node (node (lf 95119232770189) (lf 8264925050528321617936) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065159878) (lf 7527172397661583638574) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 62129722662957) (lf 140754334285892) (lf 62129722662957) (lf 62129722662957)) (lf 3522875)))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 100065222246416) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396716473473078722576) (lf 7379517383576880857140) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 62129856929839) (lf 140754334580840) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95117487743109) (lf 878294295977984016) (lf 95117487743109) (lf 95117487743109)) (node (lf 66524816023605) (lf 9150368773764572102686) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843401) (lf 8265096213702441074752) (lf 1843401) (lf 1843401)) (node (lf 136905641320629) (lf 9395699724) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269899) (lf 1080971124630487086) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 94569274638376) (lf 1728707) (lf 1728707)) (node (lf 2105569) (lf 139654620758136) (lf 2105569) (lf 2105569)) (node (lf 2089211) (lf 134151425392676) (lf 2089211) (lf 2089211))) (node (node (lf 8486322024707362447522) (lf 16107724912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1679437) (lf 7527136367765052981292) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 1130531060959739942) (lf 66528037642343) (lf 66528037642343)) (node (lf 3277077) (lf 8560226106682844512324) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 13221798021) (lf 13221798021)) (node (lf 92487031301390908245950482) (lf 7896125277042280857616) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855446076609772716176) (lf 9371846808334429126708) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114718439) (lf 108856348950536) (lf 17114718439) (lf 17114718439))) (node (node (lf 25840603750411) (lf 10939924496) (lf 25840603750411) (lf 25840603750411)) (node (lf 1564843) (lf 9150404802561591132190) (lf 1564843) (lf 1564843)) (node (lf 1810587) (lf 139650862661696) (lf 1810587) (lf 1810587)) (node (lf 69826975260759) (lf 91268994875406) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1581201) (lf 864791188308672547) (lf 1581201) (lf 1581201)) (node (lf 7822338331541218279556) (lf 7527091329569755938856) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 738675560435449868) (lf 1925283) (lf 1925283)) (node (lf 9408965512754617893054) (lf 1153035864956862502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10920940896786378440740) (lf 9150296708473952649232) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 130306155323589) (lf 8855392013067104190508) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803301) (lf 15838961772) (lf 136905372803301) (lf 136905372803301)) (node (lf 3195173) (lf 1153055658313941062) (lf 3195173) (lf 3195173)))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 40133315338247) (lf 40133315338247)) (node (lf 134702322573477) (lf 9150666003643397701648) (lf 134702322573477) (lf 134702322573477)) (node (lf 16443416787) (lf 9371810780636921724982) (lf 16443416787) (lf 16443416787)) (node (lf 132507192107217) (lf 2097160) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 44531361898509) (lf 1144021518340046878) (lf 44531361898509) (lf 44531361898509)) (node (lf 499757) (lf 9371846796239801221150) (lf 499757) (lf 499757)) (node (lf 761941) (lf 8265096220299510841420) (lf 761941) (lf 761941)) (node (lf 140204310323383) (lf 2097172) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 55528894308389) (lf 1116998271643877440) (lf 55528894308389) (lf 55528894308389)) (node (lf 1646665) (lf 9150485872852442087464) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 137999715434516) (lf 16443580645) (lf 16443580645)) (node (lf 3187075) (lf 127557308317776) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 7379472327789397770256) (lf 11745452171) (lf 11745452171)) (node (lf 14027415695) (lf 7379517380278345973806) (lf 14027415695) (lf 14027415695)) (node (lf 7449960523) (lf 138005219033144) (lf 7449960523) (lf 7449960523)) (lf 3457327))) (node (node (node (lf 7453250302387237781643) (lf 3449251) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512781245968695318) (lf 9371702681051725103134) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108007568553951430) (lf 9150666024534118629430) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 7986896979) (lf 140750776483848) (lf 7986896979) (lf 7986896979))) (node (node (lf 5704425491) (lf 864785690750451747) (lf 5704425491) (lf 5704425491)) (node (lf 1581121) (lf 9150593953745941037086) (lf 1581121) (lf 1581121)) (node (lf 14967038111) (lf 131955623329876) (lf 14967038111) (lf 14967038111)) (node (lf 1693419988264484920) (lf 936856480001851414) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 8412526040113556504708) (lf 1144026468625399884) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399367) (lf 9372062974519473537064) (lf 14027399367) (lf 14027399367)) (node (lf 7449927719) (lf 138004682096662) (lf 7449927719) (lf 7449927719)) (node (lf 3260681) (lf 1098986069003108408) (lf 3260681) (lf 3260681))) (node (node (lf 130304812884133) (lf 9371729694952907980816) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978771065127054) (lf 8855355985369596788782) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 110016382146554406048989228) (lf 1130531063107223622) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3440961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 8855247882485865283600) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535388905489) (lf 116559910174766) (lf 44535388905489) (lf 44535388905489)) (node (lf 132507057823917) (lf 1130531063778312272) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1140957189) (lf 3359103) (lf 1140957189) (lf 1140957189)) (node (lf 135252682399922) (lf 7527046288075924013086) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843415) (lf 7527172407557188288576) (lf 1843415) (lf 1843415)) (node (lf 16443662515) (lf 1099005860212703240) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 963864884028997667) (lf 30238650327059) (lf 30238650327059)) (node (lf 21475369016) (lf 9372026940224896368670) (lf 21475369016) (lf 21475369016)) (node (lf 1585320401457348688) (lf 9371954913417183887446) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141303956300009) (lf 140753058463766) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 88859811120682653817520134) (lf 1117010363385823299) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15638077641) (lf 7084360466799689891884) (lf 15638077641) (lf 15638077641)) (node (lf 16577798375) (lf 11007123492) (lf 16577798375) (lf 16577798375)) (node (lf 3244301) (lf 1098992666072973368) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 8265006115321614434320) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432081) (lf 7379562419573154644020) (lf 14027432081) (lf 14027432081)) (node (lf 13503521126143666995246) (lf 140754334679156) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 918813498284261508) (lf 864780748316999696) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 761939) (lf 8855401031261475225664) (lf 761939) (lf 761939)) (node (lf 1117027414004498644) (lf 135249326424076) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1302559) (lf 13087653934) (lf 1302559) (lf 1302559)) (node (lf 97926681079912863791333380) (lf 8855220874082240544808) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 2056200) (lf 1892581) (lf 1892581)) (node (lf 1720444884832141422) (lf 1153049058962374692) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 31338833174565) (lf 1144050653250650179) (lf 31338833174565) (lf 31338833174565)) (node (lf 100344827939109294114947140) (lf 105564659515436) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 1269816) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440925) (lf 1153049061109858372) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 2617319431) (lf 2617319431)) (node (lf 16308953267) (lf 9371864802941729341456) (lf 16308953267) (lf 16308953267)) (node (lf 16309199059) (lf 123157382692916) (lf 16309199059) (lf 16309199059)) (node (lf 1974385) (lf 11140382728) (lf 1974385) (lf 1974385))) (node (node (lf 9731956871) (lf 878294296917508126) (lf 9731956871) (lf 9731956871)) (node (lf 2056371) (lf 7896071241543333707806) (lf 2056371) (lf 2056371)) (node (lf 1728715) (lf 116561655005256) (lf 1728715) (lf 1728715)) (node (lf 136905775538391) (lf 127552879132686) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1335331) (lf 1116992771199516707) (lf 1335331) (lf 1335331)) (node (lf 56630687899719) (lf 9371765736944066543656) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726437) (lf 882790748511567884) (lf 7315726437) (lf 7315726437)) (node (lf 141304358904001) (lf 15972810808) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 127554691580068) (lf 7084306408210998558736) (lf 127554691580068) (lf 127554691580068)) (node (lf 130306960629957) (lf 123156845821996) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803273) (lf 16846323828) (lf 136905372803273) (lf 136905372803273)) (node (lf 3162407) (lf 9076897076931306881104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740205152082650513412) (lf 3260781) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1098981675319574692) (lf 139647641436176) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 112162400469046) (lf 1761367) (lf 1761367)) (node (lf 132507057856721) (lf 17180327944) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023080250851340) (lf 918826693899681832) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12953575607) (lf 112160789856286) (lf 12953575607) (lf 12953575607)) (node (lf 1826911) (lf 123158993305676) (lf 1826911) (lf 1826911)) (node (lf 9372063017957968232630) (lf 140753863868436) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 99517413531813) (lf 918844288233209928) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535120453641) (lf 8855355982071061905448) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906676901) (lf 138004279394324) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 17181573200) (lf 3293443) (lf 3293443))) (node (node (lf 33538124849165) (lf 94567664025616) (lf 33538124849165) (lf 33538124849165)) (node (lf 16040730767) (lf 9371765740242601426990) (lf 16040730767) (lf 16040730767)) (node (lf 16040943819) (lf 1130517868833275972) (lf 16040943819) (lf 16040943819)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 61026049810471) (lf 7084369458605781860368) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192777) (lf 123156980039726) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994218402152620) (lf 140751448268880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 3020005381) (lf 3473791) (lf 3020005381) (lf 3020005381)) (node (lf 35737953558581) (lf 9150359766565317345310) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101239497) (lf 9371846814931498893376) (lf 15101239497) (lf 15101239497)) (node (lf 9224480056519836713138) (lf 140753863868424) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 47832447049751) (lf 11544059948) (lf 47832447049751) (lf 47832447049751)) (node (lf 565315) (lf 6420241649148895789096) (lf 565315) (lf 565315)) (node (lf 193520556818512) (lf 139652339056726) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249018101) (lf 11006312484) (lf 17249018101) (lf 17249018101))) (node (node (lf 100616656707719) (lf 1144031966183538774) (lf 100616656707719) (lf 100616656707719)) (node (lf 5167996939) (lf 9150395803058917769260) (lf 5167996939) (lf 5167996939)) (node (lf 16040911047) (lf 1130537657895387172) (lf 16040911047) (lf 16040911047)) (node (lf 3375377) (lf 140753863868472) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 2483134469) (lf 2483134469)) (node (lf 1071961176664227982) (lf 9371810759746200797200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101206673) (lf 8265006135112823734324) (lf 15101206673) (lf 15101206673)) (node (lf 132507192058031) (lf 76969572139016) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828891648401540) (lf 954842291477176336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1414197357230571562) (lf 98966650126366) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 778315) (lf 123158187999296) (lf 778315) (lf 778315)) (node (lf 1103514964915290292) (lf 9076734909961325903884) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1288081172555022350) (lf 864790095440904244) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 112713432342661) (lf 6715425583125804515368) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876131) (lf 138002668584968) (lf 1876131) (lf 1876131)) (node (lf 141304358953183) (lf 127554489745446) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 57728185999399) (lf 6346391609265000529936) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114897932) (lf 109962706092076) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487591464) (lf 16845930564) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3359007) (lf 9002947965552190685254) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617434119) (lf 3539297) (lf 2617434119) (lf 2617434119)) (node (lf 29140480991253) (lf 116557896908816) (lf 29140480991253) (lf 29140480991253)) (node (lf 16309182611) (lf 7379562420672666271798) (lf 16309182611) (lf 16309182611)) (node (lf 62129722695761) (lf 13153894408) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 11745222795) (lf 963877533244899358) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 9371810767442782191646) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1663131) (lf 123158724870216) (lf 1663131) (lf 1663131)) (node (lf 140204444672183) (lf 17181032462) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 417827) (lf 13087719478) (lf 417827) (lf 417827)) (node (lf 12027736550504384708614) (lf 8855301938875533361192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852630117) (lf 1130531059214909452) (lf 7852630117) (lf 7852630117)) (node (lf 141303419248833) (lf 108864805060676) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1400875) (lf 9150341744470226436112) (lf 1400875) (lf 1400875)) (node (lf 8707854109071898132676) (lf 136350985551916) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150666052579048063176) (lf 2097403) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 1153056760107286632) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9814001136676590682123) (lf 3457393) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 31339772698647) (lf 7084306415907579953182) (lf 31339772698647) (lf 31339772698647)) (node (lf 12617996332616565440534) (lf 116560447045686) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153054011731837160) (lf 1098986069003108360) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14026940559) (lf 11275624488) (lf 14026940559) (lf 14026940559)) (node (lf 12819292335) (lf 9150539910550412492830) (lf 12819292335) (lf 12819292335)) (node (lf 8523604055) (lf 139651667968076) (lf 8523604055) (lf 8523604055)) (node (lf 2039929) (lf 458774) (lf 2039929) (lf 2039929))) (node (node (lf 125906229469349) (lf 13423370312) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 116559507521576) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 137999849668630) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3482023) (lf 134156257230956) (lf 3482023) (lf 3482023))) (node (node (lf 11068532857727317475340) (lf 7527055287578597376016) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14966907023) (lf 8265006131814288850990) (lf 14966907023) (lf 14966907023)) (node (lf 62129722712141) (lf 1130537660042870852) (lf 62129722712141) (lf 62129722712141)) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3260743) (lf 1335431) (lf 1335431)) (node (lf 1360147563759878182) (lf 8264961079325340647440) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 12396716473473078755400) (lf 136351119769646) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1080994217999302828) (lf 1108013062084804712) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 95117487743115) (lf 878288798419763216) (lf 95117487743115) (lf 95117487743115)) (node (lf 66524816023607) (lf 7084333437505344225310) (lf 66524816023607) (lf 66524816023607)) (node (lf 1745097) (lf 9150503900445091135552) (lf 1745097) (lf 1745097)) (node (lf 66528306044981) (lf 9395421196) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10256777044239291965446) (lf 878301994572759086) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1614019) (lf 7527046293573482151976) (lf 1614019) (lf 1614019)) (node (lf 1843421) (lf 139653010145376) (lf 1843421) (lf 1843421)) (node (lf 1040507) (lf 127554355527716) (lf 1040507) (lf 1040507))) (node (node (lf 127005875364007) (lf 15033172035) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758980235) (lf 7379517379178834346028) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 137999849816102) (lf 15503777959) (lf 15503777959)) (node (lf 3522833) (lf 9002902928456405270596) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 4630814725) (lf 4630814725)) (node (lf 7717953587) (lf 9150485859658302554128) (lf 7717953587) (lf 7717953587)) (node (lf 114912724066449) (lf 9371810779537410097204) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114718443) (lf 91262015422472) (lf 17114718443) (lf 17114718443))) (node (node (lf 17043571204103) (lf 1116971880478695440) (lf 17043571204103) (lf 17043571204103)) (node (lf 1548443) (lf 7527091324072197799966) (lf 1548443) (lf 1548443)) (node (lf 1810643) (lf 9372026958916594040896) (lf 1810643) (lf 1810643)) (node (lf 69827109511255) (lf 140747017994254) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1581215) (lf 12080930868) (lf 1581215) (lf 1581215)) (node (lf 125907840311429) (lf 8264952085320225423400) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 135250333057032) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106302) (lf 1098969576328593446) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57727112224777) (lf 7379409277394614468624) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713566560397) (lf 9150503889449974857772) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404841) (lf 16846028880) (lf 132506789404841) (lf 132506789404841)) (node (lf 3490079) (lf 9076843028238220197958) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 64324987297813) (lf 9150593946049359642640) (lf 64324987297813) (lf 64324987297813)) (node (lf 12544308438262509879364) (lf 8855301946572114755638) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1657386792527921232) (lf 15972810760) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 6420178585566483398790) (lf 10940039198) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 532541) (lf 8855337962174994251806) (lf 532541) (lf 532541)) (node (lf 6510321741) (lf 136352864600136) (lf 6510321741) (lf 6510321741)) (node (lf 140204310421687) (lf 1153035863346249742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1466531) (lf 963877535526600768) (lf 1466531) (lf 1466531)) (node (lf 15503909063) (lf 7822320299542938452008) (lf 15503909063) (lf 15503909063)) (node (lf 7852564517) (lf 747682759824424974) (lf 7852564517) (lf 7852564517)) (node (lf 9482770504547611443392) (lf 114362497499206) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 11745468587) (lf 6641602564839673528336) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 9150395804158429397038) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150666052579047833768) (lf 138004682096696) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391789))) (node (node (node (lf 11476787339) (lf 3252619) (lf 11476787339) (lf 11476787339)) (node (lf 65424633258007) (lf 8855193846986918133790) (lf 65424633258007) (lf 65424633258007)) (node (lf 14967038151) (lf 9150593966940080570422) (lf 14967038151) (lf 14967038151)) (node (lf 1153054011597586640) (lf 1044943972181000200) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 5570224147) (lf 878297596391964716) (lf 5570224147) (lf 5570224147)) (node (lf 17114325167) (lf 9150548917749667250206) (lf 17114325167) (lf 17114325167)) (node (lf 17114603743) (lf 123159530176596) (lf 17114603743) (lf 17114603743)) (node (lf 66528306077753) (lf 2097174) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 8412526040113757855906) (lf 1117004865827602499) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455614661) (lf 9150593959243499175976) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274567) (lf 138001863180310) (lf 7047274567) (lf 7047274567)) (node (lf 3178761) (lf 17181868148) (lf 3178761) (lf 3178761))) (node (node (lf 130303739125925) (lf 8855220860888101011472) (lf 130303739125925) (lf 130303739125925)) (node (lf 999913480043151502) (lf 9150485876150976970798) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 62129722466349) (lf 936857584546742342) (lf 62129722466349) (lf 62129722466349)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3195211) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 9371765723749927010320) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553901350691461164236816) (lf 7527091336166825705524) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 62129856897071) (lf 1130537662727225452) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 112709673787525) (lf 774708755769425936) (lf 112709673787525) (lf 112709673787525)) (node (lf 66524279119913) (lf 95668115193886) (lf 66524279119913) (lf 66524279119913)) (node (lf 2040033) (lf 8855392024062220468288) (lf 2040033) (lf 2040033)) (node (lf 134706483601589) (lf 114358605185036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 156134677839884) (lf 1116988373153112110) (lf 156134677839884) (lf 156134677839884)) (node (lf 1613893) (lf 9371720700947792756776) (lf 1613893) (lf 1613893)) (node (lf 17248821457) (lf 1269883) (lf 17248821457) (lf 17248821457)) (node (lf 2056435) (lf 135250937036836) (lf 2056435) (lf 2056435))) (node (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162629) (lf 7822284272944942678060) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642341) (lf 1130534359494672422) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277079) (lf 9002947964452679057476) (lf 3277079) (lf 3277079)))) (node (node (node (lf 107763146522757) (lf 3391835) (lf 107763146522757) (lf 107763146522757)) (node (lf 12282405043) (lf 8265060158517142978576) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8265060178308352278580) (lf 5839167571) (lf 5839167571)) (node (lf 140203773452463) (lf 114354578178056) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750407) (lf 9664225296) (lf 25840603750407) (lf 25840603750407)) (node (lf 1564827) (lf 100066161770526) (lf 1564827) (lf 1564827)) (node (lf 1827027) (lf 8855355999663247949896) (lf 1827027) (lf 1827027)) (node (lf 69826975162455) (lf 747675607227482126) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1843345) (lf 878307492667850806) (lf 1843345) (lf 1843345)) (node (lf 8412634141899923931268) (lf 7896026211044618059816) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 10403020812) (lf 1990851) (lf 1990851)) (node (lf 141304358969585) (lf 1153049059096592422) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10920940896786378440712) (lf 86871082516496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912724033677) (lf 116559775957036) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388489) (lf 16846258284) (lf 132506789388489) (lf 132506789388489)) (node (lf 3227941) (lf 9003056057440805912656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 40134926016521) (lf 3342697) (lf 40134926016521) (lf 40134926016521)) (node (lf 103366241173668) (lf 131951059927056) (lf 103366241173668) (lf 103366241173668)) (node (lf 14832804037) (lf 9150485880549023481910) (lf 14832804037) (lf 14832804037)) (node (lf 141303419363561) (lf 107756703383560) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361898505) (lf 774711505823563816) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953559221) (lf 7822338308443889827870) (lf 12953559221) (lf 12953559221)) (node (lf 761933) (lf 116561923440716) (lf 761933) (lf 761933)) (node (lf 140204310192311) (lf 114354578456596) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 29140078338053) (lf 12885426211) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 109962437656616) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241477) (lf 1269780) (lf 15638241477) (lf 15638241477)) (node (lf 3195139) (lf 129756331606096) (lf 3195139) (lf 3195139))) (node (node (lf 15772016811) (lf 7527046280379342618640) (lf 15772016811) (lf 15772016811)) (node (lf 14966988999) (lf 7527091332868290822190) (lf 14966988999) (lf 14966988999)) (node (lf 109412288176133265261412394) (lf 17181925432) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3506479))) (node (node (node (lf 1155085) (lf 3539321) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 6420241643651337650206) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101255893) (lf 131953610063926) (lf 15101255893) (lf 15101255893)) (node (lf 7986896947) (lf 1044949469739221000) (lf 7986896947) (lf 7986896947))) (node (node (lf 3556941829) (lf 864785697394393132) (lf 3556941829) (lf 3556941829)) (node (lf 175926223011896) (lf 123155906297886) (lf 175926223011896) (lf 175926223011896)) (node (lf 2089183) (lf 9372026969911710318676) (lf 2089183) (lf 2089183)) (node (lf 1693419988130267192) (lf 1044942872669356054) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 1368103) (lf 1080980471888609364) (lf 1368103) (lf 1368103)) (node (lf 15638012103) (lf 139649252048936) (lf 15638012103) (lf 15638012103)) (node (lf 7986798663) (lf 135250333057046) (lf 7986798663) (lf 7986798663)) (node (lf 3293449) (lf 1098987168514752568) (lf 3293449) (lf 3293449))) (node (node (lf 130303739076749) (lf 6715425569931664982032) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 9150503890549486485550) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057873101) (lf 1130538759688732742) (lf 132507057873101) (lf 132507057873101)) (lf 3473729))))) (node (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 8707709974640019669132) (lf 9150395787665754980368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62128917192781) (lf 9371900848231422787630) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057627309) (lf 1130533262801600592) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3020038157) (lf 3383707) (lf 3020038157) (lf 3020038157)) (node (lf 135252212596902) (lf 7822194193255813709854) (lf 135252212596902) (lf 135252212596902)) (node (lf 16711868617) (lf 8855337980866691924032) (lf 16711868617) (lf 16711868617)) (node (lf 16577880275) (lf 1108013059601661960) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 1008900885470511148) (lf 47830836371475) (lf 47830836371475)) (node (lf 17248559295) (lf 136350046027806) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 131955757547606) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17249018103) (lf 140753863868438) (lf 17249018103) (lf 17249018103))) (node (node (lf 100617059377319) (lf 14362001443) (lf 100617059377319) (lf 100617059377319)) (node (lf 1044949476249747652) (lf 7527082324569524437036) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 16845668388) (lf 15638257863) (lf 15638257863)) (node (lf 3162383) (lf 140751447654456) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 8855301925681393827856) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948553) (lf 7527136372163099492404) (lf 16174948553) (lf 16174948553)) (node (lf 16175194347) (lf 140753998405750) (lf 16175194347) (lf 16175194347))) (node (node (lf 7527046280383705464964) (lf 900827137522073616) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 499755) (lf 7896017198347805163550) (lf 499755) (lf 499755)) (node (lf 761931) (lf 9150548936441364922432) (lf 761931) (lf 761931)) (node (lf 1117027414004498612) (lf 17181016076) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 157232243326990) (lf 1144021519413788718) (lf 157232243326990) (lf 157232243326990)) (node (lf 97926681115941660810297348) (lf 9150368779262130241576) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925349) (lf 16844783624) (lf 1925349) (lf 1925349)) (node (lf 1720444884832141406) (lf 11140530214) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 22542605918217) (lf 17046986878) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344237589254090412032012) (lf 9371810775139363586092) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66527500509225) (lf 1007672) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473693) (lf 1153051260133146692) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 4764803079) (lf 4764803079)) (node (lf 16308920467) (lf 8265096187314162008080) (lf 16308920467) (lf 16308920467)) (node (lf 14295916691) (lf 9371954894725486215220) (lf 14295916691) (lf 14295916691)) (node (lf 62129856946281) (lf 891803990382395400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671497359) (lf 774708756708950046) (lf 10671497359) (lf 10671497359)) (node (lf 1400987) (lf 8855301933377975222302) (lf 1400987) (lf 1400987)) (node (lf 2056403) (lf 9371900862525073948744) (lf 2056403) (lf 2056403)) (node (lf 136905775538359) (lf 130851414065166) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 303139) (lf 1116999922186387510) (lf 303139) (lf 303139)) (node (lf 12027664485213765386246) (lf 7527136365566029725736) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852597349) (lf 1130511268005314572) (lf 7852597349) (lf 7852597349)) (node (lf 141304358772929) (lf 16375513144) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127554691580068) (lf 7379454313390888255504) (lf 127554691580068) (lf 127554691580068)) (node (lf 121509793800333) (lf 9150666019036560490540) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803241) (lf 16510050422) (lf 136905372803241) (lf 136905372803241)) (node (lf 3211559) (lf 1153055658985029712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9740205152083120300038) (lf 3211631) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 134153036538020) (lf 6346436652957855711262) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426781003799) (lf 9371864823832450269238) (lf 65426781003799) (lf 65426781003799)) (node (lf 141303419347153) (lf 891820483057057800) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1225023080250851336) (lf 918841537642201128) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12953575599) (lf 9371864810638310735902) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 131955086458956) (lf 6510338135) (lf 6510338135)) (node (lf 9150697582724241866934) (lf 11006148630) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 95119098552453) (lf 963880284506996808) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 9150503887250951602216) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547845) (lf 134150821412884) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 130857453863016) (lf 3326211) (lf 3326211))) (node (node (lf 59926403915789) (lf 9371720687753653223440) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040681671) (lf 7527136368864564609070) (lf 16040681671) (lf 16040681671)) (node (lf 16040943787) (lf 1044942876092203076) (lf 16040943787) (lf 16040943787)) (lf 3178809)))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1597573) (lf 1597573)) (node (lf 61026049810447) (lf 7379517363785671557136) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750363153) (lf 9371954891426951331886) (lf 53331750363153) (lf 53331750363153)) (node (lf 8855504637150434525356) (lf 140754334384208) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 5167489029) (lf 3506559) (lf 5167489029) (lf 5167489029)) (node (lf 31339772813353) (lf 94568603549726) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950549) (lf 7822338327135587500096) (lf 16711950549) (lf 16711950549)) (node (lf 2007157) (lf 140753998102536) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984199) (lf 11543273516) (lf 47832446984199) (lf 47832446984199)) (node (lf 581699) (lf 6641602578033813061672) (lf 581699) (lf 581699)) (node (lf 193520556802128) (lf 131956428636256) (lf 193520556802128) (lf 193520556802128)) (node (lf 16712114409) (lf 107763145932836) (lf 16712114409) (lf 16712114409))) (node (node (lf 127005875314855) (lf 1117015860944044067) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328511995280900106) (lf 98967589650476) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16040911015) (lf 11141341222) (lf 16040911015) (lf 16040911015)) (node (lf 3408145) (lf 140753998102584) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 7527172381168909221904) (lf 1466419) (lf 1466419)) (node (lf 16174948497) (lf 8855301945472603127860) (lf 16174948497) (lf 16174948497)) (node (lf 17114734831) (lf 747675606019325960) (lf 17114734831) (lf 17114734831))) (node (node (lf 1171471) (lf 954870333050617872) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 9371756724247253647390) (lf 1564861) (lf 1564861)) (node (lf 1007711) (lf 9371954901322555981888) (lf 1007711) (lf 1007711)) (node (lf 1117027413064843444) (lf 1153035863212032012) (lf 1117027413064843444) (lf 1117027413064843444))) (node (node (lf 12819095695) (lf 1008905279020367907) (lf 12819095695) (lf 12819095695)) (node (lf 125907571875973) (lf 7379508369780556333096) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 138004279394312) (lf 1925351) (lf 1925351)) (node (lf 141304358953151) (lf 134151559610406) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 57727112241161) (lf 6420178585559972954128) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724082885) (lf 9371846803936382615596) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205353373736) (lf 13288824902) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3408159) (lf 9076734941847163109446) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3162467) (lf 4764917767) (lf 4764917767)) (node (lf 31339638464533) (lf 9371900831738748370960) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 7527136373262611120182) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13577312605488510992464) (lf 13288128520) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671480967) (lf 1080971123556745246) (lf 10671480967) (lf 10671480967)) (node (lf 1548349) (lf 7527172388865490616350) (lf 1548349) (lf 1548349)) (node (lf 9224371956932425629850) (lf 9150666034429723279432) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905775440055) (lf 936826793187803150) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 1351843) (lf 1351843)) (node (lf 14430052551) (lf 9150449844055423057960) (lf 14430052551) (lf 14430052551)) (node (lf 7315693637) (lf 1130533258238197772) (lf 7315693637) (lf 7315693637)) (node (lf 1157564758855909600) (lf 114362363281476) (lf 1157564758855909600) (lf 1157564758855909600))) (node (node (lf 3154485291) (lf 92368640737296) (lf 3154485291) (lf 3154485291)) (node (lf 8117504253868195217548) (lf 9372062976718496792620) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579048063144) (lf 138001863180344) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326247) (lf 1153056760912593012) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 65424767508519) (lf 7379454321087469649950) (lf 65424767508519) (lf 65424767508519)) (node (lf 12618104422856248672278) (lf 8855401025763917086774) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1085498367919587536) (lf 1107993268392067080) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14026940557) (lf 13087604776) (lf 14026940557) (lf 14026940557)) (node (lf 12819292319) (lf 116558836432926) (lf 12819292319) (lf 12819292319)) (node (lf 6376054815) (lf 8265105231896812109908) (lf 6376054815) (lf 6376054815)) (node (lf 66528440393833) (lf 13288128534) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 99517413499013) (lf 1144024269602144328) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 9150548923247225389096) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 1269782) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 17181802604) (lf 3514795) (lf 3514795))) (node (node (lf 11068532865973856059404) (lf 7822203192758487072784) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040648847) (lf 9150449847353957941294) (lf 16040648847) (lf 16040648847)) (node (lf 62129722712109) (lf 1130538759554515012) (lf 62129722712109) (lf 62129722712109)) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3293511) (lf 1597575) (lf 1597575)) (node (lf 1360147563759878158) (lf 8855256889685120040976) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 12396716465226405969936) (lf 9372062977818008420398) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 1130538761970434152) (lf 1957999) (lf 1957999))) (node (node (lf 112709673787531) (lf 756694357259911184) (lf 112709673787531) (lf 112709673787531)) (node (lf 66524279136297) (lf 7527055295275178770462) (lf 66524279136297) (lf 66524279136297)) (node (lf 2040021) (lf 112163071557696) (lf 2040021) (lf 2040021)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1302683) (lf 864786790262095907) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 7895981175048344272936) (lf 1630403) (lf 1630403)) (node (lf 17248821457) (lf 9372063014101892137072) (lf 17248821457) (lf 17248821457)) (node (lf 1007731) (lf 129753378816036) (lf 1007731) (lf 1007731))) (node (node (lf 127005338427527) (lf 15033983072) (lf 127005338427527) (lf 127005338427527)) (node (lf 1925323) (lf 9150404810258172526636) (lf 1925323) (lf 1925323)) (node (lf 9076870068535266164902) (lf 1130511269750145062) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 9076689904751377694788) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 3691405331) (lf 109960827043856) (lf 3691405331) (lf 3691405331)) (node (lf 132506252353741) (lf 9150485879449511854132) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485231) (lf 180232) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 25839664226311) (lf 1116999919636250640) (lf 25839664226311) (lf 25839664226311)) (node (lf 2056381) (lf 7896026205547059920926) (lf 2056381) (lf 2056381)) (node (lf 1810635) (lf 136352327729216) (lf 1810635) (lf 1810635)) (node (lf 69827109511223) (lf 6125057700878335901710) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1843359) (lf 12080144436) (lf 1843359) (lf 1843359)) (node (lf 125908377182341) (lf 98967321215016) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 138005219033096) (lf 1990891) (lf 1990891)) (node (lf 9445881521099733975230) (lf 140748628885542) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57728185999369) (lf 7526983229984559317008) (lf 57728185999369) (lf 57728185999369)) (node (lf 130305886871693) (lf 112161729380396) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835915945) (lf 15570526312) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 1153049061244076102) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 13356032135) (lf 13356032135)) (node (lf 93089501971846011145191444) (lf 123154966773776) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 12544308438262509879316) (lf 9150449851752004452406) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 132507192107241) (lf 16375513096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187857) (lf 10603749406) (lf 1187857) (lf 1187857)) (node (lf 4094074925) (lf 9150485867354883948574) (lf 4094074925) (lf 4094074925)) (node (lf 794717) (lf 9372062992111659581512) (lf 794717) (lf 794717)) (node (lf 135805995245751) (lf 11006148628) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1351717) (lf 1080969471201902627) (lf 1351717) (lf 1351717)) (node (lf 14430036103) (lf 8265042157312772997160) (lf 14430036103) (lf 14430036103)) (node (lf 6778560549) (lf 10403037198) (lf 6778560549) (lf 6778560549)) (node (lf 1157561459784024256) (lf 127556637229126) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 11611234443) (lf 6715389541134645952528) (lf 11611234443) (lf 11611234443)) (node (lf 8707854109071898083468) (lf 98967723868206) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150666052578913616040) (lf 134150821412920) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3457325))) (node (node (node (lf 13624270987) (lf 3342711) (lf 13624270987) (lf 13624270987)) (node (lf 65424633159703) (lf 9150341752166807830558) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577650887) (lf 123157516910646) (lf 16577650887) (lf 16577650887)) (node (lf 1990771) (lf 1098987168514752520) (lf 1990771) (lf 1990771))) (node (node (lf 115460667555987) (lf 810742494416699427) (lf 115460667555987) (lf 115460667555987)) (node (lf 17114325151) (lf 117658348077086) (lf 17114325151) (lf 17114325151)) (node (lf 1827031) (lf 9371954912317672259668) (lf 1827031) (lf 1827031)) (node (lf 1693419988264583272) (lf 114354578456598) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8412490009117514285188) (lf 13690830915) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512069) (lf 123156577386536) (lf 13490512069) (lf 13490512069)) (node (lf 7047274535) (lf 138004279394326) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 936856480001851448) (lf 3211529) (lf 3211529))) (node (node (lf 130303739125901) (lf 9150368766067990708240) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071971074081079438) (lf 109962840309806) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 59930162339885) (lf 1130517868967493702) (lf 59930162339885) (lf 59930162339885)) (lf 3375425)))) (node (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131403384971407) (lf 7379562399781945344016) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027432137) (lf 8264961099116549947444) (lf 14027432137) (lf 14027432137)) (node (lf 69826572574767) (lf 140754334613612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 112711552868493) (lf 878296495001272336) (lf 112711552868493) (lf 112711552868493)) (node (lf 66524816023593) (lf 9371729702649489375262) (lf 66524816023593) (lf 66524816023593)) (node (lf 2040009) (lf 9150539929242110165056) (lf 2040009) (lf 2040009)) (node (lf 136905641205941) (lf 129751768203276) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 156136825323532) (lf 11677319203) (lf 156136825323532) (lf 156136825323532)) (node (lf 46734412161093) (lf 6715398561528040243240) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 16844505096) (lf 843877) (lf 843877)) (node (lf 2056427) (lf 17181212708) (lf 2056427) (lf 2056427))) (node (node (lf 8486322021408760414342) (lf 16644333688) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535388872717) (lf 7896071249239915102252) (lf 44535388872717) (lf 44535388872717)) (node (lf 57731139051561) (lf 1130537658029604902) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293463) (lf 9076734940747651481668) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 12148170899) (lf 8855355968876922372112) (lf 12148170899) (lf 12148170899)) (node (lf 7718215763) (lf 8265105214304626065460) (lf 7718215763) (lf 7718215763)) (node (lf 16040911023) (lf 127550328324104) (lf 16040911023) (lf 16040911023))) (node (node (lf 9961448974183116652550) (lf 13087408144) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056383) (lf 7379562407478526738462) (lf 2056383) (lf 2056383)) (node (lf 1827019) (lf 112163608428616) (lf 1827019) (lf 1827019)) (node (lf 69826975031351) (lf 9529917454) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1843393) (lf 900827140072210486) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 8264961092519480180776) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990819) (lf 9396248588) (lf 1990819) (lf 1990819)) (node (lf 141304358969569) (lf 13959299128) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 128104447402149) (lf 9371657637358869921808) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960662733) (lf 9371900847131911159852) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789388457) (lf 15973179502) (lf 132506789388457) (lf 132506789388457)) (node (lf 3260709) (lf 9076843033735778336848) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3359083) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1098981675319574692) (lf 9372026932528314974224) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 16443482325) (lf 109963377180726) (lf 16443482325) (lf 16443482325)) (node (lf 132507192074449) (lf 114354578456584) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361882121) (lf 810740302842593320) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953559213) (lf 7896125284738862252062) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 8855401037858544992332) (lf 15101305037) (lf 15101305037)) (node (lf 135805189939383) (lf 134148203675668) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 88253503491431971867082756) (lf 12886237248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259987013) (lf 9371846801737359360040) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241445) (lf 2056212) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 130855843250256) (lf 3219847) (lf 3219847))) (node (node (lf 8633859947400709554314) (lf 7822194185559232315408) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040730823) (lf 7896026214343152943150) (lf 16040730823) (lf 16040730823)) (node (lf 16040960235) (lf 891820488761327684) (lf 16040960235) (lf 16040960235)) (lf 3277107))) (node (node (node (lf 1140957195) (lf 3187075) (lf 1140957195) (lf 1140957195)) (node (lf 135802505322663) (lf 6641602572536254922782) (lf 135802505322663) (lf 135802505322663)) (node (lf 14430150857) (lf 9372026953419035902006) (lf 14430150857) (lf 14430150857)) (node (lf 111830139851395719213236274) (lf 1098992666072973320) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5704425477) (lf 900814494413422636) (lf 5704425477) (lf 5704425477)) (node (lf 175926223011896) (lf 9371954882630858309662) (lf 175926223011896) (lf 175926223011896)) (node (lf 1826975) (lf 136353669906516) (lf 1826975) (lf 1826975)) (node (lf 141303956300021) (lf 1044949469739221014) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 30239724216359) (lf 14227767363) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027399365) (lf 7084333445201925619756) (lf 14027399365) (lf 14027399365)) (node (lf 7986798631) (lf 138005219033110) (lf 7986798631) (lf 7986798631)) (node (lf 3326217) (lf 1044949469739221048) (lf 3326217) (lf 3326217))) (node (node (lf 846771849111306380) (lf 7084360451406527102992) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 112161863598126) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 140750777180230) (lf 132507057873069) (lf 132507057873069)) (lf 3506497))))))
set_option maxRecDepth 524288 in
private def p34240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21dc3e7513f8da20a1a19fc315067d44c618a8039226144f61c883f880d3052403450ef808a15fc87745fb8bb217ea3aec8810eba01fc002513b81e6044a89cc0f3020544de2998535003d43e6187827721f21e0488ad115102d44d60238064a2670c5c2ac803906f244c61e4833ca24f1574893512f89ee133a834c3170b0a0df4834512d8d861502895c4fd0e7509fe13e827f059944a628f90a490ef1fd443b485191022144291419f82a2067a85cc58706f215742e940698afe42e2033c067000201a2893c3790b9944961868029064d448e883860aa2431e4c3d7511f83ba0b323c0c1490b020612036c78100d944762be90a4a2370c3c0a48581030a0d2c13484650dcd43b613686f504a60a8c8765119800e005c2b38461067d445e4038810a22b20fc3e65113901e2012862c58b0e564314888c5370c85443e2a285aaa21b16ac885c3492213424442b51078a6e1a92882c77f0fea20641a44347861e0d1a881c6810ace15027fbc3151fed44060148064a1ff09dc87650fd822243ee8748814a1f315f4234834aa1ef436c023885b0efb0194144c83f0ef90a1e14382b9051143d62ad870f0ba51f160a387c4a1e71a941208610a1db052487650f1829209bc0d68185214e16b23c5c8750f1543be0a481ab030642bc03250ed8aee01340c250eb829203cc13681850f97044c3e590e990d21e72133c16b04c7099c1588262a1cf3fa4094502380ae408a872c4fd0c5e1cca818c2f52061438e1c0855d0b99438661982d105a62e3a835c6cd20d51abe0a7803702e51aa627590868c2b0e441fa46118d5e14a435445278c2a149c30847d790de1f5a86fc697194143761fd83f300ee035286dc5750b5543660e78216a1af15ac0bd50d580de028a869c6810d4d43461768280a19f14fc00f4f838a4a149c3214f819efe3e0c3238f8090bb1fd442e50cd8ac64052407c87f101e0d220b0c147005a079c0b050cb8d024312864c06f01a9431e03780a68dd31c6c3a846e58dca14c437441a182a2164c0d0489185ce40ca3f9c891055a200c3f947e590f61f92862c58b0e561b8a861c2010412075c05250c180de029285fc11b014942f6222868ca13f427c7ad50bb82a6075c00f50a5808e429285cc26f030942de00a8540a16b16041a4c30f069142ce11e82cca16305442c78540a15f3fd43ba50ad94121a5c52650ab829e1502854c0630f771eec4408776a14f3fd442b50a5861e0d2403190a3901e21fc3ba50a186de0d8c6954d699bb2093c6b4509f9ec21bbc7b1509d8c8203541fa509b8a821c7434384cea1330e0c2e650978b06173a84ac2ad0fee221c3f650939086142243cc2d506011dae3b58878864b0c34192509190fe203a847c4bb099a0f3a846c14702c11a0e38e86828fcf0c342a4836906491a0e34184ce8f8b093c2a5803102c50a8e15187c510fe1f9a845c1d500ea0352844c4fb026102b628082f70e7102a605480090159421e83f8508a10b138419483cea10717142198674a103142c83fc303075b212442587fe87530ea425383aca0fb134c282507b85d61ce2237c46f106a1ec283cc7770ebf00143af875ca0ef142c39490759fce2102839c2f50e7541c62ae8338a0df157c0df85d0a0db152c0b0506b85e21cd2777c0df00863bbc77847c38b221f0a834c47706b13bbe021804700823bba833c5030285419603a821b01a9418e12282cca0c313841e9505f847a0a0a39dc71b0e751fa643487e8a0bb11c42675057862a415a82dc315029e00ec00f50598886133a82bc341083e0cfa82ac4e1099d1e664408798a0a70b740a150518ad600ec19e504f8a3a050a826c8810f751f0e34086e68ed31da43e1407b823601ea825c0d70285412626f839108420f3a821c167003d40de1f090428f5b40dc3d650478c2e08aa3b9c7ad0ee64116420850a9ddf3bbc1f08eb2a0870f7c11550418e3606842c785930e7540fe0a881a0a07b210c286503b8c8240e6069822aa06f221c42050359b660f846d7503383aa08aa818c71b09fa190439c502f82a216540d0502d8e8a32b2815c73f0e8232b23c2c8750f0940a6672874319cd1e6e434879a90c721d443150278d021a92812cd0f0c0e2f12403c881100d408e2ca819e9063221c41850218f26210a3eac8830fa920de4258836a03f1cf465b48358ed620d2405c80b107e1f0280ec2df201d406e3f0887b0f49406609a8c988e6b1c6c39a5017900e220442c50158bbe1832809c1d5044d22162c285cc8baf07543048169040117562ea85250bad21b62c586e290d72214443886a8edb1db4436501182a60554166500f83aa0812806c2b3044d402e3b6879101c91e8e3fc879391061e8a3b7c76f0f2540260b282e103fd401e1698baca00b0c6418d84cea00710f42375001814205bc1034fff847a3ff60ea82e105993fee17082049ff308c413d4ff78ace0cfa7fac87f0f89213e448880185fe1dc63b888008eb71d6c42785229fe722343edc86f0fb51f6644387d89fe30c0c7f7c12b1fdb1fdc7f5c8870f593fa644787b590961ed27f3c88711093f9617082009fc70c0c7f0c885110e1fda7efc2d50606021c7eec7ff02461ea63b787a89fb7021c0918fd981ca1e8c441878e9faf135c16a81209fab13ac094450f87260f32286c50f094614327e9c5e9058e133a7e8c39707e5) (ReplayFast.packedGroup 6 0x478c03243d78aee01141eb91610462085c3ed82aca3ff160c32e870b0b9d47f632f85d0a2fb114c8be4fdb80a63f6a8fdc26d054147e61ef83d2878f00e41e3833ca3ef00dc0bb51f58fee0c0a8f0c56b23c147ce0df8178a3e306747ff819ea3df00e419d51ed8dea009443951eb8ad600ec1a051e9804642928f3c1df059947962f381dea2bb008c020915ca3c73bbc03351e180760cfa42ec0230ae2037c325885d00c5477e1ec905d88ea41728d7d1af02c5214e1ba8852a3bb155c192908d07360784863480f901e1ee28edc55d0702214e01c8852a36b06fc8da51c78aba471a875c3e921d51de640e8778a3ab09448ea51d98ab61c2c2e651d78aae0c92857c57b0046036485751d58aaa058a8e9c3610691473e2bc91cea3a30e042e851cf8046037c85251cd872617a28e5c23d050946be8d78102a39315ec02280dd215f084403190af0305471e1bc833ca38b16540ce50a38692428c03051c38f06024a88bc39b0692445c19251c18066093c0b151bf809a09b48b051bd847a0bb414251bb85c2403a8dcc55f02ed44be221912ea36f13848b8515b8b06456a8dac5890abe067c0ce81791ffe05da8d9c56b02f146c62b58176a35f1e6c3df43d78aee06bc0c143d187a212dc1eb51ad8b2a03240ce51ab8c0e19ba8a7c549229e41028d4d143072212cc1f951a78442163c81f4fdb84423f6a85ad0b5208146961778284a347210428440718bc601c287cc2e50615105e017839f082d209e28487ef1085105e20b8827104a201c84890f8a343192c78c519f847a09728cec5930339466e0ee8540a33308ac16081db003e03dc8cbc4bd098a0fe28cac4c3099a0fd2886c5750a9244328c9c4ff026146462f3807180e2077a8c7c5830ab2195c2e7518d873a1f9a8c5c55b0b0a1c042e7518987220f328c3c2f1059946163c98fd6a307158c1a051818d021bfc8af517f8a8e1bd42d55041805e41028bec553064d45ee27f82ef02611d863b080bea2df09b43c0515b8cba17328a4c5850e02451a3b0c78b0ec1450e1c883ce8b5f207440445ad8b5e147c2d6511b8ac645c243ac6f310e944562808130a2070e5403d50f9a2860c9287bc70f08c543c62038b58a16b405c84c50a7a13215240198859100e0c9a84cc5490b5141b62c683588f0342d488a8780a0830e7c3f347cf8f9e42d2816c5c10e121c3c3468540a03f12f426283f49ff30e6400f47cf90321f3c0c14fdb8b1e0672440c4b311013f4e2798614910f16541ac48838b0e0d62440c4b707e921fe028911a90f7135c28448758aee43c2439c36721ed21be16d8fda90d315dc8b742a3808a0a8a42fc1512081215638f8fd290a70c54853457f84de15fa425c0452291212618a9102907f014487c483d828e41b241dc55d213120ae3a2901e90531d0c816415f828e057a0b1c14702c50c8e186832290470a347fc434b861e0d2a0c1c14903051c9638a87248e4f1c5439347238e2a1c8a1a6c30f06991ca638a872890071bfc8ad47b790061eda3d5c8030f551e5640187948feb212c42447678fea1d9a3bfc7f50efd1d9641f8764902f20fc40b479f907e1e7a410c86f1045206e437881a8fa321bc3e8479190de1e423f0c87b0fc11fbe44187ee8ec7220c3b1406d910601b240fc8831041177644385dc8963221c25847e3910e1f8a220c869088108ee434823a903b21d441447df91021f7a3acc87f0eb119fe439867e8bbb217c2ee452390aa148a3f8c8530a4512c641d84b08fdf20f42584441905611021c7c81f071d1f7e40e838e855b1fc415647638fde0ab211dc7df047500163b180048ec31d8400247598eb200123b2c76500091d9e3b38004a2f314dc306478180a21e0286bc14f21ad42f638e90bc82c315440b050e58e36439285ac0512169422608b90888f8b06cc3e2507b8e3641ea838c31520e141be2c4906ea0cb014c83240f7823203da346c71d0d19077e0a981de8e671c6c39947378e361cda39cc71b0e7106760a8819c833705440cd417b829e05ea0bcc14f02f105d60a7817482ef053c0bb419982a2066219dc31506750d0618a83408bd31c7c2f44359862e0d62124c1550491113e18d844e82e7053c0b94131822e04c219ec31506790ce618a8338a29b13f48a640ad8e3602b2817c057205d414618a9050a14f0ef419e420985820aec14141858aee052485381848407080c1598208a2ef12dc1fc51758c6619ba8b9c06b017d44c62b191309fff0bb47ff47cf8fea1f3a8b8c39107a5457e2c5915ea1db06b4876516f835a1bcc03490a7a14e16aa8b6c4c508f545ae27f882d87220fca22ac4551086220c4165169824a050a8b3c7a305f945961cb860aa2c705241088182864f0c341935161829206128afc72b0dc1457606c8062a2b7158481351598aea0d228abc02500c94556066801ea2a701cc26751518aea442a8a7d01721b521763bf885d0b5145363209072a1d70fb426746c1809a43aa2bfc1ab008a15fc37886c0a0ef13a483b514b85ca0a128a4c2530de20a8a1fdc391099d0fde1fb84bf07f50a8e0d5826f054601a23c3c87f0f0d1f2e02380f304ee11a43e587808fdb221c3f682ac8f3b1e74434877aa24f161c89351478d021b828a2c5590bbe195c30751438a3e0d228a0c77f0fea20641a350238ab6409a43bc15120451b0603486790d82)) (q (ReplayFast.packedGroup 6 0x47e42e647cb801a003c2ac82c309921ef632b85df0b9a40b42e8479d8f0a36bc2c0836521491e16022888320d235bc2328dc701e64b4413b879d022519de6ae8d230b12161c2c28d8f0f9636ba1d0c11b022e035c06c80d51aad05862e880518cc6372a001c051176236ac01d8d851a46000c0a3c1b11b49000e0288dbb1a7a2ec46d5803b1b0a079c691802102c21ef43e087850512051c6db86771b660e8406f836f0126000c03146779b6e36140b087c10512348c71d8daf06ce2f720a3c03b1b0a36ec69e81610f820a246ae8d230042003400786771c76051c6d785890b0a363c3e5cdc70f9635ba33bc3831a7a36ec6c281e71aba0ad41638205099a12ec16183d31b6641c41d084611b86099412a8b86828f15746c28dbb02c21f0414487b90aa2051c71d8daf0cee197c87191f98e22372a33bc30f1b76133426184bb099221546df85410bb215e433b4e3b87c235bc6ab80d925a12f769668160976334f46dd8051056a0b1c10284cd09760c742a783a307aa2ec40f38d851a4600848fc92d3058e0af4161836d06c20dac6db8daf1b6638ec1ef906907c206fc81b8dbf1b8e0a2c6ab8da51b1e08441378bdca3f3348c15a82c302d64b541b683611b6e36bc2c391f904c14b56691802125a70c94406877f010e01848e8c0431add2ec625d84cd063a0f5469e8dbb0746153c0288021056a0b1c10292d31a4647446d28bb1170e05ac58a81b7035636dc6c7858923f22ea4192880d0efe0df41c28daf1b66011c06f8060a3f30d6c87a4bb19aba47e40808ba917620db41b084811b6e220c6d751d19aba0c7425d84c91b86118c8e852d3863a00f402852d18086017a967c55b0e1e1732966c7c1051245828fcc101092a2ec28e8c453176119de33b875aa0b713ac9544901808644ea47ac589033923ce23b828480a323d402848c7862e0ff21bcc11b022e0de2028c051056a0b1c10284cd02320af425d811b022e36ec69e8dbf1b0a24040f383d307aa0c5400f8151044e363c47982111aae0de621280d480a30ad41638205099a046425d811b1b7634f447a8d8503ce24041e983d5062a007c0a8852d1b1e416c0d1837902c236bc3dc858100a23fd40c18117118e0f942128d570172227282dc1511b1e14d429688dd035236dc32f91d0920336140f38119023624041d083a31b6636ac18a801f02a214b46c7833d0702348c0e281a711b923d669e8dbb056a0b1c10284cd023212ec08d814f20b647e400f83d51b56068c18b83a30a9e00bc6d78903010e4b2c192880d1a461dfc47a52cb86c2348a8fcc119023605dc0a7852b003d240608c811b1202240c00f4d45a3f20e841ce8d44a3f335241d18de286f3133425d837923f20cf21bcc37903894b261b090a491eb011c03148f38232046c47a88f3003d4b1e0488122a58b061c0e452c38bfa180c2a052c186021f943fd45e58e3e179426752bf82a6054411252bd83b608aa95dc31506320f3295cc4e9240a41d428446ab8a62149435552b7830e43440e482c10cba089a95ac4d725414ace26b92a12563408428452af89ae4a84956d0210a154aae28680e50f2b1e5442652a9825607c63d6850883db07c415381eca54f3f9c7f5926d0256185c05783fca54b13dc8b683fca547108c89e52a185b6021c091529f89d213ac5664f9b87220f5273ecf9b1cfa0d847d5529d86d60da4744529b9f4239c41b78fa4a533061c1145297818a0d5c1fb52958c2619ba949d0f304b91b2e0c481c0845b1b2c27c8736845308b415d8228a5230324947c63304554a3639e86cb21c94a2e365914ca51301541ac5287830e0a1a93fc74318bb18c493f4c378dba0a1260dcc5d186e0a5460d4c5d85360a3462e52858c223dd2941c18725030824113527f85ea1ce293ed04724d949ee2c9819aa4f3112c07b4f2182b20a742d18f20a4ef0d5c30a527580a60662939c17f042949c643b83f6a4df187c936c4f10e5149ae2d18f6aa4d313e483d52678aca05da888c53122211fce38a86b704621fcc39352658d0e113a823c0af208d498e2b28174a4c31ed43ee525f82fe084a92ec47706b148162749204a4b7073c0f75259885e4962835c73d0c6241aa92cc63301920fe292bc5c7039549561cc80c300f5494e0c990d0a4a31b5436d924f8c0a17fc2a0524d89da488a925c165047e097291fc09b247d49260ea80c90c820bd41155247839a09fa922c23d2487059412e52418c3e1ca291fc095003d48f62ac8200a47705940e05239847a098225fc4bf07a548de2b1833ea46b1ac41435233831a0a02918c17d04f104b6277810d0d7204b413d922f8fca1ec2916c19b205e18ec1fb522b8b1e066a914c63105ea089c029822aa44f3f9c3945225888e03da417c1a71e591eae3d5882e90fb1dc443e52238d6a1c9a910c1ff243f15940bc521d8b46195290dc16504bd48661aa8540a42f05fc13c521580a6007a8ffc52923fd484e3fa8504a4231c9c7f4812aa41f0b04100520d857608021d5c4ad0755482e173822aa413116c26752078d7e1c9a902c6b70e4d0e9e1d388210f4d20de41b888ea40715a40ba520183b2182a8ffc5370c153bae35882849c8f061c1124e3b8abe05d271aceeb1c7601440278e349c773bac723804d1c753bae0218045008e3baa8f1c55b23fd1eee8e087bb00cd469e02991a6a2c3) (ReplayFast.packedGroup 6 0xa400f83151b550dd601480271b5636141e481fd0155019e1ba8daf000600fc0a481471b6e0d9c2ba91e90aea0d9c88280671a851e162a483248cef177c39586590c850dd6424800300ae1e1402a8007028e36ec1ef83750cee363a1bac375005919de6df8677000600fc0a481830f9a0a2403190419b6e0db46d541838af6060c5c3c2111aad1e16001805500ae00fc0a38dbb10920f7c3c28dbf1b56363c6ab8db71a7a0db4857478586ea1e12424c2bd000601541638057044a00540a38dbb1b1e355c6db8d3d1ade36cc2bb802306de47248ae8dbf0eee1dd414485df0b1a201c7fa885b208243fc6d58dc71092370c2a385a90c8a190c3958dca8f0b0eec82841479b76348c0a385d18f0a36da0a3c1a3099a130c2ac81471c06000c6918b870b0a484402b80532146177c32b85d10c16107c1fa50a39b7e068c0a38e031a46000c90880571b5e2e1c85185850ab20d6c8e2c7090ba5428e2bc81a3028e380c6918d3d0046000c01f814921452e1e6918b87238948466c781ab1b4947160a381a31c06000c00391b90ab2005c26684c3238a463c2e98bb106fa0fca8e2c14f0ab20b0c264870f0d1a15042ff849f0ba1380e01b91c4828f348c0a38d8491e7165443b805711e60d6268ecd1d1c0547162b281fd02ed37e61e190be9a3b34746fc51af8232046c29c853b003d15562aa8255235d078e2b381e2a2fb0b1c15a811b014a02a401b8200a2c3046408d815100ae007a854c557006a42a48465137899a12ec08d80a9014600e41e64067836e019a58ac49523d527064e08087162944a6278812a8b5f16bc19251138b220d62871c545035e16a26bec10d0d7e35f2867cfed0601413e02b91c4a05b045c0a14e3b85f6050a3dec559002a005c16184c90b061ef23aec117209d17462ac85d08293000c69e81491aae03646914149807e01540298d231b5e363c6b7858102920c3c0118d5d1b4a03cc0d591bf0eba1f1a6efc36306d2377a6f3c31707e534ee36882849a3b0d746f349c1939202444e04bdd858e0af408d811701aa0fbc11348f9819203c2472c0630eee201c894832491c313c490841e386fe078a46fc5590ba214bc30547c58af2429233bc027004634ea1ebc77700bd078e230833882c3177c85840519b5636cc016c56302c1000e0288db700061e14691400380a236dc016854b03c6008469e800307ae0d6c691836d06de0d9c6d58db31b5e00ec1dd8d85067223e40b187c1051238ea1ebc0511b6e00b40108d3d0006348c8b083d71b49152e2a4854b1b5600ec6c2460f82de07fa1ebc28910b61ddc826880700420f5c6d58549064e41042288db30cee16ac30786f31b8d19de2b885751b7e0f7c6d7460fa2fe370c4018dca87af00ec6c287c51ab9078e01680030ac6159401e402d8232046c307801f0a56046c08c860f003e0c5c6d7802d00a236dc00181e31b560d7c69180470aea152469e802f07ae1144889832687af00b40288db70006078c6d5811b0232183c00f8d2303ca34f41eb8dc30cee1e160db8da48cef0c5c6d7835f1a4600bc6ae878522f9183e001802d03c636ac0288db71a7a0b1c15a814f03fe183c1b68d228c1f36dc0a78d8502a2363c0d481c511c223740438091112e10d447243d79b6e078c6d585491a7a00bc18b8daf0d4a1bb46d28d23036e21ca0f2c119023614f486741e38ac60dfc0b0c3bb067900b60288db71a3a34f400182c702320ad408d8db302c2007c0a781510a5a14ec0ff8d851b1e00b42a585770352183c33b88df0b52216442b885b209a3fd4144908d02c607940f188f9246e0ddc6918daf239e45741eb48f988c2357412a8dc291bf0dbc69146778006046c08c8161003e14b429d82b5058e053c0ff86450c19183e6d98d3d099a12ec6d583cf06d242d4322860e82c336cc0288db71a7a133425d8315062e36ac1e78369073e0e1c4b240519a7a133408c84bb02360584028801f062a36ac33b8db3079e0e7c69180df115603c40578d3d062a36ac1cf8dcb022e232c28d89710f3b13ac26b92a88cef046c08c816100a2007c1d080030cca0c5c6d783151b5614e42ac82c7056a0af4161838517621c246e38da50c1a07fc83792cb1b1e0a0c137893e80a3000c2ac82c7056a053c29d81ff00a219943064051856a0b1c0a781ff0a76058400185591a7a133425d8db30cee0f3c028860e8cef053c6c2802d02a2363c15a82c30706357419f84611b86099412a88f9010e19dc46f81a51b4919de0a88d8f03461e7469143a18232046c89b41619a460e840d186771b5634f400184cd09862f746d980df06d605841be8daf008e105c2c183f2882f156420b864523f2173a0b0cd2300060e845ee81a30ab2058426684c30b06161c1f94bdd8346156433283850ba22e1e6d285890356363a598c52f0c251e16406877f22c10e8633b8dab004234f416382bd0f0a15bc2c185890b0e089c6d78d2307424b223e5c35b06fa0e146d791cf1b651e1633b8dab0042000c2ac8d3d1aba1e1432b85df0f960d6c1be83851b5e36cc8478d23007a011c06f839f0c1e018c0b781670eee2cc4403810106451e166ae86771b56008400185591a7a36fc5c38d2323f22ec46d980df06d6473c6d7837d0ba61e140df8d8e9763156433283850b992e1e01e86778006156401d8d851a46051c1c1867700a2))) (q (q (ReplayFast.packedGroup 6 0xfcc26790a58b2211e41ac50a389d21422846d11b079d41ee11f8d6ea0831d1483d5035a51640363ab90309c8f139c43d446f88de04a26fcd00d061537d627587150a1641dc42086171fd62244057812a9bc714246efd0750e4d370e1768e469b7f140417b87369b670bbc1404d8f8c5e02b26c0c2c1056205941004d6f844e08ac03792149abb0b846aad20f04bd1b2631d86c90e65350e15d82af1a7b181c1024bdd872210841e94b878722202c1e948e5881603921d5c4dd011203943c6878f1fd6207c1d5812a91bf014c0d0480b90160fe243fc4d70a15214e31a854090931dcc095483d884645c2407c0890245202e864805507e51f3e364912c8f970bdc88a47c984d6084a0bdc03703fa05ea1e2c3b3078a133a3dec56102c11eee2b281fb02ed1e2e2c9819e8efb13841c8912e8ed316148e2454b8232046c2a5467788ee1b922abc5612245105e28b874e8703164492e4375883e18520c2c26d0309060e1dd860a8047008c6914147850a40ba077cddf1bea0d7c6f140678c0e0292028c05517b9010602980d4805b005c85b402380ce01040a38dbb030636bc028802d1b66008c1ba8dbf0702000c0778416870336ec1c0802300ce060c6d78051005a133426191311b56155c07583f48aaf051c6dd811b014a028c1cd81e103fa36142ab877c86eb36ec0118381005a36cc03381831b5e01440238147023615e48e790a5069234f406b80dd102244c40518d57100e41346d581fd23ba3612011c02306ea34f21c0c02d1b6636ec03381831b5e01440208147070636ac01483810b0a105c1d04381870201041c18dab005200b46dd8067030636bc02884cd098619dc3b483f3002a005c6dd8559028e177c32b85410d02182c3068dc3073607840fe85531b0a1df6192880b21191da602086770e120e041c18dab005200b46dd8067030636bc0288047028e133426181e50ed2018c3ba8ff5212221fc6c783f500ce051c0c18dbb1b5e014401687690efa36fc2bc88488efb046c08b822101d603523b4cdb31b5e011c26684c3022e035c06e8d5721920fcc10582210ed2363a33bc02d0306133426183f3028e060c6d78dbb00ce01440168db300820e0c6d58029082e19dc6e3857d0702429408b80d701ba355c11090c88cef19dc6e344179b8e105c06e8d5700a619de6c7883f1add105e88e8dc6870301041c18dab005200b46d98dbb00ce060c6d78051008e15640a384cd058e0ad425d8003029234f41e78017002a018c3e5839f0eee1dd46df88071fea177c2c19145064a150420b81ff0aa606fc6e18da51b1e1a040348dc681df160c6e584cd098619dc06883f4805b01041c28dbb0082019c0168dab0052060c6d78051008e051c077839b0786052447240ef9b76060c0208665099a130c28c843b01de03b400187bd07f900b61c0802c80a30d6c1b0836500a1060e3dd835b0efa01546ab831700ce45846c780450082051c6dd87bd1b7e060c10887c90f161f3c0a491731a791f3e1ad831722c2046c8998dab06d636cc33283c311be02ac0fe81c08f771df402a8d57062e019c8b08d8f008a01040a38dbb06fa1ef46df90af030634f43e68375051247240318db301ae37e23bec31700ce45846c780450082051c6dd81190236000c00f91af06ea44cc0a78dab1b0a155c3be80650eee201c82691d7211a0e6c6a1477d8ab20dac6d986650786182a033c0411b76001c00180391b56019c1b0836b1b5e36cc2c391f91761019e00380031aba00dc6c280391b5600840a38da523a2019c3be87c08ed316043e740678aae4702020cdbb00ce01041ad9131208101060208db68a97053c01b801e8083019c3b480410a9636ec6d58db30ac6214a2a5c04100ce051c6dd811b0a96001c01f8db3078637e405580d703c207f4407454b80821da43dd854b00821da418b8067028e0b1c15e82271b1e36cc6df8045107a00dc0e2837b07c22e1c590483d9b760f0c0a38119023637e400f80ab01ae053c0f0880fa15236122a5c76900ce01042a587bb87be36ca2a5c31722c200dc16382bd0a9608ac0e5904e8a970d0c81a404180ce1da488280410072203c01b81471b0a36ac2a58d5d0f763692407c1471b76035c06e8dab1aae0fbc6df85710c96426442c8807209a428c40780a8808344143b4831700ce051c6dd9161107a47a40208d55222e018a6aac119023600fc022801f029e3602020c067220a20f48f48769062e45840a38157038a457403180411aa947a66dd811b01ae028c407880b214535566aa8062a2bb36ec88bc777100e428a6aac119023600fc022801f1aaa03ac44b483d8ed20c5c8b0910500ce051c08d80ab217e078406b9117107a1f041448063008a01040758d54a22f36ec08d80ab03fa3612882c06706ea36ea3b4c76900cd43fe885917e8ed3051c6dd811b1b5e011c2ba876906ea018c3bb8289100e413442d880f214602ac2a585a90c8a149a851c39b07860f246d987e71b55203e0a38dbb03c207f441e8d8486eb046c1ba4769808e36ec08d80d70ed2008401480a5079236aa3b4c0d7028e36ec08d880f014a37e4051839b079236cc0f081fd1b561f9c6c2880d0ed220f2407c0d70aea051c01b8d85101e00e46d5854b0aea445a407c0a903c2203c41e4d4383c202aa1bac02106e921266d7815100a6429408c811b0042) (ReplayFast.packedGroup 6 0x264c0568dbf0c6a1f3a9cac6070405194616a873d06061fe43fe87930eda203c672865100fa048c26d8ffb892e33d2328c0d702864c0c687899713263fec2f586010f9e4b5c30b865108224e4e24f8ccc9ff74c0c170899713263fec16081d904c21f3c34d92d70c76150292ec39107aa49748f0539184ba0b340ab81cd03d14e3e0ee9300a71b185c10c538b8d621cea2f4c3970c6a17a29c1c4fd0c7606449c1873aa68f02e4766512d9fd602e4432d2fb095e04aa11bc23710ca44b2914c2d52646203a896d347047a49cc06b8d15181a0bc461b82d51a0640b4914830305c21fdc1668feb0fb2073489648658eae2192998d33103d14e260b5825ca70f0b5499153858f96050a9c1c585038d4e0617b850126314d1e11b875718ee4d1c688420785c2081c9bfc2c104b94df602e80e0a6f742e41e852738e36345237cc62f268508de11b823d24e61be29a0c1871b6549ce16a8d15186e18c468190af15fa13bc18187f70ff23fac3c9812b101e02bc3c58ce48df30b5411e86f9245334546068bc5186e073c68183030fee3fac3ec912da65e2bf46d987cb02fa02bc10946f985aa08f468a8c0d186e340c18187f71fd64cbc57e862f268108de63b82370df221926c0c2d5225921968188d148df308dc32286e905aa344414a83010fee1fe47f58793101e1be468a863120522f1495084a326be2bf409580af0f1713f495146f981ae36940a182f31ffa0bcc0ea8d1519ca18c49148607044e4b5c6c0878a846f344463b82950df20c143fb87f90f261f5411b455185aa203a11bc7d90c8a092c16a880f181a2f140e78fdf220a021c0f484a9023a07bc2a887ed006208dc081879b10ca1efc2fc81630bb249ca9bccb7702fe303237cc2d5052a0c143fc87fb0f261dac407904b26f2059468a8ce50c5e181c21192d71aba46ac358868f0b321be29bcc295060a1fe43c987f705aa345427f82f70c5e2ddc606873b101e1ac4672932d26ef02bc951537589fa18bc40541bd82fe06f2539cb23017229ca9b9c34f07ed41ee15c82c120f54dc677591aea6bf13fc319935ea6df47849b6c4b5098a0f529b5c7af024d4da695e801ea6cf08fc912536583d24d8e0ab8262a6c31fe4181535f81a64a8a9aec15525fd4d4e9a7935302854d6e31880aca08f49b48239128a6b3035c98653578bd646ea25fc4b3097d4d5615c825ca6a7045c177828523ae4d4638f81d905994d3e17081710d3e097a97dcfeb0fb24bec3f6534d89ee4a8a9a5c4f125cd4d2615c82af04c1200685b8800a68f0a547a5534585820982981c17126054d0e27e8738a6830b8411e92d70db6490c98b500ba0161eca99fc1312637033c98d533d821a13bc7f6c2fd1fda04a2996c7e30fb205fc149932ca1534a8c1c880cf21514cee965900ca2ab03448aa5339823208fc7fe533784821a0438c533582de098a999cebf24ea3c9a998c15704b94cbe05c92c6a62f36cc98b819ca45b49d491647a78fae1e9a996d2170556084a219c43323554cae927931d0a8108367a28f27041a1fb2994c80b21094c9e3528260a64b0b0411353238f460c0a990c4e125b54c7e7f68302a63b16f4337531b8196007a98cc85f262f014c3e5531582ca098a989c5cb03914c463848dbea61f13f439b530da15e050a985c2c105660b1c0ef530985820acc12f48c78632231a983d2f1260b0b041598260921309043464907920e24242a053038d3e098a980c3970bd14bfe11f801ea5fb0b847fe90110482150297dc21304e6049a97cc39110154b4e36d92d2a5ef1a1c37352f1844e4bc411552f58b221b9a8cdc71b20e6133c2c8868708f21b9a8c8c4bb099a44dc1e94f5f85ea1c6c36d86d503bf40448cd82cc80f346440ef807907a53a867af8e5501be3a82979c03721a94bc6029819ea5df1e8c18252ed8c5e13f417892510e754bae17a9032a5d3090416652e7817204aa972c80f19b54b8e29485250dcd47768ee8264a5c30b3480881d90a81379e18c8de6a5bf05c410152dd8d0e150296dc32907994b6603a81dea5af140417b873aa5ab18f42a052d38daa1502966c1d923994b2e366914ca593172433752c789de04aa945c41f2109497620f9170a43718dc8e6521582ca360412e521186524622903c10d09de04a28fdc23d224547e60b681caa3e7185c10a51e98a82475c0ca8282a3bb0b0410351d78d8e1b3c2a051d38c4e18ac2a051a5847a46928e8c1650395473e27b83f8a3930b840b8862d83aa0802314c6290c5a150242ec36f10b941de38a90769bf30b9c6fc50e38e1a105a2bbc57721c547160d591faa29f0d8c8a750b586d242d2886c35f221942361c8908c9a3b139c80140ef81de34728e0c04723a530de1788c36a35b0094968471985c2486a38bc0572359177638c85dc88830c4c220467f8e2e19fa11dc14d04751f7e18887de871f0c441c751b185b644ba8d7c4f10e4d445e27991168d9313f43644bdd89be2f728b9c55f23e542be27f90ae82f715940bd5161862e45828aec03b2361221e02b8886a1af00ec86b514585ea18f40c59012a2671354203850aa25f1374963512d89ba0c043d192c68a3b147421d5123830e434288ec4ed240d446e2628462a22f0e4421083f8a22b0b4c17e510589b64a8285bc4f11fd63f9c09482710e4d203e26e880ea15f0bcc0698130a153)) (q (ReplayFast.packedGroup 6 0x38bc16d871526961f2474d537d96320c1c76651e78f4e07a23e4c7af0f661d8c3ed87c89d7b01045e24ab982fe0a5c9994a73826a29cc16e919f15712e061758b809d774b641664eb7899601dc1cb91e69c6749841094ab994e62ae46068c7716ee49d47194e91999a4df4717c08717892ae65398e91181a31dc5bb8ab9033616249f64ab982fe2ae47174e9196323032719c17f28063c240d88f26957305fc75e81b11d6d29ce09a8a730ad201040bb8009000e00dc55c825b27fe4e5a539c0d70ad201040bb8009000e035401b819914e52e063a286f89647037c7194b1981722bf255cc0d705ca0ba40cc80d514e73aec5398b231702021c74d81ab1c5529ce75d8ab902fe2c6453980871d212ae659f8ab901724f92a11c50120094f9e2c193e688df13bc237541da192001c860482fa83a3c544178e52a83b50740d781b51e1150861aa9410a83f0b0412d8200a41b4834185541d9c8206a47224db78b4636daa0dc58f0c85506627e87390e6e18d49694f678b12173a72ac19b2456162472a8f45036e3d9a1d5c40b0755505e044811ea82b185c93654138d6a23829cfc607273d1b1622486c50d362422a08d24f281f4c042a0540d9e963ccc0d58e5aa817090437154098c8245342c992f0a80f131c07b4e7386be39caa02c6330e9d500e0bf8e44a6c74d8c72d406780ce07faa00c23d27ff4fd40ce53fd9e5a06dc722516589fa107c8b24e319c623a4406f8ec2a7f712cc25b83fca7f319a432e83f6a7b30b849ec53ed9c624fb475f45d18ba2348a9fbcd251b5206dc6dc53f58b260a129f9ce311c56036c72853f18d4a097a9f7c39107f94fb60db8ec4a7d716d42a0516587ea18548b24ebb9c8a3aec06c8e98a7d336a46c881ab1a494f9e2c2873aa7cb3aec71881ab1d7d4f8e84590c904093bb613b8eeca7c31adc47053df82fe0a5c79353dd869e4f6e27b83f2a7774eec72453d982e2156c12f53d59bba386c0db8d38a7a33f6c3e553ab815e45ea84bc61707ed3aae9d58eaa8e6b173c84b85850e694e2e30b938aa67f1044939c5a10ca5439e22784ce90a713f436488530e713bae277911d021a439a6abc4ff267d1f7679b8e4903623c2a2abc6170e7101069e8899713264f1c65682e10aae08f4172830b27aa01040c981950fba1c6c165871d0e3e47a42a091c90e9d1f7606b8fff2672046c0118149003e17ac050917c80830b9457e8c0d0172010477588e08083035c57e8c0d017201040be92731a2a0b340e68213186e1f7468187b5265d010608d80411aad4f5e6d28ebf20ca0b329eac557047a4f1c65693cd85ca0a029cbc23d0501155e9e88afd0aae4f1c65682e118ee3b04173830b272e1d0468a93cd112202bc47086bf27494f3663b855727a22bf49e38cad1d820b9c170830b272e1d0468a84f10c2e49b444787b5025204349d24fe983aa089480980af0c2e3fa4894539785c24f1c656855727a22bf476082e70616075463b8d11272e34543a786b711c24a3e057928ea72f31dc5bb8d11052e0b84173830b03aa265c3a28d0f0b4636947a0939725e2162411353978e364e6c8f1918f02e23572760cc7716ee30349bc80b91d824ccc14b8d110e821d2c68a8ec7a78a343a760cf3324ea3b322abc16505c2467c9e88afd278e32b463b93d50aae3b040b293cc9d833454688874f0d6e238405780b9181a3ace17386332065155e57e93d502ca4f1c65681a3132e264c17081e104961c6c175902b0e8a343c0e081cb0b123acc0ea9339040240242f58559004617349cd92fd1ade180499a84950aad3ace63b8c0d205e40fc9cb80b9007e014c75c8ec11d6638c4138810d004e3b2c0af872b0f723b1c848861d06994e5e606903f01724e5a9eac165278e32b417093d3a6aa0c2a9e8d3c7279f04d465653cd83964f2e3858262a79319046b753c785f608da9e2c61f26963fa67f4926ca7370bd49cd53c38d9a36fa9e0c5eb0ca94efe2769240a073075481c51c98c0a472281cc2f320714ef627b82f10dba4ed29ddce4303523a229a7c2f70e7a1be28f4c23d269e3ffc38e91e8a7734d2c57e5379a6f231da9dbc6dd0e754ed6317873aa7671fdc18250398c6640e29bbc61726ed4ec63fc93af8f2604829b1cea701b23b328f4c23d1ffe0bb438f91e8846f4d6411b4725a2ba098a11bc725046e4d8c60653ad8d42098a9a9d10519e908de1708725132e264c06b8237047a4d4a9d3c6b10c2e1c8a11bc2d5060631dc39293a7046d4e4e02e9392a757036473253a982ca080a9d3c7f71fce44749d2c48b1a051c9616a82371a221c945e2830327471fdc3fc8fe70f26493488293a19a0640962408cf48e4b035c11b87210ea2344481682d50e4a30348128c77047a3ffc6ee829f02864d045bb5025852a1adc18087f71fce46bc8578afc8e4b344416a83030fee1fe47f58fe70f264d2c4078afd19ca1c9435886b7234a31da392c1e10e4a185c30f8d0f204a4e7e2118670a6c31fe4328c2d3060508de11b82d50ca24d845e2939d8f26486e8828ffa8f9f18f483946518ca2075416a89971326345411b83030ff21e4c407930319ca45343e7860124354e6e31e863725f94e6617886cd05094e5e0298ebe8ca308dc68a8c0d0ca24d8e5e281cf010e0b541818fdf0ff2136c3ea8cf503d21a849b146518ca2035c9818143132e) (q (ReplayFast.packedGroup 6 0x3452748c041188a2f140ac8e2f05b21ebc3d987930faa1e4440781ed1d2233942f5908299ef1d148184b199fd63f9c9b882c1208d1f5e24b8cf6855b04d40bf82e500822c646228c0d178a2bf416c922f039e02e43e987d7286e3fac117812b095e0ab258ccb1902fe0b9417d804101ae0b7c1858c45181a343c57e8e33017240ac688829d0b463afc7a084fd27ce173c2af855904020b048328280a04b157c1014b1982fe0b940209025188a30345e2933305b2073c917829d0fa634443a5813506162c641589436a45f05649b2502582fe0b9416f8a7306161d2c4118d151a2204d46068afd01724d2c47087af0d6a1e4c6818ec12049395630391b690470104622417f82fe2dda147d2c1104505fe0bf8e5500820b7c6228c77051e4cca72ace5516ed3b0616c84db0202048272ace5502ff4d640bf4e5582fe48bc02082e7188a31dc14793331d8204d472a8d150e9e31dc57e8eeb27493b063a2874b1d814cce6228bc51c5e056474d86af1e193b0663b81d5215e0b9c947937c9cab0754a048641202505fe0208ec11caa31146068c7726f232b416a83010fee369c99980af02fd30fe88e848b187d3b06760813515f948be5bb945301ae050c857922ea8a75094917c04101ae48bc0a18e55188a303463b8cad04620b5417e87f70fc6485c3588dbf1a2a1afc35b8d03091634428d9c03b236548be0208c4518ee0a3c9bc8c0d06164ccc1748b1884f70434277827b245e04a2a28c55b0d4d395672a8c1f0532314a72ac28f052630b20bfc17f051e08c475f8f271caa083c3f6542585ce0c2a80dd01b04b14b5600d800d014940ee01b825c9d9f50943fb4ea99d52397c06c8ece83d70b4c0f542f385e640ea31bc63725a917862f083fca89f003c3d4544d803a003c051544ba16e1e82a24c4f10251511e21385b306a20e1a88dc4e122360f52a22c633254539260d68e48a87f157c2ad8262a7e7185c0578228a4e349c411453918a6e14bc373536b8ea63d2a9a2c5610c19486e2c986e6a39b213c394511f82a605441134f5f89f21cea75ecf431e1a079c74d47c9836a392a3d4c25d285e05da11bc18b0a81010611b8135008118fe3d4872883bb1c7c88f4041808208f475e87c905ce0b741858afd0c7e0774319874f0e560a120eec7c905ce0b741858ebd00822bf431f899703ba1d3c38d91cd058e265c11e942f1ebe0a128e6c23d05ce089c0c9944a83bb265c4c9823d0f920b9c16e8a731a2a4e5c9b881950f4246c49a98ce504c250bc34e85412586077231fc23d0f920b9c3a08d1526e2486a0eec1dd2399010609a80408c7318e431f85409a7f0b143be426ba8824352020c7c905ce0b741859391288e1d3c3209391008238bc4cb89930f920b74a2380d727e609ac133826128924d12135c0d700821f249c894471c5e4fcc75e82db05ce0b741858afd18ee265c4c9874f288a02bca2681cd043650fc74c8d3f1d3609ac136876326d5513617382270316014c38d914d0d021b9ca2582c304b6072c2ad85410d4a4e3c3be8526a8970b9c16e82cd0292152c12e5445932e1c6c17382dd045608a416082c703164534340942f03bd4fce6878d1118ee0b9c16e8b77052e168c74d8f4127e651142ad8f67006e4dfc1135449847e4552a23c7c905ce0b741858afd1d7a1d0463b8d1505b6505490dc7a1243550567f394150e2a3fac7f3912904ea02bc3f681cd04554e4675e87c905ce0b7418580410e9629cc63b8d111c5e34549be8afd0d6e0b6c05791af111218cc3ea822b05820b1c1649390a88b51049f95341847a4d0213ac4f1235e09d4094534585ba0b9c9a2822aa8874df463b52e98e3a4ba2a20c03704c550fe16081db2712028a8f2d1e504554fce86a80a30022076c95e91e5844a163c0cf505989c2416203ac07523c938c69f98e3101b2037474e50a9a5ae140438d90a8a87b1e4c950543b8896133a7f0cfe10ca150e627b93eea86f1f64a1ac21302fa0a02a19c17d23e51a0e130942f0d061a92a18c14f02aa097a90cc3f907ee0e5c90c4d3b85de34ea8fbd42f23ee09729b8cfe726e10f0e1e1880aa85f09742b48260a85b13f431783910846202aa15c6b108f550a61cc83fca4670bbc9194b8788462e1aa13c4230ce950967f391aea78f02a474f41ef8f4e07ba3e4d3c70f9146de21191b6a6cb021c0e781e88f9332b460682dd0f9204d457e8ebd05b6073c1309365047a44b463b5365810e0b6c3e99364a807073c16d87150ec61ebc9dc47c98f9208da9ffd0c9000e435211bc23719594fb627083cc8d3f168432a469b8d3e1a6c8e953e589fe4a8a9f0c6dd2395155e7f587d90256085c2728556a29708f48a5533185d61be23e4c1350f911ea63d4888ea42308f461b507985b61e343d087d301ca4414950880f24b60ffc2088cf509a233942f5921119993b1e83c80648f9301043e48c0d05ba3b1c57e93e1047a30dc75e81cf1c5e340c16d932f0f5e1f5499853e18082303457e80b91d7a073c63b8d0f1c5e0b6c896878d0f420394882841119ea12546664ec7981a38ce68a8ec715f91f2616e8c0d14e62c643e482e51d7a073c68a8afd272e4d2c0be8e3294e70bac3a2830a8f9329cc60682dd18ee2c643e4830b0e964df668a8afd27c234423e4cb1918ee0b7415c8ebd26fa09740e7804101ae05ac86a8d1515fa) (ReplayFast.packedGroup 6 0x4d487c87450e360b644c98997181a2bf468780b9007e052403681cd05820764a1b8c370f42340c27e8ec1101e4cbc67a8ce50f6613841c887db099e084c222817d251e05a40e0406d8292303457e80b905be43e43a28d0f132e264c175871b040a07fc16685eb02d2091494786010756339201fc0b9132e26544c9899105b204543d8807d09fa45dc3c687a111ca0384760812319ca33d425384a3007e04ac0e8806d0f5d4a3e27e854125a618ec39d403f85b201f4975811d007e03928bbc0b91fd61f649978d030dba0a1c39d907382fa4e327fdc0a103fd37e61758c758e820c2a08ac1151a291a2e345844b0491045608a8b768fe71adc76741158fe604548254c1f98ea30b46fc8c1e98eb3fec6fc8c749ff732ac1488c529c6709141414e2f95fa481c6814d05896645da677c18705da404a657c44d01ed04568578114981f1c7412382cc95ff006400580a48fe704543d88135181e0b7ca128aff0fe531e67f58fe7208d1fce3a78041188a0b643f94c0f8082311457f8c7705b20b9c57e94150f422e1e7608ffa95ff4a0457e4115822a2dda4b8c2d11c5d00fe01f80fd01f2104476347d785aa0c0a08ac1150f621f5c68a8c0d1046035c16c8d1115fa4d2c9e287af0f6a343c3c9888f101e3b046728cf50c0e1384926926d1a06185c27b8b868faf04544b88c0f15fe31e402087d7188d31e63d08feb265e122c68249718082311408a87b1181a035c0a182d912e231e47608cee92e338cc2e3874b12e131e63d08feb277104565bb8115026a1d4463c466d8cea0f943364c79822a04d40208c45195a31a67a58c3f8536344208ac115026a010461f8c79188e32bc16a828d20e60bf261fc115279e010416a83030fee1fe47f38c69187e307a677c49725c931a63c98ec11fce125c634911d091633ba897c7931d8144b61468c7692e3181ca1346ad86061e8c76041159a2a04d408a86ad0ea51c4e0b381ca8d5b01043568c45195a0b6418187f70ff23f9c3c987291d8213b49d046ad8b8e1ec40208617188a32b416c83030ff21e4c4078ce5084646aa08ac7b1022a171c83c82ef00821c4c30389710d5941e60a78151038525c606b801d001e25c405280891d4d1c4e33a888d0cd91ab62ff860523ae1c4c1428497048a1ab2446c3e523251e0624f8886822b0bbc1348c0d024a3bd4687861f1ee6464c05783ef07ca3d647b2804f08221e0410c87db111a4efc1a390fb022941ce3fc87930fad406e080901aa057059c05082029c5f0a6c1804df9851a0a546214c75853631d234ac2f1276d1a4e34986950a4536962c3854099ef0ffc2f586708fcb161414347a7a4b61e9c89747b181ae2ddc8398da502862f14717902b19ee0b9c16d8afd1a2a13c49408c770fe61ec4894928f056650923d8c041188a08c43d787b10f6a1e4c3f2888f26a6125c68886b7052237e23f9cc7715fa345427882e7008231143a58d1128864e4c3f9502b978a01046228afd181a40ac5c08d14a057073c16d934b28061ebc3c987d5023a093612681e89b4b41cc06b8143178a343c020907315fa38bc5bb80d720f23034896933318ee311417d9031205634441488641229a13f41738da51d360c240548391274602bc1fe83f90782466a9d1cc77188a0a44118871b15fa3afc09690d51a06002c01b86d304924f5c0e053339c5e2f1457e9079181a0b9c0c393330c82089a896cbc51a1e41e460682e705b634549408c771dd6505468187a109024d4a83cc2db039e02e483c8feb0fb244b499791290256085c63b8d031a2a139430b82e5276d4e4e0e6928ea5030bb40c393930f6a223c8d7926d0d62185c9405393a25202bc992d3331b854a1e94391230e564c92999c2c1224548be17886cd0e824c3a839cb77008204d45e28c45195a0b6c9d293a305ee14049998c7704620a3488a87f70ff21f8c3c992a109521fb40e681cf181a18c4839922f044d4cce5e293a305ee32b416d8041188a4e4c688829b0f9602bc18287f70ff21f643c992a109524d6c9998c0ca74732b468a93931a224e8c32853a5978a04d46568041188a4e4c688939d8eae0a6c7a5539385b60c0c9ce87f8a6b7073c109876302fa08bc6d95333a56e4d6a93ec2432245087e2238445049101d610f8074a45f1ac491850838e8240c2835c0f901fa1d9a6fcc2790e4605f430b8df89a7f2ddc0f6c13503d91a660c98224855b1b8414241ed855a05fc17280411a7e41ac1848c451a1e2bf416c8699178a38bc9998159053a34443a08d1516321e343d087d3101e07b40f48ce5245e0734841927d01c91a666878041188a0b9417d86992056344414e85a31e824e4c2ac918f1ece404a9c9c1d5201e4df61009379806e4d962af81788d33010462282d9132e264c68a874f1fd22c640c981950f42203c7608ce519ea4bac80786010c12475c2a082450d3242f2975c0a10132007c96dc24324494b0632092ea8faf3b043eb522f8bd60e441ff84110c92333493688890f264a849a984d125b5420e4468791272603a2835c041188a05fc172830b05be2f14748ce2f02b23a9c3578f1e9a7f0ab40bf82e50082311457e82d91d221d143a58d151a220a7499981d5251e238489486b10d6a1ebc6818793101e3b041428ce519ea0b0c69f4e9180823114172830b05660b7c999829d1a224a3c748912920d6))))) (q (q (q (ReplayFast.packedGroup 6 0x98a23cc47921d527ae17b931925ae4e4497186130cde4f9c2e986e70a7e09043438b1901ee007a415c62f25ae0bdc08b92d509fa379c38d882b05c240444f5834f0db21b4c7e8932a93d70bdc38d811705c2404431792d709fa379c39e92e305c2491c11f90f3266a355a4e9c3e90c3920ae24492d501a618bc39e92d727224b6408b82f725c6184c33785b30dce4ba416787450b921ac40578383168e20ac4e989eb109e27b2415ccdd28061d1462c882b157227125a3ccdd16c62d1c5ff4b6388122ad47ae83a31e9d2d1e3a28b6318b220ac55c8b4696c7421c18184e70fee2d8c9968c62a5ab1d1496a9066a62f014c9cb52d58c5e13f4178873b0db61b5411e8de7022e4c5c05490c125aa0b849a8816f249e4b4c9e18264a62f045c31784fd05e21cec36d86d5047a379c38d931705c24d44808924f25a64094337531781a618bc27e82f10e761b6c11e93bd1bce4c5c9cb8151284e221c7e892d30b7e47e2a13c2f10e8a4e5c0a880d30c5e13f439d86db047a4c5c08b93bd015e379c38d85c90cde47e496985e304fe0b3ca138a2b192e022455a542799ba500e843830309ce1fe43c98cf11782441452853f189aa2b920fbc1f704ba0ae497ac73b25d24bd29ebc40f197d4f4680892ffa5fe0b329e7c2f5229a3d8c11553c9a076510487985612787156c33753b98a62149435253a5829e05549d253b7896e0fca9d9ca9515922ac455c8a6c9ec70b0492342a39ec639447958f5b1e7e1bcc1514ab588124aaa54bca97156a2b8c55c8a70a74b14fc29693f0a74713ac09553a189d63fc255dc29f05262aea045ca0d1726022c6275393a19e04aa9c6ca6d15920a5c558536b95020a545464bf3881e10245f95353884e4f7497a83f2a66710245a9408b8812022c95552eb909a1dc41824cdd89aa134c66e52e582564b767f593b296932d2453692a989de4aa2928c4c507f9491e1308681246148ce9b3931aa46350bc99351778fea14328a2c5990cdd44b6273846aa08f3f9c7f581d505da411a84dcec12242481a839c391013e1094830501b88061a7a427d1b10f471e8c32847a7909e49322fac0910bea1e9a80ad15d24c61abc1e843ab8d2e0eaa807c03f0276295a7fdc18701920892768c559202907460e88c449d5f0bc49a14e2fa0ca09fa00ac0151c5e1502755c1870412370a5c3c0d91d5d1cd68968c4483db19347b2417f9d563b4201fc0d7170e050c01f81a303da02b417b817f27a23ccc7a581a3034a06b478f87351ed530fe7938c3f1e1905fe0f693c3007e068c0bf4ff385be0bac18547358abe1cd25c3c1ed05d604b45c34f818032004c06a4eeda00a4b742674e9185320a746554e2f805a007406a4da785820a0269fc249059931a60ac8f0c987f069c7254b87970e010401f8bc51d2231125c3c1a3007d2c660b581c093271a2412448239fe608623f0c6a104c107b60208c45007e07b49b5829919591f6e1768b188f63480c93186af21ae446a3d2c6b5249a222c3b586f6876f065414341ed807e07b40d183b68e630844799468586ae016230ec591213501e62f380788b37073c16b876285e715940e54115815e0fda036cce5178a17d4687403f807e035c0a187b1022a0bcc03644a782ce3fea1dbc115206201b60368b76841b0f948b8406d807e035c0a18041188a00fc25387b100da0b3c15782b1022a01042cd873d0d0a307c1db83010ff21e4c760820d0c0e33d4270861c8d0b48cc6d9828502a232b439e89971a22494414d8303041a1fe4070879302d23b0410192eb19e9166e036803f094e1d5c1678cad06061fe43c98b86894f01042538c44841b083417e44a7822a00fc65684a70b350a3e146828e8c3b045c211862f0cde1724854406d807e035c0368142876b16fc9f5420d8ff21e4c4078ce480db208c606861d076e01b408a82d506064e0489687f71b4e31dc118820d0e560ed230ec3b700da166e8968f4a843f171c0e4406d822a0edc2cd8c0d05aa0c0c3fb87d905ee045c38d87cb00da02bc366872b043e30fc6d3820d248e1fb22cdc3b7022a129e9e18c688793159430543b7807e32b21d5c2d907550ed67938eed1e910eae80d8ec0802b006c00a80d484b30bc427e928f0c6a1cea12bc61d0b36194a036c7cb015e01b210fc2ab045e50d2070c72b259a4b4a036d2d720e60a1a01fc7b1007e04541da8b77008231141db82eb025a0b7c5398df905b201b46888c7719ca08c4148880f0f421f8c8a686410d6248c4809406da28a175c0368d11052231da036c1d50e3601046888d0f00da040467a84e104ae052480782cd01c2087c24a8463199a17341dd85a108223dfa12bc99713260754050825702324f2212bc4e11a1e1c6c16680e1043e125423183ab199a17341de83c90e6210447c0406d932e264c0ea871b00da052480782cd0c021504344914c80db31dc118899713260b640ea871b008201f4050811d0f421e947f587e11c5e096412b84f90d2e055c3208cf500da04646b743b78c8233ba1dac7b1007e0454179c1d505e504b616f830a807f34fc08a87b1007e04b21d5c4e1099e0ed4231412d85be04d409641d18d2e33d2096cdf91a2201046228c770522303457e80b9046204b468184810c2233d434b8f4681c31a14353406d89c20b3410083b7043e133a01fc041188a045417587b105be) (ReplayFast.packedGroup 6 0xfcc397922d01d62aec58c83cb03912aee07084fd0c5e0d4c95180eb018a10bc1c883f30e5e20ac92c922d09ae031c05787450e7a29b43318a97a0b62aec9fe8e4b1e823cfc1b78a6e94db4dec337472f8c5e038421784fd06a60e441f9835109ae4a8c06180c524b2379c3a2873d01d64c749e186630bfa1cbc0e581c920f205ac817801f0a8208f4657472f8c5e10bc27e92a307220fcc1a780c7015e1c5c796905b27fa2aec7fa8a6c86a7038439e8a9706a61cbc31784fd085e0fe41cc83f701e22d1c02b922d05ea4a4415993cea6ab0b543548ae51ebb213c5474f2d85e24e5a397ca9706a618bc070842f07ee13f41fc8399072e13346f3873d01e23cb43378e0326d60b8439793550e751cbe302873d0e5e16447ae536b8c5e19bc30980ab0ac25102796c6630b0e174c2af855b26d50d4e31784fd01c210bc54b83f9072e0d4c2e4866f23a247e430943538c5e03842178a9707ee0d3c1a184fd07f20e2466e87450e7a0d4c39d92d705e23cb415482d5159613ac0f8850910823fac41884b11952119ca134f2d9e5a2b2ca23c4eb0a1221047f5944398b2481c654543585aa3f767ee8302a84f11ac903843d18a13cb63548abb0d523cb21a9c72f01c218bc2178a9707ee0d4c27e83f907320e5c2668de70e360df4337880326a6098a916c82b205d2d1e58c923b01552a5e5a380e10a06138c27e862f085e1cf438d8a970e760af4250938d215745b41f94a97968e038454b80c5019213f4317842f1bce1cf4281872f09424ef423b86d90da6217c7e881c9038216fc8554ea182a207025a3c0e1152e0314064862f09fa3a841788b470e753a862e481cb039247aca23903e968f038454b842f0c5e172433785eb0046030c06284fd1bce1c6c3978b471fa24d4c0e54b4781c210bc3178a970b9219bc40185eb0046031c057850309c633743a2873d0e360d3c5a3823d0e32491c167922d20b63a829d9c79323613a869d48a8301223a829d4d087109e139c544522da0b62b926ddc4fd245a4674178873a9a8b35146dd538d87d24bda9a9c14f0aca4bfc3095309801a02aa97bd05d09412d1e875859108f24bda54bc0e1085e18bc54b866f26a64e1406180c509fa379c39e850301d62d1c1f98fd1098a4c2430982e109424e9423d86d30db2493a984c52d0aca00f499652ff85c207d40b792fe9ebb0b8438d873b2022409c92792e903ea4c225a3c5030c5e19bc2f5802309c613f438d83e91eba2d1a9c2c56306714d4e0708a970a0610bc317866f0192138c39e84fd26a63f441c391eb0ac6184c13182e125254d4e317866f0bd6008c39e84fd0e360fa482790eb26a62d1e39d82b9055e1a0a54bc73d152e2d1a9b5d4411aba02aa5a3c4fd287e174c29893e70d4a4d2254bc66301c218bc21787450e7a16cc2de837d152d2aee9c68abb14ee0a545354a9789fa0fcc2628fd1019203140ce80c3018e02bc6f380eb26d6080c2448a97168d4dae0ce814f0a82090424480f7003e05bc54bce3319ba416c9d98cdd152e3fd2719c2f10daa38ca54bca97109e4daa9a9c73d0c5e13f43978687272e4d4a070c74501c21f2c83352f587b241741ab917d00051d7697a88768c5b0b849d481650c5a5072070c0e107b6140c21184e3084e1d1439e862f09fa1c6c0a1875d25ae133c23984a08f5b1eb409440e181c24c66281874527094bd69de888683e313ac0f88128a3bb4b4c39d51878e3608f48c350b597264acc5064ea19d422b127fad05b1e5b0c143ff87f515ee3ca6273850898c7318c4e492ab139d318e63189c69393103c20089c89dd30b8401c91dc9d43139c74ac50913a750d4421485d8ae216a2070c74501c2419a415c62f09fa4ef417883590db61cea3ddc1710ab635721e5c6630b7e0cfc1e840e189fa18bc415839107e64b5c23b80e084cb0b5409140e18c5e13f4415839107e64b5c2c882f7022e01546f3873d0e360d6498e83cb05c2181c80893c301c21b9c97a82410d0207cc13243cb8c5e20ac27e839107e6015496b859106b24c7406982f7022e379c3a2873d0e361914a13931927221b9c96c853f0d0e4bd44e984d12886198c1e283cb03921644373868100aa0d641ad93fd059e098c3dd802128063a8474a8ee91e523cb47228e991e56010c2a4885c9d2b3a842bd8e951ca638ac72690b51ca13a56022806528a61dd47fa8e94a807500c4e24e959d4215ec8df8ef101be3a52a29cf411e7e3d1474d8f470a8e21729fed45327fa3c9aa29d4531ca606b47255453835e06ac7a0544386fa19baa1ac7930245509e98e92d70b221b54a13531d8c064c72a13c23d0d4a09ac9e192c302a236ca9e1c66f07a2172485c482b8e8a20ac83353379fbe2ea296ac3590a62113a7aec0550b22000c23c83589aab150488f801493d70144875482b8a06138c27e862f1bce1c6c08b82f725ae27ac170901110561b643698479249e3f4433785410abe156c6aa482b85ee1c6c08b89eb05c2404441584fd25aa033c065862f25ae140c2718de70e7a4e4497189d307e6131417b871b022e0b8480892d70e7a3d743378803266a4cb600f932b847e03da7aed2e327ce1b9c99b85d298c72ad45a949eb905613f496a80d30c5e4b5c06780cb022e140c2718de70e7a1c6c4f586d90da611e47e88b47287e19bc401856504c52d1e2a086a5029e)) (q (ReplayFast.packedGroup 6 0x431e79f8e5103563caa842c4011feb4ae45084ee98b6a40fa75bc561220e184a752d3c9218d396671b85d304c214c43524e378ab6157c12f475d8eba28d26f1c663079a07de2ae833e809b01342e491d103ed369e2698ca0994f1adc35f8ca6956b32645168ab5193202245164c6389d2421a529c2d5210d07de24f804d0b92109c07081f7070e072c8f5839107e64f7427284ff09ae02bc28488411fd6369c6318a529b4f135c28488430f2621047f5821b22520fb69598a8e843704ac9508a9083ef01342e484270cde17ac0118503062e0fa41f68351168e0b7475081c903ee17f49618d0b25d2086c96c4d0b85ca0b9c81741f7869e0b742718442809b127c026417780763ba2026c04d084e07dc0bb8d0b070e19bc8d591829a172d1c0bb81f7084e013407086630b3228ec18381351a160e441c183cc9a17135c17080af218208148dd82c120ca369c2448ab784c21a3c55b8a5309d214244208feb18c744a44de4a5394a64aa44df4ab7982e21047f58c63086644a458392b90d6a2ada631cb631639305e284850d09d6139c2048ade96c721044228feb0ed62d8c37e829719052d8e60b8d0b265e2c2258ed05b14f52c5e170941e9623014c9f1417783ee109c02680e10a062c441c38ff502ed2c460fb80e10a0616f40bb4a6789d2135c58b41778ea20b740bb432f9bce4d720fbc04d084e07dc170816f065e4dec1c3432f83ee05bc170866326fe08020fbc50301c201342138a67070e0cbc01d875105ba07da533c50301c20134006800f084e198c2d985bd14ce4e3c2a082410ea20b74588803b04b92c46213804d0a06038433185b30b7a299c51d938f0ea20b74007800d0a82090406980af04ba4f2492e84d7162229942748b178a1221044218feb0f2644a454b4b1196c633b427492b3176d299e006800f0012045c27f83f31fa21504120875105ba0ba475b4a3b89664eda4e8cb11163a2c5c7758a66939b21d44e1c9cd13a24ae44e1487596fa13a49598b1a886713a46f1426b8e1a098a028c26f0de62d02026c49f069e0fb41f484270a0601345a382dd00a221d4331844309c610cc98e817782ee09aa43ac051069e01541f683e9062e109c33790b910e901468b0805090eb0b741838135088612e427183d100de4354864935d1ff9110e1c08682809b0d3c1a8805507da0fa418b842706b619142818b4705ba4f2400184430cde28ec923923100aa000c16e802104960c1c09a92e90012086c10593fd0546273c6318e451c6e394c7258e59009a21d2631c0df1d363a648778ea48887198c2214b4781c2140c3a84381847e0e0251dc00d001609041c092c309c5110e00593c914da138c3418381858a0904873426b8f5243cc13141f7a526098a070c0e103ee09ac51d862f09fa10bc1fc8399072e0fdc46392a301e212541c08b471d4213f431788c700ae221c916844326560bd49b44a3b84d64c624f5c33321a90d4e51d8a2109ce421a135c0e103ee09ac24a84fd0c5e10bc6f380c3018a03242408ea106a60fcc7e884c5265a0e06750816b04ce072c351869d27d50d4e9168883039109ae0fb80e10c5e13f41a9839108460fcc02a826b18c627ac1c0914c93d718bc21184fd07220fcc02a84e10e36202c916914308b227aa631c4fd0c5e108c6f3839107e61724842931d086619bca1685eb0bfa0bd48a6911f0046318a135c62f084613f41c883f300aa138438d811725ae42a46579069210a10cc135435383ee03843a2835307fe19a49e74a97952e26b29e7d0670196033c0e59367029e05ac00f935592c61cbe16a84b7a0fe14321a9c72f03ee03843a2862f0a06050c27e8de7022e4b5c06980cb09024d9c750931b1632099c25b9381110e164c3518fd106a53a860a78ea0896f12dc2308266957741441314a97a36226da3aec401148112de0b5803c83ef2aec54b80e10e7a1254217862f09fa0fdc1fc84c5096e4d54337875d072e133495184811e5a03c48988e0308c61a8c30982e103ed4d562c390b921ea118a984cac123622a0a04ec09d003d2a5e26b8abb085e18bc984872f019236ec06380af0e8a1cf47968a96a6131cbc3178abb085e031c27e80e10e8a1cf4331930907224fb485c83f2a613135c05780eb287e1da439d82af0576416c102935515950d4e38d823d05e21cec36a92d306a64c229e1c52d0a76184a598c52516612aee3a285031576050a4f8c2030402430c160903a93d327a490389f0a4b340ec052523385aa1aa2904c6a304bd42f634e90bc9b77014c6dd4c638c26138430e40098012001c06a4abb8f9618bc96b8abb215e19a4333842307fe045c07084fd0e360f6c65780cf233a318c1314caf88be4822631c14f015e045c9fe89cf2556270403e82e1040a0b040b782612466117c80249c1a55602244e04abb8f9618bc27e873d01c21cbc65783f307223f4455d80cf01a636ec0578de725ae0bdc08b871b26ce318c828925905c240446ab937b80724dae9bf81fea5c310246425295946e102465f5259a52a3fd62b1866e98c74d9c1f98391096e13147e88de708c61a8c34e8481272e1b9c29a8d57252a05bc417803d00fa318a657c62f019e0e0496b4abb819e13f496b82f727ce174c351855d20d20fcc26284b708c51cbe24a80e086a70b8497040e181c213f43178353254603141c89259085e) (q (ReplayFast.packedGroup 6 0x1d4417093e30b3202bc1839317283a135c31682050582120455b43e38982132c1f9421b9502013407085030436108c21383e30cce0f6c42a8caf8e96050a42ac0af0a061d4416e885501a20b9c54b869d0152000c2408caf19ba0b148688285032a1b8272cc4d516d12a5e0578a9690ab140c3a882dd015e0c1c54b86a30d3a116c22f8cdd10aa08f49cb93f500292a5e130823d19b9086e10d89eb8e962a04833421b9502013405780e10a0627ac3378e5902860b74183849509022a5c1c884e1210a42f41608227110e0e441f984e50436435626b85090ed2210463c8a648437135c284884110863fac3c9821aa17b13841308461228640ec86a5085847a448c12e91f722ba0f3a72cc50301c201344f5866f0bd6008c54080af0012050c9ff82dd060e12542408a97072213841e7845908c2098c1309267058a08f40e483c502fa13947a78e590a1a21044218feb0f26135c10dc21b22524a844d94f4f89ae416c3b44e59881e135c28483811082210c7f587d90f26086c8948213039e26ca54bcb3119ba08f414282610d3a1b824f5c04d0cc62a5c1c884e1107a27ac9f64d55937a294450d8eeb14c92a5e28180e1009a198c3a8830705ba2a040578a97271e355472c92b719b93966a1f85d30b12161482f8cdc9aab16cc2de92c91bc6098434e944f1aa9378e160823d25e12a5e28180e10ea20c1c16e8a81015e2a5c2e48cdd047a4e5c0df825c99bb135c4e0850d10861e4c4eb4a979502140ca1f866309ae0024070875105ba02bc3d482c1047a09049809275002a16cc4e690c713832704197423f801608fc3d44a81809a125c9834a3582de00f24ebc4d7152e4a8482d89b395222a0495c8a8c8ed326cc4dd92b9137d1a0e12090bc865f0cbc3ae90851e9d0cbe51a8a392572283a097c9e313ce4ae44eb404d809a1d2c281812f02850a8e9fb916e825f0134151812f08461c448d5412f809a0a8c170812f0cce27c406582e102de029410282c10e1a0982097c12f009a0a8c388866f04d613fc6f380cf0196045c0a7816f25fe4c6c9ae9406809b0a8c0268b47065e108c30391ab05c20c1c34187bb0ed2075480982010b1229b60b285d28ed3108c8d58607072200249f18de300aa28ea341c42323560e4417084ff01a6032c0678de707e61a0c0b285bf038243bc8174683a356161c30382e114da174c9e4935d27b10cbe15182e10a064c1c271832f07c6199c1ed8ea5283a081416082c70d050cbe5a3804d05460b8418385030ed2034406681d5255207fc001816f25d2128491884f7065d1da69838b47283a140c27182a305c24e941838cdd009a02bc07084a109ee1da433785eb0c0a008c72c805500a60fcc91d84c508f61ac421993fd1639396627b8de705c2422c86e92e928411da617086630f7618b41028769058e0b2472c5307826a2d1a954d3c901494a5601c833e9d4b0b8406681d52376080401b80a4962f0b840b79335162e09725fcc6e308f52f6e0a98200943f13542698c8e8797322462692b919190e065fa8bdb25722fe21a9cea5143d0a8e1e5874b009a038415183ff08460f8c1ed90670117045c66e80af0a0604bc271848b0e0e1c341c0828504c20b3c286884d0ee221047f3808b156a27241a94ab5810e4aaa045c303156a022c88e8b9ea2df36c46928db9136e36b2151c3cb0e9601348b792950cc6419c1c884ff07e6135c125848b0e0e221c0e482a327fa4aa44e282d528054a563379107279545be1e5804d22de4a543a59066a52b2cc427f80cf09161c341ac82631fa21594309516f87964436388866ea20f478497983d0a1cf47841e84f559c0647848a14f4f948a100451c49b7808e4432301c1c90cde2cc481f43cb809a03842818603136e1d4416e813508460c1c8738f5507963d3c33790f38bd6008a7aac16b2712099c01e856721e53d3e7508423079619bc0e4923720ca46a49748317260d3bc6225932a943f287c4ee840113b5287e16d8ef10802213c50f4ef1948a318c5104ea5881e102499b8c84936f013407089b707fe140c3a88135015e26b428688430f264aac95a8089176d26de301850301c21d4416e8ea5026a068c02680af09c626b40a48cdd245a02bc28189c11ca236d479f8f4f1de239649c692471eaa08f4120836122de1b8c2c98f2a935b33744db89c920b626b24e4d1b10f26210c2868401252926de82d89b69383103c204905b159d180e28180e1009a27043a8842305ba439c4e485eb0c06198c09a8307220d4c1e2ca92c2a20f008c2819107139e4aa428688430f264ad458d52a9881e2d72883d3f727fa014c883906525d20b34352823d260e21dc2c98a3b1cb12726211839107a629b451d49c1809a27044e45293a0b629e24e0c3ff01c2270292ed40124e9270605785030ea204d466e850d10861e4c4e08a97a0b62a5a4e0c50d108e1e444e080e700ba21bc5d6516d815e45b4533ccdd27fa2c744e08a66a2db014c88349c9809a140c070875105ba138c4e4866f0bd62cc475b802304c20b1411e82410dc63966250938d09ee42aa4e4c50301c21d4402684e305ba396416182c509424e3427b943f07e61da48b649c793924ccc4e3444d889a48c2883c19d0a62441a916d0510672460e2b38262a20f014c0ce92750a4a08f499350ef847a4e5c14281bf204e097a873d3c921a9) (ReplayFast.packedGroup 6 0x8fc93680b91639065e0548e30825f08f4142918104c103d626b876901ea13ac95840f5825e46c45208ff5148901c69fe89c280431a6c2818caf0041016627b83fc805b221c1fb402180424424281869b039605ac0e491f923a241e4026814305ba0c1c016805907ee19bc18b859500ae4584877919901ea34141bb839125860f3c03892e881eb19bc8e88eb72472180a02cc4270cce128427b8ef1118e3d5c02c92a5239640ba02cd2470b26393a016c0e10902125444383f727f643541ff84230cce2adc286869d04b621044218feb005a063c156402d89ae00b411b84410f26135c9508bd113664d2c07a402d8f26135c48892a1139222aa010c69b2212013407086450c5a0ffc21184270cce143442088431fd63f9c72682dd060e135c02c84810042224458b802d27fa4e5c4e185ff09d64b9c11f402d93e241440b8850d10823f9c0be888727f64354231868f0d3a00b42c991cb033200440528205039a065c5328a51249a29820cbc4d7032e215458385ff00ba169c72941978a1a065c11f80b9252508fe07a8b2a832f21043ec81970172084a0cbc38100ba03d45a38b6281eb30247758be28043114426b8793049608fc4e88151110e4fec86a8ab70d46118434e802d0ade14cc2c991cb13ae273410592bd032e007c01080f50883421409740f589ae1e4c95089b309d602d40588bd10e2a49b48d781f101ea1fbc2ed862510ce1e643ef9139282d03d6189867b01ea119c22089050009273644384d70f2606644e680070f5208bc5338769025e27a453282db039e1c543b14a6789ae4a845d58aba805b1b848e5819f03364e3c01649d189ae4ff49cb89c32542274202cce4d060e0b743168667084e108c1ff85030d36442402680e109424e9427184f71de2231c5868a67162e27c40b8910707fa01647fc510788464bd41aa871d17b52c3627b8b0d21aa11ec9238593047a502a586c3552325299e26b850d10861e4c9fe8229272e270c2ff8a67254202e45864ea581722caa316c5030d36442402680e107ee19bc0a182dd060e460c8778481110e4ff4114939709ae3a942ff9107235618b405c8b28a20f135c8b750efa1de17ac011901107ee0c5c68284a125ee3bc41ab839707320e4488392a926a64e1401e5183809a43bc28180e10d364424337814305ba17ac011830720220fdc18b8351092a0d3c8c99183249e090497481f504b9464e82788771bc646169238284a307135c9fe9397139e45be2ff89d122db13ac95951239d42174a884c04d27f20df42c383170cd2465c38886630b321a6c0708503287e393c2e980f71d42050c16e830704c209749c4868f02ca06fc9cb91070942220c34e90bd005a135c1cb83f909ca1424422876b1c62298437b8a650d6e286a883c317239e0d5c7fc50ef8982132c1fc50d5897a494285ec011000e028a842c9c9148508de9c782369eaf06249b44f518f5a142a7a7c5950a81393e0aa8e4e9d4b413c9cb89c29cb3473c1ac4e4f85820904a074e4d8d36419a6aec2410d3a09821a0c2e10116357413081710681377e7a883611ead337688491c082ef05dc19d4bdb8a820764a0849f185c227c25d7c4e906a52aee55d8bae975701745cace53168f39341af8e4e95772eac95c8b94956f2aec2314ab38a4a0d6254bc2db02412a0626b8a528d37013434d930694db484c44749eb9bbe142a4e0c2d5135b0c0c8c287f89137489c420472789d21c9a34dc70d2692464a1a9c2d521010d0612091d284370b6c03ac4e92101013602680e10cba01d410d91d11fb64ff426b83f107de0fac0578135163a13a4284832b90824a9c53c421b968e135c026865d00ea47447ed93fd0cb20b84045861701c2140c0a180cb019e127c195869b266a086a195c89b11c6103c83b88f08117053c5ed407581160134313862b0c66198432c80e1092e01d41f585030ea20b7418381350656125454b919127da0cc41a0432b8d461a7400a421ba6ba0982045c50304361d2c0a1821b0e9601341f883eb0cc21964070849f0116441c135408b89ae0d4c045421b809a01d4313862b07de18cc330865d0cb203845a382dd060e4c1c9ff821b23220f4497480150ad6460a10dd3ff001201d4057821b135a0cac0a491f906834ba400a432b9fb64ff44e3916c84370e1c8f591830681038e1c3831506561502026c21b009a108c3338ea501c517fe53b8a6b257229ea071c21b009a19a48e8866708460ffc1708a8101c2140c9f1805327fa32bc72c85030ea20b849f180af060e4c5c28688411fd62c74071912914ee1adc53540e388662c72026c9eb009a086c17080e10a061d4407181d523920b9c11385ff0722181c8d593ed040216241948a6c8bff01345408503043603843a880e305ce075411382e1015e135c75286630bfe474455981ff04ba01f4860823d007221dc1c389c125561da427590d4956717ac01181d5044e03340688481092a221c1f191f10a664d4a071c21b0a060134070875101c6198c8e88607150202bc18384950c5a4ff4029925c8c5b135c4e38b1d0a1a21047f58ab681c7086c02680e105c22a0433793e300aa28ec316839127da20f4194807d00a6140c3a880af060e4c5c91d8f4f1566103c2868841108e3fac3c880e300ba135c58e8ab7a25229e2559c4d720b6215656b8ab325722b6a316c50301c2)))) (q (q (ReplayFast.packedGroup 6 0x4492558c7071c3529c660d8c4d184a0a446444a67907e380251fc71f0e3a0c5c6d24a3386ce011c8a8494f8ad61c7423086a50e1a38a24a3ca2f1bb9250638d86ed082d24fe42d82890dd521a607191e0902f118435247cd892e4782022c04510d11c261ef8d308b6f16442db46eb86da44020c2c045062e1c7c38e871b029e27a42a085430ad21bac38485b71afe388c37a81848e131c7438d87088dd71c7438d86eb0e1316dc70b46eb8e3a1c6c1b68def0b6f11dc375457f86ce0db46f04069858a0afc14081a30982131c0e487090afe15bc2db85b50b06161c23d8069145e38a2034ce35057e0b141408da91b620b2415f82270e3601a46b68d9d04e211a449f8c730c3e31ba034c0690f9a205c4e48d70927f2f845ef86b517c920fe6f983611a7115fe0a782c5057e0a040e4855f0e121c7c38e84c1098e27a42a0831708f620fc38787110b9624fc4a78a331c0225041b08d751b9e37b4234857e9283349c68f826f08d2250241fc1c90982131c18b847b058a0afc140883f127e253c4a38a339a6e37f41b08dee928f1c6c4a3826f04ee35ca4a7cd211b320d846cb483f862e0b1415f828103460d6c2e4883f145e368c26084c7062e11ec38d8e2904de251e4a789410d6a251a517c71b13e3146c3a7483f9b2a35cc6e8883f1bb524fe26084c7062e11ec16282bf05021c6c49f896712de1afc6ed8da104da35fa384c71d0e36161438486e293d737743798e288b1b16346e049e98e3e1c740a783150ad615024ebcdfb1bd20d8469745af8a92151c6f6441d873a153c2d7841c8a27144c82e49d18e9650924e6c5830b1e07124e4c04f08d20d324e3c4d32145270e30f9076936713ac84049098e364e6a482c2ed23b923d63ff87f510f5231e14a82fc91370e4482a487585860af414047dd8fba06ac0d28e4290cf00d48ea4855855e0ac444382808fbf04d455647a789d6142c83a91ae8f331e645198401147d1e66207840919791e0627489ea8ed310342098a2e8e2f0b7c90646ff848218e483d469b8c7613f41f9467b85a20a6c3d3462d85b20482313c05311e9189672c83f68bfb377c1b683671e99176e33390e288830b5422044bd8dfe432a213c2c7004617ac15a8204804f009c78943f1a23e35ba1a0c4f1254d0cae200850c859f0b54213426b8232303a0cec4e911361422097c591228d02ae16d8122809b0b3c32e802101c2140c02680ab0392469c09d87510e1a1c1c11e8261055e0a12055c04d059e3f6c1f883ef07d6008406380af0cba03849fe812f091601e426b850906562c72026c2cf0c4e197432c8021085e03c409d8133025e1c343838497093e122c135944109ae47840ce821f23a247e44438881203e4624484804d01550676010842f01c201e428488411fce3fac07894410c5618cc32e86590c2e06741a084bd2312220482793fd050e176c038862c8bb749b45a2920716e5067600b819d27fa23ba25ec0ab0022067403c82870a1221044268feb1fce1dc425e87d70c5912f6919944288830b6c5d242cf825e008421784410722176c25e85c7043e19bc2fe8625018e032406280c325b210bc2e3866f0bd6008c92b816b0e9603843868497093e122c44391e100f20f8c8d4807d09ae19ec11e850910861e4c13082cf024519ee03c82f9207e14cc9e882cf1d2918b65628ab1223a2b32312c3f7239e1e022edc42f013e46ac30383d10406171483991e0897b04bc3888021085e04bc220866f097a127c24b80c7015e09ac26b8f5514761c5c9fe9292897b0084217866f0bb604ba220c12f088212f4301c5c723a117fe0b7825c897b04bc010844109ae0b84217870d0e224cd433785db018e032406280c3015e098415c935d24ba416c9fe88c4888304bc010842f0882171c10f92570cde05ac59884bd00ae127c2458358897b10bc33791f90c2614e483c83f71fa2031406184bd26591106220812f1662198c3a58021085e04cc2ed80af019203140ce93fd09ae122c82d8b4914e20b549d445db81e2380c1354441825e0084217910c825f0384281812f0ea1109e8b3812287034b74894425b9ca2069c795423f9fce481211bc5852155066e2ae9294825f04ec010407989d213ac2738af880e321343b887d6809b00748584021804218ac31986610cba185c34d804d01c2140c038807909ee122c30a875109ae0d5c12d903f27fa07244e185ff09d614244208fe724da3a9458e40798d36140c0a180210d36038409780791aa9038e230826080f30084097874b05ba01c431586330cba1a6c070830700f247440cd93fd09ae08fa03cc0210c4e18ac31986610cba196434d804d01c2140c8c8823709ae4e94250807904c20904071902f27fa072411fc5ff047e0ab605c905a80f30ab48fc81c90d4a40bc974888100f10ab60cd93fd10e908de1c8863309c24fb403c92bb08c20cc4974943123a501c634d8503195e1a6c28180710285065e27484eb137d01c601086330cc2197434d804d01c208dc240848904b6135c0cb807084b7120416e823d01eb0b948c2407181ea47449158070832f0b741838197047a46120cbc4d70c2e065c8e8922b27fa17fc4e3850d10823f9c9368b7c846f008431986610cba1a6c02680e1025e08dc6aa412f85ba0b94097423789ae0b7430b8c17060e21047f3812f032e474491593fd0bfe) (ReplayFast.packedGroup 6 0x38c0348e05073a0e1c5a941799abe00041e680e30e3e1c740bc8e070aca182c32282a31c0a15d4853845108a63824352870d1c1d05e66af8001079a038c034847d0926145c0bc834b08a62d544748dbd00d21c7c38e814f1c0615946a685410b66182a0bcc069073e2d8422981791c25145e00083cd08fa124c6af80690a2e0e7c5b084531b89145e6af800108fa124c2cc834301c601a41a58453070e2d52249c71d0ad21a94376870d0e1e386c8a78e1f00d2380c6a9447d9abe00041e6834301c601a438f84cb0e3a130425c84c7029e118c2b4851708fa16bc28f8b5309262d9a28fc4c109960d0c1f9814f09821c74265871f00d2038c1a1856908fa16bc1fa8fdb0a3e124c24787028a3f01a415f871b058a147c5b78b7b0d621afc1418b408e07238c5ab91d321e111f623f847d11c62d4c5ab8541080e2d6431583f28b5f15a41a180690e3e132c38e84c1057e1c6c162851f0d6216bc4758b730d6e2cf414190b107e516be358871f0e3a0afc38d82c50d6a1ae44788b45050642c41f1451f9b921c6c8a48db88a2f114438f8575214e19143058dbc882f15d43269098869701a470e8e031aa10a8e3318e0e82f3376403488e70e3e1c7415f82c5029e157c2a085890b0a0a0c6cf8e2304de2cea032c39d16d10006032800101c605e41518d391bba15d48bf885721220d2c6f942a382f2147c9ea417980020194151851f01c6145c20b86ed0e0e37bc0bc89b71a6d105e2a3871b0e9e19149fb85750b52215c8488dad069634920bccddb036e34da032c2a30a3e385c55882a30a3e385c6f4871d0e3605e429286e108ca35dc697804f01c600a49fb806482f30a8c28f8e170002374c6f4868f00d21c7c38e82b709720b14263814f04c2118c6b2817904a6114c0078b330a8234bc2c981ab1b350006434871b000215242a285ae8003105c42c885710b6201c8488289000237b4699834b8aea4702000d0910546038c1a580011ac634a40239156800315a4071871d0e061a94228832700024562381c70d0e0638a220bc57501c61c744a08569069616a42d586450dda105c35284511be635ac0198327101a1dfc69c80470dd50d2e2b485750546038c38e89471bb6373c6b0870300661a942288327100a42444a78af91ae61194027834a929f36540d78d26928f06dc0d68d210ad21c7469b87030d4a120457c494181c637644a081b71a6525062d485ab0c8a1bb420b8e2485470a8c28f80691282374c358834309820afc16284c71aee11ec142846904e22cf24a0c51f27ed0a8e6d682a30a3e4fdc0718d250afa191466e9098927f4fdc5ae42a38a3e0a8c6dc48698a3e36e2151c2a30d6220fe4a089ea8547147c1a182a28fc30b1413044178e36105a28fc3850a3d16de84891c08a3f147c034855f0fc2038c16482bf0e3616dc837822727d22d7c5ac861f164116de3348dcc8a3f01a42af87e11b81038e1ad85b701c6414428f88690c9620fa434c86906ca0d846f248699a5a0d74694451f86b6038c828851f0b6e34ac6f0836b1bee218e700864b8a2e192a3f0c58323f9038e2db851f06b6038c8f083cd0a32299c325c71b0c950f3603484cb09720f3c70183cc8c971c44334874e81c716dc1ad8069056e0b143f085d50c964de407185b700d20d6c3f085d50c96380c28f84cb09720f343348a668c9701a426584b90c9645741e7866507a91f862db80690972131c3f091b321ed1f8615b82c50fc1192e16482b71a7916de325851f06b601a415b82c50b6e275a325c51f06b601a42bf91b323c2192c2bfc57f1a560d7c6944809a14234b41b38df68bb737a41ae8e048a3f147c1ad85da8c970adc16280e28bb701a415b82c51b5a16de43491b28b5f16bc6f585db1be5147e28f836d1a49051e14081468a3f15ac28f8d2e8ad7053c2af8a3e8a3f0d6c0c1cdd300d20afc1628d7711e6366c140826d035601a45a141478e3a1c6c2db406985920afc1628069037e060c1ad88090b2a221c4f4851f0ad634bc1b581471c0915ae1ad888705920afc162836d06d2051c696451f86b6221c16482bf058a34a46f4836f1bca051e81b8477028d060e0c18db10ad6147c6928069037e068c0a785210aca15a46dc864b10c521ce02186ea90c736a46e28d710dea010c49f85ac8c9736f46da864707be37022b5cdad030601a40a7856a8a3f349403481bf0346053c28f864b1012165429089e90a8636e432685a910b2201c2fc8dac9013060c6d845f9805246322b5c56b0bf1192e32585651b79192e0c18069029e17e66d885218e3e1c7418b8f4e8a3f34940c18069037e1c7c38e814f0ade27a428f85211bf6384418b85650a81148603481bf1a4a15bc4f4851f0ae6060c38f84cb0596130425c814f1b6237246de83170aca187228fc51f0c9a36e228fcdad0a3e1484014839d064a202443185f88307349403481bf030636e2032d14100c9060e03481a30e3e1c742ba836710e60c542b589e92162164c6d48a3322fe060c379894f1c45060e88785ad0c8a192c38f8dbd030636d2325c64b1b8121ce4a38dad1b8a1524014804703461c742b486eb10e61ddc37688070d4a114455d494786ce15d402381a3128e43fc6e7494783460d9c2ba80472216251a57cc71d0e362be24a3c5470aea436c84c917f0dda19144a34af98b261b8255dc54906da)) (q (ReplayFast.packedGroup 6 0xc5c18c8315019222041fa83cf09ee13cc03e809f132e1eac26b819c8f5726344898e4705b6135c4e9461da0ea391a24cc5330a72190c42d83170632187427983f50192126424d88c90f5622fa464c96912ca229c20582a28f571eac202841112e51266299852b09320d6c24e85cc8933232424c896c919314ac299849b0b9922ce00082008c3b265c30e88698c2e06744d54863a53a4a6a42dc5190c2e216c4cb485d8afe275a42dc4d707fe41dc4d545f585b617d242cc4e909d6236a42bc317063213fc06983f49093402c09545a78b4e22cc20489728a9f153c45945a7880e169a41fc4d7107d20861ff880c8fcf4ab476045078fce04cc24584d70276141c466923312a9141e24f80e30fce04cc410813b10921f9c09988d909ce208426b848b092e127c3f381330276215c206850710823fac903898109ae103428388430f2621641a9893c90b316bc760893890af135c071898312fa25a4467897309ce1004283884110863fac3c992071d82250c2d789309093135c4b488c912ca2544203883f85aa26ca410c0e30fce04cc24f882112da10344cd482189ae1f9c2458317063213f421283f5015e2084273850710823fac09588d890432334402c4eb10911f9e24f848b01c61e643f384d71316139c28388411fd623649038805117d203627e8317002e0c6400e909d07e520164208feb100a4cbc46c4805900a1c1c3669031122920168a689248fcf038c24f87990f9617f440283e50fcd2016056870725ad1e663cc88b3081e25a23ccc413081a229a3b4c799080e1da23f3c96d0f570c5c18a87ab1cfa0d7c3f0c3671cd117f6388931081c717f439e80e28f570c5c18a8f9108863eaa071c4fd01c51e16410884681c7317418b801706320074071477f875a0c02323c8bf256a24422fec64705aa17f442687710602191c16a89a30bfa21343b888c7129a0bc414d89390e13038437c45fd8bfa1432381d3b31085193614a830481c718bc1fe80e31b1e03522f1c1170bc5038e21780e28c8f13f4317904112c5187626a89788bfb0ffc071c317063213f407145f99fd64b9a2f1c71b284516ce14f82fc88af3b043d584568b5f08f49cc45ad8c2e02bc35892a48b5718bc338427b84620a4435c827a8b5308f49e64183830646c22d3c4131155163618d848d12d915de14982fc8ae31024285456b912a49b4461454f919e02e448d454991b602e4493454585ce404a290c57d1391147e27c84ce8a2f13ac7a844b99336104c45f449389be4aea23ec4f31bcd0c6e23e831706320c6c151851b0a2214541ae8dff1c02133a23ec3150a36144428a8df31be24012221c36d1ce5105e0b282e126fe40221e6c36f1ccd0f262708462874f08f41709242873f0b7c6fc434b829605343b1432985ba2742151c5190a36144428a8e0d1c1e40120c2c089074d060e3c9903c818f0c5c18c84ff018e0fd20bcc8950812232a071c62f07e501a638d84f5200901962ef85e3045501162fe8b94806700cc53a85a114ed00ce2d285a7160100be02089ca800300cc24f8001006600bc03491b309960b2c15b84c1097201141948442808b000458a8033856e00048f0846100d21f848d9402f8002122424091e0800301142b58db9029e011401985210ad200bc2b58d250002038c3268dad0bf2201c42c8dc527ee16b437a8da8806736b4000802f01c63494022856b1b7219342fc880710b200ca017cdbd005e00040348e031b5a0e7c6a0402f9b5a01142b58db91a4a00a4022800107fe0f3407185490fce2034403877f10b2060c0328179005e191442e4065830601946924183808a15ac692814f1b7236f40d785650a423642017c3170e3e1c740a785650b1a1502000c001005e060c697856b1a55060e0178db50002060c6fd800110c5060e0178db50ad60dec0c1402f854636d401780010e1234aa017c02f008b00046d8402f854636d4017854507be0dec2cc80e300d20afc1628dd5036e011447982811af6367459c8271030901162ca85911b3a011471042a39b6a00bc2a2859901c6191c2b88dad1a4a4fdc2d4885b051221cc6b840338aee3642017c0011b6215ac6dc83df00d20b2415f802f00660c9a017c02f1b5901964398d78805f00bc2a4831701c61c7c26582cb098212e40a78dc11b7a15c42b285ab21321874322883e805f038c0348859100e36f47018d41005e1e141cd81790cce3732019d037209d00061a58dad00020f341a180690e3e132c38e84c10e36053c03280330abe160c2a0800f23720a8c1e4864307ea3f6c0698dbd057e1c6c1ce897b1fd2232a1e4c65d1b990a8e38f86570c1500ce6dc806500020d0c26584c107ea01a47ed8d91054600ca193cd91054706bc69241798e3e0f22032c34300020f8a019cdad00020f34034817900ca0a8c2af81790a9e357c019800101c601a420b847d08a20c9c406877f226a34b223ec71d0e1e1a9220bc4b9098e118c24942a382f2357c0198001079a038c03484b9098e0a8c2b4846308fa105c249ce0908a62db220bd18d202e105a23ece051c260e742298b60854705e400083cd00d20a8c0328e0485470a8c0bc8001079a01a41a5839d0c9a2d921a5c0011b690a8e0bc854f0bd6357c019800101c61c7432282a30aea16a4853885908a2114c4038675231a382438686a4854705e400083cd0686) (q (ReplayFast.packedGroup 6 0x94c6ad42559ad2094412a8d60902f00046c38d4103ce36f2406c6630c191eae84a82fe8f331c742b388168e6320246dc472d80020b2415b81ff2262088a1f1c5d50cba19a41f146998a4a1b82323c2d509ae3f722c6c62f2151153e209908080df003c102820100de410a2a4c0e3040114f600782ed03aa08f47ff93390236109c81d801f262e1a6229cc2eb1ebd04e616082b304b9027600780970139038e007854b0005003e00780e311b101a62738a80801f003c09c8069132d0c5e3ff87f51c8d045614f830480d320fc09c899700d20c5c1ff84d70229038e09b80e31356265c26b800f00e301c48514533a042391a071c13701c514ae26b84328a0f1ac4219400f801e258a272c4d725d6428a24cc4130a19038e4cb800f00d2038c27280ac82f310345369240802f0bc439c400f827622fc09a8499001e04e44cb80170a0e14ac17381d509ae266c20981788a57249409c8997002e141c24c899b0272265c42c84130a56236c26b89c28a5704e44cb80b902563fac420841310fd005e00b89a280b313a49204017802e1ac402c914d0272003c17386ed09320b7c18cc74f0615016600b86b10272265c03485390a6614ac18b83190a7a04d400a858d09ae152449386b500b224622a4c139132e126429985390a7a14ac00a86470a9e1524371c4131385191e09c8997093214cc3d584131d863afc37886f31d923b141c292ce8b1b01a4175912a802f1bb400785390a6614ac00b853d0b1a04d4323903f002a2494172812d11b202e43968eca8c8f16343768499001e04e403482e7112202bc3238cef025a1b8c8a6874e8dc704d43768139132e14cc29e86e31042135c40288d88c8f01a40078891015e075417381350dda126416f85330a56005c2e7819f0616191c398871b04fe266c6db88ee8e63126409c874e8c8f14cc29586ed0b9e45343238731119e23844ce47318b463da2323c8f111c223122c6c13500d2003c2a289250b1a14cc29c853d0a5601a40078545002a1bb418b83190c8e169a396c0690a660c5c18c853d0c8f191c02c86e08c8f01a418b83190e5a0ff22d3cecd0e623dca2c6c00f00d214e4299852b0a7a04d42a280150b4e163476545a780d2003c2a289248b1b3cc41088f708933163409d84990272265c09a88d9117e0ab4492458d8b1a126409c899701c6003c034831706320b9c44881d5015e04d44d188d9135605e447083ff0d6a0fcc27b898a8b1b14e4299852b0a7a04ec3a581350b1a22fc4928015268e23622c6c00f09db0b7ca1244998272135c4cb449389d215c223eca6d2409045608a905a886f13dc23d41b5a776069c0da8f3c879b3c5472981b11e810c6ea1e8842862b13a495742a3a40a41d483e417991b226ac27580a798f24112007c13b001e0ffc09c89970a1a210c3c98646803b0324114400f827601a418a800f062e51348d4400f8276003c00e80a702f204e44cb850d10861e4c15188ab2362227a151c139132e4ad40bc890301123a7212dc4e9256505e609d831700d20fdc057831907e613fc09c899702f204e43ce899684470b24459414186c60f3209cc0690a3211f2063c25b1e2501a606381410932265c21b84930c0e0c5418c84df079e51342f5802300d204e403e86170b1a260426d822282830c6c4bc82a30932265c29c852b001e0c5400e85150a22050405284ed0c26351480285a70122022444f45a7862a169c6a7839d1a8d0c6e24c89970856031a151c2a312c504e624c8139132d0a8e18d82a289db005c0019005056e0b2400081fe8637126409e899685470a8c24c8997063613b424d896e89db18bc06342a38932265c15184ed0636126c45344ed8932265c30b848509361e6416a8405101e259c3d084ed244d1e6618d89648547126415189968b4f14646a48d4b0a2a1444802435f9ce20d7c73d44b98c2e067224cc4d7018e038c434422391b226ac9368889122203be3c980aa818f169c0778499132e088c1ff831709ae12e427e8615018e02bc82d88d88b4f03bc24c8223132e13f42d38319062e0ffc1fa80af09ae031c3cc84070f57416c4674799a0b6232a2f1c0eb0005176e2ed85e31f9a1bc47c445e38dde1bd47c745db9f1a3f3c3798fca89cb141c3ab435f86be3a22216c3e50f95088e272842d018e088a2b5c07d01e1088e21680ef0446265c28684fd06320c5c1fa88411fd602bc9d188d8885b139421480ef0446265c28385330a56173418b8315008a25b2111c4e501de13d418b8017063210b411183f489cb0a8c2729355132d139645f80ef0c8224944cb84d7026a0ab446c449981de146424c85150bc5126627a8319062e0fd400b880d044703ac28a800300d103be4cd84990a6614e4321885b10ae14ac18b831901de13cc24983f50446088430688d91fd226aa077c0ef0a6614e4321885b10ae185c4cb89ab082614344208fe724da2362077c4990a6614e4321885b0c2e0c5c18c831501de15ac064888107ea0f3c27284f300fa027c4cb849f09ae0674489896f05b6103495681228ad7185c29c85330c86216c24c80ef10ae230c44a84f1093a265c2b5888f0fea127c24b879920fa22ba077c8570a6614ac18b83150f56230c44a88b724da13c4445888f106a1fd443d899709e6137c2428491093622c445785cd114e1ad421e80ef0b4211ac2ed90048f57) (ReplayFast.packedGroup 6 0x1dfc28448f1813e4e52477c2f5059903ae07581fe91d71374167408b8116031a41fc2d509d620fc18180db1fdd23a626b8bae91c70b5408089ac91bb013402048d589b6040414d88b091771e4c42191329147135c7ef489d85b2203a44bc2d509ba048243ec2d5104313ac47a8302901b0b5498f47c98e86363a3dec4f524fd1e6698f81288e1b0b543864733a2524fcc936470d89d6135c18082cf0fee1ffc03e8feb0fea04ac28580af07fe03c22d3c2111e550ba6180887d0df509567678878818f095406382af0a95095606382e705ca0bac174890d134e24d446a89491242073c38a82d704621d8c3d7934b027622ea0d4c6170b4d031e38680c7056e0c2c12a81a920f223b212ac53f1042095449a470d818e0adc2a5c155029e09720d4c151029e06a46dc41e79d46079c78d40c7818e3a84476890d001a006c2a581a50276028a2a5c151029e079c2a5452f8a5e39020d2c151029e3a6471581a71d2d031e0119011018e06922b0cf1b1e5e069c72b43cd8a7614b40a8814f105e20347a141a585ba06941e6814f02a204ec44e81590a973904786852f83563c221e6c13b114506960a8814f038204ec44b40c78046404429d852d0a5e18349e18423001a006c06b80a302a2053c75080c71d2e3a6474d81a511d9031e7508151029e0f3406380df1c9639040d28e448a5f0c247b7408b82a6055416f808b21e60b32033c2df001a054c0a7801b00ce022a260c151029e30fa25ec28d06090fc636e914c879b021c46e40658db21cca02bc16703810086318873a801f003c21388e305ce4ce40ea82dd058640ec1f8830b04c209740b291e30a96015c0a7853d097a371c2e8864100422df2017c4c3099211ea010c4bd022e008453586b70e1a29da010c4c3099211ec5b88d7d1685003e47182e703aa0b748088ffd079a003c01783cd05ce075416e92e9061607f4131856100ca03ac01082e705ba0c2c1e681fd04c60754974856111c63ff4017850309824ce41f880a10f321a94305852f1bc6474424a91d88f33158417382dd06162744385860b23a214bc6f144c183fa098c2b086590f7a1c343a7406584560584112402f879a0b9c4718ffd05ba40440ea802f001f3f940b88037001d00be1e682e703aa0b7497488e326720c2c0fe82630ac2019404f80a10c020fc43cc81610b062734417851b005d01961e681fd04c6158426082e70c16019407587c9027e01023e4c13f14ad13061e682e703aa0b7497488e320220c2c3a691c90982010444880eb14ad0f364718fff05ce3ff40ea82dd201207fc0b783cd10fe03348f243cd85ba07540ff82e711c646ec2b292e9202218e444880530a89015e02a8057044906ce1e688e903661f22474ce4111cf06dc78648e385ba0b14000825c91b708f429e871d0002088c2bf825e91b3004400380a486eb13dc1a78374919f4c7c97348cd85aa3f8a465c42522e12326207850c918b190444848c38db21b4c0e148bf89ae428a45bc4eb25cd22ce04381ef256922c616a93b110f10e9618f83a48e6713e4399445789b6040422b41fb8c7618d40e141f583ea07ec16648af89a61422455c5c70ce5229e278889f9fd63f9c8948729015e185c88b489589fa0e5c31a83f88dff1b9c8c386e0801f003c37f488b801e2412444c00f17b521fe007935c90d3003c9474259801e096231cc00f0c7118de007863690bb003c90c485b801e474a429c00f10a521660078d5690af003ca0c4817801e4552404c00f26351ef600789088f33003c97e41df801e077a398c00f26151cb600791e88c97003c9694629801e4bb21f8c00f07e1152e007854a82c3003c0b0457f801e1ef22a0c00f249d1306007862887eb003c8eb43e3801e4b0a1dac00f247d0c9e00790ba84df003c85841c3801e150200fc00f003d06c616e93d281db1d3c01f4051858a1c6c15f80ed00a23734383826f10b206c419385990002070c396857e84df0a0433b405190b206c40288d2506de36d2028c0ed03622164028826f1a420d9c1f08d9884df373407681b110b2014416282bf05060ed41378d2706ce0f846e843b58362216469b836707c237f2137c0010b32070c19386f304de2d0438683b480a30f8c42c80ed036216646e6800105920afc0e18225145e01441fa8d910b321c746ac82111b8219848af84770e610fd60d880ed064e2ca2028c2bf000216640e18327058a0a0c6c88da900a237220ccc4e9212503b60d885990002072c0768dcd0c961c7c26584c1057e1c6c162819900a60ff41fa866128351cb600082b7058a1e6442b40ed9b9a06c4325859900020b2415b82bf058a0f8c51793f703962164404885d0cc2199c3cc872d0456097c0768255161e205c1de80a890b306c42cc8001039624fa1f1c1b10b32373438693f707c6000416282b710af097c41ac255166d0f8e1f181b08c970b1415f88f307c7166400081ca83334674142819883530f8c0d48d8887c700040d981ad1b050ed600082c5056e097c12a8b2c835306cc0d48d94836336e46e6871f0e3a0f8c410864b0e2228bc1da80011b52361c12a8d251b6a06c441a43b5801e3a841da4835965e0dac1b28dad217236c21f1c00f00021c7c38e82b7058a097c71b870b106a28fc2a0858907c607042ea43e38b6a0f8a41ac53522452086385945084ab000412a8d891b1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46c44cc890f0c5e051433742a9830a24cc46b892311160bdc44986b111fe135c189830f0622209c28482a9108225843bf8831113e24c24aac7ff080245da4a4c94925ad235e46b89230fae258245ec8bd1115235e3ff87f511ad25261f787ca91af23fc723848b131122f609988bc9117222c46b493585e21b744494923911604d446b488b924622f44458934924723fc26b888b12c2416c05784eb0a1221047f58933256622dc48788c51245222e47f84d7111524d609d8960926726a447f84d706260c4438a84e9104d24c68968988925b01f42f588ca9253109489e491d862620e248cc2d52679241e1c8928a920b0bc436a873a91ff06144ca48fd84620a441d548ed8666070a468c34f0722107c9ed48c38eae00fa449c4fd112522d620f932091531df423f8050914b43ac23d489f852a0a6c4a59211126d222e189831109d6222c413489985ee4f82449c7370e7618bc3ab488b85521aa2434c2f72111218644d844702a9202e3a9803e830b04fc0c2896087270e4c00f4185830a126c4b54185830a04dc46b430d8db64a220c2c18512ee146c248848509360c342798869024a2184376880b288a18cc068855506b2220c2c893b90bb5202e06b83910842137c279888b20924624431880b0c0e2462445c0d711121084445833f00720024718488b8dda14a4292855d0ace1b842ed48898722108426f90310f164dd40049049211a0cfa186c30d133121a609e88bc861b21842d086450dda061428c851b1112104443488610dda19142d085190a362224208830d0922222a186c30d061e15547db8f990b0620ea445c3910a36146428a849b061a222c8c48fa50ab2161c2e6488b8a36145424d8051224e478470c905d110e04f441781c711312226186830f1f623e848938fc090c304f443045e38efa14fc06285e288db13bc236486b80723fda430c137030a12744688975116a218438589a490c306144ba880d10c213bc242898490c34b9c09588611239061624d813d117a25ac202818486770cec19c8007156521a609e88a890731a5c22b4185861a0c442a884dd03091ede0578ff088db043423688390f6e481a237c6b9021a11ba430c0af10bb190488b485b89fa4ed242cc1690b7e072a063c23d285e031c8e5485380822892416c04114ad1eae38a81cf05a61eaa0d5cf891d1206ac79e4817902e3e941b08fb6902f0db41b38f9890134f5c67247dd89261d6e810889c8e1713c4385473188423f4a396c2ed25051c2e16a889f23e9192e329886b24d918e602a888283a3074468846378a8e24c22dbc5b70ee918a61dd93848bf713a42758af08bc3181c80e449389aa124a2aac4f3084220b22a5c413255d15062ef85e0844b161438285cc801b0034112453f801a24120fdc00d03f514f600688c28a77003429e406f801a01ba04ec00d013914d6006888a8a5f0034444452d801a3bb2260c00d10d10966006825887eb003431c43e3801a18da1e6c00d10b90ed6006885a856f003442941c3801a21620d3c00d0e610696006881682ab00344044153801a1cb20a8c00d0c95053e0068628828b00342a040c7801a0fd2045c00d07c5019e00683b4803f00340e1401b803e00360d388ed02a205540a7882f001a006c1578067053e022c1418705133d022e4768067001a0a4c4a44067898223b200dc14f02aa097400688ed003624cc260401b829e054c0a888ed105e069c00d8663040219743348645001a14ec29a852d028a14fc382849d0e16171449a8299079a3cfc7a38f0d1e8a3c9c7a4854d02b215ec2ec8679112623fc483875b080221842fd401b834e00340a888ed029e20bc0d185350a5a05542e784c10e0a1c2c14c829304be0a1c494400d801a04ec033815111da053c41781a7125a006c38588ed02a2053c260856104a214ba033c54b055e0adc045895e803723b44ad829d098100360d3800d02a223b40a7882f034614d4296895f00ce1f72006c8ed001a006c06388fd0146229404381a4834f069c4764031806215524a8c2d100e923b675088ec929f03846c7494d89aa101c4e144c3857a130c39c4863a536218c7e0836d1d0524ce14c829f1265251e079802b0ec11f7638885ce834f05440a787dd1e6e069c79141b5836a4eec78581af1e49069e0d38e64917f0c0c3ff87f5117d1e2e317878a92873f9c91a91ae8453062406882289283203c95a8bb6927f203c67648db8b4a01741b9483581e601243ac4761809201ac3b046c78efa221a2aac0f30aa915fe363824505091116222889a83f307e40f9827e844b04641da84268447088c38f82ed20660754112871d04de15649fb82ed0e3a088c81981d5044a15fc95f88db1b8620d246dc2e111b524f614d877e92730b448fa4931836e47b22c6c1170b1907d600081f4924f13a49114873836e21ca221c369088524961768ffa9243170c8fc491b800246d248cc6571da1008617a802085930aec1644223856e088a48ac6012599244e0008d869223068c55c458d8846163242ec4f710b9243617a940882ef4e140bb488990b62222484c2b91bc50a3e168828e90d30bc443442f38ab20bca3ddc5590f75215e06786848e630bc442b42c985921cc2482c4250efa465408d811906ae027400f8333211d240e1c88425239d23d6122868c91e7103c2098b58845b0bac3a0822c8eff) (ReplayFast.packedGroup 6 0x176c0ff91e102ce218c9fe8b5a868f122428187690286122c092898b0eae013e244843b091611947818fb1009e3b8c74180f3022243a440a834d068e15bc2ba83611f8220ec7d0498b891210ec245847712921d547b2498989ae10cc66c43ef814226141df8d04866b02841aa860107de2612106c4b50c0202844c2936d041a0cd24c3c1550f0926164c2908887df180405083e107de0f4419ac915066a007a4c2c2af057608124c1c119287525fe61d8101198d1e163c28099003525f6507831f142123be38d81d511dd259e33493fc92cb407c23d49479d5a3a0406c8ed2926f05947f248e59fb6417a466ccb721be30ca44fc4130812324a41ac2490a62067a411c2d10d5120064208801109918063048601003d1e163c2801a902f134c52647e191ca06aa3ded231248e112423d47b7a5722c7a3cace7d08861f847c840e98a1a1e54074435f902e0d7a3bec77d120e01423c6ce83170e3b523c2c32722051cfe20792e08e5f112434646cb82ca1b2a385d2b918b10a5e14b92168d37122421d42a394c20a8c50d468983fe080c2ac92008c97187c41180588b3b160c0e4435186a21a6a2cdc01306b10ea63c283a880e3135c038424d8faa0b440e7824d0b35155e95a879310861262089c113092743a4002448d909a1dc432842b38826135c3b9422b8b3a17c432a41e59d9e19320e6c8cd235d06260c4821e837b09fc344921a81cf06f4073813f1951039e0738bc1037a0794686884f039a19420f2ca5101ce2f0416d81bd03ca30241158af70c8248a47ef8ce109461edc88b422b826e06f20f2c2db026e2bdc7ef84a3119d06f60738bc114a2340c0de848d256a1e847f58fe7170234340f282e7026a2bdc89480af0c6608ac16082b313a23424902937118e107965e092b50f423fac60488b703c912366818a51037a039c49b81e5826a2bda0decd0301ce2f0452888a31951039e249813f01cd049e2d0864a81cf124c5288ca901ce049c0de8c09026e2bdc914870b19c106f6686813715ee13c44be412781ce124c3a18127037a3384248849b111106f657b8ca905aa1ef4604874314a215442ab879305e21fe4638849d05fa0a5468440e79952124c52880e7037a343416a92290606073667087f7026e229c57b41bd89260b54528922919c2049c57b87d70ff21e4c39f8641229a445c2aa80af01a216447f883590946099403e88352092259c373832d03c9049e09b849281cf124c52881370f1a32a452884931a0e302416a813715ee02e44c38ff10fae48a425184af0fee1fe43fe8ce11fd61e4c3c887d10eda137c210812702420994079807d00fe02145ee908d0bd6180424e8d0901ce104406f8cc9091a33c47608c41037a31c41788151239506f697d8295039a40245b885a30379039e0738655243a3bbc2d0896489272944681872f128e25fc17381d5001e310409a8af7113e343463c87a11082124c67085e100fa135c4c0c2d9024525fe4a38d0314a2302409a896f15ed251e3978d0314a232a44a390390c8e2bda4a3cd0314a232a4604894715ee13ac4bec2d5119d15c645b8feb108213ac26a8570928f340c26b82d5128e318c6864947928e338416a8d0309ae1cbc30382f706061fe43c9812300fa46dc3848cf11d8231024a3d22914a11cbe6818a511a0e104c39782df09ae25fc173800f18820b644be8af709d6251c63a8d090a16210c42387930eda048c760807d19e240742f586550b421254664497f9a06294426b8d07082630244be877315ed25f609a872f9a0629446548d0708261cba4bdc52922f123b6a1781a691371c6c280889b088e0bdc47649798c121a9244fc745113d1a7e208869e92ef1d943f8497585ea1c224b9c49515a525be45b8feb108225b6275887a92d7103c95740c785c2045c11e82ef26a2031a491d121256923960db8e48911b13842c581170a020bdc38d83910c6a14b4198888d23111e3e0b293cb038d1dce2758773116d1c2e3de870b1a191e364918d0c8aaf022405c855711ca1be4683455781721e343c785570f260a9c40749698e3a418a4b3c4f509be0e448cd8554906b13d426f84210c82423448a8534830b061441a4761830a1d824b2c1851d8d1a4e0c2869292c706148354005830a00123b3c1850ecd1d660c287588fe306143f84851830a2142291c1850a451d960c287648ebf06143af49618b421bea4afcbdd246e4122154c2df0551256e17887430df11cfe39f903092970cc41ea46ffa5d21bfa41fc0af0f1516ee39e85ba8c8f20fc323493789d624da4a3cd071a1a135c2098df4926f341c2a58bc09267061c9434931848a07d2491caf718124f14683473781223ac215bc4fd056d1b0e2069272856f1cdc36182b6923b3f8c920490f8f4602aa47fcec111af1e4c42188ae918f135c84048bd80b21b267f3888a8b8b171444145bba1ca18bc36186c9028a14bc2dd866a913f0bd4096488b908221ea410c2db104109d638a8feb1fce09d43f64311a2520c4413247038e0644ca189c32902850c460c289471fad0c3e26e88eb28960992154c74b21f1061646b89a11246258416a88ff0552139c0c2893311ae248c44582f711261ac438d81171312227c36986dd0db2252c46387f90ffe0ba43c987f50b32143418789770efa25fc45e891d093224dc3848998861f0ffc49988ff080e)) (q (ReplayFast.packedGroup 6 0x133a0d4c773035229ea37ed02f24ea48ac93d92a4835306a483b46f196521dcc53c46e98bca190a2b3ca7b14d2270c53a4565840a15940ff44cb92d218021fac3f50a89131e263868b05990f2e26593dd00a10efe383847a838711243459351003d06d6209840917f5032e2fd850b10823fac45b8af113862baa032ca29141a288c47e89fe80bf135c3f3405b8c760192027c4810a06050c02f80cb091628a426b804f077e016c0e18d8f141a4ae451640cb8a06050c1df81b509ae013c245805f00b6070c6c780cb081e12241e540cb809e0efc6c7805b09ae122c02f8cbb20ee185c065934c836b140c0a1804f077e016c0e1805f09121cfc0bb80511de2363c08b84d70a06138c65d8c8b086641dc3588617036a477c1af92a50cca2c5c0aa41b59e063e847c382710acd013e027805f1455013e245805b0a06050c0da8503028604941df805f113e013a325c50326190efe02d804d077d16c637b82710df9159e6288c4f063e313219cc4f918b90cbe33986710b620512177c2e120010a8e4c181a480bf017c281805b0902050c24581b59de213ec17080cb21120ae43de825d06ae05bc4c3405f8902017c245850302860bbc02d832f07fe14344a781c3109a1dc40da856709d20a8a197c2ef09ae0cbc358843314ca140c02d864b00bd0cbe281848900b648b402f848b02860bbc26b8339234a0cbc286884d0ee206d42b38433009a3c0c7c38fa104e225f2360c2e12429192e4a781428acf298c3268a1c8673140c378814282ef0ce42b3817680bf140c34d848b0a06050c09282ef00b611942448769245a1d5c7418f871dc63c0c7d08043005203cc08890e90ef621cc02f8fc1034617522ffc72b0d810bbe240850305de050a24cc4ab115d0bbe24c87d683870b8411e82ef24f217fc0e144998ff21e4c26b826500fa126402d864b0c0e108c1e884890dd1192e3ff87f50a1a122432546f1929e016a374d1e1040d1266374848b0de20b5483f82d50606016c3fb8fe709321c9c065917a893312644e38d188e4f12646358cfd240a33e2378c48b0dd2016c06588688dd30b5483f850d09121da2065c0cb019e0b84778801b02de028499a825d040e09044bc404f9316013a360c9150a791a5e36e82868c7f185c31f468d88c23e6a313c33301420f42290cca31d8230d223ccc4b1d823402216d36f04050f6e2af85cc860311dc4a442b18722108c1f941319eca3b3406e8e5a80b7120483384890262135c245805b085a1fe44218509095613a453293bd036a0ac4466845713fd0ac650d864d14c1016e245813100b61844211850305621d441ed88cd0602322a1edc5030ea218441ed847905363e3434b84e51a0111e626b8d1b19aa103c4a843db89ae0b546318c4a8603103c7e342b18262016c211862f22d611dc96b4037806e4302106cec11495016e2818143041a135c0988d8f00b610b40cc8a6480b71224098820d1b1e045c24586110a06138c26b846500a20ac44668cbb19161cfc7e391df08663e347728e8d1f763c1c138805b227643ec29042b180a204c481c820d1b1e045c24586110a06138c27b864b0a1a2104421884d1fce1e4c3b8868d05de45ec067830107b6260c2678473050a0a1c15882c108f2176c313866500dd11e69148cea86033f1c7c38ee304a6312462586f10e4d083628181430262140c2458751277a135c2448301085a28dc10687f90a1a14240da875d080212ac856845714010c0628184e309161ba408b875110d204c431792d708f24ef481c93810c2213dc2328473099e0f6c18088cd19161cfc7708f851f5a3f0c79c8f011cfe15e402e86c086030c04207850d108621343c987710d1b1a347608c490c9a3082346ccff0c9a31b2180ca7105aa0c043fc87930d191aae20487728d1b32fc44e8c388c97140c31bc4091011162e7f58fe70adf44a49bb926c82631204244848b026228dc21687f9108614342068a0514b625c4513442d8f2629341e9cec114110efe281848b0ead0836421884d0f261dc40da820d068f3b044ff420d9d82281c32689fc836b288c525864d142505fe5278a49138627ba098c5030286122c1a38503091201440bf87570c2204c48578117072213dc10686b108e606d426783d307820efc1dc83ef13120d7c2c290250b990fbe21680ac87a718548b58fc71f0e3b8c7418fb102aa162c31b80f71f82090c41d8a7106c23e82106c4d709ee11ec6df844b02aa261c9f7861510ae185c7c183ff20ae41dc2c785cd06be33620bfc489091605fc358811700a213dc1a3839108e6133c0da85030eae02840988f65077e0ee44c2803d07ca059c05685d506be26220dac40f082633420bfc50309160d1c27b813108f6112410686ab0eae36fc25a80a1215e12240da817f015e0f941e9803d02ce17542cb85db06be05f46678bf50c9633621e9d1e10c52080a19ac271190105fe05084f727de45ec4c2817f0b060eec1af8a70836b14941c883d3079e45ac0b091e10b060fbc0da81c711e504c685783470912122c27b850306ae11c423b89490eaa184419a89870c22140c4a4875501ee0ae41218131205e0f841f7840f0826336453884e5190d0fbe7e38f871e763f24771884b1d050cd6244847712920e4408b805120ba11c41aa90af0916028419a85290d1a44442e682b1058209141f7902f07c2) (q (ReplayFast.packedGroup 6 0x181c3a741498046052436fc5eb22f9147e38d851e8cc31564812450f89f21a5223cc4b508f507e6395847a802b12240fc847907fe013c00a848b05be140c287874f0cce04d49f1896500a6259a287c04f03f211e41f283ff09ee005424587450d2a175437e93fd0c6911e6287840f0a06013c00a81f9091611e43a788dd09ee0b7c09a800916ba19840d993fd243e2c42330c6630cba4d9410192f92185143e027801503f213dc09a8965218e413c7ed805321b911e600a81f908f2122c02787450baa143c9fe88f28a1f00540fc84790916013c3a285d5026a431c26b837900663d6a23ccfdb1b7507e627b8015009e140c287874511ba07e41ff8661084618d44b3904f0dfa43548bd850d1082210c7f58fe70f26120423d86b112922a748d784788c6b135c09a86f083f3140c2878051002a38c431a8409081e2d740fc865d269a20220fcc4f70ba24ff40d9904f0dfa407c0fc847a8c6b143c00a8f3f0dbe431c383904f27f23d6a287c48b0a061d3c00a848b0baa013c16f87e507fe1dec4bc84d727fa1bf431a921100fa143442187930a1d25e61ff896589ae1bc24a8c0a10d0a1e123f2c0150916175427b87e50ed223cc42586148fcb005424585d51eb63cfc36f8707836e394236fc01509ae1dec378437996421dcc53741a189ae2c9c3b98a76806700cc3b98b270b422c9203bc1a1207e163c952406f8dbe0a1a00ac48100290066300806e802b0064027830709160b7c2818077026a13dc00a860727c6015441d865d0561005624480150fca00be8648988802b01cc11b8015005e0de446f89651075005611b83e500e6014427b801508ea014c1ed93e70e9d11d67c0898b2192422c29890091a7d005627b81c923a2237c00a40d5a34e072203bc4890032013c183848b05be140c09a941d0292263442c807712f220ec0e4908b27c6063c4be4077809e140c16f848b060e006409a941d0292263446e861109c621643a284d700a201dc41d86630b6a081429782c10e5e1ac44a880d50812103c4c240d589ae14342b688411fd6252423a91af0112300203bc4f701aa422c03b8706931b507421d8237131318d43a747e580a620ec3f283da8c6b13dc34a8c370c6a0b041228565098108de27b80731312014c41d8987046e0f6a4c4c073131643742c7898692fb25a40a249798cc616d447a820492cb16141ed4951911e1ed43fa894917e6143200cc4810031252645b93f108662c2a2ffc00702ce072c77481c08977001c0b3898b039616240e0442da7ce0f6a00cc4bb06ea10b425d8019009e0c1c24582df0a06165c30386690cc2216481581c9122a12e40c785fe8b2f1d3c61b85970582129a216c4bb06ea12ec00c8423097600641ff804f060e122c03984f727de261c862858f211211ec2248601085a01f424590c50a1a210c3c984f708f6112402785030e9e135c0fd81f30f76143e287877313022f5a287c981155912ee00c848b0a0612ec244850e91eb0b040ec82850bff1b5c00f450f8a3a19a442c88dd0c2207240c7852f089223d225dc489009e135c09a801907fe122c281851d0e8a19a433088dd0a1a0724420902f1fce15b495286b108ea1dcc8d78c1888eb02245724019809e0c1c24582df0a0600642448e3100a2028423a85970e9e2164303833f09721b5c36f801f03b224542878201130e12ec0fc44b9850e12e4142459789f21a5461b89870973090c0c6878488eb013c24580191c6201f4244813508ea1d1430384d70d8215b42078cd909ee12e489e456d8a1a210c3c9897d0b2d11d6245848900e626320f9c4f9060e0b7c0e581c923a205a442f85ff032200bc4a44073a05e262200cc04f060e0b7c28184891c6200640f9847527f201ca0dfc287050a06fc90740739c6247bc028848b0a061c4c8e880a50c2201cc2b644758912014423a847108ee2544142871302ce0b04331820083e738c400c848b0a0607cc3a784f90dba25920f9c04f1c620064244830709160b7c23b898906aa0a1416081f30b9a41bc91e41f3809e38c400c830708ee0a1412284890916452c3b4850d10861e4c03e84d7026a072c0b486a5213e26044bc401989120144027848b0a0607cc4ca93f9003125f64c0897c803323640e480190a6240fa4cac47508e240bc02b895083e72364028898b0a6200642c285830a721d3a00cc30705be1c4c0e591d1217e02940f980191a7d263627b83f7203e431423d456da39e263432c865d02d215b24c6c4f7239e254422483b4864f0d3c44041c3840608140b2816905820c9c0e180f6931740fc1ed498987b6161c0e448f58dae23d21edc1c907b607024c3c1c90382157c8ad4985886633024bec9790d174ae4610459782460b64625406f864e01ba00ac47b08921a2c263935120ca07142cb8169002925e65ea87731555112e2258327098d254627180a5217e454a01bd01d006e08024a4c1c308f5227e0d588f290af10ec42b4873835241dc5954863a6fa081242bc7691ec91f8626481c2835f107c3009320835706ac3f08e65035e3cda177c60105dd212e82793fc9077014c0e4481583aa0b7c910901c8f7b09ac00f477b826a013a2b3c4d70ace1dcc594475d89ae032c83b8a9e8e7f13ac3b9850b20ee210c603912f17b11c9e10181ff0c020b0439740cb89ae032c58584e91386017c5544707898e) (ReplayFast.packedGroup 6 0xe842c4847523a213ec225847a80ef0c1c03b874e814b00cc1ba8033009e140c05280cd05be0b940c781670da2165a0b3c4b90142059c0e591d90e4d058600a84d709ee1854a1c83ff0c2e41dc53240cd8a0603340b087110e9d058606680a50066140c0e591d102d21d3c027830705be40bc27b93ef0b1e1f841df40cd809e0c1c052902f0066005411684f92702217c0f981910b9a1eec330807d0902205c4de84eb0a12210c3c989811411032e52e89bd24de299203bc4f900ed029601984f7039202941aa858327dd02960e4871107b501de0e4822d085900ce02782df0a061dec01982e5014a01dc065805320ca4f8c864865b01c615944b481610a1e121c3a740cb83824c4c0b480cb0e9d01de3bd80a5009e0b7c01982e50a06014403b805320ca4f8c864865b01c615944b4827f02c214e4245874e80ef00cc0e081c902d201da065c4f70d2a38cc0fd40a58912140c01980a5031e013c06580cd02fe1c442e6417f8b821d3a066c2df05ca08b436e85cd0ab206fa065c0510ed2140c21d8033014a06340c7804f05be0b943bd8015039647440b480e311ea06b413f83cd04b2185c0cb84d70a161204420884302fe3f9c3c980cb24da3b0450540cb9d8226c2052c033038207240b48077039216e40e08169070a0d3c27b832726e6407c8ca86e90e5638cc12c4077844a0a1a019c77b009e0b7c0198f8100ee014c83293e32192196c81f80e3201214c4124830703e901de0e484890ef600cc281843b0e2208da019c4890a0610ec27b8033205e4654440901f07ee17940fc941a8067072438889870291005600a803309da013a019c0a500ee0054245804f05be1dec0198607019619b49f1933108464e7c31590f900aa033424485d2819b13dc294855d10da11e48c4403389121dec065848b014a175402782df002a43e493a889f0baa49d427b81ab09ae17541bc856700660bac39c83e51f81032e052801500ee013c16f9363026237341d883c121f213dc37e898312a102962448077009e00541c882df061613dc15d8135019a02940b2900907861c5a052c077002a013c066939f07220b7c18582bd09ee0afc82c82eb026a068405790f9091602941ff807327b5029626b880501960292066c077009e005416f830b05d60aec09a90f90916185c06686071a8624dc03e84d7035215b2066c61700ee013c00a839105be0c2c15e84f7057e416426b82eb057204d424580cd0353103c0ce8cd8834301dc1ba839109ee013c16f801521f2122c0d0939f00e60ff20d0c77b00ee013c00a8ff305be122c240830b057204c41ff8423019b135c30b8f8322221a9438c873f0eb90296286880510822a6c54f823f152501de24485030c6e03340278135002a01dc052941d1eca0b7c87c86fd0c6a0c2c0d582bb0cca0812066c0cd09ee013c09a80a509120b7c00a90f900ee1bf4934848b0bbe0ffc9b1807d05be43e40d081a903560c2c3dd82b90ba649642c394288353135c2b641a189ae06840d487b71655052621d807307ed01de02782df026a005409682bb00ee50742b2900903fe02bc27b90f9019a122c0a481c91076342c46f903f21ba14c41ff848920a2135c353835f100a176c56b4149809e04d42818015025a0aec16f8077283a081405284890cca18dc7b240a5802a122432f4077809e005409682df21f24d8c46c80772476029203bcd0b00ed02960278503002a04c49b1869b10b213dc1ff812d057e05240e480570b6a029429783990892133c268807d009e04d400a82df21f20334934848b0ad9197e28188568bbf19cc33883f70ab20d3c1aa85d28a3b12242ea40cd8912013c24580150a3a177c09a80cd0b06174ca0e8660819b005428e814907d60f9427b80cd0c5619d40a2871d0892133c2818808819b013c24580150a3a177c16f90f9234e04d41f287690199177e16f90f9234e04d4004830b05760bac86082050392177c2c186570c85196e84590c903fd147628e80150cb6197c098451d809e0b7c00a90f90a3a1bf43de804f026a005433383ff27fa135c37e861710e5196e00a85030d3604c228ec015009e1f9431581c9207e236428e865b1c611f9602780150f7a3e0c88881c90b1e058481f88d90a391ef602780151fe5199e00a81308a3b0b7c10282bb025906b61728968819b3cec7e08f87035a135c019848906f1005602782df002a075400780cd0a3a178430380a10402199c2a29173084645d2333c0150c661476281804f0916005406683cb05ce0b7c28e86598a8a24540ea84f70bae1d3c34a890c8baf07542eb84a703161ef40d2451d8a06122c3a7864100290f2e1e58890819b013c00a82e703aa122c16f8503029203344b4806f0a3a00dc0a283f10e9d147600a804f1122122c28183cb918a50120fcc4f903f1033602780150292122c28180cd0fca00dc28e865904d7199c17381d505be0f2c166826b1013120427147078916140c3a7426b85be003c0ea82e7098e13dc87584cf07d6151413590c10016264c452426b81a213dc00782e703aa0b7c0ff8707034a2054135818b17f11f960278015112218cc28ec50309161d3c066c04f002a1f940a482df11de1d1427c800f03aa453432080cd13261224005851d014a159423b8fd10a791f9602788c5002901be0ca806e8e0f002c0b38834806f075416f80368de3)))) (q (q (ReplayFast.packedGroup 6 0x8d426b8fdf171d08d62f08235062e045c16a84d705f6140c4f281cf0ca2213c3fb87f90ffe290c3c987f504ca3ca403e80e70efa29344e388af14ca12bc17b894f10d248443f688930eae237c50d8f3304e63bd211ac3170bc20b5418187ff0fea17b411a45f7a56a2f322f6c2d506061fe43c987f70fb20bec28180710b7621a44a780af0eae02b41f786171eca43642098bc88bd31afc88e88371a39179629992b48bc30b5418187ff0fea122c11a45df8916039a2eec2d5118d16ee5e892b514c916d617b82b7a6060ada18bc069037d08d672380e684670c5c181415d89e21c540e782d723621e847f58fe70fda08bc11a8233050a1ac439186230c4205721c9c6db0daa022c1c9430b885e0c2a2cfc2c9044d165e1c884e120c243348a1439387a2418419883928a7707447c644a9830a470a243d297013907be7f0924c803b18cc00e415d839e0b5c0f78487225217dc0ae80bd017625da225cfeb1fce44a40579299274e3aaa1dbc6cf076d07ae19983ce83d307ac49681e8874b1f6410ac21502fa3cb2126c0f301fe1d8208ec79301560474254824c84771e8c760411381f6044a108d26121b1083e212861483e70bec0f941bb89fa03240dd41f38b2e14ec62141bb8c8224a20dcc4030749055e0ab925682b7031400d406f83e601ba030c2d50e2a21e43fc834b0b69001616a84f10e2a0c0c99187f70ff21ff422588971fd63f9c3e88083011e5124095926d235e03cc02481850c46188410782110eca00143ba876304ea19f43f8823b02b60a640dd81b90b3e01822dac4f105aa137443c82cf1fda22c43fb808f01e63fac3b0812a8b5b3bc403745a782fa48ea0ecc1d90bd116760e892848b2f3a4414d8b7480df0754037459585e2472a2c7c371008e0f5e3af83d68b133fac432406f8d9601ba0ebc1d724a915fe9c4801a8adb4bbc760438b8ebe1ddc96841d38716186c2f681d30bb9159e14a89188ac310f441c453b853e2cd20a6c1490205052e0a5814d0fd9147e2778798899b05bc00d44c78476001225dc5a10c9d0cbe3a4842b0c660cba25cc2ed252111269268448894f4e148388674890f02448f391b087030e04107827488fb10bc2dd447ba09e11e60579096851b0a3411887aa88eb1fcc4b8411189260442225c4dd04c91126a249129235e03cc05e86b70225079635b81e4836b06d44f6428b85e21ceca19828a888b2edc9508a4285e70bcc309442d85d624cca1243cd82ca0b84178823d022e4d440b8815125ae23943e543cb85e21c22193c1db064d0f0e3288a90877f109c7ff43b183aa24921d0d1b113b10e6635f843286f3329c35a8c5686bf1ad4219415382a60b2c0cb4355881a14321a7c40d19090c6e18d850c8683260431680fd01f21d82193c2ed21650c2e31988ab05770324217927084ff0324319927084df101c20489f483df46c404881ee84d7100420489da84b333147608c3884870d3c112417b82f619ba11fc60525bd08de2d38ec2844b3f9c27b8341235e1314a15420595c2103456741af872206ba0ffc41111b507e608b889a83e70b8492541c38e3a11120dfc01501cd06ce380902283630b4c9ad41ab841624420d4c78b22c9068616d88b2832f0b8429d419186ca1f120bfc2d5123905a626b82d50efd059e8d88ba682c32f8c2d78bd682931e6c00240cd8b420c7c1b9406f80ce4022027c4e908f9011616c90e0806f11040914015809e0b7c00a82e70616013c00a8503008a00dc16f81d50c0e08042f080a10e9618cc21183cb034a151433780d10232246a01bc04f002a011417381d505be0064066896900de051401b8eb2819b013c02280150a0600643a2874b0c6622441358036808b1c1c00a83f10e0e013c11680150a0601141e5822d05ce0b7c3208658808b013c00a850300890296263851e808b13e400781d505be4b04320914d006e1b4c2f5802311de092457f84890aca10ec30584771fa1006601186df084d0056240804f05be006400a90f9008a273c37e940c808b013c00c804502ca06c2022c0150032122c3088a61215a3dd200cc019009a013c09a80150032205c3a580450a06184453289bd014a0d5c1aa834f00a229840ce843320b642b430b86b1015e4d3406686690c4a13340a489cf209e174c2af85608293198c18382df037e17fc4ca81c2819b0054027804514ca04d44de80a5019a212c4e740cd80321c4c42c81c9009e006409a8015137a0114532830705be0294817859522c223d44b4852e814b005440b819d086616b482d4045809e2e0400cc48100320294245904f002a273c2448a370baa06cc8f08044814b12242458019002a17549fe89ce80ef0e0c1e840338c3e0672017c40d13850066245804f003204d409682eb002a135c01980af05be43e4017848900ee416c20689b4805f20140174077942e297c95c8a5a8067122402782df003243e4019848b00e6013c00c82df06160bac0b040338916013c16f801921f2140c18582bd05d601cc21d84f70292220480f8f8322221ba42f2826f0b3900be4dc89af138626fa00cc489014a00cc0278503019a04d400c82df00ee014c017401985be0b9400c913f00a6063c9f190c90cb61804213893080331b4469d82870afe0b041218053031e129c00c40cd80a2029402782df0a060c1c2458073097601dc02988df1316) (ReplayFast.packedGroup 6 0x286c45c89e514c222bc42188470fea416c0f887930eda08e405780bb017a04140558375011a28dc3b3840d0b42095c32a83eb8bde17cc291412787d610fc5248a4f149628c430f840d024d10fe27592e71fd62104286840f0826330a1f5c4eb06ea2344057861702563fac3da8841111e14349368a4f082633f20ccc05b00ee04ec0cc42cb960e2c2c95c8abc83330b2c26b8015137a2a3c95a8b810f26066458542cb802a08fe58189bd0aae2a3a077c2dd14e5038638d85e280b701dc02d8ca901de038457b40ef80b60b2c03b8adf10fa324202dc48b00b5038616a84d50d51016e070887d09020b2c07080cd143e140c64b80ef037e10bc244805b19161d440a2c4011ec903be27583eb174a210c04880ee81c301dc06682cb047e10fa02dc0e10c5e439402d86710da6051211fcae527e2213c54782e1160e08fc58592b909ca2af414f924514f108fe5839211157a0a54475807d047e0384872805b0da614ba21fc07715950b2e165887d087e32a206ac5c701aa19ca261c1cf24bd10fe165887d05960334240843f09ee13ac6d3850910823fac7f3856f197510fe070878b0c5e02bc26188a91b4e416a1f5c8af19410b2e066807705962bda1ebc07915010b2e56582cb150213a458542cb8846038431790e500b61b4c0458670819b033403b82cb15ed033624580cc8717104c3b942398d2210fc35982390cfd033628380cd059721f465440cd8a0e0fac43e80cd196505de45482cb0bc50336281875702e213ac06b84d703e2416c2848033009202bc05d88470eda0e2c2448481196e01242758c8b019a041462c92111975033665085a1069e135c28488471036210c3c985030eae257464b87030b2a0c7c0668ba507ae05dc0d185d51f490e2e06b842506ea240c30b8c8b081a194c77185a10b4a3a0c079802512b20e2a2cac08f01fe047a1a7c407069d14ae2d0840d0ca9141e03b8af700ee2b2c58182d506061ffc3fa850d081a122456c426f95e217ec0bf4267951a213c571423589ee109493b417197ae058603b817102c208d426b8c19153a04ec0df8eeb08661ac48a58be2836b09bc0da4235953a2e0c09d916d13f105c61f5823517e2135c03b8a9d123e0b8406b817102c2306428393ad0d4248e40b28be316520a4c43c82670fed141e60284d709d6247c06b8509049b135c2758841049a210a0b0c4d700ee2a740b8848b181207c40868160846b05c424b8077153a0fac60284d701ae2fc448f84eb046a1fdc3fc824d9fd61e4c4e08fd502560934132430f81220c3a1e6d2470b2905c603b83cd153a05c409d8c15170230644fc84eb09ae4acc1af81bf170505c609d8a9d1822305427582dd13f2104c2868841108e21147f58fe70eda1dac9598b83037e49349038c1917c649146088c1505ba2ca42d1921d0bd608f42ca86b10dee1a3c12f81d902e20542133c4eb1fd642dc7ea812b059e22c40828266829b00ac0a6411385b602ac04081210056044a1f5c07720cd0f3603b8a9d10fa2fc2133c02b0ec108d65f88651170501de03b8235026a2fc20fdc4e725662e2a03bc077046a04d461941a1a5662e12063d2b3171d01de099813500ee0b8411a80c70342140c2838267079a125c17b88930eae4b8c0568d5d03f50f3617083cc84cf068413385030dda0b8417b81170eae224c056863b1ec61bfa133ccb70b6a16bc9c0878f0bfa4ff45a84077826a031c17b82350a06141c295807726ce0fac11e917b234a4c5c0aa8db30eae46740d386a304cd0fae0d0852b05ee140c449875707d64e4497180ad0c1a2234250c4950ed10fae17b88930eae4e4497180ad1eca18344468495087501de28180c7046a0684283852b05ee01dc11e917b234a4c5c6d9919d0eae069c49084a080ef0684295850105ee1c6c08b850311261d5c9c892e3015a183481381fb0f9612847ba8687015e0f941f58f4b0c2a098c26786f525e6138c03b8f6a8a5728ac3e580af0a56104c207849f190d14ae55a8ba48a0f253c06341ab87aa0cc40a841a1802a04d44a7848b11324e0443480af1de2135c0aa8b190c2a188428381ab0a563bc409a886902aa2c6444c81a0835706ac5c94507938a141c589462198aa06ac5a6461594522e8c2838cb08a57104c437450788262ad20b6c16d2411068650689c527be28a2063c133046a031c09a81a087331ae450e41a1834228b426b8a2908664ae435891a51419068665d81a1002a06fc29586b1234a0de20d0c4d70342141c8d241a189d2068427484d725664ae45d141a1a5662e4a063c135046a068465d8615002a039c06384e9073222f4513439989ae1b8c1cc8c548c2b28ac27484d70dc6184e9598ba0834308d465d82350342005407380c709ae0e6462c41a1846a28ac026848b01ce068427484d70d9210cc88e86b1234a2e4a0d0c4e9256a18fc0e792af19ee0682302c15527c917fe35a86bf143117b620492ae846b04cc11a45e1852a3072257c09f0c0e439c47843b58c560e440e183b501160cc49f643cd879a467a139cce30d72319a11ac23517ae08d413989f8862f1ad43c04273846a17841398317037e0b8408b84af05ee0bec281894f0eae02b431d8893002a1bfc723884d0ee2045409c8165165112be18b81bf1c8e21047f3892718310c5e26b8fdf170509ce11a85e1182908d611a8a09062e)) (q (ReplayFast.packedGroup 6 0x1422141c04d215e08b409d8aca845b155c02690af01ce139c0cf81dda56626f20cfc04d215e2a3a026c0ef092e21f4026418b8a722f02026c0ef009a04ec0cf8481031611040ee813b09ae0bb411e857f1082210c3ed87931976048c8d8807d192e10e41c980210d060a0c25f819501150776077804d0276135c24081dd0651076e6548cb7048231620c5c0ef0496062c0ed853108a2082c11643ad822a0eb4794453189ae13ac284884d0ee221e45e6829f1635076e27584d70a12013409d819f047a0bb4420937103ba14c20cfc4d7009a04ec0778557033e13ac28488430f2621047f584eb08a2092c16d812302420234040812b0252012407981030f2e1d6449d810d12a5062e026813b0aae03042cb882109d6135c284884d0ee2062a060c23d030e49f49298b19003603040ed8dc28b2f135ca23457f9e5232a20b6c16d09cb32a40868c58833f2e8c5c98241173d062e5e6864d173105b627587ac809b03bc24b90af0a0638ec26b855701ce3ca402684eb1082210c7f587930aae039c90391fb216a013427280ef033e16ec17382dd1fce3fac63c8733031605b22abc48101dd14e65e68241173113964b6804d23f61392298c5030e9e155c65d44e590823fac27580ef087e481c22f416d82da1a7498244c7957a2c2c88e8af688df0b4c2a78a4c885b1c2c65b437589162a22194cba3174e0d7c5cf424d909e2b820c1c407030508b632384d709d619444e087f70ff23fac3c98fd5025602ac02480f3011a020408180bf0f0e1e5a0efcd1716f20a549928c7e81df42bc1168a8f045a03bc26b89e5177a04ec5d281df17a2242c105824d2145077e11684d703be13ac28488411fd616bc5cc920709162f020efc22d01de077c4f2422d845a03bc85789bd02762b2c4278ae500e206ec585431389d61424421884103e2416c1a587ed0092131a116c4d709d61424421879301de082c0558a97011a08b452688b901f611ba116c4eb0a1221343b8813b045a1944650422d89d614244218793152e03ec09d80ab011a0b6c4208feb041608b43548cbb12ba1292116c4eb0a12210c3c991b1109a1dc4328813b0376325a114c7db23e9067e16e819e83bf04ec0ee40efa15e140c06b80ef062608b411484eb09ae142442080d70c8e077c19480e706ea08f421682ed26e22e9a216c23d05ce0fb69b88bd086eb13ac2cb85088653035c24580ee83bf08a4323822d09d6135c28488411fd6035c077850303be039c903908326762e4a116d16d0451077e11681de8453035c07790af0c960ca411f40ef81de13ac95984d7009a08a45e891fb06e908a61f680ef09ae13ac28488411fd63f9c21680e71de2013417382dd20b602bc320822924164af4160857e885b01342ab82dd240e10b45e891fb249a2e5a216c4eb0e8a10b421f40efa15e2a3c1f692b3047e13a40778b0a87db0fb4275864706310fb685783ed09d2077458544a5a8921d84894446f83e21d8482d445f8902039a18cd2b317490906086846f094a07c20efc2f50a061c2481a41dd92ea13920cfc7452849013632582e70a0642bc829804d06321c6c32582e70a0642bc82981df009a067c240849501ce175412085d127fa21dc30f860f092a140c13091f7059a07749a2845f20ca1a3421d87690f2a38c451b424189ce135c28488411fd618520cfd0af0c96140c1739053009a09040cf85390a6219044844531a48e4532120d43f0b9e3d9c29882412461067e85781df01ce135c273850910823fac30a850320a64ff40cf861f858224320cfc7a9033e098230aca79240e2d0a0efd0af0a0608f492982ed20a646f48689239233e50bc34085930002038c0ef432782360c9a026d0af0a06414c325804d2849067e9dc8007033d183e23087248bef17dc53045fd81a61f2a2facc6d223a34020b3c167193111562698e47087a11521d0c3a1144110fe50d843f255e2e622f9d0b70fed0aee31982ba872b104c2068a36812f139c03c81bb01cd01ee0ed80c1072a025c03d45398c7a1b6429c45ef872222d22f6c6b516890a8e27b83910545178e9d7884285933f347db84691e0905b6160816d059116d616d84d70241169678184691f6115be3c984d70add165e421879310823f9c26b92a1173244745e84241858209041f182268adf02ac4f2455785ba5092283c1d505c2183a272c503201907ae2708391018a030c04e81eb00350fee38d84fd07f510fe63e841314350fae585835f160d044e645840d1965016e02d81050225049e2cb83f8822704ec073410580b60414089813b024d0dd65e692b91731049e03b8171024e005426a86ab13ca135435584eb090246c446b8a4c83334ac48d84127827600545c08b0b09d22a3c2f689bc822705c408284d502261aac275805b02760054093884322662972093c79323622792089c05b020a05c403b813b002a2a3c2fa8b02820b016c09d810502e2066402d8b810226135c27b84eb055a1424420858b14c9041602d813b033204140b8811389ae0ab4521410582e2016c0cc81050902122c09384d7087e0e2c00a84eb20b614240f88033015e02ec05e8843108e1fd453188c113ce0dd43c9876d05b628e40558121022610342d0808d01f608e412b86550ece0faa082c171045a484424084d7020a29341c58cfa820b041421fc2ad14b9041600a84eb0716) (q (ReplayFast.packedGroup 6 0x33c171820f015218bc17b885b269e140408b84950902039c02283ff007a055491292db088e091c97186e721a60cf42c88a3b08c500f6317885b0e36002c0cf882b0db61b5451d83f31fa2007c262833708c615a401e404589ce135c01b80450a0a210c3c98941043505b6088820f026612840b6820f0266140c088849508761d5c7b2421b89ce135c285884d0ee2210c3c9822d0741083e09a811100ea140c8578077022e13841fd8495092e116c2c687571e963b6c1298f7483f7094c37b419fa722264c75d4075822201d4099845e80eb044403a819f03f6083c204840f092a2ea2107c13313ba09ac24a811083f7139c959813503f6135c03a820f23621e4c4218f28841f04cc08880371402125c10741fb89ae067c03a81fb08123f7c80c41fb826601d45228135109e28b20cfc135033e01d42738133006e086c0b68283051e07ec3ee867b17690a3e4f1867b13b10a0e26b83171719086e26b803713ce2ee45c8875b0a15067e09a84e7033d083e510867b1481067e95784d700ea04cc28588430f260e848d8821b148901d6088819f041e01d42078213892a2eb203ac13509ae139c0cf850b109a1dc44208fe7041e00dc0b6821305b20a0c03a867b063101d603a8ba285072e9c4b88bce84272e444938b8c841f17940cfc19f026a083c0b682130266135c16e867b14c1084e9af8076841f04d414141fb806e2e6c3ee8b84833f139c01b813502da0a3c107819f03f6084c309419fa15e067a107c4d7215e01dc1078cb51fbe2f2a107c4d70826152c285820f174d0a3e26b813305060b74147835f14b50b761af8a28851f135c27382d5123a0d7c85789f68507139c0998a811459084e451867b178d067e26b854b0dc62dfc0c0c41311d105b624b811082c30a4435c896082230584088813519410446857816102da04cc0cf82830222228c5de411190d202bc2328077024a135c4ef88ad149627bc14d8651039e0b3c4e087f7011a020407c87d9042e084c30b92d70a1e1ac4509828f03020442141d0af0266039c27380770343083c43d419f891642bc03b82d102c205b409980e709ce067c4ef84d70a9e4d3c5dd419f9146139c26b934f08de29220b0c19f026a05840d0822b091632da115cec10f26210c115422d8ca225c44f1422b893220e2107c2d120fd077614d92ea833f067c099803701ce139c72388430f263b04063419f826600dc5288e4710861e4c0cf8135068d067e0998a511c8e21343b888430f2600dc760865113a905b60b684d7026a42bc03b82d903ba067c27488bf25662e720cfc19f1945077609a816d0266293c0388a22833f3f7c5df416d826605840b684e911fe067c0b641a1a15e01da0cfc4e9026a00dc0d089fe82db04d465d4161a15e238c03b41219606101c57240f585a616ca077c1eb0183046422383fa812f04342f4403789ae00da026c843109a1e4c3b88651261100de0608097006e092c026805b00ee139c284884d0ee2194456540c18276092c026805b09ce025c01b807703b9025e077803789ae03d401b80c10496013404b805b09ce1194284884d0b5e1dc4328816c81eb092c01b80970276013402d84e703e204342d78b81087d00de060824b009a058402d80f5024209a42738509109a1dc432888430f26073c2208037011a32ec0a6c1f1020e416c05d820e824303d4060824b009a016c27381f10a12043442687710ca2316207ac04d01ea0b9411e824b02c2016c27382ad0a1221049b8813b14c903d6125804d02c2016c15681f1021a04ec50d40c1812e03042d780c101ea092c026805b09ce294c5d240f58496013402d8e4705ca08f41f688408183092c026805b03e204345cc40978182092c0268077012e135c02d8f29109a1dc43288acb0276092c0268077012e016c06084e703b90306125804d00ee2a3c04bc4d70496013402d84e70a1221343b888430f2605840f8810720b602f405d80970182114407a8651152e02ac4ae814c81eb092c22081210246242c0a6409789ae04ec125804d00b6139c28488450ed6210c3c98161055a0b740608465012e48e48a585a90d1e1ac42c9914713ca298437b8b81236202ac52e844500fa16844838a368183092c026805b00ee0304723884d0ee22a3c328822b1595030607a824b009a05840e780c109ae016c2818e4703e22104426810d0fb21dc4328813b18b2067c65d82f11e5a1c240be875723e64d0a0cfce47109a1dc432888411fce062e9268cb681eb092c02681610182016c232822b031608f407a83cb09ae21f419440f588ca135c0f8818b020e416c05e80bb09ce03d417882850d62067c5e6422b82760302107c71508661aec189419f89ce2a0472388470eda210c3c98841106202bc27388fb17422e7421e84fd08d60d0c0cf820f1735067e41884e7087a11ac26b84070b2a074c3af8767102208ac12b852306921a4418f845481eb135c54083288183092c026805b09ce01dc06081dd01df092c0268077151d0306125804d00b60584060823d01de067c723884d0ee2194451582dd01e9067e491932e81df135c15689e48183135c04bc96f03e2043450d404d81de125c02690af160e03bc11680970902030426b8283009a42bc57b83ad14f1025e0cf8283009a42bc2ab809700d22bd204bcabd09ae193414a8d810ffe1fd47948adf012e) (ReplayFast.packedGroup 6 0x142c0cf84e11086211c07e80f90ade206c3b6807d010205cc0d1817482e7031c275896b03d608ec53080371412297402c85d5139e05cc790417582ea0c749e08f9a82eb163c1b941738a06435c93181730d5e05d490180070a4a446c24083590ed210ec3ca40c780b21254063804d170207ac01e823f136a096c56d423f807a07ac4de840f137a0c54585423b892e0162063c1eb007a08fa02cc0c700b22ef2067c4eb09ae14244208feb019d016602c80c7043600dc5c7421b85b2093202cc059018f00f40638aef22da07ac52680c783d6091c10d823b04de099c063804d007a09d411585f70f422e041218d1a84eb08ac58340c7807a00dc55684eb018d09be0f5823b04ea00dc03a8a088437086c8b6803703d6086c1378a08843707ac01e803704362ab213ac5e501cd09be16b824c84d70d5c21b4247807a099c123916d15b1091e13384d3048d099e11d81eb007a00dc16d8267049a2822133c075136109362698101033d091e207831a847707ac2ef81eb006e139c72388430f264acc1e9421b85ae134c080819f047d085e723912f108507ae09d804c833f13ac2f1850882f71a2c625416d98f2468a088c407075244ca077c4e90efd0386273893c80e332841158cb6809b00f4038804d159602bc3ce40d3884a07aa046c4d7100901e60b88ec117d1013601e850302860b5403880af274200f40268a8e80b300f4547404d80b200f40bd80e109ae00f4427804d04ce08ac794821b15b90166038803d00b202345478439007a034c03c84e101dd034e01e823a811b00f411d808d01a5038624b807982224d8202cc2d500e200f401b80c900f22a2c53f8a7d060627043fb8101084a3f9c543805909c207ac0608a9080f3032416a80af007a01e40b683030ff21ffc3c987f51d822bbc07081999c8e2bda0b6c4d7007a00dc5548171039e19443fb87ff0fb21fd47948217154e185c4688355154501e626b803d006e19443fb87ff1fce1fd40c5816d090201e4284418b95522abc02c817082cf22ec44e4071807a140c038814280eb08ac530407180e2059c03a818b0f162e9427584d721261e4c8d88c968317059c01e8aca80eb00f40b3929f00ea066424084d70a1221047f38ca9031632ea0ccc49700e9060e2408ac482cf21f401e8f5d007a2b94038878b007a01d4046c48107ad01c6038819f09d602340b38ba11926135c0cc4167811a060a055d01b0b420e8c1b88469068a1a4c37b408d8736059c0cf807101ae02ac0468cb2815713ac26b850910861e4c01b88fb170a2dfc4c0862d0056416c0f880bb095102360cf84eb09ae1424421879300ea1384055807d011a1094465908d112a1832046c0d7033e023403a84eb09ae14244218793015601f424a88470eda138403888cb0bd6125c126408d89d6135c28480330119059e26b819f09d601c428488430f26059c1238ba12362324a123c167030701c45d28183192d08b62408c9082cf06ec26b819f09d61424421879310823fac105807101ae00dc1238167289244a404688fb06822e12046c8411fd65124421879309ae0b6c2da80ab011a08b2123c0d700ea01c40cf820b048e135c275850910861e4c4208feb006e30bc4ab8cb5130218b407e80f90949091e26b84eb0a12210c3c988410416035c01b826b048e2e12135c4e1108e1db4421879310823fac26b820b01ae0b6c2da80ab005601f448388cb0bd6125c1269449045b03cc116424d997214ac646424785b2260431680fd01f22e9c116cfeb0e2a052c252419f807a01c426b8ac7150601d40cf84e1045a2a540198acd09fa1094070913d158a185c7238843108e1e4c3b680ab00fa241c4658497157e17ac564840d097508b60dd803d1506135c94f850910861e4c055807d01ff1094078407180ea01c443e803d01fe093454540ff806e00f407f82d1045a2a1420384b6845b00f442786510ffe1fd4723821b89022b7a038c075045a01d401e80711502139c2408af280e301d401e823b05a241fc01e80711c8e1434206821b0e3614fc4b9423b806e2ab2116c4d708a213ac284884d0ee2210c3c981f120b619444118049006e23dc7eb8265005603cc081806b0291086e01e849515b505560aa80f0841f0a64634416d93820404575826f153101d601e803700ea135c0b6821b09d614244218793041d086e5508ac3008a08ac3c98ac91086122c7238ac4841f083c5ce8ec11709083e8d885b5191e0404613419f95062b040c18ac682db21f403a803d02f605b47238aef007a3b0411587930ff219441ba826682f700dc07fca7f109e2a9203ac07509ae00f456584eb0a12210c3c9814d006e30ca03ac87d00ea03fc3c5803d02da391c286817b045608ec1ba8a8c82f72bac574840d09122b420b6c843109a1e4c3b88ec10ca22a1a07fc87d007a00dc53f80ff0f162aa207fc48d1c8e0d545538489154501d601e803700ea135c94f85091082210c3c9852101fe05367608ca081ff3f9c7f584d701ae00dc5508c29170a24ac9369129289216d405582db0c2e03cc07f87611206073c6158275029901d603a887d01a5055692b85c702f5034e01e84d701a6428c42181118f263b0457740d395e23b043c987f90785033e01984a480eb00f426b82d50d5200dc0388aae808b3b04561403d826a00dc088813300ea05b43e580d300ee))))) (q (q (q (ReplayFast.packedGroup 6 0x26c099848915ed026e26b81331e52077456540498092327200ec13b003a026c06381d71865031e26b835f1975007600e800d00ce029e65d84d706be1224654409b90fa0072033c29b0e19007609d84d7003a04cc55683eb03ad00761158133003a1204577401d89ae0074566835f1589007616c84d701c22bda006c01d001a04ec43e8c8a803b00340998ad8801b003402692490276007465b887d003a00ba022c133155500be0998b06803b00340268503005e007412582e1019a391c421884d0f261dc43ab802b048221f41218c5880570134099809a803b00bc099801d10fa30cc26b84eb0a1221143b588470eda206c42187931082031c06b822b130218b4650802b01f232cc0898bf112ba416c0f8806b017a06143b384810f060114654401d803a14342068b02803b0074565404989023292022c09303a602aa017c4d702660114017824b03ae041472388430f26019c82d81f1015e1394024826480cf391c426877110861e4c04d804c805f01140178067186608ac0ed8481194100be0998acb009a091c0174045801a0bc438480448137135c56582d504ca16cc03e841714f10116099804d0136091c022409b89ae13ac28488430f26019c619800d05e2013426b8503130201f4217862f029e0764449866f0406157c0a8406789ae13ac28488430f26416c13280af009301f421780f0808b2b2c017c02f08022b92017c50d003b0774556400d827601340228133005e00742818755001a323466b8adb00920ec4386829518c101266698cd70baa49ac5af400d805e335400e802f008a135c00692b918bd0036026813315b2075402882ed0762411c7f4805b0fee06540c9800d23e230e44b88112808b04ec01784d7008a323416a830313821ffc3fa8f2903ae332c240897e808b00bc00e84e9008a2fd4644817f199d00be09d80490266007426b802f1972345c58482d5081a26ca017c01d00920134017813300ce10342868843109a1e4c3b8809b014e193465d40a789ae316c132811512e201f45a284171845026e00e802f009a04cc0248067081a1434426877110861e4c42085a10a061d5402883b10baa093470c82671ffe30d2033c4d7196a2c1482d84eb015e05a414f81de809304ec024405b89d2135c053404f89d2135c0b6404989d20134017820b003a135c06b8049009e10342858841108621347f587930ee2016c3d3904700ce42dc43c8fe7009a3fac3999047194e08942408877193e16b47608c3080cf512426b8c57128a0c4202dc4d702662ebc564404f809a04cc27484d719622c0416a8509108220048238c7a809313a4026802f0266007426b8049081a013c2828841109a3f9c3b8824d00b6411c92691af02f631c4358809b1de20894238809504d6006a02dc4d704b50126274804d0266135c95c850910822c0c8238c7c805f04ec01781331976135c16a86a9161500be00e84d700b604cc0248bef005e32c2024c4e905aa21f4024405b89d2135c02d817100662a04659405b89ae13a4284884d0ee225c4659817917e101265808ac9123a2a6a022c4e9003a135c06b81330a1221044218fe70f2601140f8905b249a075c024817110fa00cc61740499fce3fac38a84d705b22604316814b00d600ac07c8182808b13a4284884d0ee221047f3804512e2249c02d818a808b2b1c0198a94803b00740228cd919aa01340ea84b909d2317c3649204808b04ec00e8cd9003a04cc026824719aa135c1af81d715b230e46458cbf03ca135c1af82d509d21c5414d8971059e22c47f693930fee020c04780f9009244ec0a58492803b0134217804503aa18cc00e80c925220fdc8cb82b9110e0d5c07880f700cd011609d804d048e10bc09985030ea2011468d826f10fa0512137c4e904dd0116022842f0266135c1418b0b09d6416c28480af1976210c16a87930ad6048a141c4d706be075c619887d155901160268247085e04cc02285030ea22c1c1418145828a3252141c28305b2135c4d94283880233aa137ca811591011626b80d7008a09bc275850904ff416c13ac843015e1e4c2b5898084df2b34573895512e1011616c84d70e2a13a42848841108621347f58fe70f261dc44c0862d12e200ac07c8045225251241a5806b030711243b04045808a49340c1426789ae0994326807d19060efc625425b8f021ac455691bd05950936126897119750936026813309ae25c41269047159509364b8842c82ab0bb413f925702ca0552123c60720e6084a0adc09502b5090e11e88ec8477108c1da41b989b206e211ac46506f105ce57c817280b313fc02c4213887212ba060c4e10181026e04d8506820b119408241fb818a08d20f5c17117a5031e0f080c683af092c02d4095812a075a0dec4f7114905d63a1888882e70b040de4059822e2182026c04d00b2031c109404d83d6016422f823b009a031c72388411fce05d40b98b81179105d672388411fd600dc063803d04762a3c422876b10861e4c0f584d702ea2f342d089e5171e4cbc3168b83229a1ac40fd86fa847f0cc42604175818e08ec72388411fce05ce5e6924d17a1031e02c8495018e07ac0b984eb256628da0b9c23b02e6031c275896b09ae07ac02c804d14c205d45c08a6482eb0d7c22f4173818e13ac4b582db09ae07ac02c80370476297445c8a0914c21c0c1ca85a11486) (ReplayFast.packedGroup 6 0x1f464b8e55267501fe01984d7001a00540738033001a28ac1568acb1e52210c3c9850305b2048c038889d00fa325c24a84e10b1a07e43ab83ef228500ce00e8033215e00cc026801500330b7c841914d0c8201d42a2801902e623ba03cc1d505be407421384ca80eb075416f82eb0e3613f4462914d0c8203442a289150bae243429a8e2f0c12152202fc1bf0099016e1c881c3083e0d440d74033826a0074026801501ce139c5c0805b02e227e46088a9d0826135c019850b180a210442188471fd61e4c3b69207113a26045f18bff00fa48bc60a849517ee0e4427e85a109c21b0c32a86170bd62454482823f07a9016e026805f00ea135c046838b155a016c00e801501ce139c02f841309ae142c423879110861e4c42087e3011a0e2c55688d309fa0b7c0f08b0700f22bbc03f8123023e039407482a7054a03ec01280b3016e1d643dc8085157a1ae414b8a7902be05948e88f1d03664c52042c23d074a48c430b890480ff135c1c58aef087a139c209850b108e1db45838257108a1dac42088310fea234c042807f01262af435c8239200644b408781090ece20641a486c30b42186c32a85b10a9a148a049c23d079901e600e801501ce139c02f84131702135c28588470eda206c3c888430f2621043f1808d07162ab427e82df05d6026c152809315ca022407280af00f22af435c829714f2059491d91d110be2364344407985be0bac03c4093803a0054073805f08262e0426b838b011a2ab4273850b10861e4c423881b0eda026c152879110821f8c16f82eb0182024c03e80a10132039400d80af00f22af435c829714f204b40b2923b23a24e0c98a8139205e1eec8ec81a9040101e611e80788137203c0918ae500fa024e1c884e1120e2b642d086550bd60f54103831d02ca07fc53c408d882613f400e801501ce139c17584d70716142c4218847108a1e4c3b6876b113a26047608ae500fa2bbc1c884e1120e125c56c8b070d8605842d08617157a195439d8915120a17ac36d894b003d01d6026801d00be26f426b807514120234530805b8e82016a046c01d009a01d4504801501ce0b7c17582411436416c11e80af00f30a14140823d09fa0974a17816502a2413c2a081d880eb0e7c16c801d1172005407381e100ea29845268f291082210c423884520b607c40cf879310361db43b580bb017a041c07e898112c61d643c18093080e074c0558495146d017e00e8b81160625bc52e405b85d60ada024c39914c500be26b802e808b3f644c0403389ce1f9a017c7e7194100b611a8cb90d72316a00ec13b001b013400e80c901360134006801d00d24924022802f1976127c02681d509d6135c066850b00b621041768feb0916510a00ec00d093e0134006802d00920074022802f0066012427584d71942044c65d805f1866145c24585af09c900ce26b8bf1006632ca016c00d093e00b2033cfeb1fce250c894847b24d900b6022802f09d60034026801d005a019c23281d7197611f40668ca100be30ca033c02d008a0034026807900ce033203cc02f09d601144458feb02521394016801d008a00bc275800d194232ec02f85af1865019e23e8cba805b00342458045005e13ac01683ff11163faca2480a709c900b6017801d008a13ac26b80d70a16023483b8841108602bc7f58793289201e40338cb30c2e10bc0168236819b0d3c6498401190d029e7f58fe7128604ac936888708f1019e27584d70a16210c3c988411fce49bc0b8891717d618b44c0810701fa033a024c09f0c0e46dc033404590fa00be024804d005e0324022809b813e03fa022c09b003a0134006802f00d2492409984d7008a12b427485fb15ce2c1456d832b10861e4c40f82651d8206e403e9357155d0116017804d001a01a409980450bb901a606481d5085e4a443198154805f04cc5658133005e01a4540409b893e0032034c4e703ae2bbc4718aac80cf127c109402f809a00bc04f84270266241c454824700ce139c57b406795b22c0c20685dc809304cc565402f82662b2c099801d005e048457785dd09ce27040eb8101155901161028401080e2b52017c04d0266003423e8b0b15ca13a4017849f15b100be26b840106a5007624b800d89ae003400e802f08520324078813b00fa50d465b402f8276013400e9249008a00bc053800c805f00bc026801d00ce1c3414a829f184201bc5a14045805e013400e81d505da0ec40248045009e32ea022c0670e1a0a7c59b402f827600bc0998acb009a0074924809b009a00740998aad008a012617081d5032e00040758222808b01143268abc808b1fdc7f38b0b240a2af200ec13b003a32dc43e813b003a04cc564804500d2075a022c01d001a04cc56480451382040424a8aec805713a40d0401d8276135c01580e103ae3ca44218793009207c482d80af0482041402682e1001a10a400e850301e201f413280cd0eae090c27240cd8852033462c40e18056012427580c7950230ca015c13b001a012409984d7018e2a840eb8f29108621343c987710055031e099806903ae122455340498276031c00e800d085208ac026806701c203dc02480f9022a027c4838ca0822b08b464740f989d6135c203913304ea201207bc4d704fe3ca2070c429019a076c23f8ca0819b18bc27e814f120a076433785bd0981031e09d809b801a)) (q (ReplayFast.packedGroup 6 0x34688417b801a33920bcc00d144905ce0068a3c82e3003420d416d801a314a0b4c00d18ed059e0068a4682c3003466d415f801a326a0aac00d180505460068cf2829f003467a414d801a340a0a5c00d15f505160068caa82730034497412d801a2e22095c00d187904a60068a02824f00346164121801a310a08fc00d188d045600689e0822700345e24111801a2eca087c00d1785042e0068b3e821300345bb4107801a2daa082c00d139503f60068b7481f7003420c40f9801a105207bc00d14a903be0068a5681d700345f640e9801a302a070c00d15f9033e0068ccc819b003468a40cb801a344a063c00d14b102fe308872e817b1b643e740b7801a04f4656401f8e3a1c7c00f40b587b61752059c751009d02c60068c0c8157414436391e0814f0fa482e409b801a024c6564099801a32b2049c00d027a024c6228cf5012f0b443564093892e0034053800d0136025c09e80930266003404680b3001a0234055800d011a026414d8afd001a078443c8d810fee33947f592c7015e4c945bb87b1041d026604c80b081672bf413d8c7681630034055c56119e90266006829b15fa3034277800d05a6078443c8d8125ca1fe467280af023a13f41c884250f1601f40934093827a025c0998099001a3454006829b0d6a024a04cc00d03de311a04bc00d014e025c3228099027a4e7204bc097001a026a04bc00d0132025c09e8d0f178a3454055813315f902ae006829b05a209ec63b842f05e2224c317814f0d6219bc2cc82e8814f04f4688409b827a340a04cc00d027a311204bc00d027a0234688800d0cf6340a049c25515f902360068c44810b0ef48f7407f801a184429d4077801a07cc6558c2d053a2d2a038c00d1406289414d8a5480bf003439a404f801a1672026c00d1185012627984ce80831d5c007403d801a20b201bc00d008100ce0068852805717fc024401da19e4cba00ac4ef119d003e006803f1449003601590af001a007401b802b001e419a006c00d005601340ea803305ce013c00a87de806700342748015018d003600a800d1895005600e8077006600ac006804d00be00540ea8e4710823f9c01e807f05ce01c203fc05f1c8e21047f3803d223a21343b88c5912e2125c640403d80be391c4208fe71fd6013400a800d00fe320c903803c80ff017c723884d0ee2003465d84bd190500ce019802b05da013402f81d505be04d426b82d91c8e210c3c9898100fa109c2b281ad010a013c4de87dd15ca01fc03c40858056407417684ed001a140c532893f00f20edc378407f832a0fd203bc00d09ae01fc03b84e90a1221044218fe70f26017c76085f480ff135c03b84e90a12210c3c98ec105b200ac026808500fe03bc0ce82990c2e33bc5b64085805601340ea82ed009e04d4577407f89ae01dc274850910861e4c0a64077801a017c10b8d0080e331e401ec135098d00ce325802b80be01c404b808d006613fc08b807f010a00f4049802b006601dc3ee8be70cf6125c5fe409780be00cc0158077042e3012046c071010a01fc015808d03023042046c02b17e101fe015801d13f1017e00e805e80b346242f7833300b100ae038802b01ae01340df803300ee01fc04b839101ae01340df803309fe021403b81170132108c3038217194208ec990808c8133135c3718cb2812f0214274803300ee0684042803300ee1f7464b40938846181c11d85ef011b189c9f2805980a20162015c01d010a00cc03b802b145502160198077009a007404282d1046606fa042c071001a32ea038c135006700740268015037e01c401984e7001a02140cc88411fce131c1548a811595021626b800d07d501c6019804d037e0214038808d1dd62f8c26b864706be2fc41548c1480e3021402681bf00e200cc45b85711fd61ed4420888f1192024c775924d009a025c30384970bde335204bcceb18ca0aa43238c96812722dc7f58841119215c4026800d19da336430385ee810b00cc04284d7009a06fc1af8eeb0a06298450d82a9028501c60388c05043605c2038c96f149a0214019804d09ae13ac0df8071012e286c1548a81145501c61af8eeb09d6286404c8433140e1ac48a58a81145100ce0198b03013601c401984d70125026e00680331615024e3718a9c810b00345324033810a304402f807101260214019839b09ae104c38a817109d6142c3c0880520ee210442180b5016218647f5944908ce12c41c7879305b218b41a5896281270214046c00d183102164b7807193f2017c006861d019500ce0198071010a2ffc3ee8170810b05c4275800d1802059c6094071810a22dc7f588410ae201c49e28e4719bd01c62b8800d056633a2019c08514a213ac006803313f622844fa89ed036a1c5489984d5100a1e0483b88410d761af430c8feb2892042c0838467104e0e3405f87890ebe21442f88321011e0442019c00d14ca29744a68a42801b00348578092805f0b84193823d233e494c266400d803a003403b808c801b024c038934f005e135c019800d009a06fc27382d1210d00be019804d00e200340df84e7196628ac2098497005d0266299820c81270074046c03320cd021600a804c80e30134019800d002a039c038807f85a208ca038c03300fe2fc48578033001a005456581db00fe2fc407384d71e52210c3c98a2b0a060b640918071113a) (q (ReplayFast.packedGroup 6 0x5ec045867b11520532045c17f013223f40a784bd0ff21e4c2a8817b092a13842c680cc80d3017c0bf806902d101ee00d805f02fe05a406b813501c200f4046806991fa09ec0a784810299017e02f8135006e02340b4809900a712f43fc87931d82014a02fc0e102d200dc046848b029a426c029c497029d0086086814c8037060c077812500a6017c3a8801b02120014089809902d205fc04a809901ea1fec3b5829509f204a46c080b102f6008431880bd08721ac436986fb0116451200dc12502d2017c0bf805301de060c00d808d01320a5404f8182803702640b4817f052a006c0e581330b9216fc334915b0cc601a40a68ef100f61b04089407b9d7a023c243817a803705fc04c8165022605ac0b482950266038448c808f029a05ec77881fb0872027400d80c301e1017e0298125013203bc0b481830e7a033402f925701fe180c0b581130266038406a8eeb03120534778801b00f60c3c0bd40ff81de049407f405f8306014c39e812501de02640b4810905260aec05880cd02d2026416a813305fe03843fb84f107024732029c12501de060c02f8053013205a4185817f028a02560a6813300d1014e04c81690266038402980cd03ca05fc06a810905260254245814c81ab05a40f2817f043e495c2e3902f093e033c21787cd018d014e16a80b102d204a40848141015e014c08981cf0b121e843fb91b1222a05ec14a817f08720352029d23b23a2014c774414182d202c40948109000a13f4217862f035e4a8c44a82f282530b542bb87f70ff21f643c98005022646c4261883f02f5017e092809901de05a40c1808d00be04a40a0817f013f04cc118809901c207941d580cd029e001404f81131b0205ea0a2c339026603340f280e0828305341858099011a05a4058800502260a3494680cc8253049404c80ef08ca024a092c13b01dd0446044809102210206040875882470bd41f1859e823b0b44043811c823f14a434c411b8e0a19743a74119853a05fa08ac1150e9a1d1c68c4115819a1d140c1404989be0e4402441059d82053a075c03301cd0246043809102e5038e2bd916280c31c6c26283970a7a06f2019c133090a00f42408485091604cc09a80eb01c600cc030816711aa04a2030c48b090a04d4030804c81ef07ac760815480c303ac18087cb026a122c0998485001e1204857812508ca01849de862f035a184446f8f8b1efa3be476f8f351c6a15ec1a680f321f903ae09a848b0266121400784810ea201fa071c0e3026605e2071c037024e42bc07584fb01ae122c0a2800f0902057c47e8ec1075605b43d082ab045e1b743ec828a818f031c3ca84430281034e23b83772225034635c85ec8197417496a40c78f2a031c1b5835d1ce9031e73583651f25030609e8004817704f452e406b80d625da059cf6f03da3daa056c4df231101c605c8211265d000e09f8071027602b41f082c70232046c17383e5044e014c00d80030072033c6d78d2306c236aa056c0d10006038c011c2c7056a008c2f58201226d01c608c813b034a008c2f582c7056a001c00180e322fa080420f9190801f00f40078041811a0a6c0bf403385aa03dc0a880370d5a0482007c033001e01c40a180ad033a0102022c08909ba102c022400f80e21cac317800e806700cc03882f1112500ce0cf8033033e02cc060819e80e301c40cf80bb018300dc07b40bb813201c40cf80b3852a00dc0c54071817640b40bf807101320b54060829b060648a409587f71fce493407388a901650306065829b023d02ee01b809901ee0a7c08280c702864d040c280bb074e045205dc7150ca21fdc3fc87d9275606c204fc0c101a61e2a04ac2d5267a0382047c4dd01220b3c04c406f8aba158c33a406185ee216a002c1b9026604ec00280610b5e122c05b80e1101a0534903816880c3023c0378061037e001492481b905c2027c04a817b02fe05a40a684dd052a3bc4167807d082e097437e816f02b61a1400d408f80c206fc0029249037204ec11782b911261ac40bf80b102d2193414a87f70fc6485c13c85a7021101be0308133037e01a6070817f0ace05a2030c00503720b8409d823d285e0bc444986db0daa069c2978756800b04ec05b80050266027c16a819701c205ec066817f09ba07940b483030fee1fe47f58fe7208e1e4c89480b10246225c05d808f089100160df81b90266027c06b82d501c205ec06684f1000a060c48e80b100c201bc0a98109052605a2002c09f02f604cc07081970372035c03486030162001408441bf827602da0dcc13b036702dc0d9808d05b206d6356814e836704ec240809282ef12040a740c587b2133a04fc0c5013e04ec04d848b048e1d5c0bb804e81ff122c04d40c5813e122409d8093016d027e04f84250722025407f80c50366025404f80ff036a125406282e1065a21fc00d849f089a4caa0dac09f05c206d40dc803b26d506e609d8095013e03fc06280c905c2109c43f801b04ba04cc8f0907325b6030417c81f4836b025404f80ff084a03141c881b3879e12d451a932b003506be21785aa83530dac0d4400d801a202a076c00d01d906b600681d08353003420e41a1801a403a01fc00d007d01b6006806c833f003460f419d801a20a20ccc00d2051065e00689908317003450a4185801a27ca0c1c00d1a1d0606006898e82ff) (ReplayFast.packedGroup 6 0x1de03b80f18a363c7a03bc0a500f63c440888f1f0e2201ec7888489092a3b9c78680db00ee04ec07384691e3a462c0d68f1a81b700f409d8756814b01ec788811107063c3c32285c9014a3ae406d91c11026207407c839d1e2e198c78f40db8af2160478c8fdb1e1102963228111008e037406d81551e2e209432b90911e3215e40a2407b86fa01ec72080f102be3c4c08d80a51e1e157485c8483091e1714003833e82bf146403d40f186fa02940af85d4814b01ec1be80a481b3146478940a583821214443407b814a3ae406c8f1302be3b9c1be8e4101e2046c06e839b1e1e449c85c8ed70c8a068c03d40a581b23c4c0af8ee706fa244c6c28055014a390408d8f0f224e157485c845d078e3b5c32281a320e23a5c1cd80df00f503c60578f131c82046c06e8f0f01de471c01c80f081b3057c06c86691e3d03662c381611e2e0f8475c837d0baa059c21280ef0722244c6c28e4101b23a5c1e0905d110e07020b3c43b000a01b20b0cbb102bf1c4478f415b9d0a3ef40888fb280c70d6c031415586b605c20a9c35b064505461ad8324828b0d6c1a440f986b603e200ac36d0029017602e80148283101400a41298822005208dc36b002904661b48014822b0d9c00a411186ca0052086c3630029041e1b0801481ff0d7400a40fb86de005207ac5a100290166270805880b713f402d40eb891624d2055c3830155038e395811a811f2e0404740db805206a2049c2fb0125012e02580e281ab02dc51540cf85a607a2063c4f10895030e3e48174803f007c29640bfa3c201d205ec03f01dd02ee21a843101dd02ae2489070814f0a6c4fe403b8176060a000c001007645841bb80aa814b161c053835880f33aa403c8b231d2502862018014813f0014077407b81f61de48d6407981ba036c716406f80de0cfa03ac387018e0052030c30706120b32017c037011a04240ac80030225005601780151915015e16d80872542496c25185f90fa500be09f80ce802b033c09e802f05aa033c24280e700ea2b6400a8a36805f2fdc0308a3700c201ec067802f00ae01e41698641222e3f7c05784a31fe101ee65f9229146d01e68578ad880af2eb403a8ad9019e00bc02b80d700f2039c3eb87f70ff23fac3c992c70aa202bc42e8cbe80f31f5c067807900a21fe43c9855109ea02f40ea8cbf09be19048a691170da60bbc15140798fae1fe43c9848104b100be0178cd880af00bc0678057027a28e202bca3724922eb2017c0cf00c201e466a802f200e0c0c3fb8fe7249a015a03cc061146e00bc5d69387019e44142478cc4805f01ec04f8c3901422b6427882d5119e2fdc03c8cd503ca00ba03cc07919a2027c0508ad909e20b544678bf700f630e403080cf02a6317c77580e70d8a0cba050c0a5022e01e46688051019e137c30382d506061fdc3fc8fe70f2620f4024807d0142099425184db0e52331430b84470c0901ee03d807515b101ee04f82d109e2233c5fb81d500f6317c1768c79127101ee0678475093a335203cc07900c242bc16a83030fee3f9c03d407995b20b5418187f700f2029604f9229197d027e0308a36812f4934075407b97ee4efc0754079914e033a03ac137019d018609e80ce805f317c1768051267200ba02bc48501cd011633781828033042408c808c8007006406680970006006409a813b01c205a400d86450e9e3bac2ef4019817e000e09a8003013e04ec04b80570e821d1400c80610a1e039c07781830346038404680b102fe02e414e85610b4601140a78f4102f617541c884fd083e4ca2030c019000604ec077809700ae1d140c18741026a068c04f82df0e56038404680b102fe02e414e85a31d7e3d047ed918f0412218a00cc13b00ae04d4320850f0031015e066809f00ae04ec077813501c202340ea82e518f21e847f48193032a01847608079029e028496d81a50f09015e09a80e1012e015c3228115012e1d2c04f813b01de01d40584057827603bc0c180cd278a02c2001c003021201ec02b80b080f7033404b813b01de04d403d874b03064f14070407b819a04d404f813b01de038403ac0b9269623843d7808d0f263b040bf86b500e9015e0ea807b1b8649f40c38057034901ee066813501c2075404b813b060e027c63c808d02d21e847758ec100eb05dc073406183aa05ec07080cd011a31e43d0889c8007027c09d82df05d604d403d81d5118a01d400c914d00060fc436988ef04922bfc240856509c60184052407b826a025c3a281830e82027c09d80ef0186038405880b9008a0354973932f0956039c240807b035a115a06ac0970e8a060c061813b01de04d407080b1017201140bd874102fe02fc17587af0f661e4c3c8876d1d82053c27084fd072212540678411267e1a7c07286170bd601f439d8915035501ee05f8135012e1d0404f813b01de0b7c240869700f618440838155035a05840c6818f017218049f18ec88187027c04640bf826a025c3a0809f027602fc0738169011a038413d817e817f05a4046817f11fa05da04fc13b0079025e092803f0c8a0b7c87c801a812b191400d408f8e820682045c08b1892233404b8cfe811704fc0d6407b8dae091424080be80d30b6416a812680bf035c088401b8036035c0c1807b00be00f4046405f80be02640bf816911fa053c03480e1022e12f43fc87930aa2)))) (q (q (ReplayFast.packedGroup 6 0x12e2158b81001f10bc8b4400d801a04d400e400d826a033404c8133001a003c43c87f71fce04cc006809702fd003624b800d026a04cc00e87530179003604880d7026a191400d803d01de053c26d804b024e3f7c006812c809700f40348ec10f261fe4181809880772e043228035803a006a018c1290282339a013c0310b7e009c01d85c30ab615742af80350aba02d201ac1a307c20f7c02588871ea60f6402880251b9601f472d80350f820a242898ef5007e4b42025c1a31ea63ccc042804b1ee502163e3904d00fb00944338f74809715ec02591bf1d6900ee0138f4a8063009c01d8f64804f146c062813b018a009c2af855d0ab2156c2df85c30b8210ec03e803109920b0c15a825f011a0f240d68dd71ace093c6c5407d88760f042708003015e3db40f38112806316fc2e18027087603041fd85c10a4a00c48a68085030e0f6a018c5bf0b86009c21d855d0ab23e6c06080c5000642f41c884fd00621cac83483fd026a4ffa018c0ef0b7e15640608027018a170c21d855d1f3601f4175818309fa00ec2cc873b0c2e0f9432988710ede00c4058917b01ca02e407040318b7e170c013843b0aba15647cd80c109fa0314175855f000642f401840c58b7e17043ab403190be0702013c5bf0b821d5c2af803b1e2615742ad81a3004e3e147bb8ef700623b72013c55f0076157401382fb1e26170c2ad85430346031473f80591e0203241278ee08193058c3df87e9238a0a8479c8271110e11dc7e240c58abe00ec7898251287e0232060c5bf0b8227c2052c0a51f4102be06d81ac8063114c018403b815e16fc2e180c119ce050401d40c18ab215741ff85bf015e02b40c140af8b86028409483ff0aba156405780ef015a290a057c13b0b86028409483ff0aba156405780ef01aa05ec1e880c1231201f408984d1121d02be2e180a102520ffc09e8a430aba1564056409b9f423a0c00a8fc08127026c049811b0232398204dcf771cbe00547bf40939cba03ec7bc406b9dfe046c77e406780ce03fc0888e7080cf39ec08d8f9880b301647d68e7f020e3e7202dce8b1f72041c7d340279e26009c01a8e6880b301647ca81111cd9016608d806a809b0074026800d05aa044c07080cd09e2016427b805b01622474328884f03061fdc2c5817a80b7016401e82d505da0324427830302f61fdc4818feb1fce31e410e873280b30b54114814d09e200f416a80b1123a19440e7884f03061fdc3fc817b085e3f9c3ea858b249a12cc0bf80cf02ae019a006c05b001a0136099803c801b0b5400e808d009a04cc077917b001a108c30380590369016e04f801d01c20b5418187f726b203347f5934b016101360bd9229013d007604c801d000a03ac049804d0376109408980b1072208f427e82f10ca2073c3fb87d9286e02bc1fc86170429013600e809901360bc4002804d0c8a1be4089884f033101363ab80be803b026404d80ef001e007418287f90f2615440bd401d81360264077803d001e036424080e701a6007424a84fd05e201340c1812901ea0c143fe87fb0eda1dac329938b0189013627e82f110b618bc158830d2545007616a812101d2007417e814b0ff2045c3c9811d0aa2043c0bd805b09c2163402640d98136003c01e8099011a15b40a740d38bfa050a04dc099013600f496586cd02861f2c96b8287015e185c0be82d506061fdc3fc87d90f26086424b80f68137122c2d7809a81a30b54070851f0299031607a86fa817f149c0368f6e812304cc0774083812202a404140b59ea63d640838e5a814b3a0c0838fb0810b11cc97140838e963a9a040c1590049018603081c880f739bc07f8e7880ef3e7c7d781071d0101ae73b80ff1cfd018e0c392c5016a16142c1872c80c3072c023c887017d01160688b410d7e2dea021c6b90d6a320a014c5850d02452475786e6804b00a478a802500860dec1bf8e411e223c3c02380450dd615d42db404381e2010a022ce410052239c78a4043804a00a4244849f092a39047898f151e1a072c0db80fd0de61bd478f8f1d1e36460440191a1008900960148f15004a3c4c07d8e40804b14640148f15004a3c4408a8e40804b36140218f0f004a0ebc1dc891320ba221c01481c5105e3c2478a8ed71dce3c34876826d1e36042c88c80d3050d010e0148f15002a3902012ce411dce00a478a8115002a03ec0218f111e1e3c4c0f18ed71e360094079854700c20cec0428629090a122c23b8e971e2e3c741ef83e10ae61bbc33c8f191d7206042ec806a80c3244c6c2845d08b20f7406240299c8200a4789807b1e220e140838f0f23b6018c1dd82031dae3b9c0798061004a3a5c023807701021c3c041803d277210e496740838e1e1842040cf0d1dae3c6c1318253011901de786845108c23c6c13182530272040c09680810f2d018e03d8f1100523c4c1c281071e1e3b5c77380f31e1a018401291db1d2e011c83881e308a2117422c8ab71e36094c09c812b0206020c0a4406181b200a678f851b00f63c4408880770b9616e405283831e1e00a4023818300c6037420580371d7201840a28811100e05440a9855308a2184478d40619e3e244c6c2857d0af2160478e8f191e121cac11091a70eaa190c13e85e700c1018e78f807b1e22044403b81a307063c3c014804700c606443ba8f192122038c78e857d0289) (ReplayFast.packedGroup 6 0x7446c90bd0c0e001c0258011000a00bc01580290116098c8f08066805700bc88c8611277201d436090f4805301640fb802a803b011c0258011000a00bc00e802922624784435866b04c641b4045802b82b600ac08a810d1cfd00ae73b80fb1f5900a60178075002a024c44383590b2200941438334803b011c02580050336007200fc11f00ba4b8a008c011008e010401e8005003600fc025803100f600a400f88830c722364015805d0df20ae4157826100b6018401c8f851cc6046c7bd402b807e0014023804b0036004401888870052007c2c388830082236431c803d01ce00b4143802b009a3f3a015c6ed0086098ca1f85d302ca38c452189e500561cda021c6ed215a23340218079128e0504031402d808e0104008803f0096006c0028031003e220c46c86390052039c376867710aa48e4016805b826242b2016c59900c21e94532401f802200fc023804b003600140188887008200f401980270dda016c0168591023e19dc37088750a6e007c1f3867280b718bc3394029802200fc023804b00360014018807b007a0104376802900b6439402e87c280b7011c376812f005b00fc03d8047110e039c3768287004a00b435a8273245200aa014c031110e039c37688830c7223640149149050e01347e48fa902363a3a026c6ed0d6a09cc01581410f1900a6872862f005100c60339071009900460198027000a00ec00d8047008200fc02580310022013c0298067001207dc026401181ce1bb403293b906b20044003911900b6028c303800280cb01948a180030c0e42f41ac88830b22176a032c051110e1bb400588750dca010c71340398dda019414a80a68063012c01f804100ad002e0188039078a48dc03e800b000e032a042c0190135020e08d81191d11020616282bf028d00860108fbf1d0e04447da407d87664e12036c2bd261d01ae002804c802b01b4035801501f63bea004c63300110136040807d009a044474440819f823ec408a8e8280ff0b2401085a5009b043403e4035806200d48c44039809a012401c833f0a5214942cd844e80f7012c023833a8043008473c80fb1f5d01de03b807b023604447cb407d9f6e03ec73d4073808e00bc37040718b06003a016c6e5005a0092036ce3d1c72046471f406385361782000c1c90002072a030cea31ec2037c72b4003815a000a02fc0ab00050126024800280bb256c001405b92be000a02bc0c30005014e2aa8002809f1cc4001404d97ba000a025c4910005011e2428002808304f4001403f8936000a01ec13f000500ee09b8002806f10ac00140358842000a019c515000500c626f8002805f127400140278a22000a012c025004e3a0408c8e86804f005408d8fbe804b3e8c73780fb1f3d008608681151d0100764418066803714640014019806200ec521400da092000a002c51b0007000c077813b001a00cc0bf802f00061d5c0028183017e3dac2d180f50212125405d804f1e9602cc8fc86f512f61a947ba400d800a00bc0108035001a122c019801d0392072c00d8018803b00140848f4b1ed606dc72d400f8baa009c2e6400d805e00743a94005800a00d400e800e800b000c0778005001a00bc01a80210eae02fc0178757004a1472006c035001a00da010c035091600f4006c00d01c200840b4403d891600de006800301de034405b402f80060494017403580060492017c02f013100ce001809e805f00bc17d8645006a0332017c2fb0e42003a012c00301de10940fd84891e96067c778809d11f201cc7b28e5b02223d6200dc00301de10a421288870a4e01b4828805a8033125c24f8046801f000c07781b3009a000c07780b7019a0034070801b02d219143a98005022619442f98f4a801b0244001c0d7006600340178b81000600dc01e8113011a0064084800f02b20092019c02f007e00cc2e3848b093e125c0304033809600cc020404b81ae039c006802f1702033401e8041250202c405c941302fd010604a802e807f00bc007803c804b4054012403d805e191400d82690081000e001800d805e1914825800d003500be029800301ae00bc054805f0a4e01b474f402f80a6000c01f805d0496035c09a805709fa038403e803d0902039c13d804b02d202c4320914d120a1b6c03187b1005e0092031c187024607242e18062807b01f401f805d0496035c0d686111e8e0a440b4814f0ac200f40734057807e03b2019c4890065012e27780530006060c06b80b9265e1ebc3c98113009601c402b8649109101f60bf803f80a600fc02e808f0306000c16c807d026a0c1c06680e1278a02c403f81691dd650540a687a10902041203fc11304961f6c94087a102123b0404087b1029d01f6029800300da149c06b805f278d014e029809880bb00dc0464053806e023417d80d7028600340b4803f05f6014c3ab404181c200340b4403d89121214019403b814200c452e4033807600f4240848b035a184401d80ef00660bec23282691e8e395c779805d1db224043cf87eb054204040a7403b827600ce24584810066050c01d813b008201360268098808301fc020809880771d5c01d875080d31754013888480cf019c052404b810e03ba007c42f009610ac211800f003303bc00180370c8a006c172808d02f6065c0668113011202a444e815d01063a6c3d080b1018e0062007c42b001d)) (q (ReplayFast.packedGroup 4 0xcc004800b0036012c007859106b2001c4438041004e48dc00688750092133c8ff83e7002e01ca006d2e32722182c306800d009207f4011400b807e006c000802f001201a40354009803600fc000802f00a2012c0238011001601c4004801300ed002e00d8027004a008419d800b1c2a382c07d8d348023011c02080e7004e001401f80510096004400f8015003a0cea00ac001008e012c01f8051000a009c020801b01ce004400f809b110e0a1c0178019003a0054049802b00521bcc0418fa4803b221c01791e1001601b400e402b910e09c413b80931b26002a014ca19025231ea00fc011008e0104073801b000a00fc03f40118036001401f8001005e01c400480108027014c02f400fa14a004c93240098b0e003a000c03f006e0104002803b0096000400f806700de129c004804e803f0004339801180a6017c033400180520154000804700960044009804100760014013803301ce38c44438343005e292c4dd843d09b613bc2368a19050e21d43588081003e499423581a7099e20cc53183890e2a1fba014c005008e220c8368672803b071c417828700890006023802f00960044020803d0076039c00e800711b242f43038029110e00ac01a81f7067e0004417801f00ae29dc5a78b7b050e01140e6402b8c0e478401a40298082) (q (ReplayFast.packedGroup 1 0x3400792e3067e000c042400f800200bc023803f00a20014004800b0036012c007888700d2010443a804900f60212006c001005e011c01f8051000a) (ReplayFast.packedGroup 0 0x3f000200bc0258047000a010400d800900d2002c2c88359000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34240 : (runProg 6 (evenMask 217) (s34240,get4 s34240 0) p34240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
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
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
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
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h62 h64 h76 h80 h88 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3619,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1143 u88 88),Z4829,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2041,Z5558,Z2041,Z2041⟩,⟨Z2770,(R Z6600 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R u14 Z255 14),Z3868,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R (R Z1407 u75 75) u92 92),Z5210,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R (R Z5705 u62 62) u126 126),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u113 Z2921 113),(R Z6861 u68 68),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4334,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z5307,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u109 Z2424 109),(R (R Z5852 u62 62) u126 126),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3080,(R Z7374 u75 75),Z3080,Z3080⟩⟩,⟨⟨Z953,(R (R Z4668 u62 62) u126 126),Z953,Z953⟩,⟨Z1856,Z5426,Z1856,Z1856⟩,⟨(R u49 Z2591 49),Z6350,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3363,(R Z7707 u92 92),Z3363,Z3363⟩⟩⟩,⟨⟨⟨Z35,Z3672,Z35,Z35⟩,⟨Z1193,Z4850,Z1193,Z1193⟩,⟨(R u103 Z2058 103),(R (R Z5596 u62 62) u126 126),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2802,Z6696,Z2802,Z2802⟩⟩,⟨⟨Z292,Z3993,Z292,Z292⟩,⟨(R Z1434 u12 12),Z5236,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 Z2289 108),(R (R Z5736 u62 62) u126 126),(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z2988,(R (R Z6978 u24 24) u88 88),Z2988,Z2988⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R Z4414 u62 62) u126 126),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1731,Z5330,Z1731,Z1731⟩,⟨(R u49 Z2495 49),(R Z5980 u68 68),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3211,(R Z7516 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z988,(R (R Z4723 u62 62) u126 126),Z988,Z988⟩,⟨Z1940,Z5460,Z1940,Z1940⟩,⟨Z2645,Z6444,Z2645,Z2645⟩,⟨Z3451,(R Z7747 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1287 93),Z4873,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2107,(R (R Z5641 u62 62) u126 126),Z2107,Z2107⟩,⟨(R u103 Z2833 103),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z329,Z4045,Z329,Z329⟩,⟨(R u93 Z1493 93),Z5259,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z5760,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3023,(R (R Z7109 u24 24) u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u80 Z823 80),Z4492,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1763,Z5360,Z1763,Z1763⟩,⟨(R u113 Z2521 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3297,(R (R (R Z7637 u24 24) u88 88) u92 92),Z3297,Z3297⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4784,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1965,(R (R Z5497 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2669,(R (R Z6480 u24 24) u88 88),Z2669,Z2669⟩,⟨Z3495,(R Z7807 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3810,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1356 u74 74) u92 92),(R (R Z4901 u62 62) u126 126),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2176 108),Z5671,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2874,(R (R Z6833 u68 68) u92 92),Z2874,Z2874⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4274,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1531 93),Z5281,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2360 109),(R (R Z5805 u62 62) u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3046,(R Z7269 u74 74),Z3046,Z3046⟩⟩,⟨⟨Z906,(R (R Z4547 u62 62) u126 126),Z906,Z906⟩,⟨Z1822,Z5383,Z1822,Z1822⟩,⟨(R u113 Z2553 113),(R (R Z6192 u74 74) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3321,(R (R Z7664 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z1095,Z4808,Z1095,Z1095⟩,⟨(R u103 Z2010 103),Z5529,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2713 113),Z6536,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1147 u88 88),(R (R Z4836 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2045,(R (R Z5575 u62 62) u126 126),Z2045,Z2045⟩,⟨Z2779,Z6620,Z2779,Z2779⟩⟩,⟨⟨(R u14 Z262 14),Z3882,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R (R Z1411 u75 75) u92 92),Z5216,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5714,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨(R u113 Z2934 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z528,Z4352,Z528,Z528⟩,⟨(R u80 Z1648 80),Z5311,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5860 u62 62) u126 126),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3086 108),(R (R Z7489 u24 24) u88 88),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z968,(R (R Z4687 u62 62) u126 126),Z968,Z968⟩,⟨Z1871,Z5438,Z1871,Z1871⟩,⟨(R u113 Z2605 113),(R Z6360 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3384,(R (R Z7722 u64 64) u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1197 u88 88),Z4856,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2063 103),Z5601,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2817,(R Z6712 u64 64),Z2817,Z2817⟩⟩,⟨⟨(R Z297 u78 78),Z4015,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u29 Z1472 29),Z5243,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2300 45),(R (R Z5741 u62 62) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u126 126),(R Z6984 u92 92),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4422,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨Z1749,(R (R Z5338 u62 62) u126 126),Z1749,Z1749⟩,⟨(R u113 Z2508 113),(R Z5992 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3235 u31 31) u64 64),(R (R Z7568 u24 24) u88 88),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨Z993,(R (R Z4731 u62 62) u126 126),Z993,Z993⟩,⟨Z1947,Z5464,Z1947,Z1947⟩,⟨Z2651,(R (R (R Z6452 u24 24) u88 88) u92 92),Z2651,Z2651⟩,⟨Z3456,(R Z7768 u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1304,Z4885,Z1304,Z1304⟩,⟨(R u109 Z2121 109),(R (R Z5650 u62 62) u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2843,(R (R Z6817 u64 64) u68 68),Z2843,Z2843⟩⟩,⟨⟨(R u103 Z336 103),Z4216,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u93 Z1497 93),Z5265,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2324 109),(R (R Z5777 u62 62) u126 126),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3030,(R (R Z7115 u24 24) u88 88),Z3030,Z3030⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4506 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1788 u39 39),Z5367,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2525 49),Z6070,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3307,(R (R (R Z7641 u24 24) u88 88) u92 92),Z3307,Z3307⟩⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z4790,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1969,(R (R Z5504 u62 62) u126 126),Z1969,Z1969⟩,⟨Z2673,(R (R Z6488 u24 24) u88 88),Z2673,Z2673⟩,⟨Z3501,(R Z7817 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3823,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1360,Z5194,Z1360,Z1360⟩,⟨Z2209,Z5688,Z2209,Z2209⟩,⟨Z2883,(R Z6840 u68 68),Z2883,Z2883⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4288,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1582 93),Z5292,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2385 45),Z5813,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3050,(R (R (R Z7320 u24 24) u75 75) u88 88),Z3050,Z3050⟩⟩,⟨⟨Z922,Z4576,Z922,Z922⟩,⟨Z1830,(R (R Z5388 u62 62) u126 126),Z1830,Z1830⟩,⟨(R u113 Z2557 113),(R Z6224 u74 74),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3328,(R (R Z7676 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R Z1116 u24 24),Z4814,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u103 Z2016 103),Z5535,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2731,Z6548,Z2731,Z2731⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1167,Z4840,Z1167,Z1167⟩,⟨Z2049,(R (R Z5582 u62 62) u126 126),Z2049,Z2049⟩,⟨(R Z2784 u126 126),Z6656,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u14 Z267 14),Z3886,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1417,Z5221,Z1417,Z1417⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5719,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2949,(R (R Z6889 u24 24) u88 88),Z2949,Z2949⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4364 u62 62) u126 126),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5315,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R (R Z5866 u62 62) u126 126),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u108 Z3095 108),(R (R Z7503 u24 24) u88 88),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z972,(R (R Z4701 u62 62) u126 126),Z972,Z972⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5442,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2615 113),(R (R Z6404 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3395,Z7733,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1255 29),Z4861,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2067,Z5605,Z2067,Z2067⟩,⟨Z2822,(R (R (R Z6736 u24 24) u68 68) u88 88),Z2822,Z2822⟩⟩,⟨⟨Z302,Z4028,Z302,Z302⟩,⟨(R u93 Z1485 93),Z5247,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5747,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2999,(R Z7036 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z776 u75 75),Z4456,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1755,Z5343,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R Z6016 u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3245,(R (R Z7576 u24 24) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z1003,Z4771,Z1003,Z1003⟩,⟨Z1954,Z5474,Z1954,Z1954⟩,⟨Z2659,(R (R Z6460 u24 24) u88 88),Z2659,Z2659⟩,⟨Z3463,(R Z7775 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1322,(R (R Z4892 u62 62) u126 126),Z1322,Z1322⟩,⟨Z2136,Z5656,Z2136,Z2136⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R (R Z6821 u24 24) u68 68) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),Z4243,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1501 29),Z5270,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2329,(R (R Z5784 u62 62) u126 126),Z2329,Z2329⟩,⟨Z3035,(R (R Z7127 u64 64) u92 92),Z3035,Z3035⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4516,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u103 Z1797 103),(R (R Z5371 u62 62) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u49 Z2529 49),Z6092,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3313 u126 126),(R (R Z7646 u24 24) u88 88),(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u29 Z1056 29),Z4798,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1973,(R (R Z5508 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2677,(R Z6500 u92 92),Z2677,Z2677⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3831,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1370,Z5199,Z1370,Z1370⟩,⟨(R u108 Z2217 108),(R (R Z5696 u62 62) u126 126),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z2890 u88 88),(R (R Z6847 u64 64) u68 68),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z4312,(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1592 93),Z5297,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2398 45),(R (R Z5841 u62 62) u126 126),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3056,(R (R (R Z7335 u24 24) u75 75) u88 88),Z3056,Z3056⟩⟩,⟨⟨Z927,Z4604,Z927,Z927⟩,⟨(R Z1839 u44 44),(R (R Z5406 u62 62) u126 126),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u49 Z2576 49),(R (R (R Z6248 u24 24) u75 75) u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3339,(R (R Z7683 u24 24) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z1121 u24 24),Z4820,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u103 Z2023 103),(R (R Z5540 u62 62) u126 126),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2746,(R Z6566 u64 64),Z2746,Z2746⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3651,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4846,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R Z2054 u39 39),(R (R Z5586 u62 62) u126 126),(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2789,(R Z6670 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z283,Z3987,Z283,Z283⟩,⟨Z1424,Z5228,Z1424,Z1424⟩,⟨(R u108 Z2285 108),Z5724,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2975,(R (R Z6959 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4400,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5322,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R (R Z5871 u62 62) u126 126),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7508 u24 24) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z983,(R (R Z4715 u62 62) u126 126),Z983,Z983⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5452 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2628,Z6416,Z2628,Z2628⟩,⟨Z3413,(R Z7740 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1267 29),Z4867,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2072,(R (R Z5615 u62 62) u126 126),Z2072,Z2072⟩,⟨(R u103 Z2829 103),(R (R Z6769 u68 68) u75 75),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z308,(R (R Z4041 u62 62) u126 126),Z308,Z308⟩,⟨(R u93 Z1489 93),Z5253,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2316 109),Z5751,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3009,(R (R Z7083 u24 24) u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z4464 u62 62) u126 126),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1759,Z5353,Z1759,Z1759⟩,⟨(R u113 Z2516 113),(R (R Z6028 u64 64) u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3261,Z7609,Z3261,Z3261⟩⟩,⟨⟨(R Z1010 u24 24),Z4780,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1961,Z5480,Z1961,Z1961⟩,⟨Z2664,(R (R Z6472 u24 24) u88 88),Z2664,Z2664⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3794,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨Z1330,Z4897,Z1330,Z1330⟩,⟨(R u108 Z2164 108),(R (R Z5661 u62 62) u126 126),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2868,(R (R (R Z6827 u24 24) u68 68) u88 88),Z2868,Z2868⟩⟩,⟨⟨Z354,(R (R Z4248 u62 62) u126 126),Z354,Z354⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5275 u62 62) u126 126),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2334 45),(R (R Z5788 u62 62) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3042,(R (R (R Z7235 u24 24) u74 74) u88 88),Z3042,Z3042⟩⟩,⟨⟨Z894,Z4541,Z894,Z894⟩,⟨Z1815,Z5378,Z1815,Z1815⟩,⟨(R u113 Z2549 113),(R (R Z6124 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3317,(R (R (R Z7659 u24 24) u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u93 Z1077 93),Z4802,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2004 103),Z5520,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2682 49),(R Z6524 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1382 u31 31),(R (R Z5206 u62 62) u126 126),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨Z2229,Z5701,Z2229,Z2229⟩,⟨(R u49 Z2895 49),(R Z6854 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z465 14),Z4318,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1604,Z5302,Z1604,Z1604⟩,⟨(R u109 Z2420 109),Z5847,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3074 u64 64),(R (R Z7350 u75 75) u92 92),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z933,(R (R Z4616 u62 62) u126 126),Z933,Z933⟩,⟨Z1847,Z5414,Z1847,Z1847⟩,⟨(R u49 Z2587 49),(R Z6276 u75 75),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3353,(R Z7691 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z1138,(R (R Z4824 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u103 Z2027 103),Z5550,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z2755 u62 62),Z6578,(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1144 u88 88),Z4833,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2042,Z5567,Z2042,Z2042⟩,⟨Z2772,Z6606,Z2772,Z2772⟩⟩,⟨⟨(R u14 Z256 14),Z3875,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1408 u92 92),Z5211,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2274 108),(R (R Z5707 u62 62) u126 126),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u113 Z2927 113),(R (R Z6862 u64 64) u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4336,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z5308 u62 62) u126 126),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨Z2435,(R (R Z5855 u62 62) u126 126),Z2435,Z2435⟩,⟨(R u108 Z3081 108),(R (R Z7376 u64 64) u75 75),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z959,Z4680,Z959,Z959⟩,⟨(R u108 Z1858 108),(R (R Z5429 u62 62) u126 126),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2602 113),Z6352,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3372,(R Z7708 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3675,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1194,Z4852,Z1194,Z1194⟩,⟨(R u103 Z2059 103),Z5597,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2805,Z6704,Z2805,Z2805⟩⟩,⟨⟨(R Z294 u78 78),Z3998,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1437 u12 12),Z5237,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2297 45),Z5737,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2992,(R (R Z6979 u24 24) u88 88),Z2992,Z2992⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R Z4415 u62 62) u126 126),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1734,Z5335,Z1734,Z1734⟩,⟨(R u49 Z2505 49),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3232 u64 64),(R (R Z7521 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z989,(R (R Z4724 u62 62) u126 126),Z989,Z989⟩,⟨Z1943,Z5461,Z1943,Z1943⟩,⟨Z2646,(R Z6448 u64 64),Z2646,Z2646⟩,⟨Z3452,Z7757,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1292 93),(R (R Z4874 u62 62) u126 126),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2110 109),Z5644,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2835,(R (R Z6805 u64 64) u68 68),Z2835,Z2835⟩⟩,⟨⟨(R u103 Z330 103),Z4048,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1494 93),Z5261,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2321 109),Z5770,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3026,(R (R Z7110 u24 24) u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z4500,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1765,(R (R Z5361 u62 62) u126 126),Z1765,Z1765⟩,⟨Z2522,(R Z6058 u92 92),Z2522,Z2522⟩,⟨Z3298,(R (R (R Z7638 u24 24) u88 88) u92 92),Z3298,Z3298⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z4787,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1966,Z5500,Z1966,Z1966⟩,⟨Z2670,(R (R Z6482 u24 24) u88 88),Z2670,Z2670⟩,⟨Z3496,Z7812,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z164,Z3813,Z164,Z164⟩,⟨(R (R Z1357 u74 74) u92 92),Z4902,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),Z5674,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2877,(R (R Z6836 u68 68) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R Z375 u16 16),Z4276,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1552 u78 78) u126 126),Z5282,(R (R Z1552 u78 78) u126 126),(R (R Z1552 u78 78) u126 126)⟩,⟨(R (R Z2381 u78 78) u126 126),Z5806,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3047,(R (R Z7271 u64 64) u74 74),Z3047,Z3047⟩⟩,⟨⟨Z907,(R (R Z4548 u62 62) u126 126),Z907,Z907⟩,⟨Z1824,Z5384,Z1824,Z1824⟩,⟨(R u113 Z2554 113),(R Z6196 u74 74),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3323,(R (R Z7665 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z1101,Z4810,Z1101,Z1101⟩,⟨(R u103 Z2012 103),(R (R Z5530 u62 62) u126 126),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u113 Z2714 113),Z6538,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z4837,Z1148,Z1148⟩,⟨Z2046,Z5578,Z2046,Z2046⟩,⟨(R Z2781 u126 126),Z6622,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z263,Z3883,Z263,Z263⟩,⟨(R Z1412 u75 75),Z5218,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R (R Z5715 u62 62) u126 126),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u113 Z2939 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z530,(R (R Z4361 u62 62) u126 126),Z530,Z530⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5312 u62 62) u126 126),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5861,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3089,(R Z7500 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z969,(R (R Z4688 u62 62) u126 126),Z969,Z969⟩,⟨(R u45 Z1879 45),Z5439,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2612 113),Z6390,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3385,(R Z7727 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3703,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1198 u88 88),(R (R Z4857 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2064 103),Z5602,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2819 103),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R Z298 u78 78),Z4016,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u29 Z1477 29),Z5244,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2302 45),Z5744,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2996,(R (R Z6991 u64 64) u92 92),Z2996,Z2996⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),Z4425,(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨Z1750,Z5339,Z1750,Z1750⟩,⟨(R u113 Z2509 113),(R Z5996 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3242,(R (R Z7570 u24 24) u88 88),Z3242,Z3242⟩⟩,⟨⟨Z997,(R (R Z4732 u62 62) u126 126),Z997,Z997⟩,⟨Z1948,Z5470,Z1948,Z1948⟩,⟨Z2652,(R (R Z6454 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1307,Z4886,Z1307,Z1307⟩,⟨(R u109 Z2122 109),(R (R Z5652 u62 62) u126 126),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2846,(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u103 Z341 103),Z4220,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1498 93),(R (R Z5266 u62 62) u126 126),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2325 109),Z5778,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,(R (R Z7116 u24 24) u88 88),Z3031,Z3031⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4507 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1789,Z5368,Z1789,Z1789⟩,⟨(R u49 Z2526 49),Z6072,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3308,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),Z3308,Z3308⟩⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z4794,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1970,Z5505,Z1970,Z1970⟩,⟨Z2674,(R (R (R Z6490 u24 24) u64 64) u88 88),Z2674,Z2674⟩,⟨Z3503,(R Z7841 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1362,Z5196,Z1362,Z1362⟩,⟨(R Z2210 u44 44),Z5689,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2887,(R Z6842 u68 68),Z2887,Z2887⟩⟩,⟨⟨(R u80 Z381 80),Z4292,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1583 93),Z5294,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2386 45),(R (R Z5814 u62 62) u126 126),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3051,(R Z7323 u75 75),Z3051,Z3051⟩⟩,⟨⟨Z923,(R (R Z4583 u62 62) u126 126),Z923,Z923⟩,⟨Z1831,Z5398,Z1831,Z1831⟩,⟨(R u113 Z2558 113),(R (R Z6232 u64 64) u74 74),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3333,(R (R (R Z7677 u24 24) u64 64) u88 88),Z3333,Z3333⟩⟩,⟨⟨(R Z1117 u24 24),Z4815,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u103 Z2019 103),Z5536,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3645,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4842,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨Z2050,Z5583,Z2050,Z2050⟩,⟨(R Z2785 u126 126),Z6664,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z270,Z3915,Z270,Z270⟩,⟨Z1418,Z5223,Z1418,Z1418⟩,⟨(R u108 Z2282 108),Z5721,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2950,(R Z6890 u92 92),Z2950,Z2950⟩⟩,⟨⟨(R Z536 u12 12),Z4368,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5316,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u108 Z2472 108),Z5867,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R Z3100 u92 92),(R (R Z7504 u24 24) u88 88),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z979,(R (R Z4702 u62 62) u126 126),Z979,Z979⟩,⟨(R u109 Z1905 109),Z5443,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2616 113),(R Z6406 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3397,Z7735,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1260 29),Z4864,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2068,(R (R Z5606 u62 62) u126 126),Z2068,Z2068⟩,⟨(R u103 Z2823 103),(R (R Z6737 u68 68) u92 92),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z303,Z4036,Z303,Z303⟩,⟨(R u93 Z1486 93),Z5248,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2313 109),(R (R Z5748 u62 62) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3003,(R (R (R Z7056 u24 24) u75 75) u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4458,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1756,Z5345,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R Z6020 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3258,(R (R (R Z7577 u24 24) u64 64) u88 88),Z3258,Z3258⟩⟩,⟨⟨Z1004,Z4772,Z1004,Z1004⟩,⟨Z1956,Z5476,Z1956,Z1956⟩,⟨Z2660,(R (R Z6462 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3464,Z7784,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1323,Z4893,Z1323,Z1323⟩,⟨Z2156,Z5658,Z2156,Z2156⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R (R Z6823 u24 24) u68 68) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4245 u62 62) u126 126),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1502 29),Z5271,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2330 45),Z5785,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3037,Z7150,Z3037,Z3037⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4529,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u103 Z1798 103),Z5373,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u49 Z2530 49),(R Z6100 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3314 u126 126),(R (R (R Z7651 u24 24) u64 64) u88 88),(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩,⟨⟨(R u29 Z1057 29),Z4799,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1974,Z5516,Z1974,Z1974⟩,⟨Z2678,(R Z6512 u92 92),Z2678,Z2678⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3840,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1374,Z5203,Z1374,Z1374⟩,⟨(R u108 Z2218 108),Z5697,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z2891 u88 88),(R Z6848 u68 68),(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u1 Z408 1),Z4314,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1593 93),Z5299,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5844,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3061,(R (R (R Z7340 u24 24) u75 75) u88 88),Z3061,Z3061⟩⟩,⟨⟨Z930,Z4608,Z930,Z930⟩,⟨(R Z1844 u44 44),Z5407,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2577 49),(R (R Z6252 u75 75) u92 92),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3341,(R (R (R Z7684 u24 24) u64 64) u88 88),Z3341,Z3341⟩⟩,⟨⟨Z1127,Z4821,Z1127,Z1127⟩,⟨(R u103 Z2024 103),Z5542,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2747,(R Z6568 u64 64),Z2747,Z2747⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,(R (R Z4847 u62 62) u126 126),Z1186,Z1186⟩,⟨(R Z2055 u39 39),Z5588,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2791,(R Z6672 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z285,Z3988,Z285,Z285⟩,⟨Z1426,Z5232,Z1426,Z1426⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5733,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2976,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4408,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5325 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z5872 u62 62) u126 126),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7509 u24 24) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z984,(R (R Z4716 u62 62) u126 126),Z984,Z984⟩,⟨Z1924,Z5455,Z1924,Z1924⟩,⟨Z2633,Z6428,Z2633,Z2633⟩,⟨Z3417,Z7742,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1278,Z4870,Z1278,Z1278⟩,⟨Z2082,Z5616,Z2082,Z2082⟩,⟨(R u103 Z2830 103),(R (R Z6770 u68 68) u75 75),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z314,(R (R Z4042 u62 62) u126 126),Z314,Z314⟩,⟨(R u93 Z1490 93),Z5255,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2317 109),(R (R Z5752 u62 62) u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3011,(R (R Z7095 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4469,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1760,Z5354,Z1760,Z1760⟩,⟨(R u113 Z2517 113),Z6046,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3263,(R Z7611 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z1011 u24 24),Z4781,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1962,Z5490,Z1962,Z1962⟩,⟨Z2665,(R (R Z6474 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3489,(R Z7795 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z148,Z3799,Z148,Z148⟩,⟨Z1342,Z4898,Z1342,Z1342⟩,⟨(R u108 Z2165 108),Z5662,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2869,(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),Z2869,Z2869⟩⟩,⟨⟨Z357,Z4252,Z357,Z357⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5276,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5797,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3043,(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),Z3043,Z3043⟩⟩,⟨⟨Z898,Z4542,Z898,Z898⟩,⟨Z1818,Z5379,Z1818,Z1818⟩,⟨(R u113 Z2550 113),(R Z6180 u74 74),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3318,(R (R Z7661 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u93 Z1082 93),Z4803,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2007 103),Z5522,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u49 Z2693 49),(R Z6528 u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3540⟩⟩,⟨⟨⟨Z244,Z3861,Z244,Z244⟩,⟨(R Z1383 u31 31),Z5207,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R Z2241 u75 75),Z5702,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u49 Z2907 49),(R (R Z6855 u64 64) u68 68),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4325,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨(R u109 Z2421 109),(R (R Z5848 u62 62) u126 126),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z7354 u75 75),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z934,Z4620,Z934,Z934⟩,⟨(R u108 Z1849 108),Z5416,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2588 49),(R Z6280 u75 75),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3355,(R Z7694 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z1139,Z4825,Z1139,Z1139⟩,⟨(R u103 Z2028 103),Z5555,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2757,Z6580,Z2757,Z2757⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),Z4834,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2043,(R (R Z5570 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2773,Z6608,Z2773,Z2773⟩⟩,⟨⟨(R u14 Z258 14),Z3880,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R (R Z1409 u75 75) u92 92),Z5213,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5708,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u113 Z2928 113),(R Z6871 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4345,Z524,Z524⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z5309,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R (R Z2456 u44 44) u64 64),Z5856,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3083,(R (R Z7387 u64 64) u75 75),Z3083,Z3083⟩⟩,⟨⟨Z960,Z4683,Z960,Z960⟩,⟨(R u108 Z1861 108),Z5432,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2603 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3375,(R Z7709 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1195 u88 88),Z4854,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u103 Z2060 103),Z5598,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2810 u39 39),(R Z6708 u64 64),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z295 u78 78),Z4006,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2298 45),Z5739,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z2993 u126 126),(R (R Z6980 u24 24) u88 88),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨Z724,(R (R Z4416 u62 62) u126 126),Z724,Z724⟩,⟨Z1735,Z5336,Z1735,Z1735⟩,⟨(R u113 Z2506 113),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7556 u64 64),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z991,Z4727,Z991,Z991⟩,⟨Z1945,(R (R Z5462 u62 62) u126 126),Z1945,Z1945⟩,⟨Z2647,(R (R (R Z6450 u24 24) u88 88) u92 92),Z2647,Z2647⟩,⟨Z3454,(R Z7758 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1293 93),Z4875,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2115 109),(R (R Z5645 u62 62) u126 126),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2840,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u103 Z333 103),Z4192,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R u93 Z1495 93),Z5262,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2322 109),(R (R Z5772 u62 62) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3028,(R (R Z7112 u24 24) u88 88),Z3028,Z3028⟩⟩,⟨⟨Z830,Z4501,Z830,Z830⟩,⟨Z1773,Z5362,Z1773,Z1773⟩,⟨(R u49 Z2523 49),Z6062,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3299,(R (R (R Z7639 u24 24) u88 88) u92 92),Z3299,Z3299⟩⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z4788,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1967,(R (R Z5501 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2671,(R (R Z6484 u24 24) u88 88),Z2671,Z2671⟩,⟨Z3498,Z7815,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3814,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1358 u74 74),(R (R Z4903 u62 62) u126 126),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2189,(R (R Z5678 u62 62) u126 126),Z2189,Z2189⟩,⟨Z2878,(R (R (R Z6838 u64 64) u68 68) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4278,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1580 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2382,(R (R Z5809 u62 62) u126 126),Z2382,Z2382⟩,⟨Z3048,(R (R Z7291 u64 64) u74 74),Z3048,Z3048⟩⟩,⟨⟨Z920,Z4556,Z920,Z920⟩,⟨Z1825,Z5386,Z1825,Z1825⟩,⟨(R u113 Z2555 113),(R Z6212 u74 74),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R (R (R Z7666 u24 24) u64 64) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1112,(R (R Z4811 u62 62) u126 126),Z1112,Z1112⟩,⟨(R u103 Z2013 103),Z5531,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u113 Z2719 113),Z6540,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1161,Z4838,Z1161,Z1161⟩,⟨Z2047,(R (R Z5579 u62 62) u126 126),Z2047,Z2047⟩,⟨(R Z2782 u126 126),(R Z6626 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u14 Z264 14),Z3884,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1414,Z5219,Z1414,Z1414⟩,⟨(R u108 Z2279 108),Z5716,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2942,(R (R Z6882 u64 64) u68 68),Z2942,Z2942⟩⟩,⟨⟨Z531,(R (R Z4362 u62 62) u126 126),Z531,Z531⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5313,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z5862 u62 62) u126 126),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3090 108),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z970,Z4692,Z970,Z970⟩,⟨(R u45 Z1880 45),Z5440,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2613 113),Z6392,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3392,(R (R Z7731 u64 64) u92 92),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1199 u88 88),Z4858,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2065 103),Z5603,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2820,(R (R Z6720 u68 68) u92 92),Z2820,Z2820⟩⟩,⟨⟨(R Z299 u78 78),Z4021,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R Z5245 u62 62) u126 126),(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u45 Z2303 45),(R (R Z5745 u62 62) u126 126),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2997 u126 126),Z7014,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R (R Z750 u13 13) u31 31),Z4426,(R (R Z750 u13 13) u31 31),(R (R Z750 u13 13) u31 31)⟩,⟨Z1751,Z5340,Z1751,Z1751⟩,⟨(R u113 Z2510 113),(R Z6000 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3243,(R (R Z7572 u24 24) u88 88),Z3243,Z3243⟩⟩,⟨⟨Z998,Z4769,Z998,Z998⟩,⟨Z1950,(R (R Z5471 u62 62) u126 126),Z1950,Z1950⟩,⟨Z2653,(R (R Z6456 u24 24) u88 88),Z2653,Z2653⟩,⟨Z3460,Z7773,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3764,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1315,(R (R Z4887 u62 62) u126 126),Z1315,Z1315⟩,⟨(R u109 Z2128 109),Z5653,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2852,(R (R (R Z6819 u24 24) u68 68) u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u103 Z342 103),Z4232,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1499 93),Z5267,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2326 109),(R (R Z5781 u62 62) u126 126),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3032,(R (R (R Z7117 u24 24) u64 64) u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4508 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1791 u39 39),Z5369,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2527 49),Z6080,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3310,(R (R Z7643 u24 24) u88 88),Z3310,Z3310⟩⟩,⟨⟨Z1042,Z4796,Z1042,Z1042⟩,⟨Z1971,(R (R Z5506 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2675,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2675,Z2675⟩,⟨Z3505,(R Z7842 u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z218 u13 13),Z3829,(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1368,Z5197,Z1368,Z1368⟩,⟨(R Z2211 u44 44),(R (R Z5691 u62 62) u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2888 u88 88),(R Z6845 u68 68),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u80 Z388 80),(R (R Z4306 u62 62) u126 126),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1590 93),Z5295,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2394 45),(R (R Z5816 u62 62) u126 126),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3052,(R (R (R (R Z7332 u24 24) u75 75) u88 88) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z924,(R (R Z4584 u62 62) u126 126),Z924,Z924⟩,⟨Z1834,(R (R Z5401 u62 62) u126 126),Z1834,Z1834⟩,⟨Z2574,(R Z6244 u75 75),Z2574,Z2574⟩,⟨Z3335,(R (R Z7679 u24 24) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R Z1118 u24 24),Z4817,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u103 Z2021 103),Z5537,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2737,Z6560,Z2737,Z2737⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3647,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4844,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R Z2051 u39 39),(R (R Z5584 u62 62) u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R Z2786 u126 126),Z6666,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z276,Z3984,Z276,Z276⟩,⟨Z1420,Z5224,Z1420,Z1420⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5722,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2961,(R (R (R Z6920 u24 24) u75 75) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z537 u12 12),Z4376,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5318,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R (R Z5868 u62 62) u126 126),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7506 u24 24) u88 88),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z980,(R (R Z4703 u62 62) u126 126),Z980,Z980⟩,⟨(R u109 Z1906 109),Z5444,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2617 113),(R Z6408 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3399,Z7738,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1261 29),Z4865,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2069,Z5607,Z2069,Z2069⟩,⟨(R u103 Z2827 103),(R (R Z6766 u68 68) u75 75),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z305,Z4039,Z305,Z305⟩,⟨(R u93 Z1487 93),Z5249,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2314 109),Z5749,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3005,(R (R Z7067 u64 64) u75 75),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z4462 u62 62) u126 126),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1757,Z5347,Z1757,Z1757⟩,⟨(R u113 Z2514 113),(R Z6022 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3259,(R Z7585 u92 92),Z3259,Z3259⟩⟩,⟨⟨Z1005,Z4774,Z1005,Z1005⟩,⟨Z1957,Z5478,Z1957,Z1957⟩,⟨Z2661,(R (R Z6464 u24 24) u88 88),Z2661,Z2661⟩,⟨Z3465,Z7785,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1327,Z4895,Z1327,Z1327⟩,⟨(R Z2157 u44 44),Z5659,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R (R Z6825 u24 24) u68 68) u88 88),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z347,(R (R Z4246 u62 62) u126 126),Z347,Z347⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5273,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2331 45),(R (R Z5786 u62 62) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3038,(R Z7151 u64 64),Z3038,Z3038⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4532,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1808 103),Z5375,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2531 49),Z6118,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3315,(R (R Z7652 u24 24) u88 88),Z3315,Z3315⟩⟩,⟨⟨(R u93 Z1070 93),Z4800,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z5518,Z1975,Z1975⟩,⟨Z2679,(R Z6520 u92 92),Z2679,Z2679⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3854,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1376,Z5204,Z1376,Z1376⟩,⟨(R u108 Z2220 108),Z5699,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2892 u88 88),(R Z6850 u68 68),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u1 Z421 1),Z4316,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u93 Z1594 93),Z5300,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2411 109),(R (R Z5845 u62 62) u126 126),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3067,(R (R (R (R Z7342 u24 24) u64 64) u75 75) u88 88),Z3067,Z3067⟩⟩,⟨⟨Z931,Z4611,Z931,Z931⟩,⟨Z1845,Z5409,Z1845,Z1845⟩,⟨(R u49 Z2578 49),(R Z6256 u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3351,(R (R (R Z7686 u24 24) u64 64) u88 88),Z3351,Z3351⟩⟩,⟨⟨Z1128,Z4822,Z1128,Z1128⟩,⟨(R u103 Z2025 103),Z5548,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2750,Z6570,Z2750,Z2750⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3663,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,Z4848,Z1187,Z1187⟩,⟨Z2056,Z5589,Z2056,Z2056⟩,⟨Z2794,Z6680,Z2794,Z2794⟩⟩,⟨⟨Z286,Z3990,Z286,Z286⟩,⟨Z1428,(R (R Z5233 u62 62) u126 126),Z1428,Z1428⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5734,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z2982,(R (R Z6974 u24 24) u88 88),Z2982,Z2982⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4411,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1712,Z5326,Z1712,Z1712⟩,⟨(R u80 Z2481 80),(R (R Z5907 u24 24) u88 88),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7510 u24 24) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z985,Z4720,Z985,Z985⟩,⟨Z1936,Z5457,Z1936,Z1936⟩,⟨Z2639,Z6436,Z2639,Z2639⟩,⟨Z3427,Z7745,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3735,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R u93 Z1281 93),Z4871,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5620,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2831,(R (R Z6771 u68 68) u75 75),Z2831,Z2831⟩⟩,⟨⟨Z317,(R (R Z4043 u62 62) u126 126),Z317,Z317⟩,⟨(R u93 Z1491 93),(R (R Z5256 u62 62) u126 126),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2318 109),Z5757,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3016,(R Z7096 u92 92),Z3016,Z3016⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4472,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1761,Z5357,Z1761,Z1761⟩,⟨(R u113 Z2518 113),(R (R Z6054 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3295,(R Z7622 u64 64),Z3295,Z3295⟩⟩,⟨⟨(R Z1014 u24 24),(R (R Z4782 u62 62) u126 126),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1963,(R (R Z5492 u62 62) u126 126),Z1963,Z1963⟩,⟨Z2666,(R (R Z6476 u24 24) u88 88),Z2666,Z2666⟩,⟨Z3491,Z7805,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z160,Z3800,Z160,Z160⟩,⟨(R (R Z1354 u74 74) u92 92),(R (R Z4899 u62 62) u126 126),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2173 108),Z5669,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z2871,(R (R Z6829 u68 68) u92 92),Z2871,Z2871⟩⟩,⟨⟨Z360,Z4254,Z360,Z360⟩,⟨(R u93 Z1527 93),Z5278,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z5800 u62 62) u126 126),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3044,(R (R Z7240 u74 74) u92 92),Z3044,Z3044⟩⟩,⟨⟨Z900,(R (R Z4545 u62 62) u126 126),Z900,Z900⟩,⟨Z1819,(R (R Z5380 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u113 Z2551 113),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3319,(R (R Z7662 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u93 Z1083 93),Z4804,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2008 103),Z5523,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2705,(R (R Z6532 u64 64) u92 92),Z2705,Z2705⟩,Z3542⟩⟩,⟨⟨⟨Z247,Z3864,Z247,Z247⟩,⟨Z1401,Z5208,Z1401,Z1401⟩,⟨(R u108 Z2269 108),(R (R Z5703 u62 62) u126 126),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u49 Z2908 49),(R Z6857 u68 68),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z476 14),Z4326,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z5305 u62 62) u126 126),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5849,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z7356 u75 75),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z936,Z4660,Z936,Z936⟩,⟨(R u108 Z1852 108),(R (R Z5417 u62 62) u126 126),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u49 Z2589 49),(R Z6286 u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3357,(R Z7702 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z1140,Z4826,Z1140,Z1140⟩,⟨(R u103 Z2029 103),Z5556,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2763,Z6596,Z2763,Z2763⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1146,Z4835,Z1146,Z1146⟩,⟨Z2044,Z5571,Z2044,Z2044⟩,⟨Z2776,Z6612,Z2776,Z2776⟩⟩,⟨⟨(R u14 Z261 14),Z3881,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R (R Z1410 u75 75) u92 92),Z5215,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 Z2276 108),Z5713,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u113 Z2933 113),(R Z6872 u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4350,Z525,Z525⟩,⟨(R u80 Z1642 80),(R (R Z5310 u62 62) u126 126),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R Z5858 u62 62) u126 126),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨(R u108 Z3084 108),(R (R Z7396 u64 64) u75 75),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z967,(R (R Z4685 u62 62) u126 126),Z967,Z967⟩,⟨(R Z1867 u68 68),Z5434,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2604 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3382,(R (R Z7711 u64 64) u92 92),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1196 u88 88),Z4855,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2062 103),Z5599,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u103 Z2816 103),(R Z6710 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z296,Z4012,Z296,Z296⟩,⟨(R u29 Z1470 29),Z5241,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2299 45),Z5740,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2994 u126 126),(R (R (R Z6981 u24 24) u64 64) u88 88),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4420,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨Z1736,Z5337,Z1736,Z1736⟩,⟨(R u113 Z2507 113),(R (R Z5988 u68 68) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R (R Z7567 u24 24) u88 88) u92 92),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z992,(R (R Z4730 u62 62) u126 126),Z992,Z992⟩,⟨Z1946,Z5463,Z1946,Z1946⟩,⟨Z2648,(R (R (R Z6451 u24 24) u88 88) u92 92),Z2648,Z2648⟩,⟨Z3455,(R Z7762 u64 64),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1299 93),Z4884,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2116 109),Z5646,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2841,(R Z6809 u68 68),Z2841,Z2841⟩⟩,⟨⟨(R u103 Z335 103),Z4194,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R u93 Z1496 93),Z5264,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2323 109),Z5773,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3029,(R (R Z7114 u24 24) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4504,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1787 u39 39),Z5364,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2524 49),Z6064,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3300,(R (R (R Z7640 u24 24) u88 88) u92 92),Z3300,Z3300⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4789,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1968,Z5503,Z1968,Z1968⟩,⟨Z2672,(R (R Z6486 u24 24) u88 88),Z2672,Z2672⟩,⟨Z3500,(R Z7816 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3820,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5193,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2205,Z5679,Z2205,Z2205⟩,⟨Z2880,(R Z6839 u68 68),Z2880,Z2880⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4280,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1581 93),Z5284,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),(R (R Z5812 u62 62) u126 126),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3049,(R (R (R Z7308 u24 24) u75 75) u88 88),Z3049,Z3049⟩⟩,⟨⟨Z921,Z4568,Z921,Z921⟩,⟨Z1828,Z5387,Z1828,Z1828⟩,⟨(R u113 Z2556 113),(R Z6222 u74 74),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3327,(R (R Z7674 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1114,Z4812,Z1114,Z1114⟩,⟨(R u103 Z2015 103),Z5533,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2720 113),Z6546,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1164,Z4839,Z1164,Z1164⟩,⟨Z2048,Z5580,Z2048,Z2048⟩,⟨Z2783,(R Z6628 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z265 14),Z3885,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1415,(R (R Z5220 u62 62) u126 126),Z1415,Z1415⟩,⟨(R u108 Z2280 108),Z5718,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2946,(R (R Z6883 u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z532,(R (R Z4363 u62 62) u126 126),Z532,Z532⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5314,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z5864 u62 62) u126 126),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨(R u108 Z3092 108),(R (R Z7502 u24 24) u88 88),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z971,Z4697,Z971,Z971⟩,⟨(R Z1894 u39 39),(R (R Z5441 u62 62) u126 126),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2614 113),(R (R Z6402 u24 24) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3393,(R (R Z7732 u64 64) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1254,Z4859,Z1254,Z1254⟩,⟨(R u103 Z2066 103),Z5604,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u103 Z2821 103),(R Z6735 u68 68),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z300,Z4024,Z300,Z300⟩,⟨(R u93 Z1484 93),Z5246,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2304 45),Z5746,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2998 u126 126),(R Z7015 u64 64),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩,⟨⟨(R u80 Z758 80),Z4449,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1754,Z5342,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z6008 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3244,(R (R Z7575 u24 24) u88 88),Z3244,Z3244⟩⟩,⟨⟨Z999,Z4770,Z999,Z999⟩,⟨Z1951,Z5472,Z1951,Z1951⟩,⟨Z2654,(R (R Z6458 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3462,Z7774,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3765,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1321,Z4888,Z1321,Z1321⟩,⟨Z2133,Z5654,Z2133,Z2133⟩,⟨(R Z2861 u64 64),(R (R (R Z6820 u24 24) u68 68) u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z4240,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1500,Z5268,Z1500,Z1500⟩,⟨(R u109 Z2328 109),Z5783,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3034,(R Z7120 u92 92),Z3034,Z3034⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u103 Z1796 103),Z5370,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2528 49),Z6084,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3311 u126 126),(R (R Z7644 u24 24) u88 88),(R Z3311 u126 126),(R Z3311 u126 126)⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4797 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1972,Z5507,Z1972,Z1972⟩,⟨Z2676,(R Z6496 u92 92),Z2676,Z2676⟩,⟨Z3506,(R Z7852 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1369,Z5198,Z1369,Z1369⟩,⟨(R Z2212 u44 44),Z5694,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2889 u88 88),(R Z6846 u68 68),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4308 u62 62) u126 126),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1591 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2395 45),Z5838,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3054,(R (R (R Z7334 u24 24) u75 75) u88 88),Z3054,Z3054⟩⟩,⟨⟨Z926,Z4588,Z926,Z926⟩,⟨Z1837,Z5405,Z1837,Z1837⟩,⟨Z2575,(R (R (R Z6246 u24 24) u75 75) u88 88),Z2575,Z2575⟩,⟨Z3337,(R (R (R Z7681 u24 24) u64 64) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z1119 u24 24),Z4819,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u103 Z2022 103),Z5539,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2738,Z6564,Z2738,Z2738⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3649,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4845,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨(R Z2053 u39 39),Z5585,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2787,Z6668,Z2787,Z2787⟩⟩,⟨⟨Z277,Z3986,Z277,Z277⟩,⟨Z1422,Z5226,Z1422,Z1422⟩,⟨(R u108 (R u76 Z2284 76) 108),(R (R Z5723 u62 62) u126 126),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2962,(R (R Z6947 u24 24) u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4377,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5321,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u108 Z2478 108),Z5870,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7507 u24 24) u88 88),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z981,(R (R Z4704 u62 62) u126 126),Z981,Z981⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5451,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2626,Z6412,Z2626,Z2626⟩,⟨Z3412,Z7739,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1266 29),(R (R Z4866 u62 62) u126 126),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2070,Z5614,Z2070,Z2070⟩,⟨Z2828,(R (R (R (R Z6767 u24 24) u68 68) u75 75) u88 88),Z2828,Z2828⟩⟩,⟨⟨Z306,Z4040,Z306,Z306⟩,⟨(R u93 Z1488 93),Z5252,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2315 109),(R (R Z5750 u62 62) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3006,Z7082,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4463 u62 62) u126 126),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1758,(R (R Z5350 u62 62) u126 126),Z1758,Z1758⟩,⟨(R u113 Z2515 113),(R Z6024 u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3260,(R (R Z7587 u64 64) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z1009,Z4775,Z1009,Z1009⟩,⟨Z1960,(R (R Z5479 u62 62) u126 126),Z1960,Z1960⟩,⟨Z2663,(R (R Z6470 u24 24) u88 88),Z2663,Z2663⟩,⟨Z3467,(R Z7786 u64 64),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1328,(R (R Z4896 u62 62) u126 126),Z1328,Z1328⟩,⟨(R Z2159 u44 44),Z5660,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2867,(R (R (R Z6826 u24 24) u68 68) u88 88),Z2867,Z2867⟩⟩,⟨⟨Z353,(R (R Z4247 u62 62) u126 126),Z353,Z353⟩,⟨(R u29 Z1505 29),Z5274,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5787,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3041,(R (R (R Z7203 u24 24) u74 74) u88 88),Z3041,Z3041⟩⟩,⟨⟨Z883,Z4537,Z883,Z883⟩,⟨(R u103 Z1809 103),Z5377,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2532 49),(R (R Z6122 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3316 u126 126),(R (R Z7654 u24 24) u88 88),(R Z3316 u126 126),(R Z3316 u126 126)⟩⟩,⟨⟨(R u93 Z1076 93),Z4801,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1976,(R (R Z5519 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2680,(R Z6522 u92 92),Z2680,Z2680⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3857,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1380,Z5205,Z1380,Z1380⟩,⟨(R u108 Z2223 108),(R (R Z5700 u62 62) u126 126),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2893,(R Z6853 u68 68),Z2893,Z2893⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4317,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1595 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5846,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R (R Z3073 u44 44) u64 64),(R (R Z7345 u75 75) u92 92),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z932,(R (R Z4615 u62 62) u126 126),Z932,Z932⟩,⟨(R u108 Z1846 108),(R (R Z5410 u62 62) u126 126),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2579 49),(R Z6272 u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R Z7689 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z1131,Z4823,Z1131,Z1131⟩,⟨(R u103 Z2026 103),(R (R Z5549 u62 62) u126 126),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2753,Z6572,Z2753,Z2753⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3670,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1190,Z4849,Z1190,Z1190⟩,⟨(R u103 Z2057 103),Z5593,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2796,(R Z6688 u64 64),Z2796,Z2796⟩⟩,⟨⟨Z289,Z3992,Z289,Z289⟩,⟨Z1431,Z5234,Z1431,Z1431⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5735,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z2987,(R (R Z6977 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4413 u62 62) u126 126),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1723,Z5328,Z1723,Z1723⟩,⟨(R u49 Z2490 49),(R (R Z5968 u68 68) u75 75),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7511 u24 24) u64 64) u88 88),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z986,(R (R Z4722 u62 62) u126 126),Z986,Z986⟩,⟨Z1937,Z5458,Z1937,Z1937⟩,⟨Z2644,Z6440,Z2644,Z2644⟩,⟨Z3428,Z7746,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u93 Z1286 93),Z4872,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2089 45),Z5638,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u103 Z2832 103),(R (R Z6773 u68 68) u75 75),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4044 u62 62) u126 126),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1492 93),Z5258,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2319 109),(R (R Z5759 u62 62) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3018,(R (R (R Z7107 u24 24) u88 88) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4476,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1762,Z5358,Z1762,Z1762⟩,⟨(R u113 Z2519 113),(R (R Z6055 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3296,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3296,Z3296⟩⟩,⟨⟨Z1019,Z4783,Z1019,Z1019⟩,⟨Z1964,Z5493,Z1964,Z1964⟩,⟨Z2667,(R (R Z6478 u24 24) u88 88),Z2667,Z2667⟩,⟨Z3493,Z7806,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3801,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1355 u92 92),Z4900,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u108 Z2174 108),(R (R Z5670 u62 62) u126 126),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2872,(R (R Z6831 u68 68) u92 92),Z2872,Z2872⟩⟩,⟨⟨Z366,Z4262,Z366,Z366⟩,⟨(R u93 Z1528 93),Z5279,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2357 109),Z5803,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3045,(R (R Z7245 u74 74) u92 92),Z3045,Z3045⟩⟩,⟨⟨Z904,(R (R Z4546 u62 62) u126 126),Z904,Z904⟩,⟨Z1821,Z5381,Z1821,Z1821⟩,⟨(R u113 Z2552 113),(R (R (R Z6188 u24 24) u74 74) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3320,(R (R Z7663 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z1091,Z4806,Z1091,Z1091⟩,⟨(R u103 Z2009 103),Z5526,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2708 113),Z6534,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u14 Z249 14),Z3866,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1404,Z5209,Z1404,Z1404⟩,⟨(R u108 Z2270 108),Z5704,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2916,(R Z6860 u68 68),Z2916,Z2916⟩⟩,⟨⟨(R u14 Z477 14),Z4330,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z5306,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5850 u62 62) u126 126),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3079,(R Z7371 u75 75),Z3079,Z3079⟩⟩,⟨⟨Z941,(R (R Z4667 u62 62) u126 126),Z941,Z941⟩,⟨(R u108 Z1855 108),Z5420,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u49 Z2590 49),(R Z6288 u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3359,(R Z7706 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R Z1142 u88 88),Z4827,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2030,(R (R Z5557 u62 62) u126 126),Z2030,Z2030⟩,⟨Z2764,(R Z6598 u64 64),Z2764,Z2764⟩,Z3618⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34240 ok34240)
