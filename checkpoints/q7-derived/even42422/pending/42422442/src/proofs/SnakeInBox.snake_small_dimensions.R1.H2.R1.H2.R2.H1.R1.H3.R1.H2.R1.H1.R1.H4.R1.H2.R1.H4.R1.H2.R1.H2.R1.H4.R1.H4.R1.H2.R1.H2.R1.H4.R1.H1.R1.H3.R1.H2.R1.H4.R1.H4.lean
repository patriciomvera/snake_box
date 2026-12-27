import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s37479 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 9076770951952484466724) (lf 57349)) (node (lf 127005338427527) (lf 105564794486812) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107668906181) (lf 9297978767246163886132) (lf 128107668906181) (lf 128107668906181)) (node (lf 15369543845) (lf 1130531062167699512) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261111943) (lf 95667981148188) (lf 9076770970644182138950) (lf 110512261111943)) (node (lf 1482805) (lf 810743601041932318) (lf 1482805) (lf 1482805)) (node (lf 999913480043151502) (lf 1144031965982212182) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 17114718443) (lf 1071986464089030764) (lf 17114718443) (lf 17114718443))) (node (node (lf 29139004465171) (lf 112161730093132) (lf 29139004465171) (lf 29139004465171)) (node (lf 499739) (lf 1144013272673927220) (lf 499739) (lf 499739)) (node (lf 9076798002144061571222) (lf 1098963530357309448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9372058511608756486326) (lf 8560262102494514708488) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 14832345229) (lf 109964249694280) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904130) (lf 918844286689706056) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8523603999) (lf 1071941933398343700) (lf 8523603999) (lf 8523603999)) (node (lf 3383707) (lf 7969930266636251168782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 3514795) (lf 7969876246530466807864) (lf 1597587)) (node (lf 828755251310133384) (lf 7379517370382741323804) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 1008905279020630068) (lf 15772262603) (lf 15772262603)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831))) (node (node (lf 7453250302387237781643) (lf 1008913529384468508) (lf 9076861048134287851600) (lf 7453250302387237781643)) (node (lf 134702591025301) (lf 7379517371482252951582) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 1135019264605585484) (lf 15101206729) (lf 15101206729)) (node (lf 893009) (lf 6789041405042750504968) (lf 893009) (lf 893009))) (node (node (lf 2080563219) (lf 112163273687116) (lf 2080563219) (lf 2080563219)) (node (lf 2056371) (lf 963880282695057480) (lf 2056371) (lf 2056371)) (node (lf 15101272279) (lf 936833944040112140) (lf 15101272279) (lf 15101272279)) (node (lf 16443449529) (lf 7969660049559096819724) (lf 16443449529) (lf 16443449529))) (node (node (lf 15101075615) (lf 123151745450051) (lf 15101075615) (lf 15101075615)) (node (lf 12027736542807803314182) (lf 1144052855360962684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1585320401457315920) (lf 1062934734277804054) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473695) (lf 7969885233938512265236) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3195253) (lf 8707908139066776682552) (lf 13221568645)) (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323595) (lf 7527172402059630149686) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638012073) (lf 1130533262130511942) (lf 15638012073) (lf 15638012073))) (node (node (lf 918828892453707908) (lf 107212987596830) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93694038668630720082395158) (lf 1008893184392724510) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 698134917183275016) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300533) (lf 8707538817509052563464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 963870386419851410) (lf 1135014320561684532) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12684992669) (lf 100067236479030) (lf 12684992669) (lf 12684992669)) (node (lf 1827019) (lf 1130504671069667342) (lf 1827019) (lf 1827019)) (node (lf 16980549869) (lf 8560226075896518934540) (lf 16980549869) (lf 16980549869))) (node (node (lf 1315079680977813508) (lf 1144052856904466556) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 40136939708425) (lf 1144014372588208182) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876163) (lf 1044925283906158628) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7969822184643240591382) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3539325) (lf 8707836088069808390212) (lf 2617434119)) (node (lf 855780147877691534) (lf 918826693564137502) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 918844288031883336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501005) (lf 1130538760359821392) (lf 8389501005) (lf 8389501005))) (node (node (lf 5435940873) (lf 112163273637964) (lf 5435940873) (lf 5435940873)) (node (lf 9076653868811560468630) (lf 139649520828542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1130511267736879112) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69826975260727) (lf 7674728314962298044424) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1261056277933637652) (lf 112163273834572) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1581247) (lf 1144013272942362676) (lf 1581247) (lf 1581247)) (node (lf 8389369933) (lf 1130493676355878932) (lf 8389369933) (lf 8389369933)) (node (lf 17114603713) (lf 7674521152677973508110) (lf 17114603713) (lf 17114603713))) (node (node (lf 8412490009117514285188) (lf 963862689703706652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57730333745161) (lf 1135019267961356364) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258149) (lf 1130522264866586662) (lf 7047258149) (lf 7047258149)) (node (lf 3342663) (lf 8707908120375079010326) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 7969876236634862157862) (lf 1106053)) (node (lf 8486322021408760414342) (lf 1008901984512376860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 119311039013001) (lf 105565196550196) (lf 119311039013001) (lf 119311039013001)) (node (lf 7986815079) (lf 1130534360702631992) (lf 7986815079) (lf 7986815079))) (node (node (lf 900812293645844612) (lf 878301993364799516) (lf 9076870049835984470086) (lf 900812293645844612)) (node (lf 64324987297813) (lf 95668115505182) (lf 64324987297813) (lf 64324987297813)) (node (lf 1071978770662473870) (lf 918844280784126024) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773452463) (lf 1108015261108060268) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 29139004465157) (lf 123156845821987) (lf 29139004465157) (lf 29139004465157)) (node (lf 94905178124558540946620442) (lf 1008906383364194358) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1777753) (lf 698136016963354636) (lf 1777753) (lf 1777753)) (node (lf 16577896633) (lf 9076770936559321677832) (lf 16577896633) (lf 16577896633))) (node (node (lf 1302559) (lf 1135017070347386952) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 1008918478260535372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321375) (lf 1130493676490096662) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 6789077440436839301140) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 7969885253729721565240) (lf 1409359877)) (node (lf 1044936279962468488) (lf 9297978754052024352796) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 9298122882434240004148) (lf 15772246155) (lf 15772246155)) (node (lf 16577781959) (lf 1130534361507938372) (lf 16577781959) (lf 16577781959))) (node (node (lf 95118293049483) (lf 1144021518205829148) (lf 9076843038133824847960) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 9371765731446508404766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 9371954907919625748556) (lf 5839167571) (lf 5839167571)) (node (lf 7986896979) (lf 6789068426640514777096) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 138550143377532) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150015983770) (lf 112161461010508) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 778333) (lf 1044920335097200652) (lf 778333) (lf 778333)) (node (lf 15638143161) (lf 7674521151578461880332) (lf 15638143161) (lf 15638143161))) (node (node (lf 123158188507292) (lf 139646433132611) (lf 123158188507292) (lf 123158188507292)) (node (lf 15503794375) (lf 98967724130356) (lf 15503794375) (lf 15503794375)) (node (lf 15101305049) (lf 1107970730551590934) (lf 15101305049) (lf 15101305049)) (node (lf 3195173) (lf 8707800032884510294036) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 7969885260326791331908) (lf 11074183301)) (node (lf 846771849111306380) (lf 1144000075715477532) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 114912724033677) (lf 9371846809433940754486) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315742795) (lf 1107994370387132486) (lf 7315742795) (lf 7315742795))) (node (node (lf 96217938911371) (lf 1008913529518686238) (lf 96217938911371) (lf 96217938911371)) (node (lf 101717107957927) (lf 9298122870339612098590) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974708232082422267924) (lf 698139315229851656) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724904574675183108148) (lf 8707601867903835865096) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1543675913) (lf 900827140072210486) (lf 1543675913) (lf 1543675913)) (node (lf 4228309023) (lf 117659422523478) (lf 4228309023) (lf 4228309023)) (node (lf 2056403) (lf 936833944174329870) (lf 2056403) (lf 2056403)) (node (lf 14093884496544902529118) (lf 9002983962463372509196) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10773348927598900822020) (lf 6641539521041959993372) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57730333745223) (lf 117660630499414) (lf 57730333745223) (lf 57730333745223)) (node (lf 1892547) (lf 1071946881670430756) (lf 1892547) (lf 1892547)) (node (lf 3506491) (lf 7969876227838769135638) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3441023) (lf 9003056050843736145988) (lf 10134560903)) (node (lf 1071961176664227982) (lf 1144006674933071902) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14966988999) (lf 1135017070146060360) (lf 14966988999) (lf 14966988999)) (node (lf 139104127590605) (lf 1062968269717995608) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 663565) (lf 138551552704636) (lf 663565) (lf 663565)) (node (lf 106115288719541) (lf 109962841096264) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 936833943771676680) (lf 122610110881943) (lf 122610110881943)) (node (lf 13798732086116386390070) (lf 9076680864566774104072) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1286299) (lf 117660629778499) (lf 1286299) (lf 1286299)) (node (lf 565315) (lf 100067101540406) (lf 565315) (lf 565315)) (node (lf 16980386013) (lf 882790749048438804) (lf 16980386013) (lf 16980386013)) (node (lf 1843393) (lf 6789140487533087719438) (lf 1843393) (lf 1843393))) (node (node (lf 1324087979878400006) (lf 810742501396086812) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 119310502125765) (lf 139649654702164) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852564549) (lf 1130533259983028262) (lf 7852564549) (lf 7852564549)) (node (lf 3244363) (lf 8560118002699601379364) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 8560226090190170095654) (lf 1597573)) (node (lf 128104447402149) (lf 864790094971043868) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1144019870549000244) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927751) (lf 891820488761327684) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 900805692213452828) (lf 9002983999846767853648) (lf 1138699)) (node (lf 101716973740197) (lf 1144009973467955230) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510223437) (lf 1135017065582329928) (lf 6510223437) (lf 6510223437)) (node (lf 7449976937) (lf 5239505895649074839560) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339626117) (lf 138551552737404) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548443) (lf 112163072311372) (lf 1548443) (lf 1548443)) (node (lf 53332287348809) (lf 738675560435449868) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577798361) (lf 9003074032256896827400) (lf 16577798361) (lf 16577798361))) (node (node (lf 10671546511) (lf 112163272949836) (lf 10671546511) (lf 10671546511)) (node (lf 918844288368394372) (lf 123156845822036) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2089183) (lf 882790749182656534) (lf 2089183) (lf 2089183)) (node (lf 3391773) (lf 7674593213570546450452) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 8560226100085774745656) (lf 2483134469)) (node (lf 11745468587) (lf 963875883843239964) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162629) (lf 9372080995515052818484) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 936857584546742342) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 819741998096760862) (lf 8781713156148537688168) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 963875883977457694) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 1144031961552699476) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 8707529810309797806088) (lf 16577880275) (lf 16577880275))) (node (node (lf 118208171532435) (lf 105565196410932) (lf 118208171532435) (lf 118208171532435)) (node (lf 8389107741) (lf 123156577386580) (lf 8389107741) (lf 8389107741)) (node (lf 680011) (lf 1098963530625744908) (lf 680011) (lf 680011)) (node (lf 2072827) (lf 7674584201973245181964) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1144031961552699459) (lf 319523) (lf 319523)) (node (lf 15503909063) (lf 1144013273076580404) (lf 15503909063) (lf 15503909063)) (node (lf 15101272273) (lf 1130504672546062372) (lf 15101272273) (lf 15101272273)) (node (lf 3162407) (lf 8707908119275567382548) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3449251) (lf 9076689904751377694788) (lf 1105927)) (node (lf 8707709974640019669132) (lf 9298167905236374257692) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 1008906378532257846) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726091) (lf 1044949473161969744) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671480967) (lf 1144021518340046878) (lf 10671480967) (lf 10671480967)) (node (lf 135801968418967) (lf 11678351528) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254343) (lf 738675560167014408) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104664576181) (lf 7305739390291907379208) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972877321) (lf 1008906378532012067) (lf 5972877321) (lf 5972877321)) (node (lf 12953575599) (lf 819754099771097140) (lf 12953575599) (lf 12953575599)) (node (lf 9224371956932425629850) (lf 1044920335231418382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457101795695841518534718) (lf 6789068429939049660430) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99517145063557) (lf 94569275555868) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874309) (lf 109962840408136) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1130504672680280102) (lf 1925283) (lf 1925283)) (node (lf 3178821) (lf 7969885235038023893014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 117660831105059) (lf 7969930297422576746566) (lf 11208351879)) (node (lf 7717953587) (lf 105564660285470) (lf 7717953587) (lf 7717953587)) (node (lf 14966988943) (lf 1135019269169315916) (lf 14966988943) (lf 14966988943)) (node (lf 1135037413930598604) (lf 1130538760896692312) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10134659219) (lf 13087654060) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 138550143418492) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164807) (lf 972852294557827080) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783959) (lf 8707754990291166740488) (lf 17114783959) (lf 17114783959))) (node (node (lf 1286173) (lf 123158390112352) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 1144014372453990454) (lf 1614019) (lf 1614019)) (node (lf 16980353181) (lf 936833944576983060) (lf 16980353181) (lf 16980353181)) (node (lf 3293443) (lf 7969732108252646506510) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 918828892453175324) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107132035271) (lf 1135030263077634144) (lf 128107132035271) (lf 128107132035271)) (node (lf 16443580645) (lf 882806692436803640) (lf 16443580645) (lf 16443580645)) (node (lf 3457357) (lf 7674737337554715590692) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1597575) (lf 3408225) (lf 9076770953051996094502) (lf 1597575)) (node (lf 101716168319113) (lf 8264952078723155656732) (lf 101716168319113) (lf 101716168319113)) (node (lf 8560262142083443753096) (lf 918833285667848244) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 6912794663) (lf 972885277557686299) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 107212853379100) (lf 9003056057440805912656) (lf 11476770955)) (node (lf 134702322573461) (lf 8264952079822667284510) (lf 134702322573461) (lf 134702322573461)) (node (lf 663625) (lf 9371954905720602493000) (lf 663625) (lf 663625)) (node (lf 909417) (lf 7674476113383164837896) (lf 909417) (lf 909417))) (node (node (lf 98966046916740) (lf 12886327363) (lf 98966046916740) (lf 98966046916740)) (node (lf 1564827) (lf 138551351378044) (lf 1564827) (lf 1564827)) (node (lf 6510288981) (lf 1130504670935449612) (lf 6510288981) (lf 6510288981)) (node (lf 2007257) (lf 7674485122781442850828) (lf 2007257) (lf 2007257))) (node (node (lf 105014031999119) (lf 1135019269370642508) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 1135024765385277526) (lf 1630279) (lf 1630279)) (node (lf 12986944728738600517712) (lf 1130517865746268182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522845) (lf 8781478922788425629716) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 9076734934150581715000) (lf 4630814725)) (node (lf 15772016811) (lf 8265042150715703230492) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114947140) (lf 963875885588070454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108608430249) (lf 1130522267014070342) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 918820095354028164) (lf 900806791725080606) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508519) (lf 8265042151815214858270) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158293) (lf 9298167937122211463254) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 7305586267904576503816) (lf 2007157) (lf 2007157))) (node (node (lf 118209782210711) (lf 107214463991860) (lf 118209782210711) (lf 118209782210711)) (node (lf 16980123837) (lf 1135030262674980960) (lf 16980123837) (lf 16980123837)) (node (lf 1810635) (lf 738675560569667598) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 8707691942095406694412) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 1135030264486920288) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 100067235758134) (lf 1646665) (lf 1646665)) (node (lf 106994141370981130044981282) (lf 1130512369127571492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 9076536757075279380502) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 8781587035567761784900) (lf 4764803079)) (node (lf 105015105872015) (lf 810740302507048990) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 9371909859828724056118) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 1071971070926241872) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739465) (lf 107214598897718) (lf 1006739465) (lf 1006739465)) (node (lf 9076653869361651925158) (lf 112161730134092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65427317907527) (lf 828747552714588168) (lf 65427317907527) (lf 65427317907527)) (node (lf 139104664461493) (lf 8707691939896383438856) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5973155861) (lf 1144014369366499382) (lf 5973155861) (lf 5973155861)) (node (lf 17114325175) (lf 98967589912628) (lf 17114325175) (lf 17114325175)) (node (lf 8389402717) (lf 1071941932995690510) (lf 8389402717) (lf 8389402717)) (node (lf 17114833121) (lf 6051207674188580175886) (lf 17114833121) (lf 17114833121))) (node (node (lf 125906229502117) (lf 105564391833628) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259970569) (lf 1144024268192858184) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 1130512369261789222) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8707800033984021921814) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13356032135) (lf 107213659275292) (lf 9076734941847163109446) (lf 13356032135)) (node (lf 12282388627) (lf 963864888861179934) (lf 12282388627) (lf 12282388627)) (node (lf 16040681615) (lf 138551351017556) (lf 16040681615) (lf 16040681615)) (node (lf 1135037413527748780) (lf 1130534363923857512) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161207443) (lf 13087801516) (lf 14161207443) (lf 14161207443)) (node (lf 12416622761) (lf 900818892795478068) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 1062934733338279944) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 8560226073697495678984) (lf 16577650871) (lf 16577650871))) (node (node (lf 10478164998020038606860) (lf 139650862661699) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1613893) (lf 117660630483030) (lf 1613893) (lf 1613893)) (node (lf 8523620447) (lf 1044920335634071572) (lf 8523620447) (lf 8523620447)) (node (lf 3416479) (lf 7674674275065304383502) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 1135001674567352348) (lf 127005875314855) (lf 127005875314855)) (node (lf 128106595147913) (lf 7379517383576880857140) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676933) (lf 936849887965347896) (lf 15906676933) (lf 15906676933)) (node (lf 3375445) (lf 8707800041680603316260) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 90119) (lf 3408215) (lf 9076861023945032040484) (lf 90119)) (node (lf 6715398561535624495238) (lf 918829991964803100) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 119310502109321) (lf 9371765743541136310324) (lf 119310502109321) (lf 119310502109321)) (node (lf 9003074085041038983332) (lf 1062950677531951160) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110512261111941) (lf 107214061928476) (lf 8707908146763358076998) (lf 110512261111941)) (node (lf 31339638464533) (lf 819750800296689694) (lf 31339638464533) (lf 31339638464533)) (node (lf 1071971074081079438) (lf 1135030264285593696) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 140203773485231) (lf 1130534364192292972) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 112163273670732) (lf 3557007381) (lf 3557007381)) (node (lf 516147) (lf 105565331456054) (lf 516147) (lf 516147)) (node (lf 9076770979996205891734) (lf 1130537656016338952) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023669) (lf 8707836055084459556872) (lf 2023669) (lf 2023669))) (node (node (lf 14832607389) (lf 963880277192015939) (lf 14832607389) (lf 14832607389)) (node (lf 97926681079912863791333380) (lf 109962706190408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15101321431) (lf 1098963531162615828) (lf 15101321431) (lf 15101321431)) (node (lf 3162383) (lf 9002983963562884136974) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 8707746009480191049784) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 7527091322972686172188) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 1135006070466052148) (lf 13758980235) (lf 13758980235)) (node (lf 16577847527) (lf 1062957274601717828) (lf 16577847527) (lf 16577847527))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 8707908156658962727000) (lf 1155085)) (node (lf 103915996881045) (lf 7527091324072197799966) (lf 103915996881045) (lf 103915996881045)) (node (lf 123709085556937) (lf 9298122895628379537484) (lf 123709085556937) (lf 123709085556937)) (node (lf 860241) (lf 7674485120582419595272) (lf 860241) (lf 860241))) (node (node (lf 2080563207) (lf 13087653972) (lf 2080563207) (lf 2080563207)) (node (lf 1400987) (lf 1008916278968844360) (lf 1400987) (lf 1400987)) (node (lf 14564384969) (lf 1130517865075179532) (lf 14564384969) (lf 14564384969)) (node (lf 1908953) (lf 8707529812508821061644) (lf 1908953) (lf 1908953))) (node (node (lf 15101075613) (lf 123158389325908) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 105565197287476) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585320401323098192) (lf 1130533258909286422) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3490079) (lf 9076689878363098628116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3277173) (lf 8781695115361749106744) (lf 10000375941)) (node (lf 130303739125901) (lf 9371864809538799108124) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871749) (lf 7896107283534492270646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1049465172316979368) (lf 1071965573368102982) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1171471) (lf 963857187447791646) (lf 1171471) (lf 1171471)) (node (lf 93696104730989123407855638) (lf 1134993975838146590) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1130480481410842632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329169461) (lf 9076473698983914684424) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870385950048390) (lf 1144013269854871604) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091053) (lf 12886327468) (lf 16980091053) (lf 16980091053)) (node (lf 2056415) (lf 882790748645785614) (lf 2056415) (lf 2056415)) (node (lf 16980549853) (lf 8707800028486463782924) (lf 16980549853) (lf 16980549853))) (node (node (lf 1315106070263537698) (lf 756691609286066204) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933703852103) (lf 109964049104968) (lf 48933703852103) (lf 48933703852103)) (node (lf 1876131) (lf 1130531060825522212) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 8707691947592964833302) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3359103) (lf 9002983993249698086980) (lf 4764917767)) (node (lf 1071961176664260774) (lf 963862689837924382) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027415751) (lf 109964048367688) (lf 14027415751) (lf 14027415751)) (node (lf 139104127639757) (lf 1044953871208480856) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 663567) (lf 13087604820) (lf 663567) (lf 663567)) (node (lf 1515577) (lf 98967724818484) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 891787497707888648) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975162455) (lf 7969876220142187741192) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1261056277933637640) (lf 12886237268) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1581245) (lf 105565331488822) (lf 1581245) (lf 1581245)) (node (lf 6241755165) (lf 747682760227078164) (lf 6241755165) (lf 6241755165)) (node (lf 2072801) (lf 7969669057857863204878) (lf 2072801) (lf 2072801))) (node (node (lf 8412526037914533249156) (lf 1134999475544096796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135164195684672269221896) (lf 1144026467216113740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 1044926383417786406) (lf 7852630117) (lf 7852630117)) (node (lf 3424585) (lf 9076861016248450646038) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 7674737338654227218470) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1135002774078980124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035209) (lf 963875885453852724) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047274567) (lf 1130537659237564472) (lf 7047274567) (lf 7047274567))) (node (node (lf 900812293645844612) (lf 105564056289308) (lf 8560262142076933308496) (lf 900812293645844612)) (node (lf 93089501971846011145191444) (lf 963865988372807710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 8265060189303468556360) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 1130538762238869612) (lf 16040911023) (lf 16040911023))) (node (node (lf 46732801187861) (lf 123156846370912) (lf 46732801187861) (lf 46732801187861)) (node (lf 1564861) (lf 1135007172930797622) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 698139315498287116) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023657) (lf 8707908112678497615880) (lf 2023657) (lf 2023657))) (node (node (lf 10551960965571011592206) (lf 1144024264971190339) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 112713432342661) (lf 1135019267827138636) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827031) (lf 747682760361295894) (lf 1827031) (lf 1827031)) (node (lf 3277079) (lf 7674521155976508391444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 8707755016679445807160) (lf 2483101701)) (node (lf 1044936279962452104) (lf 900825489059938332) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 9371909858729212428340) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1098986071620747332) (lf 16577781927) (lf 16577781927))) (node (node (lf 112710479093899) (lf 107213927727134) (lf 8781713147352444665944) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 900825489194156062) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 7718215763) (lf 9372081008709192351820) (lf 7718215763) (lf 7718215763)) (node (lf 16577896691) (lf 7674512142180183867400) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447049751) (lf 138551552753788) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 1135019267558703180) (lf 1548349) (lf 1548349)) (node (lf 761939) (lf 1130531059214909452) (lf 761939) (lf 761939)) (node (lf 1108019664322756792) (lf 7969669056758351577100) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 15033958558) (lf 139651063988308) (lf 15033958558) (lf 15033958558)) (node (lf 13490512007) (lf 963869287981432884) (lf 13490512007) (lf 13490512007)) (node (lf 15101305041) (lf 1130538756467507222) (lf 15101305041) (lf 15101305041)) (node (lf 3260709) (lf 9076734914359372414996) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 1062952877763674276) (lf 8265105201110486532124) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306960662733) (lf 918834385179476022) (lf 130306960662733) (lf 130306960662733)) (node (lf 7449960523) (lf 1130538759688732742) (lf 7449960523) (lf 7449960523))) (node (node (lf 10671480971) (lf 1134993975838007326) (lf 10671480971) (lf 10671480971)) (node (lf 101717107859607) (lf 9371909846634584522782) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726246480931749908) (lf 1130484879457419272) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 112434676543674628493180980) (lf 7674593206973476683784) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3825393685) (lf 100061195821110) (lf 3825393685) (lf 3825393685)) (node (lf 8523341879) (lf 123156980662368) (lf 8523341879) (lf 8523341879)) (node (lf 1728667) (lf 1130517865209397262) (lf 1728667) (lf 1728667)) (node (lf 14093884496544902529086) (lf 8781695091172493295628) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 99517413531813) (lf 7526983236581629083676) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933166964745) (lf 123158188638304) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892515) (lf 1130534359360454692) (lf 1892515) (lf 1892515)) (node (lf 3522875) (lf 8560172038198548529174) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 9076843027138708570180) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 95669055635486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040730823) (lf 1144024269400817736) (lf 16040730823) (lf 16040730823)) (node (lf 139104127590573) (lf 1130533263338471512) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 663561) (lf 139651064332414) (lf 663561) (lf 663561)) (node (lf 101717107974313) (lf 112161864351820) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804250415303) (lf 1130517864806744072) (lf 135804250415303) (lf 135804250415303)) (node (lf 13798700558169410289718) (lf 7674737322161552801800) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1302683) (lf 117660831973462) (lf 1302683) (lf 1302683)) (node (lf 581699) (lf 963870387358842934) (lf 581699) (lf 581699)) (node (lf 15101304989) (lf 1130511268542185492) (lf 15101304989) (lf 15101304989)) (node (lf 139654889996480) (lf 7231862345302922264590) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1324114369164140578) (lf 819749700650844188) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 128106595147973) (lf 1008923975952891990) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564517) (lf 1130534359494672422) (lf 7852564517) (lf 7852564517)) (node (lf 3293515) (lf 7305793448880598712356) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3539291) (lf 8707800042780114944038) (lf 1138823)) (node (lf 101716168335497) (lf 7527082315773431414812) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 7896107282434980642868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449927719) (lf 1130512371275055172) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 900827138327379996) (lf 9076770976141740277840) (lf 1006739467)) (node (lf 101716973740181) (lf 6715425577628246376478) (lf 101716973740181) (lf 101716973740181)) (node (lf 663629) (lf 1144024264971288648) (lf 663629) (lf 663629)) (node (lf 7449976913) (lf 5460866824533992112136) (lf 7449976913) (lf 7449976913))) (node (node (lf 810733704834072708) (lf 139651064365182) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056381) (lf 12886278228) (lf 2056381) (lf 2056381)) (node (lf 6510288983) (lf 747682759690207244) (lf 6510288983) (lf 6510288983)) (node (lf 16577798329) (lf 9076861008551869251592) (lf 16577798329) (lf 16577798329))) (node (node (lf 12819095703) (lf 963882483530252364) (lf 12819095703) (lf 12819095703)) (node (lf 8412634141899923931268) (lf 138550008840276) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826975) (lf 1130511268676403222) (lf 1826975) (lf 1826975)) (node (lf 3440925) (lf 7674674278363839266836) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 8707800052675719594040) (lf 4630618117)) (node (lf 11611234443) (lf 1008911880117026844) (lf 11611234443) (lf 11611234443)) (node (lf 44535388872717) (lf 900825490804768822) (lf 44535388872717) (lf 44535388872717)) (node (lf 1621353597059760200) (lf 1130517868967493702) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 112711552835717) (lf 878301993499017246) (lf 9076861061328427384936) (lf 112711552835717)) (node (lf 1499191) (lf 1008911880251244574) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 1135030259721961556) (lf 16309182611) (lf 16309182611)) (node (lf 16577880243) (lf 8781316786604770230280) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145171) (lf 107215270084660) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 138549740404820) (lf 12953559221) (lf 12953559221)) (node (lf 104576584825608356753915930) (lf 1130537656284774412) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089211) (lf 8560027917512914272268) (lf 2089211) (lf 2089211))) (node (node (lf 352291) (lf 1144031966183538774) (lf 352291) (lf 352291)) (node (lf 14430036103) (lf 105565331505206) (lf 14430036103) (lf 14430036103)) (node (lf 1843417) (lf 882795697320525860) (lf 1843417) (lf 1843417)) (node (lf 3211559) (lf 9076861015148939018260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 7969930296323065118788) (lf 1006706695)) (node (lf 1062952877763625100) (lf 9371954881531346681884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 1135007169977679926) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726059) (lf 1130531063778312272) (lf 15906726059) (lf 15906726059))) (node (node (lf 11745222791) (lf 11544101027) (lf 11745222791) (lf 11745222791)) (node (lf 105015642742935) (lf 98967590600756) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106488855) (lf 1130493675550572552) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 7674674271766769500168) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155863) (lf 1008913531129298998) (lf 5973155863) (lf 5973155863)) (node (lf 12953575583) (lf 105565197271092) (lf 12953575583) (lf 12953575583)) (node (lf 1810525) (lf 1130531059349127182) (lf 1810525) (lf 1810525)) (node (lf 17114783983) (lf 7674512145478718750734) (lf 17114783983) (lf 17114783983))) (node (node (lf 125906229469349) (lf 95668787183644) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120437257) (lf 963880283097710664) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 882796796832153638) (lf 1990851) (lf 1990851)) (node (lf 3195205) (lf 9076689879462610255894) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 734173611149213724) (lf 8560226107782356140102) (lf 13355835527)) (node (lf 12282405043) (lf 900814494077878302) (lf 12282405043) (lf 12282405043)) (node (lf 16040730767) (lf 1144026468424073292) (lf 16040730767) (lf 16040730767)) (node (lf 1135037413930598572) (lf 1062977065811017832) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 107214464712756) (lf 12013707411) (lf 12013707411)) (node (lf 12416639145) (lf 139649655046270) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 1130522262853320712) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783927) (lf 9002902895471056437256) (lf 17114783927) (lf 17114783927))) (node (node (lf 10478020865789331144716) (lf 138551351337084) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1630403) (lf 109964049088584) (lf 1630403) (lf 1630403)) (node (lf 1135030266232406172) (lf 1130517865612050452) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3318163) (lf 8560027918612425900046) (lf 3318163) (lf 3318163))) (node (node (lf 96218610196615) (lf 94568469659676) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614601) (lf 1144037462332391520) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241477) (lf 1130511270958104632) (lf 15638241477) (lf 15638241477)) (node (lf 3490125) (lf 7969885242734605287460) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3440993) (lf 9076861025044543668262) (lf 1204363)) (node (lf 128105521160357) (lf 9297969746852769595420) (lf 128105521160357) (lf 128105521160357)) (node (lf 1663051) (lf 8265060178308352278580) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 972885282054144068) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 963856087936163868) (lf 9076843033735778336848) (lf 13624254603)) (node (lf 103916265447573) (lf 9297969747952281223198) (lf 103916265447573) (lf 103916265447573)) (node (lf 794705) (lf 9372081006510169096264) (lf 794705) (lf 794705)) (node (lf 909393) (lf 7969624018563054534664) (lf 909393) (lf 909393))) (node (node (lf 810733704834072708) (lf 13087801518) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 2056383) (lf 139650863005822) (lf 2056383) (lf 2056383)) (node (lf 5973385289) (lf 882790748511567884) (lf 5973385289) (lf 5973385289)) (node (lf 2007225) (lf 7969633027961332547596) (lf 2007225) (lf 2007225))) (node (node (lf 8191210140077751713934) (lf 1144026468625399884) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56630687899719) (lf 1144031964640034902) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 1130522263792844822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 7674728321559367811092) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 8707836081472738623544) (lf 9463472261)) (node (lf 15771984011) (lf 9371846795140289593372) (lf 15771984011) (lf 15771984011)) (node (lf 100344237589254090412032012) (lf 1008911881861857334) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638241481) (lf 1044943975603830854) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 900827138461597726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424767508503) (lf 7896125284738862252062) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 9371954913417183887446) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 7674521149379438624776) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145159) (lf 1008905279020490804) (lf 118209782145159) (lf 118209782145159)) (node (lf 12685058221) (lf 1144037461929738336) (lf 12685058221) (lf 12685058221)) (node (lf 2056413) (lf 1130493675953225742) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347548) (lf 7674728317161321299980) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 1144037459110920259) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 963870387493060662) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892581) (lf 936838892849070116) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 7674593214670058078230) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 9002947964452679057476) (lf 1543626759)) (node (lf 131404458746023) (lf 819747501761806366) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 9298167919530025418806) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1130534362313244752) (lf 1941613) (lf 1941613))) (node (node (lf 122893) (lf 13087801512) (lf 122893) (lf 122893)) (node (lf 9076653869361651925142) (lf 117659288272982) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 1130504670667014152) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135041812513980596) (lf 8781478916191355863048) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5973155849) (lf 109964048269379) (lf 5973155849) (lf 5973155849)) (node (lf 12819226783) (lf 963869287847215156) (lf 12819226783) (lf 12819226783)) (node (lf 6510321693) (lf 1130534357884059662) (lf 6510321693) (lf 6510321693)) (node (lf 17114833089) (lf 6789077437138304417806) (lf 17114833089) (lf 17114833089))) (node (node (lf 125905692565637) (lf 900812294920405020) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333810761) (lf 112161863663692) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315726437) (lf 936839992360697894) (lf 7315726437) (lf 7315726437)) (node (lf 3211591) (lf 9076734915458884042774) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7305658333200028598407) (lf 94568940011548) (lf 8560262136579375169606) (lf 7305658333200028598407)) (node (lf 16308953267) (lf 1008900885134966814) (lf 16308953267) (lf 16308953267)) (node (lf 14966907023) (lf 139650862661716) (lf 14966907023) (lf 14966907023)) (node (lf 1957999) (lf 1130537662458789992) (lf 1957999) (lf 1957999))) (node (node (lf 14161436819) (lf 109962706837576) (lf 14161436819) (lf 14161436819)) (node (lf 12953526441) (lf 918833291304992820) (lf 12953526441) (lf 12953526441)) (node (lf 135804116066455) (lf 1130533257969762312) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204310421719) (lf 8707800026287440527368) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10537312397) (lf 139651064529022) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 123158188621920) (lf 46734412161093) (lf 46734412161093)) (node (lf 6510338079) (lf 1130531059751780372) (lf 6510338079) (lf 6510338079)) (node (lf 3449251) (lf 7969822180245194080270) (lf 3449251) (lf 3449251))) (node (node (lf 127004935774343) (lf 1144008873822109724) (lf 127004935774343) (lf 127004935774343)) (node (lf 119311039013061) (lf 819754093865517108) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676901) (lf 1130517868027969592) (lf 15906676901) (lf 15906676901)) (node (lf 3391829) (lf 8781587017975575740452) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 548871) (lf 3424599) (lf 7674674288259443916838) (lf 548871)) (node (lf 8486322024707362447522) (lf 95667981287452) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 900825490670551092) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 1130533261190987832) (lf 1892455) (lf 1892455))) (node (node (lf 92368171745412) (lf 810733699330375708) (lf 9076843028238220197958) (lf 92368171745412)) (node (lf 64325255864357) (lf 105564794503198) (lf 64325255864357) (lf 64325255864357)) (node (lf 1071978771065159822) (lf 1144037463540351072) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 1099008061853302892) (lf 16040943791) (lf 16040943791))) (node (node (lf 5704491029) (lf 13087637588) (lf 5704491029) (lf 5704491029)) (node (lf 516123) (lf 900819992307105846) (lf 516123) (lf 516123)) (node (lf 9076798002144061472918) (lf 1107970729612066824) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577896681) (lf 8781623031379431981064) (lf 16577896681) (lf 16577896681))) (node (node (lf 121506572181645) (lf 963880284506996808) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681115941660810297348) (lf 1008916279237279816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843423) (lf 1130537656821645332) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 9076770939857856561166) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3162467) (lf 9076680890955053170744) (lf 1089541)) (node (lf 1044928033423917192) (lf 819740899725983772) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 1144013269855010868) (lf 1925323) (lf 1925323)) (node (lf 16040911047) (lf 1130533261996294212) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 1144003926019784732) (lf 8781695132953935151192) (lf 42333143932939)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 123159329734856) (lf 9371909871923351961676) (lf 123159329734856) (lf 123159329734856)) (node (lf 1657385143260479568) (lf 7969633025762309292040) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 3691241495) (lf 117660831826006) (lf 3691241495) (lf 3691241495)) (node (lf 2056363) (lf 1135017068535447624) (lf 2056363) (lf 2056363)) (node (lf 15101272265) (lf 972862741059141644) (lf 15101272265) (lf 15101272265)) (node (lf 1908921) (lf 9076464693983683182604) (lf 1908921) (lf 1908921))) (node (node (lf 12886196380) (lf 138546787287107) (lf 12886196380) (lf 12886196380)) (node (lf 12027736550504384708614) (lf 900818893198131252) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321425) (lf 1130534358420930582) (lf 15101321425) (lf 15101321425)) (node (lf 3522847) (lf 7969930269934786052116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3309941) (lf 9076861034940148318264) (lf 11074117765)) (node (lf 130304812884133) (lf 1008892084881096732) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 8265042165009354391606) (lf 112713566560397) (lf 112713566560397)) (node (lf 1925227) (lf 1130534361642156102) (lf 1925227) (lf 1925227))) (node (node (lf 2080497675) (lf 963877533244899358) (lf 2080497675) (lf 2080497675)) (node (lf 93696104703966975552176150) (lf 1144001175227105310) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 698136016694919176) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13724936101522781798484) (lf 7674584199774221926408) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 963870386419851398) (lf 105565330628662) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16980091037) (lf 112161864384588) (lf 16980091037) (lf 16980091037)) (node (lf 1826971) (lf 891797947900542990) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 8781587004781436207116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1315106069256880132) (lf 774706007795548188) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729796874311) (lf 112163072360524) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925351) (lf 1062939682415673380) (lf 1925351) (lf 1925351)) (node (lf 3277113) (lf 9076626829067826954262) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 9076770969544670511172) (lf 4765048839)) (node (lf 1071952929991475342) (lf 1008898686111711262) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16040730827) (lf 963880284305670216) (lf 16040730827) (lf 16040730827)) (node (lf 139104127639725) (lf 1130531064315183192) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 106505) (lf 117660831776854) (lf 106505) (lf 106505)) (node (lf 3825655861) (lf 100067236446262) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 891797947497889800) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975162423) (lf 8560172030501967134728) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 237595) (lf 12885590083) (lf 237595) (lf 237595)) (node (lf 1581241) (lf 900819992575541302) (lf 1581241) (lf 1581241)) (node (lf 8389369885) (lf 1130494775867523092) (lf 8389369885) (lf 8389369885)) (node (lf 2072769) (lf 9076473702282449567758) (lf 2072769) (lf 2072769))) (node (node (lf 8412526040113556504708) (lf 1144006674798854172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99135754527527676485877768) (lf 123156980039764) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 1130531060959739942) (lf 7315693637) (lf 7315693637)) (node (lf 3457353) (lf 7674593222366639472676) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 7969885243834116915238) (lf 1204357)) (node (lf 101716168335525) (lf 1144009973333737500) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107668906121) (lf 1008911881727639604) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274535) (lf 1130538758749208632) (lf 7047274535) (lf 7047274535))) (node (node (lf 109962438189190) (lf 105563585798172) (lf 8707836094666878156880) (lf 109962438189190)) (node (lf 93091568025198314593337364) (lf 1008901984646594590) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 963880277192114248) (lf 5436448841) (lf 5436448841)) (node (lf 17114718383) (lf 1130537662861443182) (lf 17114718383) (lf 17114718383))) (node (node (lf 83418980840616371454885892) (lf 123156845822019) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548467) (lf 1144014372185554998) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 1130484879725854732) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023641) (lf 9003056017858387312648) (lf 2023641) (lf 2023641))) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125907571875973) (lf 1144026467081896012) (lf 125907571875973) (lf 125907571875973)) (node (lf 17114587351) (lf 1130494776001740822) (lf 17114587351) (lf 17114587351)) (node (lf 3424537) (lf 7969669061156398088212) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 9076689898154307928120) (lf 4630585349)) (node (lf 1400875) (lf 918839887569453084) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 9298167918430513791028) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1130537660042870852) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552835723) (lf 107214061944862) (lf 9076861052532334362712) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 918839887703670814) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 1008923970718318676) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 7969660047360073564168) (lf 16443662547) (lf 16443662547))) (node (node (lf 84023517546408279781031942) (lf 139651064381566) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074909) (lf 1144026466813460556) (lf 4094074909) (lf 4094074909)) (node (lf 778323) (lf 1062934733606715404) (lf 778323) (lf 778323)) (node (lf 1024123) (lf 8707538819708075819020) (lf 1024123) (lf 1024123))) (node (node (lf 15033958556) (lf 1008923977362178134) (lf 15033958556) (lf 15033958556)) (node (lf 127008023060679) (lf 1008905284255219764) (lf 127008023060679) (lf 127008023060679)) (node (lf 1843421) (lf 747687708499165220) (lf 1843421) (lf 1843421)) (node (lf 3309861) (lf 8707836061681529323540) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221798021) (lf 3309943) (lf 8707755023276515573828) (lf 13221798021)) (node (lf 1062944631225090188) (lf 9298122869240100470812) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 121510062301325) (lf 9298077847537477845046) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449960491) (lf 972891879123910736) (lf 7449960491) (lf 7449960491))) (node (node (lf 11745222795) (lf 1135014319085289502) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669479) (lf 9298167906335885885470) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762974726248130400518164) (lf 698140414741495816) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549875) (lf 7969741112153366380552) (lf 16980549875) (lf 16980549875))) (node (node (lf 5972877333) (lf 107214598209590) (lf 5972877333) (lf 5972877333)) (node (lf 8523341855) (lf 138550143451260) (lf 8523341855) (lf 8523341855)) (node (lf 2056395) (lf 972862741193359374) (lf 2056395) (lf 2056395)) (node (lf 14093884496544902398014) (lf 9076861010750892507148) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 95119098552453) (lf 711654508668895260) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729259986953) (lf 138551351427196) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990891) (lf 1130537657895387172) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 9076680872263355498518) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 112163272884259) (lf 9076861041537218084932) (lf 13355786375)) (node (lf 1466419) (lf 810742501530304542) (lf 1466419) (lf 1466419)) (node (lf 14027382927) (lf 112163071623244) (lf 14027382927) (lf 14027382927)) (node (lf 130307497500845) (lf 1130534362850115672) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1225023080049508360) (lf 11678351395) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12416639157) (lf 11678318676) (lf 12416639157) (lf 12416639157)) (node (lf 119311441649815) (lf 972852292208517128) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 7969885227341442498568) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269907) (lf 123158188548192) (lf 1269907) (lf 1269907)) (node (lf 614467) (lf 1008906383632629814) (lf 614467) (lf 614467)) (node (lf 16980353229) (lf 891797948303196180) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 7305649321597894688782) (lf 3162371) (lf 3162371))) (node (node (lf 1324114368157466630) (lf 105564660269084) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 110514274869385) (lf 1135024765519495254) (lf 110514274869385) (lf 110514274869385)) (node (lf 6778560549) (lf 1130537658029604902) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 7674728330355460833316) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 9002947947960004640806) (lf 1204359)) (node (lf 128105521160359) (lf 810733700471226396) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 8265042163909842763828) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7986798663) (lf 936856485035114564) (lf 7986798663) (lf 7986798663))) (node (node (lf 5033271307) (lf 918841536836894748) (lf 8707908152260916215888) (lf 5033271307)) (node (lf 99517816152213) (lf 7527082316872943042590) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 8265105225299742343240) (lf 6510223433) (lf 6510223433)) (node (lf 909421) (lf 5534653800828964536328) (lf 909421) (lf 909421))) (node (node (lf 85771907383428) (lf 107214464729140) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564851) (lf 117660630450262) (lf 1564851) (lf 1564851)) (node (lf 5973401673) (lf 1130494775330652172) (lf 5973401673) (lf 5973401673)) (node (lf 16577667257) (lf 6051171644292049518604) (lf 16577667257) (lf 16577667257))) (node (node (lf 14966579351) (lf 1008918477656555596) (lf 14966579351) (lf 14966579351)) (node (lf 1026930679425286276) (lf 139649520484436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17114587295) (lf 1130512368188047382) (lf 17114587295) (lf 17114587295)) (node (lf 3473693) (lf 7969822183543728963604) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 8781587028970692018232) (lf 2483200005)) (node (lf 15772000427) (lf 1135012669683630108) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162573) (lf 918839889314283574) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638257865) (lf 972886377069330459) (lf 15638257865) (lf 15638257865))) (node (node (lf 112711552966797) (lf 105563720015902) (lf 9076870070726705397868) (lf 112711552966797)) (node (lf 65424767508531) (lf 1135012669817847838) (lf 65424767508531) (lf 65424767508531)) (node (lf 1089988771729391762) (lf 1144037459110920276) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16309182643) (lf 9076464691784659927048) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985488007) (lf 918841538447507508) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953559213) (lf 1135024765116842070) (lf 12953559213) (lf 12953559213)) (node (lf 1827037) (lf 698139315632504846) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 7674674273965792755724) (lf 2056435) (lf 2056435))) (node (node (lf 417827) (lf 1135030262339436640) (lf 417827) (lf 417827)) (node (lf 127008023044231) (lf 900819992709759030) (lf 127008023044231) (lf 127008023044231)) (node (lf 1843409) (lf 1130511269615927332) (lf 1843409) (lf 1843409)) (node (lf 3260711) (lf 7674584207470803320854) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 8560226106682844512324) (lf 1543577607)) (node (lf 96218744414351) (lf 9372080982320913285148) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 1144014369366638646) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 1062963871671484496) (lf 16040943819) (lf 16040943819))) (node (node (lf 11745353871) (lf 13087637672) (lf 11745353871) (lf 11745353871)) (node (lf 135801968320663) (lf 12886311080) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426915254295) (lf 747682759421771784) (lf 65426915254295) (lf 65426915254295)) (node (lf 16980549813) (lf 7969822176946659196936) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825377289) (lf 1135007169977540662) (lf 3825377289) (lf 3825377289)) (node (lf 12819292335) (lf 900818893063913524) (lf 12819292335) (lf 12819292335)) (node (lf 6510321749) (lf 1062934733740933134) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 7969660050658608447502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130181) (lf 810740302372831260) (lf 125905424130181) (lf 125905424130181)) (node (lf 57730333745221) (lf 1008916279371497544) (lf 57730333745221) (lf 57730333745221)) (node (lf 1597603) (lf 1130511269750145062) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 7969930271034297679894) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 711654507528044572) (lf 8707800060372300988486) (lf 11208417415)) (node (lf 12148170899) (lf 918828892587393054) (lf 12148170899) (lf 12148170899)) (node (lf 16040681671) (lf 117660629778516) (lf 16040681671) (lf 16040681671)) (node (lf 1067481769849749676) (lf 1130533264412213352) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 14161191059) (lf 12886311075) (lf 14161191059) (lf 14161191059)) (node (lf 106115288703145) (lf 819754099502661684) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164759) (lf 1044920334828765192) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 9076689871766028861448) (lf 16577781975) (lf 16577781975))) (node (node (lf 10478164980977407000588) (lf 138551351017539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1663171) (lf 112163072344140) (lf 1663171) (lf 1663171)) (node (lf 1826911) (lf 972862741596012564) (lf 1826911) (lf 1826911)) (node (lf 3326211) (lf 8781388847497343172622) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 963864888726962204) (lf 127005338443943) (lf 127005338443943)) (node (lf 128107668906183) (lf 1144052855495180412) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241445) (lf 891813891691561016) (lf 15638241445) (lf 15638241445)) (node (lf 3195219) (lf 7969930278730879074340) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1335435) (lf 3473761) (lf 7305793459875714990136) (lf 1335435)) (node (lf 128104447385737) (lf 9371756723147742019612) (lf 128104447385737) (lf 128104447385737)) (node (lf 12175328511995280900106) (lf 9298077846437966217268) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 16577798375) (lf 1130522266879852612) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 963877533110681628) (lf 8781713142954398154832) (lf 11476787339)) (node (lf 101716973625493) (lf 9371756724247253647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 963882476215369804) (lf 14027432137) (lf 14027432137)) (node (lf 7315726417) (lf 5460875831733246869512) (lf 7315726417) (lf 7315726417))) (node (node (lf 98966516703364) (lf 109962841055304) (lf 98966516703364) (lf 98966516703364)) (node (lf 1466539) (lf 918844286421270600) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 891797947766325260) (lf 6510288969) (lf 6510288969)) (node (lf 16443580633) (lf 5534689831825006821388) (lf 16443580633) (lf 16443580633))) (node (node (lf 12953313437) (lf 117653516222531) (lf 12953313437) (lf 12953313437)) (node (lf 47833655336967) (lf 1135030262943416416) (lf 47833655336967) (lf 47833655336967)) (node (lf 1585320401457348696) (lf 1044920335768289302) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 7969876226739257507860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 8781623057767711047736) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 918820091528314908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344827939109294114947084) (lf 1135012671428460598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638241449) (lf 1130531063107223622) (lf 15638241449) (lf 15638241449))) (node (node (lf 918828892453707914) (lf 918841536971112478) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65425170161703) (lf 9298077834343338311710) (lf 65425170161703) (lf 65425170161703)) (node (lf 48933972254741) (lf 9372081014206750490710) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415221) (lf 7969669054559328321544) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 819742003734659206) (lf 1008913530995081268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685058205) (lf 1144052855092527228) (lf 12685058205) (lf 12685058205)) (node (lf 1810587) (lf 747682759824424974) (lf 1810587) (lf 1810587)) (node (lf 14020088513050675216444) (lf 7969876222341210996748) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1466531) (lf 1144037463741677664) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 1008906383766847542) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 1130517866685792292) (lf 1925349) (lf 1925349)) (node (lf 3424565) (lf 7305739397988488773654) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 9076734940747651481668) (lf 2617368583)) (node (lf 131403384938639) (lf 105564391850014) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 9371954895824997842998) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8389501035) (lf 1130537660848177232) (lf 8389501035) (lf 8389501035))) (node (node (lf 5435940877) (lf 109964250382408) (lf 5435940877) (lf 5435940877)) (node (lf 9076626847213796245654) (lf 123156846411872) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151174) (lf 882780298318929928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 9076626821371245559816) (lf 2023543) (lf 2023543))) (node (node (lf 1261038683465875464) (lf 109964250579016) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 17114325167) (lf 1008905284121002036) (lf 17114325167) (lf 17114325167)) (node (lf 8389369941) (lf 1130538755930636302) (lf 8389369941) (lf 8389369941)) (node (lf 2089185) (lf 7231799294908138962958) (lf 2089185) (lf 2089185))) (node (node (lf 125906229436549) (lf 918826693429919772) (lf 125906229436549) (lf 125906229436549)) (node (lf 48933703852041) (lf 963882482120966220) (lf 48933703852041) (lf 48933703852041)) (node (lf 7852597349) (lf 1130517866820010022) (lf 7852597349) (lf 7852597349)) (node (lf 3260743) (lf 8560262110191096102934) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 107213927710748) (lf 8707836089169320017990) (lf 1122313)) (node (lf 16308920467) (lf 1135001674701570078) (lf 16308920467) (lf 16308920467)) (node (lf 16040648847) (lf 1008923977160851542) (lf 16040648847) (lf 16040648847)) (node (lf 8523735147) (lf 1108013062084804712) (lf 8523735147) (lf 8523735147))) (node (node (lf 7748434236364146507923) (lf 109964250415176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864792845495992488) (lf 1008905283852566580) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 9076798002144061571270) (lf 1071941932593037320) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310323415) (lf 9002947931467330224136) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14832345237) (lf 918844288233209928) (lf 14832345237) (lf 14832345237)) (node (lf 55531042054213) (lf 138551351410812) (lf 55531042054213) (lf 55531042054213)) (node (lf 8523604055) (lf 1062934734143586324) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7969885230639977381902) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360903) (lf 810743600907714588) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035269) (lf 7896026217641687826484) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547845) (lf 972878684984377400) (lf 16443547845) (lf 16443547845)) (node (lf 3424597) (lf 9002947946860493013028) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 7674728331454972461094) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 963865988238589980) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107668971721) (lf 918839889180065844) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 1071957876786708536) (lf 7449944167) (lf 7449944167))) (node (node (lf 109960357789828) (lf 819740898585133084) (lf 9076861042636729712710) (lf 109960357789828)) (node (lf 64325255864341) (lf 918829992099020830) (lf 64325255864341) (lf 64325255864341)) (node (lf 1071978771065127054) (lf 1144052856703139964) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114718439) (lf 1130537662727225452) (lf 17114718439) (lf 17114718439))) (node (node (lf 5704687637) (lf 117660831809622) (lf 5704687637) (lf 5704687637)) (node (lf 1007679) (lf 100066833104950) (lf 1007679) (lf 1007679)) (node (lf 9076798001593970114710) (lf 1130538755527983112) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577896665) (lf 9002983960264349253640) (lf 16577896665) (lf 16577896665))) (node (node (lf 8117414155484147122316) (lf 1008916280780783688) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681115943859833552900) (lf 112161729445964) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17114603743) (lf 1130538756333289492) (lf 17114603743) (lf 17114603743)) (node (lf 3522833) (lf 9076861011850404134926) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3195235) (lf 7674737348549831868472) (lf 872488965)) (node (lf 8560118005452542083208) (lf 8264961085922410414108) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663115) (lf 8265105214304626065460) (lf 1663115) (lf 1663115)) (node (lf 16040911015) (lf 1071964473856475204) (lf 16040911015) (lf 16040911015))) (node (node (lf 5167620109) (lf 1144000075715338268) (lf 9003056061838852423768) (lf 5167620109)) (node (lf 6936804533563976614036) (lf 9297978755151535980574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728595) (lf 9298167931624653324364) (lf 1728595) (lf 1728595)) (node (lf 7986913395) (lf 5534689829625983565832) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 123158389964896) (lf 5838725143) (lf 5838725143)) (node (lf 2056347) (lf 1144024267790205000) (lf 2056347) (lf 2056347)) (node (lf 123159866687688) (lf 1130522263121756172) (lf 123159866687688) (lf 123159866687688)) (node (lf 1777849) (lf 6789077436038792790028) (lf 1777849) (lf 1777849))) (node (node (lf 15033680028) (lf 138551552344148) (lf 15033680028) (lf 15033680028)) (node (lf 14430052551) (lf 918833291707646004) (lf 14430052551) (lf 14430052551)) (node (lf 1843423) (lf 1130537656955863062) (lf 1843423) (lf 1843423)) (node (lf 3178789) (lf 8560226080294565445652) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 7674737355146901635140) (lf 13221601413)) (node (lf 130303739076749) (lf 1134992876326518812) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323589) (lf 9298059833138968330294) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449976939) (lf 1130537660177088582) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215988393071165446) (lf 1008893184392585246) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 93696104730989123407757334) (lf 8265105202209998159902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1130481580922486792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798452) (lf 7969732104954111623176) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026205551422750854) (lf 107215270101046) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564735) (lf 11678351444) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1130512367651176462) (lf 1728715) (lf 1728715)) (node (lf 2089087) (lf 8707836057283482812428) (lf 2089087) (lf 2089087))) (node (node (lf 10773348927598900822020) (lf 783713207050289180) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535120453641) (lf 12886327380) (lf 44535120453641) (lf 44535120453641)) (node (lf 1990887) (lf 1130533259848810532) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 7674728322658879438870) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3408255) (lf 8707908145663846449220) (lf 9597689991)) (node (lf 1071961176664260750) (lf 1134999475678314526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027415695) (lf 1008916280579457096) (lf 14027415695) (lf 14027415695)) (node (lf 130307900154029) (lf 1062968266563715099) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5435924489) (lf 123158389915744) (lf 5435924489) (lf 5435924489)) (node (lf 171527639580724) (lf 12886327464) (lf 171527639580724) (lf 171527639580724)) (node (lf 122610110881991) (lf 1130512367248523272) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975031351) (lf 8707745983091911983112) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 253979) (lf 13087801428) (lf 253979) (lf 253979)) (node (lf 1597507) (lf 918834391085056054) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 1130504671472320532) (lf 15101305037) (lf 15101305037)) (node (lf 16980385985) (lf 6125057700878335901710) (lf 16980385985) (lf 16980385985))) (node (node (lf 1368103) (lf 95669055619100) (lf 1368103) (lf 1368103)) (node (lf 114912455614661) (lf 138550143058004) (lf 114912455614661) (lf 114912455614661)) (node (lf 7315693605) (lf 1062940781927301158) (lf 7315693605) (lf 7315693605)) (node (lf 3195211) (lf 7674674287159932289060) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7969930279830390702118) (lf 1335429)) (node (lf 92919941079177) (lf 6715425576528734748700) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1135012671294242868) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7986864231) (lf 891820483057057819) (lf 7986864231) (lf 7986864231))) (node (node (lf 109962438189188) (lf 107215269888028) (lf 8781623070961850581072) (lf 109962438189188)) (node (lf 93091568025196665124454420) (lf 1135002774213197854) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223437) (lf 1008916274136907848) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 1130538762775740532) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 99516339626131) (lf 123158389948512) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548459) (lf 109964049055816) (lf 1548459) (lf 1548459)) (node (lf 5973401685) (lf 698140415009931276) (lf 5973401685) (lf 5973401685)) (node (lf 2023609) (lf 9076842994153359736840) (lf 2023609) (lf 2023609))) (node (node (lf 10551960982613777399822) (lf 112155823800355) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026932878649893058) (lf 117659287601236) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 14967038111) (lf 1130504671606538262) (lf 14967038111) (lf 14967038111)) (node (lf 3375389) (lf 7674584206371291693076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 7969930289725995352120) (lf 1409392645)) (node (lf 1342130965958639626) (lf 105563585937436) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551710733) (lf 9371954894725486215220) (lf 59928551710733) (lf 59928551710733)) (node (lf 9076870068535266164902) (lf 1130538759554515012) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 95118293049477) (lf 810734798842003486) (lf 9076870059731589120088) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 105563720155166) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 1135024762163740756) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 8559955857719852957704) (lf 16443662515) (lf 16443662515))) (node (node (lf 100615985488019) (lf 105565197197364) (lf 100615985488019) (lf 100615985488019)) (node (lf 8389107765) (lf 117659019165780) (lf 8389107765) (lf 8389107765)) (node (lf 778315) (lf 1071941932861472780) (lf 778315) (lf 778315)) (node (lf 1040507) (lf 7305649320498383061004) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1135024766928781398) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 1135006073821823028) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101272273) (lf 1130494776941264932) (lf 15101272273) (lf 15101272273)) (node (lf 3326245) (lf 8781623037976501747732) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7231862348606289805445) (lf 3342711) (lf 9002902928456405270596) (lf 7231862348606289805445)) (node (lf 1062952877763674252) (lf 9371909845535072895004) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 9371864823832450269238) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040960235) (lf 1130522267685158992) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 1144001175226966046) (lf 96217938911367) (lf 96217938911367)) (node (lf 100617327796375) (lf 9372080983420424912926) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761367) (lf 1130485978969063432) (lf 1761367) (lf 1761367)) (node (lf 16443662517) (lf 7231952413996934955016) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825393673) (lf 963877534855512118) (lf 3825393673) (lf 3825393673)) (node (lf 12953575607) (lf 139649655079038) (lf 12953575607) (lf 12953575607)) (node (lf 1663131) (lf 1130522263255973902) (lf 1663131) (lf 1663131)) (node (lf 14093884496544365527102) (lf 6051198666989325418510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 125905692598437) (lf 9297870667660967264284) (lf 125905692598437) (lf 125905692598437)) (node (lf 48933703852101) (lf 139650863054974) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925315) (lf 1130538757407031332) (lf 1925315) (lf 1925315)) (node (lf 3547567) (lf 7674737329858134196246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 13086916643) (lf 9076870048736472842308) (lf 10134610055)) (node (lf 3691421747) (lf 819749700785061918) (lf 3691421747) (lf 3691421747)) (node (lf 16040845521) (lf 963882483328925772) (lf 16040845521) (lf 16040845521)) (node (lf 139104127393965) (lf 1130537661385048152) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1543675923) (lf 11678351523) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719529) (lf 123156980629600) (lf 106115288719529) (lf 106115288719529)) (node (lf 135804250415255) (lf 972862740790706184) (lf 135804250415255) (lf 135804250415255)) (node (lf 16577880247) (lf 8560181037701221892104) (lf 16577880247) (lf 16577880247))) (node (node (lf 1269899) (lf 123158187999299) (lf 1269899) (lf 1269899)) (node (lf 680003) (lf 1135007173199233078) (lf 680003) (lf 680003)) (node (lf 14832738461) (lf 1130512368053829652) (lf 14832738461) (lf 14832738461)) (node (lf 3187075) (lf 7674584203072756809742) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 900814493943660572) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 119311039013063) (lf 1144031964774252630) (lf 119311039013063) (lf 119311039013063)) (node (lf 15906709733) (lf 1130538757541249062) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 7969876235535350530084) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3375457) (lf 9076734924254977064998) (lf 1335431)) (node (lf 128104447402121) (lf 7896017197248293535772) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 9371846808334429126708) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986798631) (lf 1130517868833275972) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 85767544659996) (lf 8781695128555888640080) (lf 9597722763)) (node (lf 134702322573477) (lf 7896017198347805163550) (lf 134702322573477) (lf 134702322573477)) (node (lf 6510223433) (lf 9298167929425630068808) (lf 6510223433) (lf 6510223433)) (node (lf 7449944145) (lf 6789032397843495747592) (lf 7449944145) (lf 7449944145))) (node (node (lf 98966516703378) (lf 12886327459) (lf 98966516703378) (lf 98966516703378)) (node (lf 1564843) (lf 123158188589152) (lf 1564843) (lf 1564843)) (node (lf 53332287332425) (lf 828747552983023628) (lf 53332287332425) (lf 53332287332425)) (node (lf 2007273) (lf 6789041407241773760524) (lf 2007273) (lf 2007273))) (node (node (lf 12819095695) (lf 1008918479804039244) (lf 12819095695) (lf 12819095695)) (node (lf 1026932878448541828) (lf 1008923975818674262) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 936833944711200790) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 8707691946493453205524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 9002947957855609290808) (lf 4630683653)) (node (lf 11745452171) (lf 1144019868938387484) (lf 11745452171) (lf 11745452171)) (node (lf 59928551661581) (lf 105565330767926) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257833) (lf 972886381565771846) (lf 15638257833) (lf 15638257833))) (node (node (lf 774704907278172292) (lf 107215269904414) (lf 9076897092324469669996) (lf 774704907278172292)) (node (lf 31339772698647) (lf 1144019869072605214) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327135158341) (lf 1144052852273938516) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 6789077433839769534472) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171532423) (lf 98961684193332) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953559197) (lf 1144031964371599446) (lf 12953559197) (lf 12953559197)) (node (lf 1810643) (lf 1130485979371716622) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 7969822179145682452492) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 1135030259721961539) (lf 1351843) (lf 1351843)) (node (lf 8486466154191170060422) (lf 918834391219273782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 942181) (lf 891802896575283236) (lf 942181) (lf 942181)) (node (lf 3309863) (lf 8560027923010472411158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 8707800059272789360708) (lf 2617319431)) (node (lf 131403384971431) (lf 94569275572254) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 8265105215404137693238) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040943787) (lf 1130533262801600592) (lf 16040943787) (lf 16040943787))) (node (node (lf 783713206178758790) (lf 11678318755) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 7010591510958326464662) (lf 109962706878536) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003847) (lf 1130494775062216712) (lf 65426781003847) (lf 65426781003847)) (node (lf 16443547829) (lf 8560117987306438590472) (lf 16443547829) (lf 16443547829))) (node (node (lf 5972860937) (lf 1135014320695902262) (lf 5972860937) (lf 5972860937)) (node (lf 12819292319) (lf 918833291573428276) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 1130533258372415502) (lf 6510321741) (lf 6510321741)) (node (lf 2089213) (lf 9076464695083194810382) (lf 2089213) (lf 2089213))) (node (node (lf 99517413499013) (lf 819747501627588636) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166948361) (lf 1135017068938100808) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 891803996086911014) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342661) (lf 8560226081394077073430) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13355901063) (lf 878288799225069596) (lf 9002947965552190685254) (lf 13355901063)) (node (lf 16308936883) (lf 94568603877406) (lf 16308936883) (lf 16308936883)) (node (lf 13624729743) (lf 123158187999316) (lf 13624729743) (lf 13624729743)) (node (lf 1135037413930401964) (lf 1071984265065775208) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013723795) (lf 12886310979) (lf 12013723795) (lf 12013723795)) (node (lf 12953526453) (lf 105565197238324) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 1130531058946473992) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781943) (lf 7969930263337716285448) (lf 16577781943) (lf 16577781943))) (node (node (lf 10478164998020038606868) (lf 138551552901244) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1728707) (lf 12886310996) (lf 1728707) (lf 1728707)) (node (lf 6510338135) (lf 1130522263658627092) (lf 6510338135) (lf 6510338135)) (node (lf 3350935) (lf 9076536752677232869390) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 1008900885000749084) (lf 100616656707719) (lf 100616656707719)) (node (lf 119310502125705) (lf 864791196093300788) (lf 119310502125705) (lf 119310502125705)) (node (lf 16443613413) (lf 1130512370469748792) (lf 16443613413) (lf 16443613413)) (node (lf 3277139) (lf 8560226089090658467876) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1597579) (lf 3490145) (lf 7674728341350577111096) (lf 1597579)) (node (lf 128105521160329) (lf 864791194482688028) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679563) (lf 9371864822732938641460) (lf 1679563) (lf 1679563)) (node (lf 15638257863) (lf 1044942876092203076) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 1008892084880957468) (lf 9003074071839315427408) (lf 13624270987)) (node (lf 134702591025317) (lf 864791194616905758) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 1008918473160163404) (lf 15101206733) (lf 15101206733)) (node (lf 893033) (lf 5534662808028219293704) (lf 893033) (lf 893033))) (node (node (lf 1237015) (lf 109964250431560) (lf 1237015) (lf 1237015)) (node (lf 1466523) (lf 109962437754952) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 1130512367516958732) (lf 123709622509769) (lf 123709622509769)) (node (lf 16443580601) (lf 7674512144379207122956) (lf 16443580601) (lf 16443580601))) (node (node (lf 15100797085) (lf 117660831105108) (lf 15100797085) (lf 15100797085)) (node (lf 12027736550504451858498) (lf 1144037462198173792) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1585320401457348688) (lf 1130531059885998102) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440927) (lf 9076680871163843870740) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3178869) (lf 9076770962947600744504) (lf 11074084997)) (node (lf 95119232770189) (lf 7896125283639350624284) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 1144019870683217974) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108474212521) (lf 1062958374113345606) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7527046286980775231620) (lf 86867056287774) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65424633159703) (lf 9371864810638310735902) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 9372081019704308629600) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 8559964864919107715080) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 963857191810515078) (lf 1135006070465912884) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 16980091061) (lf 98967724851252) (lf 16980091061) (lf 16980091061)) (node (lf 1827027) (lf 1130494775464869902) (lf 1827027) (lf 1827027)) (node (lf 14020088513050138345532) (lf 7969930265536739541004) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1351717) (lf 1144052852273938499) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 1135007173333450806) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 1130522264732368932) (lf 1990885) (lf 1990885)) (node (lf 3359031) (lf 7674674279463350894614) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3506557) (lf 8560262135479863541828) (lf 4764852231)) (node (lf 131404458745999) (lf 900812295054622750) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 9372080996614564446262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8389501029) (lf 1107999867945271376) (lf 8389501029) (lf 8389501029))) (node (node (lf 122889) (lf 112161460944931) (lf 122889) (lf 122889)) (node (lf 9076653869361651826838) (lf 138550009200764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103366625961301253300994070) (lf 882790748243132424) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69826975260759) (lf 7305793433487435923464) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1261056275651919880) (lf 112163071557699) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 17114325151) (lf 1135006073687605300) (lf 17114325151) (lf 17114325151)) (node (lf 6241820701) (lf 1130485979774369812) (lf 6241820701) (lf 6241820701)) (node (lf 2089153) (lf 7305586271203111387150) (lf 2089153) (lf 2089153))) (node (node (lf 8412526040113757855906) (lf 92369446404124) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874249) (lf 1008918478394753100) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258181) (lf 972868789379727398) (lf 7047258181) (lf 7047258181)) (node (lf 3293511) (lf 9002983967960930648086) (lf 3293511) (lf 3293511)))) (node (node (node (lf 598025) (lf 95668451639324) (lf 9002983994349209714758) (lf 598025)) (node (lf 8929043885775664726162) (lf 1144008873956327454) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978771065159878) (lf 1135024766727454806) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735143) (lf 1130538761970434152) (lf 8523735143) (lf 8523735143))) (node (node (lf 1220629) (lf 112161729380387) (lf 1220629) (lf 1220629)) (node (lf 516157) (lf 1135006073419169844) (lf 516157) (lf 516157)) (node (lf 8191327264458147414166) (lf 1130534357481406472) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310192311) (lf 9076734907762302648328) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 12684861581) (lf 109956800512067) (lf 12684861581) (lf 12684861581)) (node (lf 46734143692805) (lf 139650863038590) (lf 46734143692805) (lf 46734143692805)) (node (lf 6376054815) (lf 1130533258775068692) (lf 6376054815) (lf 6376054815)) (node (lf 3514795) (lf 9076689875064563744782) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 819750800162471964) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455598217) (lf 8264961099116549947444) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547813) (lf 1130522266074546232) (lf 16443547813) (lf 16443547813)) (node (lf 3539285) (lf 9076734923155465437220) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p37479 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11142a8524389e21542920c191028148fe2c58550a47b053c0aa8fb524263e3a90bd2170f7145161b9861d07ea45128ffd1ff1fcd48ee30883a0a47305ec02180b8a3d747ac3dc523780b2483a914d2291fed21363e6884e904f215441385b88fab20544264209837208223b9c7730fa948a63918ff502b648a291ac7db232548ce0a88ff4a43317cc90c52318e2e3ff2917c1b100ae465e30b9196a45b0b34104522b899e0acc0a1521986e24862914c7251fcd489e2f98394a4431c2c7ff51e9a44247a2912c2390651488e01691eca44348843948fe6a443187c1b983f5076e487e27691fea433012c90c521d836218640f751498c42452290dc85b1032166a90cc4010729485e3e687e1232548560a88fb4a42705ec908c0430181483e1b5861509a20e8a906d1b51fca3ed47f88fe7056e47243dc87cd109e1c347ff84db0d4e1baa860c00900324302905c0092413005408a520782ae3e3a902c1290745480e0bd81aca40343e43ed51ff829e3ed28fec8150f6d47ee2e6868ea3f3176c31944e989d213942a851f7a3e218ca8fac63323e70e848f8d16d106147be0bd8114a3db0da42f484bb070947ae3e687e1074147a60ad8ff48a0b0dcc1f691748a07140c29f8504a3cf1aac2fe85d6a3cb11f47fd51e3897a0e128f0c5fd22ed477e1b890c0a3bb010c0bd91a0a3b70afc8e451d98c2a136c1d14195832a46ea8ebc06901150b7e314806d076d0b7616e831505bd475601d91aea2c306bc8b051c9836247228e9c03f00da022a8e8c143001a021a8e7c4ed076d473600680090279472e004813ea393183403081eea38f087c158c40d01190ab6158830d055947162c583a709f943de03c90f6828b163c2804141828a00540a04679883e120233bc0f1022516f633c85bd0ced027e243847f013e035a8e1c60b0c65470630081e4a37f025c05b420b86ae0d6c10551bd86aa0b5a8ddc0f1027d46e62dd85bd0d1d423e847908b0d2242328dbc8530fb20e828dac60b0c1a402a0e2c1af006207128d9c0f1023146c604b80d6a35f025c05d51ad837246ae315820aa3530d4488047cb86121f3c3e551a7858621a43e0c8510f8146961b88601072d468e1258253046602e28d0c0970171467e0b78169017146763ed919b90aa21028ccc1bb0466008a8cbc2b903dd465600b85d6a32718641d0c36b07411b2e1b58065074507262f581c90d9646463d588439072210a8c7c273065146360258114a31706e431385d6a3131614240518780ce02728c2c8251061460e1ef83c519cd46061188260a2ff382c1418d84a2fb130c8bdc85d0ffb21443fe51798d1a035c240517786e2100c8bac041072945ce2eb87350d62154242cc1af21de07223bcc8590ef220642ce51718ab21cea1c1c369070545be1b5839ea2db214c3ec516b8a7a153c22c516985722c128b3c1af0389459603480868e771cb439d46ad8e6a1ab28b1c3690bbe0f441c146ad8d5a15428b0c2830bc200d40e3515f8bbe0f54319409d8462027406b40c181e2045205ec0bd001603028aec167069204940c6515b8aaa145c2cc411d89c21dec3cf4117822e003408e408f836e00fc2ff829f0432078a046c08f001202328acc0690119455e0258390a2ab13d42a851538b3e1d3c8a8c797102d1e36428878ca29f0d743aa514d8be60e3a8a5c5f50422190a8a4c1b90596085410451478bc2071288fc373223d451627583b6a287027412a80d68b6f1bac2db8632a28306ac2b581a4a2370014000911aa27f09ec194513d86e60fc430f83b6a27709cc16c5137832244dc06b51398096046289bc01b027d44d64298830a26716cc0d5480982d22022898c0f102851d5639987548f8b20e43e2512d86e244b2897c371036e0134011512d872e12741ca4845846209223b9c773108911a6231846909e61542895cd5b1ab21542894c7a91065449e300804d0725449640a87d4a24705f42a85121832204f400d80d68f5321543d4511f89da0fbc1db511d81e60ca23d7c0f100920a9408c47778eee1eba050c16f0141446e2ef863321c60e12404c5510626061a3cdc8090f3544662b3841f093e116288bc1cd004544462369110a22b15942ad8b9ca20b44143cd51138cf6099a3c0c79b0f02205c2cf511188d6099a887c7330416189c3158754a21b18ac104510b8372082a884c0f70279441e078813ca20b219440b510381aa44061188266a1e343c42cf50ff837218b410550fd8eba1d7c3ab8c828f1320e43c450fb8ace116287cc8550fa543de3168208a1eb205c400c865100143ce3c88818a1e342f440c480990ca215a402c82110111dee3bd8804a1df1f5440a87aca1db15b422f50eb866a4352874c6410831439e3de88510f25439600280010bbe0e0c31990e38fa6215441950e18f7a214442e50df8462098a86ec5a310bd436e051865b21a920ee1a68aa08efb1df441d50d98f2e215a86bc1bb037a0ca286ac231049d434e39883430cde1d12861c72d21851e4642d8790a1a3072c867c33b049143361ba83770aa1432e25484e0a19309cc863c23106760ca2862c1650aca05da861c5650e7943062fe8394904b214c3d8476f8ede20942dc50bf81e2008a85ec85b10b142ee432879a90c721ac3d1c8210f451e5e43288628eff0cec12545a38efe1e5a2d0c5a30a52168285cc42508fd) (ReplayFast.packedGroup 6 0x3ffc109806b090e3fc4305836b074647642678fb505964a621c2c05500d63fc47f3814b02b23ed47fa884105aa13bc1c281411fda064420192211edd21067ff8fe702b23fd42438ff10c160dac02a87190b663ff414392310d4e20cc418885510a621043ec928307463fb426784030a4d4ac6035821323d14abe3e687b8a55b0d6c0d552ab83620dac3d887d903de48ac1d152a99fea3fc407892a90fbe205441a84870792182c8af91c3246247e434c8fed0bb23ff47fc8ffb06e2193c89c86cf23154aa602a806b090e0f24305836b0746483c2678fff254f0b540a152a5807a4592951c60b23e949e602a84870bb2177c93c52a1883e117294fc067010d4a7632790b8a3d7182c8f5529b8f6207b294cc055252f050c0068084a52b00dc8af90e323c54a4e8cb9291a30a18ca886c1b905aa44321c2c037090e177c305836b0c6620cc42a87d3070a13043838ffca51f151c2834c438576136c621528d8b264a2e20f847ea3d306e48f4527f90321fee42d87faa3c70da42ef91e2872b0dc41ca527386d649fa92dc4250ce1494e356855101f212d2921c0f50aa1487e1b48384a42b06c40f752078362183492d4ec5808e3b128d5c07503720b548d54ec586e2121c30591c323f217649298ff88b6f182c1d040559d8a121c90f83e1240e133c9458ff124864a3402a92151fca05447da807709f63ffc0ab8f8f0b6e0acc93945b78c1a06c40f787b90f9a20dc42785b6a42b43dc90a528da4863b1490f9207099e4a2c7f884870c62089403c81511f6a0b2c0ab8f8f24e749cc883528b890e0f841b5860b00b20e8c3ef881502b605440ab88351fce3ed47c780f124623ff415080e51e62010c940c17b0225481e2438ec5243e0f849409243240e01540a88fb521ee3f94306928b0f721f3441b81571f1e03c48af86331fda17747fe82a1227143de0dc90f6a517121c944c60d2459481e9219281090e3b1490f8631044a01e40a88fb5059644c49035285819a008a940c4871d8a487c2848631082e490c9408225090e0f84590850f163d4a0690381511f6a01d41659130a4ff134c1d1521f9fea1c9c90f522d836207b290fd22d1fea3b147f3921f1fce48b4762814f02aa3ed47c78077237649ce0c8927280ab015c02a81b91fc9015602b80551fca3ed487bc2cb21ed48b67fa8ec5090e3fc41e692430e423ff49169230a4873b147f381551d8a3f9c0a78fb51f1e484c0728f30a437486c3fd52318bba470a916c059090e0f34913c60b23e547a6315922ca29f438c8e14ff78d1a453a243cff70e4a121a27bc4f72485473e3dc85b90f9a20ba8a9c077239d11ee23d85508fab0dcc03b84fb076d121e7f3848722a601b43ea8ff502b249fc01e8f8e8fab3fdc243915300da473c7da87d50772499c7f35153890e0dcc3ea83b91fee3b148a980090e463fd41eb9226a2a73b147f38ff723d2121a1cac04b0729213602b884c8fbb15e48a944879fee3fc41b5848700a248c4762806900d63ed47f2861925023f9c39487130e3e3fd47ff8ffd09a60afc3ee5281a4623b1494292811fe94a1624392311d8a01ac7f280691f6a0adc7f8861900a20dac7fb87110e3a3ffc7fe84db0fbb1a9c37587dd10954a06243806902a63ed2918c487001200647f887d507723fdc1e09227a44e3fb2243cff10faa0ee47fb84870e524a02243cff1250a1f547fa83bd1fda3fdc1dc83cb1d8a3f9c2438fe500ca18649448fff09a20ae48cb87b90f9a213c37586a724614a263858ff6a50f107c2a844878082085c04544838906150424352858e463fda941c5e909821b22940cff507960ef47628fed043e010404547dd90721f741d2527f8faa49f61dc8086a4f700f4045526b832204fa919d2751f1d488606d925d1e6147fe02080868f8f21943e383088fab3fdc91087d500ee01b47da8ec523fe1ca491951ff80da3b1403b91fea47b18f42eb47d5a44201447fb8ff1247a49ac034806b1f6a3f9430c87290e261c7c7fa8fff1ffa134c90786a7057e1f5293cd1771fd949ae9108ec524d601bc939c0df1edd49ae7da8ec502923e3c004801501ca49aa937c0b5022948f67f880511fce48f4034806b1f6a49bc7f28fb50e22491c7ff526ba3de3cc291ecec51fce47fc0378f6f01b248f47985229856e4872910cff724523b1491083f924d60fe47f39279239e3fd49398086a4f33ed47f383f924cf499c0435277837243da93ac03d010d213630b91970d4e1bac42687b8a4e31be416e5267807a052c7c75221a4523b147fb87251fce48843209266a4433fc47f3927124ea3f947f392711fea4884927c065249d49d67fa8217011649ce01e81591f1d49c61b587110e3a3ffc7fe86a724e2022c10b8fe5242f019490b9196a4e30094020803d1fda3e3c2f4828709820e143b986c8a4df054c7fa526d8df2140a932c14d24c949ae10f808ca4d30dc41ca5267881a3fd40ac92659f1e498e01e8084a4c3151c2a084fca46b1f4c42a80652469497e01d8084a4bb00ec043525b856e07ba92cc19124af120492ac54709f9494e22a8396a48b0dc402392448fab1f7c3ea86eaa4a30bd40d2429b85360a4c194524fa41e47f48cb524d883e12128cbc1b1232d492e1508116a49305ec0d251cf8c3e0dcc1fa91cea48f0dac15f91d9243a47f68fe87dea48b11541c9444588a6)) (q (ReplayFast.packedGroup 6 0x5ce0b2817282eb05940ba438186d20e021c3c369070d06360b3818c8317059c0c541e9836207a21d1c36b074507ae0d881ea8e971cbc3a547518e5e1d423a6c72f0e991d2639787488e7b1cb439e43a586d60e9239fc72d0e7d1d3e397874e8f9f0f5494c47a58f9e1e923ccc7cf0f311e1e3e787868fe7208440f47cd90421fca117c7cd045d1dd63e687748edb20543b64771902a1dc23efc8150fbd1fc641e87f08fcb20f43f24785907a1e123f1c8510fc51ef642887bc8fcf216c3f347ef90b61fba3f4c8650fd11efe43287be8f9320e43e4480f9072212a20ec849083912b642a84ac8f7721543dd400790a6001a2dcc82f0b71203641685b88fef20ac2dc47f5905216e2299c8130a651fae40885328fd3203429947e7901e14ca256c7f509591f263fb84ac883b1fa420e47bb8fce10723b6c7eb08390c263e48308845f1eec11740078eda001a3b8c771000d1dd63ba80069feb017c91d4ff180d2497a7f6c06524390b7e1b982de9fcf0f2c91b420b8372082a7f2c1b723813ed62f381c49f1f01948c94f6f86e2455a798c371229936f603b911e9b7718848a547d580e2450a07ec16d01f91ade39a86b6847b06ec11e42078372081a102c1b90409061e0b4818683cb06dc0f241e3836e078a0efc1b703bd07860db81e0840706e4101439186e20e421cbc371072d196639b8658876f0dcc1db427f837a09fa25ac3770969066e0b5819a8e8b1cc43a247d38662430a1c9c37107250e3e1b8838e8f6301d4886478b8b223fda27cc6290fa9121e03a9148873f01e487f438586e2449a0f6c56d21a506562248392825b0c7418b82d8818f06541dc80c71fe20dac243860b025a133c1cf87df102a20d42c5838500ca3f940dc805f1ede36ec3c191f90d3217642ee85df1ff23fec7fe8fed0e82189c23c864f06e219c42eb84510d5904b60638ff1070a017c7b78055025a01a427c819103da021227cc0c71fe20e140328fe500be3dbc02a812d00d2064489b81f1028106560ca84cf018e3fc402a812d00d2121c27c8ff524f24a9c3c1c60b06d647dc1cf44f9899e01540638ff1090e182c1b583c9073e1f7c40a88352386457c2ec8fed06e245d20cac055025a06548ac41ed801a04fa0cac12d018e3fc41c280651fca015403491d103e2015409680c71fe20e1402f8f6f00d244da063c055025a01a41b981ed106e3f9c27c83f71fea05647c780f1037200f40118091090e0fb47f685df07720e9c79891bb1ffe06240c886091ede18cc41888530f06031c2438055025a07b441b8fe709f20fdc7fa81591f1e01a41d38f311ffe18241dc83ed1fda177c0ca837301e206e401e8023084e18cc41988550fa636ec6de800123da3ed227cc055025a20dc7f3862d03720dcc0348dbb1b7a0edc27684f309f23fd40ac8f8f007a03c401184270aa205f406041ef8d4e1b220f6c48700aa1e2c1f68fed07ee3fd41dc8fe50c1a04b494a915f1f1e20c407888530f62121c30681b100aa04b403483a703da04fc0f7819100ba3dba3c5cfe5090e0dcc02a812d00d21e2c7fa84ed25351e2e243860d00aa04b4034878b1fda0f5494a9232a1ef0f5494a4fb581823ff40be9252906f084c87b42538c1a06c494881ee83db01541f68fed07ee3fd41dc83a7090e18341598055025a01a40a180f1252a3e3a096c0551f6a04b403581ed1fce052c7c7927503da3f9c7da81531fea01541dc83f724ce018c7f8424d849a0c3c12947b98a7212123c5c055090e1a7c7fc85f90a0907b602a812d042607b47fa87b90f160e123dcc05503da3fd409682131f6a018c7f8878b87ee02320f6c055025a084c03592651f6904b67da8fe5248a121c0308385025a3fd430681b123923dbc0f687b90f9a20dc3c58055090e0fb48af8feca3930e14243869923c944ce1ea91e28f170154030838500da4882096c05500c20e14036848707ee48347ff82bf23921ed441c878b254648cc077812d03120d9489952a3890e01541fb806d06e6133c94dc3b70c4a1a647fd52459f6a3f94030929b07723f9c02a8fe500c249141c2529ba4ce3fd47da81531fcd4a6601b91e2a4cf3ed49338055070a48347ff9279090e4a64304929123b54a6602a838507ee3f94109808ca4cf0e147da8fe700aa0fdc922c06d24cd48361fb837309d60b7a89ac64f0ce13b160c481aa8fb3182c955913523850e162438ff1241a3fd41e487d91f1e05647f3838510a620c4918871b1ff90e161c284871fe206c4305929a8fb301541c284870fb23ed40348ff10c1648347fa83c90d323fec01e80f12556214c418863323f2457c91885d91ff23fb47fe87410c9e0dc433981191d8a4a8a3ecc4871fe248347fa83c9070a054c3ec92471fce17747ff87091ff94836393920ca40b17e492247d98362182c1b591c31062214c3d887d9240a07ba864c355219148361c281e71fe201542438fe725320ee41df8fed008248347c7814b22ca3ed2906c05523c23ff424392a524190e162438ff100aa3f94035838507724a9e1df91ff1fd90e1602a8fe500d60e147c7803d254e084c04252a79f1e3f9c94c8ff502a64aa47da52a3867646641245299a4f2121c9518ff09e6303c49534841850204621c2c0551fca01ac2438385042621043ed88550fa61c9c7fa925f1e6200bc8f18fed00820212420c0552562) (q (ReplayFast.packedGroup 6 0x41b4140806b259e4b2c80152cf8bbe44a48f8d1f1210d4a8e140806b05c642dc9679003055a17ac931821721664a8c93a512980720efc0e3912923854a8e42083b907ee100c843906d238600e49518832a59f01ac965c03f041e0212964c27306aa0b6a95fc5350a0149f619d90d4a4f317d40f0514d807217b4968828310b12106856914d210e4b248018841004a010401e906d1f6648ae1de9133897a4a52420d13300d249f48569133229a421c96488412166400c034922b0bda49e2915c8412166400c03492cf259648ac83680f100723ecc96887d70eee071c14192bf01094b3e42090b320060a0496752d1897a487a967c069010a021c10b8405203641b401c81c7234a1e9a915c069259e1ecc3ed8085042e406c03286191fda48ac1d152cf80d243e49679279a4f241b2967c039243e12f408c8fb2a59701a493cc405010d2106801860b079217849659279208a18cc41988310f5245b48b08fb301e221040e3800107414b2e0128041007a41b47d992ab897a4aaa93cc5e100d247f40438213203601941e4860b00d24b2c3ec906d01e249e2964d14d210e44cc85692c9216600fc8fe92cf041e406a967c03f079201a403292cf1f6603c404387d92596177c83652cf807e182c03490f720da021c965c3ff24e54b2601f9133043a47f294dc03f23f94536856929b004a010401f803d007641b48018fb31e9a12f494a914d01b63e1a955c3d525294aa61dc9294a53744cc8b283f907e649cc85951f18d461a6495490a0a26744cc7a6803b23e2421c036929b21660fe4043529ba3e2421c03691331e9a00ec9558086a3e33f8c94d8f8700b644cc7a6803b215a134c96492cb203601ac8ba80892166083c30583c920060e8c2f091f0a597134c02d803b0c324b2c85987e109a60e8c95e83bd259b428483685f303294b2e30c83c90fc20e8a964c3b91fc6134c7c3805b259242cc30583a30fbe20d496590a107fe457c83652cb81c63e1a964cf870816038c850529ba2663d3401d8067010a3f8c94d90aca3e347c48e1529ba536087c8598699216a1a8c23990a0a57b134c1e183a2a2673f8c85680db1f0e44cc95e52c7807e021a95ec06725794ade01f824ca52b17b48b390ef243d45361e783bd252944ce06d8f8700ce3f8c85692c7077203a485083f3256e102c931908720da42cc7d9806309a600cc305914d22654b1e85683b91fc64b1c80d8153208a086410f9003216600c440887a7234a4aac84352c784264a6a962c6210bea4b0e104820703c643240f052c18c02078a95fc21f20894af6043803d029a3eca95dc317049d4ae6204808ca56f01041ff8088a56b18040f052b387f20232955c3f324e5481e8ff920700d23f8a954c46b21694a9e2c584fca5471ea40e3529b82a6411294cc03f01094a56850929388da421a93cd0f71f6549ce35190a0a4cf00e442081c688c30b2c1cf913724ed116e22d853908c1499630c80651ffd494e12e86272215219612e8864a26f07c406a8140a2430d5c16d4f2f8e0212cc35980fc9e2b4484797806b018e44dc042803b1e29090e0319272847b090c329823ca48f1674922c7e7103148ee22a8396a46f18ac10352338472175a893c53f0a8e12127bbc2cb02813dc62a2854f09013db630585df23e93da62e286709ecf164c0cd423d813208f2797cf2f018e44847b38f71081a449a7b3cf2f077244847b380c724663db43518f730e4a1c2c7b4924f1eed48ce1fc9126a463165c0d5522980da02128b1c43122c5488620f8456a43b0d6419452018b2e069a8fec069010947de2fc8396a3cf05c40d651e580c2481a89bcf2f0c8244da8d2d16d1f1d3dd635884b49eb3159c22b4f2f818e3cbc890806b24ba3c560748f149e9f17743194f2fa24244dc8a38f6d1ece3cbc7ac8f4f011a087c7ba510d8bd2487a87fc6a3018d3dd68d28f689ed7164c1ab819a9e9f023479791211eb2031c87f8f75228e3dac90c8f4f043e052c7b44f75a21a3dcc036910f1ee9478e10b808ca3b301042f98392a3a3088c04650ff818e448487f8f71228e0f0c7b651c9824e0e928e0c04100da021a8d2c2b721a5464e13a80fca2eb085c8acc06b0111455e13c80fca29b48041d1514b883e11628a4c5f92541451e03688509b7316540cd4423884602826dbcdb71b7215427dcc2b705723ee2797cf2f0119450e21983829e5f44dc10b916500d200340a182b32286214401d80c71e5e434c0718f669e5f3cbc7b6514380d244dc42891650082031c391885a9ed73db41dd8f6aa26f031c89091278d463dca890c0e3018d3cbe06e8f2e9eeb1a5c7ba511f80ba4a22887c625076d44367b983c51ed943fe7b883db1ee5434e7c791fd1fd9430e02f8ff69fff1f847c74ffd8bf20e4a388c63d0e221c7435b85d69ff714fc2a384809ff317cc9344ff79f1e3fae30c87e18fc24abc91648658c4e081a42dc85b1fe60eec7f7485b879e0f0c7f5484d8a6a213242ac5850cf1214e31683b690a3187c1db484d8a721202425c06f23a107260d781c890931834949483d809a469241cc06f224120be0379136905b06e4887419586e20652415c3c9246120a615c884c90430dc48f3481f80ca491a40ac36b23b1204e0329228902306bc8a3417782ca05da0c7c167031d070e0d781c2838306bc0e041c7835e071a0bcc16502f1) (ReplayFast.packedGroup 6 0x153c29e847308ba11f4239816d02de4e044808fff086a0dc48978ddb1c62008c063861900ca170c7da83930f4e0ee48db538188e61a84690537f83c206dc2e08022920305b40b789011206008a7ffcfff086a10c468d4fff9a4210dc70a487b86220c8c127816d02de3ffc0118d2d02d221ec9bf80a712014dfe696854f0a7a1174239937d81b635529bdd37508d638fa9bac61900ca48b27ffc3110646093c9b98de71a5a0dc41b98e231c7e00cc30c80651ffe37142f692b922cd3ffe2e081e11ffe39cc10e93769fff379c1b98e3f00ca18641b88e23077e3ffa9b9c54f02da14f40b781b900460dc422f937526e634b29bbc0e519f14dce0b49372a6eb14f42a7837108be240c9bb93750d3e34a29bac53d0a9e0dc422f890306224dd29bcc15b1a494dde1b883110a7a10dc34f8e1f26eb198448887170e894dce4819371814e21f2477c16d02de23c44778022a6df049c0c550b58c5a01e485a41df853e077a9b6c37706e613fa9b5c58f0df204e428046558e6e19542a85369837606e413053678ab643829b2c131026e008a9b1c5790e5e05942ad87e6a6c308dc133535f86e20dd422b46d98da21b642eb535d8aee15e46404823a20a16823c3c78710454d6e2fe91df24d24d660588186a6af151c2a08500a6ab063c9a9d1050b394d463cb90bb069a4cb40c7867b018612229a7c58b251e12229a6c41f08bd4d2e82a8ef9078241ca9a4c4e709014d1e254850f098d4d162e686daa687162c1d9848884d31a34132c269062e09929a0c6f10f154cfe114933da66e088216ec1f105b94cee0f89339825a098a99bc5f503c94cd625880fca66701c41015331a4ee120a997c4f910a60b62991d32310b94cb61a685810e9d4cae13782c0a653109c05052ff81fe4bfa993c0f3023147ee2e391faa64b158439f51138186444a991c7fd098d4c8608f84e0a63f07f48de531d8ee2203298dc32f0d861cf2402c80509c14c660e58275054d4c5e13982aaa62b150422e53138bf249a2988c1f705ad4c3e2a3845ca61b1f3421c428d865e0a3439e42058c4e0812985c7970e9d4c263cc87fea60f09242fd81e2a60b0cc42b2865b0e7d4c0e0e582a8a6030ec42eb52ff8d720aaa97ec07100454bee330873aa5f301dc88352f7869a1d34431818ea5eb028c32d824ea1c3040c0bb428da1c20a32979c31d04954bc6373874c900b201443547cd8f9a217a977c249046a19c2976c04b1ff94bae08f86dd05b54ba60f88260a5c717d40ef52538bda07128a3c5f5007e07821fcc3f9228d42fe01c927321de47b27c3c06f217d3c4e079827e9d134b8c0f2484180e2494a018c0311e263e1c42084731d114436260910ca5cf18041fd819490cb01c443252e58c1a457a971c0b5022d4b8601483d725a1070614181c0a527012494952678bda499a96ec21103c542de19486af8d5e09fa85ac601009a4b0a859c07505960822856c0490bfe0a940f150a1808e0e42843c3e924d141b62f081c4a03703c414e8118a00718048014fb38c023eca801c3fb1f67013493444e789ce138c2a84f4d87ce0652744c0eb2141210642090b30d3242d2420c0311e2603ac85080e51e9a4b6c836802d1f0e11b484388411d12011402190031f6617b480d92d1243e42b4260871d216d406e02290030fae1ddc96e4e8980623c4c07590a101ca3d347c3846d210e210485a861100b23a247ff901a9d1716c42934e8980623c4c96d906d08da421c42080591d163a2403892c520064b7496fd1b70f4d4b762f680311e2600b48b352db8be60ff40ca51df8096477a0cac04703294b1610892c488f711dc23d52d98c2648b2966c17b237d3e1e0188f1301be3e1a949c21b0bea4a4614e81e2a4e70a14939527b8bda0e0a939c5eb038d47c61e083a0a28717b48a15045884219627f1c27305b521060188f1310820f04023906c909718b4103484180623c4c1dc83c707824b32018c8410062212c843806d07ee4972425c031007621048f890451096182c30c90b32036103410f9158909721048f890451096471c859484b806200ec42086a32142102442583bf20da11241c8484ba4f6212c035901b00ce3e1c948911e909700c401d808724e62102018d29323e24114109901b10963f8c030821f2166183410c90031e9a00c440892b98f4e2094916529390824a4c95c90a0a52703a47a6484b9e9a210442584092525212e7a6884b01194b5e245843308b62b62425d1f1208a086410f8213200642cc80d85e10c1a07143d38825223e3e1c425929381d24282425c8410812212c94952cb881249728f8d1f1259642ca425c06500d2021c012803f2006459c3d3882522da3fb4159884b099e0e92903c061056e48528f8d20723e149ee42085df0bba41b48f090b6a40f210496b906d0806481c1e290a123fe019c7c385af094a112406d8f4ca40f210496b906d23c242dc2ee840324f6406c032860d0c6620c44129206a5af49ec80d80650c1a177c1df91f4a4f7210496590b324f649ce2049272a5a70efc0318f6ca5471ff43f5527ba4f6083c80192a305063ecc967c06b24e94a8e96590b3259e01ac043527ba54601ac93d8fb325a60a1c14190b7200600fc96ac5ff03c54b4e03592cb2166022c967c041007e41b49679002a5971c8c42052a390824a8c965871d21654b2e42092a323c2)))) (q (q (ReplayFast.packedGroup 6 0x2cfa0efc3230632098c9b993868393337c2f783230632072456d826311de086c0ef92931a0233242608b4691df1d0466c8cdf1a0246dc477804903a2332426091e9850e2ea28dbc311063e4b8c8db804905552b6e188831f0c42084497191b704121b5402482ed0555072667e8cd127324e6c2f78cd125724e6421586750c8a17b40d7873900660da4188831f24a61e9c56d8cd90e824e7468082a90ede0a1430881c919ca0dec1f88b5495b715142a5821523d242cc3948d05199a140467784d515b54e763a08d010d4e1c2c682539b864605a418c8263014e279a95cccd10c0a188430f8cd519ca019495c9252a73317b40e285ed00661eb489280db070633142368ce50e460ef46775393a7260f2c1e08e1aa72738441eb8e369a2300ac0138d10a71f34a40728cf4a5db4bb42398e06a71b0c8c18c868f271711cc13052eda7163302698c46b20da0f641e68d30a0db33941df8cde9beb37d41ec83df1c2937d667483d119bd046e08d8e491ab1046e08d83b90bce4e341f083d9079a37d46928d1b1a3a111c976906c9beb4e3c2368df527254e3e6fa8e10a71b046c1dc85e71982036c662846d19ca0efc66f8df58bf24e3208dcdf502363922925cd691b234e0c0a48d90a0db342c0a493831a1d392607580e51a41046e6fa811b271203946924e0781be03946844df5823633bc9c48d59a71e330233bc54f0a8a11fa08dc16d02de046c33b8cc119be44bc668906d0d321ea467e883302de05b48978cd10bc2470c9cc46778cee039468d4d3188d6384233bc16d02d205bc89780e51a2217840158d3110661ea40e3828102a2055c6878d0b009619da698c16f02da44bc68885e10d32470c3518d2f1a3a11ac69042cd80b20e8a08dc11b2736177c69890f910661a648af939123861a8c3068df51ab234747218e491bae036416688411a8935666ac8d211cb2036423e8d489ab311ac2368d2f01b235626face071bea11ac6fc4d31805a1f3c8f68d3101ca345a698c0e502d2342c9258d30854305b40b480490229046e9cd8cc119b2046c30386090c1a33f46828cd5059a21049c3411b8066177c0b681690c6643dc4198cc921f21ea48f692531a023344150804902354e6e2ef816d02d24e6c31990f7106643e43d4815b19823324019925323da33446808049054a046a9cdc6070c164e6c0ad939999ca1a8c9cc539b82b633f29ccc46b19d14e5e327918aa72b17e495553918c1218ca9c6c447071d4e0e0b6816b09da04fa9c0c16d02d204529bec5f907f64aae2238392a38f12840d35143893a190a7ffc00f002217bc18f854b1b03193c388864293df0ae457a487b82d2045a2f3c87b004a0c44191824f0a9e14f42f38d2d1b02117c7118fff19f200fc01e8dc51afa450c4f780e91caa102c2048e73255639a24f7ce3f007a00fc06d8d5513de395421983bb170127be191816906324dcc2398263238e27bc0538b80a38f35f46e28311063e0ef41df8e691ce6471c10b8e03054e4dc61418ad2a5af4e2473451438bce21ec7ff8cf9007a35f401f8dc51b02388c696802522864b5c73983d126e14b5e2f3887b1ffe33e41888323049e36047118d2d007a35f496b93719caa11b49be52d78a7a153c22f843326e24b5a8a1d253252a1eb425e91251cd2450c9bbd3891ca93ffe2f380e51a5938ae0a48da09b0705547014d819a5a01049bb4d6d82ae39a22f3c87b06220c8c127854f0a7a179c71593811b064e34020845f1ada020c6c0938308161a7c70f4d6d8a7a010401e854f08be4e047ff843717022e1c9ca8d7527220f3c6b6846b1ae14e560b4810513e13ffe0208e1b272a3ffc5c0851b170d4e56239939381b6350a9c8c54f0a7a0de41de845f17014e3643d85e71c560c44191824f27024e2c9c74d8386220c8c127887b0bce38ac9c08d83271a4e3e0748ce8a71b0c44191824f10f6179c7158d8327024e2e239938781b633126c1d3811b064e1c9c4c16902d64e129c3c041270703a470a4d838a7a153c020845f007a00fc21b93831b0603a46b84d83886e14f42a7845f06220c7c204846b170235b41df8d790e3a0abc3948d82a70b16c40d3525182d227c401e803f06220c7c0b5810316ae4944153538382d227c40828b86a6e305a44f8803d007e0c4418f821f054e4dc29c0ccc1008200fc01e869f1a521c5c6858d111a360c4418f93809c5703942f38e2b01be3422715c0eb08e634826f8cdf11c620f7471b4df1878e0f2c7264d838a7a153c22f831102d21d146f88b5713e22e2c5c386c30216360a6f8c4371be238ac6b482870cc22d7a9c0cd31055e13049bfc28916b14d562368e589c4f15ec9aa45e790f60c44191824f26fe1a542f38dc89b0310dc56c45e78bce34bc7da87ad224a360402080e519f9360669780250a9e05a429e845f1c4e10dc4f8838701ca33f401e81051b014dfe43d83110646093c2a7816d02d214f40b7912f0092117c34a8e271a5e360421b89f115b207449b8c10316ad240627582da90f721ec1888323049e05b418c816f26fe240447782630372008c9c093710d2a34ba9b8c16926e14e060b4887d014e34b29bfc87b06220c8c127854f02da0c6429e816f08be0dc401181b904c623ba9b9c16f02d6035a43dc31906220c8c127937310f6098447751b782da05bc9bf487b90f60c44191824f26e6) (ReplayFast.packedGroup 6 0xaac7f24de79bce1f846c180dd1caa4dec03693891c7e39a41e481531ce6087c701537b99f2360c004814924f74e046be4de79bce49ea976c7e117a6388c6c1807900d601d496bce3f19f236841e683cb1ce64bb473447e18fc24b5c6c14de797a6388c06e8e5526f2036469647e19b06014406e8e5500d601b403493891bce38fc6d08e690c321f84121527b811a33e25e9cd8317a601ac67c807124f52f4e6c18bd325af037472a8cf925ae05446d0806f24f7037c6aa4bd3a4f6360c06e8e550646151418c854b00ce01b4034938904c238fc6d08e6909fe134c5e9537782b6380a93dd27b19f20f641e083d71ce638fc7348d8300ee36840a787291c0549ee6c1806d1c7e0ef47348e8181ba4dda6c1c5e71b0639cc06e8e5524f638fc23586991d014de60238449233d49ee6c18e7301ba395497084491c460efc06e8e5525c21124711842b1b0639cc93d925d19f149ee2ef860b005a49ec1c152e186460c440b4816f017202f4022824aa4f701643e8916d23e1360e2f38d8319f24de49c34d8381ba39542f392db1c46360c93d8de700ae4b8471f83c11fed4b8606e8e5525b6388c191816d06220c6418f816f06e611b4235826b15d2235c1eb80231cd20114021871d1b8a35f474282af05122b8a93dcd8301ba395419183190c42081c8888d830372037472a85e725b6388c71f83c1064605b4188816f11ba008c0228e2b84962b5a6c1c5e7271e35f47158de7042a360a715c3230bce0c449c78d7d2732092c6e280dd1caa015c71587d1104a4b649bd8e809c57037472a92db1c4617b4016816925c239a47158e3f078249ec21580bc9c57454c71553998436360a9c7c32302da0c440b48043271e092c0e58112a71f05a40b780b6a46b48d493d5387807602229bcc323062205a40b7821d009e092c01d80b6a25f05b40b781b900f2008a06ed12f01ba34b4245832306224bde125854f02d214f40b780bd016e011c22b512f81ba34b4245854f02da14f40b78045225e4bdc245854f0a8a120403380eb19f14bde036807319f203846aa52eda43205246be512fa25e115c8cf40dd81ba039c67c40dd81ba355405180670bcd4ace2c0818ea5571594198873e9b5304ac3738da8a4a70f641f08e1a909701e4425525182d205ac0d2516b80da12026c0c5ef002e006418f854b0c363602836c2bf177539261c28447049d34be8368cf49a4b05a40b581a69a1f17bc3214d098de213f2660cd2f1a12036c06f8cc09a1334bc027916b19823424724806f1a1e05a40b58151270a34928b5cd2f02d205ac07480e51a3633a2697c04f00ce1514036816902d6069c2a78d218b6a120268ec0390bda34bc929404f809e05a40b58d1b8b6a069a47dc5f900820ffc955404f9a36348447d8d1d009e2194976404f809e23ec0dc92f71a3634842f38d1d0c9e153c29e8459064605b4188816f0426083c124916b0046471e2e08674a2d7031c6fc831102d20c7c01e8d71054e494414180a713d1346e0748d1a9a5f43bc1c14d29878a0f447084d1b91f6347469488651a3534a602788fb042e4e3a68ecd1d22d634a434c8d2ea2d734740748e590d32394268ec54f009e23ec2a28217256611fa47dd16b11f6471c9718d1ca2d7471c074916aa5ef05b40b783710082008a8b5d1c71a37038c68448fba70e0c4419192f70492471c02785e701d223ea689c3bb1c3d23ee0b6816f1a26346c8b5804100461a8c694840511f60f0c3918d249a3705b40b793791a3617e402080230ba219d29c7c6a31a514e1e2e7831106464bdc12485e70b82153c29e837108b219d297bd1c702de05b489781b7009e00fc01192f701d2346c68993798776499297bc3731a3b03a468e51c7a38e38c469092e325db036c6a452e386460c640b7816b01ae4ae623e8262a38f376c690804f0bce019430c91c7018e48b43d987b70f521f7c9298f8f1c2a0ee40209312a38f1864032816d02de44bc01f8e15245a1edc3ef8f8f07720efc044821d1ca119de1cc8676a36f0a1456951438e823402703c6430e4a08826fec67b08fd362e6c58e1b07a639326c5c3d707ba38520d4c16902d606a26bac2490b79345e9bc8d169ac7160497b4d59a2a605246cb4adb842a077c6ba88ef82aa37f20efc319063e45148a982da809f013c6ac804f1c9107266b1814902ae362c8a98dde823711b46a8404f82364e3c0ef92ed0a9e1514027861f0911013e0ef832325da0c4402782490bce17bc0e481b702da05bc1b983f100460734321487b804e00b468d41df82de0c44191804f04924bb40b4831902d6035c13191c71b75013e0ef804e8d771da40d341df82d205ac24f81a68393153c2a28488809f1c942f385bd03be072497683230632013c56d86ba809f0c4418f88ef0552179c0ef816f02da17bc33a85cf0ba2008c43d804e91df179c2de816f02da17bc33a85cf0ba2008c0ef81690daa23bc56d8117009d23be2f381df03924bb419183190d7705bc0b5826301ae381a0efc5ef088e0ff41c741c9a5da179c2f78cc1039216f433986450b8a1c5c66f8cfd06460c640ef86bb04ce23ba35dc42b08da339430886bb042a450a35dc6bb042246da35dccd91a0217a4019836906220c7c66882a9035e0a140e28b5f0f4e1eb43b791250d760e1a477cd0106220c7c1038211042a334466c82a9050a)) (q (ReplayFast.packedGroup 6 0x19dc2f34d178bce0ee468b4d3d80ce120269cce111ba6430c6a14d1782d205bc05c842b1a2e177c68590fe9a2f1a8c70a4d119c2249946e9453d8a9e151429e854b1b6e49946d64d0b807235320e4c723004e33046728cf50392182c0138cc107720fec1fec3fd19bd21ee886828910b10ff62ef80dd1a26011466880530f5220cc31941c981ba390c20940bf9c2a038c6a14055818e038c69c4053807217b48b3402781ba0724013805500a602fc66083b9240a34f205fd39307fa37c202accc106e60724897805500e64b8a02ac02707720374902805300aa11ac3918d8a80ab153c2a2848501ba072468940299a263302013c1c9004e02fc6604027804e35e40e48373225e00a49718d48805301cc6a4402780a6015401380291a8a21ec6888d0b24324a4c68b4d4581ba072402a802b005a36746a28db29b3b03740e48d9782d205bc33bc247016d01560e480dd1982344c02a86769ad308446aa405599820e6406e80530bde15143278d690ce219cc215844f048e015433c8d9101d6376c91a8e3e9b2305bc0b5825d00e2035a6a4c0eb1a91015603e80eb00a935a60e48cc101ba05a40b780b90cde02da6acc019232935361c190ef22cd351622a919e87fb0ff49ca4d3588fa09820e4c1c91a6a153c0b4854502d6346c23f4d3d9ad2113c2d884a49a6b03740298d3d0c4215142a78009009e23bc12e81c9090234d42038ffe9a7b351406e80531a7a365c0758dda9a7b00246ac80df1a793516004805301ba079c6c88d451b2e356469ac009009e010c06f8d3502ae35326cbc009009e193c30d938d0d1a23ba6a2c009009e011c0e48d912726079c02280dd00a617bc03e8d450822186c7034d918e46014a6bcc0eb1c6135160f380091ab2037c9328d449ae3186c7ff4d699ad20f041e98e309ad338441e38e149ab30c8c18c826326e50726004804f00a601f406e854f0a8a187c0e481e70e2635641fa8fff25c612126acc0431ab203ac6b84d5982ae03ac72648ef801e00442f7864f0bae388c308c671016619ca0e4c0530c3e002406e83230632072430883f108da4444687839f042a077c4778009009e010c69a46118c22014c004804f008a010c0238d5901d61c946b448ef82ae23ba6b4ce151ae2031c6fc914d1c9935660048311063e45148a983f50e520a9c0ef80eb1ae2031c72f8d971bf22b6e14182bb17f107260298009009e010c0e447138c3e0024027804502da15142a5816b07e244f468782210e260bcc394813d0a011846029861f0012013c022807d01ba0ee430883d715b6377c6878d518e52088256dc3d700a600241dc861f009e010c02380dd06460c646a891111a1e2b6c1cf4d5187a6362c6ac8d708c2300240278043008e35a40ab8d911c35014e03e80dd1982014c1dc92050c220f341ec8df524a6384405f80090086492a308c053198203741dc92051c3e0f4c7288d1307ae398c1e08e3b0012010c6bc81492706367208dc1b7008a008a029c0531982184407580df02363942308c0dd1c7618446e080451cb1184602c8e551c3e00b42f680eb01be39446a884731cee184496f91669cb303ac6898e509cab0374721c5f9008e48ea6e4c5f91e9902fe68980dc80a703ac0298dc901be02fa6e4c47d08d6352606f8d489a6b037c69a40bf8d32153c2a2853d0a964d548954053998237240298025005a00ac07580be9baf47cc7a740bf81ba05a40b78e3f017e091c8fb8db280a701f406e816902de014c07580b91a2602dc6eb82470fae390c02a4dd78856380c71f4053808a002403e80530f52204406f80eb1a7211cc02a405380a61f6c06f80eb0b6e35142398e3080a705bc0b5805900ae014c6eb8d4504ba035a721c7771021372666080dd01d6390c02c860b0d3239646898025008a372496f88109c871a647214e3f889e115470a4e238ea60c7c2a587410d6d380e2ef83828ea7193c3a9868e9bcf0f9c9ca4dc587ce360a6d0d0f10e7d360e22383849aab01146aa4d7d8cf612223b9c773250535b671d83c11c3d33e667c8e509aab17ec12381e09a27113c8cf4cf99a2638ea5e9c03b0012013a3f0c0671ee10a862a785450541179e2a78545009e0a86033916a81bb1f8406e8e550bce33e41f98e3f081639cc5e98e23054237142f683b9229e1f8406e8e550bce33e42048e6917a6388c1508dc50bda00e41dc816d02d24b446be8d2d807a04522f3c16902d6179c73481a701ba16c472a45e79b4234b46aa806f0bcd34b606c8d2d242635b22f3c2a10fc2037472a8323062205a4125804f093a02f2150c2a1001201142f342a18fc2037472a82a11ce6102c2038cf91cd2360c94993769b071f841508e7301ba39542038e69081635b467c42a18542037472a87e11b0633e42048e6917a6388c1f98e3f0c1643dc6be4d83836e1f8406e8e5502da05bc6c18e3f06e60fbc0118e6900ee36860a88da09b071f8403e863117a60e6474084149adb055c6be4bd397a635f4025927b17a7037472a87e107fe33e41fd8d6c8fc3360c5e98e230fc2379c6aa807300ce01bc96b4de7a5da1f845e98e231b06002406e8e5506460c4418c831f0186379c6d0806900ee33e471f83cd079639cc73492db243243046be8e851c06371412882af0512098459f4e03a4324b6c19183111c06093c95a4e0386460c4418f821b049e) (q (ReplayFast.packedGroup 6 0x175a148c33b052144c620b840f008247f2897c01b02851ac635885d685270cec0b481870526431a895c1d704990a461258291065144a62ca835f0ea944860bd82aea08b08d4822510d893a116a87fc049264d43c6379878aa1df1e4438950e1893a4a82860c341016a093a843c341016a43527ffc35706513fde095857f03193fae33093249fcb074c1154f6d84621dfa7b5c5d71d0207fc16c4e89863a0942742c29504a13a0637786f70bad39de0bd82a69ce709cc8904e698b16121272cc231049539561d385029c7f010c7444e3b8776489a3eec72f0fb90b361df82cc9beb102c8ba4d319a6237d271bc5ed225138c61df8f6c9a9317f46a44d39883e34e266ac57719a934a62ee939099f334a467c4e2380b247c270fc57f26dd386e19690e09c230cec98141c1806a0702703c06f24d537e602e922c8f930dbc3e444ad86de12b2117c1b3045d10761b6841c8f770db43dd476d86da1db26c0c5811b0135461a58d509a9b16146a64179866205e248ec56712391d4e31187529be3157498d4de387ae488a6efc0372219376e03491ba9ba7012c8434dc98bea4b7240ac063102935162c98d4487fb17ec1fe41df8bfa077a6e0c373225d36e610e9146880b10148ec485380f2214a6d9c04d1fc9198e3988169068a1d1433486630aa212bc2eb4dad869a42ec3cb85811b02063436e811f0a0136762ab8d97891e167a6c8c385240a09226c5c5b5094936061a6874c9af30cc42b28791217a05dc97f87d29ae31574082833102ed35a60f891bc9aa315f49784d4d883e127c2424d49871e15bc9ad47138ac61c4a6a2c35b01aa066a6a1c62909e20eda69cd14908b1345e13a8cc89a2715dc2ad859c9a2304e47b5411d823a0632685c57f024e0632680c57b0e5e167c3ee88170cf642ec8d480c3031d20ee1a5883a99fb167466cd1510e99335628590ca99a30d549744ccd863a0c340e5824a9993098c133809725f9331619d92f305512f4e19d82f903964bcc98141798aca05e256dc4d11ec5247620f849f08b923be0bc879910c21cfa43dc071235920ae02593128fc31e040c74713814e05e233bc6cf0bad179e153810f233114f60e5822a88a30d7c6dc43fd808a091c0f243f5888611442a843038bee4e5a166c60b0bbe470c0168833106243e48b6921f058f143c16642c5858e0c0c16243f180ae4a2218cc7a924cd077e0258396839301a4898411b82da05bc08d40bf893a19e2014c4470ce1009e0138029039233a405f80e31989072605f81c9004e00a46778cc101ba0c8c18c81df04c2099c1f88cf507ea33941b9912f1b920094021804519be34c4664913319a10fd6013802907e233d406e81c919de33041e4860b1a26011c1fe43f181ba02fc191831903be099c3278261004e00a4660844f039233bc2f78d6925b611ac3388cd119be339401c83bd252a12ec8a141df83be02fc0e480270052330406e83f107ea18846b4853d11de344a29ec621040e0854660854f0a8a122466c92db19be33bc188831f06e644bc021871719920a9c68084bd23d10fd6013802919ea0fd434c8cfc87eb009c0148cf51982037422780bf198a0724677864f08d6339402f83c90c160e843ef8835105634042fb87410ce10fc60ef8027005202fc66281c919de037466a805d07e233941fa8cf507923fda1fac027005203740e48cef03be02fc6628cd500ba0fc46728cc125b6337c1de8ff687e311ac67e869919ea0fc41b9816d02de17bc30f8713004606dc70341df998203740048d12817f330406e80bf0012344c0138029017e01cc67281c919de01bc666807119aa18640288ce91fd64af205fc1c9004e00a467781df19d202fc66a92e319ca0f0c93240bf83be364405f41df8392009c0148cef19820374689846d26f20094021804519ca337c664922b19a102fe014802719fa07246778cc10a9e1514674847f06e644bc01280470086011466f8cc919a20f3c2f6887b1a021a6438b8cf480ab015471b8e31079e384202ac0551c360f0c70a4055877a0eec726402997a603740b6816f03be0ee4014804f1a26467c6cb842b08aa02fc0dc802306e619dc02a40bf97a600a402780dd233e11542158d9703be0ee405f92e30a7a0a8468840bf8052013c5e980dd1b2e077c1dc919f08aa10ac6898055817e0a8402a402983be0ee45e981c901ba15142a5806d00d6019c03484ff198200a48cf8d9708aa0fd478a41df83be33021fad19f08560a8469c41df97a6077c04342a18bda342a0efcbd301ba344c15041c983be072403683f70bcd077e0e4802703be0fbc1fa8ce90d4633d20efc1df004e330406e920503921f8467a93891be91f8666083730bde187c3f0912f1b2e354432147e19982010c6649153199a1ca40a58cd883bf009c66081c906e60374188831f0fc233d48a98ccd123a01cc8a292e31a0a44bc3948d69008633640ef8cd119920a9c56d491da712153c2a2891d1ae2121248ed38906e6153c191816d0a8a0c640b7912f04c224740118d8109091f8601393890fc107269c481c9004e345c3f0c6a319d107260e487e10bcd34a66948e31077e38523f0d3890fc1345e9c48723004e33d40e4854f0a8a34f42f3d25d009d0726391854f0a8a0ee40e4840308122f4c2f38e3b24ca378c24086778a9e15146c8847e8bcf345c06e816902de) (ReplayFast.packedGroup 6 0x1bdc9e28d450b7e07648598075035a092c12492b50606448298dd1030bcd0476254811c936b19dc0d585e7046219dc9fe826702d64f0c4da8b170c4e25b44b882310676072c98d81f3049628cc32792b525fa4f129e1c6770bce437c9e493c2a8071c3c89453c395661a344318c84a6b30d342c0935926594bee2b092fa8cef0bdc33b46f78e6e193c14846778dee06e42f38231067619dc9e181cb21a207cc12581a7278202d42e085cf0ce14f0e33b85e70dee06e40d381692806179c33b81a70dee49dc118940502d24f0c104914900321a149e2540586760764978940182f609229e2d3c523154f0e19d81b904621724345862b278646a49428275021e4b8c15585490a861c6407e84fd02814846152872a8cef179c37b9401033a26d419d931b114208c486881cb049607d40dc80d52202193c33b92111a8950062f386f702d606e411893fd04ce5004a01c8e7270d5006313820900ea35129fec0d50bcd4f0e2e285bb06764f0a37bc2f70ded4fb61df8eea8def4f2437b81cb04464fb40d346f78bce4f243af86f727fa2cea431c34d10c51bde13982d90dee4fea9ffc47d0a054ff65328b090692218a9fdc27305ad4f262f382312791179e2f38bcaa7df0dec82952b5863a09d495a516b866245aa2f3c2f70bcd4fae249843c91df0cc42b288eea57b4af40bc53ad8f2e35422f3c5e717954e869378f668bcf0cec9d68aef03964fec2f3827303ee0a9c0d393d302f6043c86889272331179e0e585e704564fbc0e585e704564fac0d345e7839606e419d806b2742442c2e481a72782434418e85e6a7f726d4577931b033a28229fcc67123454fde0c393f58a6a14e424453f3883e12229f8c54d09114eb657781cb04464fb49d681a6a637072c19d83312636384415386b901fe1f4c86e90c4a6371594198831d199a434432d931aa7db4fb49f7c7171c214fb60e593eb863a43440bd93e98e2e0ab29f3c06902794eb657781cb0442088c0ce93a10396190431b863d0e2e021c7088bd3246a004c00c801704ee43449d680b88def09cc19d92fd0dee1be43778703055646ec0d38d5902d24bfa9f2c3a727c7162c23f53e180d24e7a9d0c1cb067600f401d93a0a7bf002c06b53dd8f4621ac6c0412b8afe0d346a8812b26b14f6e14a8328a7b31efc3c753d783ae0ab29eac85f0b4635c29e9c33b03ae044415353d184e61bcc16c53c1815e4f029e7c06902854c0e1989302936b320c17b89b4a79b1f0416253cb807609229e4c0d504c11d4636e8750a78f01bc04e53c383ae092c3088248936b26d459c48638462098486f80c30cf6218c95953bd83b233129dac06900ce066a94bc069252d4ea60358208936b4ea44dc89b519062fc41a8823121a2072c9da93c327794ed60e5833b0462092c32d80270446437c31e86370c9e4ed49e2c73523b14f0e11890d10076072c03581a727830cec0bd80a923d20a9a95ad0d101524ad29dfc3b90c654ea66418353033a26e44da8bf1046243440e593a9277b08ac38b8e11055a09dc13a8043276a33229d4c23121a200ec9de8641042e4ea404353bd846243440e5833b049605ac11181f5277a332468b92e325fa4bfc39a85d6a77b193c33b93bb818235129dcc22b04464ede03591aca76b072c31e86370e2e175c3278cc4a76703548d453b1a4ea0ab29d7c03d0559218e431932ca62304d4988468386ba1a0a9d6c6670bad4eae8e691fca753033c13053a7815e09229d2c11f2197143c86553a38df204e416d53a1a1a20c74153539f80ce3d9a9cec58122b94e6e2b084350e7d4e6605a856f25414e567fd84fea70f09cc97e90c90e6a4e1a8b5d0c50fa603fc8b5538fa3221b22416c59506be20b29c6c27501e20a9a73bc1691cee0ca29c4d18b04c14e1e13990c906aa1cdc7b54e898b16214a33bd2f10cee0ab2344c33b1d120a9a341c6890d0647629c1c6d703a60ab28f8c23923e14e061d38410a6431b74990537b8f1645243158262a6f30744153525383a20ab2416c82d24a644a29bbc74105594dbe1d384829a2f0c5418e8d16a6b736049acc86303194bae6c092eb03194d567d993278a6e151c22f5325837a47a2889d32d22264aca98dc0a311dd4c5629a9314a3e71a348f95303a17a1e4419d85651af205e439f92f5863a4bd297fc737046a0ca297ec33b03b21b5c15452f380ce02228cac0b523294bc60ec86d705594bb635c8e10a4df034493752e984da1f1a942c0d325094b8e0b68275218d4b7e2b28331257a05da96ed12d08294b6e31d86d70e5548ce0679232a5af04449ac52d1844601ac11552bda1ba1f4a95ac0af004539de19d823f1ced4a5603a8206a52715cc2a85289821e0444011527b86760c7414a8248a4f312d42a8526f8196008a416d1ab105a01c4228526b8c8249e2933c5231ca9494e420882d00ea066a925c04324dd48ee18e830f0646453a91ac31d061e0aa2919c0c9004548ae223841498af315c0938aa4a43f1ae490f522384ee1ada90fc73d0aba2e423b9c7731bbd486615482ab009207828fbc90b121e175a8f9c35d220547c62128658a3d309d401151d98676431c86b82770bad46562b78186a2d71ae415751538f1a058a8a4c2632292099a8a7d0d724660ca28a4c0710411451e0e58224a28b0d74880514384ee0ca289ece89055d44ce19490d7046a))))) (q (q (q (ReplayFast.packedGroup 6 0x35408f826103ce0b02084c34b0dce469c6a84101820204243ba544983fa0982a23c2cf04c1511611890d504960114a21c5f503c545163469144a88342ec3cb92eb063a444aa1fc23121b6219c3ce9112a87b041c522543b8cb6116aa1cc5651c3505de196855f021605da86dc3310aca1e4485e90daa2270d348895437a18a43747f54ff786923fda86dc17921b61cfaa19c2310e970d6c3a552c1809a4b02a18c00d002a021296ac24f0496011496a4201808a010c1534091840202445bd542789120e9c252541b8ca21222a07cf811e7e036477b53fd818244529ddc2ab00920aa2048c76501214e5600f8011016d4de62c0834d03194ace1a692b2a6c3445401f82a6a66312742c783a701aa19e295ec59501aa351420f868d0f1612149f9849d09f1494e11b80ab084548961d392238b164e52048c0912835487e0948125158d4866998826481230bdc04851f7826a4c7a8dfc1e7023e0b02048c091283546f62fb8672921704440ee82ac856b08dc994422f837606e41314091a7fa024419e8351121609cc0ce82010ebe46f415582a90222043c0bd81b7045e0ad49fe820114f62e7c911928503fa095ca0742b584e60aa40db82b4845f09cc2e088c9137a08bc90c42b5a7fa08044878a7b173e4a1415a9222a37b09cc38182d903e22b72485c20112162e7288ac2a7282a07827f4c5fb0ce5242e04893fd06a21d7c0ce8201121e242c53d8b6d173e4e743ce87a3217a21ac9968d510cf62e5c33b8fe915ba445418e827504ce4a140889252a22b0cf40b494271ee60aac154810f03a64a142eb81f504c93fa635c8b910aba1a5439d46cf84e61b5c3678f6a9ee71cdc9124f4b8afa1d3a799c255237925b6342868b0bad243615480492775242609a812f00451d2e06a8d450dcb50bc184c07504c102460d693fd0402024456e827306662e744fb8d7910ce242c487835104e607c416c86dd1ad20ccc3af86f90e061c2c5cf8b9705560aa4114857d009203c40348ddb0e92008c919867b26c10ad69b081fd004508be0f89222812308bc33d93fd0ebe080456e8091173a24344848b9f16da27dc88a834b06620ad406d830914f61d2c37086e70dca2e5c33b896d0f3221843e9873f0d3e178c32e868501aa1a2c3b791f70f4e074c31e81c51ee51d2e1a5874b1fd2219a15ac201173a27dc198834b222a2424486867b15ba4ff414092bd02f21e3c3cc879710c235443a5873f172e1b84372869f0bc61974342868b0cee1dbc8fb87a703a618f40e18f32845f1d7c0488201045e036c5cf8b9d16da0d2c1008add27fa0d44487890b13ee4454198830914f63d2c7f488671aa22e5c06a82b504ce074491a4fe98f2225b27a5c331243e2e4442f85a305250c26959879d0f4642f4435873f0d2a4cb2117d3fd0ebe08041178adc856b03546a2936126c908be5ce8b9f16da27dc88a833102f21e3c3cc879710c2354439f8b970cb61a5434f91f10cee3d2c31e863723ed024619993fd06a20804051809115ba4de495e86b9286a46fc346826681230804051833327fa0d44a199435237e02dca189369003e02440b7823726c209848a186270cf60a045ce890d12122e7c5b689f7222a4af4396817906960594198878f0f32168c3cb88610e961cfc35386e50d3e197c32e876f0b721a143d3822f0bae070c18481d30c7a0ad47f451438e6a450aa1ac043008a0ab2a19c0a304021ae495e5379863a08dc05b804326f14af65ce92bd13ed50bea178266a86346fc05b8013046e4d84a17c261285b189c104475586be16543aa845109f6120a96bc56f067a4b5aa15d26324be061aa14c4b10aa1509e19e811126f150962c593f2a847190404354218f3e507e3c68160a83b503415481d30ce5506e1008b7aa8331ae407f9346a6031214241842526014e8e1ab93a2932b26544cb8022a82f15f43738d510a1e12a40948804a5d716041a690bb0f2e4baaa0ac2a70bfe0aaaa09c6dd0a0d504603b8142a81f4ca4011531186ae4c427ffc2731ffd04762bf850f0239503615485fb2431502e3cf878d02b95026111822b00d6442aa03c0f50229500643587a31a154ff61008b4aa797074c15453c580de04f29e0c06701094e2602391bea5a3163c0cd52ad8de60b6a73bc78d02bd25b66b88b908db302a496880228607165486642938abe1b62100c201278a0c0c398833b12e225b49fe82311a4a06b40d5857106b64b8c86382930daa09dc0578745246619ac332938904cd1b660828176852f019c035826084034ff49e283030e620cec9568d25035a06ac86390d70ae24f2c14c8297030e08042c990cc84031cc42b88e770cca08c49ad92e324664f0436c820104c14ab69fe93c5255939de19d94011cee501618e82970495500619d824d054a061a9e5c5710e620cec3a29405063a4f2ca0082aca7970cec14a93caa80b0cec194824105514ff69e28bcaa797091c0c3539fa3fa4e7c04253c9820a4d1a9e2c76506054f0e08f8d44a6b70cec0eb93a6a6370cec0eb93caa413498c01e9208a56b189c34752238b020d3413982d927f6454e36e811f26b5179e053817486070c0c2f383512559448605480a0a18b0cc438950b38cf64cb24dad1530f3d1bde19890c48cef12bc37686cf24450c0e181867703550c0e4da93c30cee25b44b885e704620cec0b5931b0c4e) (ReplayFast.packedGroup 6 0xefc8e155838c36189c1125581897617a4364557f89a21854375557d8c1a18caabdc06309b60e92abcc61b0c851dce1438772a88f0c74a235577820a507c14946838e661a0aabac57b0ab21f82ab9c33521b555b608286f721e655b2a10c12522ba0b94a1048598bda2162ab8c42108b91b2e30c86caa32346440e3556f86f61312a00c34d28023602ab6c50b1a2555ae76783bd1da155a62bd859f22a2360266cc57919b1216642c8386a68f05d4879859aa43715542bb921b268d559e092834929ad55962b58186a27b0cec0e5913ca87720643c890bd02f24aac051943a821309bc0844d1784ee25b468b552f8daa54baab1d32d22a21682ab0c635081d557e29081a6a64737c43619322a34f0bbc8d353d185da4f422f3c5630bcd440e1ad9102a6cf0cb49b342b5819a0ad2a38c27d28e147c634291f09a030c8c013865b0622093a3ecc0650fb133261a68d008cc715c4331422f845e33229a4c58b26914d462c093508e2318dc3884da18ab23682997c077265d557619e9289264a0abaaadc51d0a32318aa36c16d28d94ef62f893bcaab31be427e530b8af24c2c2ce555789da54f2a6dc58b29b5555658d8b0302562972aa9c51d0a322c7aaa8d50f29ba553e77183d11e0155368ef82a6aa9715e42bd8a68aa93144428b899eaa8f54cc93455458a861202aa1c075237555063c8817901460cec127831d1af154fe06f80db01c63a62a61c58b09fd3a4607580e91d2114fe29f94c2aa7b01dc1db5105a20a167aa9dc62d0bad54e69758856aa630d343ee4f1baa623a940728f1aaa6b1ec427e54c5a98a54d40758ea4aa6f3b3c1df8ed0a9a7534c1c85535a98a3e02a88d50f1dc6544478055338b760edaa98c0db01be3a6aa97c33f0e89336666c859ea6174c2c40b552d862a0c2c1544205840a081c1ab81351ecd54ae1cf8d1110a5495692a8488aa53006c00680baaa2b06dca8a55278ae21d12999c071266554962a1854d08fd548e18e82732291548603f8162aa3f0f648294fff82d63ffaa8ec0b329a6116aa8dc13d09fd54660239268aa1f543c82f83c120f5545e77b8fd502923e92a8ac1bb0495544ea878ee32a230efc776550f879a0f64824550d8aae155463649a78ab215544d3550b80b238c2a84cef71faa053c81755078cb6009a999d333246e3f8aa82c34d1c4d540e0728f36aa030e141c78f6f0bfa0ab2a7fc17d219a4a22a7ecef701ca3cfaa7dc14f1fa953e60748e9a9913146464454f78ab2155463c54f58a322922a79c5190a2631d2657c5190a2632baa78c519196d534e02694d2a9df3a5c0748ed2a80b0ceca0254ed81aa069a67ec57919f949e62b6845684eb09d4190827724f153ae19e932505560aa40db9288a9d315bc22b54e7a35613f2a72c315055d537e0db94de8f0315ec3c0818aa6a715ec9a9818aa9c7080405c40d78ab2156c2ab8a408017002c00480d6a2670cec89954e18ab2156c2aa8a46a9bf06e411054dda0e2422c1e68ef6a9b7495423f54d98bf20e3a882d1050319535e2bd93530319535601f92f2a43b1ccc139921ca9a70cec023804b227953461db85c70969533e278847aa99b01bc03893faa997165c0d654c98ab2155c55e54c7867a05a48f4d0d723d20ca2a62c0df01c63bda650c5590aae155465054c38a8e1222a5ccf7b01be3b52a58c51d00fe125c1f144dd8aee1372897c013225d4d160b594b90335436686c873ea43f17dc9a2867098af487c62b5481a90252c42eb53df80ce4f7c04354c185e607c40968cd0a97f17fc36d54bd80ea442aa5dcdb303ca17ec22b54b985a20ca2a56d4b327894e0e17c9382a74f07349d342d185a252b2a5bce991e7e055c78f54b580764682a59c01b002a035a358d0cd0d621542a58cd59003e035aa57c47d08e6103aa56c0f70d671acc13f54ab8bee1b6aa54c635082946561a09194a94f01d4884543d820650f2a20c35528815266a4c9262a817502c0c6477586b61dd2a52c0490491524e13c9492a94704e46a251cf8362473c0f554a1a93e1b6a03dc137076601eaa4fc6ed095e13f28b9c62922e552760839346a9370d241a68c5ca933005408c54978b7617eca0454958a0e149aa49c2f31ad1509e2c594271cd15246005801b0231523e0aa9346a91b148c252548b815e061a8a9c35503e20d342c08d6922a60b625c4cb9d0cc22e22a3ec1cd28f952261a18328a90f073c11154858492193ca41c5fb0ce1520600e801701ad51fe40786e885870b941615437866250daa3ec0b3049151ee35a84b104fd50fe1a88335287d51e613d82d8a8ef07c41aa88628f7314d43dc547583e20d5486f547387e6021aa38c4b30d6d51be38687190d6d4da61ad80d526d1508ea118220a8db1cd413e8328a8d7006c00680b8a22742ec3cb9112851b1b0c2ae8107051951a62528480a8cf19ec3a4428b85ca0a2aa32c3a7082d518e1978feaa8c305dc86e8df0a8bf06dc0dc8222a8bb11cc7b3545b839a02cc1265459807602e2a2bc5bb0d1d04260948108a1cf09e416d4173a1ce05caa2ac61f0bad514e0228220a8a31a34131544f8c8208a299cc35503e20bbca2787a310d6360499686dd0cf64ce2a27c2ef069a1604959818d0186047ca25d44b19a151366f88cb4a8970c746b4541fa83e1e4a8d3c1f1025a0b740c88cd08eeb1efc3e3822d1a8a)) (q (ReplayFast.packedGroup 6 0x367a8e7c4eb0e0147261e683d91c2546968b685b6a2c73eccac64de7877e207e7d98ce0870339941e68cf283d337446c78df7103e3832030c06119e638e41e08e1c80c3018467083cb1c2501861de83d719cd017639b854d064e150c29d81b7041e086402e81e907020184386916306e618a48b985e30bf6374c2358de69ba7374c70e83d11c9d379e6f383d50d3e38928b1c70d06420c6c16b87350a861ccc2a484ff0e02188caca83c91bcf1a647364061870207a402e83b90a86152403085071bce3ecc6d283b91d15379e1dc8fb31769374e1ea83db1c2d36ae3008dd287030e0402e4da59b4a0f141e88e129b4b38cc1df8e16976b2ed41df83c91c392ed671c83d51c25184e7d98e1283d301740f48381877200fc8b241e9843a083c6f282191c02367c15b831b064a00fc02e83b900c238f419082d710264a7c130854303362a0c3db87df0c3201948e4406180da01741dc92c680bb08741c0806100ba38f2030c381043a473c10791a51bc901761c0821d239e209410c8e01041e37940308d9f0e6a1ccc3098d5300ba37e40f491970c0a0acc8f08e7e8c270874107821907020dcc8e788251c02379439b854d064e150c29d81b708fa39e430981eb176a0ae48b98e7e976b39e42fd87cf8d2a39d2030c061056e07a21c0d1cf22da209410c820f06360c846f3883321f21f3c16b8bb50c1a447c8b1838100c2481c96c8d411c1237fc121847d1bed0e0639a85430e6615246c78d371b36565c6d583811b2a13fc032870125b2188c6d243818e6e153419385430a7606dc1b9862922e6178c2fd85ff1b26368c6d3838108da36628b1c60d22c6363c9068dab2b2f0ae40f5520da41a3e3c6ca51638c1a481c8ed8e0d241a3e3c6fb4bb5841e1f3c8e7916d1b1a2ed4acb8dd900c60e825dac7cf041e363410c8dd1007e2ed4036959c976b054c6f047cf841e08646f3883321f21f3c302860d22c6565a3e7d1cf104a1f3c9168bb4a3c313ec3804bb58f9e083c8e7916d176a0e846ec4bb5841e08646f3883321f200fc18d8321176a0b648b191e11aca56846ea83ed22c9568603490f71bc256761fb8086a3c301a40e483ad010d458e1078373007e1cdc39a81b70bc6175c6ea85ff03a637b46ef91b31ac92ed61b987370a9a0c9c2a1853b036e18a490684f922e6178c6f083f30bf617fc6ea8ddd1bd20e046f647cf841e08648e78de7106643e441287370a9a1cd419385430a761ccc0db8001176a1f3c1b98629241a13ec8b985e30e0217fc15981eb1bc237548f68dec8f9f2ed4000820f0432473c6f3883321f220948b180652b421f3c0f582b310711f3e192873506361ccc13181eb0c460acc2f187011c2613bc71c87cf23da35bc3d78e46a2c7083c10c8bb5043a473c6f3883321f245b4192831b23c2098c034803f010e188c2f18dd51bb2017c69f80010e6e1cd439981b708e652bc6ae84ef22c61c047038de9004217ec74051e19bb2017c69f959d105d2ed61078219239e45b44128bb523c256846ec805f1a7d568688f80651a8d47868f095a100ca07ac15c8e4aab430c8418d82d91bb206440a0959d899e45ba95cc52309f947866fb80651ba135766ee80651c652ed6190831b041e086416c832523c22ed41078219239e209401f92b9223e357415c8d40a57334fc0718ddd07e645925dac3210636083c10c82d9239e209419292b904c207ac5da8d3f07e6038c6ee52b986420c6c107821905b20c948f0d2b91071473e10e820f043220c46f38de50fa2473c9328e3c8bc71cdc39a81b706e218042eb43818bc612ec2188380a39f087410782190e6e0c942a683270a860c6c29d81b706e6478471091cf1cfe45cc90685d90bf617fc0e78e651cea39ec25d91ed070200cc21584311a56394c8ea83f304c22f428e7c21d041e08648f08e2106d20dcc6f28e010e6e1cd418d8321036e1b7430b82b905b256742eb85d90bf617fc73a8e7b1bbe1a9c6bd91cf1cf2379415c861700da07ac3da880f0dd6133c88781c907ee367c0a98e64a39f191c8e7559d9bca0ae4192831b0c4a098c5da83ad07ee2eec73284d502b2367c0e48d7aa3c30dcc6f28e010e6e0c942a68735064e150c18d853b064206dc30083ed22e6175c73f82d90c4a0ae41318bb49bcf00fc39b8735036e47841b995990c02175c312869f0d321a8c7418de71cb556661b987370e6a06dcacc85d70c0a1894ace959f8d3238a2acec5df0c65566e34c8e82ab3317ec2ff95910c1a564e34f8de8ab231a7c7a78e86a3c30c9418d959323c2565cac882612b321a8c2398ddcab333d3c9328e131c8e4b9438c8e38ab23565cac88df71ba21a8c6fd847321863502acbc60b0c1a3762ac8c7370e665644311868eab233d3cac895971c5e3a3c97287191ce1565e15c957d0bbe434c70955919bb256146ea51e1807e1cdc39a81b706e218042eb86050c46478434f8de911f61a8c6ee51e1a3c2564434f86a32b2e493c72088fb1c65565e01888fb1cc1564670693910bb61a8cac851e18d3e3d3c8f086a32b1d478620191e107263a1c22386a31cb9564eac995958d323912ac9c60b0d3237ac34f8f4f1d063a34ac98e2911f61a8c72d5593a5ca1c6473655919c0a23ec6fd558f9cd623ec727558d9c7a38841e08cf6ab17177c2ee8e2cab1308640465587891e19846d055858bbe) (q (ReplayFast.packedGroup 6 0x1a9c08085b8929311ac2fd890119f61a4467f4901800a022a0eac0050c12075467b83b923a518260db85f528a907561eb83d306f20ee40028e531cca075430489011b3e1c5473f92771bca0afc192831b08d611b41358ae492031c54002832506360c8417087d9a222212a304c4ed1d15075603e83b9000a0c9418d83211c0234fcad080771b7a13b473f910f0c5a4cbc2368de504d60ae4572405d8e6a1ccc31491ce805349dc4808852800b182401481d51c6600141088e3d00ba1cdc39880e51a3e1a7c72085fb089e19c20eac1b7000a1c840e981d50bf618b4304805d041a08443ec8d2912920014108820d00ba18240db87210bf618b40ea81d30fb234fe8f08e009a5337ec0a78d988fb31f647298d158d3e395a3eccdbd0fb2252634f869908d63a0a3ecce012366568a3d7ce7b1c4239fc6bd86a70ee51c8639b873506e654ea304c0eb00bb00a4002821100ba1cdc39a81b719ee339c1b9862d0bae17ec34f8cfa889313448b7402980ba00a4002821119ee1124304883122da182c39b87310d3e33ec2fd86711a9610ac67090e50b6d18268e195850bb2352c67045db89de0fc2224c005042201740148cf70772379a193c70d1cfd00a601480050422083470080eb01ca037c0ad8155029e394c6958d531cca35ec6cf819126f900a600287370e6a182c1e6832706e218048c592270e6e1cc48fc86a30d32396c0148e82864f0f34002820d064e11246f98e0b0bb607440e59585005a20cc87c8e030856039406f8d19235e3502224c0591c6211222edc5ff0e6a1cc436d4449864e38b40aa814f1ad61ebc6c943f18e6a1ccc31582d50e010c9e1e6860b00b2375a002c05d1292480c0028cd7089237541938dd9059a37841f887151bdd0fc61668de10e4237b41ec8d29106620c487c916d1bbe20546b28d8d0092406a193c3d9064e37843908ded0e2a37bc694883321f20fc2193c3730e6e153419385430a7606dc2ed8def22e617ecac945db87b2177c01687350e6218249c890f71066359487c829d23da52fc6f643f19bbe359414e811702f60fc2224c05d000a335c22480eb1bb91126002805d19ae176c6f080e501be345469f844923ba56922edc60101d637741fd819507e3039468a4005a406252402e83f105f2001467387d919c2176c8c183c919d6371467945db87e2017490185db10620014673806523491f661f8805d1292480c2ed8831104a447c663800519ce019496c8cff1c92188c68391db199e01bc8b6883321f2177c1df920f0fb233cc07887211996481c6814e4980ba178c7188ce0800b0fc402e92030bb620c4412911f198e11f41f8805d19fe01744a483f10bb620c441292d900020014901911f198e183417d82f91c923d34679920d106643e40d8870f0e36341c68185dd0d4e47b44138ce10c8e36cc1f38cfb048e33ac920c0e919854836192831b08fa098c5e14f4d87e201744a492030bb620c4412911f198e18340f582b30e2a341c8ed8ccf09da4902724c3f100ba252490182f91c921c9c6794e4987720c9418983d507b6338467586011e9a39246d95207877e377a6a5c7370e621a8c34f8ceb005233ea2edc3f100ba176c67086012406183439b87311a9647e467d86a30ce2111c6754d4b87e201742ed8ce124060ee46a551eb99d60f6c6794d4b8d461a7c6758d8319f5176e02e83f1240618342ef95850c66339c1e88699240e33aa1f8d20307e2176c1e6805723d5176e1f8882510621ecc87c92031292567c2ed8d4b2b7a178a6a5cd4b0bb7176cada958b2afa0f841ec86992419176e24593bf2b66176a9dfc60d2b824efc6c155c19f660f9cadfc69f1c81567e90189492b3e178cade82f91b8956f63518e330c4a56ee34c8e5aab3f0fc43d990f92406567c6a5cd4b07be0f6470b4d4b9a961a8c70b4d4b805a380c2498e330d32037c6a58e5aab3f252439083f1104a20c4901860d2b16567c1ec8632ab3f384c973c46b2b3d37166e28db29a9711f46a54dc5809a0c9418992e68bb7176c2ee8e871cba371472343f187e2480aadac7350e620a7ca5f55b38c021cd4398829f0db54e169328e3d08da56da9bec17b2709480e4a4821b2b66480c6cf52e7a5ce4df4127520385f6086c02e8cf701d603947298d2b02a205247328d7b0b62480aad9c94905e6086c02e8cf7064a0c6c06f95b31aa656d413155b98e4e3992ad9c0df2b6556de06f8d52ab6b03ac2398e52ab6720e46a955b181ca34aa4a4c05d129208a2ad0c3b909f256328b1c3b922c556760ad8e64929318dc4a44fe78b6a393a4a4c1b70bea5154ace95a100ba1cdc39a85e30bae3f9cad5870b1bb20c6c19082d91c960ae44a4815b1c7203ac2038e329fcf150c18d8733064215247f383c10e160b64ad68641131a252437389850e4613f2ad6d2651bdd3f9e7f3870b1c5d3f9e6ea922f0f6e1f7c7f387231c395676ace95a100ba06dc67b85f50c6e178c67094552b5a56be3858d06ab5b339c66b82b921a60de4ad5c72300c1515639b873506e65152913c3cd00b2489aad4c37322e5569e0ad8e6eab4b055c6b255a382b605546bb55a1ab4237cc2f1959d0c6e3802ad0c05d19b656846fb83c124ca3742ad0c7370e6a06dc1b9959d1c0217d4a2a559d80ba18c41145597886e0e0a906ce391c3a39b431285e2a40f11ac67f51e1829e) (ReplayFast.packedGroup 6 0x1cdc39a81b703aa104c2fa894883ab15342a18d3d0109023e0e48457073201740028d73058e2c740ea8b290e4e35dc20884bb011e3612163c005086210cc6bf8d551a1907560e484571ae60b1c0ea8d770e3207246b9800506260c8415581e3007e011466580e71a190b1e00283130e620c842fd85ff282a35fc6c2843116522cac3618afa83ab07241cc805d000a0c4c3988321036e14240ea85ff0bea50546c2840f1885075628483990e6e1cd42a1854903aa13f46c384d111ca2c84129d5610bad075612984d303aa357c30c87b11ac9094e28483990e6e1cd42a1854904a613fc3d88d65058e1b2c6bd87df106a4b92163c7370e6a18742eb88e30e0a12ec6c2425391ca2c842eb861d081d075639a8733099e134c6af87b11aca01941d090d30fbe0acc41a870125ca18746bd41c980ba00140e482530c16075485682c722be43dc418916d0486357c1938d870f623e3c6b243278c161122163c1d5039200148568d6b058e05346c942c783aa072400290ad1ad64a6c0ab8ce083ab094c30581c9080e0e6402e958b064e18cc418916d0486364c2db81d5058e33822dbc50900ba00143098b1e864f094c0e482cd0c16017419384bb1a0607548af8da7106245b4121432784a60174305911b1c61094e0e48509080e0e6402e80050a86152471082531cf612ec58f841503aa13fc6cf84d3165d094e2038e21039214241cc805d000a1cd439885ff215a35ec36d84bd053e2c7c20a803f1c0247f40a98d9e83ab00fc00291fc8393017400285b7198e075419387071c3a37fc73885dd0c163d3c419883121f220948b692071a6e35dc67981c91bc21ec49698d9a839301948f282530d96366c15984cf03911c1e3838409064e16dc3868e2f2a16341a383c3270b6e122c02e80050e621ccc2d78b25164e2c8c2ac85790b32205c40c8797217a1d343a482ff0d221cfa193c5b7080e0c9c73241d58b6e101c0ea8e651cf61c1c73f41d58f5e177c0ea47af998e16dc0028d27106220948b68d290e32382c7168d371a06236c6d388130f5e37b269bc60b1c4534a673887031cdd349e305805d0c65331e39385b70e1e39c2621cb25163e1b0c57c4815807e0a74a4c4613a53610522dbc61500ba00143098c43102a387471487190e4e562c2db8d36902b2054583c7310e660d942da876a902b310c583861309160174002881f102a349c2d787330e622c9c5928b230ab215e43ee82ff10931a7c6d048158bbe01747048849102a37aa621cb070c261b74203839900ba00142a1831b064215247328e790e4e380466388db1b3e141c16d8c42998f380436e831b0642331c6f28cff85b245a2583c6130dba101c002831b0e620c84694871908121c9c67f8e791cf633dc7008cc71bca0b6491782b90f6a2c2c58387c50d860b9a663ccc719ed33fe69484090e32184c30a805d000a562c69f88151c5216de4328633106245b42db4815800a33fc432881499ff542c67f4d3f9a521c64ac587270c26017469b8d3f1c1221246f54d3f88e6205640a8e309a6f37544248df29a53101c73287370e621a7c24e94831cd5349e2ef805d000a37fcac2883122da21246f088650b6d21260328848998f2194adb4815800a01640318cc68b6f017400288150b6e0164663c05f1a9e331c69b88db807e10248eb47cf80924a42309c6990c251ebe01f840922b1184e36e867b080e0e64309862f1cca101c02e86dd0e321c9c70087af0f9e01240028d551a56036c6a980711a4e039467b46138c26236c0db87350e6e175c6ac84070d3200140088d2719ee1a5473a8d552b61349e204808a91b717ec34a84070d3239d2309c4070d323992203cd29080e184c69f85f5000a1cdc39a81b70c6a175c008944311b60bdc2a183990a921b7427e83130642239438b80e509a2136c1558d272426366a69fcd29080e184c2fa805d000a1cdc39a81b70c6a175c6ac801128861c2c73895ad04120bb40ad8e0c9a5300142fa957900ba0014192831b1b7632361318ae88c270014309840b29aa150c1cc80050bea55e49f846138c2656bc6818ce10bea0e6402e87370e6a150c2a481b70dba1c8c67984fd09761344646899f129318d42eb4613800a42b438e8ccb19e61c7c0ac8cda80bb184c4a4805d07723eccad54457800a153429d84591aaa115a309c613129201748b14a3da392339c1df8ce08c2701744a483b90c26379c673461380ba0ee41ec83cd0c25263e8c18ceb079a38ca0eecda503b925261dc881f800a023238ac54327e1077671083bb1ca506c671c8e65078a563a049c093036238e41dd8e4e83630f3c1de8e328127384c70b83c31c3901761dc805d012606c202ec05d0c120ee40ee8fb31c41077602e83b907be3ecc9738e1683ab387438c958a836301741dc881e80bb06dc39a873706e601742eb862503aa0f641dc80930d3233fa080c3250636098c5724093800a474a02ec1d507a20f541ec83b9000a01748e98cea80bb17fc2fd85df06d20c6c190809300a201dc03c806d199e335c6798cfb1a0618342358cff0c8e0404683871505ae0172080c1b10d4e0afc2dc92af2429024e2dd846d0bfe17ec2ef836906f21534189853b076e11ac4a4803f009201140ee8cf319f6340c6638cff1996061c661845f2aae13ac3038647098210dc0498ccf1a0e28f460c898f00b6)))) (q (q (ReplayFast.packedGroup 6 0x1fa23d7c37306ee15d42bd85770af21ebc46288d10a4634223d7c37306ea12040c887af0a4626cc3e7c75f03591ebe1b98371081e4db432088e48e3f1c4c4c846e18b6a0dc470b8e150ca5115e25184568c2712f419885650dc2184c24d871d8a12148c29289ad134612a414981050e0f1e4c3fe84c48c27184c383871d0936268a38ec48b08ae2642383c4bd28c21c1c24d86928e0f149437047058d2651844d146e189161b2e1b88373081e104434ec0190022190404244578ace115a349c0911279194e2d385ad219917966b889908bc70cc43c890bd273605e225ec5e5130e126c2f28987097a15941b983770bc6167c2ba85770af22614684898c8c2710cc21888ee8c13437495545ff8f2242f437b84c10fa51796a1b897d0ace16d422b45dd8d7203fc96f44bd8a1212f22dbd0ef103112f625e943712f912f62db84bd0bb9178e40c87910dee04144c045dd88ae159c4c3857b0af222ec4c692bd123d16de25e856506e2115c2b389872876167225ec4bd0b5e261a25ec48b0662168440c87910526260222bc37506e24d7c22c865b014623ba223c4bb097a4b7a206c37306e20f741e59046870f13041c342c78c9e194c133429f8bd600e48c89580853b3e740aa902083ab10cc68e405d888e17dc1c740378c9e515c3384033809a00146e090b4800b1cd439b805d00660dc430085e303aa0b1c2068e4f000a37ec01b8e53053a462cadd429d853a14140ad8cea853b3774719924f0d3239843118e5a800b0b1c0ea840d1c9e001401992c10502178c300805d053e1f3c72e8d73097e00dc72985dd2b76189431386231c66357414e8e60806f103401b803288931bd427e440d80660134200c60122590e0e1218d8e858f00cc801838303aa0b1c7294383806610047d942c783aa1c6472e85dd0e4e075401985e30c0a0014960860100ba0c4c19086b9055636ac719917719d601648fa42539c82134401841d583aa094a14ec6a7241e4674364425381d600141298cfb1aaa4902080cd0705720402129c0eb04a6075434e8cf683ab122c1c18033000a01340ea42538066122c01bc5e30c12094a019c03701d600ca01bc037053a1824019848b08ae1a841638e40853b00dc002829d19ce00fc042803309160e862a685431a790a76002829d00661a8c67b4383800a0a7601f9228806700dc14e840d00660e8471e838319ed0e8600285f50c12339c205957907423912019c40d053a00dc2248e3d0e4a00dc2db8635006e16dc2fa8033000a1cdc39a8731036e175c4748661093a23822dbc5f500ba001439b8735036e16dc46e85d68b6f37dc18d83210c3a18847258cff1bb11126304840d053a0174002832506361f649c28de4881b0a7434f8032874300fc33d80050a9a150c9798488870700fc03683f3120100ce01b83831c2639041d08e3d2b2a00146aa8d1f00660e8471e85df00ba0b1c2158e0321f220cc06d8d4710ca55f46ec43a1800a355468f85fb0742039467343a180ba0014192831b007e102c6fa957919190e0e0028609070639d46aa8d2b01ca0e8467b438388d60e0a203d1ed21c6457a1d0c3f323a50e0e02e81b70706566c2fd87212b310e0e4188825036e1a6474185fb0e4237ac88f846d1ab50c9e192831b0fb10a7639b873108ae0a7401b8e330c121032158c06b010907262a69544811f385c3518e20806f072401b84570e6e1cc404794831c49094e30d9524811f072401b86a11c2d00de0e4845700ba001439b8735036e094c01b85f5011e10c43098b1c811f00dc2fa8253011e072422b805d000a06dc158871d0e3e393c0ac8dfa85631cdc39a87311cba112426086130cc22cca01bc253011e072422b80050e6200dc2ff82b10d3a397426084068563394c73d843109822ca201bc2530bca023c01b81c908ae0dac02e80050e6e1cd43988733036e0ac472984311656238446f8b2d070619742eb87d10d2618144128e790ede462c3118de51cfe1b847f642b18d3e094e0e484570e6e1cc4129829da906395a129c08f0392115c1cc805d000a1cdc39a81b7064e0a742ff82b1097a2c7c471825285631cdc39886711cd50a7604783270392115c1cc805d000a0ac414e84c1163e104420782c707410c9e04781c908ae1c6435182b1058e39d41d08326856303fc00283130a76028c2198187165204144ee429d800a3a1c6aa8d32811f023c0e4829d056233ac2db80e51a45184e47089488b6f001485681c91cba0e6402e8d551cae103422487230821112658f84bb0e46393a206c69f1ca50ac614e808f0392115c1638e57000a42b472e87310562393c25d84079666198459442b1858e0014856804900ba101c1588e52880f395c72e85e90c16564441990f9080e348c04280132471101e0199596858f1cdc3989482853b001404790ad0392115c39b8731058e10c4219829d0bea0c9c33883a18bea017400287370e6a06dc74383a10bae18849328de887432374471840d097639aa193c005064e35540758cfa864f03ac661429d886610c414e8327103e0e846958cc300b238ecac243a1800a35547028cfb029e484c6d14327800a01240e4839908260c9ca188114864f10cc0028049010a01440bd8e311a550a7600290ad03920e6402e87310f9e0a742fd8e871886205420942c7811e072422b800511c2017458e80490732) (q (ReplayFast.packedGroup 6 0xbcc76a83a50bfe3c1c2f480031dda0e741cd8f090d4e0d9c3a386e9108e213c8cd92af0d92465c1428ecd04223b1a1b3c5c10b920ee41b883732a263c043218eed00063c2478386a7074a17fc2f4839b0bc616941c38061097621bc4d583670ed60d3c491890503e251d4118938a86cf0d9c1ba83770e7215b43628551107e11bc3b7867d1e0912ee1dc85e3070e12921d2c3a51e0e17fc2608ead07720dc41b995131e02000c77685e309160e1c392870b1e12136c26c84bb22b639dc40d44bb9e1217042e48643004200444de86e712a604641398e11121d0e962ff8f0709820ee41b883730bc616941c38061094a3ab401080110b2243342b78114800717fc1b8837300c212ec2d28f070c12267c1bd899300061644866856d0ade26bc017889c800717fc25b837b070e26b42aa887106e20dcca898f010bd2178c2458eed19da33c41b389b30af21c2c8ad8f09102e207430a86a70fd21df4001864b0c921a92001c827101a1f6c3b680030749182625d837106e6544c780837306ee162c30444bb86e617fc1de84bb1de5182638584fc897717fc25d83870c111b86aa489ad0a1a268a36fc37306ee4a9a329c9930cc226ba304c51d134517fe1b88ee306e63b7c1e48ee5070e1c2c77484d10a3a0dcc1bb92a7135910362c885fe870f0dc41b980610c120e1c32983bd0796337c206465d87aa3bba329c609070e0dc41b980610ca6339420646538c120e1c1b8837300c24e4c206460986e20dcc03085a50bc610361ba83770819178e1b983710bc63b8c77683bb1ded178e1b983710bc60f1c1e990488bc70dcc1b89053078241c22d2c37306e24e4c67744b98af60d248824447911214d40108019027a12e4454834b0322154c1b983750b4a111c28c88988b4b14246be930a89731d7c44744478aa614d41b9802100320ddc0a1888909fa17fc36e88a9069633f2217c37306ee556202ac56726bd00be217802f0b660dcc1b884470ca616d402a444786e60dc42da8092881b16ac14fc5a50aa100be217837306e2111c2f1802f0a120e1c206829f079e0f6c825821f043a407442d8717209e0a1424a8692853f0e1c1b98371208e0f54839821f043a409c063837306e2411c1ea90730e2e1c2c83b9079050a1a9c14f440d885e0e1c1b883c3077a0f2482a821f042e407c80380650e2e1c2c82d905d0d4e465c15c87b5101e55fa1c3c40d06e60dc436f402f885e0dcc370802f07a60eec1e883870c1219721c3c6e1085e00bc1dd83d307720dcc00c8011010e3bb2017c6e1088e178c0178387085e0dcc83883c10c123bda1c3c447085e0ee41b9801906e20e1c92e84b90a5f0f649f64387888e10bc010801900220dc400f89a306f6265422d865b27aa4aaa017c3710b4220643c890bd0a5e1bdc0bc87d3255600bc05185e90cb6116c1c387d70eee3ed40639439126a072c48146e1888e10bc1dc837306e21b8482990470c263b841e6872320a91b8621783b906e60dc437086e320960f7c3098ede8dc70dcc1b886e10e464122370c42f078a0f1c1dc83710dc2184c77246e1885e1c8c1e383711dc618261dc86128bc710bc1dc80190022022c223842f06e60dc42f186090dbf197c76f83c31dc1197e1e783bd1dd518261b983710c123bdc7708eeb077e12e2304c3730c120eec1e88eed0cbb1c8c777460986e60dc47718edf078a1c8c77245e3888e10bc1b9837111ce178c40c840d0b420f4c1e383df20921c8c825440d87ae10322f1c3710f2242f42f181792556028c32d845b11c1178e217837306e2178c297840d208e0f3482984b98e464d2a223c4470972268a2f2c6090ded14461b983712ad654dc76a87231dad12e624584470a22206448290bd2556196c25c4511885e15942d0859f0a1214442ba85790bc9184e00c8011010d111e245842f088e145c2d084bd90321e446b844578aca4c34955442f885e02543824447a8c21a4a04ac5b30b5a02543098457088e3f9c32e85b51c99115e25e8457286e264232ec5a7219917fe1b983771a110b0e13782c2885f02543098565085e16842cf84470aea15dc2bc85090bcb0dcc1bb899f1a1226aa217d437085e12f41b888190f2242f40bc92ab0146196c886452f8f2242f40bc84372555135e1b98377118a3424468442f8c261594217859f0aea1c72217c095103217fc4c840958c2612f4198856502ca1cb41b386e1012a127426b852f10da17942ba85910b16164c217859f1b42266c4c988bd102e197c32e9569069a142c25486df0dc6389c3f487f5018a10722f2c613012a12f4370849d09ae14bc2b2871d10321e442f2471d86e60ddc2d0859f0a1215dc2bc89931a12266a297c565218a029c3ca87910fe2206421d852f0b3d135e01080190022007ca1b899489731e442b281711c3606b449c82f72a8110be1ba83710aea184c2b28535085e167c40c90bd2556196c3c881790146117c0538990885f184c3708704812b184c37084bd066215941b9837106ee411c04a871d20a6103c385905d09a247144d6409586e6184c1b890471c2a385c37084bd0aca05c40b287390e5a1ebc2cf8817103242ec3cb8791217a1bdc0bc87d32556028c32d845b0ae643342c8858b0972164c26b87e9085e025432487bb117a266c3ed92b31fea4cb226bc4a909ae23046c089aa8973264c4cf842f0972) (ReplayFast.packedGroup 6 0x11bc4608095005a1a4c245867b0b82008400c80110ce215cc2ff85790b3e205c40c87970f2242f43a486dd0dbe0a740b5945d219a03040a18321062622848d382f1222a204c6f888f2853b0254016848b053917fe2ff89c091831b2c2458095005a000c33d85cf0b9217040b488770d1e11bc37188830ce21ebc46490cd0302060c468819d118214642d090d5116523064d5953111812346365887708de0254371876a919b19844c848c9812a00b4365887708de1b8c33d80030b9e220c2e0867109161dac462c7af033a2284459859f117b15e42bd88d09167205c3cb88ab265a244a450c005064a0c4c125489d86e60dd448993511155220e24e876d06260c9400288fd016a092243bc09510e30614016486d86ea0dc42b780b508b11b2e04a802d0cf6173c2e481850d1e21bc365897b116e025401684d700060dcc1bb932d069a21ac3d187f3031a047ca61886d1a162612436c373069a025401684d7031e030c426837106e6103c3208411012a00b426b8d9d10da00641ba837124be1162365c095005a21bc0c280030d96263424d88bb069a1f742ac8765131121be1b983750b260354240486d812a00b42bc837306ee22f41a6818d023e530c685899290b719bc93c43678b9e17041ba8371272a116422d856d0ce50a7634985790fba167c17f834d103221dc87788bc830b1d7c41483030b2a1ccc3a3859706e600441bb81850e46216c4b583670a46141c3ab895d02720a7424a84470eda459425287d090b720a42cb8577035a0c0c2ca87330b9e1704371876d030225dc4b086712b0e23e4197893324fa246a42cc1551f19213e4908661125520fe17982dc8b4b16944a781271165154e2a9869302d24332414c597103f1d7c0d5481584e64452409c8a302ee25023f8c883005e24aa3edc59106e600641ba801f22f211fa3ecc70d22511f461b983710fa24d2c1df87d7879a3b823e8c37306e2411c29790728f8b166c3f8881c8f77144c09394d6860705ac181471d8e3a21da3d7c5590aae26623cac10728411dbe87993668edb05a42b790cc8e8704a4abb471d805e2332349c55b0aae2252181c7330605131e0bb9309098d078e08c8186805b00b40f189b9065e1a4a0f1c76512e100b64878693050200b445081690b82008400885d3068225c43af8765137a26e40ce83611192249c118911310ae3fac4cb80b5049200140f1832928ee09fa016c02d12e110be1b9802100320ddc291842f2a351c161a281868dc30ccc37046e98daa0cfc155435984e60d64956402d8eca00b2371c73102d215c486646e184e60ba415546c985f2072c15646c7a1e61682362c0c303151a7640c90bd1be1135e2ba85790af615dc26b451186b24f42206c105268d0616288809512e206144bb856d12c2123c2b8888f12ce154c0088371003e10344b585770b3220643c887430172179c0538f3d09823d22206c511012a25c40c289770ada258424785530a6a0dcc1bb840d09fa10bc4bd86dd128e15e41a5874d0c9745442cc4511812a25c4216c51912cd061604a89710a220614216851312d510b604a8739081a1daa0c2c64b012a25c439c872d0aa6173c2e0837112c219c433090611cce1dac206896b0aee166440b8819217a45c4955888f12ce12a426087e91f5a10b40c28f468c9702544b8848f12c214462b7802f111d025628880948c1308740f145ff805e22a2288c4a106e60dc4208869d0a21178e00c8011233e013a288c37306e2025426cc4a1081d12eeacd8e74812b000c4ae81a311261d9c04a8988870f2624017889285cf198448142b38b0613fa14ec02f12ed04561a89180805b00bc4dc400380220ee400c8087077217242e0837306e2000c1d2864306e20dcc00183a50bc6136438b870b005a1d1c14e8211081a04542ff429d8976000c1b983710566420483f900d0d4e48bc15c861705390ace1e0906520c6402430a86a7245e0ae414ed47f0f69045636284d9246a1b141b9837100064e4c01080190022045419e921d0286053c288402d86e20dcc00183a50e161c5c2f184d909760e1c010801900220a7401683c1210241fc35386c7201a08447f99273050a18243d587390f8a210c3b592831f420b9c08a814f0566192c28846c786e648bc15c81550f6a3e843e286c505020b9a362c0210022046214ec37106e6000c1d2870b0e2e136425d939300c2008400c801120924194831829d1fde4b14804882902aa133c26d8f9d1f92050c09f83572276046214ec4bb06e20dcc00183a50e16419438b90630d4e13641c38021003200440159273050a18243d587390f8a1dac173814f053a0acc7e481150c97067409e4649a4fe1312304c02b24e617ac14287ab10861b1a2ffc00309b2055425d837306e20a741e08fa08bc70dc41b980030e4a0e922d2c12502522312288c4bb00060dcc1b88fd107823f2226cc4bb00060dcc1b890290782408225dc37106e6000c1d283870e161b7c37043a5aa1e0f2c1f083d720950e761de83c91dc90e6e01c885886cf25ec378896a80070dcc1b8800306ce544c38b8f0086cf0dcc00185ff077a0f5438b8eee80070e1c00184cf0dc2000c2e4837300320dc4a898f01074a0d9c159870b0e4a144478486e7057226ac766878b22150d9e1d2894d06e20dcca898f010e1617042e483b906e20dcca898f010c86))) (q (ReplayFast.packedGroup 6 0x142428c875b102500be0018911005e21f200fc2e91fc5000e3b280950112094c00f876d093a10342c585270005007e4788365012a00b4045819d06a202242528011003e02ec2e785c10ce6269c19b848b04a60dcc010801906e20ddc0f0926b03ca08a420a81f10a4604f42d288ab1e5a3b0406c878083cb00442e081e503c2022c0c28169091601542ea8019003e102410784d704ca098c2cf8471063a205c40c94ff085e0aac85d90bd0d7222ac8b8838686ef025401681850116022425285cf0b8219cc2458373004200641bb88d50c82088c0e281f1081204f426b94c30b3e22cc2d286991fc10e1e4e089af06cf0d3468541c586ca08aa044c0890b9e17041ba8371038a0d9a0f5c5592a090716a7487650ce5022604a802d070e07ac1c38373003200441b884950bc641d482b81c5011217fa0e2c371092a178c82b837320ea154c1c381c5042e17fa0e2c4950bc60dc482b8613018e17b402a909d06e641d480980650c2a4b643d987a9038a12ec7a1461586e212542f1905706e641d41c385fe8c2712542f1837320ea0dc482b8553070e36e42ffcefb078223f22f1c5cf238d154e2e785c10cea12541c3837306e241d482b9095077e23f224ac76501150e1e2e785c1070e19d424a85e30d2a154a2f1c0550b6f427434c90948aa701541b890590022007c481843701763d1225dd1d5090512562e785c10cea0e1c1dc837306e21c8c2088db9018e1d940459057211a1c9438b9033217e427a1c3c095093600b2129c05506e654941c3800304a6103624e88fc84a71cc42e785c10ce6094c02a808b0975094e39885cf0b8219cc20683870a860dcc1bb870b0c8213f424e808b1cd6094c472440d870e000c47e43878e461cc42e785c10ce60e1c02a869f0d2a39e21c3c05509750c0e3bc873e80c70c9403142e7878a0f7c76f429d91d6239437388d884bf00b404ac5b3012909762ae84a9020e4c8a12bc019009e43341898325000a09220f5c491092e25f20eec34b0fb9060e28c840c828f4364996408b85ce244202cc6711cb1015602c887100a9016602a829d0b621f6c2d4830280ab01642e485cf0d1e060c43785c106e60dd404585850ace0154240865b04be097401390cd0e6219cc436871d10c617fa045c0590b92173c347818310de0a74284867b005a051c045886d1225051e24d81dd2ac6051a0eec37506e20d9c2d088170f2e4cb442d871c828f21b4455408b86ea0dc41b3885b0bfd016614e85b300b1018e002824a80b30a74391802d0936022c1c385cf0b921a3c0c1886f053a0dcc3b5870d0e321c9c03180592022426c8399217206101661b98371236a01648239079204e402c2ef82b92afa46140f540638b92173c3478351070e00b43d785c10ce2060c437829d0a1219ec1b98021003200441ba85d304ba095c24081c90a8a15d42cc88b3066a092c19492c30396530413f4059a4ca0dc480b9005200e40542ef86a70ee63e44718878300b2018c2678ecb1bb63eea045c02d092a154c0c18387053a0dc438687190e4e022c82a83710b9e1704338869f20ad022e0c185cf0b820e1c3388373011641cc34f907481170dc41b9818319f21f441dc8019002207741df909b20624264353808b0b9e17041c38671030642542e4868f10de0a741b9802100320dd42db901104ba07c442693490ca6051c26d8fd68b6f1854010801900ca48b415c87b50f6e203c3ef86eb2af6133c09f8fd68aa71c8c14e43878b9e17241c385850d1e060c43784478eca06aa1c3c5c90b9e1a3c0c187310bc643342b486e310de069a0c1c29d0b6211bc14e86df03060ee430984a5070e1db4016848b0a1219ec1b983750b42205c3cb85ff0af24d443a7834706961c740b5945d219a149c09c8957005e111a1c3c29d06e60dc42b690cd0e4634c46b68d2e83071b7c016846f09160a742848183094a1db41c385a10ada205c866816b0d25060e36f85cf0b9211bc347829d0cf612740c1849d005a122c28485cf0b82168440b88190f2e42f42a986710b6e05a40ce8337219a22cc0c090d48b6f17fc2db85790e9e225445182ff1fd5154e284802d0b4220643c888170f2e1b8c0d385530af21d3c3a482ff06961b7443b871f113121de284802d0b4220643c882931112469c43c4553933622a44d581050bcd060e36f802d08de122c2e485cf0d1e0a74284867b0b42205c40c8797217a060c37181ac830700b42a985cf0b8219c40d6897702d243340c0818321aa244c17385790e9e0bfc39f46df88de0a7433d87310ed60dcc1b887230dbe0ee430986ca8dbf00b439183650e621b7c2528883070d1b7e39880050916102424e822b0dbe16dc43c46df8e62173c2e0867111891b2e51e958c8d270dcc1ba898d26a222ea2a9c5530e621eba14ec095053a23040d6429d91821b2c001829d0d2612744494693853a1b2c001802f0d2612744c44693812a00b42ad829d0eb615b439886cb0916025401680030cf611bc24e90cd131a05ac3ee834d11750a7646086cb09160254016867b0d260a7443b86df1026167c40b88190f2e1e4438f82ff0e9e26aa409c095005a15e44d545b7805e1a4c24585ff133215e43ee859f05fe16da36fc8771182025401686930d96122c33d8895115215e43ee82ff2b0e1d94451429d812a00b40c287650b92173c34783510d96) (q (ReplayFast.packedGroup 6 0xf841e68dbf1c7200ac219927303de1e9c27c882523ca366a26bc0570c62023c00284bb044e0c4c398832109ae0aa46218e0b2b4e340a26bc0570c62023c00284bb044e1ccc593832106361c0c16c8b0506961ae45878733164e1cc4592805706261da4591855909ae45c456b865b00c5135e2bc885710be1e5c3f9874f0d2e167a25dc08f000a015c31891d0892b054c6c444719cd60f6c72b44339bfe0a1473742bf9c8e0a146fb41ef86420c6c16c8dff1bc227bc73841d596be19845ab40939a0e336c18d832119ae0b644f7406180963fe202bc05701261c8c39a808f03de1c5c0028737064a0c4c21980610be617bc12580050e62075415f84711b7e37346da83d718850afe3988e0b057e310a238cad715a60a1471683d71cdd07560028cdb19a646dc68140618e6a1cdc21980610b96190a030c0030e6a1cdc219957928aa175c03081d5064a0c6c31082630e6a1cdc2198ad080c30c94abc8731000a1cdc2a683130a86018423886710ce60924227847e88e30c9400283131c5510ce00194df08650afe6ff8df307ae336a15dc7370e6217bc3384287800a0aec6d88dcd050e358215dd17f050a0a246b3409380ae478c04941e9993628ec60b94611925024e04780930e460c6c19081e90e160b620f4c70b00d2150c2a49165001a003c0a184fd28aa18f404640938e461c2c047831b06420b6c04981c18c42085c9d440938a92150c28083f9064a0c4c002808f0382092439b854d0a761cc415f8067011a021c01e80410126362c22f863d0ce5024e002832106360b6c0498b6503d20aec7dc8dae857711c415b82bb1bdd11c66cd8d5f229a364a15fc31b0a86066c2a48501011e07042a6853b057e202468d8470857f00f415f808688e30fe40e442bf802a00f415f8118886718dc91e42bf811e07be002831306421c5c15441c18a9a150c18d8549007645d40468087002e01b403480670336070427f870b03de05ec69081a683df0c6c19082d7000a07bc15f8d8f1b120a0c6af42bf800a0afc0a98d77050636fa193c0051b9e0a0c6c342bf864a0c6c1308e0d1bfe374426a906c83df00141908313054e0c6c16b81ef1c1a37fc6e88d8f09aa0afc5fe41ef83de052c0a98d7683df357c0ac8d9a8383000c39b83210a921c4202bc08f000a0c4c1908e0100ae0c9c111806b086611c4153925d1af600146e183250a9a0c4c2a1853b0e621ccc2a48249101207045af8b6113d21eac0ac814b020a15944218e651b3e16cc2ed8b5d1cfe15e42ce8819217a1f4c2f581ee88e3015c0028327259e088a219c057000a0c9c111806b1b86380414192751af50c9e0468057800a370c7008313064233dc115802b08660aa473d828524e62be43d3882500ae10bc71086cb07a60c9c729442f83aa2b4a02bccf71c02379402b91971cfe10bc9ba8e3c886733dc70087192b3910c6236826a885f380427c91e0880f021c01e818687431a6434f8e6d1d060f5447d8e28811f2c1c04742a1a3d60f7c1f08e4e811f023c15091ff07420a860478725080e0a8468a86a30541101e0ea87370e6217e433942a18542394a0eac005064a0c4c124920500c5023e392808f1c42394c2178725011e388472980051b8607546958407054303ac67b408f811e1a8c70b843119d60f6400280c700721cdc39882a1102210ac3d68671224a17dc72e8de30e4e393a218c407000a0c942a683130a761cc422c8d74880f49741d0c06d0741023e392808f0e4a101c34f86a11ca510be1e795b8880f395c73a83d10e36000c73a80050e6e1cd43018e87080e181430685d7037237a2203c0051b8e00e420387271cd510b6036925c881b01d416d4387807a46ca0bac10502e90dde001824f0496025c88b437580060d54118827321924b8c0b78d010402008ca66944886e70ec49a7430f863a0c3c1534207a9e6081a1b8c0030bf64e5a14ec0030236013a12fc00d2395095e355947884a7094c12b8f3f08623cf212bc435086e414a129d08d1e8e10cc830420798ee143c63e4185835e17b401c931c805b09cc975400384be00b4001842c805b0614001802d012b165c3b5402d8006061404a888f0dc6126c2d088172176162c2c9802c83cb1b7466a40958b2e000c8f3405589361682016c00312f622dc1b3896a80431be441f40118ce20932001c095005a0614008809503ca000c02a80212352069c2b780b510da11c412b402183ca01542e785c90b820dcc1ba85d329021224241858b091624b404a802d115a249400cc34d1a16144c4114011812a07940d381e5012a00b424d8253117a01542e785c90b820dd42e98169002252043b294270f5e167c40c90bd12560dc448a884f0e760d8435c81e502d200443b282f70042006409f85cf0b8219c42e4800317a60a7410393fa853b17242e98701053a00c21b8c32f1be2233439f401180060cd402a85cf0b92170401080190022174c1a8823101161d9433888a104960ca49619475199a09fa129c09510e10796001819d00aa1d949d987f0803f0d3c00f40d985d244ea045c35121bd022609284b8805f15e46cb4003805e000c43e402f812a00b4001855b0112205c85d802f011616540d3408b9226162c2c9890706ce22aa017c095005a156c0448817005e1d6c478805506e60dd444e80d50911022604a802d005e0224245859f0b42) (ReplayFast.packedGroup 6 0xc6c3998321005601c40d8409380d60174028808f00020014189832124ea0a9c5d28719050d017600085b3011e0004386809300d6014402b80290e6e15342a1853b0e66152402e81b1a56a1222049c051011e015c00080290c620014115898f0d9616bc002832106261c64154870d0a86152457181b1050d017e2ae932280a30144000808f00ae00a402f8865011a000400283210626023c38c82a900ae18c40498af9085e1b2a049c6310b66001419083130e320aa438685430e621ccc2a482870392122c04986cb036344e429380f10a0d024e5928b2716460cbc2bc884880bf015c04785490a76150c2a6800100521c3438c85b3064a0c6c133807100ba030c028800506420c4c15481b90a121cc439995250916033406a8093050e017c51e8b25164e2c8c52f834d2ae9024e57f8b0114b207ac57e405f8006012c2938f870a0d0146000870d011e015c0148631000a0c942a68543063614ec2a481f30456014413385b300bb49d492e8809034e0644a4a405180061cd439b81b903ea175c02b8631011e001411581f103e60c8418980010e320aa401487310e6619ec42080510392122c2d79275094a0a1c3368b5f16b22d845a88b5d0aba0772028c0570c62023c002822b00021c648ff8602805318b4429807906420c6caab802909d60b6c1cf95571a8a18c4002854d0a8614ec2a48521045649d4043803b1012069a015d23705b6080a000c05d011e00ac0dc80010e4217f402b86310e56023c02e802b0372000439085fd000a0c8418982a90bf2214c0e18093036213e40dc87210bfa01e4143804b00a2017c6d382851b1d017e0a98151010e336a028c005092a36c2000c00303860174049802b0372015c318808f000a1cdc2a687350a8614ec2a480011b6e182c0f78283057e18ac2eb88210bb20a1c8e1804b106245b412183a31b12014402f91ab05aa03c469d9233220d0afe0028db10e56477c0ac8d60850700ac0e180010a92153400285430a7636dc0f7808f00ae0174049863106260c8414186dd09fa304caa6872a8507000c01581c3000215242a680050a8614ec6db81ef00ae024c0dc87370e6a373c31585d70bb21e0a0f7c005099e13442698dcf07e23622000c003011e015c015805d012606e400287370e6a0c4c2a18733064215242f080010bfa477c2eb82a70c0a18ac31984fd10661ea40f78af9182e304c0e381f9006a2fe43738d8683df000c02b85e1011e00ac04987350e6e06e402e80010bfa175c8ef862b038607bc14184d10f050a0e6fb82831add07be1938e0c8003000c02b808f005601740dc86310e6e1cd400085f90bae18ac3954001811e015c2f0802b0386024c31881ef1c0a3904743860b23860a1441988310f5245b439581c7048600046d183a3099e0fc20f7c00506420c4c04782a900ae178401581c300ba024c0f782bf050e182c8e1804b106620c43d4916d1f6a090c1668d191b1e0c660789280859b0a140ad8da7059a340a0f7c00506420c4c04782a90126018c5aa41c380ba024c02b808f000a36fc6ff85e103de38e48e188330f5245846bb91df0866070a0f7c057000a36fc047805d012600ac0dc863106260c8439088530bf217f415484330e5606c637c839f1cb22d5202ec09300ae017470e81b10d3239b423586a31c9d06c60028dbf0bc20e8471c405d812600ac02b808f00ba07bc2f081b11be6384c30591c3106620c43d4916d22c2090c0ad8d6b1b26338401e82cd80ea021a0d8c1b11bee182c2f082cd238643dc66d88331062359c18c916d070506c62f090bf036211c41668e4707020e1a238c5e119ce0e868e1883307031ea402941b1a17e17840d88e4707020e1e41993910e06392a1c0d14d1ade0c640a98d94836301ac8a690bf0e6a1cc471b828124ea361436d85f703610c66078803d063107be002854d0a8614ec2a48db51b6e182c00282cd21ee334c9678d6080bb015c002805d0d321a8c6e5846b018d01760158057011e1cdc399805d03de1a6495a8e0883df0c9418d91110d4637ea02ec0030056214c04981b900ae18c404780050e6e150c18d87310e66152402e822b24ee212c5928b2726d61be452f872b1b5a1b3c42b819595f237c458f405d80ae00ac0dc87210bb2214c0498631011e065402e80390702071c3d4883322be181c1c386d703dd0e1e74686a308d639721c0c0570126023c01581b90e4218c40ca805d10a60a040f7872b09f2054c6d341efa29a17dc2a185490e0614041c381b18d3e35fa02ece2d0d3e01720cac6b9217e1cac27c81531b25024e02b80931ba62ed4235819507c20f541d08ce0832b2ed46e9846b1c3a0f641d08cf28127015c01581b90126065439085f90d3e39aa0cac6311c720e0434f81b081270f841e483db0126339c71988fb2b7d024e0dc87210bf2024c34f8e8308d611c2049c1b90e4217e403c83e10d2247fc67d405d8bfa17dc712402b80ae18c40478005064a0c4c19084bb044e135c150809303de00ac2d28cd319e6340c1ea8ce10bfa477c02e8195054e154c66545a5800a0c94189832107c20f646df8e6f1c3a17f48ef805d032a0a9c6bb855384a24dc20f7cdff07c2336a049ccd707c23782015c00506420c4c35c82a90c62089c18d802b19a633cc14283c90126339c27c82d7199e0adc57a402b800a0c8418986b90552)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x190446940b7837206dc341401786c606ec0de8329001e005c00e8169016e013a37ec1bb037a0cd4a8a9507065119be33783432a291bee33882508dc711a492a44eb8f2242f427546df82e20692368c18903491b3e0dc800f002e06dca11945e85c31c3c17046cb8a1e1d0a146c26f05191a4617986818c821caa32fc4a70989152e1a182488a8b1bfc3c5437586aa08c4133816906820ca413c827b06e202a40578022850b073411041efaa7e3a4475180e51e31046e05389fa80c70a14680806306a24b8c1188333063e08040f7869105560a9c0e5871702361b2c0db83750e061b3ca0a86d10d1a1c0c33d81690a8a0c7c2a5816b0666197c3408a69161a2cdc7fb879d1af21d9459e46d18a8a152c27e85b31a491a0638185450a9605ac3408a5b0dce298c38c84fc8d9f009c34f8e7c8d0319ec2a2854b26b250fc08f85070d9e36a43408b0a8d9f2cd4340c6d10701197e4f289c313ae4d64095811f0a0e2782142c06306a208c419990d7218e1b3c142865e8c23184475d8fbf02aa3e2a308c6111d56053c7c9461182960524769428586a20ccc34886cf048e0ab411891430bee018c1428597089e184497181ef015e03549004611848e0ab42fb874121ae4b8c32786110ce20af405a81a6889f099c0f58260850b1b3c3488285089e091c9bb444f86a20ccc14286cf00c6432486382310efe3334a028745008a07b42b8844e850b1b3c1a88063218e0ccc86b8231050a197e3bf81d9008a11fa227d1a1002650ba142c6cf06a208c4199914300c6435c34892e3048e0ab42fb86df016a02b40598455089e199c1e681ef05060a5c36581eb050a186cac18413022a0af404886810b66197a36fc6910d9e091c15685f706a2018c863823125c619c42e2864f2a4607bc98d87170a791b3e03190c906a2431c118833321a209240eb86cf07e20334a1746d9aae62062367c333046209241a8806324fa17ec8a190d7070246a4038808a8d2308c4031833306a21a4493d8d0106511b2e039807904c11a063408a5e8cbf0e94aa8865f0d270e7476f469186a2018c02192e323dd1a065938b25287e276a031c33306421cc41928737000a000415482a70d22018c12485f702f6390c38c87170ce21a4c22786808d5721cc43188a48d230c84199800505521ae415383510e2e1b5c34986910222043c46983250d560b3413046ab8e6e1cd41928093059a099a349c0050e6e1cd4111945f03ea023a348c0ff0e622b7c96f89d08d07088c4694681a4121062009c013001202e2339c58b074e02fa331d41f0ded194e10793a88c871cb42ae87e68c67125c2d04615a446120c08f867b26b1184e289859c8c1b148c8e2460986f6415a303c5770b5d181625881310a0117fe00d801508e117b637e86fb011d178e2898d128bb7107c1a285710cde07b405a90e11a9243b22ebc66f210d17562bc85550ef237c22e9c3a729850dc6118826121aa0dc412444c7846202a4066932887d70fac395410b8abe042c263411d824e0472122c6870d02023a120c241048a0ca22e7cffb2389172e04b80430005070e2e282ed04e6171c2dd81c28b93193c312808e8b8355d417f8da08b5f15542ce44d78b02135a2d2c78f10ae13aa2a9c38b01621162275c1792556028c32d891c89af0d3485d879725661d3c061867b1a990c4e19087310626001415386da897716442128681090912560238e43072e17f43a2400380063e1a23fc0031a2d11c600194ea8867000caae442f800644ca1f8c00326490f3600191e88747000ca6343a180064a221c3c00312110e0e00186ce8703000c4b6432780064c02181c00327410b5600186d8859b000c94242bf800649ba15ec00324650a1600186828507000c8ec42438006453a117c0032475080e001938683df000c117411b8006046a0f5c003272d070e0018f6a8363000c331419980063a020cac00326c9040600191988127000c8c5408f8006175a011c00300450176176913a80af01d40cc82d3220d00a601f860880030004386819500ba023c02b80290c6200141118093036202344c7847d02020f7cadd4101800a18c4111832106360b640808cda836337741ef808d19ad024e04780050052015c318805d032a088c049808d19ae0f342368dd88127000404780050052015c318805d032a088c190831b05b202340d8809319b60f342368df68363023c002802900ae18c4111808d00ba341c1e6846d1c95024e2d780050c62088c28482b90e32024a0cac08f00ae00a400085090c620014192831b0e1a1c64111826115ce0c9418d8261000a18c4111832106260aa416c8769012606c46e88daf032a37b20d8c00506420c4c15487310e6606c470682bd15e62bc457785590d324c2a0d8c0050572373c7478195850a2b8a049c00506420c4c15487310e662bd45858b0d16120cbc34f805080bb00a402b8631011e0014111800100ba1ccc0478b270e622c940008509000a0c4c19085590af2167440c90bd0e320aa40ca405d8b662c8a028c5590af20c0a015c043259900a602b8631011e0014049822b00a200ac94a8627023e01743988b25000200a4284854d0a8606c4061847f0b5e2c8c2ac93530322297a0d8c0570c62023c00280930456014401592950c4e000401487148057015c318808f000a024c1158051000200a439b854d0a86) (ReplayFast.packedGroup 6 0x20043fd84df098a047c094810712aa0c9c49f44578eae233c0ce8978860f0f8c1b7836d02ce15fc093886f0c86202c3bd87a510fe063418387eb0aaa26ec4b7875b136d0f8e45183e30a1a068c3b084570eb2220c44d887f114d115e1f188a308ae226444e47598ec214340d087670eb2233a3b3c3e30abe05943b3836906de0db439787e90ff221ca3acc7670ec2228c4d881270eb11d9e3b088a30ece16042bf89b08ecf1d8428681a11146230c2be88ce8ec31d84286475987c6157c0b2850d10921cb43b389be8a1b0f8c451896908ae256c286836906de201c44681650abe041426287f90ffe1e6443889791ae21d62438c36f06da1cbc2be87e8900f0f8c4518969033e22d443f864312f21d663ac897487c7259443888a308ae0dbc1b587611362262c0d088cf0afe049c28a84df100e1f9424c83e2915b0674461487192ca228c22b899d12fe226443881a1117d228e29088a291570ecc04348a388ae1da44ad84990b6a259422b895b00fe146c451484986de0dac42448a386d20dac45148a9883e159c0b585851a8a03546a687f10d1654f427988a580021542451cef720e24704829489d8a1e260a44cc51b0a2a267244acf6f21425592449c36906de37c4361917c911f01fc77b43e386d20dac03f83e291170e441c780092a6521f613993a29093212440184de88af1d7422b47078aca0da41b781050e0e35c23f6d3090525115e3b4887d116a25e43b18975033e22343f684570afa257c445896888af0da41b6849308ad222e43e88b50ce6035448c47ed90fa22d40cf888d0aca0594396836f06da1fb43f485a512bd220e0d081a310e921fe2c0834d1a16143c441487d8ec621fa3f6c36906de0db42b180a70fd21fb4249843a8c8715fc0b3836f06da143c321887c90ff21fc3b489748c2b1854061818f1ac61e8c36e886b216612841d38889a4c24f92441c79f0ef621ba43fc7690eba21fc2c0897890ff1da43ae872d02ce0dbc1b68979069a21fc3f388670f3a36040c68d0b0dba047c00e896890ff15744b2487d900621ba43cc3a7113521de33092aa88af198422b4615874e1852439c105098921c62bf886f10161e941b3486f86de0dac09384de8993132429584cc90db05eca52811890b70af40cd4855996a32fc5299461185d1aee35d89c8887f10fc9219138909f203c8798338805f158401742c39c364f64161484986da0dbc3f34843893e2152420c35526751fce28c8df100be217c29687f30d0501ce0398850907f15a43a24831970e2d5c4f894611715208e1aa82ef267520861a78d6905ba07c418e86dd28ce098a409c5790af62b12363cd710a321b1a407c557005d1fc624f86788fb71bf48eb47d189aa13447de47b7812230523dac585093e4a2a3d9cfbd1f8a13447e0471f8c9e506a0e3c289271e071a007c00f0e3d17fe00785fe8b97003c2e545c9801e1722122c00f048917b600785ec86eb003c1ba41c3801e070a1bbc00f06ed000e007800288ff003c23f47af801e5152219c00f08651ac600786b08743003c1d047ad801e56a21c3c00f070d0c7e007831e8703003c1c04275801e09d2181c00f06050b5600782d4859b003c16642bf801e0afa15ec00f057906ee00781ba8363003c0d84199801e06620cac00f0329023e007808e8047003c01147838e16005a3bfc11f28251de61ad86aa8ee7073c72c476d83e6034c1324743a4ee54d2390d0c10cb6368238fc0cf0192008c1c3949285a708a401f822280b70b4c1678328800f03bc02d80068e3b09e499a45c380f2170a377c6ef04f60b6a38ac3452a4d1bf6006800902850b2616582c901f91aee4e78df11399178e2f193668c0b0934960845a8bff0e1c6a245f59f2a052476a45cf86aa0c7413d844e863f0bb418f45418a82173a189c7350625090600282408aa715bc2a941758abe05d21cec3cb073914be1e8852e8ba30c54a23410985ca0422102c8650409170e00292c48a9700f48fe43838b1e18121acc00d0bfd03661a780d88633010c18c432785da0d620d4c317035100a62fa8028837306e439043258cce411216ac0af05a90c7e1aa838284eb162c193422fa9b2534a102c6270409080e18f8274837b17bca4b41bb85da080a0dbc5ef277901ee068807a83530c94117400f837a003c2a581a9066a54540dd81b704921aec05a85d10b8619c235dc929037606dc19a82490146545432d88ef10fd1aae39894888a97245c007c1bd037606dc3558171001e152c4b986bb0f322184955865b0efe24bca3089628d7715940dd81b702f2386c05190cf125d152e9b486ba801f1cc42a5800e8d5706a40de81b9037606dc37e83510a960cd408a8733114209242e885c30372035433880b50d551bf60de85d10b8606ec0db888b0682545412480b50ce119be1ae83288a970d4437e41a98ec61cc40de83430a96435c37e81a88a970d842a5835b122d173e2a3847509f9152e3b181aa86730cb4389401d8a3e395200bc3a70b9d003e007801d002e23d433780b8802f06ec0db80170a9623d200bc1bb036e0ce412480168cc7040c33145e38f2220642f14711a7fe44a2085c4a90215177615485dd054d1c1623d83a700011b3e2bd915c832f065c14d46838a3216ba0dec01711e902de2b88704802f02dc00b835111ad02de17d86ce802f0d9400b80b70002)) (q (ReplayFast.packedGroup 6 0x444c9ce835518711ffe86d88188b8309cc6bc443b887617043af8cba8e4302d487545c18876069c3ff880b10921d7c2bd85590936167c5cd88172176457462c8b370462126c2bd82ef19a2018c0618c2b0b820cbc3308721194921263af8aca90171d7c65e47ff88761d7c5f747c58a3232c221dc43b0f8a32e40488ac7184e0d845f582312226215c6f88cac8f8b10ec0d387c504620d443ff88492226205c4054849846215e4405849b103242f4424832f06d62a5a424cfeb0e422aea3ffc2311592444c24d8817195e16823e2cbed1516202c40b90bb0f8a202c1a782f10ffd202e2ac8579100f126c2cf47ff8af2205c40c92eb217a0c741398bab09360cbc3908feb17b91f169ce8bba88772e5c5cc8a790ab22d242bc849b0b3e205c85d939d08762daa3adc6dd0eb3007caa180d88bbb0cec0e582730bb91c1e33d91028a6703dc29945f181ee04542e8853380ea050a25ac27305d6454a21dc2f128810fee1db801509690db60c481a686d70bdc031436986d644a2182c369060a05c43ac436b88fa11421b4c36d0ebe0c141b483fb06d61c1c4d443698eb60db41b5830506d226a408288070ff6206402a43fb86d61f144df436f8bfa0e3a1b6c36b08760da21b5c369060a156c1b7836d0e5e05942bc92470a3214cc3cc8e1b07f617c41a6834b117e0dac49b894b02721be400f45f186d20c142ad836f06da1cbc0b28579248e147428c897f06de0db41b483050af2156c3978165248e0dac18283690ab605941b7836d26c620643978579248e167c245850910ce17c21fdc3690af20c142ad836f06da1cbc0b283fb248d14ce18283690ab605941b7836d0e5e15e429943e38dea1bb4047436987c60da44b742e985d2018a1b4c3e313420f8c182836906de157c0828091127605dc3c987fd09961b0c40547a5a7760e1a3b0c66b0e8913761d3841f093a4f8a1f5c09b00450c1618283e309ba26dc4d083eb12760f8c182809087d7157408383ea89bb0c1426e47118b1e05a424e841f0ce615442a984b1057d19262c781950335115e0619222860f1c442284305860e0c1428c8896860f0c141f1830708ae111c0ce83fa8c874d5c73445f1874e1d3c3a6867b0dba2222286c3450c9235243ff80b6815702ac0588022898717c42f7871488af14644d24307860e0c1422b8519117e06741fd830488af06241f181ab087714643af89a887f714644b243eb86d20dbc3618df122f6132a1b5c5130a322672183c3050a32126c2ac836d06de1cb42bc859f102e1fa40b38643117d0c1618383fb0986115c21d87610ab215e4397836f06da1e944249247060a33f436e85590602167440c90bd0e7a1ae440e87e506d20dac0ce94b1117222fc28688af05ee148c1f548498e5e15643b0857906d20dbc1b5836d248e167440e87e52962256c29183a71c691d863978761118606744b447618ab21e9221dc43b0eca0fec21d84c308ae0674465872f0ec21e9221dc43b12e9201e1b4836f0aaa1312324c04b23be4c4c38a45af8e321c5221dc43b01fe130c22b85790b5e259221dc3fb0986115c2bc80b7014610ec4af919511ed16be1b4836f0aaa19242d744578986115c1fd44dd87c61d944b7445787c6115c26e81aa892b111424a44dd87c6115c46389a109ba16040b3872f07c6201c405c765136d201e1b7836d0aba4a8c1b4836f0aba13123ffce430e291fae23d85068ec315544d244c387f60c1c1f184c30ec21f143f5875f12dd1fae39685590fd625a43d288ac8fd71bc43af878b12311f163af89748ec30fec2618761137d1e961b7836d02ce15ec923476192f20f8c4dd85590e5a0dbc1b6819d119e1d840b3857b24891d9e2588131021e464a3b0c3e300aa26ea261c7650eae25e21fdc3e3113e1d841f1889f098615e4397830706d20dbc1b5836d248e1674182881d261633f43f2867b0dba52c444888811136059c43a858f06d20dac43c80d50a7e13f470783fb0905130e26188a68ec3155444b475987c606b2286c55d11250c1e183850d112d0fae71a83eb1c311436183850d12ca049c0ce88be88770da41b68557092210ea286c50d06d60dbc2bb84df0ef6206c02a4643833a2592286c30707c626821fbc3450ae2125405b804b03be0e5c2fc8714860f0f8c18383f7118e115c44f44dd820e1d6222bc3e30ec10fde22b857d099e0f8c1b4836b0aaa13742868e191c1e149c1fb876719b9143622b84dd0aaa15f426783e306d6190c2938e350a1a1d9c676464388ae13742aa857d06d6190c3b3c59d06d20dbc1b58817103220043fd84df02921312321c6431c6a100c671464387d20fb4676450d80da54cc28244dd8aaa15f4397836f06da491a21dc7c50875130e3af888c88af0c1c1f1836906de0dac22b889f0aee15543038817103220043fd84df098a130c09480ff020e1ae444388850dc206b222bc4570a1a190c46783e3137615dc2ae836f06d6224c26e860712861b7440b880109be047c094895906ae0bb47f146438aba0f8c1b7836b0c86231c2bb88930c0e22bc40b880109be047c094832711611d860ce896e89bb0dbc1b584dd21ea181a321c19d0c851d663ac893a8c87157444989310eb215dc32185ae8eb30f8c048464386de0dac40b880109be047c0948327128914361f1836906de0dac4db89bf0aee15542d788171032) (q (ReplayFast.packedGroup 6 0x554c78d48b1811a07ba457c597035619644578523094a126c45885af0cd619941f185710e4e148c398858f02d21c6439188cd119e05ec1fe82d5011a1842467c1690b1e1cc42b885af0cd619941f18719119a1c8c6a287270a4602dc4539275119e01240f788d70a8e12bc27193e303d6089c57948cd896251c43f585510a0e11d413a48b182622392457c597035622c445746f587621bd428148af8b1e0d0447183b3076223341c18501119e12bc44887150da6023c0578235115e02da466c6ed0e062332458c597035604c409b88cf11a60fdc32c858f11d2126c45848e9874e1054a4f87170c6a233242dc35b10b5239e6088c7b190e1fce08387f291cb04dc0c888cf015e234c0f748e38a06527c38186f5119922c64588c7a8cb3165c32c85db0ed523862e9800091bf04dc0c8819511bb04042114659aa1a196246dc58f068212249fa8427030e232e05781949187152495c80008cb3196404a48bf895e51bc28048a38462230a32cc5970356163c0b487310ae20fdc32c88bf026204dc0c98191119e02bc46980b7009209343358665114607bc23484a511ba148ca5448bf8b2e06ac4658f67062a0d1c45b83a711b6129404680af03dd22de2bc88b7102e1e5c3a788bf0e99236e1d983a7119e021425284b103de05ec07e48cb8b2e06ac6a285710b1e0d040b488d7095e12c415f80af016e21b4024831d046a093433583e3011e0ec4465850306961c9c9d18bb291af1cc4464c47b09fe1c343f5465987ee15c439885970356163c0b488b7102e20643cb87fb1192344432c8131026e064c46780af039a234c05b88db11461c54335866507c6237c46b88dd8d1e237404748df89da0e9c234955b0936503a32cc5790b2e3d9c18a8317068e1d3c3a6867b0dba509c9a7865908c61c5435b866b04e923262b887310b2e06ac2c781690322035446487150cd619941f187eb094e12bc258808f057e0ec40578503016e14242918bc7178a2f0c07f956e91bb527ca46848291470d0445148db868205a436686d30d5e4bfc1f1808f0762235e31b88d711b31c9c11548d7a4c21054a3448d58d6e023a465c6f507624a3c46548d3815e234601e80b68cb30d0438c86cd0da61c0c3a0850326ae0e0c32c808f076a233c05781cd04a1233e08c8023015202da466c8910e29232e2cb86f50762140c2848523261612946fe48c986821c6436686d30e061d041c18503057e0ec405781cd011e231e11a82508d6f12bc35b48c5839a0932461c341274d22c66398597116231aa424c0a91091230613c86aa917f1b7433d934e917b01b4a3948bb86f652c245ccc7118da37c460348b78af2203c2ce851918d922c625288b0916b01b428148b3874e1052458c51727dd22be0248250851b0b941464871857e04dc3bbc195020221c22dcc7770b7122b636e91a6914f00540048118914705a4118886d01e61aaa44fcf3f01b63e0244ec8990eca168a44dd3892441226630187630b4514ce2998260912f0c940474893856a008a424c0af0045180e3018b789017114492983868f7f041c0b0460398fa06b43018c8109362f2411885a30bae31bc40788170f7e202c558816904620d6c355826d18de155c39888491816224c2ff8c388c0706ac8f98bc88bff0d0c1ad816904620c1439884c701aa35142ff805b015e09ac1fb80b70702012426186d30cd6180a449c35b06960774172867b01aa35148df826a90930d6c11881bb1872077433d80d51a8a09ac03a8848912319ac332808e910f0bac0e58273110e3ffa446d45d2251221e187931127a608cc0878022805f4314879802e901b4f3443447718ee22032442c1cb27d2089a3e2c70b0c7a091489445a38b461f1463f43058e6a44fa003c305000d061618281848feb0c143fa480d860a2032413c305104d16e618285b88fef0c143fb4771860a1dc2440c233070d168e3e285a290bf247498991188fe319849f547c58ed210ea32fc41f244215441bc865e8b471f140d2843b0f8a28c45e4858902d650dc6378567093e22a406a8d451a9a1fc41d58b790b46028c05980ad11de008c32d80f9244211141c487350701168ea1b8c6f123a196c955885f0b4635c463a47c58876068c21d87c517922204558875d1902135c42b849f0b0a31d46f88c0b25ae2de405a91952732131c88c83a12626034c1d587f0910331bc249843b0f8a2f243ae8c810b6a22045588b1516f21904a3b8141187204949ac86991fad22066378661092631946378c750a360dec2d9908d29b2414a3e2c19f08771f1421d888116f2220e8f9876a91031f145e4487fa5ae0cf413982ed262e47dc1ac83a1057a494a43cc7c518fd21c6213912090934b8c86481428f8b1f1465c843b033a292c0488c2728c232b23e2c75f10e2212421d819d093621e41b58231066a0d4c0b587c5149e285c2bc832f01aa35146d085f10cb6228419447c5a1b620643e2487993ea126c3638b8e90e31d7c438487385ea14f2438c849087621c40ce887290eb0cbcac34873893615644398a4f18561dbc3e248738af2167c40c8791140e4d9c5d548718936067417b8333140e2d243e2881910df1e4485e8d7902f24bd495547c58ab2167c2d085790f8921263af843b17da067424d8cbd0af22e64526855b0b3e20643c893671852018c17a8b34887710ec0d5480ba176) (ReplayFast.packedGroup 6 0x23a3dcc81317ce2f6c43a8ba88d670f8c35992fe8c87021c03488b4813f238c04f81fb95da2b8c3f98af0813f162c008836506c205a43af83350b2e027c41e81cf03f60e7c10782110c86142429185a1094a20643bb90bd17ae2e946f88bd08c870e7c2c5841505a2129443d91ab2445027e2c5864311ce027a25dc33506ca22fc37c81690ebe07dc0fc84bb0f72021c1d39267118623523dcc0af0016020c01e88e9094a1ee40c344bb866a0d9445f81f70df20d840b481c50e46190400084a51196235416d850104f212ea46ac1330202016a465c0af001607ba45fc6f9025a49c4124813b02662122168d4a10e5507ee0e781cd03f61c2c38683e304524bfca3d86b305a200542e9808683f7235411481fb0a46459425293df010e0ecc46541fb8e5607ec36d84af117e47148b248d58e461c5c31b81fb25fe23520fdd47b09fa14041d99108813f0e7ca0493b90456171c2dd85c50c4e07ec36d8671013e1cac965824c91cf0e7c391870b0c4252f4281464384460884391870b0c8218dc25293df0c86021c1d992568c8702bc8e688e90c85238e0ce801091bb0f841ea8ee091b750dc64344bd897a1a0a45bc40f0082105a44fc7a90599024e049812c8dff18f4a4343078dfe0c1a446cfb3049921f69aa824c8ef308c43bc4871808a4682432cc7318220ce451b48339832308c0178a14905b2b1454e87f3159d1816059945b0c0920ae09b87e0902301047fe47e1857e0c5a3d4c16d28511d8632c8501269a12bc1d7471198aa12e456246f186861b4c3b0468797ce2f6ca1b8a0480230044a65427b84f651ba18bc317015a008a337cfb32626094215bd00f056e40ba30ec417082217862f983968b9708d4127458d8e6608c433744e5911a465225dc84903c510862b7871086d3093c126804902010a6e037910680f715ec3f040118b2e0da430e807b0b1a1bc41b484210536172c2cb9195094a139424d875726820d040c3914103220d7c098882b097654ac01281ef0082023401f85e10c7a00422f0c0c70bc21c6c11145e18bd2178440887a91066227c28e93912afa405a272c34109fa13942588ffb00de21222e5c6f10b1a165c2e584f303561ccc0b4912908ea448a2e5c6f10b1a527c27e8687016a172c2528ffa8d0f03c40d5819106be44a44158ffb0d0e012c25283af264d108603d836905360d042cb84ed08424654252861d09cb061c4268191228110861b4807b02f60a6c2cb81ab254a03c427684e526821bc41a0859706be44a4391882b02721c9c3438049009620b4126849b04920c74a3783af094a1ddc45b429b8b2e0e9c0d585230de216341af829a86d301ec378858d0682165c43e88db10ca0da405788710a0e3fec258842086d316340c3853722820da428348db860e06aa432c07b0de2499c2c6859710fa219493a83b300ce232e7fd850690cb01ec37892670b2e21f4446849b1ede21c42cb807b0de2499c43e93410b1a141c7fd8547095e12c49f181ab048a1c8c15f81db0e4e1ddc45b822b10c922de1138ae8911b15bc05a841f032d21f60d5835f11190a6e09c88af07060d040b484fd24c214dc0c3819111960444a4f88d304fe0a6a2f4d09b21323e9c82a84c10bd21a9c0e3487186d206aa42dc3b3109120ae43883028e130bb443e46598a6e4afa30ec8af0355117e2dd861d072e105222cc57910e9108615f81aa876b0c7474243af8cda199c047431791ba008a14dd2ff119d07aea2192c10829064e08782be80f7165c0d5858f032602d432c876725ae237c8ca856f068219dc22c819b062e0a6c21183a100f60ebc1da92691ab2199c210845e80f7064c8ca8659016a11642cb81ab0b1e1d9c96b88df03360c5c21183a106820a6c18d86770ade05a420f867327e61544934932703d601ec868808c88b319640c992d70b2e06ac3b382be85571b540f64295a32a02d41a0816903b20a5412092ff07c6140c283852326a9065e22c882b08b9064e2cb81ab0cb21d9c2c783410326065c0c0817b015202bc42d8023057e0c0c18a83470766236c65088b707660aac281870903962bca384c2af0e120a9a442c2f91109236e33b86d52a5e19ac3328891048e0f8c1da82ad11631c9c281422f8682352411742ab8b1e066c18a87190e4e0aaa3ebc7030e1e0aaa0cbc5970356064c32c81970ed50a661a081690dae0a6497f86708a7300149ed429b862e076412441978ece163c05b86d50222065c29187271b160afc0cd83151c2222c20cbc5712a5e199433583e30cee224405b81110daa1cc43b3858f02d2238c9ab83b50c3e0e84080872b032e02820c9c19309da165c0d588af0322163c1a085230536061c29c94688eef4d2c29787d7208d0a6e2cb8659035606443bb41938b2e19640d58767026e064c0c888af05360d043bb81870a72232c46d823126b5236e3b38191115e0d040c385391196075c29b81930b1e239c46d844911d31a3c01b88c691cf075c1a081870a7619dc0b483b126b60c7415786d7085d232e09b8195020202823bbc1110eed22be05488ca853715c4a9786650cd60f8c33b88910daa1cc40b480b702220e8408080a10536498430f872a8cb319642ed80948eef04dc09887768cb3196445788e691cb054481748d7857e12c423d94c283c714dc25881e291a744e401e8414919f18d431d808e919b)))) (q (q (ReplayFast.packedGroup 6 0xd84968419585f60cd403492a5010e0734a2d8223049219b48d5830f034e163ca9582d0828b02e400880030b2e06f419a82db0e1618f431b8145011e0ebc11a832528b6093c23e80ad0b9606542814145895e069c0c8814485b70bec1148071034e064421f85410df21962142c16d223906f605c801105f6000c3af8597037a1c2c31b87110b160cd416d81a706c24fcc0cd83832a560a1446f482d83de1c460598710837b0044001859703791c46056842f834e0d8432441bd885e069a05cc0110eca000c19a81bd0c7a02e410e8711296a1e06977824c8e2306f405c821d0c6e18f438b80110b2e1d9400182fb0e211d363288e688e23000419a8d25034e0d842c78d11033604dc9528087055a00ec2b98813049a195692d85508c4b072c91a90d08173165c00880030eca0bec25281bd0c7a18dc05c870b09360cd40d381910b1e0e0c28084af057e023c0e682350492477430840b980020cd40f78d25034e0d84009858f1a22442c11081cb039a204c05c809b252506f60088597000606f22a0c39f235a140a0dec1bd034d13fe009925c837b0cd417d87650ae606f40c8843f00ce021c01d81cd0dea0924a04831d274510fe0c8816b000207140e688d6837b0d4c2c782fb0eca34440cd8137085e021c01d81cd049a50240de8f68885f0d4c2c7819b1a220bec3b2853d038a08a40e7839f23560b42001c0110eca000a1b8caed15e237c457142999e36428414c807f1dc62bb41bd8aea85332be45938b250baa2c7a14ac09f049e08be38f8670813b195434740038b16004404e82f70cee05a419a822f016a15bc8ca92d7083e0d84087927b25fa4bfc1f1808f0762230c19482330202000c38c84e9052a0aa2001c3b10b161bd4001806900ea19cc9f98f1b0c36451caa9422f813a004417b836b066a165c1b083710a461c6439184a5093608bc1ac829902f6212427f83b3011a150214cc09d0a4608bc24d8597094a000400882f70cee0dac0b48335053202340f7843f24f64bf421783b10a831ddc574443fa62e10fa1b8c011033a027465082f706d61d7c19a859706e202bc054817b25e20e5c27f8541091612941d386250dba1be4381870b07c611c420a842500ce509c33d87110a32168440b87972a961d24579471197721c440928a888c4b0e9c1dc817b0022067404e82f706d6172c8e2926709623fc442480750c491c463889359151118965768519297218947668eed21863a92312c0df02aa3d522a0c011066a0bdc0bd80af25e20604054819d0b1619dc1b581690a821c0c3eb83e308e20c8421283b30aa2120427a8067093618422a0c5cb002e00042a045cba36201bc1d985028a83162c13a85410f52216c24044ff83964c64156871705a90dc60088361033a027417b867702d20cd42cb829906e2129427f927b25fa4bfc33883e3119e484412644ff874e4bc40c38537238a174c37c870b239a47f496e4371813a004417b8361053206742c5867706d605a419a8371021e49ec97e92ff0ce20f8c047836907621bd409d9261295a12021b8c011033a0dac19a818709fe126c046837089ff14dc1d385d3238a213437c94ac86e3004419a818706c2067417b836b02d207bc46583710df210fe41c861086e314ec32c837129590a660e590d1049a0c3c14c923486e344eca6688d483f752cc0058118813f093c2fd8248813b004404f836506c215bc05a819d02d21d7c19a858b083e07ec04e8371046243ac3458373860a0eba04ec6f902d2107c2c591950ade137404e800109ca04cc274886d278e1b8a1b8c6f9237247ec36d82db0c4a186c31388c30e5613a493842dba3f61a3c1d785ca83f7004404f9195016a229c1b0819d066a441c04e81fb0d1608c4875886d28da0eba0fdc011066a027c0ce919502d2229c883809d06ca0d843af91b923f63c4c97f92b50d1e0f8c30d926724ea08a40fd409da32a02d40b488a7083e162c2b784dd064a0004272843f0f5215449a6886d095e19b41d7809d07c60dca0edc1fd027649c204fc49b0022027c1b2859709fe1be40ed9267094a0b6a0edc13b03b50b6e37c835104620cd41b880d303b60b7416d926704f20234436861083b708c40b4833506a20c142638133004621b44248187049214ec0ed805b0702022a1b8c23102d20cd41a8830519a246a408a837103fa05ec424925f0266184227fc011013e0d44650823111c61d7c27f857b0b3e205c85d911322ba315460187f318bd13fe008833502d208c41a887b91942131c1b2875f0b2e20b42bc84ff0b3e19ec40b91a901161e5c0698781094a4444291874d29851ee62a4947b06511d3629191cd027a000c88484b10652471436e87030e9a0a1c1a58a928f03034c2c5823102d21e04194910928f612ec1d3927708f6228c0be80870c211e062a693e5000113fe2bc87dd03ba0bfc5519587154d02860118849014111665488a8f1502116454344bb8a0e1c3427f42578ba622aca61409f83f6162c47180110ebe1ee443d809f06ca0d8424d8ca10b2e12ec12b8641042208742529271023e04ec0998781109254fa43dca8f0fe62a0212bc1cd039e001437c849b02d2004419a859704ae148c252887b041e07dc46a82db04f20464308487b8a4649c48b2822884af162c37c872b05a21b6c1d9825711aa1bba04fc49b013d204e257947b25fe) (q (ReplayFast.packedGroup 6 0x497a36dc23119a1170e6e085c283870d540e146d38b161b8a366c51324350b5612382d48c47030c8938dac813b4dbc04e8623002d063e1a683a70b1642ec3cb818f031a030c08f936f1ff619ec3a885068d6704942aa84b88d0f000c5a1466d8cc22e82333c6770dae023a32cc3a1016d190e01d88d08c5f1c3c45842758d9a1b4c13a462584464b1c11446058e1e1c9c280430f807e0c3a217d3b5085d02a60e5853d061e088c035847101521892187c03d061e4c6a2e3c041072d15ce424817b266902761d38f71013908d61c28d91049502761d3858b26de08d47fd809c85232284148453f9e2e039475045358c9e186c34744e9869e0c120f1c50309fa47340f144798b1611e444f4375822a07f41ba40b984620cd405c44bb80de4422226c1591d55112e0138cc10cb64b82224c1fd0229060e2ad8182885f498c94c82ac86e32afcab38c4e85b73de406f8ed285a316843c380ec852b32ac19c8c30846b0e9c42641d78c7e0e5a0e4c84902f6065e099871c817343ac438824a80b31cd41d788a0802314dc29a84488007000c008859700b202e4aaf8197036f528ca19419786a208c42918335032e0a5c043925d039a21120cbc5230e4e557c39181c5045207340f9858f01aa351421784ed0262109c24087e1094902e600180592abe02e400883530b1e016439187270e321c3429185090eca000c19a859703920b440db808d032e0afc2589471097611f423683b1075e126c21f41978b1e075c24d80b3032e163c2d08819217a08d428384af075e18bc9998370846b02cc23683b105b6012430841d7816621f412684bb03ae11b43024197883e163c23e84730a0e14dc24d81970c2106de00880590e4e165c00181c905a2034405c858f0e461c6438685230a121d943af81b7057e021c2589471038a08a425d81cf08fa18b444b41b7866a5384059945b039a06dc312865b0cce0b6c95a862d251a122c2d088190f2242f411a8a0b26ce2eba11ad2ab0e7627f43618a04839302e420f801106a6163c0b580590a4600042848765033613a42768131026e120418b848b089611342d0945b049a20640eb90bd06e106f60388067045102e602c85230022126c3b28597000615cc252858f02d6000439187270e1a1d7c19a81bd01a20b443f585470962138c9f182bf237200dc1c780b906ee06dc11a92b4837b00443b280590b2e000c2b98523093612941a9858f02d6000439187270ebe066c9a484ed084a109c24192b50c9246e41c781b7017302343bb80b8836f073411140598006165c02c81a6813700140e2405981360354008809b06a2163c0cd8d11066a08c40b5836b0f7246a433d836500061d9402c94e10ebe0e9c33991c5052a1c0c9a28319050e072424581b703ba20cc50786c7180106de50e8c1f286e30c204dc09b0006480204dc00300221d9402c858f013606dc19a8597074e0344a4f853f24be4a640428249049a010401e831d046a233c207849d0f0217dc15781bc8a7f0e9c29f849d082e064438592668a7f0e9c0b58765066a0b44a6192670a6e152438588d7082a0134321422f8fa61cec3308a428137000c2cb81a7036e026c008833500060164339858b0eca0d4c1b2819b026e498c7f8929904920c3c0decaf115c61fcc343409b8b2e000c0d380590b8e122c0db859700220cd400181bd074e19cc3b2875f02d60d4c1b2822f01361c2c8e2853f0cf6035c57981dd15c908be1d3858b293e19cc11784150e2e1c2c31d8635119e4714409871f198908be32191a30bf208ba321c047071a1e022e3c3a70f06105a0dbc0590006165c0db82d10b8e1be493345c78b2e00443b285c701020b4432082fb0a82088c14e81cf03960cd42e986f506c2204a2e3c2fb05a2190429e8229045601c40e785410df20d3c34886ef0db506de02c864100220bec3b28003066a165c0de81b70102020c32193b7041e442c2a0872b0b8e16ec2e293f9062e4e3436d4643802201642cb8003036e020c04081bd0c820bec11180050396073c14e81a7066a163c1a9819b02621acc08090b70e5516de2dd8f68837b34440d341b78c820bec115809b874e19cc41e841480b3004404d80590002000c2cb94ed04620cd408a8d25034e06f402d874a8137016400887650006026c24581b685a306440d3409b85a2016404d849b011a000c2cb81a70322554ca8442d186ca004204dc0030136016404680110b2e069c0de813702620c5c05988cc836f274c57886c715d902e64ed8b1d164e00bc592409b80b2165c00884a5011a1d7c3b28365013602e433b81b72af209d204dc597000600442528059011a1d7c3b281a70b1e07bc0de8d2506c20d94000833501720a6419482d10e5650d427d864901361202168c6770dae501401b827485330c7411994e28173554c14c40598022000c2cb80b929da01620cac35104620cd4875809f028b0b1c3384059822a08c466891a905f60d441b580010eca0cd469281a7037a0ca43dc858f268a04c413f86af09fa16fc2e6872b08d6085c6dd882d00b102e605c8145032a019c9ef80870b1e02cc020945b0cce19b40c882d0887f16dc192c6950d3e425a0cac1450172004419a81950e2e1c2c31b821d05b602cc32142db849a09241d7831d0d6d06560a280b90022000c2cb87110eca06540de42d18dea0f8c3b041bd834e) (ReplayFast.packedGroup 6 0x2e624885570dc615dc289859b10321e4405c836b141a179c86281050eca32da05cc8190f221d9405c88ab14a902e68628294805f00bc3b280b882eb1b9c40240b9833a02e40b0889d0aae15e4289859d102e1e5c6a881c3066e05a4537834f05e229ac0ba82731ee60c7c98b93bb05520a8c11b847103fa0b640cc81d314ad05d653e887514d902e60ce8161113a155c2bc85130b3a205c3cb8d51038602e41b58175154e21d4549417586d608c42ab8161113a070c19b816905e213a40ba81950702299c0f886fe832b51d453341758aae15e40b0889d0a26167440c90bd102e1e5c0e18feb10ea0bfc3a7867b28ea296205cc161113a155c2bc85130b3a205c3cb8d5103862a0c0b0889d0aae15e4289859d103242f40e1833702d20d3c1788a8f08b21984139873b25fe4bf435c819906b2007c06c8075027d00be3b2837d0aae15e4289859d102e1e5c6a88819217a02e405e9201005e27ac42689f90cc20bc47f588750e760cac4f486b91a8a0ad413987a4805f155c2bc85130b3a20643c880a7005e20e2089c0d50be2351205cc76509220df42bc85130aae166440b87971aa248040898175017228a41b5848e817315e42ab8599102e1e5c40c8661017105d64ff802f177d044e2bc837d0a26155c2cc88170f2e206419a920102d605840ba823105d213a417884ad008a196c05c8a1b220603546a28381032a045418c85f7050e016a05cd0bd0af2155c14c873e808b0ba4118833506a605ac45090eb0172092c194801328d646a436d8045253217c4089945d0c2112b63c885790e260a6617f87070e9d05d61be8513240205d414c84ad14150a66178833506a605ac13992fd25fe06643388e73026a04bc4508fff053244ac08044ad8af2144c2ab8599103242f441641758af2155c2cc88190f22029c017817517cd123e017884f18010df60b0889c811315e42ab848f0112144c0e18599153e4eb440b40899562022461c41dba1962dda0e1c34d0f7504ce37c835502d20cf417681c304e619dc45a81db1ee6023c099831f282a242c01182a9046e0a8a0b0c37d02c2000c5ba443d9c36301a1bec75f000605845c6837d02c206742bc800313e2216c3b28b8a86fb0df43af800302c22e321bec00302c229d40b0837d0eca32821bec49b069a059c2bc872f0006133c2cb95690fba01ec3bf859f0cf619fc33e80c307320e9c40c881d284e1c743f2841b2ace535c3f381210d521bac42384ad11fe2e04413837d29610e364e58e1b15290c0643d89f084d330fc63d8c11031f0b943df4161831e1afc2cb81610b1e35142a2878b0d1a03543aa9427026204dc27d84ef09ea12942128427004617b4180874304d10c061c680830c7e10520b0c491031e1afc18081610d89008609c802082c315c40ce8731000605ac2ab859716fe203c40c881b0fde1e34a518b6303ba0d2c33d8cd90dba351406a811f026e509c5bb841b084e14640b080a3087a196c38a85af0da609d20b0c3450ae2061c32c80ff16a60b940b046c58602165c25bc76503590c0618085970ed606740c7430180060c045be89ed005e2dfa180c003031e062435f88770af21b143b68709101e206485e87ef102e15e439780030aae165c017873f22e227ac18081dd0cf60354a13841b08721fa425b89f28edb15e400186610e1327e4053818317251b1640788190f22205c3cb85790006155c09c87090c121b144e844898b1e03541d884888d8b4314458460985de20822e8d1f1011d063e4148491031e000c53f800314e21afc00185570af2167c40c90bd0b2e174417d87650b7a1f4c53e958710ea21c439d82ff14da1ae43ee8cd906b219ec36e8a7710461db409e9267094a29cca8086088ba3000c52b418f8922165c0c781ab0d7e000c2ab857b0b3e0d4440b90bb22ba2dc437c82f10ba22b820c7c6bf0b2e06ac2ab857b0b3e205c85d92b30f2e4cb46c0860f0cf6030c9bc81210b2e1b14397915d103a1f940b38003099e1d84a13818f0732106c3f486a90dd6211c25688bb16ca4ce456b48cb8b160bbc465846708e6154427a8822919707c4668812d03e2162c132944b08ca4552362c833094917460f882dd05b2047c36285d091870d548c748bfa4c64d8245ac2ed25911e562bd87949163386c5af48ab90ea287244bc3790829221e3d480228e932b3c5628a9d051a2aa2325c5790c961d2243ec19d159d1e5628c87948d7f1afc0018b4490f7386c5ab485b897a2e1a3c1cba71c36280a35fc49100061e0c2ab8687099e2d3447694370cc2279c3af8b4f0af2203cac3881710320bfc85d90bd19b21f748b886a70cfa19fc5a386bf104e211c375939d10b521de3af8003174229fca1b819d13f521c6a1b89c490b70674535484d93ce00bc5a6483982ea2e4a419c3a70ec120b643b887513f9204e2bd85572ace317c43a8c028fe32b3ca318a9c8fd7189c94a47d38cc229f23dcc51d0a322f423c3d4e729851e0e3b286868f03205c3b0c7972176162c9a893790ec236023bfc5790b3e205c85d858b26a255a49bc87618a8e1dfa3a8cbc12ace2a4238ec51d1911028608080a08d430d0444345398ac21fc2192c6a106490c1e09c830685470a8c29c45438a86230a1dac33b07691c4619d93188c0f142c303425d8a1e097237ac2cf294d1b8e001889c87db0fb48e0406780ce))) (q (ReplayFast.packedGroup 6 0xcae1aa81f105e60664a3c43138eea1e3a184c4850906109c1d583a08603118c27b42d1a80a4b52117d05521160f5c77c4227a0be41ac26a8fca840b1a2c316819388da09920bad511074a1a4a0b1c0d50b9d05861d6841481130cec0444129808a1d5c00d80d718e2006c06b8b7500360114102822f0b2e058421d851301ae05d461a812906021564054881b0f1a2c440b182f9067a072c24d819308a244bc37e938d00464f3c03a82270e461904252888f18c1064e24d8b1101860b44088819285a3072c17c85590152206485e87fb0a261b2435c917118da196ca47868901460b420b1c2f902c6548403e8c610c8214f45ba422f808a1d5c0b0801b01ae08ba180c0d724610ba62cb87ce838f17ac0e3422f98de31c4603825d18d90816022875f008a006c8788bc482eb532c06bc75f008b011400d8c730eca058400d8045194a035c6278513195615641b8819d195615640548819217a2e343c881290a26290c11786f702f24aac10286b901fe028c32d8c1f227a2cb206bc76502c2006c0228ca51956156405488190f2242f45c680d7157e0674521822f0dee386c35c80ff0dc2307a06bc3350ab202a440c90bd102e42ec28981271a164d4c17f8be301861cfc32d90db11420dd45214045808a035c00d8161113230d406cc5130af20d2c37381750a5633f206bc04501b2543400d80d70af202a440b8801178a31b46a282e9023e1b7486542e981aa530458840d78036144c06b8aac81b3011400d816118dd01163b2804481af0cac1b340459942035c00d81610b4602a440b87971aa2011461a801b0152206485e816b16ea2f140dd801b11710116022819d01ad01160b0801b01ae168c05488170f2e354440c804518e230d43c8816b145a0c4c5e28b7504e6432419d800501b101160b0801b0b4602a440b87971aa2206485e8791008a288c62681792556028c5b3865b21d62eda022c01b02c2035c2d180a910321e440228a411c362e2c60e82e917c1011600d80a9103205ac2bc82f1008a0ccc18489f10376280a022c01b0f220584180833509361e0c02290db0cb6284c1978da081af006c0b080d70ab25324651833f86ce144c195d0bb05b3205c02a40d78036035c1be81c3155a070c00d80a9102e1e5c5438abd14ea08c41a08d5115460d540b4857902c20ba454a849b065e368432d88a106ea0ca413c8e070c12298206bc0d700360cac16c81c301522af440b88190f2e1e446a8838d154629d419d8308865715e400d8161147e0cac65141759aa204a40ba432b897a327218cc23700450c4e21e8a2c86130bb42e042d99486070c4e542998742061a14ac129024e2a7a134c1290dce432a11ec6c3293900be19d816b06ae0bb4139931727760aa497f92fd05460664017420585ca198a0edc7330de61a8419385110fd644a2054c5770c25006e00d855702c2124411e80a903b622642bb85130b36205c4008b431a8a1e2c08f86dd19aa2dda054c01b0eae076c11e801b23e62f3400d823d03b6165c37185770a26155c248859b102e200440e820502c2532c13491f30efa206485e87ef052a19ec24885570cc21a9439d86310d7202a4573429586be44a4a0187d90dba1c2c38183590cc20a5415f8303023e4f3ca0884e1090614c4252889708710a5608893d684d347cc13486e2840b47cc37187330de644a4a6582690a221a8410242698aae144c24885770b36206485e8bcd28c62e8a054c2f9015108f62cb81ab03b71d7c00d419595e202545f340d9a17a1e448b5409584e60bac0e582a728323842044c1cb108900be4408e728037006c044809501b200bc5bf857102d20cfc36a952f1636072c17c952d246a450c44886370151036600d816111324d7404485570a2612442cd881b0f1a20643c88865032a03645bf4195987e04a413440d9a4622f3c0c18b1a811302240b0801b11324d7440788170f2e3544400855703862d8c5388b4301aa351408f8ad529821b740ed40898aae058400d889903864d7401781690682124440788170f2e354406c819501122ecc118835b01aa450c880867b07021f7417f9587187a15c43784195868205a4176827303764f4c97e8a8506ae4bfc0cc913b1fc601d4097884902023ffc35580050df503660b0801b113200bc40788170f2e354440c90bd02d203640448bf728c62ecc61e823106b603546a284c70d561bf407b83090045036600d8161113200bc91880d90bfe00bc0b0801b113248c406c8183101e206485e8af728c62c620c1c8a3001e1b6a06cc357101e206485e87fb0a26155c5d19463179a15c45e386f10952041ca4e84c515ce1ae41bd82f30e2a2f0c33286410332060c05b80d90235060e0b4823d11820b5208dd1b321ce046206cc643039a08aa05cc285023100bea65801b82c200bc05c889d003606743b285570a2615dc248859b103242f453f866d0f760bfc39f8ba08037058405c889d0a26046c1b5801b033a155c3a8401b86d60bdc0b0833702d20d3c139819d27a64bf497f8199003e036403a92b5237604fc37082a7003652cc3888313079a212c11f93f68237067428985570aee167408d8819217a1d9440987f0823706743b285570aee144c2ce8819217a205c85d87f11c3e030c08d86db176221d45fa411b960221d459e40b982c202e408d89fb09222e6c2bb81831729) (q (ReplayFast.packedGroup 6 0x440d54175a98a05862c5841f113d033e13988c3000a0aa2064d51102ea0e941ce865c80230044094409b878e41ea041cf091d7a136c77640638a6e4c3a008c281003e165c00880630ebe0c9c0d6819125ae202a031c063033a21fc36a876a80c70bb4139816b06b606b41998f73063e243437040118502007c95e8281003e165c031819d0ade4b5c3b586d52a5e0aac33480c90b2e018c0ce876b0ade54bc334808305561b5496b8011099e149c140801f06b60e3406782f906b21ba40bd809b279e3512067c281003e0e3419e8597099e149c04681e1055e05ec04dc5131e35018e0418597002206b43b28597035a0a0400f836b099e144c0bc80a301361ae406a82f70666165c2938281003e0d6c0318f1b019e1cac0b08087241606a414b416183a24eba067c1c1043a1442031c2f70502018c00f40c98192033c238843305f20782041c281003e0354041409b8aee074a041c011099e0a0400f835b0b2e020c0ce856f25ae494c3b586d52a5e0aac334809b0e4e0be439281e1086600549cf8d45282248ac898409b8daa0cf4238809b03e60204a27409b83c20df491a8276810700442898281003e0d6c0b58597035a0dac19982f70eca05e4051842302c21c0c386809b1e36020c04083f100463dcc3eb82a91fd203c4107819b04ca11bc98a41a9863a1f5a0b0c281003e00442cb81ad06d61d940bc80a308460bdc2bb835b02d6058432081a90e561ae40e9c20101b2074a100c53113f5074ea7080a910321fec1e689ea83531d9417b833306d61c640d484090106020420183f108b63dcca0e41a98c820bdc199944f04aa07147f281f3000a07441f8802328e2090a0bcd4e1015205e44f580d913f505860d6809b85ee16ba008c281003e035404d81610e161c343818281003e22742568597035a1d9417b83330dc60d6c9688137026200440d493b1038906a6140801f06b6074c0d483e282c30a0400f80d50b2e0a0400f889d095a06b43b282f7066619dc371835b25a204dc098838b0022058439586370c7a0b1a0b0c76505ee1c5c295862503ea47c43334011a85e0c640b0831d047214ac100866700223ecc21382a68023116c9a6820500210e2e44e8281003e0d6c9688131026e165c25681ad05ee0ccc38c872302c2155c0fa838b010e00fc9d7438b913a0a0400f835b0b2e12b40d682f70cee3f94163c08f03530b1c8f84161a85e0c6418e93ba8137165c140801f113a12b40d682f706660d6c0b5852302c219040d480c9019e026c04182bd07e20e0c7b9870327960f8a0d4c6731139058644e85230b2e0a0400f84ad035a0bdc199858f0dc60d6c0b087030e1610bc06a835b25a204dc09884fb06320e2c20a416181aa148c1c192db0cee0d6c9688137285e0c6418e823903520e2c45f88cf02c10c6618c942e8b833f5426d90708b5f133c031c0631a89165611886e482f320643c888170f2e05e45b78d51174116462c886950d32428a2c8d0ab0d3e4292299d06509b63f221e6d3c916d109560fa86390451018e031833306b6067437e93fd063a14ca04dc2f50666026c06780c906b605ac115822904aa07441e6452b858e46f2288d23504c1108e11b8422895b0d6c3b392d7057a494c324442b8b7e16ec380440d90b23af21b4caa701b22b3a15fc7330b224a1a0ccc6410455006e215801a832b025c011412d8ab2155456140d7874e4e042f08416805b156c2aa8a04803f065400f80551502035c5d5802d175e15640e1875f1761035e00f8003167d00b63b28194803f01540ca875f01ae00b400f85130a321b8c5a3401f8ab215ec199859d2ace20643fd801f0dc6070c5f48bc1012a2bca00fc57b0ab2167440b90bb169e0d3467e93790dba047c00f8b40805b15ec3b282f717ea0afc85d86cf177e0d3c01640d78ebe2a442bc80d70eca2a3c09689c7097a2a22096c2f7066605a424d8a6b0dc6465405a80d9151203fc0878a830d9a0d3c13986b925fa0aa497f8241054606641b4840d02590d7e24e8526857f205c25641db8ab214420cad23100ab01540ed8195175e2cfc0ce86e313fa55b45d441958eca076a02ac1db057e06743b282f706660d7c371851300aa20643fd852b0ab621bc5fa80d9032a2efa295ca0d141603642ac89ff13a60254502435f93ce2d3c2958b4c857f1d7c0edcba303b6006c5e241db8b5e1a1c2cb81ad0b2a0d7c2cb8b4303b60afa2d7cbcf008a126c34388990a2603642d08bb310320bb42d78a0116860aac9818bcc8b5f126c34388990a26168440c87fb01b22ecc19e8bc70aaa2d0c04a8ae68a5714ac5a3459b8d6a09fa2ccc19d1821155e11480690c490afe96b80b5232a043c10382bf060650449e780bf0a7b149c78d42b7856e3f52298cba1097a2e5220ec7f70fea1f2420e92468a5715e425e45178a2e18ca119c233084514462aa8be689ef176c5a144f58d721b22277d2ff0331138607f9194895b1a0c5f344918a3a18ca247d2e925d5113e22c844e88c71c2c894445988b223741174459879e0f6c1ee8ee488a33be4a6e83c91dd5113eaa78ef6887b012c1c9443b82923ea221cc439087605640ad8eb288773ebc0aa8f04887340f47cc81571db5109e078918c84d315f4134438d863a09de13b844e86fb1d04a0641b58c7a073c11541b3836606d43e3437585e621021b8c0730909) (ReplayFast.packedGroup 6 0x441f18c0f1536308c24d8519003205dc6144055800600441038045003e30c42eb8b608037081c085400380aa000c3f9801b0a261b8c0ce8a770036144c371889d000602a428e85590fe615e424d859f02f22e0a00dc003065e1fcc2ac8055015215e41038045003e167402888190cb642f4390873d0d821af40c7819d14ee15e42ce88170f2e42ec397801b02ce0d349599379265a36040d980c50242183c323841c831f01540548003003e081c022832f00a2196c39085590af2167440b90bb06ce1fcc0ce8a768007000c02a85130dc614643b28b92800701540ce819b0006063c0d4419b831e126c00f8207008a168440b8797033606a602a876514f9066e10385d700f6066a0c7c05501520cfc44e817785b204be2c58207008a107c19b856f02d242ec4198761256600041d984e70186108a02ac0550fe604bc28986e316ed04be054857900aa15642ce88190ff60cbc028865b0fe61ce40088207008a007c5bb86e3068208c405a919504a204241be8049000a0d5405c405580aa02a42bc801f025e22740bb8c3d29ee31e41c5849b0b3e14640c78ab482ef00441038045003e48c409ac58f06b60d14398856f02d2107c2108d45064e1ea42a8850d026e06c435780ab095e4c9c2fb8242825f01540548207008a007c0848c3d0bae2d8a02ac01f2462015491882070b2e1dac28984cf003e081c022859701aa35149298135025e0e1c05586431e360d7c0f740a982ee1fcc0d482bf065e1fcc2ac8207008a007c0548819217a1cfc32d872105090afe3718285840e2e520d4c1770fe6081c63d417782ee081c0d4876518be21f41038795196d06a63b28207008a007c03d8ba082ef081c0bb8c86831f206c3c693c3031d05de1038045003e175c5bf407b86aa0d040b48231060a465405a8249013e0014024828503510156a51889c805b0bbca25401f803e15e415f817700f60154016836b0dc6201c40c879126ce279a1b5c07b00aa178c3b283a482ef0afc0bb801e857f01ec0ce840300f6081c022819d09ed05de01685790936167c40c879102ed007e03d859300aa05ac10382bf141a156c00f804526ce040c5f787930f221ff440c836b17d21cc42b685190d06145c2d0852d17b2122c26284dd0ce6148c32f83790a6a52ba15fc207033a2f3a0edc9cf0bc62b22085cacf0fe62b1200fc01f040e178c506407b80f6042c3718a6a821701ec085801f151e09dc544410b80f604a4535849b03da1ae400f8a8902161b3427089c680f70afc09483cd0dc60f8c2d1849b0af6076c2cf88190f220fc44f3857b069a076c20183370ade05a424d859f102e1f7433d807b0186107c2c588330ec24d0c00087b909ce108e3d480ab030e49d478d4403803e2f343f98bc687e34d9c00f43e38b2e111a1e6c49b00320afa1d2c01f141609dc50242bf840e2fa424d857b057e081c00f85550b3e206485e8df10eca2fd215fcbcf040f081c41482bf00a90ba6346835d26f50afe95e8128840f0ba410380030ebe4d045a142078ebe20a42cb8207050204a495e8b430ade05a415f9195016a229c07a87e11eea44e401e912922961274239853c873b0a5444c437384620cd48758d0106e50e36034813e871730f43ca8c788217142c085437d987a08f461b417782ee28021b5c01f17d251845fa43698d5a51c211cc55d0471074637381d085a30c7416843598abe4f22199c50908b10cae2df832a864f1a2c244423d8aba08f218fc16b0ef10c6600f8bac81f703ec2cd4233815a08ca163c86d022d0abe0b588d68557234c08c42a98bb617fa0e3c62908bd00d601a81c684ef1a7430342678156224a11cc6c31be245ec2664237990e31eca308c1082ef007c0bb8bc6840b28a46f88a2484033e94144909083cb2dd43308b7c83c33f6c84984d320f1074e50e8d51141d07464068d508383321c0958c3c83530e04166826683372a9c5678d51159105e61d38780825b04ac61b40cfa4c2189c9f140118022165c0d580cf05020dac00f40cf82520044918812d113a144c067801102f215640e187bb0152559c17f88171032200485e873d0d72049c0cd875f0dc22e540f2875883371d7c5b84179835204b444e80cf02f2049c289819b0aaa126c2d0881721764de43af8cb68337049c2898281003e0d4419e81690022070c0549567102e20040cd82730ebe3dcc65b831f19aa1d6c370419b8ebe317a096c1a9019e4b5c0bc8281003e1d7c099857b0ade07042ac812d16e22da41a685190d06107c2c58e27102e4d4406183a70766066a0e0c1c10aaa32dc62981250d9e4d6485d867b102e13742488c90838315bc0968c5f09360d343ee807b0cf6030c20f858b09ba4d0c0cdd2530002221a096c125093612e2067c597002206ac0d492d702f20044140801f025a15640cd889d0152205c3cb8801019e29bc6a8875f14fd033e2bb835105ee0cf40b482731ee6033c53b419b8ab24b5c2b780110502007c3af813314fe29bc24d81c0825b4b5c0088281003e126c0968ac90aee144c2d08817100207443af819a83a32b241a882f7067a05a41398f731586033e18f86e1019e0d643ac823700461b749d2931e825b004424d92d70ade0a0400f875f026604b45678aa70383077433d841f0b16137400081610f52494c9a1802283530044900419b86d22b220bcc7650b2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ddc29782e68bab139ca6845cf8bfa20fa2d7c7770b5e0f4c1dd8eee8b5f3b941e3904a8b430d0c33288c6812b0cec04a459f8962046224dc1890dbd10861728422845f1164117849b021210822ced4d911190dde1bb89ec8b0303ec2a841d38a3e074a1bbc76906ed074e25081d2851716041a689b5031900460088b9282e7040c0b9828a8b37127c2b3889b123916667918f3902b23d1a2cbc567244110367eb903102963e9a191c323081a056c0ac8ea686473adc7e081571f110a7658c8af7162651844ec4027809e0a741918311004e196c97b45578a62147414683188a23144c28d84cc855314e43e69462850f06ac00d842f050e0aa4288428782120a1a154c1ad098a165c22f82a905b10a1e2ab82868b2f006c12e842e851709bc081828a8af7069c00d823106a20cd40b480b5232a1c8412490ff048110fe09383a4864b0c9421f869b0d4642c2085c2bd021607b22bcc2130561000e001943c8aef000c42a456d80061eda2afc00318ad156e001949a8ab3000c5c44557800643f22aac00312a114f60018b4a8a6b000c546453180062fc2296c003194d14ae0018a508a4f000c656451d80062ef228cc003144d145e0018bfe8a27000c6224511800630ea286c00318b5142e0018c5c89ef000c64744e98006327a270c003158113360018c50898b000c63b44bd80062f9225cc003196512b60018cb48937000c5cb449780063252248c0031495122e0018ab88913000c552447180062a62237c0031565117e0018c8288b3000c5ae444f8006306a224c003184110ce0018c26885f000c6064427800630b2211c003185d10860018b6c883b000c5ce4403800629ea1f8c00317210f8e0018afc879b000c56e43a5800629921c5c00316110e1e0018b1686fb000c59c4377800627da1b5c00314650d7e0018a38867f000c50c433380062912193c00316750c2e0018b3085ff000c59142f180062f7a16dc00314110b660018bca857f000c56642bd8006325a143c00319090a160018ca884ef000c65f425180062fca117c003173d081e0018c98840b000c64541ed800630520f4c00317a907760018b8483a7160430a4013802651d40d986db0682074a0edc5ad0aa1004e0098355068208c40b4830528ea07c417986ff0701004e36d801303a70cd40e1c0d50349004ea3a86db03e208c404b801328d64684a2c8377039a44d42f78224836708c4a4290d48363000c2da8c8283533dbc025885e833717bc89a418f872242840208e9882f3128442941778b4604ac6a888690ef609a4557412f8e6a1cdc047412986164aea08ac06d076d044e23b84e68217000c51c9461191d04060018c27153204ac5ff40d9a7ba4de2056c003185e513465f40a9889e0ccc054822f07a6417a054c3df2a3d02460018b7a81170b6c07180eb1d4101460018c66808b0d04080884904910086a3188b8803f16142a8401b80060242008c661170d000e00880028033228405640038036007c05485790032156400180210a32302424d812916b100860018019015215e400d802100a212f45ac4021800600640548579003612f460440038032156405485790036000c00f82070b2e28544f4849b0dc6167c28588170f2e074c5088cc9139205ac0228021011619ec32588ad13a9006600d8019025e02a4001810b240205ac10380450036007c06a8d450b2603643718b5b294619cc000811309e601542b68b5e8227081c022841f0ab615e42ce88190f22006ca1284810cf6122c98581dd05fe0a4c5fd40d9840e011400d8003003e165c26780d902261d945af411381aa05ac0898115063e0084600412f8036000c0978a1a8153006c0018207184a287424d80a90d8e30c2054c2070036126c0018a1d184a011428c85a110322d843fd86e303da1ae41ac401b8152006c2ad857926ce1e4440c880682531b642cf401b8036144c3718519000627ca054c12f003602a409494610a260afa094c20729e102a6001820729e9014600f86e3066a1ffc689402184620cd427481ff075e228405681a6803700842bc8177000604bca7080210af2167440c90bd102e1e5c00d82051aa21b8c4f9800329c215e42ce88170f2e354437185d513f1008600d812f0252000c00f820702f2178c2d1817726ce15ec3c888190b42125c3a4933103d1006e001812f29c2006c2bc859d10321e449b3800300a21b8c4f9812f00a2168c00194e1003615e42ce8819217a007c2ea8a3513c64ce401086ba80a3000c09794e10036045c2bc859d103242f440b90bb0252007c0548a2f148e0d9c19780510e7a273432d86b905e20a1c4f980ad82d60d54118833521d60ca405980ad04f20af422480228153133c00194e10af2167440b88010f2e42ec00f85d5095228d41b381db0152060e3049321234d006e0978179003e178c2d181770af6528c00d41798006081c52487f314a905de2ad876f0b3904be3b2810b8006532a054c00313be09dc4f140198a2614643718b58800700640ce80110006006400f80a916a61b8c06c8bf703062bda054c2070b31006600c80030022007c054810b003e004400180a9040e011453686e301b201ec549410b8ab2000c00881c30dc622745a985790ab2000c008849b0b3e2d6440b8519025d02a61038045153a309424d86b316c201ec6014055883e48fa00cc0550006) (ReplayFast.packedGroup 6 0x21241d1835d18d64e740bb879d0f521fbc20d853883b71d8c6308c69033e2aac5b984c70b0a0d04000856b0186034c0ed95650146212492e820b180a4b8c12c8885161d082ea3182a910ae106c85d87a91c3e168a0edc76318d22dcc1d08c0518c60a340a18013161d07463b181a318c2198463441b985d617720b9c1371e41000e0018173067d06b621b84351f35024e32b8092831b3d6c0718fbe828b05140d2876906bd05161af81a11455050e28987691865033e0d68143090e519406740d98ca21ea2067c2cb035a050c24380d9013602a427980cf007647346e08145072200ec02a856f034d05161508e531cca0f7467b40cf835a121c06c809b028613cc05482cb019e47346e0839100020aaa067c1ad090e036405482cb00ea033c88580d503de22a485040d9819e0b2c03a8209221606b40a2814303ce047c06c8e8909e606340dc819f115203540b581ef017a440c23a800103b506e608f81e70596051403a80cf041206e417d8c6a837320ec17c82fb18660b8c0dc82c10f861e8c9bc8aaa837309bc602418d85c600ec24582070a26156c9bc879f05f21f0499581ec81b3050c06c858f0e1e496206cc1d1059601d40678209028a050c0f3811f03721b740c68aa101b231220c6c2e3058a1f0c3d1820b06924de40c685290586305c17a8c6a84170d9455541d1859601d40a2814303ce074438781b883a30744028819f145507460ce81d0819f050c316862b019d07460d0835e8373047c171813d01f213f42ba85830916144c2ad915d0f3e1f04160826f03da0bdc02841ad859601d4109942d106e050c95894da828b0d940a181450eba06aa0a2c75d0075050e16581d1073e050c387878a828706b43b182cb03a20e7c0d68075004e05148f88837090e214c20c862d02860504230819f0e1e1c6ca38808f071251ac0f7414583a220dc243885308320b2c1cf862d00ea17e40dc81430282118407c820b055605120d6c1d10596214c41b8487083201d401381430282118407c859306ca07bc3b581ad0e620d142b8849483a3121c16581e7023e0b8c18e8339082e10941fb8f77063a121c19c8417084a0b2c0f3811f05c611440e881a118d507460d081d1113111462288763188d11460cf8a210b1250dc62081910cf110962438339082e0c743ae875f00a10fde24b851303a2081a19cc2cb04264a5a18ec48705960ee404d82130fb50c4e12e84bc85d308c4174430788e2067419f406f80de46ea16dc31d1e650abe1778d68850f024416d8739050e0aba16dc88301210abe01d8602813711442dc809b0bae3bb2121c12f04850aae2b3841f003d09fe56f866115b109d62389359084506de01d82be82bb3cdc79381511d2d04de09b8157029a3a5209bcf1d02a23a4a09acc6118d250dc51541319d7e053475740bba4ba4ada05bc0b71fa240a40a78eec816f02dc7de81511da102de0a9815b1d7102661a0948a807705740ce803b06261daa01dc1b702ba006c2c7816b0e620d1405b82af06b63514a518131115e04d41fb8137074e148ca4f827f06523dcc04c88cf017600ec459413782ba006c15794a3026a0fdc6a28137036e02dc0ce84a524ba09d439184ed05ce014213ac2af1a8a04dc0db815d016e497400d94a3026a12941fb88af01aa15c4398819d0b1e05ac155925709e61544212847504ea1c5433a84c301520142155c2af1a8a04dc0db815d016e497400d94a3026a0fdc0ce84fb0e16032402841b7836e0d6c157424589621c2c15541b782ba06742c781b7007a012c16d8307074e22cca4f863b119e1c5c385926706721dac12284628673163c28c4307860e05740ce8050860f0b6c0db804b007a05741dc8001060e02a419c80c8860f05740ce838702ba06dc16d852d07621c940218049033a18f42a094a302720c1c377876b011e16845a14541803606dc01e82db0e4a012445385571a8a15041104557832205741dc8001036e00f416d852d0672010c0f7452d8e161c5c0ae819d0b1e527c28183870c6e18f43e2808f0ed614660c8871f0e290ce60b5846d1ece05f423442db836e012401e815d033a1c8c46c8386855f05740ce82d8836f006ca48815d0b1e05ac8d9859f0c9205f40db88c90a4600020dbc01b0b3e46cc2e98001055d05760db94a300360c640db815d05b650e43cc8861294637c425e42db836e528c16d41b7836e0ce419941b7836e146419c84e88a3350dc0ae43398672117c0ae41b782ba006c0db873906a506de19c81ad02ba117c0db83f088bf5184146851886a7155c25e433980360d4c227833906310d4e0ae801b286e0cfa19cc01b035a06dc22c41bf8eca14aa0aec15d035a06fc3b2852c846704c441541b7866a06da0dfc1bf035a0cd42f181b79a8a035411881b7026204dc119947d004506fe25b841c82e7041422440a7814e0dda0aec5e10bce12dc286852b05ca0cb40818339014e05cc3c981bf0f1a117c1a985ed1ece0d9408f815d00fa01fc15e819906f917b606a85308bcf528c2f1c4b70a61178600d84b7084d10be397872d04ed0ad60bd82b507410dae217836b098a518422f4313812247cc16c416582ca0b9413783131c35176e7df88e51da5175e2dc83c51e0116e6228809b07b60f0c777409b87be0f7404d445188a253741f083cb20e516be35385b88a5f1f4481642e78b5e)) (q (ReplayFast.packedGroup 6 0x8cc02b8b1102960b8c0469501042508ce588835f00ae052c1c382e3011a540458981350b623b82109cb1302ff05bc1e5414b96060b9457b4017871607bc5738ad504621d2c1c381a502f6084c00b82fd0116052c0ac8233298a14840a0401783de2b541c58ae704621d2c0d2817b02fe0e1c148831507a208cc0a08521298a2c4c3eb801702dd0f465738ad503de0e2c118874b034a05ec1098387029a16cca62429184621d2c1c3838b04c21b9493b823303de49440d2817b0426052c0a6808b298a0a442928729240a050a119c2331d750e2e03e80df01d607bc1c594c502ae05441e8438b8b660e2a1e8cf5324263d821c5c07d00360e1c1b2808b07160b941f143cf9e1e0db477443cb826a3b8a1e4cf3b1e820db479f43c786160e8499c84ac878b14f40f883cc8787214c0a143c187820c34168906a878342a41739064877f3bd478482d11dd10dfe305837e877b1ecc1de902909b640fa1dec4d30a5d020e19180828777050412f91bb10290ee66f8830a875b041418343a384d23b521d0c4e10ed22aba1cfd06904d2429a1c9c53320910dfe1dc916e805f0f94017437b87ae00ba1b9c3d9005d0db61ea802e86c70dfc017435f891a00ba1a4c499005d0d161e9802e86730f44017432b87ba00ba191c515005d0c761e5802e861b0f240174303878e00ba17fc3c5005d0bd61e1802e85d70f0401742e7877e00ba168c3bd005d0b2e1dd802e858b0f8401742c387be00ba105c3db005d07760ee820a857b0d441b942b5a1421672154c30d05a10a962e6832a85471d8c00d42a182ce123a14cc12f0d610a0e0978282835b3ea40d68f1e84d717cc21e4269879e00ba11dc75d0076207a103c1d10bb505be28d802e827b026c0a1851f071d0306118833506a20ca204bc16f01e214941038077094210640258023018252442b5819f237604f42c180970e55081e29281db8b6a026a0b7c0f102de34b209ec0f1027a1be48dd416f8a9603c40b782f303b505be078816f03b7067c9f3416f82de1be40cf8dda82df067c078803d023201a48dd85830a4a1cac2b5854b01e200f4011833d054a025c2a1822302de07e402d823b0ccd025e36b816f075a13cc333812f0852154203fc02f011a123428d888e80af01fc017404d89660e02019c1db040d00ae0268fb307ce0fa4019820d0c02141403c85c300ae025c015826b011500ae04b805701463ecc1f383e90066083430085050bb603ac015409780ae3ecc1f383e90c021414134809703a253140ac815b24263aaa134c0571f660f9c1f486010a0a025ca62815902a6056c10992130467038c74f4097812e015e7d983e700660834300850503de015c0a3c14729dd015e7d983e70c0214141f48057046603ac07294b6846709a40ac823284d33aac0748e9280af01346e086010a0a3ecc1f483e701fe015c0e880eb01d23a6c0a9829880af064402b91b30faa0a8a04bc04d0c02025c1cb41db83b60c8a04bc079009a025c01180051b823ecc1f48033041a1804282845304d2076c1508322805700140268dc11f660f9c1f48033041a1804282807901163a5c04b8023072e114c150802b040d0a8607c847a853301347d983e707d21804282803300f2170c14c8e931d2a06441d391ba853309a4753826b832246c4a32913684d3025c3009239005700ac0e58e3e846753e4a7e42139d56038c74e4177808205da105d0430d3640c2103c3230bea05340a88ea883a307440ad94fa83d3545c0f4814d02ae3aea102c62d0c42050a0f6d08d206605647d441e99f4a3e2c0a88eaa815302a420c802e83bb1a8c34c903483b7052c0a9814f1d59074677b81531d7505de7fe85cf07250416082817702e2006c18c823103a20f8a082c177020a006c28b8349069611c421191f306310746a768cd0820b006c08284270eca479a082c01b0632006c082847123ce05dc19a90db10ce07443af842283a300ec88184330cf63d2a0bbc01b08b104160b8836c8207040c0828b58828f03ac0728f348137105c04d802e828b1a9c01a414388260b9c01740c9819200ba09ac37b005d042e19e829880a30d841b18328805f042c028802f0eba31aa017c147028a042c0e88c69066204d46328c6305261e3c40082690286051c0a2810b18c6041409a8c6502ee2aac12e92df180a1ae40178b72826b04d40e8c10b0ec6014209ac10b16e6042c6348147028a01440bb8aab0b12318c0009461180a0cec08285e525be196c35c81350ace127c20f92a1244254743d4924b1f6608cca728302826b042c0a3813482ef042c0a386d082171da40a3801b0eca042a0a3c177028e06742b6848b0ebe1d9410382bd03d20bfc99c8143051a13da0bbc1a3028f051c028849f09ca2dca0a3c1470036051c028819d091608140f687650ebe0af4103946310ae07a41a89113046207720a3c1a3178605a40e88763033e2aac5b98231000216d40ed8177028e30148648143024a082c33d868d26b231aa105c483076601e42d1826b02560d74635414798c231a42b0832f028e120c1d98c6304ba168a0a3c67b0d1a051c635417783b616d43b18c6118d22dcc1a08177180a082cab2927503dd082e2c280010ad6028c42482a908361ea48c4910f090905de0b4876318c231a40cf8aab16e6131c2c28231068200042b582b52192559404c81430146) (q (ReplayFast.packedGroup 6 0x660d1807d0016015c17d8199039a1904439944f066e1d7c3b285a3033a05a42bf81270032030c3ea818b0f3a1e8c85e886b015a3544996867b006e1274028947505e214c4a31831880a3040419d850c806f001419281dd07fa05541b080510dea02e403e861101ce3c7200cc2fb00fa006404581ef02aa05ec1c3401980ae0bec03e8199000a513c0da816900320d4488084c704fa030200cc3610346015c17d864100fa06640e6805b07de0014439944f036a0cdc3af876502d20d4c00c8037047e01440fb8279109100de38681870a6e4fd413d80370126093a02dc07d00ae02d424e81ee8017002c29180568017015c0f180d7069e068c03e8337033a006c03883a5032e0e9c02d94b3001602c40f582450276011202dc1690462151419388630df249b42a1805a832f1d940d1807106fa006c1f181e301ae065c0ce83a50186151419392b30f3a42f41dc4197834614f2038c1a30036015c0f180d700fa1d940ce82ef00e2065c0de81c503e2002c2c583a70b3e1e1a0e2c2210452012499b41bd85de01f4122813b01ca06f48d891af03e2514a0dec5590b7a16620cbc07d01ae078c02b81a3003601c43b2819d0026002c1d381c503ad02c60ce81fa80e30bbc0ce8071016a46540fd8255057901c62b78337033a05a4177836b032e061c05580b100e24cf40de436b86d60124002859f00a90dae177822103e207ea0f1c0d703461d940b483650716071c0bd8181032e091409d80df039214f41e680ab0ab216f46ab88ca838f01f40f140d780fa035c1b281c702f6078e78d815b06fd071e0d1805701ae0e2c00d807d0eca067412291cd06a60d840e285950799071632088b30802071206bc36b00ae01f40ce81e3048a473406b819d06d6078c12293c5096212eca5691cd00ae01f43b2833702d211cc23383650872039434a81c7030e166429d80c10b79071e8e283510b1605a40c091af0aa208c4002870b038e07148a4424580fa0d9401941e380ae068c1d3858b00360cdc0ce817b0536078c12285d2871701f40f794c502f6055c1c3c0df01d63d4a1b5c41f0b160dac2b781a3003601f419b819d00ae0e9c24e84dd28ca4e042a9861b0e160e2409781e308f2172a1bfc07d01be14fa1b5c67300ad09f6152827d07010a9645181f3004500760cf851f074e19cc06880d5032200741ab82a5123a166c02387e086bf13141af8c6d098a067c5178763286e31e21afc8a9178d0d5e25882b284a7094c41840e186ae0384a0782c52131038619580e11f050d5e7838f0d04163bf219fd09920b60db4848429786560bd41348ede85270a4c14b8e51058a33a214bc32b041633d2149c29719dd060e0a48f2a82c710ac2e3411b801e004a08cd25d080d000e001816305b1006608c80190235058e0018286803309e427740038076006c3af819d0eca15dc00181630b46060c25c94370bca13a41f8865b003212f20c1c19d02c6062400d83ad065a15f4a3082930952143c3c78797100214c40c1837c8677097426641bf9e7203a481980e51db20fcc815840b2082182c1ff9023081240ec0df833b099e134c7e190f71bb63e5a19dc3f32056102c1bf9040837f1f7c41a915e828f0cec0a381bf061a413219dd06121460b9c83e42ad855a0ed4708433588d254f2199d2a51df50c7e80f902f06f63b4a0dbc43b036d0ba617490531dc20c7482342e985d20dec175907085d33bac1688ef685a742bc1689088855309a41a285b31e050a9624f8596853b13f4385809a852f39341618e62852316d405442739e060c0c83e41d78822075c04d42338b0649dc3a182b28427084c83082c520cd084e1b9837b214507861a2832b20c106fe0a390668207040c1bb41b7a11a41d4aab8fd882ff07c466882cd0e160b4a0b1c1bf0076124400d833f04ba0cca0a3c36d05a2420a084c1090af614d2084c3350a6a06cc8d441058212041419f4109896e0dac084845f0a1a14ac172832d0d960a4c43c878f047642ec13b939d036d042625c8333099a1124a1c878f21761d7c2bb8109273a149c01d83a0822708c41aa90c90171007620f849f27ca1d4c00e400f85e61b6c15281f1001e516c1698637075d042e1aa8231052d034e2c190bb0c464aca02ec8b500ba07f41dd4091870e2c4c573801715aa067c4ec8091163235c43cc886101a6042c19d829c821708c41ab816b06524c1445040d384e6518457b40918ad20c7c1a1809105521d12048c31f0cd6058a00bc091002e1284148407f80fe038c066c1e10b8213542688fce80ff01fc06684d509b63df2066cadb1ebd02460488ad505d22b9a048cae701222b9c00b85850a4a2b54118874b019a1a140a383a7293e233ca3288b727564f0491240cd802e2b9c56a82310e96486406680d302164f040898147aaaa2262089c5250b0a0e9c089888882172b540069141034a02bc04c834102160b1a089c6ed074e51944678685217101fe7bf8f8509a63d92039c17b0065013616682ab009a1ed200bc08d042608cc225805702fe005c148807f19b6051c76990a11d9e09a419c82cb1daa3b5c76885a9022601ca03fc07f04662c4203fc17f16261c9c03f417f96260d7c1198057011a2b5415a8b110b6205fa1afc4a5046708cc148c2d901230244118874b0355084e1c3821304672b5457382310e96127c27281a48427) (ReplayFast.packedGroup 6 0x174201cc0a311320ff4a5580c101723edc01c82268183143c7e48fdf09823e3205cc8990742342c3d087850d4603b205bc0030b0a15ac45188bd046201ec18d84c700da008c04383ed033e050444c816908fa11d42a884b30702073c78a8295016e00e42878fd501c63d8a05bcf5d01c63f1a026c003033e002c0a0802d113208c4058808b114601441a0804d0432087c4228e59016a02dc89a842b0bf202e4a57929e8173000c2da807e816f000c132929f0942390c20740b186ba5142026c0030116228c016800b01624a7c2508899033e05041de816908561904111840f000a01340b140b1800622640cf8141077a16142b58169228a099421586850d160a6423282950319022e005802d002d02161a4869f0819020e2d8800280a31d8c00140138a0602dc44c832301060bac1c9400b80061d8c1a08051232a004c1188355001651140cd82628017000c2b58051232a004c04c800b02160212005c051232a022c00992c100060d04118819f2aca4654005824a8127000c29282348117000c04585b1012602b620a80c8812708c4045835508d610c2045c23106aa050c03dcd3504c5002e0098355046235541318261001644d423e84730bf2050a028c2310682014405794a480e30a44001405186aa0d040b4807100a100e601c92a880e30d040b4811306aa0c848d982e080cf000c2b5816908820a7a02dd1190005014608991b306420b5a01dc0030b6600ba01bc231260e4352017c1db000500b60d18002803701b4034862e803306bc2f585af24e5002e8c380670491000e0018ec5000611bc14382d88007002c00d81a700060412005c01b001600b41d6400b80160062016c19d0eca002c01b889c801700ec0d384470016100c11d876b0016006c0169195016a15ec0fd8108805b002c11d876b00360eb429a802d0912004c1d2402d857e0a341d0400b805a06240d381ab0476002c3b283651a4a006c37c802f00a209dc05684ad10ba041c2ae86c30f1a1ff402d807102de057c08f82dd064d01c608386f90476499c1d385230a864714253853709960c9c1bc88cb00bf1904207405b84760942028c189035600bc3b2823b085e0d941b0834d00a212f429881070d860cbc6f8885710ba42ec3cb883325d60a843de937925664cb40b7826d0c9a048c09080c50cfe017c11c828f09560612028c189035600bc3b283652672510442b830b1be20df2017c23b031206ac00d842306324ce41f1402d831206ac11d8765003600bc016827708460a34256402d805e04940c481a703560d84692801b273a4d643d0878500b60c64016805107c619ec8d480c3098e002c19b801b11460a940fa8071089e124c0768699014643ac42282110482194c07b8ebe80e315bc02c816080b700bc9ce879f0f82049411d855b05ca09bc16081e700a300bc0c481ab0eca0d8400d802d10c60d4a017c189034e06ac11d855b0eca10bc00583610036059c28585170aaa1434197851d099a041c6f886c310ae217443090bb0f2e444c41987610fc61ff49bc92b3265a08b41a48511073213240918121018a19fc33e87cb005e0d8c2ef82710ee100b600d8765083a116414683f080331d7c3b280190116168c093857f0036002c2ad8d0b0f3a42f4028812b005a09dc211940b28c603fc8ca828480a31d942d18019033a006c028402d8256108200cc01906ca016c038853d005a0abc16e82db04f205fa038c0190eca168c00d807b06320c4c298405b80b600643b2836506c2006c0ce8ddb071a09e43af807100f6465417883190a620944a9c946280e300643af87650b4614f400d8765033a4ce413b842304ba0f1a02dc765003201c40ce83370016006c2d1805b016201ec049882f06ca0d840b4875f01721c8c320834906463bdc78d80b51b1502e60da822b045207dc0fc82cf027e4bfc12080f90d1e023c13d85910a1e12f2049c1270ebe024c1288ebf0d324d62058c12702821d7c0498ebf0d3209d49ac82e50a15024e391864106463af2038c01906ca006c29e8071033a07c41148221266e097c38582dc80b700643b285a3024e0d9400d800b033a3adc0a0825f00b607c403d933e80b71d7c093825126b20a2c34c83230c823b5a00cc76500b6168a005c00b033a1d942d181a300320e942bf837d00360f8c04980df03161e743fd823d06150066005819d016205041b2801880df03ac0728f288033006403e803302f601bc05c40b18032068c005805700fa1d940ce801b05de03040ad815500de06040bd824501be03ac7aa8fa5016220bc24e801280df05540ad80930032035c0be806f01ca3caa06bc0e51e4103060d182ef0032002c02b8765033a02e406081c700de20bc2b780130b7a15640df40c185de068c05c801b0032002c02b807d0eca06740c0817b01be030441780b100f701ec00940c19ef6055c7a8406f8032002c19b819d038e01bc0c340b9803201f403980e502b9024e00c81a300161d942d1807d033a047c0a7855f087e054417780732a0500660d1800b0eca168c02d81a301260bbc00c805700fa0f14a2740b184be20bc8d781f1083e1274a5d82208127068c00580190117006c038c75f045d0146028850a8033068c00587650b46006402dc01b07c60df412e830a803301f40d1800b00ae190443987650b4606740b88019060e00de15f825d0741)))) (q (q (ReplayFast.packedGroup 6 0xa060c895000502e63da8002816f210c00140b18b4a000a056c4d700050286ab28002813f35340014093923a000a045c5830005021628f800280f3067c00140758342000a039c4a30005019e24f800280bf1da400140598b5a000a026c5ab000501262d38002806f15ac00140298ace000a00fc32b21450056001858507021eb41b44013802a004c00f8eff06723c3a00fc373068a426a00ac003083e127c2b38015003e00dc73e909b1cfe0cac01490a8806f000c20f849f0ace0b141618e5f21263984014c4e72a8d007e0018015093e3bfc787820b1e121484aa340158006107c24f8567001a005477f8f0f1a0a341c10582ab0baa3c2200ac003083e127c2b380151cfa426c73f82ab0656175485440158006107c24f8567058a0b0c72f90931cc217541554013a0d63ba4161905c801704b463d4005800615ac0b4819f04620d04016800b0026001400a942b005255948ca8099109200dc1aa830503fe09e412183290a92455c16487b10092007c45040498006149400040378006082417e81410b7601cc2d88397040900a60018013005a067c1a08231249209240248036803f17bc2fb872a802b229c001800b00d601d4016801303fa0bf41a0819f2aca16cc02640058006004c005802d0682067c2b580052aca465404c82b1002a07f403a82fd0a42013200ac003002a21240e484b1041208cc2dd86210b6204f200ad27700f20722002c005068208c416340058026002c1a08169001a005425880f301e2007c1048113000a15cc422401f8006160c315862d0a0d004e001800b03ea07c42b58169002600a400f80590e0210ac2e685850531016600183410ad605a439985870b02163200fc003033e002c0f880290282004c0fa81f3005a007c424875d24923cba026d2490065007e001854d0a8e002c3b183410462211486a809f0422083c3288671003e110c03380a88053000c009800b03ea1d8c0f988a3068208c429086ed009a016402f802921aa027c1d7925a8053000c00580130a4207d402680590dda0d0405a80290172000c29080851c861c2c056405983ea07cc1a08005025e211445080590bf20aec190857309f602b202fc0030b060d042b581690aa21ea42cf88492ac901360f988a30682085c1078087108a3964721804580060e9c26c40138006002c0fa876303e607c44518341033e15ac0b480130b06148402f804d0af2085c107872b1cb201142fb84b1025e195202fc0030b0615ac0b4919500b2441c2cf93570aa1013600180130a42160c00581f3114608c42b581690052131c01184b10a0213f4234831b222100ae25080028053000c290800b068200a432090e9013600ac05888448053000c29085830ad6002c3b181f311460d041188235000202a46e4863d1cb2011406c86708027000c00581f31146017c009852510a6021c0da926901061c8c0a1401f809a4652009c05f0052002c016801f002601ee2da8002803f000c02f8029001607d43b183410ad605a410b820f0e56211472c85f7016a19c40978651003d004e001819f03e205040fa81f3068208c40b481b5025e0aac019807b015243a4428801280f708d40ef868080bf002c4518341046215e41068215108a396405a805f00f602c4054407b8006390c0bc80ac80bf000c049805e8053000c0cf800b03e205040f988a3068208c40b485470a9203ec194825b04b2028407a9565232a02c40148579042a01c402fc5250b620f0a014c003007200cc10b802909b2021a014c8bd224d002e014823100be01ec005808b045218f413282610e2e1c2c18a86b70701002e001807b00be00e4014800b068208c40cf80b70536030406280f5058d0316001856b02d211ec15940c18006002c0cf80290072017c03d80b70536152447040b78006160c2b5816900664f142da84b10e0a0a72042c0030ad605a4180407b8006067c0058141005a226402f80390052021403d8057289e005a042c003033e002c016839c81031d74001407b9d6e3af40a5944f0645017e00180390052017c2da807b0e4a02a203dc003232a0d04058956480bf000c016800b05fa228c01c8029068208c40cf807b2492092404f821b013602a426383950756017c011407b80061284001802d00160bf401c802900a20d04118819f2492092486a8d83043602b424f81b3032501360018231009a02d488c404d800614941a08093009602d433740398b66000a014c0030b66000c028800b005a0d040cf803905c6052c451804d253e021c132801500d201b442181b30052492403d40298052066c72c407b80060d04118823505aa051c2da8084809b00b400580390296228c17184c700a2020432080230446013402f91951079017e001800502d203d4155883c809b000c0e78005094215ac2c283410462067c0b4840f074e0ea40a0807b062a013492480f521aa446432a404d80060d04ab280fd048e12cc05c40398006002c1a0819f0116228c01c804d27ce01a407880872aca465425083a700be02c6721883d1cb1013601c808b1146095c2cf80030682559401c800b0116228c07d84b10ae60b3403685b5244500e60018231001602c404588a3098e01440168341033e15ac0b48141009a01b41fc83ed00f6021c011831b075202dc13280c308f612cc07a87012aca02e41a3889900fa0a5401c40b98ee6) (q (ReplayFast.packedGroup 6 0x151c071806081c3040c02b8eaa80c300e40388db300a20d240ea847701b2031c070805705123aaa01dc07707da021c92e9275239a01e4030845b0692094c081803a8133151c2a6854f0132038c00340998116151c01c807b0c0a01dc06780250e4a026405d8086813300e40388099070a089204cc54d0a9e151c071405f987e049455b402580f6017c3928025011600e4014808d052602a4000823b0766038c1d884b1095e13cc0748099254202ac02381a524d235148dc40e9883e00a4054848501d234e40478ad481d3011c0ca4025811a001c0288725004a00e405482b504fd03961a680de81bb1cd425980e28087010c07140db8fda0d62052c0390039023e014808f075e55c204cc5f90b91024e02f81a4810704bc1c4800080fb01d4607406588220412029c1e901d2014a021c0f5280e4634021805a80b300dc4044053826e05cc0c18e9a809f01040844033800200ca026c02d022d00d6769844d1ded00c658a812714b9004e018807b002600d483a831d211900d60188013065609ca012c02500f600c4181831d00724232012c01300f600c483a832b004900c6009807b1de23bec17a8025807209ca009c07b002600e41bc80ed004a0dec77d401f8052019c910401381ba004c018804d006a019c04980f1008e013c7fc801e809f019c078841f0052139c019404d9cea38942f987ae806b01ec018803520ae00e40f04035911600c400983b1006a555c7b78f311f6205247f040359e62007e00f90948063004c7738f0b0be60e3c2f995190125004e0098ee700723c0c1058efb00623c44033836e806300e4781820b1df633ec06e80350062019c080888a806b00e4781820b1df61a9c03383851d9200e47818f6f1d6212fc01a40138586004c027805311160374026405385860b141cc80dd09c6014c0418e5701c5014e7b7838f0b76020c0db404f85860b1403d908c809b020c72b80338126038c02392690b7e16ec1fd4013858618c4109808320ad0046284832300660044009804f210a01341e0404f8a120c341b69051009b0104043806900a5004e0098ef5061a3c3a009c31d058a4212008c033002201f40274011806601640088013009900460b7806d07da49740438065017600c402d8051002101961f6806d24ba018602d800680b30c8c44e404f80f6013a026cd0500660f3c683804f071e3dbc2dd8eb5029a0134761404f809e426c1628efe809f082c1958f0e8027019c1d9801280671424191804f00b2019c20f8725113a0ecc01985ef0be6039202cc0590a12013c0308ef505ea019c77f4061863a055c1bd8fa300c24142019c03300ca0c740ad902c80cb01642848edd077e05640308eb480671424027885100ce009c284804f00ce1ebc02c802900aa13cc103803304d20cac1ca8ee880b31424027805924ba021c020805a80b31424191806900da014e281889c809f014c032861f011a101410f806d0c7a016492e92750f5e09a4027809908da02947ab80db1e4902960a68159009a3f1204cd03902b23eaa032c0571e623c24774826900f63bfa026c04d0669014e029806501320c7479883be81333bd40ab837b1f4609ac8284065811a101410f805905a240b40a981591fa64a947d14059a04a054c0ac8fcd254a3e7a029d08100b23c240468405042e0874832901920020b2c03286192126014c3d388251bf24b647c28473020d016684082eb1e62419201fc20b065604c201ec3f5000d00ee7cd836d1f4d009683080ed211900663308c72800f001c01d85ef009201ec94e80510ce1001e00c806d000e1d0490f85bd0e360c3c043401980f6006401c80ea800f00fc2dd8039003201ec2fc80a900da0edc07c85fb0bb201640008349010e497493a80c7007a0f2401280510b7a02648b387a70f561e24003816f00be0d7c0d2400789f606bc72690531faa3e9410094cf09820e6c077810d1f020294003403f803201ec01c803f01d75364054403f869201ec03680590072000407582df09f6350c12b925d007e01442de80f7299e0c44422937281ef19c489a874c81d7006403d803900da042c3388675068603ac043803d81f2009401f803d01ed042e03685c50ca2193c1db8e69253e49d41f68025007e03e407bc0c701ee424c7d290530d4e130401a40f782de17a41b6905d028a3e6a00cc04900b201ec01c80010c3e17bc38b8d0f0e16014402f87250b7a19c40cd86450ca253641b880f700da087410b8e69253e0d2493a80250132031c0e18019207240bc7c990370d4e05bc01a4019869200640b78bc68033424c848900f0c2e006207bc37101ee49442a884f30692074201dc07b00720074408803a81f704d40b79052803b03ec00e4109a53e02da082c2e9052e0ba40828ee305963bb2083c2d320dd04161748303068a4122080c04d060103f61a4908e81f703f410580fa81fb03f417a8269209503f682a82d120e503ee00e830d06da411a069c797265a19ec06940f9867e0e7c105833920c503de18f80f7068a0e8a07bcecf0656408200ec01d20a6412417f905e803b007483882e721150076165833920f5000e00e800281e70d5c00140f18b2e000a076c2a90005034e069800281d705dc0014097812e000a073d0fb000503967ac800281c70aac00140df83a6000a06cc1a90005035e42f8002819313ac00140c59152) (ReplayFast.packedGroup 6 0x321c63d8029083e0cc406d8b1b001608da010c051179a50dc5e280b10f2e35445d98bc715ce51840dc8ba280170be400592ec803f499c0c880708037015c01a40199eda076414140178096010401a4013809e00ba006c0cd0a062262005c04904050016049802d001629c4542800d000a0d0401688a30112072c17c9249054e4e0c23f400d805a2972005c0930016003400c802d015a014457387f9179a004c0728899178e04ac2ae825d17662e8c04a8b428027019c01684e51685003601c802d001a00645e2801701ca215c0048ae700a22f3400385610cc2518c009873b16862e8c0bd86b900dd00660168081179d0036016808111322f3c093802d06ce04ac3ce879f0f462ecc85e878d10d6360436e8ae7178a0034191805702be03fc00980511799004e2b0866128c61cec5a184f51745003603580510d724bec5e6400b8072024c016800d09260204028800b18e6005c01988571171002e04083490016039401b841f09ba19cc58d80610d1611e432080830089002e040800b163601645bf400b91320d24005841f00c215fc093836726b21e7c33d877b013e02e4166839904f2004c58980158952143c26f401385e6454a005c89901020d2401c8141024e55549ac86410d2e002c2878fdc801b00e4049802d002a00643a3800d1132004c0a08067024e3f54287800a8027024c0168019001a226400994010dba049c9ac867b06ea2b52006c01502d200dc006807b003612c400f80390a06499c1d980090156099c02d80d90082184200fc0390dba13c422b8d628037012401c85010dba358c061841f00622292006c11f26b24de433d87a310d6360436e800d003612c430684b102d2000402a401ba78a027a006c11f26f21e8c4358d810dba4d6433d802d026603940048841001900660498013005a006200ac013005a005400cc08116fd0056009802d002a006425a8ad4803300b40288039003231c4603801710ae008200cc03916fa2d4ca318857002f42ec023836711310056016801500a22dd45be8b6316a64e743cd9462802b0cf40198b63025622640728b770182007a009c039005a05a400281bb0546004c00a8081002e00cc33081b10382226400d80e5014631e402b818f01f5005e00c8c86802700140b481bb002e016402492d7232a02d401c807b002600ec0a092f923fa009433b829d00ca17cc04780630c6a4c4a01dc04925ae0d0401c8207011a4f0401e80be802701ec016808100721c9401280131132002c287839d1fa9009697c803a802f00140b481bb005a006c924807b002e00e4003800903d9005e057802d249202041518039004a005c0a083a700ba187200bc0391faa3e2c0ac8fbf05f2005a012c05f01ca009202ed3e71fe20be4388401b809200141a080a1021e04441668169037600e403d801b02824f9c97c8ffb0539006e00282a30072017400d820680bb012400283410142043c08882cd011202340d9830880b302d4039401f82de007a013c70b116d007e09a807b0072414a00ac65b00b9003e06280d51a8a003c37e804900ce49343458685083e120401483ab062e009c02c8015075e0e2400f407381120012010c7390041007601c801c80e300ac04e406f83960ab202ac02900a901ae01c8690803b103c00e4045810a0112018c02b00610186039855280bb019c9cc405982da0372029c32d02c900861408020809b01ec7a1404780f6034a019cc6d069a011c06f8032808f2f1424d8a2d067a05a41a68189113a505c08e8c350dba0bb41aa84b503760172019c07b093628b419e834900ae05bc060803306922f1419e803702320234034806b00da12d40528c3500721c9415b403f944a314ca1b8c4a807b00dc036942a807747f404d403380723bda018c0852449006e01c801303d2006c01d82f3006200e40f4801b006500ee01c81e90036004c028802500673aec924806e804b0a542d1401b85ee0132009c009074e18ba006cad5000a2b9a004c725001200e403d809b011a0bec0068899003a01040438069253e1c3c03f400d8e4a002401c807b01360074020801b010d002603d8039007600a43928025052602a4009803308aa110c02488a501ae003400494d08067004c01d80250e4a00e40548293006500ee01c8725004a02a4009888a804b004c392803907da01b408a925d011a443c17d805b113201442db832301f9004e3928039004a0bec17c807b0076004c1f6958900da021c92e927501ce1c6c00380f9069202ec0638b75035a03ec9bf4013807601ec01282f901161c9401c80a90526004c025859f114a00dc08b4013802600e403d8725052600ec045802505f600f40149195034a1c3c1c180010aa212bc01483b107661f841d780b308b900f601c82b50151004e01c807b0e4a02a401d802505f2004c8508f6f069200e404581e909e601640704013807201ec3928293015200ec045802505f200a400087a90aa244e427981e900721c9403d80a9004a0be40458029000200ec009865b08ba011c149855109e61ea489c82fb005200045a1803f02e9004e014803900f61c94149808b007600042a884f3004a0be405487a92272004c22a80528077022c03d8051004a0bcc17c87250072151c2a7854d0e36181403b8099007601c40718061007a004a071c54d0a9e151c2229529008e0faa030c54d0a9e))) (q (ReplayFast.packedGroup 4 0x3540b5809122063344342868b0022303c00380188017001403c80750006002a004c07900ea0024005cb7500a202f405385bd03ca124c026400980f201d40048051010231cc46d8a36801308c4015805106b6351406a803900f201d40b580090c82046c88082610d0a1a2c0678097001a002c0078c07286e2842007c0130e5e28b461a8565001d004e397856100260d2c029828d145d004ea1b8a1e80170144005807d00231cbc51a8c3d0ac6003e1a58052801b4bc4141400b80a231c2004c0750121000e002800100ea03140018009001e0242004c00500ea000406280031132035405b839900a2351408f808100f22dfc2be8b7d06ee0324401801516ed0006002807516860014005805100f6000401c8079001a004c0038009002200bc1358064802349d427f812927c10026004806d24e900261a48057001200e403c80751da6081c77b819109f20c8c0b780112a5622647658139057200fa009c16b008500361a4805700f6002401c8075003e006c006870b003a005c0098390803700e4004801b011a0fb4216806d00b6021c00388c4803f00e4004807b0036023402b806922ca49740e6801700b6001c126400b810200ac01c800500160e9c00f80710322034406580f3004e008a005c00500f201d450088990042226402888db18e6) (q (ReplayFast.packedGroup 1 0x351401c807b003e4a9477b816f18d9001e00480570692351403c807500a2003451a866100f6001c199801e801b01d403c80090102236ca1b823106b6) (ReplayFast.packedGroup 0 0xa0004001800b00ea001c00480570692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37479 : (runProg 6 (evenMask 217) (s37479,get4 s37479 0) p37479).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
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
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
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
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h103 h106 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37479 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7550,(R u1 Z3 1)⟩,⟨Z981,(R (R Z5104 u23 23) u32 32),Z981,Z981⟩,⟨Z1858,Z5596,Z1858,Z1858⟩,⟨(R u113 Z2558 113),Z6512,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z177,(R Z4135 u23 23),Z7780,Z177⟩,⟨Z1307,(R Z5222 u23 23),Z1307,Z1307⟩,⟨(R u103 Z2025 103),(R Z5742 u32 32),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2827 103),Z6674,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z465,(R Z4334 u22 22),Z465,Z465⟩,⟨(R u29 Z1471 29),(R Z5351 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2238,Z6018,Z2238,Z2238⟩,⟨Z3051,Z6863,Z3051,Z3051⟩⟩,⟨⟨(R u80 Z712 80),(R Z4564 u106 106),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1733,(R Z5464 u22 22),Z1733,Z1733⟩,⟨(R u45 Z2398 45),Z6218,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3341,Z7145,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7690,(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),Z5128,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5633 u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z244,Z4172,Z7810,Z244⟩,⟨Z1349,Z5248,Z1349,Z1349⟩,⟨(R u103 Z2061 103),(R Z5800 u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6737,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4388 u23 23),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1495 93),(R Z5376 u20 20),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2274 124),Z6070,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3094 124),Z6910,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4655 u106 106),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1788 u39 39),(R Z5508 u22 22),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6274,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3464,Z7258,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3843,Z7718,(R u65 Z65 65)⟩,⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z1953,Z5663,Z1953,Z1953⟩,⟨(R u124 Z2674 124),Z6584,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4228 u106 106),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1381,(R Z5293 u106 106),Z1381,Z1381⟩,⟨Z2156,Z5954,Z2156,Z2156⟩,⟨Z2964,Z6774,Z2964,Z2964⟩⟩,⟨⟨(R Z561 u76 76),Z4464,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1534 93),(R (R Z5419 u22 22) u23 23),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2319 109),Z6128,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 Z3195 128),Z7010,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z4732,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1822,(R Z5531 u23 23),Z1822,Z1822⟩,⟨(R u113 Z2509 113),Z6378,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3575,Z7346,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3879,Z7749,(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),(R Z5199 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1976,(R Z5708 u32 32),Z1976,Z1976⟩,⟨(R u56 Z2748 56),Z6624,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u8 Z360 8),(R Z4280 u20 20),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1412,(R (R Z5326 u20 20) u22 22),Z1412,Z1412⟩,⟨Z2212,Z5992,Z2212,Z2212⟩,⟨Z3012,Z6840,Z3012,Z3012⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4520 u32 32),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R Z5442 u22 22),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2337 45),Z6180,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 Z3300 128),Z7060,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z932,(R Z5082 u20 20),Z932,Z932⟩,⟨Z1838,(R Z5557 u23 23),Z1838,Z1838⟩,⟨(R u49 Z2526 49),Z6424,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3651,Z7383,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,Z7590,(R u65 Z19 65)⟩,⟨Z986,(R Z5110 u23 23),Z986,Z986⟩,⟨Z1862,(R (R Z5601 u32 32) u106 106),Z1862,Z1862⟩,⟨(R u49 Z2577 49),Z6520,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z190 u72 72),Z4144,Z7792,(R Z190 u72 72)⟩,⟨Z1327,(R (R Z5228 u23 23) u106 106),Z1327,Z1327⟩,⟨(R u103 Z2029 103),(R Z5754 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2831,Z6682,Z2831,Z2831⟩⟩,⟨⟨Z476,(R Z4349 u22 22),Z476,Z476⟩,⟨(R u29 Z1483 29),(R Z5358 u20 20),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R u124 Z3082 124),Z6867,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z724,Z4584,Z724,Z724⟩,⟨Z1750,(R Z5476 u22 22),Z1750,Z1750⟩,⟨(R u109 Z2412 109),Z6240,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3417,Z7177,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,Z7698,(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),Z5136,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),Z5641,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2615 113),Z6556,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z281,Z4188,Z7821,Z281⟩,⟨Z1355,Z5257,Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z5810,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u49 Z2907 49),Z6753,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4414 u23 23),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1499 93),(R (R Z5383 u20 20) u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2297 45),Z6078,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3098 124),Z6924,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4671 u106 106),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 Z1797 103),(R (R Z5514 u23 23) u106 106),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u80 Z2474 80),Z6286,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3489,Z7267,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7734,(R u65 Z69 65)⟩,⟨(R Z1142 u88 88),(R Z5177 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1963,Z5671,Z1963,Z1963⟩,⟨(R u49 Z2687 49),Z6594,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z340,Z4236,Z340,Z340⟩,⟨Z1388,Z5301,Z1388,Z1388⟩,⟨Z2160,Z5962,Z2160,Z2160⟩,⟨(R Z2970 u60 60),Z6801,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),Z4476,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1565 29),(R (R Z5425 u22 22) u23 23),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2323 109),Z6138,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3232 u64 64),Z7019,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z908 u22 22),Z5060,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1826,(R (R Z5536 u23 23) u32 32),Z1826,Z1826⟩,⟨(R u113 Z2513 113),Z6386,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3595,Z7355,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,Z7756,(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),(R Z5207 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u103 Z2008 103),(R Z5715 u32 32),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2777,Z6634,Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z4308 u20 20),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1440,(R (R Z5330 u20 20) u23 23),Z1440,Z1440⟩,⟨Z2222,Z5998,Z2222,Z2222⟩,⟨(R Z3021 u60 60),Z6846,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4531 u32 32),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5447 u22 22) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2358 109),Z6194,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z7084,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),(R Z5089 u22 22),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1846,(R (R Z5571 u23 23) u106 106),Z1846,Z1846⟩,⟨(R u49 Z2530 49),Z6432,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3665,Z7516,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z7606,(R u65 Z23 65)⟩,⟨Z1019,(R Z5116 u32 32),Z1019,Z1019⟩,⟨Z1866,(R Z5607 u32 32),Z1866,Z1866⟩,⟨(R u49 Z2587 49),Z6534,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z4151,Z7800,Z194⟩,⟨Z1335,(R Z5234 u23 23),Z1335,Z1335⟩,⟨(R u8 Z2045 8),(R Z5772 u106 106),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u56 Z2841 56),Z6713,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z502,(R Z4364 u22 22),Z502,Z502⟩,⟨(R u93 Z1487 93),(R (R Z5364 u20 20) u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2247,Z6046,Z2247,Z2247⟩,⟨(R u124 Z3086 124),Z6875,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4596 u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1760 u106 106),(R (R Z5489 u22 22) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6254,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3452,Z7219,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7706,(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5142 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1936,Z5652,Z1936,Z1936⟩,⟨Z2628,Z6570,Z2628,Z2628⟩⟩,⟨⟨Z291,Z4207,Z7833,Z291⟩,⟨Z1359,(R Z5262 u32 32),Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5842 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z6759,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z551,(R Z4427 u32 32),Z551,Z551⟩,⟨(R u29 Z1510 29),(R (R Z5398 u20 20) u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2306 45),Z6090,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6951,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4691,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 Z1808 103),(R Z5520 u23 23),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u80 Z2479 80),Z6360,(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7739,Z88⟩,⟨Z1146,Z5185,Z1146,Z1146⟩,⟨Z1967,(R Z5688 u106 106),Z1967,Z1967⟩,⟨(R u113 Z2713 113),Z6606,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u103 Z344 103),Z4252,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1402,(R (R (R Z5313 u20 20) u22 22) u23 23),Z1402,Z1402⟩,⟨Z2197,Z5974,Z2197,Z2197⟩,⟨Z2979,Z6830,Z2979,Z2979⟩⟩,⟨⟨(R u12 Z574 12),Z4493,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1581 93),(R Z5431 u22 22),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2328 109),Z6146,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3237,Z7042,Z3237,Z3237⟩⟩,⟨⟨Z923,(R (R Z5073 u20 20) u22 22),Z923,Z923⟩,⟨Z1830,(R (R Z5544 u23 23) u106 106),Z1830,Z1830⟩,⟨(R u113 Z2517 113),Z6408,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3632,Z7363,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3950,Z7769,(R u65 Z126 65)⟩,⟨(R u29 Z1261 29),(R (R Z5211 u22 22) u32 32),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2012 103),(R Z5723 u32 32),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R Z2781 u120 120),Z6648,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4316 u22 22) u23 23),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),(R (R Z5338 u20 20) u23 23),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2229,Z6003,Z2229,Z2229⟩,⟨(R u124 Z3031 124),Z6851,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z671,(R Z4536 u32 32),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5453 u22 22),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2365 109),Z6202,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3325,Z7088,Z3325,Z3325⟩⟩,⟨⟨Z967,(R Z5093 u22 22),Z967,Z967⟩,⟨Z1850,(R Z5579 u23 23),Z1850,Z1850⟩,⟨(R u113 Z2550 113),Z6494,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3675,Z7531,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3759,Z7616,(R u65 Z27 65)⟩,⟨Z1029,Z5122,Z1029,Z1029⟩,⟨Z1870,(R Z5618 u106 106),Z1870,Z1870⟩,⟨(R u49 Z2591 49),Z6541,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4164 u106 106),Z7805,(R u65 Z226 65)⟩,⟨Z1343,Z5242,Z1343,Z1343⟩,⟨(R u56 (R u8 Z2049 8) 56),Z5782,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6723,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4379 u23 23) u32 32),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1491 93),(R (R Z5371 u20 20) u32 32),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u12 Z2255 12),Z6060,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u128 (R u124 Z3090 124) 128),Z6893,(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z767,Z4616,Z767,Z767⟩,⟨Z1765,(R Z5497 u22 22),Z1765,Z1765⟩,⟨(R Z2456 u64 64),Z6264,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3458,Z7244,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7710,(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),Z5152,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1945,(R Z5657 u32 32),Z1945,Z1945⟩,⟨Z2664,Z6576,Z2664,Z2664⟩⟩,⟨⟨(R Z295 u72 72),Z4215,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨Z2146,Z5855,Z2146,Z2146⟩,⟨Z2946,Z6770,Z2946,Z2946⟩⟩,⟨⟨Z557,(R Z4444 u106 106),Z557,Z557⟩,⟨(R u93 Z1530 93),(R Z5410 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2315 109),Z6114,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6987,Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4704,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R (R Z5525 u23 23) u106 106),Z1818,Z1818⟩,⟨(R u49 Z2505 49),Z6368,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z7318,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,Z7744,(R u1 Z92 1)⟩,⟨Z1191,(R Z5195 u20 20),Z1191,Z1191⟩,⟨Z1972,Z5697,Z1972,Z1972⟩,⟨Z2731,Z6614,Z2731,Z2731⟩⟩,⟨⟨(R u8 Z354 8),(R Z4268 u20 20),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1408,(R (R Z5318 u20 20) u22 22),Z1408,Z1408⟩,⟨Z2206,Z5986,Z2206,Z2206⟩,⟨Z2990,Z6834,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z581 12),Z4511,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨(R u93 Z1592 93),(R (R Z5436 u22 22) u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2332 45),Z6154,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 Z3293 128),Z7054,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z927,(R (R Z5077 u20 20) u32 32),Z927,Z927⟩,⟨Z1834,(R Z5550 u23 23),Z1834,Z1834⟩,⟨Z2522,Z6416,Z2522,Z2522⟩,⟨Z3642,Z7372,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4128 u20 20),Z7774,(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R Z5216 u22 22),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2019 103),(R (R Z5736 u32 32) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2786 u120 120),Z6660,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4328 u22 22) u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1454 124),(R Z5342 u20 20),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2233,Z6010,Z2233,Z2233⟩,⟨(R u124 Z3035 124),Z6857,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4551 u32 32),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1712,(R (R Z5458 u22 22) u32 32),Z1712,Z1712⟩,⟨(R u45 Z2385 45),Z6210,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3331,Z7120,Z3331,Z3331⟩⟩,⟨⟨Z971,(R Z5100 u22 22),Z971,Z971⟩,⟨Z1854,Z5588,Z1854,Z1854⟩,⟨(R u113 Z2554 113),Z6502,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3707,Z7541,Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3718,Z7559,(R u1 Z8 1)⟩,⟨Z983,(R Z5106 u23 23),Z983,Z983⟩,⟨Z1859,Z5597,Z1859,Z1859⟩,⟨Z2574,Z6514,Z2574,Z2574⟩⟩,⟨⟨Z183,(R Z4136 u23 23),Z7782,Z183⟩,⟨Z1321,(R Z5223 u23 23),Z1321,Z1321⟩,⟨(R u103 Z2026 103),(R Z5745 u32 32),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2828,Z6676,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),(R Z4336 u22 22),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1473 29),(R (R Z5352 u20 20) u32 32),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2239,Z6020,Z2239,Z2239⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6864,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R u80 Z713 80),Z4567,(R u80 Z713 80),(R u80 Z713 80)⟩,⟨Z1735,(R (R Z5466 u22 22) u106 106),Z1735,Z1735⟩,⟨(R u109 Z2409 109),Z6222,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7692,(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),Z5129,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),(R Z5636 u106 106),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2612 113),Z6550,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z247,Z4184,Z7818,Z247⟩,⟨Z1350,Z5249,Z1350,Z1350⟩,⟨Z2067,Z5805,Z2067,Z2067⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6740,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4396 u23 23) u106 106),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1496 93),(R Z5377 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2276 124),Z6072,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u128 (R u124 Z3095 124) 128),Z6912,(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨(R u80 Z819 80),(R Z4656 u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1789,(R (R Z5510 u23 23) u32 32),Z1789,Z1789⟩,⟨(R (R Z2461 u16 16) u64 64),Z6276,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3465,Z7263,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3847,Z7719,(R u65 Z66 65)⟩,⟨Z1131,Z5164,Z1131,Z1131⟩,⟨Z1956,Z5666,Z1956,Z1956⟩,⟨(R Z2677 u120 120),Z6586,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1383,(R Z5296 u106 106),Z1383,Z1383⟩,⟨Z2157,Z5956,Z2157,Z2157⟩,⟨Z2965,Z6777,Z2965,Z2965⟩⟩,⟨⟨(R Z562 u76 76),Z4467,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1535 93),(R (R (R Z5420 u22 22) u23 23) u32 32),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2320 109),Z6130,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3196 128),Z7011,(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R Z5057 u20 20),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1823,(R (R Z5532 u23 23) u32 32),Z1823,Z1823⟩,⟨(R u113 Z2510 113),Z6380,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3578,Z7348,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3880,Z7751,(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),(R Z5202 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u103 Z2004 103),(R (R Z5710 u32 32) u106 106),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2768,Z6630,Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R (R Z4288 u20 20) u106 106),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1413,(R (R Z5327 u20 20) u23 23),Z1413,Z1413⟩,⟨Z2217,Z5993,Z2217,Z2217⟩,⟨Z3016,Z6841,Z3016,Z3016⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R (R Z4526 u32 32) u106 106),(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5443 u22 22) u32 32),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2338 45),Z6182,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z7061,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z933,(R Z5086 u20 20),Z933,Z933⟩,⟨Z1840,(R Z5558 u23 23),Z1840,Z1840⟩,⟨(R u49 Z2527 49),Z6426,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3654,Z7390,Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,Z7597,(R u65 Z20 65)⟩,⟨Z988,(R Z5113 u23 23),Z988,Z988⟩,⟨Z1863,(R Z5602 u32 32),Z1863,Z1863⟩,⟨(R u49 Z2578 49),Z6524,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4146 u32 32),Z7797,(R Z191 u76 76)⟩,⟨Z1328,(R Z5229 u23 23),Z1328,Z1328⟩,⟨Z2030,Z5756,Z2030,Z2030⟩,⟨(R u103 Z2832 103),Z6684,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z478,(R Z4350 u22 22),Z478,Z478⟩,⟨(R u93 Z1484 93),(R Z5361 u20 20),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z6034,Z2243,Z2243⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6869,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z746 u16 16),Z4587,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1751,(R Z5479 u22 22),Z1751,Z1751⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6242,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3427,Z7180,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,Z7700,(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R Z5138 u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,Z5642,Z1924,Z1924⟩,⟨(R u113 Z2616 113),Z6558,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z282,(R Z4196 u22 22),Z7823,Z282⟩,⟨Z1356,(R Z5258 u32 32),Z1356,Z1356⟩,⟨(R u45 Z2089 45),Z5816,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2921 113),Z6756,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z531,(R Z4416 u23 23),Z531,Z531⟩,⟨Z1500,(R Z5388 u20 20),Z1500,Z1500⟩,⟨(R u45 Z2298 45),Z6080,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3102 124),Z6925,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4672 u106 106),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u103 Z1798 103),(R Z5515 u23 23),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u80 Z2476 80),Z6288,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3493,Z7270,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,Z7735,(R u65 Z70 65)⟩,⟨(R Z1143 u88 88),Z5178,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,(R Z5673 u106 106),Z1964,Z1964⟩,⟨(R u49 Z2693 49),Z6596,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u103 Z341 103),Z4247,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨Z2161,Z5964,Z2161,Z2161⟩,⟨Z2971,Z6810,Z2971,Z2971⟩⟩,⟨⟨(R u12 Z568 12),(R Z4487 u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u29 Z1566 29),(R (R Z5426 u22 22) u23 23),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2324 109),Z6140,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3233 u64 64),Z7023,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z920,Z5064,Z920,Z920⟩,⟨Z1827,(R (R Z5537 u23 23) u32 32),Z1827,Z1827⟩,⟨(R u113 Z2514 113),Z6388,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3596,Z7356,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7757,(R u65 Z117 65)⟩,⟨Z1200,(R (R Z5208 u22 22) u23 23),Z1200,Z1200⟩,⟨(R u103 Z2009 103),(R Z5716 u32 32),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2778,Z6636,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R Z4312 u20 20),(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1441,(R (R Z5331 u20 20) u23 23),Z1441,Z1441⟩,⟨Z2223,Z6000,Z2223,Z2223⟩,⟨(R Z3023 u60 60),Z6848,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4532 u32 32),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5448 u22 22),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2359 109),Z6196,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z7085,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),(R Z5090 u22 22),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1847,(R Z5572 u23 23),Z1847,Z1847⟩,⟨(R u49 Z2531 49),Z6436,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3668,Z7522,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3741,Z7607,(R u65 Z24 65)⟩,⟨Z1023,Z5118,Z1023,Z1023⟩,⟨Z1867,Z5611,Z1867,Z1867⟩,⟨(R u49 Z2588 49),Z6536,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z4152,Z7801,(R u1 Z195 1)⟩,⟨Z1336,Z5235,Z1336,Z1336⟩,⟨(R u56 (R u8 Z2046 8) 56),(R Z5773 u106 106),(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨(R u56 Z2843 56),Z6714,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4368 u22 22),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1488 93),(R (R (R Z5366 u20 20) u32 32) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u12 Z2249 12),Z6050,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3087 124),Z6876,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z756 80),Z4600,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1761,(R (R Z5492 u22 22) u106 106),Z1761,Z1761⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6256,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3454,Z7240,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,Z7707,(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5143 u32 32),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1937,(R Z5653 u32 32),Z1937,Z1937⟩,⟨(R (R Z2652 u20 20) u60 60),Z6572,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z292,Z4208,Z7835,Z292⟩,⟨Z1360,(R Z5263 u32 32),Z1360,Z1360⟩,⟨(R u109 Z2128 109),(R Z5845 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2934 113),Z6760,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z554,(R Z4428 u32 32),Z554,Z554⟩,⟨(R u93 Z1527 93),(R (R Z5401 u20 20) u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6953,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4692,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 Z1809 103),(R (R Z5521 u23 23) u32 32),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u128 (R u80 Z2480 80) 128),Z6362,(R u128 (R u80 Z2480 80) 128),(R u128 (R u80 Z2480 80) 128)⟩,⟨Z3500,Z7285,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7741,(R u1 Z89 1)⟩,⟨(R Z1147 u88 88),Z5186,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,(R Z5691 u106 106),Z1968,Z1968⟩,⟨(R u113 Z2714 113),Z6608,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4254 u20 20) u22 22),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1403,(R (R Z5314 u20 20) u22 22),Z1403,Z1403⟩,⟨Z2198,Z5976,Z2198,Z2198⟩,⟨(R u124 Z2983 124),Z6831,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z575 12),Z4496,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨(R u93 Z1582 93),(R (R Z5432 u22 22) u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2329,Z6148,Z2329,Z2329⟩,⟨(R u128 Z3242 128),Z7045,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z924,(R (R Z5074 u20 20) u23 23),Z924,Z924⟩,⟨Z1831,(R Z5545 u23 23),Z1831,Z1831⟩,⟨(R u113 Z2518 113),Z6410,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3633,Z7368,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,Z7770,(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z5212 u22 22),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2013 103),(R Z5724 u32 32),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2782 u120 120),Z6654,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4320 u22 22),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u124 Z1448 124),(R (R Z5339 u20 20) u23 23),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2230,Z6004,Z2230,Z2230⟩,⟨(R u124 Z3032 124),Z6853,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4546 u32 32),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5454 u22 22) u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2381 u106 106),Z6204,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3326,Z7089,Z3326,Z3326⟩⟩,⟨⟨Z968,(R (R Z5095 u22 22) u106 106),Z968,Z968⟩,⟨Z1851,(R Z5580 u23 23),Z1851,Z1851⟩,⟨(R u113 Z2551 113),Z6496,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3677,Z7532,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3760,Z7625,(R u65 Z28 65)⟩,⟨Z1030,Z5125,Z1030,Z1030⟩,⟨Z1871,Z5620,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6542,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4167,Z7806,(R u65 Z227 65)⟩,⟨Z1345,Z5245,Z1345,Z1345⟩,⟨(R u56 (R u8 Z2050 8) 56),Z5788,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6724,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4380 u23 23) u32 32),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1492 93),(R (R Z5372 u20 20) u32 32),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2257 12),Z6062,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6894,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z776,Z4620,Z776,Z776⟩,⟨Z1773,(R Z5498 u22 22),Z1773,Z1773⟩,⟨(R Z2457 u16 16),Z6268,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,Z7249,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7713,(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),Z5156,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1946,(R Z5658 u32 32),Z1946,Z1946⟩,⟨(R u124 Z2668 124),Z6578,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z296 u72 72),Z4216,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1370,Z5279,Z1370,Z1370⟩,⟨Z2150,Z5856,Z2150,Z2150⟩,⟨Z2952,Z6771,Z2952,Z2952⟩⟩,⟨⟨Z558,Z4451,Z558,Z558⟩,⟨(R u93 Z1531 93),(R Z5411 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2316 109),Z6116,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3179 u64 64),Z6993,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4707,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R Z5526 u23 23),Z1819,Z1819⟩,⟨(R u113 Z2506 113),Z6370,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3525,Z7324,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,Z7745,(R u1 Z99 1)⟩,⟨Z1192,(R Z5196 u20 20),Z1192,Z1192⟩,⟨Z1973,Z5700,Z1973,Z1973⟩,⟨Z2734,Z6616,Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R (R Z4272 u20 20) u32 32),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1409,(R (R Z5321 u20 20) u22 22),Z1409,Z1409⟩,⟨Z2209,Z5988,Z2209,Z2209⟩,⟨(R Z2997 u106 106),Z6835,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4515 u32 32),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨(R u93 Z1593 93),(R Z5437 u22 22),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2333 45),Z6156,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3294 128),Z7057,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z928,(R Z5078 u20 20),Z928,Z928⟩,⟨Z1835,(R (R Z5552 u23 23) u106 106),Z1835,Z1835⟩,⟨(R u49 Z2523 49),Z6418,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3644,Z7375,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z139,(R Z4130 u22 22),Z7776,Z139⟩,⟨(R u93 Z1293 93),(R Z5217 u22 22),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2021 103),(R (R Z5737 u32 32) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2787,Z6664,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z452 65),(R Z4330 u22 22),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 Z1457 124),(R Z5343 u20 20),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2235,Z6012,Z2235,Z2235⟩,⟨Z3037,Z6858,Z3037,Z3037⟩⟩,⟨⟨(R u80 Z708 80),(R Z4552 u32 32),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1723,(R (R Z5459 u22 22) u32 32),Z1723,Z1723⟩,⟨(R u45 Z2386 45),Z6212,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3333,Z7121,Z3333,Z3333⟩⟩,⟨⟨Z972,(R Z5101 u22 22),Z972,Z972⟩,⟨Z1855,(R Z5591 u106 106),Z1855,Z1855⟩,⟨(R u113 Z2555 113),Z6504,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3708,Z7542,Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3719,Z7580,(R u1 Z11 1)⟩,⟨Z984,(R (R Z5108 u23 23) u106 106),Z984,Z984⟩,⟨Z1860,(R Z5598 u32 32),Z1860,Z1860⟩,⟨Z2575,Z6516,Z2575,Z2575⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4139,Z7785,(R (R Z188 u72 72) u76 76)⟩,⟨Z1322,(R (R Z5224 u23 23) u32 32),Z1322,Z1322⟩,⟨(R u103 Z2027 103),(R Z5746 u32 32),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z6678,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4344 u22 22) u106 106),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1475 29),(R Z5353 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2240,Z6022,Z2240,Z2240⟩,⟨(R u124 Z3080 124),Z6865,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z715,Z4568,Z715,Z715⟩,⟨Z1736,(R Z5468 u22 22),Z1736,Z1736⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6224,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3395,Z7156,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3765,Z7695,Z35⟩,⟨(R Z1038 u88 88),(R Z5131 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5637 u106 106),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2613 113),Z6552,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z4186,Z7819,Z256⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨(R (R Z2082 u72 72) u120 120),Z5806,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6741,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4400 u23 23),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1497 93),(R Z5380 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2285 124),Z6074,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6915,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4667 u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R Z1791 u39 39),(R Z5511 u23 23),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u80 Z2470 80),Z6280,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3467,Z7265,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3848,Z7725,(R u65 Z67 65)⟩,⟨Z1139,(R Z5173 u106 106),Z1139,Z1139⟩,⟨Z1957,Z5667,Z1957,Z1957⟩,⟨Z2681,Z6588,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z302 8),Z4232,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1384,(R Z5297 u106 106),Z1384,Z1384⟩,⟨Z2158,Z5958,Z2158,Z2158⟩,⟨(R Z2967 u60 60),Z6798,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4471 u32 32),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z5422 u22 22) u23 23),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2321 109),Z6134,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7012,Z3209,Z3209⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R Z5058 u22 22),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1824,(R (R Z5533 u23 23) u32 32),Z1824,Z1824⟩,⟨(R u113 Z2511 113),Z6382,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3585,Z7351,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,Z7752,(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),(R Z5203 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u103 Z2006 103),(R Z5711 u32 32),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2769,Z6632,Z2769,Z2769⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4292 u20 20),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u12 Z1416 12),(R (R Z5328 u20 20) u23 23),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2219,Z5994,Z2219,Z2219⟩,⟨Z3017,Z6842,Z3017,Z3017⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4527 u32 32) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5444 u22 22),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2339 45),Z6184,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z7066,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z934,(R Z5087 u20 20),Z934,Z934⟩,⟨Z1843,(R (R Z5567 u23 23) u106 106),Z1843,Z1843⟩,⟨(R u49 Z2528 49),Z6428,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3656,Z7493,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,Z7598,(R u65 Z21 65)⟩,⟨Z1017,(R Z5114 u23 23),Z1017,Z1017⟩,⟨Z1864,(R Z5603 u32 32),Z1864,Z1864⟩,⟨(R u49 Z2579 49),Z6528,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4147 u32 32),Z7798,(R (R Z192 u72 72) u76 76)⟩,⟨Z1330,(R Z5230 u23 23),Z1330,Z1330⟩,⟨(R u8 Z2043 8),(R Z5768 u106 106),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u103 Z2833 103),Z6692,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z484,(R Z4351 u22 22),Z484,Z484⟩,⟨(R u93 Z1485 93),(R Z5362 u20 20),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,Z6036,Z2244,Z2244⟩,⟨(R u128 (R u124 Z3084 124) 128),Z6871,(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4588,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1754,(R Z5480 u22 22),Z1754,Z1754⟩,⟨(R u109 Z2420 109),Z6244,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3434,Z7181,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7703,(R u1 Z39 1)⟩,⟨Z1042,(R Z5139 u32 32),Z1042,Z1042⟩,⟨Z1931,Z5645,Z1931,Z1931⟩,⟨(R u113 Z2617 113),Z6560,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z283,(R Z4200 u23 23),Z7825,Z283⟩,⟨Z1357,(R Z5259 u32 32),Z1357,Z1357⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2927 113),Z6757,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z538,(R Z4420 u23 23),Z538,Z538⟩,⟨(R u29 Z1506 29),(R Z5389 u20 20),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2302 45),Z6082,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6927,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4676,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1799,(R Z5516 u23 23),Z1799,Z1799⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6350,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3495,Z7273,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3856,Z7736,(R u65 Z71 65)⟩,⟨(R Z1144 u88 88),Z5181,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1965,Z5678,Z1965,Z1965⟩,⟨(R u49 Z2694 49),Z6602,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u103 Z342 103),Z4248,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨Z2162,Z5966,Z2162,Z2162⟩,⟨(R u124 Z2973 124),Z6811,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4488 u106 106),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1569 29),(R (R Z5429 u22 22) u23 23),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2325 109),Z6142,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3234 u64 64),Z7029,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z921,(R Z5066 u106 106),Z921,Z921⟩,⟨Z1828,(R (R Z5540 u23 23) u32 32),Z1828,Z1828⟩,⟨(R u113 Z2515 113),Z6392,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3613,Z7360,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3938,Z7761,(R u65 Z118 65)⟩,⟨Z1254,(R Z5209 u22 22),Z1254,Z1254⟩,⟨(R u103 Z2010 103),(R (R Z5718 u32 32) u106 106),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2779,Z6640,Z2779,Z2779⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4313 u22 22) u23 23),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u124 Z1443 124),(R (R (R Z5333 u20 20) u23 23) u106 106),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2224,Z6001,Z2224,Z2224⟩,⟨(R u124 Z3028 124),Z6849,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4534 u32 32),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5449 u22 22),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2363 109),Z6198,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7086,Z3317,Z3317⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R (R Z5091 u22 22) u32 32),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1848,(R Z5575 u23 23),Z1848,Z1848⟩,⟨(R u49 Z2532 49),Z6440,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3671,Z7523,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,Z7609,(R u65 Z25 65)⟩,⟨Z1024,(R Z5120 u106 106),Z1024,Z1024⟩,⟨Z1868,Z5612,Z1868,Z1868⟩,⟨(R u49 Z2589 49),Z6538,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4156,Z7803,(R u1 Z201 1)⟩,⟨Z1341,Z5238,Z1341,Z1341⟩,⟨(R u56 Z2047 56),Z5774,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6715,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4372 u23 23),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1489 93),(R (R Z5367 u20 20) u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u12 Z2251 12),Z6052,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u124 Z3088 124),Z6887,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u80 Z757 80),Z4602,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1762 u106 106),(R (R Z5493 u22 22) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 Z2424 109),Z6260,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3455,Z7241,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7708,(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5146 u32 32),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1940,(R Z5654 u32 32),Z1940,Z1940⟩,⟨(R u124 Z2662 124),Z6573,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z293,(R Z4211 u32 32),Z7844,Z293⟩,⟨Z1364,(R Z5266 u32 32),Z1364,Z1364⟩,⟨(R Z2133 u106 106),(R Z5846 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2939 113),Z6762,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z555,Z4436,Z555,Z555⟩,⟨(R u93 Z1528 93),(R Z5406 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6984,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4702,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1811,(R Z5522 u23 23),Z1811,Z1811⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6364,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3503,Z7312,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,Z7742,(R u1 Z90 1)⟩,⟨Z1186,Z5192,Z1186,Z1186⟩,⟨Z1969,(R Z5692 u106 106),Z1969,Z1969⟩,⟨(R u113 Z2719 113),Z6610,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4256 u20 20) u22 22),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1406,(R (R (R Z5316 u20 20) u22 22) u32 32),Z1406,Z1406⟩,⟨Z2199,Z5978,Z2199,Z2199⟩,⟨(R u124 Z2985 124),Z6832,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z579 12),Z4507,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1590 93),(R Z5433 u22 22),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2330 45),Z6150,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3263,Z7046,Z3263,Z3263⟩⟩,⟨⟨Z925,(R Z5075 u20 20),Z925,Z925⟩,⟨Z1832,(R Z5546 u23 23),Z1832,Z1832⟩,⟨(R u113 Z2520 113),Z6412,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,Z7370,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4123,Z7771,(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R Z5213 u22 22),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2015 103),(R (R Z5732 u32 32) u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2783 u120 120),Z6656,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4326 u22 22) u32 32),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1450,(R Z5340 u20 20),Z1450,Z1450⟩,⟨Z2231,Z6006,Z2231,Z2231⟩,⟨(R u124 Z3033 124),Z6854,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4547 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5455 u22 22) u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2382,Z6206,Z2382,Z2382⟩,⟨Z3327,Z7091,Z3327,Z3327⟩⟩,⟨⟨Z969,(R Z5096 u22 22),Z969,Z969⟩,⟨Z1852,(R Z5586 u23 23),Z1852,Z1852⟩,⟨(R u113 Z2552 113),Z6498,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3699,Z7539,Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3761,Z7688,(R u65 Z29 65)⟩,⟨Z1031,Z5126,Z1031,Z1031⟩,⟨(R Z1894 u39 39),Z5623,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u113 Z2603 113),Z6544,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4168,Z7808,(R u65 Z232 65)⟩,⟨Z1347,Z5246,Z1347,Z1347⟩,⟨(R u103 Z2057 103),(R Z5796 u106 106),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u56 Z2852 56),Z6731,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4382 u23 23),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1493 93),(R Z5373 u20 20),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u12 Z2260 12),Z6066,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u124 Z3092 124),Z6901,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4651 u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1774,(R Z5501 u22 22),Z1774,Z1774⟩,⟨(R (R Z2458 u16 16) u64 64),Z6270,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,Z7250,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7714,(R u65 Z63 65)⟩,⟨Z1091,(R Z5158 u106 106),Z1091,Z1091⟩,⟨Z1948,(R Z5661 u32 32),Z1948,Z1948⟩,⟨(R u124 Z2669 124),Z6580,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z297 u72 72),Z4220,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1378,Z5283,Z1378,Z1378⟩,⟨Z2151,Z5862,Z2151,Z2151⟩,⟨Z2953,Z6772,Z2953,Z2953⟩⟩,⟨⟨(R Z559 u76 76),Z4452,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5417 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2317 109),Z6118,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3181 u64 64),Z6994,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4708,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R Z5527 u23 23),Z1820,Z1820⟩,⟨(R u113 Z2507 113),Z6372,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3566,Z7344,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,Z7746,(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5197 u20 20) u32 32),Z1193,Z1193⟩,⟨Z1974,Z5701,Z1974,Z1974⟩,⟨(R u56 Z2736 56),Z6620,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R u8 Z357 8),(R Z4276 u20 20),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1410,(R (R Z5322 u20 20) u22 22),Z1410,Z1410⟩,⟨Z2210,Z5989,Z2210,Z2210⟩,⟨Z2999,Z6837,Z2999,Z2999⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4516 u32 32),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1594 93),(R Z5438 u22 22),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2335 45),Z6164,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z7058,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z929,(R Z5079 u20 20),Z929,Z929⟩,⟨Z1836,(R Z5553 u23 23),Z1836,Z1836⟩,⟨(R u49 Z2524 49),Z6420,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3647,Z7377,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,(R Z4132 u22 22),Z7777,Z141⟩,⟨(R u93 Z1299 93),(R Z5220 u22 22),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2022 103),(R Z5738 u32 32),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u56 Z2789 56),Z6666,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z455,(R Z4332 u22 22),Z455,Z455⟩,⟨(R Z1460 u76 76),(R Z5347 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2236,Z6014,Z2236,Z2236⟩,⟨Z3042,Z6860,Z3042,Z3042⟩⟩,⟨⟨(R u80 Z710 80),Z4556,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1726,(R (R Z5462 u22 22) u32 32),Z1726,Z1726⟩,⟨(R u45 Z2394 45),Z6214,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3335,Z7138,Z3335,Z3335⟩⟩,⟨⟨Z979,(R Z5102 u23 23),Z979,Z979⟩,⟨Z1856,Z5592,Z1856,Z1856⟩,⟨(R u113 Z2556 113),Z6506,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3710,Z7543,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3721,Z7589,(R u1 Z18 1)⟩,⟨Z985,(R Z5109 u23 23),Z985,Z985⟩,⟨Z1861,(R Z5599 u32 32),Z1861,Z1861⟩,⟨(R u49 Z2576 49),Z6518,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4143,Z7789,(R (R Z189 u72 72) u76 76)⟩,⟨Z1323,(R Z5226 u23 23),Z1323,Z1323⟩,⟨(R u103 Z2028 103),(R Z5752 u32 32),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2830 103),Z6680,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4348 u22 22),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1476 29),(R (R Z5356 u20 20) u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2241,Z6024,Z2241,Z2241⟩,⟨(R u124 Z3081 124),Z6866,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z722,Z4572,Z722,Z722⟩,⟨Z1737,(R (R Z5474 u22 22) u106 106),Z1737,Z1737⟩,⟨(R u109 Z2411 109),Z6228,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3399,Z7165,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,Z7697,(R u1 Z36 1)⟩,⟨Z1039,Z5133,Z1039,Z1039⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5638,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2614 113),Z6554,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u8 Z262 8),Z4187,Z7820,(R u8 Z262 8)⟩,⟨Z1354,Z5256,Z1354,Z1354⟩,⟨Z2083,Z5809,Z2083,Z2083⟩,⟨(R u49 Z2895 49),Z6748,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4404 u23 23),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1498 93),(R Z5381 u20 20),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6076,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u128 (R u124 Z3097 124) 128),Z6921,(R u128 (R u124 Z3097 124) 128),(R u128 (R u124 Z3097 124) 128)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4668 u106 106),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u103 Z1796 103),(R Z5512 u23 23),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6284,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3488,Z7266,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,Z7733,(R u65 Z68 65)⟩,⟨Z1140,(R Z5176 u106 106),Z1140,Z1140⟩,⟨Z1962,Z5670,Z1962,Z1962⟩,⟨(R u49 Z2682 49),Z6592,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z326 u23 23) u39 39),Z4235,(R (R Z326 u23 23) u39 39),(R (R Z326 u23 23) u39 39)⟩,⟨Z1385,Z5298,Z1385,Z1385⟩,⟨Z2159,Z5960,Z2159,Z2159⟩,⟨(R Z2968 u60 60),Z6799,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z564,(R Z4472 u32 32),Z564,Z564⟩,⟨Z1553,(R (R (R Z5424 u22 22) u23 23) u106 106),Z1553,Z1553⟩,⟨(R u109 Z2322 109),Z6136,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3211,Z7017,Z3211,Z3211⟩⟩,⟨⟨(R Z907 u20 20),(R Z5059 u23 23),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1825,(R (R (R Z5535 u23 23) u32 32) u106 106),Z1825,Z1825⟩,⟨(R u113 Z2512 113),Z6384,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3589,Z7354,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3882,Z7754,(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R Z5206 u20 20),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u103 Z2007 103),(R Z5712 u32 32),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2770,Z6633,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z366 8),(R Z4296 u20 20),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z5329 u20 20) u23 23) u32 32),(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨Z2220,Z5996,Z2220,Z2220⟩,⟨Z3018,Z6843,Z3018,Z3018⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4528 u32 32) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1659,(R Z5445 u22 22),Z1659,Z1659⟩,⟨(R u109 Z2357 109),Z6192,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u128 Z3306 128),Z7082,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨Z936,(R (R Z5088 u22 22) u23 23),Z936,Z936⟩,⟨Z1845,(R (R Z5570 u23 23) u106 106),Z1845,Z1845⟩,⟨(R u49 Z2529 49),Z6430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3663,Z7514,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z7605,(R u65 Z22 65)⟩,⟨Z1018,Z5115,Z1018,Z1018⟩,⟨Z1865,(R Z5606 u32 32),Z1865,Z1865⟩,⟨(R u49 Z2586 49),Z6533,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4148 u32 32),Z7799,(R (R Z193 u72 72) u76 76)⟩,⟨Z1332,(R Z5233 u23 23),Z1332,Z1332⟩,⟨(R u56 Z2044 56),(R Z5769 u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2835 u120 120),Z6704,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z491,(R Z4352 u22 22),Z491,Z491⟩,⟨(R u93 Z1486 93),(R (R Z5363 u20 20) u32 32),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u12 Z2246 12),Z6038,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6872,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4593 u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1759 u106 106),(R (R Z5488 u22 22) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2421 109),Z6252,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3451,Z7207,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7705,(R u1 Z40 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5141 u32 32) u106 106),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1934,Z5646,Z1934,Z1934⟩,⟨Z2626,Z6564,Z2626,Z2626⟩⟩,⟨⟨Z290,Z4203,Z7828,Z290⟩,⟨Z1358,(R (R Z5261 u32 32) u106 106),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5841 u106 106),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z6758,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z550,(R Z4426 u32 32),Z550,Z550⟩,⟨(R u29 Z1507 29),(R (R Z5397 u20 20) u106 106),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2303 45),Z6086,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6950,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4688,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R Z5519 u23 23),Z1800,Z1800⟩,⟨(R u128 Z2478 128),Z6352,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3496,Z7274,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z87,Z3857,Z7738,Z87⟩,⟨(R Z1145 u88 88),Z5182,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,Z5679,Z1966,Z1966⟩,⟨(R u113 Z2708 113),Z6604,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,Z4251,Z343,Z343⟩,⟨Z1400,Z5312,Z1400,Z1400⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨(R u124 Z2976 124),Z6829,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z573 12),Z4492,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1580 93),(R (R Z5430 u22 22) u23 23),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2326 109),Z6144,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3235 u64 64),Z7039,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z922,Z5071,Z922,Z922⟩,⟨Z1829,(R (R Z5541 u23 23) u32 32),Z1829,Z1829⟩,⟨(R u113 Z2516 113),Z6396,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3620,Z7362,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3946 u106 106),Z7764,(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R Z5210 u22 22),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2011 103),(R Z5719 u32 32),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2780,Z6644,Z2780,Z2780⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4314 u22 22) u23 23),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1444,(R (R Z5335 u20 20) u23 23),Z1444,Z1444⟩,⟨Z2225,Z6002,Z2225,Z2225⟩,⟨(R u124 Z3029 124),Z6850,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4535 u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5452 u22 22),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2364 109),Z6200,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3318,Z7087,Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),(R Z5092 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1849,(R Z5576 u23 23),Z1849,Z1849⟩,⟨(R u113 Z2549 113),Z6444,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,Z7524,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3758,Z7610,(R u65 Z26 65)⟩,⟨Z1025,Z5121,Z1025,Z1025⟩,⟨Z1869,Z5616,Z1869,Z1869⟩,⟨(R u49 Z2590 49),Z6540,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4163 u106 106),Z7804,(R u65 Z221 65)⟩,⟨Z1342,Z5241,Z1342,Z1342⟩,⟨(R u8 Z2048 8),Z5781,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u56 Z2846 56),Z6720,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4378 u23 23) u32 32),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1490 93),(R (R Z5368 u20 20) u32 32),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2253,Z6058,Z2253,Z2253⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6890,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4604,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1763 u106 106),(R Z5494 u22 22),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩,⟨Z3456,Z7243,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7709,(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5147 u32 32),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1943,(R (R Z5656 u32 32) u106 106),Z1943,Z1943⟩,⟨(R u124 Z2663 124),Z6574,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4212 u32 32),Z7846,(R Z294 u72 72)⟩,⟨Z1368,(R Z5267 u32 32),Z1368,Z1368⟩,⟨Z2144,(R Z5852 u106 106),Z2144,Z2144⟩,⟨Z2942,Z6768,Z2942,Z2942⟩⟩,⟨⟨Z556,(R Z4443 u106 106),Z556,Z556⟩,⟨(R u93 Z1529 93),(R Z5407 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2314 109),Z6108,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6985,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4703,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1815,(R Z5523 u23 23),Z1815,Z1815⟩,⟨(R u49 Z2492 49),Z6366,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3505,Z7314,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7743,(R u1 Z91 1)⟩,⟨Z1187,(R (R Z5193 u20 20) u22 22),Z1187,Z1187⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨(R u113 Z2720 113),Z6612,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4258 u20 20) u23 23),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1407,(R (R Z5317 u20 20) u22 22),Z1407,Z1407⟩,⟨Z2203,Z5980,Z2203,Z2203⟩,⟨(R u124 Z2987 124),Z6833,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z580 12),Z4508,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1591 93),(R Z5434 u22 22),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2331 45),Z6152,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7051,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z926,(R Z5076 u20 20),Z926,Z926⟩,⟨Z1833,(R Z5549 u23 23),Z1833,Z1833⟩,⟨(R u113 Z2521 113),Z6414,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3641,Z7371,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4124,Z7773,(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R (R Z5215 u22 22) u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2016 103),(R (R Z5733 u32 32) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2784 u120 120),Z6658,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4327 u22 22) u32 32),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 Z1452 124),(R (R Z5341 u20 20) u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2232,Z6008,Z2232,Z2232⟩,⟨(R u124 Z3034 124),Z6856,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4548 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5457 u22 22) u32 32) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2383 45),Z6208,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3328,Z7093,Z3328,Z3328⟩⟩,⟨⟨Z970,(R Z5097 u22 22),Z970,Z970⟩,⟨Z1853,(R Z5587 u32 32),Z1853,Z1853⟩,⟨(R u113 Z2553 113),Z6500,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3703,Z7540,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3762,Z7689,(R u65 Z30 65)⟩,⟨Z1035,(R Z5127 u32 32),Z1035,Z1035⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5624,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2604 113),Z6546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4171,Z7809,(R u65 Z233 65)⟩,⟨Z1348,(R Z5247 u32 32),Z1348,Z1348⟩,⟨(R u103 Z2058 103),(R Z5797 u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6732,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z512,(R Z4384 u23 23),Z512,Z512⟩,⟨(R u93 Z1494 93),(R (R Z5375 u20 20) u106 106),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,Z6068,Z2273,Z2273⟩,⟨(R u124 Z3093 124),Z6909,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4652 u106 106),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1786 u39 39),(R Z5502 u22 22),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6272,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,Z7255,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,Z7716,(R u65 Z64 65)⟩,⟨Z1127,Z5159,Z1127,Z1127⟩,⟨Z1951,(R Z5662 u32 32),Z1951,Z1951⟩,⟨Z2670,Z6582,Z2670,Z2670⟩⟩,⟨⟨Z298,(R Z4227 u106 106),Z298,Z298⟩,⟨Z1380,Z5284,Z1380,Z1380⟩,⟨Z2152,Z5868,Z2152,Z2152⟩,⟨Z2963,Z6773,Z2963,Z2963⟩⟩,⟨⟨(R Z560 u76 76),Z4463,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1533 93),(R (R Z5418 u22 22) u23 23),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2318 109),Z6120,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3182 u64 64),Z7009,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z883,Z4731,Z883,Z883⟩,⟨Z1821,(R Z5530 u23 23),Z1821,Z1821⟩,⟨(R u113 Z2508 113),Z6376,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3572,Z7345,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3878,Z7748,(R u1 Z101 1)⟩,⟨Z1194,(R Z5198 u20 20),Z1194,Z1194⟩,⟨Z1975,Z5707,Z1975,Z1975⟩,⟨(R u56 Z2745 56),Z6622,(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4277 u20 20),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1411,(R (R Z5325 u20 20) u22 22),Z1411,Z1411⟩,⟨Z2211,Z5990,Z2211,Z2211⟩,⟨Z3011,Z6839,Z3011,Z3011⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4519 u32 32),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5441 u22 22),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2336 45),Z6172,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7059,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z931,(R (R Z5081 u20 20) u106 106),Z931,Z931⟩,⟨Z1837,(R Z5554 u23 23),Z1837,Z1837⟩,⟨(R u49 Z2525 49),Z6422,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3649,Z7380,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4134 u23 23),Z7779,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1304,(R Z5221 u22 22),Z1304,Z1304⟩,⟨(R u103 Z2024 103),(R Z5741 u32 32),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u56 Z2792 56),Z6668,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z459,(R Z4333 u22 22),Z459,Z459⟩,⟨(R u29 Z1468 29),(R Z5350 u20 20),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2237,Z6016,Z2237,Z2237⟩,⟨Z3044,Z6861,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z711 80),(R Z4563 u106 106),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1727,(R (R Z5463 u22 22) u32 32),Z1727,Z1727⟩,⟨(R u45 Z2395 45),Z6216,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3337,Z7143,Z3337,Z3337⟩⟩,⟨⟨Z980,(R Z5103 u23 23),Z980,Z980⟩,⟨Z1857,Z5593,Z1857,Z1857⟩,⟨(R u113 Z2557 113),Z6508,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3715,Z7544,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37479 ok37479)
