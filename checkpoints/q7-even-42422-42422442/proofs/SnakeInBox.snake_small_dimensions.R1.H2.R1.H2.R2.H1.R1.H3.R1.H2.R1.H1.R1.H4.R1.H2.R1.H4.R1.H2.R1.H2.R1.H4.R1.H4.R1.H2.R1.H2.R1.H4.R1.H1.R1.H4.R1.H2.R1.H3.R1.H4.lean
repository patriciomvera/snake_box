import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s30210 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178869) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 7526983236581629083676) (lf 1417261) (lf 1417261)) (node (lf 53331750395977) (lf 1130517868833275972) (lf 53331750395977) (lf 53331750395977)) (lf 17114734831)) (node (node (lf 900812293645844612) (lf 963856087936163868) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148056213) (lf 7895990184446622285868) (lf 12148056213) (lf 12148056213)) (node (lf 15101272265) (lf 7674521149379438624776) (lf 15101272265) (lf 15101272265)) (lf 16577880247)) (node (node (lf 5838921751) (lf 1135012670153392192) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 738675560167014408) (lf 12953559197) (lf 12953559197)) (node (lf 17248821469) (lf 1153049057888632852) (lf 17248821469) (lf 17248821469)) (lf 17249050849)) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166948361) (lf 738675560972320788) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807456308923179341512744) (lf 8781623070961850581072) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391797))) (node (node (node (lf 729663413244969092) (lf 3539325) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 3154468879) (lf 6420241643651337650206) (lf 3154468879) (lf 3154468879)) (node (lf 1761491) (lf 1044949473161969744) (lf 1761491) (lf 1761491)) (lf 7584211049)) (node (node (lf 95118293049483) (lf 1134993975838007326) (lf 95118293049483) (lf 95118293049483)) (node (lf 12819292311) (lf 7896026214343152943150) (lf 12819292311) (lf 12819292311)) (node (lf 1728667) (lf 9076680864566774104072) (lf 1728667) (lf 1728667)) (lf 17248985305)) (node (node (lf 1543675913) (lf 1144031964036055126) (lf 1543675913) (lf 1543675913)) (node (lf 8523341879) (lf 1098963530357309448) (lf 8523341879) (lf 8523341879)) (node (lf 1990887) (lf 1153049058022850582) (lf 1990887) (lf 1990887)) (lf 3350935)) (node (node (lf 30239724216359) (lf 138550143057966) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013061) (lf 1130494776001740822) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726091) (lf 9076861052532334362712) (lf 15906726091) (lf 15906726091)) (lf 3547567))) (node (node (node (lf 10000375941) (lf 12080021539) (lf 10000375941) (lf 10000375941)) (node (lf 7583686701) (lf 9298059819944828796958) (lf 7583686701) (lf 7583686701)) (node (lf 990910679371776148) (lf 1071975468972752984) (lf 990910679371776148) (lf 990910679371776148)) (lf 1153054011731837136)) (node (node (lf 1215997190170861574) (lf 864785690951942188) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516157) (lf 9371864822732938641460) (lf 516157) (lf 516157)) (node (lf 2072797) (lf 1153051256106614792) (lf 2072797) (lf 2072797)) (lf 2056427)) (node (node (lf 10478164998020038606868) (lf 123155772080156) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 17248559295) (lf 972862741059141644) (lf 17248559295) (lf 17248559295)) (node (lf 6778560549) (lf 8781695104366632828964) (lf 6778560549) (lf 6778560549)) (lf 3293455)) (node (node (lf 8486322021408760414342) (lf 131953610063926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59928820162573) (lf 936838892849070116) (lf 59928820162573) (lf 59928820162573)) (lf 132507057873069) (lf 3359067))) (node (node (node (lf 11208302727) (lf 15033172035) (lf 11208302727) (lf 11208302727)) (node (lf 12282405043) (lf 8855220874082240544808) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 1099008061853302892) (lf 14430134423) (lf 14430134423)) (lf 16980549861)) (node (node (lf 14161207443) (lf 1135006070465912884) (lf 14161207443) (lf 14161207443)) (node (lf 2056371) (lf 8855355999663247949896) (lf 2056371) (lf 2056371)) (node (lf 1827031) (lf 1153052356020912142) (lf 1827031) (lf 1827031)) (lf 9445881521099734106334)) (node (node (lf 15101075613) (lf 139648580960286) (lf 15101075613) (lf 15101075613)) (node (lf 13758931077) (lf 747682759824424974) (lf 13758931077) (lf 13758931077)) (node (lf 7986864231) (lf 9002947964452679057476) (lf 7986864231) (lf 7986864231)) (lf 3195173)) (node (node (lf 11342766217) (lf 117661435084876) (lf 11342766217) (lf 11342766217)) (node (lf 8707854109071898132620) (lf 1130517866820010022) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 8855504637150434525356) (lf 3309923)))) (node (node (node (node (lf 548871) (lf 3162487) (lf 548871) (lf 548871)) (node (lf 7315234853) (lf 7527046286976412385308) (lf 7315234853) (lf 7315234853)) (node (lf 1513271052884082760) (lf 1130531062973005892) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 140203773485231)) (node (node (lf 1138699) (lf 1144003926019784732) (lf 1138699) (lf 1138699)) (node (lf 9002857884217955877012) (lf 7527091331768779194412) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778315) (lf 7674584199774221926408) (lf 778315) (lf 778315)) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 963880277192015939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16980091061) (lf 882790748243132424) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005191888) (lf 1153011674626949142) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304224555201)) (node (node (lf 99517413531813) (lf 123156845821996) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874249) (lf 1130511268542185492) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175145191) (lf 8707908152260916215888) (lf 16175145191) (lf 16175145191)) (lf 3506487))) (node (node (node (lf 2483101701) (lf 3441023) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 9297933719155262193694) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134419) (lf 1071971070926241872) (lf 14430134419) (lf 14430134419)) (lf 7584194641)) (node (node (lf 112710479093893) (lf 810740302842593320) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 7527172397661583638574) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 8707800026287440527368) (lf 1810525) (lf 1810525)) (lf 2007257)) (node (node (lf 153933104447496) (lf 1144052854756982908) (lf 153933104447496) (lf 153933104447496)) (node (lf 12953575599) (lf 140747891343368) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 1153012775078117412) (lf 1990819) (lf 1990819)) (lf 3547567)) (node (node (lf 88859811120685952419553314) (lf 109963242962996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 119311039013001) (lf 1130517865746268182) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129722712141) (lf 8781713156148537688168) (lf 62129722712141) (lf 62129722712141)) (lf 3293509))) (node (node (node (lf 13221666949) (lf 12214362166) (lf 13221666949) (lf 13221666949)) (node (lf 4362444841) (lf 9372080983420424912926) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269854576788) (lf 140751985139800) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 16577896691)) (node (node (lf 96217938911367) (lf 819750800632234030) (lf 96217938911367) (lf 96217938911367)) (node (lf 1007679) (lf 7896107283534492270646) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 7674584201973245181964) (lf 16980353181) (lf 16980353181)) (lf 14020088513050138345532)) (node (node (lf 8117414155484147122316) (lf 92369580261406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 1130533258238197772) (lf 614467) (lf 614467)) (node (lf 15638241445) (lf 8707800042780114944038) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 22542605918217) (lf 112163071557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 1130531060825522212) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091621) (lf 3539291))) (node (node (node (lf 1171591) (lf 16912449603) (lf 1171591) (lf 1171591)) (node (lf 16308953267) (lf 7379562412976084877352) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002144061571222) (lf 140754334613612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2007221)) (node (node (lf 29139004465171) (lf 1135007172595253302) (lf 29139004465171) (lf 29139004465171)) (node (lf 9224227824150015983770) (lf 9298122895628379537484) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826975) (lf 1153003977911222292) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054)) (node (node (lf 123158188507292) (lf 100066832859176) (lf 123158188507292) (lf 123158188507292)) (node (lf 1892553) (lf 1130517865209397262) (lf 1892553) (lf 1892553)) (node (lf 16577798375) (lf 8707836088069808390212) (lf 16577798375) (lf 16577798375)) (lf 3326245)) (node (node (lf 15637749925) (lf 139651667968076) (lf 15637749925) (lf 15637749925)) (node (lf 16040730827) (lf 1130531060959739942) (lf 16040730827) (lf 16040730827)) (lf 1957999) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 7527091322972686172188) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101206729) (lf 1130534361507938372) (lf 15101206729) (lf 15101206729)) (lf 16040911023)) (node (node (lf 11476770955) (lf 819744752982736926) (lf 11476770955) (lf 11476770955)) (node (lf 11437260579116744491030) (lf 9371864818334892130348) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810635) (lf 7969741112153366380552) (lf 1810635) (lf 1810635)) (lf 140204310192311)) (node (node (lf 118208171532423) (lf 963882476215304259) (lf 118208171532423) (lf 118208171532423)) (node (lf 9298023808193998979228) (lf 972862740790706184) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 876647) (lf 1153029266813255702) (lf 876647) (lf 876647)) (lf 141303419248833)) (node (node (lf 125906229502117) (lf 98967723868206) (lf 125906229502117) (lf 125906229502117)) (node (lf 15638012101) (lf 1062934734143586324) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 8781713142954398154832) (lf 16175145161) (lf 16175145161)) (lf 3506491))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 855780147877691534) (lf 9371729702649489375262) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14161584277) (lf 1107999867945271376) (lf 14161584277) (lf 14161584277)) (lf 132507192107217)) (node (node (lf 918820095354028164) (lf 1008898686447255592) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12953510057) (lf 8855401021365870575662) (lf 12953510057) (lf 12953510057)) (node (lf 8389369933) (lf 8707836055084459556872) (lf 8389369933) (lf 8389369933)) (lf 1908953)) (node (node (lf 253979) (lf 94568469331996) (lf 253979) (lf 253979)) (node (lf 12819292319) (lf 698140415009931276) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 8560226089090658467876) (lf 7852597349) (lf 7852597349)) (lf 3227913)) (node (node (lf 100617059377319) (lf 131953475846196) (lf 100617059377319) (lf 100617059377319)) (node (lf 1679563) (lf 1071941933532561430) (lf 1679563) (lf 1679563)) (node (lf 68727060930605) (lf 1153056760107286632) (lf 68727060930605) (lf 68727060930605)) (lf 3490125))) (node (node (node (lf 1006706695) (lf 13422362691) (lf 1006706695) (lf 1006706695)) (node (lf 11216124835161132335144) (lf 7527046293573482151976) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 103367511432038939215151126) (lf 1071984265065775208) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2007157)) (node (node (lf 783713206178758790) (lf 900815587818102830) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1548459) (lf 9371864823832450269238) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 9076861010750892507148) (lf 6510338079) (lf 6510338079)) (lf 9445872513900345131196)) (node (node (lf 10551960982613777399822) (lf 100066161770526) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11953832472922519257092) (lf 1130537656284774412) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16443547845) (lf 1153040263003439142) (lf 16443547845) (lf 16443547845)) (lf 3490077)) (node (node (lf 57727112241161) (lf 138551351017536) (lf 57727112241161) (lf 57727112241161)) (node (lf 121510062301381) (lf 1130534359360454692) (lf 121510062301381) (lf 121510062301381)) (lf 139104396091565) (lf 3440993))) (node (node (node (lf 1122313) (lf 711654507528044572) (lf 1122313) (lf 1122313)) (node (lf 11363464594523139899412) (lf 9298059825442386935848) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 6510288969) (lf 1130538762373087342) (lf 6510288969) (lf 6510288969)) (lf 69826975260759)) (node (node (lf 99516339626117) (lf 900825483422752832) (lf 99516339626117) (lf 99516339626117)) (node (lf 8389140541) (lf 17181925403) (lf 8389140541) (lf 8389140541)) (node (lf 12986944728738600517712) (lf 7969930269934786052116) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002305)) (node (node (lf 319523) (lf 117659019165736) (lf 319523) (lf 319523)) (node (lf 1761415) (lf 1062934733740933134) (lf 1761415) (lf 1761415)) (node (lf 1958119) (lf 8707908145663846449220) (lf 1958119) (lf 1958119)) (lf 3260711)) (node (node (lf 1400875) (lf 139652339056726) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 1130534359494672422) (lf 16040730767) (lf 16040730767)) (lf 69826438291503) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 1062952877763674252) (lf 7896125283639350624284) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132506252353741) (lf 140750642962500) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946281)) (node (node (lf 42333143932939) (lf 918823944785068062) (lf 42333143932939) (lf 42333143932939)) (node (lf 11437512784544503480342) (lf 7896017207143898185774) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 2056415) (lf 7674728314962298044424) (lf 2056415) (lf 2056415)) (lf 2105591)) (node (node (lf 963870386419851410) (lf 1144026463994478659) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362592287) (lf 1062934733338279944) (lf 4362592287) (lf 4362592287)) (node (lf 1925349) (lf 8560262110191096102934) (lf 1925349) (lf 1925349)) (lf 3195139)) (node (node (lf 8412490009117514285188) (lf 112161863598126) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14027399305) (lf 1107970730417373204) (lf 14027399305) (lf 14027399305)) (node (lf 8855486620552901755048) (lf 1153052360450097232) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408193))) (node (node (node (lf 9463472261) (lf 11544059948) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664227982) (lf 7896026205547059920926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482309) (lf 1044953871208480856) (lf 16443482309) (lf 16443482309)) (lf 141303419347153)) (node (node (lf 918828892453707908) (lf 783720904101576748) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1581237) (lf 9371846808334429126708) (lf 1581237) (lf 1581237)) (node (lf 15101305037) (lf 9076842994153359736840) (lf 15101305037) (lf 15101305037)) (lf 1040507)) (node (node (lf 1302683) (lf 105563585773596) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 1130494775330652172) (lf 17114325151) (lf 17114325151)) (node (lf 7315693637) (lf 9076734923155465437220) (lf 7315693637) (lf 7315693637)) (lf 3244301)) (node (node (lf 127005875364007) (lf 109963377180726) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663115) (lf 140754333909014) (lf 1663115) (lf 1663115)) (lf 68726792233005) (lf 3408215))) (node (node (node (lf 2617368583) (lf 14362632278) (lf 2617368583) (lf 2617368583)) (node (lf 1466419) (lf 6715398561528040243240) (lf 1466419) (lf 1466419)) (node (lf 14967054551) (lf 140753058881640) (lf 14967054551) (lf 14967054551)) (lf 16980549875)) (node (node (lf 10134659219) (lf 864790095440904244) (lf 10134659219) (lf 10134659219)) (node (lf 1564827) (lf 9298077853035035983936) (lf 1564827) (lf 1564827)) (node (lf 15101321431) (lf 9076770939857856561166) (lf 15101321431) (lf 15101321431)) (lf 2089087)) (node (node (lf 8191210140077751713934) (lf 117658348077086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13758963909) (lf 698139315632504846) (lf 13758963909) (lf 13758963909)) (node (lf 1892455) (lf 1153052357631524902) (lf 1892455) (lf 1892455)) (lf 3440927)) (node (node (lf 7046766601) (lf 123158724870216) (lf 7046766601) (lf 7046766601)) (node (lf 130306960629957) (lf 140754334023716) (lf 130306960629957) (lf 130306960629957)) (lf 130307497500845) (lf 3162467))) (node (node (node (lf 110512261111943) (lf 864776894858919964) (lf 110512261111943) (lf 110512261111943)) (node (lf 12148170901) (lf 6641611587432091074604) (lf 12148170901) (lf 12148170901)) (node (lf 15101272279) (lf 7674512142180183867400) (lf 15101272279) (lf 15101272279)) (lf 69826975031351)) (node (node (lf 1237015) (lf 963875879145463872) (lf 1237015) (lf 1237015)) (node (lf 4094009373) (lf 1130481580922486792) (lf 4094009373) (lf 4094009373)) (node (lf 1585320401323098192) (lf 1153035863748902932) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 141304358904033)) (node (node (lf 1368227) (lf 139649252048936) (lf 1368227) (lf 1368227)) (node (lf 48933703852101) (lf 1098963530759962638) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892519) (lf 1153051260133146692) (lf 1892519) (lf 1892519)) (lf 3178801)) (node (node (lf 11611234443) (lf 138554572243056) (lf 11611234443) (lf 11611234443)) (node (lf 1826959) (lf 1130538757541249062) (lf 1826959) (lf 1826959)) (lf 132507192090799) (lf 3244399))))) (node (node (node (node (node (lf 90117) (lf 3195253) (lf 90117) (lf 90117)) (node (lf 3020251173) (lf 6641584557038233780252) (lf 3020251173) (lf 3020251173)) (node (lf 62127843418185) (lf 972885282054144068) (lf 62127843418185) (lf 62127843418185)) (lf 140203907735727)) (node (node (lf 900812293645844612) (lf 1080949679992627228) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16443154597) (lf 7527082324569524437036) (lf 16443154597) (lf 16443154597)) (node (lf 778333) (lf 7969669054559328321544) (lf 778333) (lf 778333)) (lf 17114783975)) (node (node (lf 30238650327059) (lf 1135012667535679552) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980123837) (lf 1130493675550572552) (lf 16980123837) (lf 16980123837)) (node (lf 15101272273) (lf 9076861015148939018260) (lf 15101272273) (lf 15101272273)) (lf 17249050817)) (node (node (lf 88253503491431971867082756) (lf 109962706092076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729259970569) (lf 747682760227078164) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282128667113555558440) (lf 9002983999846767853648) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3424565))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 3154436111) (lf 6641602572536254922782) (lf 3154436111) (lf 3154436111)) (node (lf 1990867) (lf 1130531063778312272) (lf 1990867) (lf 1990867)) (lf 7584211025)) (node (node (lf 112710479093899) (lf 774711505823563816) (lf 112710479093899) (lf 112710479093899)) (node (lf 12282290327) (lf 9371765740242601426990) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 1153029265873731592) (lf 2056395) (lf 2056395)) (lf 2105589)) (node (node (lf 5972877333) (lf 1144031961552699459) (lf 5972877333) (lf 5972877333)) (node (lf 4228243487) (lf 1130537656016338952) (lf 4228243487) (lf 4228243487)) (node (lf 1892515) (lf 9076861016248450646038) (lf 1892515) (lf 1892515)) (lf 3416479)) (node (node (lf 56628540153895) (lf 139649654702126) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 882790749182656534) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1153051261475323992) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (node (lf 4362461225) (lf 7896125284738862252062) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269854691476) (lf 1130534362850115672) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 1153054011731804368)) (node (node (lf 96217938911371) (lf 1080958479508570156) (lf 96217938911371) (lf 96217938911371)) (node (lf 499763) (lf 7527136373262611120182) (lf 499763) (lf 499763)) (node (lf 1810589) (lf 1153055654153191432) (lf 1810589) (lf 1810589)) (lf 2072701)) (node (node (lf 10478164998020038606860) (lf 131951865233436) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581245) (lf 1044920335097200652) (lf 1581245) (lf 1581245)) (node (lf 15906709733) (lf 1153049058962374692) (lf 15906709733) (lf 15906709733)) (lf 3277079)) (node (node (lf 8486322024707295297670) (lf 138550679928886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59928551661581) (lf 1130517866685792292) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757) (lf 3391835))) (node (node (node (lf 1122439) (lf 16107462768) (lf 1122439) (lf 1122439)) (node (lf 12148170899) (lf 9371729708147047514152) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 1130537662727225452) (lf 16577716439) (lf 16577716439)) (lf 2072821)) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 9298077857433082495048) (lf 1400987) (lf 1400987)) (node (lf 17114587351) (lf 6124994653782087483412) (lf 17114587351) (lf 17114587351)) (lf 9445881521099734106302)) (node (node (lf 12886196380) (lf 94569274638376) (lf 12886196380) (lf 12886196380)) (node (lf 15369543813) (lf 882790748645785614) (lf 15369543813) (lf 15369543813)) (node (lf 7449927719) (lf 9076734940747651481668) (lf 7449927719) (lf 7449927719)) (lf 3227941)) (node (node (lf 15637749927) (lf 123158993305676) (lf 15637749927) (lf 15637749927)) (node (lf 8707854107422429315212) (lf 972868789379727398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368015970476) (lf 3342691)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7315234829) (lf 8855211860285916020764) (lf 7315234829) (lf 7315234829)) (node (lf 14027432137) (lf 1062957274601717828) (lf 14027432137) (lf 14027432137)) (lf 16040943791)) (node (node (lf 1006739467) (lf 1144000075715338268) (lf 1006739467) (lf 1006739467)) (node (lf 1499191) (lf 7896026213243641315372) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 8560027915313891016712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 16577650871)) (node (node (lf 100615985488019) (lf 1080973872671359048) (lf 100615985488019) (lf 100615985488019)) (node (lf 12684992669) (lf 1130511267736879112) (lf 12684992669) (lf 12684992669)) (node (lf 843877) (lf 9076545764274534137878) (lf 843877) (lf 843877)) (lf 17248952545)) (node (node (lf 95119098552453) (lf 131952938975276) (lf 95119098552453) (lf 95119098552453)) (node (lf 57730333745161) (lf 936833944576983060) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257833) (lf 9003056057440805912656) (lf 15638257833) (lf 15638257833)) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3506559) (lf 4630585349) (lf 4630585349)) (node (lf 61026049777679) (lf 6715398556030482104350) (lf 61026049777679) (lf 61026049777679)) (node (lf 16309182611) (lf 1130534362313244752) (lf 16309182611) (lf 16309182611)) (lf 7584161873)) (node (node (lf 112711552835717) (lf 819747502097350696) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953510069) (lf 8855337970971087274030) (lf 12953510069) (lf 12953510069)) (node (lf 6510321741) (lf 9076734907762302648328) (lf 6510321741) (lf 6510321741)) (lf 17248887001)) (node (node (lf 153937533648916) (lf 1144052852273938499) (lf 153937533648916) (lf 153937533648916)) (node (lf 12953575583) (lf 140754333794312) (lf 12953575583) (lf 12953575583)) (node (lf 1089999768121016482) (lf 7674728330355460833316) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 112162266251316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128107132035209) (lf 1044920335768289302) (lf 128107132035209) (lf 128107132035209)) (node (lf 68726792478797) (lf 9003074085033454960744) (lf 68726792478797) (lf 68726792478797)) (lf 3342661))) (node (node (node (lf 13221798021) (lf 12886237248) (lf 13221798021) (lf 13221798021)) (node (lf 7583670313) (lf 6420241649148895789096) (lf 7583670313) (lf 7583670313)) (node (lf 1761367) (lf 140754334449752) (lf 1761367) (lf 1761367)) (lf 16443662515)) (node (node (lf 10671480967) (lf 864786790463569966) (lf 10671480967) (lf 10671480967)) (node (lf 94905178124558540946620442) (lf 7896125297933001785398) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 1153035863212032012) (lf 1826911) (lf 1826911)) (lf 114852565098911132447113276)) (node (node (lf 1302559) (lf 94568603549726) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 1071941932861472780) (lf 680003) (lf 680003)) (node (lf 16443613413) (lf 1153035864956862502) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 57727112241189) (lf 117660629778496) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912724082885) (lf 1062939682415673380) (lf 114912724082885) (lf 114912724082885)) (lf 132507057823949) (lf 3318163))) (node (node (node (lf 11208417415) (lf 17046986878) (lf 11208417415) (lf 11208417415)) (node (lf 8929043885775664726162) (lf 7527172394363048755240) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1099009161364930670) (lf 1777753) (lf 1777753)) (lf 16980549861)) (node (node (lf 3557007381) (lf 1135007169977540662) (lf 3557007381) (lf 3557007381)) (node (lf 4362575925) (lf 9371909871923351961676) (lf 4362575925) (lf 4362575925)) (node (lf 17114587295) (lf 7674584206371291693076) (lf 17114587295) (lf 17114587295)) (lf 17249067261)) (node (node (lf 15033958558) (lf 105564391079976) (lf 15033958558) (lf 15033958558)) (node (lf 1646727) (lf 972862741193359374) (lf 1646727) (lf 1646727)) (node (lf 1908967) (lf 9002983993249698086980) (lf 1908967) (lf 1908967)) (lf 3162407)) (node (node (lf 128104447385737) (lf 123159664394326) (lf 128104447385737) (lf 128104447385737)) (node (lf 1827025) (lf 1062940781927301158) (lf 1827025) (lf 1827025)) (lf 69826572574827) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 9297978754052024352796) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16175079633) (lf 1130537660042870852) (lf 16175079633) (lf 16175079633)) (lf 17114718383)) (node (node (lf 7453250302387237781643) (lf 864780749256523806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11437512784544503578662) (lf 8855401020266358947884) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (lf 9372058511608756486326)) (node (node (lf 118209782210711) (lf 1080976068271767587) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564735) (lf 1130522262853320712) (lf 1564735) (lf 1564735)) (node (lf 843843) (lf 7969930271034297679894) (lf 843843) (lf 843843)) (lf 9482770506746634698944)) (node (node (lf 125905692565637) (lf 100067235512366) (lf 125905692565637) (lf 125905692565637)) (node (lf 13490495625) (lf 1130533258775068692) (lf 13490495625) (lf 13490495625)) (node (lf 16175145129) (lf 9003074071839315427408) (lf 16175145129) (lf 16175145129)) (lf 3522875))) (node (node (node (lf 2483200005) (lf 10940039198) (lf 2483200005) (lf 2483200005)) (node (lf 1071961176664260774) (lf 7527082316872943042590) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16443449541) (lf 1130538760359821392) (lf 16443449541) (lf 16443449541)) (lf 141303419363537)) (node (node (lf 918828891447050372) (lf 1134999476013858856) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581239) (lf 9298122879135705120814) (lf 1581239) (lf 1581239)) (node (lf 6241755165) (lf 9076770936559321677832) (lf 6241755165) (lf 6241755165)) (lf 1153056760913527000)) (node (node (lf 221203) (lf 95667980976156) (lf 221203) (lf 221203)) (node (lf 17114325175) (lf 738675560435449868) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 8707800041680603316260) (lf 7047258181) (lf 7047258181)) (lf 3293449)) (node (node (lf 96218610196615) (lf 138550545711156) (lf 96218610196615) (lf 96218610196615)) (node (lf 15772262603) (lf 1130534358420930582) (lf 15772262603) (lf 15772262603)) (node (lf 62129722466349) (lf 9076870070726705397868) (lf 62129722466349) (lf 62129722466349)) (lf 3539277))) (node (node (node (lf 1543577607) (lf 13690830883) (lf 1543577607) (lf 1543577607)) (node (lf 1369155862459154472) (lf 8855211866882985787432) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12618104422856315822102) (lf 1130534363923857512) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 68727329300533)) (node (node (lf 1204243) (lf 1008901984982138926) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 9372080996614564446262) (lf 1548443) (lf 1548443)) (node (lf 8523604055) (lf 7674584203072756809742) (lf 8523604055) (lf 8523604055)) (lf 9445872513900345000124)) (node (node (lf 10671546511) (lf 105563719991326) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 1107970729880502284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 8707908129171172032550) (lf 16443547813) (lf 16443547813)) (lf 3522845)) (node (node (lf 2751766537) (lf 139650862661696) (lf 2751766537) (lf 2751766537)) (node (lf 130306155323589) (lf 1130537657895387172) (lf 130306155323589) (lf 130306155323589)) (lf 132507057627309) (lf 3490145))) (node (node (node (lf 4899020807) (lf 774704902311346204) (lf 4899020807) (lf 4899020807)) (node (lf 11363716799950764785700) (lf 9371846801737359360040) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 15101272279) (lf 140754334629998) (lf 15101272279) (lf 15101272279)) (lf 69826975260727)) (node (node (lf 10537312389) (lf 918839888039215168) (lf 10537312389) (lf 10537312389)) (node (lf 4094074925) (lf 698134917183275016) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401457348696) (lf 8560226080294565445652) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067249)) (node (node (lf 352291) (lf 123156577386536) (lf 352291) (lf 352291)) (node (lf 1892487) (lf 1130533258372415502) (lf 1892487) (lf 1892487)) (node (lf 16040911015) (lf 9003056050843736145988) (lf 16040911015) (lf 16040911015)) (lf 3309863)) (node (node (lf 3154485291) (lf 131956428636256) (lf 3154485291) (lf 3154485291)) (node (lf 1958091) (lf 1098969578946330662) (lf 1958091) (lf 1958091)) (lf 13503521126143666995246) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 8707709974640019669132) (lf 8855355975473992138780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353737) (lf 140754334285892) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946257)) (node (node (lf 42334217805837) (lf 963859941058854942) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388647) (lf 7084369475098456277038) (lf 12282388647) (lf 12282388647)) (node (lf 1826971) (lf 7969876220142187741192) (lf 1826971) (lf 1826971)) (lf 2023657)) (node (node (lf 963870385950048390) (lf 1080981565829988419) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523358271) (lf 1130533257969762312) (lf 8523358271) (lf 8523358271)) (node (lf 1990885) (lf 9076770944255903072278) (lf 1990885) (lf 1990885)) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 117659421818926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638143177) (lf 140754333892628) (lf 15638143177) (lf 15638143177)) (node (lf 1925227) (lf 8707908156658962727000) (lf 1925227) (lf 1925227)) (lf 3440961))) (node (node (node (lf 10000343173) (lf 11543273516) (lf 10000343173) (lf 10000343173)) (node (lf 8781505959233624260750) (lf 9297978755151535980574) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832672917) (lf 1130531064315183192) (lf 14832672917) (lf 14832672917)) (lf 9445818464107210014928)) (node (node (lf 1171471) (lf 783720897659125804) (lf 1171471) (lf 1171471)) (node (lf 1482921) (lf 7896125296833490157620) (lf 1482921) (lf 1482921)) (node (lf 16980386013) (lf 1153049057083326472) (lf 16980386013) (lf 16980386013)) (lf 2072827)) (node (node (lf 1269907) (lf 109961632350236) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 882790748511567884) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 1153035864822644772) (lf 7315693605) (lf 7315693605)) (lf 3162383)) (node (node (lf 6715398561535624495238) (lf 112162400469046) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (lf 110016382146554406048989228) (lf 3424599))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (node (lf 3691421747) (lf 7379481348182792060968) (lf 3691421747) (lf 3691421747)) (node (lf 16577667287) (lf 140754334580840) (lf 16577667287) (lf 16577667287)) (lf 2007283)) (node (node (lf 12013707411) (lf 864790088998453300) (lf 12013707411) (lf 12013707411)) (node (lf 2056383) (lf 9371864829330008408128) (lf 2056383) (lf 2056383)) (node (lf 1843423) (lf 1153040261392826382) (lf 1843423) (lf 1843423)) (lf 14093884496544902398014)) (node (node (lf 12953313437) (lf 123155906297886) (lf 12953313437) (lf 12953313437)) (node (lf 125907840344261) (lf 698140415144149006) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 7969930296323065118788) (lf 7449944167) (lf 7449944167)) (lf 3490079)) (node (node (lf 11342766245) (lf 131954818023496) (lf 11342766245) (lf 11342766245)) (node (lf 130305886822541) (lf 882796796832153638) (lf 130305886822541) (lf 130305886822541)) (lf 139104127393965) (lf 3195235))) (node (node (node (lf 110512261111941) (lf 900805692213452828) (lf 110512261111941) (lf 110512261111941)) (node (lf 134702322573461) (lf 6715398563727063498796) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272265) (lf 8559955857719852957704) (lf 15101272265) (lf 15101272265)) (lf 13798700558169410289718)) (node (node (lf 2080563219) (lf 1008911880586788928) (lf 2080563219) (lf 2080563219)) (node (lf 8389107757) (lf 698139315229851656) (lf 8389107757) (lf 8389107757)) (node (lf 17248821471) (lf 8560262109091584475156) (lf 17248821471) (lf 17248821471)) (lf 141304358904001)) (node (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 57729796874309) (lf 1107970730014720014) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 1153052359644790852) (lf 1908841) (lf 1908841)) (lf 3211569)) (node (node (lf 15772000427) (lf 139654083887216) (lf 15772000427) (lf 15772000427)) (node (lf 1958031) (lf 140748629696550) (lf 1958031) (lf 1958031)) (lf 140203907735783) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3228021) (lf 286725) (lf 286725)) (node (lf 7315234859) (lf 6420241642551826022428) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192781) (lf 1130522266879852612) (lf 62128917192781) (lf 62128917192781)) (lf 16175194287)) (node (node (lf 109962438189190) (lf 1134996726765027356) (lf 109962438189190) (lf 109962438189190)) (node (lf 16443154581) (lf 7896017206044386557996) (lf 16443154581) (lf 16443154581)) (node (lf 761939) (lf 8559964864919107715080) (lf 761939) (lf 761939)) (lf 17114783959)) (node (node (lf 30238650327047) (lf 1144019869408149568) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 747682759421771784) (lf 12685058221) (lf 12685058221)) (node (lf 17248821465) (lf 7674584207470803320854) (lf 17248821465) (lf 17248821465)) (lf 141304224686305)) (node (node (lf 88255274378863047984037892) (lf 112161729380396) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333810761) (lf 1130494775867523092) (lf 57730333810761) (lf 57730333810761)) (node (lf 13282160193960348811304) (lf 9076770976141740277840) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359031))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 7449468967) (lf 6715389548831227346974) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1062963871671484496) (lf 1728659) (lf 1728659)) (lf 62129722695761)) (node (node (lf 112711552835723) (lf 783718705078321192) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577388711) (lf 7527136368864564609070) (lf 16577388711) (lf 16577388711)) (node (lf 1663131) (lf 7969930263337716285448) (lf 1663131) (lf 1663131)) (lf 16443580633)) (node (node (lf 5972877321) (lf 1080987066810892384) (lf 5972877321) (lf 5972877321)) (node (lf 8523341871) (lf 1107970729612066824) (lf 8523341871) (lf 8523341871)) (node (lf 1990891) (lf 7674593222366639472676) (lf 1990891) (lf 1990891)) (lf 3449251)) (node (node (lf 30239724199943) (lf 100067638165556) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912455598217) (lf 1130511268676403222) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 9076870059731589120088) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 13221601413) (lf 12080144436) (lf 13221601413) (lf 13221601413)) (node (lf 7583686697) (lf 9371864810638310735902) (lf 7583686697) (lf 7583686697)) (node (lf 1098997070428668052) (lf 1108004265991782488) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 1153054011597586640)) (node (node (lf 10671480971) (lf 1080958476085649452) (lf 10671480971) (lf 10671480971)) (node (lf 516147) (lf 9298023804341949300790) (lf 516147) (lf 516147)) (node (lf 16980353229) (lf 1153056753664835592) (lf 16980353229) (lf 16980353229)) (lf 14020088513050675347516)) (node (node (lf 10537312397) (lf 138548935098396) (lf 10537312397) (lf 10537312397)) (node (lf 2105537) (lf 1130531059214909452) (lf 2105537) (lf 2105537)) (node (lf 16443580645) (lf 9076861023945032040484) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 972867689868099620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639725) (lf 3473755))) (node (node (node (lf 10134610055) (lf 16107044931) (lf 10134610055) (lf 10134610055)) (node (lf 16308936883) (lf 9297969753449839362088) (lf 16308936883) (lf 16308936883)) (node (lf 14967038103) (lf 1108015261108060268) (lf 14967038103) (lf 14967038103)) (lf 16980549813)) (node (node (lf 1220629) (lf 864791188510081078) (lf 1220629) (lf 1220629)) (node (lf 2056363) (lf 9298239987019668127816) (lf 2056363) (lf 2056363)) (node (lf 14967038111) (lf 7674521155976508391444) (lf 14967038111) (lf 14967038111)) (lf 9445881521099733975230)) (node (node (lf 15033680028) (lf 95668786282536) (lf 15033680028) (lf 15033680028)) (node (lf 1026932878649892996) (lf 1130511268139532302) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7986798631) (lf 1153035866970128452) (lf 7986798631) (lf 7986798631)) (lf 3260709)) (node (node (lf 128104447402121) (lf 131955086458956) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 1130522264866586662) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298226494919463764140) (lf 3178857)))) (node (node (node (node (lf 1106053) (lf 3277175) (lf 1106053) (lf 1106053)) (node (lf 59926403915789) (lf 9371720694350722990108) (lf 59926403915789) (lf 59926403915789)) (node (lf 15101206733) (lf 1130533261996294212) (lf 15101206733) (lf 15101206733)) (lf 17114718439)) (node (node (lf 2885804043) (lf 756694358199435294) (lf 2885804043) (lf 2885804043)) (node (lf 65424633258007) (lf 7527136367765052981292) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 8707601867903835865096) (lf 1827037) (lf 1827037)) (lf 140204310421687)) (node (node (lf 118208171532435) (lf 1135017065582231619) (lf 118208171532435) (lf 118208171532435)) (node (lf 16980091053) (lf 936833943771676680) (lf 16980091053) (lf 16980091053)) (node (lf 876645) (lf 1153012774138593302) (lf 876645) (lf 876645)) (lf 17248952513)) (node (node (lf 99517145063557) (lf 138550008840236) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027399365) (lf 1130517865612050452) (lf 14027399365) (lf 14027399365)) (node (lf 16175145189) (lf 9076843033735778336848) (lf 16175145189) (lf 16175145189)) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 105015105872015) (lf 7895990176750040891422) (lf 105015105872015) (lf 105015105872015)) (node (lf 14564352197) (lf 1098992668690514000) (lf 14564352197) (lf 14564352197)) (lf 132507192107241)) (node (node (lf 112711552966797) (lf 900812295390167080) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282405033) (lf 9371846805035894243374) (lf 12282405033) (lf 12282405033)) (node (lf 8389402717) (lf 1153035862943596552) (lf 8389402717) (lf 8389402717)) (lf 2105577)) (node (node (lf 153937533648904) (lf 86871887822876) (lf 153937533648904) (lf 153937533648904)) (node (lf 17114341567) (lf 698136016963354636) (lf 17114341567) (lf 17114341567)) (node (lf 1876069) (lf 1153029267752779812) (lf 1876069) (lf 1876069)) (lf 3178761)) (node (node (lf 88859811120682653817520134) (lf 117659824472116) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128107668906121) (lf 1130531059885998102) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722662989) (lf 9076861061328427384936) (lf 62129722662989) (lf 62129722662989)) (lf 3375437))) (node (node (node (lf 7231862348606289805445) (lf 12885450816) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583834157) (lf 6641602578033813061672) (lf 7583834157) (lf 7583834157)) (node (lf 65426915254295) (lf 1062977065811017832) (lf 65426915254295) (lf 65426915254295)) (lf 16577880275)) (node (node (lf 11745222791) (lf 900815587817930787) (lf 11745222791) (lf 11745222791)) (node (lf 1564861) (lf 8855355989767643299894) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 9076770938758344933388) (lf 6510338135) (lf 6510338135)) (lf 141304224719085)) (node (node (lf 10551816850382935736334) (lf 95668115193886) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1613893) (lf 1130534357749841932) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 8560262118987189125158) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 2751782921) (lf 123158187999296) (lf 2751782921) (lf 2751782921)) (node (lf 130305886871749) (lf 1130533259848810532) (lf 130305886871749) (lf 130305886871749)) (lf 132507057823917) (lf 3375457))) (node (node (node (lf 1237127) (lf 17046683715) (lf 1237127) (lf 1237127)) (node (lf 1482805) (lf 8265042157312772997160) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1130537662861443182) (lf 6510288983) (lf 6510288983)) (lf 16980549813)) (node (node (lf 99516339626131) (lf 1144014371850010678) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362575917) (lf 9298239989218691383372) (lf 4362575917) (lf 4362575917)) (node (lf 1843297) (lf 7674728321559367811092) (lf 1843297) (lf 1843297)) (lf 141304359002353)) (node (node (lf 15033958556) (lf 109962437656616) (lf 15033958556) (lf 15033958556)) (node (lf 15503909065) (lf 1044920335231418382) (lf 15503909065) (lf 15503909065)) (node (lf 15638257831) (lf 9076770969544670511172) (lf 15638257831) (lf 15638257831)) (lf 3211559)) (node (node (lf 15637749897) (lf 131955757547606) (lf 15637749897) (lf 15637749897)) (node (lf 1958097) (lf 1130533259983028262) (lf 1958097) (lf 1958097)) (lf 69826572574767) (lf 3309929)))) (node (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1062952877763674276) (lf 7527136358968959959068) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709085556937) (lf 1107993270875504708) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762366017710)) (node (node (lf 1155085) (lf 864777994370547742) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578646) (lf 9298122878036193493036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1810587) (lf 8707610875103090622472) (lf 1810587) (lf 1810587)) (lf 2023669)) (node (node (lf 819742003734659206) (lf 1135019264605519939) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 1044920334828765192) (lf 4362592311) (lf 4362592311)) (node (lf 106994141370981130044981282) (lf 8707800033984021921814) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371)) (node (node (lf 6641602578041397330052) (lf 105564793733166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14564335817) (lf 1071941933398343700) (lf 14564335817) (lf 14564335817)) (node (lf 132506789159081) (lf 9076861048134287851600) (lf 132506789159081) (lf 132506789159081)) (lf 3350935))) (node (node (node (lf 4630683653) (lf 10603749406) (lf 4630683653) (lf 4630683653)) (node (lf 1071952929991475342) (lf 8855247890182446678046) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564237461) (lf 140751448268880) (lf 14564237461) (lf 14564237461)) (lf 141303419347177)) (node (node (lf 918828892453707914) (lf 1144006675268616232) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1499305) (lf 7527091336166825705524) (lf 1499305) (lf 1499305)) (node (lf 8389369885) (lf 1153040260990173192) (lf 8389369885) (lf 8389369885)) (lf 2056315)) (node (node (lf 221195) (lf 98966515908636) (lf 221195) (lf 221195)) (node (lf 12819226783) (lf 1130493675819008012) (lf 12819226783) (lf 12819226783)) (node (lf 7047258149) (lf 8781587017975575740452) (lf 7047258149) (lf 7047258149)) (lf 3326217)) (node (node (lf 127005338443943) (lf 139650057355316) (lf 127005338443943) (lf 127005338443943)) (node (lf 13758980235) (lf 1107970730551590934) (lf 13758980235) (lf 13758980235)) (node (lf 68726792429645) (lf 9076897092324469669996) (lf 68726792429645) (lf 68726792429645)) (lf 3244369))) (node (node (node (lf 2617319431) (lf 13691543628) (lf 2617319431) (lf 2617319431)) (node (lf 1369155863667130408) (lf 9297933724652820332584) (lf 1369155863667130408) (lf 1369155863667130408)) (node (lf 12618104422856248672278) (lf 1130537662458789992) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 1675407238955417700)) (node (node (lf 1543675923) (lf 1135002771931029550) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 7896125303430559924288) (lf 2056381) (lf 2056381)) (node (lf 6376054815) (lf 1153012773601722382) (lf 6376054815) (lf 6376054815)) (lf 9445872513899808129212)) (node (node (lf 12819095703) (lf 109961766567966) (lf 12819095703) (lf 12819095703)) (node (lf 11953940559313576148996) (lf 140747891376140) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15369543845) (lf 1153049059096592422) (lf 15369543845) (lf 15369543845)) (lf 3359007)) (node (node (lf 7046766629) (lf 112163608428616) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1107975678689460260) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605) (lf 3514795))) (node (node (node (lf 4899282953) (lf 783715955829489692) (lf 4899282953) (lf 4899282953)) (node (lf 11363716799950764785684) (lf 9298077839840896450600) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14564384969) (lf 140754334679156) (lf 14564384969) (lf 14564384969)) (lf 69826975162455)) (node (node (lf 12147990677) (lf 918839882200670272) (lf 12147990677) (lf 12147990677)) (node (lf 4094074909) (lf 1130480481410842632) (lf 4094074909) (lf 4094074909)) (node (lf 1585320401457348688) (lf 8707800032884510294036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 17249067233)) (node (node (lf 417827) (lf 131952670539816) (lf 417827) (lf 417827)) (node (lf 126458200129670) (lf 1071941932995690510) (lf 126458200129670) (lf 126458200129670)) (node (lf 2023655) (lf 1153049061109858372) (lf 2023655) (lf 2023655)) (lf 3326247)) (node (node (lf 90068884478223274941366282) (lf 138553498501216) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663119) (lf 1130537658029604902) (lf 1663119) (lf 1663119)) (lf 140203907735787) (lf 3309933)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 1062952877763625100) (lf 9298077833243826683932) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1080987069898653896) (lf 972891879123910736) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 7584211053)) (node (node (lf 9887652997285959254020) (lf 963857187447791646) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282388631) (lf 7379517380278345973806) (lf 12282388631) (lf 12282388631)) (node (lf 1728715) (lf 8560172030501967134728) (lf 1728715) (lf 1728715)) (lf 2023641)) (node (node (lf 963870386419851398) (lf 1135024764781297750) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4228309039) (lf 1071941932593037320) (lf 4228309039) (lf 4228309039)) (node (lf 1876131) (lf 1153040261929697302) (lf 1876131) (lf 1876131)) (lf 3227907)) (node (node (lf 8412526040113556504708) (lf 123156980039726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 738675561106538518) (lf 14564270217) (lf 14564270217)) (node (lf 7449976939) (lf 9003056061838852423768) (lf 7449976939) (lf 7449976939)) (lf 3506497))) (node (node (node (lf 11074084997) (lf 11678277678) (lf 11074084997) (lf 11074084997)) (node (lf 3154485289) (lf 7527172388865490616350) (lf 3154485289) (lf 3154485289)) (node (lf 16443285653) (lf 1062968269717995608) (lf 16443285653) (lf 16443285653)) (lf 1153054011731837160)) (node (node (lf 9961448981879698046982) (lf 810742494416699427) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1581225) (lf 8855355988668131672116) (lf 1581225) (lf 1581225)) (node (lf 15101304989) (lf 9003074032256896827400) (lf 15101304989) (lf 15101304989)) (lf 2089211)) (node (node (lf 1269899) (lf 112160655638556) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 936833944040112140) (lf 175926223028284) (lf 175926223028284)) (node (lf 7852564549) (lf 1153040262869221412) (lf 7852564549) (lf 7852564549)) (lf 3211535)) (node (node (lf 8486322024707362447522) (lf 117659958689846) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 59928820162629) (lf 1130494776941264932) (lf 59928820162629) (lf 59928820162629)) (lf 139104396091627) (lf 3490135))) (node (node (node (lf 9597689991) (lf 15033172003) (lf 9597689991) (lf 9597689991)) (node (lf 7717969971) (lf 7527055300772736909352) (lf 7717969971) (lf 7717969971)) (node (lf 14564384919) (lf 1071986464089030764) (lf 14564384919) (lf 14564384919)) (lf 16443662517)) (node (node (lf 14161191059) (lf 918833285130903604) (lf 14161191059) (lf 14161191059)) (node (lf 1466539) (lf 8855401031261475225664) (lf 1466539) (lf 1466539)) (node (lf 17114603743) (lf 8707908115977032499214) (lf 17114603743) (lf 17114603743)) (lf 14093884496544365527102)) (node (node (lf 15100797085) (lf 131951999451166) (lf 15100797085) (lf 15100797085)) (node (lf 112713432342661) (lf 738675560569667598) (lf 112713432342661) (lf 112713432342661)) (node (lf 7986815079) (lf 8560226106682844512324) (lf 7986815079) (lf 7986815079)) (lf 3522847)) (node (node (lf 92919941079177) (lf 138551887888456) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132676) (lf 1130511269750145062) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9298240007368016167116) (lf 3228003))) (node (node (node (lf 92368171745412) (lf 918823944650850332) (lf 92368171745412) (lf 92368171745412)) (node (lf 12685058213) (lf 7379481350381815316524) (lf 12685058213) (lf 12685058213)) (node (lf 1843417) (lf 8707529810309797806088) (lf 1843417) (lf 1843417)) (lf 17114783987)) (node (node (lf 3691241495) (lf 1080969474624847936) (lf 3691241495) (lf 3691241495)) (node (lf 8389107741) (lf 698140414741495816) (lf 8389107741) (lf 8389107741)) (node (lf 15101305049) (lf 1153040261795479572) (lf 15101305049) (lf 15101305049)) (lf 141304358772929)) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 44535120437257) (lf 140747891392526) (lf 44535120437257) (lf 44535120437257)) (node (lf 13282160193960349040712) (lf 8560262142076933308496) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3244337)) (node (node (lf 11745452171) (lf 139654889193596) (lf 11745452171) (lf 11745452171)) (node (lf 1071978771065159822) (lf 140754334040102) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 16175194343) (lf 3342703))))) (node (node (node (node (node (lf 90119) (lf 3277173) (lf 90119) (lf 90119)) (node (lf 3020201997) (lf 6715389547731715719196) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192777) (lf 1044942876092203076) (lf 62128917192777) (lf 62128917192777)) (lf 17114718443)) (node (node (lf 109962438189188) (lf 1134992876326379548) (lf 109962438189188) (lf 109962438189188)) (node (lf 134702322458773) (lf 9371756731943835041836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007709) (lf 1153003977105915912) (lf 1007709) (lf 1007709)) (lf 17114783927)) (node (node (lf 47832447049751) (lf 1144019866924638272) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 1130494775062216712) (lf 12685058205) (lf 12685058205)) (node (lf 17248821457) (lf 9076536757075279380502) (lf 17248821457) (lf 17248821457)) (lf 141304224686273)) (node (node (lf 88255274414891845003001860) (lf 117659287601196) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933703852041) (lf 882790749048438804) (lf 48933703852041) (lf 48933703852041)) (node (lf 13282160193960214593576) (lf 1153040265822011472) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3408255) (lf 1409359877) (lf 1409359877)) (node (lf 7449468943) (lf 8855211861385427648542) (lf 7449468943) (lf 7449468943)) (node (lf 16309215443) (lf 1130533262801600592) (lf 16309215443) (lf 16309215443)) (lf 7584194665)) (node (node (lf 95118293049477) (lf 783718698635870248) (lf 95118293049477) (lf 95118293049477)) (node (lf 135801968320663) (lf 9371810776238875213870) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956932425629850) (lf 8560226073697495678984) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2007273)) (node (node (lf 5972860937) (lf 1144046255204073539) (lf 5972860937) (lf 5972860937)) (node (lf 8523341855) (lf 1130538755527983112) (lf 8523341855) (lf 8523341855)) (node (lf 1925283) (lf 8707610890496253411364) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 105565196386356) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119310502109321) (lf 936833944711200790) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930667) (lf 1153052360986968152) (lf 68727060930667) (lf 68727060930667)) (lf 3227973))) (node (node (node (lf 11074183301) (lf 12215148598) (lf 11074183301) (lf 11074183301)) (node (lf 7583834159) (lf 9298239963929923944478) (lf 7583834159) (lf 7583834159)) (node (lf 1098999269451923604) (lf 1130538760896692312) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 7986913395)) (node (node (lf 11745222795) (lf 1144008874291871788) (lf 11745222795) (lf 11745222795)) (node (lf 516123) (lf 9371810780636921724982) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 1153002877862707212) (lf 14832738461) (lf 14832738461)) (lf 14020088513050675216444)) (node (node (lf 121506572181645) (lf 139648446742556) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1062934733606715404) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8560226090190170095654) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 2751782949) (lf 109964048269376) (lf 2751782949) (lf 2751782949)) (node (lf 100344237589254090412032012) (lf 1044925283906158628) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307900154029) (lf 3490139))) (node (node (node (lf 11208351879) (lf 16912769148) (lf 11208351879) (lf 11208351879)) (node (lf 12282388627) (lf 9371756729744811786280) (lf 12282388627) (lf 12282388627)) (node (lf 16577650839) (lf 1130538762238869612) (lf 16577650839) (lf 16577650839)) (lf 2007269)) (node (node (lf 1946329107) (lf 918834384642531382) (lf 1946329107) (lf 1946329107)) (node (lf 2056347) (lf 9372081006510169096264) (lf 2056347) (lf 2056347)) (node (lf 2089183) (lf 8559964871516177481748) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)) (node (node (lf 123158188507292) (lf 98967321215016) (lf 123158188507292) (lf 123158188507292)) (node (lf 1761481) (lf 936833944174329870) (lf 1761481) (lf 1761481)) (node (lf 16040927463) (lf 8560262135479863541828) (lf 16040927463) (lf 16040927463)) (lf 3309861)) (node (node (lf 11342749833) (lf 138552156323916) (lf 11342749833) (lf 11342749833)) (node (lf 1712331) (lf 1044926383417786406) (lf 1712331) (lf 1712331)) (lf 9298240007367613317292) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3342711) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 7527082315773431414812) (lf 95119232770189) (lf 95119232770189)) (node (lf 16174948557) (lf 1071964473856475204) (lf 16174948557) (lf 16174948557)) (lf 140203773452463)) (node (node (lf 9597722763) (lf 783713201077731358) (lf 9597722763) (lf 9597722763)) (node (lf 65424633159703) (lf 8855337969871575646252) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 7674593206973476683784) (lf 1810643) (lf 1810643)) (lf 140204310323383)) (node (node (lf 100615985488007) (lf 963882476215304227) (lf 100615985488007) (lf 100615985488007)) (node (lf 16980091037) (lf 1130517864806744072) (lf 16980091037) (lf 16980091037)) (node (lf 942181) (lf 9076680872263355498518) (lf 942181) (lf 942181)) (lf 17248821441)) (node (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 14564270277) (lf 1044920335634071572) (lf 14564270277) (lf 14564270277)) (node (lf 15638241449) (lf 1153049061915164752) (lf 15638241449) (lf 15638241449)) (lf 3440955))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 131403384938639) (lf 9297942726354516951070) (lf 131403384938639) (lf 131403384938639)) (node (lf 16443400389) (lf 1130537660848177232) (lf 16443400389) (lf 16443400389)) (lf 141303419363565)) (node (node (lf 774704907278172292) (lf 963862690173468712) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1499317) (lf 8855355985369596788782) (lf 1499317) (lf 1499317)) (node (lf 6510321693) (lf 8560262102494514708488) (lf 6510321693) (lf 6510321693)) (lf 2105561)) (node (node (lf 237595) (lf 92369446043676) (lf 237595) (lf 237595)) (node (lf 12819292335) (lf 698139315498287116) (lf 12819292335) (lf 12819292335)) (node (lf 7315726437) (lf 7969930278730879074340) (lf 7315726437) (lf 7315726437)) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 123157382692916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560262142083443753096) (lf 1062934734277804054) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68727060930637) (lf 1153052362060709992) (lf 68727060930637) (lf 68727060930637)) (lf 3457357))) (node (node (node (lf 1105927) (lf 13422362659) (lf 1105927) (lf 1105927)) (node (lf 7583834153) (lf 7379472340983537303592) (lf 7583834153) (lf 7583834153)) (node (lf 12617996333166656897046) (lf 1130533264412213352) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 9224480056519836713138)) (node (node (lf 11745353871) (lf 900815593925050414) (lf 11745353871) (lf 11745353871)) (node (lf 1548467) (lf 9298077847537477845046) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1153040261258608652) (lf 8523620447) (lf 8523620447)) (lf 9445872513900345131228)) (node (node (lf 10551960982613777399830) (lf 98966650126366) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11953940561512800755778) (lf 1098963530625744908) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15906676901) (lf 9076770953051996094502) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 7046766631) (lf 131954281152576) (lf 7046766631) (lf 7046766631)) (node (lf 112713566560397) (lf 1071946881670430756) (lf 112713566560397) (lf 112713566560397)) (lf 139104396091597) (lf 3408225))) (node (node (node (lf 1368199) (lf 734173611149213724) (lf 1368199) (lf 1368199)) (node (lf 64324987297813) (lf 8855337967672552390696) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401673) (lf 1108016360619688046) (lf 5973401673) (lf 5973401673)) (lf 2023543)) (node (node (lf 10537312403) (lf 900825489529700416) (lf 10537312403) (lf 10537312403)) (node (lf 4362575901) (lf 9298239994716249522262) (lf 4362575901) (lf 4362575901)) (node (lf 12986944728738600517712) (lf 1153029266679037972) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002337)) (node (node (lf 303139) (lf 112161460944936) (lf 303139) (lf 303139)) (node (lf 1892567) (lf 1130531059349127182) (lf 1892567) (lf 1892567)) (node (lf 16577847527) (lf 1153040265016705092) (lf 16577847527) (lf 16577847527)) (lf 3227943)) (node (node (lf 1044928033423917192) (lf 138552827412566) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712271) (lf 1071947981182058534) (lf 1712271) (lf 1712271)) (lf 69826438324271) (lf 3342697)))) (node (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 9371846795140289593372) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579145) (lf 1130538759554515012) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 24740957888523) (lf 900806791725080606) (lf 24740957888523) (lf 24740957888523)) (node (lf 11437512780695877238806) (lf 7527082325669036064814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1827027) (lf 1153012773199069192) (lf 1827027) (lf 1827027)) (lf 17249001705)) (node (node (lf 963857191810515078) (lf 1144026466477916236) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4362592303) (lf 1130531058946473992) (lf 4362592303) (lf 4362592303)) (node (lf 1892581) (lf 1153035863883120662) (lf 1892581) (lf 1892581)) (lf 3187075)) (node (node (lf 8412526040113757855906) (lf 109962840309806) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15638077641) (lf 1130534358286712852) (lf 15638077641) (lf 15638077641)) (node (lf 15638012073) (lf 1153051260938453072) (lf 15638012073) (lf 15638012073)) (lf 3375425))) (node (node (node (lf 4630814725) (lf 11275624488) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 7527091324072197799966) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449493) (lf 140754334384208) (lf 16443449493) (lf 16443449493)) (lf 132507057856721)) (node (node (lf 7527046286980775231620) (lf 783720896249823267) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953493673) (lf 7527136372163099492404) (lf 12953493673) (lf 12953493673)) (node (lf 1843421) (lf 8707908112678497615880) (lf 1843421) (lf 1843421)) (lf 1024123)) (node (node (lf 1286299) (lf 100066027552796) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 747682759690207244) (lf 17114325167) (lf 17114325167)) (node (lf 7852630117) (lf 9002947946860493013028) (lf 7852630117) (lf 7852630117)) (lf 3195149)) (node (node (lf 100617059360903) (lf 105565330604086) (lf 100617059360903) (lf 100617059360903)) (node (lf 1925323) (lf 140747891458070) (lf 1925323) (lf 1925323)) (node (lf 68726792429613) (lf 1153056760375722092) (lf 68726792429613) (lf 68726792429613)) (lf 3359063))) (node (node (node (lf 1543626759) (lf 13690830915) (lf 1543626759) (lf 1543626759)) (node (lf 1369155863667114024) (lf 6641611585233067819048) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 14564384979) (lf 1130538761970434152) (lf 14564384979) (lf 14564384979)) (lf 1675403390463279156)) (node (node (lf 3422724115) (lf 1144009973803499566) (lf 3422724115) (lf 3422724115)) (node (lf 1564843) (lf 8855355995265201438784) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 8707800029585975410702) (lf 8523603999) (lf 8523603999)) (lf 9335178535360133824700)) (node (node (lf 12819095695) (lf 112160789856286) (lf 12819095695) (lf 12819095695)) (node (lf 11953940561512599404548) (lf 140754333827084) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003074085041038983332) (lf 9076861025044543668262) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408159)) (node (node (lf 57727112224777) (lf 117661166649416) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 140748495478820) (lf 130306155323533) (lf 130306155323533)) (lf 139104127590573) (lf 3539297))) (node (node (node (lf 9740205152082650513412) (lf 864780749122306076) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170917) (lf 9371864816135868874792) (lf 12148170917) (lf 12148170917)) (node (lf 1777879) (lf 140754334695542) (lf 1777879) (lf 1777879)) (lf 69826975162423)) (node (node (lf 810733704834072708) (lf 963875884313002048) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107765) (lf 698136016694919176) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457315920) (lf 9076734914359372414996) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17249067201)) (node (node (lf 1351843) (lf 138549740404776) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 1130534357884059662) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 9076861041537218084932) (lf 16577781927) (lf 16577781927)) (lf 3195179)) (node (node (lf 11745468587) (lf 139653010145376) (lf 11745468587) (lf 11745468587)) (node (lf 1958111) (lf 1107976778201088038) (lf 1958111) (lf 1958111)) (lf 16175194347) (lf 3162479)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 9371864809538799108124) (lf 1433647) (lf 1433647)) (node (lf 1728595) (lf 1130522267685158992) (lf 1728595) (lf 1728595)) (lf 62129856913489)) (node (node (lf 9887797121270128132100) (lf 1134996726899245086) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12819292327) (lf 7527091332868290822190) (lf 12819292327) (lf 12819292327)) (node (lf 2056403) (lf 8707745983091911983112) (lf 2056403) (lf 2056403)) (lf 17248985321)) (node (node (lf 7896026205551422750854) (lf 1135024762163740739) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4228309023) (lf 1130534357481406472) (lf 4228309023) (lf 4228309023)) (node (lf 1925351) (lf 8707908120375079010326) (lf 1925351) (lf 1925351)) (lf 3293443)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 15638012041) (lf 747682760361295894) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1153049062452035672) (lf 16040960235) (lf 16040960235)) (lf 3522881))) (node (node (node (lf 13221568645) (lf 11677491246) (lf 13221568645) (lf 13221568645)) (node (lf 4362461229) (lf 8855337962174994251806) (lf 4362461229) (lf 4362461229)) (node (lf 1098999269854691524) (lf 1130533263338471512) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 1085498367919587536)) (node (node (lf 1215997189164187654) (lf 819749694678155308) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 105565331554472) (lf 9298077846437966217268) (lf 105565331554472) (lf 105565331554472)) (node (lf 1810637) (lf 9076861008551869251592) (lf 1810637) (lf 1810637)) (lf 2056435)) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 1130517865075179532) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 8707908128071660404772) (lf 7852564517) (lf 7852564517)) (lf 3244303)) (node (node (lf 8486285992611741450374) (lf 123157516910646) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535388872717) (lf 882795697320525860) (lf 44535388872717) (lf 44535388872717)) (lf 132507057873101) (lf 3539287))) (node (node (node (lf 10134560903) (lf 15033720928) (lf 10134560903) (lf 10134560903)) (node (lf 92487031301390908245950482) (lf 7895990182247599030312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16577650899) (lf 1130534364192292972) (lf 16577650899) (lf 16577650899)) (lf 16980549875)) (node (node (lf 12013723795) (lf 1080962874132160564) (lf 12013723795) (lf 12013723795)) (node (lf 1466523) (lf 9371909865326282195008) (lf 1466523) (lf 1466523)) (node (lf 15101321375) (lf 9076861011850404134926) (lf 15101321375) (lf 15101321375)) (lf 141304358953199)) (node (node (lf 15101075615) (lf 138549069316126) (lf 15101075615) (lf 15101075615)) (node (lf 15369609413) (lf 1130493675953225742) (lf 15369609413) (lf 15369609413)) (node (lf 7047274535) (lf 8707800059272789360708) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 128104447402149) (lf 139651399532616) (lf 128104447402149) (lf 128104447402149)) (node (lf 8117504253868195217548) (lf 936839992360697894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298240007368016167084) (lf 3260771))) (node (node (node (lf 109960357789828) (lf 918820090991370268) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685058197) (lf 7527055302971760164908) (lf 12685058197) (lf 12685058197)) (node (lf 1777865) (lf 1153002877594271752) (lf 1777865) (lf 1777865)) (lf 16577880279)) (node (node (lf 5838725143) (lf 1080969471201927232) (lf 5838725143) (lf 5838725143)) (node (lf 12953559213) (lf 1130485978969063432) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 8707908119275567382548) (lf 15101305041) (lf 15101305041)) (lf 17249050865)) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 140754333843470) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282160193960349040680) (lf 8707836094666878156880) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3277107)) (node (node (lf 15772016811) (lf 6715326497336932417564) (lf 15772016811) (lf 15772016811)) (node (lf 1712209) (lf 936856485035114564) (lf 1712209) (lf 1712209)) (lf 132507192058031) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p30210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184c72a446388c63c0a75cc06d1d713cee1fc84a69e7301b423383749e6f089477e4f3580920d9421d8f309cb3133c72c4f338676058a3f8c8150fe13cc61d884a69e5f204c39d47f990161fe2796c20b0a720f0c7854f2b9d0a094a12ac17104a93ca601d80828ffb17cc3ba87950ff933260a981168e7f088c0d5876f10161cfc05f808b19913c9e78d8cea99933c3c6644f25807e01fa3c5c8250f160b2a1f2c4bf07c93bae0b881cd1dd53c8e26d85089e4307140424f1f8a86167c31685e09e3b05e47024f1b807601fa224cebd017d1116222848f08913c5e0918f169e3307b40424f1799d63c5601d807c9e2700e403e425583560954742ce850ed53c4616882309e1f00e403f4f05808a3c1215bc2b702c509e613f827905d13c361d883fc9e1716742dd4dbd8b3a36f2784c14502c53ae62b5839b1d713c1e2a1804507223c161ed83649e07117c2534f0189c2129a725c34706a915a62b4839b1c953bce33e852a9a633bcc6984eff872216623edc8150fb614520e0c1790381202640988089dfb34d41fd8cd29df7167c2f04ef9854a070277bc3471deb00ac1aa4ef38d5a34ea778c74d0ead3a3e74787a49ddf00ac76e4eed82e2159414781ac9ca715b47294eeb844606aa774c1251a093b9e0d58ed19da21dd2772c12719d53b5e40a8ed69dc71abc69d45258a4a1852770c52f0b053b7e11281aa9dbb0d1c29e83549db710842344ed987f634d276bc7a506a93b5602081451d3d3b4e1478eb49da31e543f7857e9d9f00a40128cc89d33010400d80911d320ba2766c7cb0e653b2e02f80829d9315d4763c06306e93b1601c8ea69d6b05c475a4ec3807a018c0414ec18236004403f4ebf82e2088c0d580bd1d7b1dbc75dc80b0e7d3ae622e83749d6f004400681149d6b157c02d81ac9c9b07b41d680849c231a1434380169c0b01bc702411d89ce18043704119866e384200bc11d002e04622f3c6871c99178e06c80f68a33179c28c85e29d67105425c83e49d6315540ce4eaf8862129a756c5170a3218526c0cd811afa18646bf4eab8f2a1fba0c2c16f005e08340c24ea9811e0342753c08f01653a9606c808f0041385e1948e168f270b2c3d087929d470a54414878790221e1a750c0ef1c713a7e04780b09d3b04f409b80b09d37108c3274803902a200a74cc27901ed07e60bd81f900413a5e00c852a8ecb1d94403c7fb100d3a5616982e304253a4e0bc85730a553a463cf872c8ec301dc3b08e8f902a1cba746c7e90efb202c3be4e8b8b023a260d58e878f3e1f92742c8130ef120660fb82308c9b14ac35f864d094d1c8e40c87231d071f3c2794e8185de0cf21a9c34706a539fe24a84a507bd39f60b781848d8b1adc3624e7b80be01fa73cc3470a660dec1a94e77885e129a73ac53306fe160a05cc66d0da502d627583390dcd003e05a800f017139ce25f835907bd39c6098831f01fa053a737c65f0a5539b617d85b90d9139ae3e987d50f391b5635e832d09ba1bf4372856f060612ec36a8e698b3e1c6a732c4dd1cc9399e35d84c10cc61b5a732c6bd0dfa398e19686e69cc3114472fc7250eb1397626286d48e371aec36986d50c92152c295408782ee00f42a9828303ce066a042c087001a021238cc00b0e361c6272dc6bd0cfa1b9424b864e9cb313d436e8e5790461f323a4c8110e91395619b86e89ca705e415181e303813946310855b0b09393e29a81849c9b0ccc3714e4b88b60dd2724c42f0872129a287c67b0a1e160a723c16b097a058a722c26905d1390e25f83e09c830e5c71fc56b06e938f6282816a9c77036408d46e98d7a1ba271cc1770096008271bc421094d38d625f84a69c6707dc10947f790261fda718c3e707d611842534e2f96ee2dd42534e2d8aaa012c1b247a98f961ea2715c8150ec138a622e839506e91da606d82e88e431c843b44093827a024a712c4b9076210341ef4e1d87de38923aace1d0ea9389e2f482369c4b0fb411b4e238aee07020e1c1790385388606c81149c3f033c11b4e1d904a1f3270dc0f301de008270cc0cf1c2f07dc11b4e15897e1102709c7bd09e9384635e84e70c261b9a707c1790af2070a706c4b9082a0f7a39cc80b0e711fce40587f29c1712e41ef4e098d761b52703c8150f4938162bc81c08013002400085390b760d4c3f9880b0f4d1ede41287b69c071d343e747bd9b8e1f3a3ddc7d50f791c9639287ba9c031ea43e587669bff0bfc6f64dfd8f0620443a74dbd8a2a36f43d146e38d7a1b8a6fdc7a5102a1f9a6fcc247132d37de0fb82329beb1c9c40f4df3812a16946f64ddb85f2376a6f8c823102d37be0bd817d05d137b60fb82189bd7374c4ed4de98d760c342ed86d69b9b1adc6e64de7862a373a6f2cdd10679378e3cc874d90361d326f0c1891bbf0c14109478190361e026eec0e50ca2110a6edc4b50b621b226ecc2611baf07dc18282e89bab04bc25a81409ba709344c14dd19b8e1e62395c72b0f6e11426e7c25b0529373625a86c68fb31d7c3cfc8130ed51ca6394879e8e2f1c5c3ec85149b9703640104dc98842110a6e3c81b103137163cb8dc3904a1d526e0c82b0eb71f543ad4823904a208a6dfc305042936f640987d88ea3208c41287968e4f1c9c3a84dbb825e12bc177814089f304c42688319029d13de27c848309ed36e62d182e3094d) (ReplayFast.packedGroup 6 0x34e67438d2e9a6f34bc29980351a6b1f9c699ce071c9534c602c82230abe06aa697c5330b0134ae2b883749a4b18ac3118d409a0b3af40d34825877e39e21a8c02d077e0d4240dc54d06c9205605f8ebd0355204e2b981be902315e41ba480d80b23afa405c0411ea51ffe2af8e8a8ff7157c74447e38d8236e23f0c0511e7d1f7e30e8f2c8fbb015477547d582de393a3e9c6b71cd902e635d80b88dab1b547324141825e05020a6c1310299054609881508d971adc365418382de060a0c3c16f030d050e0978142869f0d1c1a74351868e0d421abc34706ad053e098814e835f05c40d741a782e2069a0d5c171035506a60b881a88db71ae436d47cb8d6e376a363c6b70d8d1b2635b86c88dbb1ae436e47a186fe3d523aec7a10eb91d4e3d087528f1b1f543c647c98faa1f4a3d8c7d50f611c7e3e5871e8e831f2c3a047af8ffe1eba3c1c8110f051dfe40d877e8e3b206c38e478f904a1e3a3c2c8250f09097e3fd825e8f8f1fec40647b590161ed20fac81503e91cde40a87368e2b204c38a45158fc614523e2c7e10a291f0e3ef85148f831f7428a448b8f92122a3c8c7c509151e3e3e0848a8f1b1f1c245477f8f86122a165c79105951dde3c782ca8e3b1e34165425f8efe097a0fac77703e9002e38e800a8e2b1c54005471f8e3e002a675c1771d61334e35f8e9a830b14ec0c2411d8d7a04725e1c6bb1cb9203e35e8e628f4b01b471440e38276038a327c6bf0c9d1b8635e86e08dcb1af437246e78d7a1b9a0dfc179037d06f60bc81bc829304dc0a4419d82ee06720cdc1770335065e0bb8196833305dc0cc41bb82f206ea2d1c6c10b451b4e35d86d28da31aec36846cf8d761b3a135c17d04d506560bb819482b304e40ac46d78d761b5a3bac2fd1b990a9e03582a68ed7139c72a450f8aea3ce221cc06b1ca502d635e80b4843b01bc70741ad898a37a2084c3d506c9018613f80610f2a349469881cf1a6209fc08483931a560e7469783771a4a157c030880f1cea33ac3f280d910261dac698855f02e209fc030805f06ce087408b81ad02a6016466941099a4a09fc7908d310abe05c413f806100be0424697850f08ba0dd476085710516341469a41099a62157c08483fb1a6a3b8c695837f1cea1f9c40a87a50eea000474441099a62157c13f806100be334c21c846108ca0424695837f101e3c9a21cccd300b234c42af827f00c2017c1ba8bc30ae2143469a82230c421ff47a2410980b210e4698855f02e2088c0848ee69a0b08943108ed103512f0e13f806100be0dd42b88d351a62157c6698059039e18847688f44978314342f947ef8cc61c4a21ccbc104fe34c45e185310a6634dc21c8d2a8f2b07847a0477586aa34c210ec27f072634ac1ce8d2f06ee0d9c698855f051609fc030805f0236004406c8ceb1e92203a10bc21705a208723b8c49107f910e601f855106ca10e42178f308e7f181431f410984fe00fc5e08d311786189c3108d331a6a15341f98e3506c9018613f80611a5e04240f0839d0109018613f810903c2018478b8d048213341469281091a5e048c6758d3100b6073c0848d2f0abe05c43b88cd3044606ac3ba87950fde1cfc13f8d31072639d4695477184fe00ec0318d310abe01fc1bb83931a5614cc7458ed88e8718642be473f9a62073c13f805b00c6157c0b8873e821309fc02d80631a620e747a78d39051e073c75a87750ee21e543fd87ef0e863d7469d8f2701aa04240a583451c793d7669881cf04fe0e7428780630abe112c1ba85711a6a3d6e310857e9eb300fc1c980829eaf022c05f4f55806a0d527a9c14501ee006c0574e8b839e3a2a7a8c1e101093d3e1ce845b1d913d362cf85dc9e97052c0b5415582aa04527a4c1c500f93c162a68f049bb30cbc6ec450f8a1e34c27a1c06103c23aba77cc7950ee93bd619a816a9dd30a6c1744e89839e05c472882251d113b961d883e09dc709fc01f8ed780ba01fa745c171044a18847454ecb9d0e16021d3c03f074e3b2a711c11b002201f2407c035101e39d2153c179054e388a757c1791df10d561a3853306a93a6621d8eae991305c411581aa901f1f9c1a385331dad1cd61a385331de91cce0b881ac8a1f14c469b8533086634aa13fcc891a620764771838b1dca112c13f8f430e6a34942af81251a0a01b42338d390e66049c675850f051638840a5815319a63afc39dc00300ed143e2af8171035a1dd43ca87ef101e143a39acf411dd109fe6448ee31dca34c41c581d90af62f0c5e081ef02f201bc0928d0508ce0a8c69c8e0f0aba087c0938ceb01b238840a5815502a6334c028873500ee008c7678021028a3a6413f85e28e6b34c439a872d0f2a204c3f7873b1cea02f469580890092008279bc14501ed3b966988c891dc60e2c0ec8ee51e8604946828f411a4a157c79b87750f2a1fbc0938ceb1cea160c6958531087a34da7a0c1791e813cde698855f02e207640d58f3f1e6d3b966988c891dc615ec0f7806f024a34141518e3b1dc93bf606380208e6734c40ec87350e661e543e587ef0ee6394479f8efc9e8f12dc2844ee39dc634ba7a2c5790ae2349469a8edf82e23b7a7a1c0551e8605e46924e0582f20a947024f4380aa014c6928d051e830a8c7024f3f8abe3baa79ec5330ab618842c04ef98aee3be2781c5a1094d3aae75587349cab)) (q (ReplayFast.packedGroup 6 0x1dc02980551a46204c6ab41478a62119206ec05d197e010c0bb8fb719be01a4047802101b2348c02980031d8a01dc39887b501ba3dec6d68db318ce31941f78f3b1b2a051c30f840907763a7a7dbc0430006017465f80511b663dec6d6855b1d8a188411380770e623b343be87ed04a634bc2c082011aee14c467582871b690fe61158f6e8007017465f8c6718ca000400180290056009c6a28d771a0615547da83f919be36cc7bd8dad1b2a187c2ad8ec50c7e20544ba81db1aad0fe61fa83f91d313ed61c681089f67051406c8fb1850203da7d7c5411c953eb62a383a3021301140844fab87921e463d787909f53081c1294fa78a7e3de27bec05d197e0e1c1be8f7d1b413cee1fa8f3a9dbf158c76f4f9f86ee3e9402e8cbf1eea340c0208fa31a8a3e9c6bb84351b420e1c2a38f9e9f4f3dd46818541030e39f4136880b8402202a7d2c05d197e008c01480271a8a340c7d1c1e90a923e86140819a9f3f04246ca4f9d8ac61f727cdc3bb1f3315041a94f958ac600947ca4f978a8236e21d9c3b30b453e561158f8780ee3a440d54ec59f0e3b127c9c6b1070236827c3cf871b5a017465f81cd03a6355c6a28439008e3e361d38d229eeb017465f81271ee90eb602e83ad197d3e1e02e81d9197d3e161c883649ef71ab46db4f778af206fa762c05d197e3b146a281d7039236b46ab84391a46017465f81251eeb1ac46d04ec580ba32fc76281cd1aad3b160e2805d197e07646d685490872066c69183ad85020e9e0908d0280bb01741d38063073a3c3a1d3c3ad038a07846ab83a71a46016c0f68dad0abe079c6a28cd1005e081c3ea875f0f3e3a247ba47a7873a020a1d6cec501090e9e668805d1eee0e9c6bb8f7b06ee0ea41d68d950f4e36b27bfc7b508113dee6688f7701090f961ff83bf07ca29427bbc1c503ce07b40f08d451b5a355c29a82071ef21d7c3b1879f0efa34c466f83ef1b2a18ac7bb82529e4301647904f79805e081c73e4f7583563ddc66f4f2181162052780c4351a053bae2a9819a9d8b0e7402e4e8d84a63a342c34ea58a92066273dce2b0fce16026e5c4211e011eae25f8ee48e431eac390818688cb10f46da405d80ba017c6d08dcb004600fc01e80391aee351466882071cf63a946d68e3f08c2119479082070a82319c6328f891cfa0de47bd87630ece365466f877d0f520f9c1f68357094e36cc1dd8227096e094c30b841c9d4b07541bf8f889cf70ddc1cf8f8903aa36b26e5c05d1b423dd466f8dcb038a3baa6e5c05f1d4a355c73d837707260e7c1cc8d771b5a3654299855f0c56160469d87e719a2381c0478ec50f42351468181771b953a9602f807f02f2017c1bb8393073e0e646bb8dad1b2a18ac2c387e71c0e1e844128d031d4a33427bac05d017639ec1cf8dad1eea1e546ab480d80b2088c2af825480fb18ac3108f7f1b2901764068cd10072018c02e8dad073e01fa02ec06300ba2034668803900fa355c03f8f7586ee3dd203ec063101a334401c81e100f901764068cd10072017403e880d19a23e147c9837703ce35140e28393073e35dc6d68f790abe3b127c2c80d19a201747874f77844a3dda406cd231b42203466f8f8500ba3e1a7c4c5411cfa38047254f7b86f23dea7c2c80d19be017404a8f8507260e7c1cc8d771b5a36541f2862b077e27944b7863f039e08bc6ab4f85838a0ddc0f08d5703ce07b46a28dad005e081c29a855f0faa38ac3f38581073218ac6ca480d9b42022c7c48f8d02963e140318f15038a20347c9c1e11aad2036406855f073e36b27c2cf851a453e460e081bf033637640cc4f8d9f12022c69180571f193e3e2aa819a9f1b02541c9839f073235dc6d68d9507ca0d1c01883bf104a214c4ab87a301f703ec38a4f8b847e266a7c4cd231b42018c7c3c07f00763e160918d029f0715540cc4f81873e02127bac39307323dd27bfc3ed1b653df621a8d769ef70fbc6ca4ec5806e14d42c087e71c0e38ac1a98e7d077608047624f798732365430f8f7787f636ca7bacd951aee073c69c8cde9ee700dc7254d398abe34e27b8c377071e0e546bb8d950c3e34ba7b7c55f03a206aa7b6c5d30c7d204e0bc85791ec23db40e1422f845e204a7b6c021021603427b0c1b1019e005a69dcd3b10491e9e1df88250f4e1ed431584088fd713cc3bf87ce8a1b14347b047c78cf61f1c3f54f6b83fe14aa7b4c497093a0ff27b3c33b1e953d966fd85869ec7038c0104f61844e17ca7afc51f0bb93d7627481589eab20941df8e3c9ea737ec2be4f4f89da05aa7a2c55f039e2052714c1cf1c513cfe031807c9e730ef473c4e3d9c7a1022796c4bf1e4f0ec41ee4f1789da0592775c05f00f93b9e2a685dc9dc714bc312857c853b0a7408d4285850a10fa76cc78f0e9534e6698862b1a7138a6698862b0f3e38a2760c5330b053afe25c83dc9d7b0ec473948258062209275ac62b0b0d3ac66fd834e8e7b1cf405f4e9b8a661ffa745c4e906620562744c2230355002e00580be9cdb00fc682c54706c9030668280c0902b088c40a4e65807e398e031807e806b00d476e4e5d84c6038a72ac50b06a5002e75d800a9ca7110424e83de9c9f0ec41ef4e3d8f6a1e9a714c7e50b0f161c28585849c1f18ac5374de980c638fa6edc4eb02b137361da80929b730efc1a94d418d4a111a69dcdfb1a5d) (ReplayFast.packedGroup 6 0x3f2625d8fc88aef15dc0de4fd18bda3f3e19384d70db93f361dc80929f97153c0cc4fc98e123822292c5210a493f1e25886c89f8b02ec71341bb80d606ea7e1c54f032d3f0634386e49f7f1ae435b8ae69f7b0c3c7044fbb89621f4a7dcc70101713ede2f486dc8f8b1c7c3e24fb38b9a17042954fa586361b6a40ec81d08a13e8e25d830d09ba1bbc1998e090dca1b9c2e28efe8e0b0c343824f9f8bda1b727c9c6631ef93e463c6881e9f1b110c24e83e09efb0c3438084bb0da51ec63d883c49ef71e1c3ac470589761c127bac57303793bfe2b7871a9d8b208c36e4db784ce109407147058e0a36da760c2131bd3153c0cd429383420a4a6dbc5d11c1136d640f87c909dd36b607581409b4319e436d4d9584b61e2a3c8c791078935de6bb8128903b1eec41547b18f62207a3d7c553032d0f2640e87af079135de3a687469aaf012440d4d45808e0652691c1b10461337e2a4819699a315047bc4cbf873e37a202ec5471dfd000e00183fb00b9319e28581aa8a1b036c13543f780521d8478043a78abe14d41aac62b0b0108be26e86e4828f15541d0810880fb019c117405d80ba32fc03e8d57074e051c0e483f7008e35120a3c35500ba32fc66f8051028e35dc01580771d9a1fb4633850d1d8236b2286c05d197e337c0288355028e35dc01580770e5e381c2864c6786aa017465f8cdf00a2051c6bb802b00ee1cbc703850b1c95143602e8cbf00561a9c76e8db486ab051c6bb800300ba32fc1be83548877022c0d380bd02061c620a3c3a700920fdc0a384351b410fde1d3807d1aae017465f81c903a235147d18dac828f10ec66883a707ee36b47d68d951efa051a1fbc05d197e0e2c0a3c147087633441d3804900ba32fc66f805100ee04940148d231f6635120a3c05d197e3b343f683f71b5a0e2c0a343f7887633441d380490006319c63285471f0a0f3c1fb8e9888770e9c03e8d5719be017465f843b1b5a07442af843d1b6a14c46db8da1071614326dbc435074d051e03e8d570abe017465f81d1074e051c2c1443b8a8e0e9c0248f8507620e9c2a3804908763e14001809507da0f82681c0270702392a1d3cd031eea36b403e8d5700ba32fc0e8802719be01440018d310ee63b3403b8121024e0e246918da11b2a15c43d2407d80ba32fc03e8dad0872348c1d3807d1b5a10e402e8cbf1ee235140e98db71d8a35da7b8c0471f453b16691805d197e10d40928da09b6f01f46d68fa500ba32fc66f80511b6e1d9c7668f9300ed36de03e8dad0d4e36d429f8fa500ba32fc66f80511ef233447cf8ea8901715047b9464b8c9609aa1d6c55500963e4203ec07d000615cc224805d197e3e3403e80030ae60eb4224c06b054607021d6c44900fa017465f8cdf00a2348c6db83ad1016008c014802b1a8a3e3c6bb480b80ba32fc66f80510892348c6db83ad03b201dc3978e2b1d8a351478087d510163342762c44900ba32fc66f805103b201dc3978e0700fa348c6db83ad1b6a14c4023819b0aaa392c6bb43ad9b6a14c402e8cbf03b209b47b8872f1c563b140c383ac9d8b01747628cbe9ee3017465f80771d8b00a41d6c3ad1a890a1e0238553050e066a6dbc6a31b6d01f6224805d197e337c02881d900fa3b146bb4f6193b60d9c4f6407d80ba32fc66f80510892017465f81d91ec201dc76687ed00fa161a7b0c44900ba32fc0ec8029004a351466885551f6a36543158e7b038a017465f80770052076c6a24449800601742248cbe9e0314d47bc4ec5805614cc754c0771a6734cc3974e7b9d9a1fb42c34db38efa094a224c38906ab0fb46ca40039ef636b46d98ec508920d546a2800319a2204e29a855b0c4239ec7bc450d90260f46012805100ed0d561e88ecd0fda11247bd8dad1d8a36cc2c3861f06aa36521f5c1db1e810f461e88d230892000c6688db31ef636b42ad8ec500ba32fc1f5804f00aa01446ab8cdf07de365430f8d3b1aee16146d081530a19161622e838f1021143602e8cbf024e340c1518e2087d7112402e8cbf000633440128ec500ed0f46224805d197e000c66880251d8a014c03b84491b663dec6d6855b1d8a3b343f683d11b2a187c2c243d18a1a35141aac3551aee0e341e843558e5e381c224805d197e000c66880251ef60d546d643d19ef636b46d98ecd0fda11242ad8ec51c5a0f441e585831ef636b46338c650a6236d421783ea8a1b3dec6d6853500ba32fc0298449000633440128ec508b301dc3978e2b1ef1112622484591a450fae1f584a68893000c6688f7b1b5a017465f83891b2a0e2c6d08db30f4a15e41f78d5719be0154115808b08920fe222ccf7b1b5a017465f838b1b420e0c6bb81211e01115e22c8457094d000e7bd8dad00ba32fc001838907160e0c6ca8da11aee3ed428b84350f4a3e3206ec3bb06a5000e7bd8dad01ba351429a8db30ab63b14286800310273b343f685828a1b017465f804f00a601540288d231aae337c7bd8dad1d8a36cc0a98ea907de18fc310897513b60d9c7b0400380063b1402e8077197d119602081450bc609b43908e4a81bb000c762805d197e037466f805100ee037466f8db31ef636b42ad8ec50e5a3b343fb87ed0c4214342c040dd8086023c06e8d03000636cc7bd8dad07de365430f80690ab63b1402e8cbf0c7e25d44ed8367024e36847b887ed1d9a))) (q (q (ReplayFast.packedGroup 6 0x4024599853904a639f4462ce2b0ef5061630e820b04a61dec3f88e2b0fbe0614398c731009600fc5804731961200f45df4357894a12545a58b1d041600fc1f1902f181d002617182d902d208cc11b821f201e008c004900906ae14ec73e87630efa094c30e862914fd002617182d902d208cc11b900f05a60864252813b092a04f471c83e3008e04f409d8e39043e008c09c8009118a18743988a0b0416094c3bd87f10fbe3ade5c3812117462df61518eb68e63187409e813b1c7201dc39787311c0e1df4129820b16762cbc29c8d031dba2d045a790050d4a2d0a462c21f1696303c10583c314a2077c628862707063a32004c13d027638e4462813d027638e45be805307d618742ce8b311746082c1e1800896fb014c1f58bb0918b001c50588c5181e0df453fc3ef1851282e59d837d07de2cf2462c61d0416094c3bd8737013e1c7e1f7901686af40245998bcf0c3a094c3bd87f10fbe2efc128c049170204ec09c8121173a0636151811482d3403c16982e30432063480483570c3a09440b48b010e3e23147428bba918b063412881690e3e29fc16982e30432403c1ab900912c615e40e181e300462c045e382a3173a014c4628077070604845df804917012316297861d0b3a1cbc39887f10efa16ec81883c116ba0fbc030471f9602071480a81d9037e15b45e3416984a206340b481c5202a074c0ea81bf0ada2c520b4ca7f04a20b4c1718219201e06341ab861d201204f409c81850ec61df4818816901a22bda0b4ca7f05a60b8c10c900f031a0d5c2ce90090c3a14ec0c287630fe616ec1e0877d20621f7c3b3813d0272094c12b8225204e40cc0b79009201e008c16982e3043204dc0248169171615e40df8b7d1416026438f83770722204c610471f918a04dc5058a8f01ce01cc38f4b7d83c618fa0b4c13d0272034419d8137027205a42838b7ca04f04f409c80d116c129fe12882d305c60864807818d06ae40240118b3315e614ec0e98e7d0ebe1e7c53f9027166e015476f50278c3a2ccc29d802303a639f471587e7204e078c5a150278ab616041c1838b16762d04024858520472cbc0908b3094ff0b4c1718219027a04e48118a4a84a30b4c1718219201e06341ab900914fe2ccc12881c503aa071c5a19027166d094629d861d004604dc09c8e7d0ec61df48088b2d044e3ccc1284a7f892a1294807803f07c60b4c1718219031a0d5c30e9009027a04e48148a7f030a1d8c3f9877d0fbe40c4819c0d116c540c6113825294ff00fc09e8139177e0f0c53f822701a22d72814c03f205240bc5df5029838a00fc0ea81c7130a0f0c603902717b50d5e80484a5092a2d2c5e7835720622c7401f83e3181e0f0c52881d5038e40a2818c35703a6258a1abc53b1696129424a81c5030a1d9c3d48357007e012458e8b9520060f84614902d87822612801c13b026e04e4093812118822ec428181150562059a1abcb4b0046303c1e18356831b403c16982e30432129409d8137092a04f471c803d008e0f8c8018c0f16962c745ca83c304162824816818d01d62a0a816ca51039a0764814cbef18a2409e2b681bea0071254252813d027638e41f1900f007a0b4c17182190b3a1874814902d15e6409c59b81bf0ab215b45a181d92005409e0e69026a05b082c816902f87862612816c20b161240b45ed81bf0ada301c0ec8962a05b08940e68a4aa053187401e813d027638e401181c52052082c8168b0903b62f6c742c2250ac601541298e85035540b61e185390fbe40ae3fa87a906ad40a60e2861d0b3a00f45799027166e077c5a1855b2005409e112856300aa1ff63fe81aaa01f407c80782d305c6086409d82d9027a409c8068232a04f40248059011027604f48069020a047089c0688b2ca013408c8048b46a047081c1058bcaa0434084113822317dd4086252849b092a12845b082251c5d404609e813901a1403e80f82d905a60b8c10c900f07f608c4808813b027a408c8108020a04b2f6c1118b62a0472cdc5968b3304460824805502185a60b8c10c9011041620e280fc13b027a406a80ece9100ed406e0bb8020a0330c6419e5017a02e0f041de8b3aa02f2cf41e18bfea02b40540e381d3160940565dd81cd1601404e80981d5039e2eea809cbc7038e2f9a808c2d305c6086409d813d00422d1c0bb8bcb040e20e2807c13b027a40360bc8020a01704ec09e88b9004140261048b32a00b05e409d813d200a07645799007807a0082802c13d0276156c0bc8021200704f409d8e39167600f40238af3165e0e0c69b5001898202e618480b8875b15e403783ac832f0a0c0cb4fff8136050a2dfc5bf0b9614aa7fec54d0a9610fa7fdc4ad1ff337943644fbd8dfe3ef27fbc4e50d16044c2344ff58dfe0c3c2648fdf1c1219647f34ff38f0e1e6a7f8c17b02f208c27f7c4af1b593fb626786b9025e12bc3bf4feb884211d42204fe983fa08da7f3c5c90b7a14aa56fc4cd099e2b7a73bc30f09921aec2e7840f07621b5c73b83dc9fcb02a40a447558eaa13ca7f1c40f1e193bee3188efa9fc3130c38086631fbd3e4635b8f909fbf0c3c3694fdd89923ef2693cc8d1a7e07446934fdb8c2608d27ecc33704731a1427186e4846b08e416b82349faf1bcc342811c9fab01a41ba47d3895636d43e94fd38df2180c7e94f919f221b227e9c3370dcd) (ReplayFast.packedGroup 6 0x840238efb965e0484637ca83166118c600386310c2e06340ec8099027604f46378b411882156c4098bc51c72300c69787ed1d9a0f441f78b6a98df001c31888c387de0e5417182d305b208dc4b68997204215e40e181db0562084c4e3823f1305063604c8b110e3e230c58e8621031a2c245798f551619230e0038b290c5e06345848af3094a12541f68b0d07be18ac1df89e48e6b0754780418d95e6001c171813b05a604f471c82131602081c0ea8813163a167c0c6862f165106362a6813b027a17841e98b0d0c562a3c461835d0041026609d813d0e6a02645798b091c722c040ea8f01102638ac58e87e7027a04ec71c8b0103aa40aa04cc1d901322cec0c685871ca218ac6078b9d87da2ffa0c6c02503b21f9c3f68e2b1d9a3c0403b8bbf024a01545d183eb17b502660ec800705c604ec1698137027a38e4109818d166614d401480990fce38ac0c3826d024a049c5988b2f0e6301242f140998b0e3944315809916950636398813d027638e42a681d9031a3b343f685871ca218ac5e7806107a63bea0c6c025027604e403b812500aa2e740c68bba8e63076478088130ece38ac76687e70e62161a5eac1d916a62f541fb881300a231bc1fd8b7a8e6b40bc0ec87350e5e3b3470387ed0b0e40cc73a4735a05e076439a8e070fce161c79e87318c5640d459e8c2907a21cc281ac3ed07de2d2c1e88b74a05f14cc5798031206a07140ea81cf16022c1481787a11dba2bec1438b20a05f3abc592855d1c0e1f9c2be86210c5640ba81ad0350ab215742af8b25160a0a9475781c303b6087c58082071e023a343b387a9206540d601885331a6a160a815c5870c5640aa819c55b0a6618ac77b902f963a40ae1f68b0c850b04ec09b849509420a1407b50298a9a4022807c55d0b050e862a683a120130f4c1b24cdf8d4a337a7c4c2d3092a18dc1e986a50a32337e35586d28fc7198c22143e58c3215fa039c3bf1309001e00382d305c608648078cdf181601cc58c803d00762e448048495094a0f8c5a383e507da30941df816887cb001c8078073163200f45e5900919be302c5a3802318ba1f8c6688f890ec61df41f28c4d06f61884612903107de2dc21f2c007201e01cc58c803d17960b4c171821919be302c5a387e3201200ec24a84a107ca3094813c71f08810f960f683e48fc707140ea8f81189901ce003900f19be302c5a3802300e62f2c0239005189a07641c1902707f63174310855b1a761f8a813c007201e337c6058023168e01cc5e58047200a31341c181d916e20f443978ecd1c0e1fb44128c251e7a405e1f68c5ca00b2e440938a098242282461e407383a633443b387a91d9a1d7c797807307a23e5c3f18b7080e70df40398c2507da0fbc62e8b711ef3022c11380be99bf00fc0248b191722049c61e8121175e2a0e09d813908ba045a504ceb9175d1f8e1f78c2481cf049c61e4007a01e1f8c00384a1092a002601f803b0881001e8078009000e039c1f68a089417022c04f4a0984160b4c1718219094a125450447e385a60b8c10c900f0012001c073820b094a12543f18a0b14130f848168b0c8fc7039c2528495007e0f8c3f1871f826e04e438f47e3807e082c80b89848e3f140c0b24169807e00ec38f8137141203ac3348a8281cf008c579803f007a00ec59d90091666039c5a1871f0d4a1254250844081cf07543ea87670f523ce404cc3ed1679001e0048007201e008c09d813d07da2cf431480991c722cec80b853906fa38f41a94099800e2cf4314900f004604dc09c9009166614ec0e980990ec61df479982568133402473e8b32800f00241f680070416002480782d305c60864252849507c21f8c1e090171842012c0ec806102de3c043af83fb16ce014404c40078012403c0b48a0b094a12541f081d30a763de43b187390ebe05bc105802305a60b8c10c80070133008c09b8985126220ec1e090170132012438a80e71715001e0038051013e0f043984a0b87da00223f1c20b05a60b8c10c84a5092a0f844c2473187f62d9a0b4c16903d20d5a38fc4950942111a1abc6ad17ad0616747807682d305a4105807105a60b8c10c8185202a258a0c2d00f05a60b8c10c813b092a128409e8e39008e15240cb844682d3078c004856705a60b8c10c81c102d20abc66f416988722e74358812517890026807801305a60b8c10c84a509360b6424a84a10fc605a41198009038a06140e981d906ae0b7c2508b33168615242b68eaf0e610d5e24a84a5201e0b8c16c8169046600240c281d306ae0f8c11b82d304321c7c10589848feb1fd43d483528e6314ac0cb864e86af012c12841858012071417182d902d208cc24a849b094a12843f1900f00260b7c0c28357069a1cc40ea8b150ada151c757852b0d4e193a1abc18515e6082c16982e30432129424a83e3205e2c220c2d00f007a402401f82d305c6086416c8169046600240c2849b09420d5c39881d5180e3d0c21c8e4d182a2e8c6018469089a261a1abc2e3201e00f48048495094a00fc1f1803b0012008c169821906ae40bc59943578c3a125425081d506ae0f0c5a186a71c9a110a1abc5390b3a40ac2dd4185963a0d5c01d81d5172a314421c8bb11c9a048c620400985c605a410f900f05a60864004818486af2c7401e8bce830b008c1ab861d030a2bcc01f803d1676)) (q (ReplayFast.packedGroup 6 0x2f8a3f1c0250fc62f7c5ed8bbb19a229e67008f968fc7009402a80770e5e1cb4715879f1dbe2f3c6688c0e88b30134074800705c604ec169813d1c720e4410987dd08b201543f14459827a04ec71c84590fc72f7c5f78bbb0c46081c547863517f5116601280770e5a1e7c09e813b1c723b7c5e784590a7e1a9c63547dd872215ac316805d057a29e2074c04d01320b8c09d82d3027a2d0c58a8c2117ce07340748c071c72084c5e381ef040e258a074c7e318a201540e68025077e0df403b872f0e5a381c3cf83530a161f7407447e380aa0734012813b027a188c1128edf0ede1dcc3be8ecd04a601dc103837d178e38e4603404d81320fb43f18b4318a22c540268bd717ce073402a8edf0ede3aec5ea4bd798a204ec09e8179004201240238c07178e074c668875f1e5e2f565ea83ef16d92f560288f78809b02643f18b4307da3144171813b05a60b6409e83ef046e2db4113804d1c72084c5e38b7d840e25ea026c0990fc62c5417183ed05b20fbc11b8b7d16862db4628813b027a2f545eb8be702f200840ed804c97af022c0288b8097ab02643f18b1505c60fb416c83ef046e2df45a18b6d011631440288f7717ce2e062b1881496fb07140e68f7717cd2dae09d8137008e3ec2570cb7d17551f8e2b582e305a61f8c10980070c6e150c0bb813b027a0e5c010818b0b312aae012802b167529e66f589c68fc71f8c09b8139081a0592505ca0b14f2260412089ce94f308fc123898a941725ec4cf824d13291f8e50580070fc618dc28c849509421ce421f4a0b800e18dc33185188fc718dc24a84a107a60e8c6ab85191f121f8a461c047088d22ee3ec81aa916f1ab435386d28e730b4c24a8cde8cbf00a40128b3281f7074c66840e987f62db204cc0e907da001c074859f01320ddc171813b05a60b7c250813d04ae153471c821301f62bcc5808b0d040e00bc0ea8f01070a1d8c58887390ae20fec6958af708b6282c41c83bb0a561794128c65f0c9d03ee16982e3027a04ec04c82571c72084c074837702720e2c0ec8389183a2cf4767806102de081c78083fb1a561d7c5b3845d1076252c045805101f62e9a074c099027604f407482511c72095e12b838307122ffa12bcb0d06f62c22128c0e9013204dc09c825115e62c745808b0d0c42081c0ea8f01070a1d8c588877d04ae0cec0b385051651094609d813d071607641c1838917fe307459e8c2900c218841038f010ec61df4129822517be05e42c28021174e01240c6c121171503a604c8377000e0b8c169818d042609441c5838301d22d0459d83d31aae3bea074c1d905a60b7c0748bcf1882303c10383d31aae2e542198c6b0512400c1378a4c81d30fbc0ec8621117603a45e288b716d522ee3108bbf116e2d8a074c62107de076416982df07420f4c0248433051203a45c08b59116f081c78088c5206103a617182d907de08dc09b80e9040e2d741138933013603ac54b40e98c4200940ec88c30e6e38ac39a8b5d01160144113809d116e22ec53c80e90e31230e3bd81212062094c5ad8585204118c671587e70afd09460c68af3163a2c04310820703aa3c043b1877d20620fbc57b418d81320b8c16c818d15e62c7431083ef15ee08dc1138251038a073c7bb8b0484a3267c09e813b02ee008409b840f12ca24cc4cc818b013625ea0c6c13d027638e417182d903b20e0c59d8c0f0ab60fbc11b8b6301160144113881512ca076c5ed409997aa063404c825111862b8409e813b1c7205dc3188021008e076417182d907de38745eb872d1d9a1e7c3f68c31072a2aac5ba87e117de15e43d28c6e9557188479e8aab044e2d8a637cb9502422ec2618cc411e7a300a616c05100a62dac3d28b5a97af00941e8807716d6014c5418b5a97ab0fb412848c384a206340ec809915c2230c5eb8bc495c32d040ec88c387da230a128c18d03b202641288b41167a18ac5ea4251894a125409e813b04a238e41ef80070a9e05dc0c680250c62076404c802115c2167c2f085dd031630c4815872f1c0e25d43158bff186a3b743668c2c986315ec60e83af1c1d2b862528495027a04ec1288e3907be063431880990af630c43158c6f18060ebc1df8ae098df02640c68251186218ac81a4c31827a04ec71c8c1d18522ffc3108c3084a3063404c8251205e2f5a128c18d0c62076404c857b027604f45e280610c5631bc5e7855b1a762efc1c7890b14de008412881ee98df01843158099178a063431881d920561cbc7038825177e0e3c4ed4631831a0264637813b092a128409e863117ae2f140bb8e390042011c2204bd783b20fdc409805118820fec5b54631800e02640c6863118de15ec09b813917ae190c282834502cd40d609d813d02ee38e40108047186240ce5c38a8302422e8a618c1d918621f9c7039033104a04845418ba698633cf47aa8c2897af185c817802503b204ec09e859f0c5e15c4815872f1d9a381c3f68bd702ee153c71c852b183220946978edd0aba30b43248c30a06704ec09e81771c7200840238b8b104a2e1a815c02507a201dc0298a83205540be0ec83f7102601440298a83176240ae1fd8b5a98df185c0ec8b4117ab40ac5998535005231bc3978ecd1c0e1fb481785811676156c2ae838f16962f5422d8d2aa05f2ccc01485351c9531be03b805318dd40ae09d813d02ee) (ReplayFast.packedGroup 6 0x30a461086211eee008410f803d00c207543a0c7351b661d8a2cac02f012e05e409d813d200e00bc04b858504a2129424a81790ff20f7c17182d304261d0401d8f77043e165403985f3980e2efc60787a90be6231439a459596862cec1bd85948f53301c0ea8bbe8e8304ec09e802084a3094405f81790ff202643a0837b0ef32d0c3b3c207178d1d060bc87f9013204ec09e8021004600ec2ca8207077e2f1c6928e3d1cf116565998b4316962cbc0ea862b0ab634da2c2c02f012e07947c040bf967a081c03040998b2a2cea04bc1df05a60b8c2c28213013200bc00382d904621de404b9021017e159c10387390e6a1d9c3d48741104a40923a0c8390ff11ce65b6822317cd159e5dd822316b902fe2cf82d3092a150c31685670fb9025e3bc82d905c608c416985850426001c25281370936125439c851d0a46149c45c8875040e025c5dd8b5d00b20ff405f87410ee61f8c5dd90131a622f1a39cc0990ef20b64171823105a61614109802f000e129424a87f907be1ce43fb897b040e2efc1bd8bc68fef129424d87f68ff304ec09e803f00411ce63bc82e305a61614109802f000e129409d81370936125409e83df00421ce480987f79e3e0ff23bcc2e305a616141098099005e001c252813b0936125409e8b37165a2ccc0e383fd0fee008401f83df16761de478f8d3916851fde16c82e304622cdc596822310791f8e31687dd8bbe1854331877b8dd61b4a3bcc4a5092a0f7c59d8f1f06f62d0a39cc6810d2f275449d809b13051a0603d892f12de026c4b1459b8c0a08ca2cac207177d16160178251827604f40bb9006813302640efc2e305b204f409c80d107f608ca07dc13b027a228c01040e98c5e30d204ccbdf167a00bc171813b05a60b6409e823116ce088c41e8021007a084c5be8060809b0b4c24a88b6805f026401780e9162a013409e813b02f200840248b8f02422eac2c281271871013604c804d01d2308458a8b43027a04ec01781790042008c60380fb178e011c5c781df02422eaa0efc13d027605e401080231686308407d83eb178d03ee1be8a7901f503a609e813b005e05e4010804d000e0b8c16982df0942150c074859f0c5a3a4c22c81df042617842ef8e7f06ba204433f825088b3150c2cf8e930c5a15e4252849505be128478e805d0d020f7c32786590bb903a6003802f009a129424d8495094203a41ef81e31e821ac475784691c7e11642ca8c1d024a2e9a2cac3770b2a303c6018c151746188c2268f610c6a30622cac49b094211a42cd8b4118820efc2ca459b8b3604945da459b86ee166c1df8b4b1662188c2268f610c6a2d522cdc9e1089a2ec42cac6230b22279222cc49b094211a4252849507be2bcc5868b0915fa2c4459283bf089a27820c1c18318060df460e418387020e1c5ff40e9805e0e4440886b1093612840f18f410d3611a2017c04d05c604ec16c813d01d2060c5798b0d160a166c2ca845904662c7411285630c461a5c71c8b01005e081c129877b0ef238ac3fb8bc11cf91a5e5828b0d15e6129416c849505be0f7c5848379077e2c442b48eb9164a0aa457e828f153d11662ca8377009a03a42b584590d2e39fa2cac04d01d215ac252813b092a128409e85950e7205dc71c802107be011c22c839b08811ce600380e90b2a18b42cf804d0a86129417182d3092a084c3ee83df0bc116562cd8183160a01345868af301d20b8c09d82d305b204f41198b1d044a188c2ca8e390722084c580820714f916565868af3094a12541ef8b09077e29745548595155d166e074813b092a128409e90151c723dc4358844086a3150c16f84a10b3e14ac353869b0c9d060e0748183039a40547b88bd484ab049c5f14183809a03a42b580070a86129417182d3092a060c59b805504aa0d441ef8aab167601dc397872d1c0e1e7c76f8b4b0b3e18b42f085dd042605dc76e852b0cb22d3a1a8c25503062cdc02a813b027a38e434b865f169601dc7488ede84ab060c0268b3d01d20df41c38b3b168210d475c902283070134074856b06a2166c0c18bdf070e2f8c21a8eb9170604845cf4183809a0d441bb80e90ad6166c34b8375030630a41c382548d2f0b4c171813d027638e410980e90ad6001c16c862d07f6017411882bd1415095662084351d7231ba0c1c05505a60b8c09e813b1c72084c012804d026e0b6409c85e9044a158c76f82330eda1dbc715877d03060e1c311825504a60cec103816708e62f120c1c13d027638e409b8061040e060c502900b01d601245c5459b86ee013400384a5092a0f7c22c86970fc601541128edf0eda1dbc715877d0b3617cc1be80fb00c117ce5ff8bbf0c463ea22cdc0551dbe1dbc3fc877d0ac608942a1813b05a604dc24d8495027a04e40bb80210e72185c31a82550be6094c19d859b0402059c2f285090d4a1b4a39cc3770a8616640c585e10a32166c39c85f30c4630741c08bfe8fc72f7c1be8bda8d2f30a41be8c0e88b3001c2a182e302760b4c09e859f0c5a17842cc82130316406a1a8c04d01d215ac0038543094a0b8c169849505be128422c83df06a2167c31685e10bba084c0bb852b0cb2193c34b86d286a3009409d813d0fc605dc010804717ae015403b872f0e5a381c3cf8edf1852303c1a88b9497af1f8c09e813b02ee00840238bd5970604840938b9f1d72)))) (q (q (q (ReplayFast.packedGroup 6 0x142c60580871796150401b81eb06ee040c6128395072e30f462681d701ce2e440928baf00da119400340e7820630940f5839501cd021e043800d0086001a043c50b03d6040c612849509421ccc58c83a9087e1ccc0438b188e6705dc0f58103184a04ec09e8395004230f40368125175d142e0818c25071a07ae0f587a303d6018c58c850b1816048439947a380da2eba05ec02507a2022c05e872c8a1707ac0378beb0a1607ac17182d900d22dc41188223132d142e2858b1907060e0462686b11879142e03181eb800e07ac6268103184a1e8c605853307da317428580230072010c58c8bcb0706075c43a835307761a9243ac103184a1e8c6058e070fce3cf2285c1eb189a040c61283ed18ba156c3d18c0b0a6604ec09b813d015e203401083ef04022fac0bb8b711796016411580370396142a3d1c04507aa3a72352c2e305a604dc09e80b1001e010c10a41eb800e1a9458c81eb01011a9600387a310ea2fac0e68103184a3eb460582e302760b4c16c82df027a0fbc1f68b7118ba08ec1158a5b114a0e040108c3d008601043528bcb17223184144826f14ad21d63d18103184a0b8c16c856d1c3a06fa3d1c7a303c62faa3d1c00710ea2e440f48bcb038a040c6128055116e1e8c3cf8edf202d22de0818c251f5a302c2a08d03141121d6171813b05a604dc0208875042a062407b4875826e04f40574081807202020f5c2e305a604dc09e81eb005e085401c80ae901b04ec09e817900de00823b0c541006e1d8473e450b917639f2081c50b02062d1c1ff82e305a61fde10a8513894a04dc24a813d001e02bc02283dc8a17040c5a383ff094a04ec24a813d0086144c2854733824a2e4421a8c3c8a27013c289880d17d6018c0348b1916e21ccc605802b0446073469c8077189a1cb43cf81ab0aca1a6c632473380da2ebc0348b7100c62c640278513101a2fac17182d90e6608c411181cd14b60e3c0928c3c8e672dc4289880d17d6040c5a38043038a07a462682230fc218ac3b787730efa3b3412980770402009c67582811721144e2898b1906fa0e1c3fb8c0b187a2ebc21a87328a27018c28948158086407a406c06f0a251cce0908b908a27040c5a3813d00860ffc24a84a50276142e71c83dd1d39040e0818b71012a01a4003410382062c6404a8063000d040e04a8103034f01bc017410397d6040c5f58051011602545c08c5d034e0ffc252849507c20ddc1c4837d070e31346058c3d0a8e3e1400684771a55069e045805117d6069c5d7802507a20e4639682230179069e5f5802500a2069c3fb83d10e5e1cb470383910f3e1ccc14585128723142c2af8565189a319428783911b72302a3fbc389070e313475c8c3c8a2704ec09c806d0229069e5f581038fee07245e58f71200902f60b88f2f0f3e06ac0d380bd0a26040c38a47f989ae05423fbcbeb03a231323f1c52f03a216023eecc291dbe2f7a3d4c4b505fa1b223b3cdc506791a5e1c1838b18051a060378f768c6304dc2f9c13902c516560e681d917cd1616252849b07f91166017862d026e04e47998617026e24bc006813b12d60ae44b380f701d62d645c7880d00de2e0a1d2c22314950ade1128f2b1dbd025e017809700d22bda142c201056e067204bcaf3005e013c045806f160a025c7a28b14812f00bc037806d05b202ec1718231160a088c1428afd15e600341698459012e0e9410986b11ee22c440918afa874b3a941d24459850a00bc0378b0504460b6405d82e304622bcc00682d304322c64752820b074b40545254285874a0a14017806f160a088c0368afd05b202ec171823105a607a434d82b504262c941478a7a874b0a14579820703d22c02142c1c5005e01bc5828af30116013c58a855f1029094671683d30431025e100809683cb04dc09c8164817f150c2cc4097840e3f2c5804073827604dc013865f1f622cba017c073005e02fc1d4800701d2025c03d81dd892a1284142844081f700dc2a0825119a102fe0398007005e03ec07480be82d3016440a40fb80fe00ba074c54d007e0e9480440bf807612542509026812f00bc039849509421c7c78a844080e700bc003809700e605a405f8c2103ca116205fc02f012e05e409d813d200e05a404b807303ba00bc0bc87f9000e167c252849507be0b8c16984a1042602fc03081d501f600ec07485e10a96111a0b4c02f012e07840b442519c020d4a0b4c1690c56001c04b84a5092a00bc0bc87f907be01cc2b98459037e0944171813b05a604f4010803d042616147aa803d026e02643d48681149d1616315837b0c0a02643d48a5282d3001c04b84a5092a00bc0bc87f907be01cc22c825105c604ec169813d180e0efc010803d0076084c5e38b8f040e05a2128c09700e6001c0ee825108b22d0a128c09703ba00bc0bc813b027a401c0bc87f916760dec315813b027a008459981d502f21fe459d803b165e3abc5a9855d1a6d077601781e1012d01ce017809702f21fe42c28251038a07742ca807316662d0c5a58b3b006e14d41bd8d351e7901ce017809702f21fe42c28251038a07742ca82d305c6084c252849507be07740bc87f9094a04ec09b849b027a04e4010807b0d2e0ff4068821f0be601cc1bd87668b2b2cf45ff8c2918420184668855b0c4214cc31842518b0a00bc04b8179027604f41288595167a) (ReplayFast.packedGroup 6 0x4f45dd818507a21d822c2c35100e6001c7838285101a021c17182d9009e01a411882df08b207a40cc42df803215ac2a182de88b3161422c8bff0fba00ac80e4585826e04f45e78c0f00521d8403b82010e5e02dc7038f9a88b304dc09e862308b2080405b83bb030a3b7c7bf876e830b2eec5ed8029030a3e6222cc2b717761d845ed4351805e01cc2b58069005e006400383510b090b7e2cf862d0c2a0b7c29543a3826e04f410880ae872300a40158137027a0e8c5558bbf07ae0e4216fc49b05b20b7c250867d0dca1a7c32743f786a6380473e43a3874640a21e8c3bb08b102662b5800d005e0b8c16c8099074f0fec11840998026150c16984950b3e18b429586150132177405585de850b01cc35884a1092a0034017827f808a0956020844081bb15ac006813b0936128409c8637072e390405f869b056a1ac408a846880e701c4003807301ba0ddc78282550706095c34b86df001a0104819425581ba01cc00383771e0a301c1be8c2103d60e0461c800d00822e3c0908a831755037612a828517ce0154039827f180e00ac0438007026e04f41d3800d00d203745b68077178e1cbc39682111c0e1e7c05b8e89077639521d3c25500e604ec09e83a7178e0ea60bb804300410e9e039828504aa2f9c043805504fe301c01580770e5e381c7d7428584aa04e4406828500a62b82142c25500e609fc603880d00862f1c2a0802b010e3aa206ec27f180e15040158087026e04f403b87610e5e080470380dd016d09fe003804507b63a7212ac07300e2001c09b813d04aa0a14011802b0052009c1fb8595016e1c6c108827e850b095403983a9050a1ccc406804517390a1603983a9050a20340228041074d0a16039825507520f440438007027604f41428e390e3601846148bdf0a6a197a142cbdb03be015414280768e3715347da4285a0420a121e8c00707ee003474e43a984aa01cc043800707a20ea4006804f00d207ac38d8bde87530f4412a83a90e670fb45ef8055010e0fb41fd871b96ce40743f043a987a214cc1a68255010e0ea236fc1eb000d0ea60ef90210752014403b82858e5a3b343cf87ed1ede0a121d4cb610752197e02a87fe87a301cc40680410a6609540438d3507a22e2c79e83ed17290f46043853304aa34cc2998d350af201dc028812707a20fec79e83a887a301446168b668753129424d8495094229fc717425580e6021c1d483d1008a010412a862b074e14cc69a8586874f04e475b425580e60f44020800d0752021c1d3807700aa014c5c18b9f150609521d3c07307a2010c02280130752021c76687ed0cbe0e9c76687ed0e5e381c043800717b60a14315859f0ae23b746978bf30aba152c5fb86490a550e9e0438ecd0fda0e9a32fcbbf177614cc315855f0b010f461d48073010e001c09d813d101a197c1dd83db0dbe1c6c03b872f0e5a381c3cf8e79177e2f6c0bb87e1004201a41e8471b827604f40278055004205dc5dd46df80e60ea432f880d00e2021c0bf81ef0e361b7c03b471b800e0f6c1dd80870e5e3b3470387ed1cf20e9c5ed46df827604f402788370041197e74e8072875301cc0438007026e04f40008023005600a4013880d0c5616541ed80b7040208445dd82b7075238a41fd83d08b2b2efc5c3854f04220a040ce4459840202da1fbc3d707b62ffa1d4c137027a303c1d48bce87a304dc09e8b6316ba0ea61ed8391842202da04cc39101321c6a1c8c49b05b20b7c250864f0d9a1b920c6c3bb013f14cc1a940998b3e1b7c317861480e700bc0388087000e0b8c16c806f00d208c40398e9503de02642c2896508b2258c1208974813301c4017806f00e607bc16c806905c608c4027800d010e001c1f680bd01322f9c5dd8b37013e2f6a05ec38d20510266017804f013231445e78b4b181e027e1c183f68133197c74a802f009e3b7c3b98ecd00ee06341158a4b01320e0c3bc4073805e01a4037806d009e0034003809f07da069c04380bd00e62dd45b68b611d362d8a039c0730e5a3b343cf87ed050a1f847ce8c50850b2f9c5f78f3d17b5069e1c68356817b001c1bb8357017a0e0c5d18b6b02422e1a0c6cb6d07062d8a04fc02f034e01b404f8071017a0e2412b838b174e307421a818c817b2eac5b583a8813f01a4036806f009e021c04f8b4317562db45f387390179027e043800d009e01bc0368069050a129424d809f07f90a165b38ba7167a2f7c039802501160e4204fc019000e167c2a785710a5601a4036806f009e021c315809f16c22d6c596855f004a01dc3968ecd0f3e1fb4769858116f614c43248b78813f01bc027800d010e01cc397872d1c0e1cdc3cf8d31166e0094045882517b6001c2a7800d026e04e4142809f07760dac716407380ee0f44039450b9c261b221abc3d31c59069e017806900de021c0d3873906ae0dac4b64357a0420e241f68bdf04462d9a0d3c2d9005e01a4171806f04622592043c007038a0d5c04385950a1606640d3450b83b2074c5e3408786ae021c0e28097162a06640ea8b00875304845c743578d620d5c0e28543033200bc006819b05063dc4250849508850666021819886af021c1d481d306ad0ea63568b288333153c108819883d70f5c74e4087810e040e01c800d005d039e09d813d0a4e0082043c0631e91001e0818c2503d6001c1cc8b18800f)) (q (ReplayFast.packedGroup 6 0x30e061802084cb09943274b3d866e386259dc3b70b452cde131802094fb12fc1ac8a7d087d2cce26381488d1f0664144468d8ca20a22289c68f0d19129625f83dc892b1254252851307c12cc66f78f6b05d1019e03381c0965f1bcc1e84b2d84ca0ba210dc21b05112c861748def03f614aa58ec7671ce12c661ac83dc84ef09dc1744b0589d60ce43744b0181ea0522307c60f0a551a36346852a95fb1bcc08c4afb8d0e1daa57bc3151bc92bce394833c95c3102c7394aaf8ed61a6408c4aab861602b410c4a83815a1eaa53fc10709aa053a53ec49d07b929ee18280f5015a052253cc5af1f8d295e23f80f506b2111210dc2dd043517de2fb85fd0a55294e27083fc94130c140c885ff83ee08522fcc5f90bfe14aa060c0590181281635c8e58823f0e2c08f47e38abe1f8a468c1371ced23161788ffa91730dec69d48b780b23e52452c3251f3d1656261859481bb156c06e48758a62403a04bc53f012d204e17a8dac87f30754409406580ca332214ec05507f1037e06f829c904b0164744425f82ea097a0fac17303e91cce17c87328db7135c36d46df86421b7a34bc4db0d2d152e26d854a87af0c241eb43a385fa0e8a1cfc4e7073d0e5e25c83968103018c040481189923ef20cbc553032d01762b5805c90170e04777464b839e34c213dc4e90c9506762a7819c81b709ec06d47e180963e0a3eec3031f911e8e2648fde8ef301bc4084761809633aa3a1c3271b86208c26b86db029e19bc07c84688e7312ac20284f48e6712cc7ff472189660cf46f18ffe8e3f38b478282128e3703cc0a446db864e1b6a36fc4d31b411aae26e83330dc91a5e1d8840d07f9106625c84190a11192e19a80cf02b1192626784f28b2b03d433484428b0b133425784f28ad3180c37980b48acf044c745454b8972103428444a19cc2053a24dc3fd0922142222cc4d501fe053a21dc46d09ed0fde2798e570db50f6e1978d2287b313ac19c86e487af199436843d18c0202d21d1c4b502850e7e30686830dc10e5e1d8840d07c10e460a1875310421b221a8c4130a110b7e37a84dd0d0a1b8214cc47d0a110a5e37a8508850b176c5e1427f8c0e14aa12bc40f1dc909563418ef283d70ce427580b50dca17ec77941df848e276a0eec3391bb506760218211033906161e683d9094d060e14c82c5052d036e06d864a827b01547b7411f8a663d4c777408187320202081ce07101503762978742816f32fc270839f1cda12fc2108f30813312fc1d88dca812f09bc0c3407386b20eba026cecb0355003e039800f020602dc04b80071e0e060c08f804d03ba129424d809907f902de007807302062c440268b0d162a0e14315818315ee025c0438007026e04f406e880d160a088c69c8d3116121dbc1ed877d016e039e100825281bb025c24a84a104fd013600780730206013406e80971f5a125425082551019037602680730206003c5888097010e001c58a83ed163a18842ad880d0e3601045848afb06fe34da026c18500e6040c0c18af7001e2c440038b0500b22c1404b83d70e360fb45848b1d01ba013458a40dd8a660dfc3ff404d8a8618dc06e80e7009906160818073012e001c00681ea830701a40ef811f820601cc0078097092a128413f880c8207040c09d813d00c6403403181df00c600bc0818007074604f4171813b05b208c408f8567107a008208fc087030a0ddc003810300c600bc0f58e9d07760f6c09e8137015e08040c1813b023e0e7c6038bff004218ac43141858206398a08fc54105bd003e0078063073a0d42007c073010e001c09b809704ae0ddc1ca839b071e2c3458a8b090c5614cc08f880d004601040218afb16020a14590854b001e1f9c79e8581163a15742cf8e930c922c92007ce071c5639e40c283bb0402003a08fc38f16120e6c58a8533072a2c343158377160a157c69c8d2f15ee1f943cf83fb00d22c142af8377027604e458e87ff044a016c0d4836715fa0a2c08f4257872201cc04b80071e0a1ac458a871f04ad0e4603983910d622c521c8c073000e025c38f8b0d1e0a2c24043857b0c560e44299800d072e1f9c79e8581163a1574695845b16490e460398097010e001c4068390872f381c29980231c950e460c183a303de29ba1a8cf0f005d0b7e01b83f6850b3b741378720830b00dc2a08e7c830704dc09e80af0ba602c2039c28500e6001c25282e309360b644068183005e01a411882df07fa01cc0c28285101a060c0178069000e0b6417182310a8615ac1bb86370b3207a415e8e951415060e142880d030601a40ef4183830a0ddc0038f05050a2034039856b05c6126c16c823106a2167c31683ed05be18540c186ab0ad21b921a8c4a509360ff4003828503d50616142800700e6021c171813b05b204f40c28391101a0e5c1f7823107da40844678021009e01b40f582d905c608c481088cd11a201dc397872d0f3e3cbc1a88edf0d5a2fea1a8c4a5093612542508b4b17de38bc21d8bb0830b0a14406858503be0a14406818500aa01445b0418585b20a1440682e3046204f409d8585004205dc073835100e6001c783808708b218b40c28b6317b6088c1e888ce830b05dc03980071e0e0a144068087005601dc397872d1c0e1e7c0c2859507763e641a9856718cd165603980070a86013602685dc87a3165c4524185826e) (ReplayFast.packedGroup 6 0x67c5df4e29937e096c4b9899d0342348e190815b1a46256a5dac2bd12e626240c082f3090e056c4ad82b3137e096c1908bb10eae1d643c0878704e609c45da865101ca19e44f584c31879121e24381649a73096c0758e291a7207246284e2984b60bd40758bb11c5209c269cc3271a4703f469c44878656250415e8973135e27dc74f82b3137e348c190825b03e207dc243818113113a7e4f98973048a26725b1c2fd0e9a371c1d18b63012a36526f8c8a51be229e269ccd39176108a66e187850f160534114829097770c7c7aa418b83162eea05ac339026e1af41878def01691b4619c8a7b0472046a01cc0391d3d175e2eb86610da138be12d831f1c5d3a260838e8896670c2c599471b89860c2c053871a9f070c3474e4f818396329a7bdc4e51db53de66e184589eef1ebc7e186d098a30c8426b80fd18a2053a7bac2eb04e93dc619d816a9edf044c13d4f6b85e21b227b0c67f0d123eca326c5750c993d563ac878717693d260f982f30e392ed612d8bb4850b0c341424f45861a19643694f41861a0ba2736c6671cd93c7e109859f0dd3153c2ee46078666139c78f86070dd12fce19c86bd027237bc5f98e089d971a147654f2f9de2204a5f9c5c517e536562d282168eef0c746ca448781d60bd40978f2b04e2121c3bb4dfd9bfa204a795c2f501d638de71b88129e3f139c29585130c1a1ba278ac7ef0359376e1938dda8ee306c41978bbe891b12343b84f0783620cbc6fb4dad863636b2780c39900fd3bfe19a80cf1fe13bf600d801101612de66e1882316f13bee17f85d10e0e3bce2608e0880e7165c23f80729d2b19141f8863c9bab37543ba80e51d293bbe17b8a789dd713947654ee597fe204a5fbcbf70b753b3e0808e889d9711dc76d4eb98c3a1b7275bc0ff025509567378254830b061421f4e6f898a175433086ce978713145e186d30b8617547374ea98ad614aa752c6630d9d1dde3c187769d470c0c74ec66309821b4a74dc6f70dc93a563288c3c96e30ccc5b84b4386661a1c37b8b4298cf319c3a74e938de629ea3d5c0950f553a46212842304d53a2e37b81189d130c8433c8ea30dbd1bee10182ca83371bec1e84043842a010c2a4819a9cff1bec08c4e779b6612747394e6d86be155a730c4b5102539663cc8baa9caf108472b4df385fa12d43a68dc71be52de61938b789caf19bc2344a7f863e29fa6f9c3a31be61b2272ac74d028139060258f8e9c6f1d3c3c182709c5f041c26a82951ef6053a714c7830eb1388e12d84b501d6204c70fcdfd04e93856333852a8c1f010c77546098c12183a709c4d7064e053a707c3090cda130436b47f9864e1fe2700c4bf07c612742234ddb867a37145d84dd789d6033c13d83b10c261dac6e8c3fd0816143a0fec1fd014637326dcc0cf1b7137062f480bb046936e630282349b670d6470a4dad970e1b726d0c1fd1f9935de0bd81790465340e5ae8d029a770edc6e54d399ef60a4269bc40f0c7d34d62a785de9a67182c308852a9a63108423a84bf06b210fa692c51f0bbd042e087810b0041348e067827b19d601ac1184d03846a3fa40db8020851b0c8426b86db051a053a596c6bf165933ae11b82310ae715cc0e0477b861219943bd4cdf897e38da081c1030fcd077619c84eb0dd2119c0ee40b589923f745f9859f0169334633286eb0f4503c6263830701e1332678a8f13029131fe15c816c98df10a42534c6b8eb2319e3a4812a98cb205c3644c6186663f0262ec06d02351b2e25885af0d9531463ac87490251313638390008f57169420787aa98831bdc53d4c3d88ee3722618cdd10ee930b62748fe298530cb45b64c258b261912605c32d1815303e24f84930881302e37d8b6c97ff378c19e44a189aa12825fdc10f021607e25fbc7f30fd12fce1ec8eff0169063e182818f17752fbe378900097d7139c37386e50c0e144a5f3c0a10125197617e8dd484cb109c33f865d04c92cee7d98b3b0a552e0e19384d717063f3a5dfc327177d2f8e64b81cf19752e9e17e8ba6978f02545e3439185fa12d41c84bdf824631fa5edcb471eb92f5e273839f04fe1b9a5eac4d5064e1b7c0838b82979f0bf46bb8dd497971e143a54bc78e4e0e8a02fc05f02352efe0fb82311bee02ec2f48bbf0ff115de7ba85770dc52f1602f8e2297830ddc2c14465806e11925dfcdc11f9d29ee34383d89413131c53d45f583ee17d22e6c5cd141117d619a85f49777029c1094bb581fa0a52580c4c316012ec626b8e70975f12c41e086c88b2b11dc210859497570c5419e4ba79baa1dd4346c0e50d192e8e25f8f8c8ecb1d9432b4b9f85e21b1a5cec6650dfe1e8a2fac6051c3d0f5e2e886ff07ad07ae05a85f503d52e560ff8b3a96db18045b64b918dda04625c7c5cf17852e2e2e982149177016c45d4b8795e620b25c1cdc1029d2e062748605019e3f8a5bec17d166d180e30180b496f70c6c6f24b799f9e3f143fc4b3d8c262cf25bac4e11fc52dc63438b42966702b45994b6d89ce1b9a5a3c0cb168d2dae2d286c496cf07c410a4b63896a1b225b0cdc70d912d760668efc96b704ec1318dd696b312d417e8b590281030e06480c281e303c47f24b599bea1dd25aac3591fd506fe03581be96a703b40788020969f12fc58c4b4b8fc211125a3c0c500412d0e27386e496830b7416882e31661))) (q (q (ReplayFast.packedGroup 6 0x189c58783571635051e0f380270742157c0e285330b0615fc1bd862120b22c3a013c0270f3e1f943b98ecd0eda381c1d0855f038a051c396873b069a0d5421e86a316a2307c82e83891ca12d460938b9a86ab414c1aa8b9707123ad239dc72d0e76413c755472d8e5a1cec827855f208e15fc1c583830c42417239dc6a320ce306a396c3ff069a1cb42978b970d462ecc2c3837707160d5c61f472d869a0ffc2af872d0d462ecc2bf472d8abe1cb45e083568e5b0e342aa82e505aa124c24f8109088608643964147804e1e7c3f287731d9a0e842af81c50d521cec8298b5106aa0aec0a34b5180aa14bc2988b9718c60e2481d838f1e0a2d421aacef707120d5277bc5711eb630aa39dc6a9004e1e7c3f287731d9a0e840e2904f0e763aae755838907063002755c55f0b023aac3158c009d57015401580768e771aa4013879f0fca1db470383a10abe413c832904f038a0fb47ad8c10804f01541d081c5004e0e241c583830e760aec7554e7b8c963b7c73d4eab8c963b7c73d814707da30420a3c1470ec139ee61583fb16d1051e02582e505aa051a5d9d05720a92e5e297853118c6069c617473b9dbe4172013c3a1038a009c39d86a3183600ac047473b8e7601540e283a1004e3b7c3258c1107f62d9239dc3a1004e1cec3f38e07209e3bda39dd04f038a411a047c5331c9637ec823402780aa0e842af81c51dbe1cec82d8c2b0c56023c141828118da2e5c2988027033b1604755903c811f015476f85550d82128c1738499092605dc047864d18e1023e02a8edf0c962ddc7698bb300d2023c5a68e7b2075023e02a819d011e317c71c87e301b21fb45cb8ecd004e01da39dc1c500aa3b7c829873b0fda3b3481d85710aaa3ed45a6473b838a0e8439d80551dbe414c2b881a718bd1cee31387e28e5b0a043b0416980aa0fb41f78c5316de158c76f877302d23b3439d43a183d22fa40f38b17038a0aec396906920d630220a3c14707420862834d069162d1cb615d81e903ce2c5c02a81c50d821afc0bb906b181200ac03b872f0e5a381c3cf8edf18a615c4295852d0a9e0d4c62783bd07da308a835c2b70ec141a61c08c5b0d5e30ea15bc20120a601542b88c5320d22d141088c4f0c3a0ada834d0530ae2314c100805505ca0b5404a8219056e069c3118c22a07f381c81f454982ee1524754c6c10d7e3aa2833c53320cb0e0c77b506387860d4a830c3ef16e5417e5f08bdd034e2fb282bc57120a6415a82ecc051886416e2b89052a0b30fb458f43e58a5e0f9282bc3ed180141563108c72a0a71b0435f81770aaa14aa828cc5f1e7a3032827c5330a62304a384c3030e1141360f38084809b01640e782230099412e2a88dc8a09310142d7850a8b6716cc4fc85b913c916ce2d985b113cd411e2af8582a08b262c4ba8249139d01362af804c9d4b3a943bc50438c9239ac5d54a058bda2812820c2fb0b62142a7dcc30909763ee274dc32d1d3538d61d88e34a07f00ac29c8e4a8c1f0a0c307503b804a40ea81ec0552077073403b47f5808e11123efc3c300621fd43ef4b87970e3e9281cc49d092210fa81bc9db0802279281ac4bf087d40ce20389d4a0631a2c78e4a558b662952817c0fd063e09f2384c7090da540ae25e81489b9312dc2398dc884370c140c4821a9e073ff42ee86c11e053bc632e8ef1029d40a64098ef108b13b3e12d8ecea04f133c178902586362bce27a85c395e61f5a12ac6eb176a0f642e18254971f0c0c3838b8e9f833f04811cf891d471c0c7515021866e1b8a80fc5cf0cd71bfc5da43b38b860eca2eac5d50cd61b5a80ec47902c9406e19283f6a02f05142234a578cd2295a2ebc30d0bad025e01980969fdf0bd47f74da1818e36825cac60b17294056171800f0b4a0b4c10c4f9185e23e42285c4ad0a152a6e1908a9a97ff0bbc5ff5013862a23127e3c4cf1f8e13ca806c45d1ff52a8e18d8317062a2a8a7d6c1791f59326e64d837b195d402e17d86c6a0130be40a14b6185e22d825ffcbff0285401e26784d112c13a0e2688e82a00b37d47dd500386321162740c3191d013ffe7dd89809f373e6c4a64ffb80da0dd27f8c5790a553fae52983749fbf11c423689d69677075c0e48d4683f714ac0fd8b3a9a9b353465781cf19213f2624e849108853f1e76287cc9f8b133c7d24567843a159c3bc40b3803600440594fb182ee3ec27e1c31b14093f0625684af12892c061838b009f7b0e241fc4d5b8706356a390c2f90e41344e6528d13024233c27d8c17b042928be7dd8a2e9f2f3e5c4a44b7d8a9e17925a9c4711305123e1838b5316fa123a7d7c5a5001d3eb62bc85be9c5338a44a54d4d839a07646a64fa985da28a27cfc98f134608fc4e943f7899e0fda7cec365002614aa7cdc99314fe266a7ccc4ad095e12ac50e4f97929609244a94f95895a12ac4f34b21860a2c823aac74d0e6509f62688755029d09de13e82769f1f054c0714f8d8ab6160222fc45f1e753e26276816c9f0b12b45cf4ea587ce372a59bc307026e37bc59b82e89507174c2078a8294570c5c5154e9f9b8e3eea714cfbb12bd28ae18a8a2a85270c74149448f8292008424780e29c2b0bb4178898c84530c8c09882289a47196c70a4bb589823a92243c2bd090e046474f4487935e27dc24382bd05662ed44df825b1c520ca40ad8d2312b6) (ReplayFast.packedGroup 6 0x4240158031163602045a441098a66013c725409f809e009c7e5837700460632047c04f004e0b9416d8177181a30442a7814717ba08cc11287fb14b601541cc8b0a806b013c0138177006a414479e81990a9e2d340a38031011e2fc201ac7e50f3e05dc01a8c5f0a9e051c5f8864b07de2dda01ac7e71c0e14cc02780270ab6188401a8a6f072a0e64084854f069e027c1dd802b06a504260138c3f16361e8408f8108806b1f943cf8035026b009c06ec2e505b60e8201ac02705ca0b5416d8233006a18e410c8bed0102089409e8b1a806b013c0138bfd044a04f452d83991655001602780270d820b9425186bf05ce126416d84930d761af40bb80d3180215246118197000a309c2a785dd1f66051c32685590ae22f841198c331856073c1128f3d14c6296c3f2836d0f3e297c33c81a8800b15246118287185e3004299804f004e00d45f08f1d00de0fac14582a5175230cc323855d000a30ac03e8b690c4e015c2be87e50fda2024766867b089611346958c1f073a2c3c01581d900ed00162ae86470a660d1c2ce80dd0fce381c3ed80051c9500d61438c2f032e30040698357032600d42a48c230a66013c01383550fce381c09a8b3f0c4e013476a8b6886ab411c0e88f3f161d00d62a48c230abe14cc0278b8d06aa00d21abc5491846157c0b88533068e013c01386c109461afc1738499092605dc32681af0a5630cc5c685710c8e00d46de8c2a850f009c14386a9181d065e0138357032e30ba1bbc6c10d762df21abc6510926127c61b86af087d0d5670387e70c4e15f21a7c6c10d761ba209ac03120c5022629986470afa1f9c703880320ce392c1a7865501122c6a099c133026a1c5215bc6bb0d7a0d142838712835f011c7d041a7834e127c249843e834f009c1438c0e82132e4c1438c6281a7009c251849307be06641ee404f86ee013c0698108809f013c2a481a7181215240bb8555028e2fa401387e1039a0ada0d3c04f06ee0e241c581af03b2009c0bb83550fc215548298e2d0402051c2ac857107760d5c0d38c430d5e31ca0d3d0530ab23d6c02a8e2d0776009c3f082010fce1f943f8879f053a069c1e1c59d0c3216ea0d3ce7b034e41821abd05f17e2167430c8bf707c90d560138c01180a0d5c609835517ba3c743bc828b07da112c22d8c11182e156c7ad86470f8d0d562af83ed18223d6c3f2879f053a0d520d7c04f035e301482783578d42306a0d7c0271c8219a45cb4109809e15240138b171616390408485310cd22c8a084c177009e2c2c2aa8147160e414c2b88b1f0932124c36084a305ce193459383770a922c5c0d78109161d06be8298559004e390413683850c3e2c4c2198b230c8e195c40187e7039e15fa084c0270fc2155417282d5034e042410c404f82ee1afc360804f0a5615c42ac814706ae0dec1c1853306ee034c5878b07163e0fbc57c8621039e3b4432540d3804e3b0a027c35706f60dfc1c18377004e013c7618b0e809f154c2a78533068e0fbc069804f00da01bc0318aff160e2c4c58d8b2315f2157c1f68b1f0b3a08ac0d7869d164d06be0b88647051e145477c81ae81a7154c1a68493093e230c28b837507da0fbc2a9854f0a660d3401382e509460b5424c82db092605dc0418b1316362c8c57c8b1f201a116c30c855b0b3a2bfc0ac8b2700ae191c1e1809307c6034c2098165091e08640ca43c38a2e0fbc1ba900d05b612640ac855302ee0f0c2098493093e405c0b243c38a06107480e82e1093e05140518f6281a72be41a382e509462bd404980310786022c010891301a61f12041c02701050d5e013854906ae2c5c1bb8ec286af0e041be8377004e308c61d83570b062eb434e8c571e3a2fa414782e505b60fb41f78c5304762dbc115807514b1160e34e802705ca0b6c17082a90743387434043578d3a315c3548c550c8e14f41a3834d004e01b43d2845d07d634ac2ac83ef17d2314c5b7817100aa08ac1ab828b035e1db43b787db1d76167462781991eae2d121abc493093e38ec223402783b6009a1aac3ef16c9094631285810fce381c0f38b8902422e920f3c02b1e71051e36086bf1fe1039e2569026813f1b0435d8d350bba08441dd8af50062027a044c5ab000a1f6a013c1e7038a0e840138b0701122f7404ec38301ce2f943548bf50d3a2fe404e887481cf0e0c36084a305ce1264249817701ce2fe4326854f0aa62fb45fa86271eca202a073c3830a66403c04ec7e71c0e419a044c1e7004e2c1c1d081c505ca0b542aa808917c2069c7da821905761d82044d0530ae22fc4310849902ee155424986c109460b9c3268bf9071202245f286a9071e2fd4716887507763dfc3f440898712414c2b88bf1009639443f38737024a049c5d08b8501b201b414080f71c721d8409f81450112080459c80250139009e01381e70742051c3f2879f0c962be41fd802703ce2c7c59581e7004e07140a387e50f3e3b7c00082250742188415d82510fd21df43f38e070d462c8c76e8b0b01ce1d82128c02703ce0e8415d825116261abc595425186ee0b9416a837f070a2c2c58785551f6a09443b04147804e079c0a38b0b0aaa0e842af81c50d821aec1aa8ee10b0e2c6c30b862b0bba0f4c5874355804e079c0a38b0b0742157c0e2837706aa15fc297853116362c8c1ab86a9161e0e1458943558c56)) (q (ReplayFast.packedGroup 6 0x8ac02c81aa8dd311ac35086c10d7e126424f85471d2e14ac7ce83750a9611a4370801f0dd2045415a847111611ba623888b10b260af477f892511f6091c46946e1803e22b415a8593057a045448588ef1dfe091c46746a18d421a6c62d46a18a1e2ee434e8c4b00022f643708b2b1e862ff40e5855f00b61a841c2837f186e306c1f680e907de31cc6348b7f0b3a186411587fc8d431b845958f4317fa00045ec81cb00c614d482387e71c561a5463a80970d411b862878bb90d3a049462546a19e362e6a33dc1c500022f6436086bf0926127c0428b2b03ae072462d8bfd02f215b429586a70a8e1ac421f4665884211cc21f43cf8292110422180450aa20f3c1b2465f9d32393a326c1d5040e1d02325c815005d190625786490c3f39ac2dd461b85d60cf2307c4dd0dc116ee17781088b07133c4524581864a28122bec3291bed1566378880e8aab0c9c22c4553895a402a2a4c70d0c8114e639186c88a670004104806088b70b9422d452d83a6071c0ea8c928a2b0c3c37f8e9c8a23350c0e78d28833b06747f744f18de20a12247cea302cd116e000821487d70be4105814287bb000417282d504290efe1788a78877b12bc1aa43ada006371480c43a181d6096c79581c719c50e7681b840520650e6619d816684fb11b407f827c872b1d543e74377861a1744779436d86763e221abc33904710d5627883539c063fba1a7c32320510b9e0c0825b1e550a7e33287030f450a1e2e888108507173c40842818d5e1a8c21f42518ba217fa0f3c30f029107466f1814083530bc45d541a78b2219120cece0309ed065e1928fc683270c6c1fb418d865220620b4c4e71d35034e069865c828f4014399413d82e605d438e4135896a1ec43d4411f8ca22d62084c31b067903ee17e874d1b8e2ebc1d140d39bea1ea204ec0950721020e14f8ee88103145c28f85e080a318a441285110b75013e17d85b1095a1b22015c3bf01f5009e25d8708800b012c000880d075900060028027000239042aa8493093e0a0c015403585fa37943d4402b835e110a002c001071e11f400080271c8238b43f08a0918fd00060bb8035028e14b40288549000a00040278081181200ac1de83530c5238f2040c051000a0004027808103ce381c3f3862503b2161a040c001000a0764028862502ee00d40a3852d004e1a0410f8f1d009e0fac1528c170aba3a341288201010100d60288549000a000402780350c4a14bc0418bdd009a01545b287ff07f63042041c00100a2013c0028549006a18940f38e070fce1f8c0ec809c806b30245f4802b0a720ef401a835280a315240028001009e034c6068c4f005614cc0288bed00fb07442af862b0339014606981770d7e1b040848c5f0ae214ac2a98c63000a30340158549189e013c013807d01062dcc02880770e5e3b3470387ed101621d409e8c3e8213034c2a48c4f00020ffc01385e90c3e020c31f897481a7047c2a4800500020ffc069804f004e1afc0bb81990a9e0d3c1bb8fb3028e15c408483bf168a2d3459c85330cbd04260bb854f028e1524002804f181204245ee80550ff5047e00083ff01a6009c17282db02ee047c60681090a9e17a40a3808304662f741128a5c823f1524002800107fe034c02786bf02ee00ac08f8c4f0a9e0d3c1bb8fb3028e15642b88be918a60894047411f800a00ac038854900020ffc08f83af01a6013c2998e791c0e1f9c0418169069e04d430b8f8c82d314cc041804f02d2411c5f641698106013c0bb81470aa6318c43a813d8d3a000a08fc00107fe034c027802714d6020e2a4800500020ffc06986bf02ee07640e68c4f17d20d3c1bb85791f6500c630d8f0a800b152400083ff01a6009c0bb80050062020c58d8b0b0332153c1a7813515ea051c30b855b023e2c1a041c083034d04d600083ff01a6009c36086bf02ee06642a7834f028e14ac30b85590ae22d345f8811f839e22e2084c6c10d7e05dc6068c110a9e027e2b8852a8107018c01e80270f4d00c6002800107fe034c02780270d820b9435f82db0926127c0bb8c4f18122c5c0cc854f168a051c29583bf17d215c46298233044a2aa41ce8287087d001601380050002013c0138b17161614bc1de80311d623b8a018cb170abe15745838e05164d001601e8f3e8003001400080310a92020c58b40318a920004002804f004e0b9416d8031074205a45f440318a92073409a8be8800300040189057182100c600080050062020c82c403180020014018804f004e0a1c1f68c6d013e185c15b8c72813f14bc0848bf1013e1f8a084cf1d05160a94638855d0c8e15f408f87e5188620241ca867b08961de2000c0050002020e01e80630732020a000c0050ab600c430c852f009e009c17282db00022c2c0ec85810fca1e7c04483a117b90226112813c800300142ad80310c3214bc2d2804f004e1f7c0848af50c1e2c8c7a983470ab6013c0138edd0112000459387ff1c0a2c1a084c04f03b23cf404fd03f0fcd02061408d44806b3a3c81e4031809e009c36086bf02ee152401a8c09189e06642a78b45028e14ac0188be90ab215c46298225011e020458b408f839a01547c3403587da009c17282db006a0e8401381cf03b22c1c040c3991d8500d60478035009e009c36086bb0102317c69a8377082e25b2040c04f004e3cf43f38e07013e) (ReplayFast.packedGroup 6 0x137437e832d0dc9074617781d10b750ade3a68dc71ba90a962218731087d0a3e18d828185d612d4772427f88223c8a129c4bb09b214245da86631b92199402480bc843b31ac0a7420b8e9a371c32e8ddd0d8d081e26e84bb0dca052437341c38c1a09fa0d5c6f514f505be1868f450bae38242e2852a829315bc7348e0882071a1c355409f8b3e027a073ce9d0cd60b3c1668e5b0dc617ec7f340dd8e16164c321408989ae014a03ec74b102e01da02ac4b517fe015401a407787461ea402ac0950b4a0e5a029c3271b86208c3fc86dd017617a434b4051895a133c29c403781b23cda015c729175500960288053004a00ac02a8b1707de2dbc1f68c5300022f2403e803717d201dc2b18f211689015602a807d8356037202acbe90d461a643578c5518ae30ec323856500aa18cc15b405580022f2429f8be900aa01c40f781d302de0b9416d823318a6089476f8a5b114e1db41c08e2b0fb630247d3859d168a3c146274051820601440e1802500561a8c34c86af00fa039c1c58c4717ca0fb42ae8c430c423b4404440e78056040c000805300a201c40f781c3004a1aec35e8a7101ce29ca028c103004a014c01582d509260fb4028806300ee0d14283816d00fe00ec0a4405185ca0b6c11981c300020b5458381ef163e18841128a610c7208540288a4a838700040ea81cf1779040e012810303570b9416d8e1d056a0872081c0dd0049039e1ff83450a0e29b40738a6881d300040ea81d91605023e0148e7c80fb000429a853117a5013674f8798806f07540e38be8804b009403181ab1e4a00960d5805300560004012803700a201345e48209189d01460008b0304122c6a026c02b00a606ac0128037011e18ac0008389009a2f3429a802900fa2fb44ed85790ef201bc24c849f00a218fa026c08f0712076431580010a5e082407481ef177a29bc026863f07f62d7a074c08f0d7601bc2bc85870fd21ed420485b915ca29c439f8102811f14cc6134037804a000401b808f00c2309c58781d50a6a00a431387d51c561f9c2bf855d0415023e01b820d004a18ac04783fb0c7e262a047c03700020834012808f160607540e1857900de03a20e1caf900020b9416d81ef04620e9458340e981d2000458181d50c56087c1038e8c811f18ac0008499093e0e240ec8a4f151e07bc31f806f0ef215e4028c60503861abc15282a308d100de01b802500022f246118c4f162e18a429d81d3005239f43af87630f3e1fcc3be8253043e0a041dd8f0b18a60fec2b88b6f00a2023a140c045041a0d9428b82811d4e2dba140c21f0446023e5f4806f01d100de012820d0946124c1f08037011e308c627902d1689023e012820d011e00dc4c18389040f0e143578b12806f000410380371799081e10482071691023e0008061184e2c3c59f81d50c4e1cd4326875f043e1e7c0478be100de15e4074c1030d01023e02a8e7a804b083400086c10d7e1aec2a68f050bbe179430b862f1f5a07bc140802500c22cfc61582e117c1009617282db0466023c0e78024811f00045838bbd17e23ef459c40258002157c14780e916062f4459a8389044a009404740e98a6a081c0748af4851f293c5258389044a2c7a140c00117922c5c5a28c5317d214b41038e84841b000417282d504263c1422d420b8d3230ca0d5c02b0926127c1404103856a070a074c389005201f2029c6ad005500de1058b34805719ec0748c4b00561ac462d402b81d2312c3508c7700022f6429a855d006e2e6c0298e2b0fce00ac61b862b0afd00ae0748c4b005600dc5cd80531c561f9c3b187f30d4231dc1f68c7303560f540818b56835715740008bd90a6a1b0435d857f07ca185c7738c68820700045ec853507760f4c634820d078501de0318f0e80a700045ec80970d5231d201bc02b01d210d4625402b81d2312c3508c7700022f64249849f18361504147802b165600dc3588c5b00a62ee480683ed0af20fbc6398bfd16fe22dc5ab84650d52111a029c121173600045ec8541086e31d47b98dfb10e900de01b81ab18b500de0158b2b186e0a3c0008bd91836150401b80e918961a8463b855d00fa18ac6978bfd0fda1de4766845d00ee014c5dc402b851e306c031810318b60fe461b800117b200ac7878b5687f3018c0008bd907da3c3c63983f916ad0a3e60d800117b206ac62d838306f62cac61b806307da31cc7878b57051e15e45fe862105c30894326428f80c603a46258f0f16ae1a8463b800117b200dc1a3816f201a0fbc5dc8b7f00ae3c6c5cd80d501161c643b68ed31ea22ff20d5c0e90d62312a081c0e91896124c24f806303da3ca46a040e98d4231dc24c82db05c2127c23580e91836040c5dc8469089a1de45fe82a9051e2b241bf838118b632fc595410381d2306c3508c770206316c0d583811e322caa0d5c06d0d4231dc074810318b615ac36086bf03561b8429541ab88d6124c24f8545087d040e0008bd9183615741bf81031ce903a635080e90ad606ac2358bb902461c22074c46b0d4231dc0008bd90932127c3748c5b0a6a03a480787e50f3e1c545dc84691da61de45fe47158d421ba40d5c1ab165611ac0938709973610f435941ab80da3c92074c6a118ee1ba462d855d08d6126424f838b070a2cac61b806307da03a41f7837518e631a45bf846907ca1e543f28bfd0f3e))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2c7d88213015a17742cd85270a3a0cec299882f06163ec40bd8177042602b42ee86330b4a0cbc19a86e10d1a0bc443346e1913e226444881a909622d843cc45338a6620ba35ac33705d11a86177856e8d1b05e480c864d0f32245c4948dc709623daa326c6e12031089e3fc82271f9d18be2598bfe8bcb071c0ea8d5482af096c7ba40d18652179200cc019003a055c06845338c9a3bd429945c586360c5c46b452980260074294862f0b8a02c2326cfb9023d14a60bd81770a5218bc18682128a5305ec0bb83030426080a1ccc5ed17050aa61f288f68227044c1ab83988227210c417811305520a3c7f7892106231d343e783e48553044c1988843105e0cec0bc817d0d0e193415a82a9062203e429487d70d1a1ad43cc468d895e0bbc0bb833d058a2d8c3a380eb07ca3cac09481d3115d14a63a98fee86af1a3423985290d1a20bc433811f055e047c25a84d905de006425b84210cd230f415b846901ca38843cc81d106ae2eac47646958ca21a82294c68d0a4e148c28e85290d321a542a584b70cca09fc7ce46938dea08e2346cf330d1a2cbc34683390a520cec08f86bd0a3a148c0be8139164218ba346c11f0a4614a434682af0d251a3608f82bb003e0064157811b105e05e40bb86e9060a1a34474891d125222cc33c81011a0e071c685468d823e21ac18d868c8dd3047c157882f10b21ba418d82ef067a1e5c41186df108d1a36177817d02ee12d4355868d03a11ba64638249015e22d2373c4dd1fa51b8e23e85408dc31e5c6e188230d09106638584188da30bc457b86c68d6b1d347f746ab98620cf2326c1390c991a163fc8dc11f9d0e5e65a8d1d024233f2057c6850406004c00e884b10721ad415688470d5602bc417816d072e19b443346ab8d6a0ab442388390406212c34286510da2219c0d487970f32370c6e3900b090612b473886ab10651b4635a866d0d091ad641c82030d0a210c4258651056a047c423885f062a186c3cc8dc70aa6198c4334397862a00d439085a5072e2152355c15d10bd1aa625684f28d4303946e446858576047c15a8203109620e4423816d10be0c543508867118a09342d285b910c6215426186848d431e8c37f862e8d231a741ec468582f2004c00c81770b2607bc03f820908fe0d6481c467b804a0262326c6bd067237ba319c3370b3705e40bd859a83cf13240f3462f909620e412688628c4f0bec2d884070a150cfe3ab8e1284070cfc101460d844e089466a434388e240ba104c4171631080e1a182bd068a080c10488a284070d0c1a282b9023e0af41598203041305e40bb8bfd038e2f62101c6b50d761af40bb88a9116622d445888ab05ee12b412d832115e22f6410182090f1631921a1c17b003205f41a182e9026e00bc009801d015d17960bd817d05fe3ec47d782e88b8b176c1868fb08a83136c2a0456f96c6396220dc74d1b8e01da1d0c13f02c506ae0a58162823f007c009811f02c203dc0af870f083600640d5811710861714437889f113612d41d082b311210e860bc8101074215ba2e2c70f035605844338859105e12d48148327063e21ac0818846888312d4814438d88fa12dc13f41ab88fa12dc26c84210a120e34220411f908606ac20d8013003e047c17585c50272057408980f706ae12dc61e86510bca22244948e2311d9179625b8c3d0ca20bac23c84d90bca221447480eb04b609d43c085fb8f3216ea2f2c31b08420bac147833d0f32371c5cf84b110fa36cc2efc0251c690d5e37a83568b8b058c09b8e47035611e426c85270a46147429484210b8a14241b380251c6a129c7ce86a32071171609b850704fe0f9c2d9c0251b95047e0d5847909b2106c00c890105ee12dc210811f0a1216cc449838d0882199432885c508d203e47108103120a384c3ab8dc7082623f4365854b11e5171633786850d16241447183211eaa2ec21c6c51d002602f41c68fb5072e0d922d9c1ab084212dc20d890105ee11e4009801f02ba044c07b887711c6110c075825b0ca2387c32e411f8356108425b841b12020bdc23c84d90026007c37a870b0a0e241447e85b302ba03dc43b844301d6047a2d9c42102c6224c09b8743102e29e44798099076200946d981451ce506ae42181ab1095161e23e854a8357106c0d5815d10ce0bdc42c83ad1065157e23e835189b60d420d5c41b10ce20bc421816310960a3c0d5886a8a831c2c1a841ab8032007c0d586f50da212d4409874d0f320bdc77281a9062e09ec464411382f205f419881130d160aa214cc4b70531125e26c84791e8d106e23e8fe1003e004c07b855f0e0212ec28e80130cc6110c2a08445092e0d9420d85088adf0af4446455f8e02152a2a0c5270a3a3a745da830d0bc114ee17a8ee48a732084394861a89c7138c7654533826e1aec1878dee8a631a443b544a38d0619f47f3866a893316cc4c2898b0b5e2632249c86f177e2222232c2371aee030a00ac015001a02c222dc767029d113625b83591c1a11ec24e844086ab1344257847106a9111e2ed8aaa876707fc1d944378f2e186a05ac6eb0169102623684f287f302b475e414982921b921f2c46d0b090f4e26285d50d7604e42748e3508460ec41fe83d3013e10bc36b43d5861e13240798fe487a70ec41fe809f09490f0e18d861a874b07dc05080c71f990b861d88dd085ab) (ReplayFast.packedGroup 6 0x208c23d84bd040e1232362c7990e5d11163968879120e0c9c35b8131088a371c36784b101de03cc07a88f511b60bdc36288f901fe11645c1875b0bd220ac38588ff114a232c2fc86968d8b0d641a08651028a1b142d28eb2888b0c9c39b40538dea1cb435b813106960d240298907064e11143bf87378eae11641b388f8888b21e425e847b096223d42228b55102e3de447c405382961cdc02981628e6f1adc098834b06921e3c3cb872e80a712c425e83190dea11ec39b875b029e116407c872f0f2e208c2468b5500a6248a39bc79d0e5d113618c845a888b21e422688f5082a0d646d980ad088a12744608651169e0bec5b5473180c60082246c919122212347d2444d889a23d2397c2f120311cb635b813106960d2425a82fd0f1e1dfc3a58797102e1d5c32e86c701ca19441a2872301fe40646e488f88e47384c0a78319120d1c6617e86ab067a00d432887990b4a1d3453e865d01ca372448d85af12211c5625885af1f211c2625a84b110fd1ba62d787a8826b16bc09a46e18d6e0d2c1a4878d1f2220ac75c468f89ba0a5a1d9c161110109de1a580ff089d083e10782768753030c0ac43739c1e19b434742cf83ee0b3c1338215075237b2113cdc31046089a0fec3b1061e0b5c1ea813709821aec25384230c660ecc21280af0bf207f41b98020894704dc04c83b109d2033c13d84a703fa10942518c5c8daf17443768fdc8dab204c5e58dce876f0dbc261813706ce0dc40128dcb076e0ee400c46cf86920d2c3bf450b85fa142a350c4bf16b21dd4072881f178e394a307c591082e0eba29ac0691c7d0c0e25d86d682930cb418184c5029109be37a860e830f09bc3b28186803f14d40ea857e8033006400f451d80321472073c01901cd052600c814882fb00640be4179803205e2251c01909450f4e00c83d2813f006404f41c38032070a0b7c01902dd007600c801c84ab006412a468d80323aa20fdc01903f5199600c8d2282170064085464f80323d82303c0190c0d18e600c8bc28c6700646994609803218222fbc0190bed185600c8bd68c1b00645ed4239803208e22fcc01916b9175600c8b468187006406141eb803207aa2e2c0191f65170e00c85f88b7f00647fa459b803216fa2c4c0191c3514ae00c8fa28407006436a40af803214aa010c0190041016e02d8eec8033080c05780190492212a057c8370b1202ba101c2030b13080400c41cb9a4e072c6a981c9196d072e0eb81cb1929156607e8557834234322a2c5af006914ce239854a8a5317a47624469884211cc234448d89b2395a00fcd23003d0d8e23b90311db507fe08a816a82231f843fa4013802618141b784e1022208d478e823508ee1a2c2248eda82230d9c0128477022a04420b3c2f11bb5045625b8540822304540888164822b108409b84c31e75004e2c9860500261a6415e8643082604440b5401f8986386c61e40138222108427080130d822e541db85a5001e129c15e8e468027044427084771db60dc40b38605003e004c154811482cf138423b836f06e23b6c2c981111a461acc15e82b50e16388461e84c302cd0446302842108ee0cd413d80cf06ce17d4088810d0a52164c0578db9046e3fa401081b505ba07fc691850f0c9e1acc29581db06c6155c21f8639091914a67b78f1d1b71022e321859f0c89015e55585a50a15002e02b808b0015149e28b83648a4702643bc451d8982198c37f866b0b9216f436986b3059e1624669852a8847108c71a42a39c8e150214dc5450a861b3a08dc011001a046a071c2a30536038a188c3111fdd128e085827a81cf1bac251866301cd144e0a58f4e8927052c1fdc4ed1ee10aa619782a8841312fc104435785d60eb21a0c4b70cc900de020803685af13142ea422385ae088a081c6f502050cce0008bc885cb0bf46ea42a99aee340a0fdc5f703f509de000827684a30c345f9423986662faa111c2e5168107ae37981ea840f0d64727417d86060cb40a4c6f1029215620bdc6eb1d3905e63b586130766144a089c4ed1d4605aa068c32d0dee08e2058c5c309e500763778206803320e4293852302f205ec0be801d01620bfc7d885a5001e044c06885d1023e18541a0883d003205de3068ce104463562068c2ff1f62034415c82b302c2056c41e884710ce20cc2d280fd063a217c25684d1029e1d5c4218dc705ee1b22089c17b02fa1af419682e881a3219c0bd817705fe084c04a8fb10b4a0e4441740b1907205ec0bb80b11f6236fc186830b10960d5c417817710ce217c3508113108d02c600e88391096034418982510b4a17442e9886701622152068c0d104a320f41238862823f1aec7a040d18b4a17442e98855001e05ec0be80d105d20c2c31940d18d7a171443380b185e212c47fc401d8a5220e4009817b003e05dc00e8493027e0344128890116c61f3c1fd875310421ea43ba85a50ca2085c6df80b101ee12fc08f8c3d055223ea1fdc4b502f605dc1d18813012a377c46c425182f215f41fd818c81a31aec0688250892720e424986bb01a214ca249c83902f205ec0bb859b065215f406882ff031a1af41ee82130a4e14740bc8605019e177405684928b37212c294c529107109460bb82508a530cec0bb859b027e1a34128c30d04a214a2346c59b027e0cec319c35702d9166e19d85270a3a05ec0bb8533105e)) (q (ReplayFast.packedGroup 6 0x70c1d9860d05c22c120a2c053028a2182295c4d31b590f7e26183b11b660d64205842507be0dac05144a980a63d9a1e7c3cf094d128629c8f6a891b102c5a740a3814602a401042c79d46052c163446188da22720a2c14508da11c4428836710b5113e5c7816a8853026442b42d789920b5a164c31501610516418814505910c0648f80d112050b261db885a84ab0d2c1a4813109a21faa086c429021a03b472e418589ca1aec21086631cce11dc0c2417980a605b20a2c83104ee05140bc82c9109a04041808255095a21a409b810101f21aec424885706620f542748f5d0767118471a434789d2234212ac4cd04a90c0626684ab109a095642482af108a0bac12a42c9828a05e4163c05302d509561a5834901620b1c16487ea82f303fc1d9414584ee09540bc834b099a113c39287d109e612b40a283470696133422787250fa213cc2568301106a1aec266834b089e1c943e884f3095612a4414815b11ea241c1ea848d0a2a23fa246c5830946232a180c347106a13ac0be884c828b09dc1a584cd089e1c943e884f3095a09540a2830110d1118621285d486030c3c0bd414584ee13341a5844f0e4a1f4427984ad10521efc394830112560c6c36f861b02890c0613b84cd0696113c39287d109ee095441487bf0e52118428a830088c321b418d86230db90c06493831b0dbe186c4e082af11bd09560bc834b099a113c39287d1060221e4354888704aa222c32484ab0cc621fc0d6901f10e609344414255899a0d2c22787250fa21aa4443887109e612ac12a887e86030d2c266844f0e4a1f4418084f282fb13040be4301895a1c420bcc34b099a113c3df875d02621d040a78a7f1c260b2439d84ab095a05e4445887910fe221c11cc4e7029105e60a783231c2605e43918ea3125505e611c817885af139c0be41799206239446588f5061e0b5c0bc42398602215c424886905ae1bc411c445581ca03cc077812b01f218321d9c15b10690d1e450815b120509de029886081c306840c1405381c2014c42641158dde0462029c11502c221b40af883505aa19bc37e8203068e014c1a58277123e1c5407f84a10646046446a4277868e216c16a866f09aa1adc098834b069203fc22a87b90efe12d44184115891a0d1c0708053069609dc47888f910f2134c0ae8895064e03fc237811508b109de24686c5064e0ecc246852b068e014c07f814f0eb21c9413b816108c10ece2468347076514ae1a384d309ae22040ad889c891b14ac3878ea308fa04fc0af848d0a961c22246c12f0d720d2c1a4848d09a61dfc3ab8555106914ae070884c891b216c1a3c473068d0f161b8807e868f038442681610ec214ac1a3870f0ec60f144418413092d0f16387815f06960d2409784b3078a1adc432883510da135c193878f040e104c3a587471b0d0f16259812f02be0d2c1a4886d10d2219441a86b90fba1c1426b85a50dc620ea1a3c15f0a561d841e2812f096604d41dd834706960d24434848d106a1f7435c84d70b4a1e421e2c52b0ec21b1439f83c50e233a8c44343c582620d1c1a583490d6e12c41e287ad0f1e135c068888a8a571d84029852b07fe219438884968ec730a443247618e1e152c42b47558cba12d476c47478246197239fc5a50b5e1f74443448d81c2014c42b8831091a14ac09a88688e131c2444384b312291cee1a5873e8d2b371c3a6865d0d2a1dd2234c4d908d101f6044807c8cdb19b40d64715923e11bc4864461910211bc43d41159cbe113a070c47d022a038213fc3b1097204e426d827b019e1a5c3088ffb08c2043e01284a681c3136c432827f00a6215c25c83b10e2a21b4012873b106a04e42538247107e09ec08780e108c23172087c27b019e3dbc0878d2b0d2d1cee18d827f10ae02243cb861b108a3ee439788688e2b09fc42b840d097211f4347457586ca0d0224dc6f909ba180408e8413093615d47ea46e381363eaa350c4b30a7509fe1e3827f10c90f1e25b86e284ff0f1c098827f09ae1a84434814b1fc23cca350c34b06921c5213fc6a104fe1cec49586f50232091c46a473b9fc21cea13fc347069209fa3a0c4d504ee397c801473b878e052c79943c7878e1cec0ae88308e77014c1a38349112e100c39d827f11411cee1e38fe110e10f1e029852b078e04d443484b31f7221b4422831b0a750f1e1e386a180a614ae2018850878f0f1c19c8337048e223a1e3c13509660d1c1a48869003a14ac18686a10f660f1c04d883a8d430bbc39487530e662eac45f4135868e0d2409a452b8a56093441d4297866e007213fc2f109621a82029c41108f60a5c029873b114212ec13f473b88f60a5c26f88690e3312ec38085088dc3169431d46a18b5e1ec453c409d86b21a843288a7d2072169404e8e72852f014c41a847b096e137c284815d106212d4097873b052e21b418d870b10ca1b842698718852f014c41a84df08f612dc14b473b909a057c39d473f8d9e1ee4227473b80a620d239bc6510d921cb62d28a7c8d8b057c0b08870891b2134101886c888b0c3c00e405380a612ec23d827f8e0209fa103c13106960d24245875d029d014e1c680530dea24ac1b3891f0e1e240c1ab8bd5028b238415788ea80a71bd402984d710d9014e38786f500a606ac222831905e2116c0a2850702621adc36286cf096203e407f872f0f2e) (ReplayFast.packedGroup 6 0x27c41138797030226b4193861a834f02344cd89f1034e27bc77d89ed0bda08120d3c181135a02344cd89f1044e205c3e6874b09ae0c9c35c813105ee069c4f682451fa225c4413882b0eb61fe4110871d04b60ac44de41a785ee398449f8a8302c227844f584b109e613d43648fdf07fe169438681a6830302344cd89f1044e135c0c08987048208fc4f689cb04aa31344f74255902e1f347dd82fb08b6278449f840f02c227ac256855309e61b24328846b0e5a3f7a0c0c08d133627c40c083d713da091c2f689cb040b2e0c0cac2b3032906060c089ee832b03f44de4181811a266c4f882270f2e0c9c15c89cb02230bc419e408d93e2044412a8987032a02344d68255130e0bcc1028181139609244b8864d036a16fa0c0c9ad130e0c3c0a58707057a25c47bb8181056626f400b80fd1a110956102828713da13e42148254811b08140468987051a27b4126829f13950a365ce8204811b0ae44e583d7011a27b2088c9f113de0d244c38111032b27b4126824b13960af44b84111930e0d2c1028111139609244b882fb056a0a32088c16113d612b44d6898702961c3415e82b312e2005c4de818101fa40bc684846b032a1ebc088434b8572272c12482bb12e10d264f789f1040a11d44d682f7069227b427c81f706522de440b8a7913c20d2c0b084ad13d50d264f789f108ea26b417b82050692272c14681f7064e0cbc5bc879706790d261a4825488eb0ae44e582f1055e0a366ed89bc840b24fc23a89cb040a27bc2718987049a0a344f68549a03e2782271c20513de138c2a486ff13d9152623a84f9811a272a271c2051f0627ba254c5cf1c1d0a361938720840b24fc23a89cb05de08144c381f7051a37cc16685bb16f21e5a146c3270915081649f847513960bbc19386b90262092422d89711b86208c34281b1137a2dec14687a9040a1e2a245c799067911d615c893f135a0af44b882b31a7226f2230c10513d5116e25a874b102e0fae1f587a8888f07dc22344298652135c0fb844716f227843e68738872b03bc6d9434b865207dc5558b790b4a31921a4c4ad05ee0ca426b81f716f21f3440b84f50d920ffc2d286050a910c0675189ee843f39cc4eb41f5872a1ce2082c14b1e2d023610f8319049e09344b889870ee207dc4de808d135a06246f08095020a0c142ff893f0b4a18bc01a89e10bb627ba082c24d130e07dc1278971043e1dc44de808d135a378426b80ad13c2376c73882f11b8627bc3e681f50e7227aa046c4d70d720c6409882eb04b636b480c845b0bd61e5c0828dc30f1602343fc41f58e0a27b4123899b049e25c43b889bd1bb60bac7dc89ac811b02340fa41bd861606f44f786d7052f0a5c4f682c7848e266a0dec14b058e26b408186f5137a005c07e82bb12e204641cf899b037a155a163c2f10d6e0c640a58103137a096c80c87971b861e1407e8291029a08a40cf80bb1fb63e6a13bc15d127d09560b089ea82f3057c4f54145896227ac60589f1099e1ea440b881f10461f2427a83ff0802275c38682b30b2226f432183211f6d050e2128c5c826b0bbc5d54053828a014c09f817880a7014c2de886c80a7014c0a18277026a0344230413580a611ac0a28ea310d20bf435b8277095e04bc1a58349026a0954245878d0d9e1aa43a9881f0f9e03941d187750d9213d404a86510b4a0ffc5d1885684ab014c2358ea310d209dc0a284cd08e20344488819b1211014e2de805310d9081e23a819b88160272029cea310d2066c0a2813f00a605920cdc277028a12bc1a583490d6e04bc3f581350d7a133409c842910b504d613b81450336219420281348287051413b84af09a20b1c0a1825509e61adc3e687cf1b861d34254890310261b8a0a1c1430d6e081a0a1c6c5058e09dc2688145095e04bc1a5834909161e343ae881f0e12050c3288775060229fc47586870cce196c3034301828a04bc1a4834b04ee12bc268878d103e1c240a186510eea122c3ae86c5058e247c18084f901f2138a180c2c7028a04bc1a4834b04ee12bc268878d103e1c240a186510eea0c043624709828a04bc13b84d1095e1b3c3e783490696122c3a986c5058e03943548dbb07ca0c020a1c14504ee12bc2688349069604bc245875d058e050c17782f505fa240c371c8e1055639c44754143828605140978349069609dc25784d10f1a207c2d287a9040f0b1c4344143828a09dc25784d106920d2c097848b0ea6050c04a846b1f921b3c3e784f507fe1e3440f82c71c86081c3d48868840f051413b84af09a20d241a5812f09161d4c0a186cf0f9e13d41e086e311ea081c18f88e705563fbc46e4207828a09dc25784d106920d2c097848b0ea6050409182068dc705140978349069609dc25784d109161ca480c46c5858e09dc26885bd028a12bc097834b069224ac35b82fd0d52122c3c686cf04aa03943a9881f0f9e11ac0a187750d9213d404a8baf0ca216941ff8ba3123107d60fa873c8b9319a469845bd84ee051425785bd0ea6204c2e482b91089172613b84cf028a12bc1a583491fda1f3c35c812f0fd617241f2847111f20d9c47845c984ee05141a583491fda17ea2dec14504ee12bc097834b06921ae4267848a8a3b14742e485bd0cff1a2433f80ae8d530514097834b06921d5229cc2ef020e135422d42e187622b820e1c35f06c2))) (q (q (ReplayFast.packedGroup 6 0x236273808c813b2eec738408d8dca19f430a407787660f4a02bc057023a01dc04e899a80ef27b402b8077139602344ac8b3d0261027603b89cb00ae047410f4057813a27bc4f88057099e27ac380808d12b2015c4f884cf13d602744f7815d127e01dc4e5831b090614ec80089ac813b27c404e893f01be278402b84cf13d601dc4e5831b006a16bc1e389ec81bf015c26789eb00ee272c18d8054813b015c4f884cf13d602340ae895880ef015c046895900ee057c4f584cf13e2132c0be4077811a25640af808d12b201dc0ad893e80ef015c4f584cf13e227bc046895900ee2cf46eb8987028e278203bc9eb1336015c26789f1181627b415e824512e1015e046895900ae27ac03b84bb02be272c04e89f10dde09444c3810504a90276046895900ae27ac13b808d12b2015c4f5815f139602744f680df026309344c340df80ae27ac7c98076813b01dc02b89eb011a25640af89cb06363ee44d6853b0966152203bc08d12b2015c4f5827713de015c4f5809d1396037c4c3807713e205e44f6808d026225620bcc4b5011a2564373899b062e14ec4d682fd020607ac4de81910add01de08289ed0636037c4c3805713d602344ac8077104e229436e899b0bd2051619a8e18820b015c1e389ea81bf09344f6814713c202344ac8b811f150276046895902f2015e0468959013a015c0a281050302261c0d389cb01be27b20cacf150509037e18d8139032a278425584051f8628142f4899b066a07dc13d80cf023e037c11d41a7816a27c20c0c105139609540a2c0570a2a027202bc05713e227bc0468959020a272c178811d13da41244f08dd7058d04760468b2f12b1015e4f7809d011a256408e810513960bc40a289ed20922784123899b066a09ec0678b3301b207dc1d284c7015a0c2c02b823104260ffc0358e391c9d051608289cb013a02344ac8a830bea27844cd814507fe10044eb85910636090c4b881810b4a18fc2f486dd105a1ca415d861b1359060618d88c4828b0c6c17884ad15e504764f7808d12b2261c08289cb063609344f6823f13362e044f085b91189041604e808d02b6256204ec09d020a047437889cb0dda27b40468959028a261c098cb3d058d04764f8811d13da02747e0893f011a256409c813113c207d439c8405044e261a098c11d013a04142768145130e06b409887ee828b04744f68131049a272a098c09d0e06041208ec09d0dfe041204ec11d13da02740a28987011a256459e899b0262091c4e54131813a1bdc082411d8302027649f89ef05fa0414276811d13da1c4c824809d13c104764f88145130e24fc4f782fd011a25642fa899b064a04744f081311396081407d848a82631c34082411d93e202344ac8145130e17d44cd832509d224fc4f78131081e208c36e85e91e1a032c08e8f6c83031bcc082414593de24fc0a389e1037a27bc49f814713c2041404689591702266c38681a6820b02344ac8105028a27bc0c089f1098209420c0c105028a27bc14289e11f8202344ac8139030227b439c8405044f1f3441188a5133607dc19a811f04f6033c0d589cb1c4e3f0a0d5c18d01bf01ac06f4181828a27bc1bb8104828b06044f8828d028a272c0d5821f848e27b20d5c08d12b206040d54205862e24fc17e8fc115e5060649f8fc1028a272c0c0861f09e906060a289cb127e087c4f080fb0bf50516276893f05fa087c4f0904913da05142d2820507fe10040c08644840b24fc7e084f50f9e1d347f78204843f13b40b6809d813a081615c89ac820b24fc0468959130e08144e5821f13e204144f0823f03ea266c30189ec843f08144e58987127e0c6c082872113c1041610289cb130e09544c38105203e27ba102c9870602041649f814713c204140dec9ed0b6241041c883ff080e025475e89d6820b02344ac810503570f444f84105927e051c4f083b1020a27b42d8904107220ffc2038095043d0416046895909d224fc0a389e10262103c5c0882313360c9436e85e91e1a01a408241a7847e272a082c325020a04762c88e3e820b116c2948642813b24fc7e08fef0e9a1f3c27a84f307fe11ac04e8fde811b023408286eb040a041408e808d0992069a08ec11d13960814082830d011a11843828296834f0e7c0b7411d82960234082820302c9041608284d113d602340d389cb023a27b41238226823b041426889eb040a023437c8413023a180433e839f0b8a07ec2c6863a834f041426889eb011a1bf408c81a680ef0bf403b41a793360b5437e832d0296040c15e8e11137a15dc2ac8970820b27bc102808d020a27ac0d381bd02c2272a0d3c1a713da24fc17e81ab0eae01de3a68dc714f201dc4f041ab811a040c73889bc834f069c0d5410593de052c276816b020a1bdc046410585f627b408284ad040a0cfc3e684f509e61ce41ff8fdf07f2278219fc08d09ce370c7388c6113790bee0d38512851b04644cd4255849a27b2113c99b04431bd408c4205930e08144e5808d049a27b43798221133604640464221840a272c11f8986840b08144cd8e8b011908160d389ed0482261a0d3cc0b0119065626485db035a0ec40568b33087a0f8a0c0c59113ad04c63a5881707461eac3d4408d93e202344cd83270d7204c40c089ad034e261c11f823d139625c415889bd04b63d240ca833e834f069c4e5808d1336) (ReplayFast.packedGroup 6 0x27f44e285b9202507e670a84ab099e409206ac0130a720edc81180d483eb3a8c0b640d58bd607d40ad80d483eb004c00c84990a1607d426781f905ba27f20fac37713f207d44a2450b92622634285898e81ab274c26780d48a17133c28546019262204c4be45fb86de19922f8c0d102d517ae1db8f168acf3ffc4e84559946a093451145138a2606a47d48baa8a2728941bb8a3a898303f418f83c88027004c0cec19d1332144c26083b71d463e62289c513033a122412089e48a270edc2608c0b033a27a419284c1033a1c34276836708ee2754238901b1f8e19bc0b2855919b6159c289453986ce0e72200c15b12c106762f5819d080214e42f885f586ce27722f8c14706ce0edc49d45eb833a100400c836713050b7625582dc8b0f27e47dd898a833b14e426080d10b0e06722edc47115cd161e2ed83670b0d176e00c84ab099e13d43e7874d06ce0edc5a9873306ee25120cec4c10a7217ac0ad801901a213dc3e78dc70bb6133c2f382b90339179e27b87cf0e9a179a2f5c5390032130406884f70f9e371c3e68dc3200e38a473882b312fe1f4c4e145e78e661f4c4a2419d926206744be45db93fa3eec4c745d9948e3eec51345c7945e288229ccea3098114964a18733131507e64a3809b131d06be18581ae812707e40494373863e14e2184c30906e5031e29280c684eb0bd413a41c38272070a059cb910165094e38082528b7b006402b4393872639921edc1f707b50ade17e82b68b1b0bbc355425388fa094a2bec31706360c64518451d862e0c6c4d144898032261221fc4ad083b0bc405843e985e20bbc50e43c981d63bc20fdc5af1ed5035600c81fa8017035400541fb83f62722195c23f13190b761bb8fbb0b7212241e4421985da2eaa106c1a9138107ee4e88377130106fe32382fa837311dc28e866a831b14540b6415993ca27a42f68998818f3ab404f4043876e05b200cc4c1056613040218159019e033406382bd00323c742be4019808613b40b286110c1600620acc0430982063415e8f1c81bf07dc06f408b801e06e480a4043837e1074276808b00860592045c36706de138423b8421026e130c38d8a830bae199421f8443041a206c79a85471d3208641f4863c8087130415c8367098206fc20e84ed02b611dc1b880430ab2193c34d8e9480870bfc19582bd06de11dc272815b08420564045858d0d4e07ec15284910b7a1a6c66982dd008516f631686371fd5022e1b78477011616f41f6863c8b0f11c44ef455392c240bc4e2441d89821c340dfc5c7083a13841b781be8a5317b47e3445b938240bc4ae441d89da079422d85870b8e0d9c0428025013213b41ce841d0aa5116e27084c101a2171c29483b106de116c66f452992ea25944b7897906c712ac29441978bda065a0dfc1bf06c5175e3608d3a8b9f24cc07589908b9b38b438f82148b8f0af4260426983b207346aa41af966602b40d742259b32345c6658d8f1a96018439a855b044a22ea06fc1b701be192c17441b98b4a1a9206fc2690372037a2e2c1b703191706522902f15a116fe1b3867a801310840048e628433190c2b8808a8087010c10c45bd8b8216f2045c645011616f632786650d65116e35f845b07b916ee28b8f5e8b0f0d14260456f82761da22b6c5a114a515660b281531ef503a60748b16839f323c0e78ca6835f084c0d7854f8432153c10945539a960734656454986ce0092049c02103ce024a1e2c367078909d612d80eb04e914f61c5837f193114a6202858083f70dbc0fd4521884211dc7fb442988ee3dec23b86890851144e1158d5089f30fcc22b44e385e20bbc4a244238baa108a265c13b18dd13061db8f888847108c052802089171af40fb86b488eb2ccc09b84c7015a0ec432f44659b1a362c6798d5d0a7a191c0c3426b84d614840e044618c3626ca22dc5d90b8e02ba211c42300410d2e6f4834a876b0ed42c443a986360c9454d4335866a0ea2214c4210cca19fc1af9034884707e46e6418b83ee0c2c0c543f985d62eaa0f3c0a103cd0f8e0318f008343068414843d39322090c4b340b3899202ca1e8cfe102c50a1e143816c8773368401041e7814e008206dc339011902ce1e88337061e04dc35d8cd10dd60ee43d18fdd0cb2198404086091662179c06d826b0166079a1dcc30f0dd61e8c73786390cb20ee21e8c6eb0bae05bc7a283b98c121a0c8104395884a0e5203bc30f026e1aec03b41fd89d207f21cfc4af09562862029c6470be217bc0298f0a83871af42758e35084a108c19c81c286ef12b427a87bd1f750d2e72083e286931c2c612433f8c0a104c06e421f843e3cea180c53705f7195c4038284858f1afc72242978d7e108a146cab1049a2a02029c7f30519002e029800a8267014c099428d80a61f02142c0530f8509de029871684c70c6418b8a2c8107048c6cf40678b4a003c2a182ff03ee385c2be85c103c615b403380af0d7e020a12ac70f0b0d08ee19a8158844f1be45b6421f9ed210942fc42058a0e140c6b741bd86b211fc30741ad866206b47ae418f863a373a076c1f706160cd409c85cd165a063c2e1823708ca03b45ad8263093e3e3a0d6c10b17f60ee45f341a7862e14ea0c0c2f7209105e63e687cf1046371c36e86c90bd21b82098c7370d8d04766f987ce820b02b46ff40df8b8a0b3a00ec30d0039)) (q (ReplayFast.packedGroup 6 0x2632096c0c901da02cc3038bef0259086608080ff12a104b6255846d099a13cc3e78dc71c52032460584ab08da133427987cf1b8e161c15583da81f7092c4bb40ed8166032400980ed01f604b402b80b50956133423681ad89e61f3c6e38566825b02cc0768f4f01f7056c064801300ae0b5c25584cd08da13cc3e78dc71c52302c74580fa81db02cc06484ab0026015c0d684cd08da13cc3e7874d1b8e18047dd873304322512059c0c90956004c07680b305720b7402b89b7099a11b4080902f09e6254c3e687cf0fa21e146e3874908b6273c05a89d114f20b0416182bb12d604b40e6829088b712ac23689b7205e2cbc4a941a1863a068216ec0b305723e22059c0ed019212ac00980b3035a015c266846d09e61f343e787851b8e26dc4d3902f12a60b7418e8b3d13290b760808dcf0cde02d41ec89d10de63bbc4e741ad80ae24e418889a6816703b406481ad0c0e0b74059815b08da12ac73f845b0956133423684f30f9e371c1ed894f1dde257a1edc46d099a12ac13e902f058241244e142dd81922cf478b41ad81da032400981ad00ae12ac0ad846d099a13cc3e68dc3065a005c7cd8539057a1bdc4a889490aee04042ab41ad802603240768057035a086678b84eb02f906b6255846d099a13cc3e78dc70e9a1f343c28f1709d6302c0d68fef057a3a6c4998937125e19bc08080e0835b26cc4d886e9126903b615780ec8303371c3a68ba681f71334255827d0a720b044d09049133d03b606480ed01f60acc30384cd134e3d3c2b489cf030202cc4e840fb8956004c0d68057099a11b427987cf0e9a03ea0d6c0c9028b310478b40ed8956004c076814500ae265429c80c512a505165a180c881db0324255801301da015c266846d09e61f3c3a68c4101f724e440989a681db12ac02b84cd08da13cc3e887490f9e1d34076892d1026253a076c5390b9e180a065c57d0c35032630480fb019612ac00980c901da015c266846d09e61f5c394898f0432271208fc46d016103b6255811f035a015c236855301da27ec1278144835b268c1218145857625e208fc1450956015c266846d01620bac4da40c98c1203ec06580130192047c4c782ad049225e208fc013019603ec30480c90956015c266846d09e61f343eb8dc30e52400c08f89a312c2263c1248979049a06c46dc89fa823f0c5c11f861b150d032615780570956133423684f30f9a370c80187cf1b8e04dc16e832f03ee25844da82eb035a27f408f8267019227ec12789790316030c1ed40c98ba203220d6ceef0d9206b44fd42dd80ae12ac266846d09e61f5c39489b50a3a186a0a2c315138903ee07d80cb09560514303846d0326192433c82dd055e18444bf8b9d0a150b76255846d0c921f3c3a681930cf20abc4bf8733126d097e12f8284859f1bfc800414581f6032c18d84ab00260b3c16e805708da16e40c986491f8e19e43e685e910460f5c305814512a106260c48e3289df3da4221446185e2412410642dd855e03ea167c0fb01960c6c26784ab0026015c23681930cf20abc20e89c2850f0c6c267841c835b169406440fb81960c6c19d84ab002613b407d81ad00ae11b40c98fc70cf217a44d282cf050e26c42028581049e26447838966859f0c6c26782dd016106b618d84cf09560bac058846d00ad03ee06584ab0026015c23686490fae1ca41e187cf1b8e064c33a86710636118442082f100a21b1c2d585b505f5032e07d89d3002603ec02b846d059e032c0098adf00ae12ac4e7840509de1f3441186df0359032e16780cb002603ec02b8981139e269c76789b70b13092c15a896a859f1824065801301f6015c56f84ab08da13cc3e78dc70a2a159a0a9c9810e6624e2065c4ab002603ec02b85b908da2b7c30481530956254c4e7840509de1f3441186df0195054e0098057095616e4236895302a6269c0768995064a0fdc33c81ad855e26da0a9c4ab0b72254c06fcecf019703144db40c983ee0cc418581371bda08541ee80a101be0ba411880c9059d031638d81ad02a6032c06285d50b1236da304cf8901f703ec25580130c12015c23682b302b6154a304c4ab0026182402b46159d4627f2304c94707ca1f3c3a68813057226d207dc60901f518463e687cf1046371c36f897f1f76270a307c6791039182e4e0858313251826009805708da12ac2dc80570956133c27987cd10461b7c15983bd82b6254207dcea301f506ae06781ab04f503ee1de860708da133c25584f30f9a1f3c41186df0566270c07d8936877b181c15984cf08da12ac27787cd10461b7c23684cf126e0ef415c89a48c0f004c02b460388da3ada2f5cfbb144916e6193827c8a730c8c13e4013876e004a285c24d138113de20384f689130c6458e401380263e22233c813156d03566e3804e8027034406a89e90026035423384cf0a72122205cc7030171122624490411d46279a233c01301aa279222ec7bd009d0dde49e8813135507e655a8fef14210776500881314650676233845d0d6503562f5819d01aa184c06781dc83731ba44c540d581aa004c29c40d581aa06e40fc8377049a27ea1bbc019131d07e606a84ab099e13d43eb872903f20bb408441f981aa12ac0dc84cf09ea1f5c39483c30032262c4be824f0576258a0dcc0d50bd606740dc81f885bb0bb4175897c83f300647b781f9131e) (ReplayFast.packedGroup 6 0x264425682f117561e5c411879d0f9206b402b8013077616f418a88c50da214dc11f8a87117a133c36e80531f890b0659789b0851b1d34730427d84fa0a16142853d031d0a161bc8385070e327213ecc9b194909860248364822f01b408b411b8236178a105cf2f176104ae14288070ca9029e075812b014e02d20fdc4210549029e053874482eb03fc5c1409b825e0bb407584b3013640243a787830e4e096c37d827082e705cc0ba878a83f31bcc63041dd8a6a0ff20dcc2fd0415064e1f38462831f35746be8381194d06261f78234830f1bd47ec41819c26056607c846882170c140c440b58216204a050c0b1016a02846688158814f121439540a1814e279c05380a10026015c08889bb095a06b43eb8729035227220accf8902230ae405ac0b109da032408880b505ae05aa088c01300ae11b426680a1014e04440ac8ab5157e2adc25682f10591056602b89bb13920fe43ce87c903250446064815b0026015c23680a10162029c00b81110dee347434e81688193028405880a7002603240ac818100ae061c33786eb07b106060ac80b1019213ac0c04159814e004c02b8f99031d03260ac80c8830f11b42668187156a283c55b84af05de0b220c3c3111422285408083f91fe6379a0acc4ed091d051629f81868223040407f8a368193028405380131f32032423681ad0f9e1d340ee902f03f103265748acb1432290c0648aba81430abc08880b1037202d40ac81b9022202c4053801300ae064c3e787d71b8e1ca40a280a113ce12b47b540a19d2607ec2d2849909d604dc185848b1bda099c05041fb83f62af41238a9683f7186c18b8998828b3a4c0c987cf1b8e2b640628144837305647a741939f2a06b20c0c17d016105665a180b082a7302c058414595ae013c54641119f120514058c1930162029c00980571376033e23684cf064219e4143848507ed02c615780b10222054c05381810c0e06e419881fb135611b426484cf07860bac3cd879d1b5a1d243e481590bd210ec33183ff073a1154067847f09dd07ee05389c88373029c4e481b9014e26ac1ab89568303060415780a703f6063e0d682c10f9d06060a980a700262b541cf8a19063614ec13e41539d4604467ca8111014e02c4009805708da06b43e687cf1046371c36f81530302063c4e08acf051a2b0a0c7c0a7035a1f5c394846d031e098456c824f078629d41568abe84c3029c0d6846d0f9e371c0c7804f051a0314546418f899e2b5c576831b083906060a9815b0221054e00980a70162044402b81ad0f9a208c36f87cf1b8e1d34236818f0302054c561828d1599060650e8aed15b2204c1278abf057629d20a9cdc70e9a04e41618583009e0a3450a8153154a2a341308dd9060a00040c042c395ae286c14782af1579063e00980a70162015c0d687cd10461b7c3e78dc70e9a063c5088acf159a0e8c3e587a90b06025454485a51bfe2a7a0c7c01300ae06b43e782af031d0b063a6837682233e540888606851b0c6c7b5861d1f8d04462dc80a712ad02c6088851501610a1e36f81010c1d04467ca80b10a2a04440c9c0a713d1044614680a70026044402b846d032619e414382af159d044618d80a70c0e06b43eb87290786044455f42a98e520f0a146c0a7051a2b6c058815b0026029c575846d05661702146c0b1014e004c02b85b912ae056c4e440b1814e02c40fdc4af127902c60fd80a7002602c450c8a1f08da06b418d81930fae19e43948a110c360abc50740b18026029c0fd80b105de0a3423681ad0f9e1f5c3a6872910262eac3208ac115a20f5c54882ad049229da146caeb063614ec1678aba81630fa41468a19143e1334236831b01610a361f4828d035a1f3c3eb874d0e52204c5d582a915820abc56842a988da1902146c90f15d62ba4267831b051e0a3456581a90da236b401a87970a6e16744118fc50ce619dc17d428d851e09f61578aba83f7029c0fd84af1f323a8c50a41fb814e07ec131c2b91391097e35c832520361e4c338867504bd07ee30381ad0f9e063e3a680a706ed054e2338a14821703ac63340e784b60682064c4d1098102ce30282a8814f12ac009810b00260324255815300ae133423681ad0f9a1edc053827b0ed603e43378452814f032405980a70026039c19d8a0a82a7004c06480b302a6029c07384ab031e13340d687cd0f9e370c6e3900303f63344375827d02322dc451541fb8956176420281fb0a262bec160418f831e1b0c375811904c5063e0c781a905860a3457d846109a228e2161c23f048e2a4a13ec61b0ab1063e577824d1529039e59786f309562db40738afd16e20c4c08584ab031e06b413e87cf1b8e0b040d485ea831f063c0d48a8b047e2a82160ca29047e171a131c2630c36063c6688a85047e2a620c7ca95047e2aca053c4ab0026029c085c79d0f9206b402b40a7802603240598153031e2cbc05a8b3d00ae133405389a1165e015c05a84cd0496029e06284608143029c050810b0669092e12389f8835b1334204418f87f602ca0a9c36d016504b618b861a81db04040c740b38166032400980ed025a015c236815319a212ac02b84cd0359054e25584cd08da13cc3e7874d02a506e613080f516020ab4184412d81da02cc064812d17de056c064860708da133460584ab09e61f3c6e3874d0a4a10142f389310372)))) (q (q (q (ReplayFast.packedGroup 6 0x253a065c019200e02344ae894d12c222944138dc706c6255c065895f095a0bdc2c083ff080e04c44aa40cb811a0064803895d129a2584452882d0e52032c7518952811b03c404640c98192028206bc367142d0236050808d133e044402b80d70b7e0d9c09b89971266101c1aa411181ae0444256835702a62652088c0190b72268a046c4d1011a04444d888a50bda20ac5c187c901fe015c1b382771351044605084ed022207941044111811a044c0888175895a16e2088c11113f1044e08883571d46273a088c5ed02e9023600c89fb022627f41e985bd0482263a00cc019011902e6050846d08760be422a80b8813f12b426682eb014211b40d68b33015a10fc3e780e5058a1e046e382710d9205fc6ca4019813e2cbc00c80a11bae01b450540b988fe0f7a036c26506721c6c211806d0c19027e00c8f4e811b3e2400cce8b003208e40504019803200c4275813902221af437b80d102b629ec74d8057076619bc266846d062224dc18e81011b9e027c3c440198172006406b80d107aa015a00cc0b9022213b41dc801900ae0af40e184ad05ee06b43e78dc70d9216940b280ad098e1c6c37b832d09ce02341d88e9b0d360d2c73641c38032015c188846d099a257c4d0894501fe0c8c0e18b328773302c0688057077212b41eb83db129609044a643db895a14e40d6845d12f50f5e4ae8539133d03b633780ec87731bdc1dc43d5929e26cc1e9c4ad0a710ed65c08164837b105c0de847f072a018c0518e73076a39da1ddc139097e175c1b7842108ee10a433282a4813f1eec04f43b981a2015c4af89a1064603fc22c875909ce2dc43c38e9b138619bc6e743b393260ecc49941d79afa01840eb8ca4876712bc236810101690ea618b843e85bb0ea4553831d158d0ade20782b6850f134c143407789d201da0a2c4e902890a16235828480cf18b40334265897e099205cc26d0171089616e822480ef0f5403b414582720eca019c03302890e7e4d989b10c4e26a20a4c95d0292257a161c4d1058613ca1cec1d503a6329a170c0a305c10dde05183b886db031c7b4433593a2270c36f875107f10cc611185a284cb04ec2128264809f371c02789c30f962702027ca13009e270211bc6330bf208da189c4ed089d03c615c80f0861311b4064c0c900ad0c1615789c085f3101c4ee40f181e23d3a16ec5e50a210b0e72a87ce85831abc34840f1814209b405c84bf09da31fc52b80f1004a128a0d7c1f7035d09a61348be284cb1af42738f3084af166c12b423d8b7e004a10ec09505c1070e072821c82a73a8c4d04149895a013c2038db4827b2e3c0a940d7932202e615c80b8819304dc2df40b980623d3a04fc451083e38d2018c09f00620ae44c84031813e00c44ca409f813e00c406b80c9021a3f044d38935014213c44d985bd035a1f3c3a68dc70171047e1d8848c8193035c275809f006204344be8fc1134e24d406480d10292015c4d983e50f9e1d346e383ea821b056c4d340d7813e00c44d3810d01ae056c2de846d136a3f040cb89b081af00c404f89a71d46035a086c10d003204e409e80b0821b00c404f89a701ae2e3c05840d78062027c4d382bd0272056c08680b1140629345338a6501ae0822086c23d12f902e61d1865d0eea1ea404a80e50ca216940e1409f8572027c276816d023e2cbc505409f8062043404f80a1098a02e2086c0a1013e12a4160409f857202840868f8901e20b0c04f8057019e099423680a1064a12b47e385e901e204e452b802509d20ecc61642c3857204347c482c3064a11b44e889cf095a14a2132c2af1589043615c89d2813f099408684e5013d097e1928529128508262df805683e7250c4a2804f126104f62e984e9081e0ec415b82091fc614d431f40d788da0c9435c81f305f212bc09785851f8e406c02887cd0f9e1f5c2f786790b6e1e2c3a6813d04be035c0a042d793860acc4e842b78bfa0ec414b85f70b360d7c252427788e213da098c47f0261070e0e18e00823f28240504053941a1b7c503403180620284029811f132219b4126897a823f091c01840538062014c1238991049a25ec2de811f055e264a029c031048e2682018c031056e09dc050833b09da014c167c2af13650ade0188139056e27e44d886bb13820284262877b13f6033c164c09900ad0ade15b89c301420b2459789fc859304e4067805709ca0ec42a48cde858319b45054185898a04e40c242b781420cec2768052813f17541608fe30b96027a029c28302d900c6018805304ef0abc4d840538062014c157899080a700c474980a1095a0c5c15789b5047e25f42de85d308da3f1c1e985e90b2634da018c031138200c419d811f0b7a282a018cb2f01420eec551827700a60bc425688c5067a1e5c3cc879d1046371c3e48f85035a015c4e280310c9211c42e48a9c84ef2cbc13b411f899a0c5417884ad023d09de15b831505e212b40d488c50da21e5c3ce85a50a6e208c3e489a3099e410c6d68fc509ea11c42f485610b3a191c1ff863f0cae164440088cd04ed0ade0298315095a02840d483bb118a1b443cb879d10461f2401884ad03521e743e481ad00ae1e6405082c9128e12fc15b42c9895a06a43ce87c9035a0b0e2ca80568583131c12b8371014500c629b84ad099e1b747e284f50c8e195c40287f3047e00c2029c9a50582) (ReplayFast.packedGroup 6 0x2861228243139d027e37a80da803312ec00c408d866e08ba03bc5d70bf5014e13e828500a6063c1be8d6680a70e246ad4051800227344c4823f1339013e00089d8808f092c4d0403189b6129a00cc70102dd004e4fa800181e200c400c800101622e0402340018002014c2678077009e1b0c0098019136202c4028897d0b620e7c10e839080a7004c05440518b7a11b4065404f802602ac4d94001800224d4009c051002602ac02780a100a6133c23685bd00ae12bc7f7874d0ea61f3c41084f50f520ffc2d284950479014e23684710bea015a028c013000211b4238805706ce24ea027c013015602840278051003211b42388057040e277a028c0190bb611b41b38056809f000400c846d08e2035c02b40138026133c04f8013099e02ac00080b9095a0bdc27987cf1b8e1b1c328804f00ae028421084bf08ee30f481a804901ee04ec2df404f8156023400980b9095a0bdc26784f30f9e1f344118051006201dc00080190dbe02c42dc89ff014a014c5c0804e814b04e422585a500620ca40fb82ff07ba06ac17440138156023400080c3095e029418880570026108423b84bf03721f3c27984d107760442052c4af0062006456980b5205e03e413d8a48811b0294257808d01560294257803101920c4402b8013084211dc25f8ff703723a0c08840cb806216f417f811d0b090236267808c81930bd42578019062203ac02b82c31ede2922052c07701920bdc05580c300a2029425684cf09e61f3c6e380010062006427681f3076a02c2052c5a5000200c427680a50141032605580b88187000400c8946814b0f7405240b980022512055cea300ed02960b28139065e07dc17f8dff05d202ac052826701861714010409f895e02361a984f280ef00047c440479e2e000600c80b10062011c5c080b9000203c403b897d0b7a027c0464077800203c44d8824d00ed02e600080f1015300644da409f818a011a046c0cf134901de023800101e20432023c047095a00040788019016204dc4da894f0b720822023c4ed1ee2000407889a71d4626ca000c031003202c40468b81003202c409b85bf008e00040188057099a11b403b831b07863b3c21f879b0f3a1d243e4809f13860cbc4af80b913f1027e00c80b1006207f4046c3fb000101de00c807713f6000400c809f13f901de0238111003202c40fe8030808f124c000c031003202c400080770192023402380a91d9e0ef2064c2b3015102360468047095a00c40008019016216e403bc057026e181403b408d808e02a4000813d011a3b3c0a94001803202c418480a9008e0064058803100020bdc02885a5020a056c25685a50d86133c00c80b1026e16fc08f80570b72252c0a48954800302a475189f9000202a44c68047003202c409b85bf00ae3b3c4e182b101f500060238019016200c42de844700023b3c4e140a9815200c400c80cb016102a6054846d019102a605482f7008e014427689cf0b6226042de80df02d502a600c80b1015200c4065cb811e9d02a60548f4f003202c44e88057061e0612054c0471d9e26dc00c80b10062274422389cf0b122602023c0cb0152011c25680190162056c4b081bd0566277c1a189c48197032c0548047095a00640588137138a082400c846d205e1002065c047003202c409b89fb041212b400c80b1006206b400087cf01aa263a054c01913a5011e00c861513a50006197830b026e07dc1638b33015a084c2a78001008e15bc11b40a397aa26da046c0310c0a04dc02b801300ef13845ba80cd014500c60468077003202c405480310272044c4994077811a0064058815b0196133c05480310272265428e83c30f3a1f2411e805708da10ec21f83ff00ee2682065c0a90032268a051c4c707621524265836f094e028c213825681530064058808d027208240468019016202a40ad8fc102ea04f420784e901960c94267803108960c4423681ad128a3f1c3e7870d05ee17a46e381791fc604c429a40a99f120064058808d0272082400c80b1011a05d41a38a83015212b419589d0815302342748175003202c409c803101960d1c23682b71fc62a0c263840f076206b43eb8729078626044e881bd05e6014401285a5028a02a41f04175803202c4065808d006204e40ba815b04123f04188846d04bd05d600c80b101960c940468031027205d425783111fde14ec3a588230b0616fc56e417582ea24e4123894282eb0064058808d02720824505808d0062032c00c80b1032a12b406281750669065623681ad032e1f5c15489ce82eb006427681948197023401880cb003205d405840cb811a056c065801901622a0c7cf40cb81960064058808d006204e42df89d313f6015c04fc09f034f09344c740cb81960064058808d006205d609c894702270c4410440cb8196056c04640cb811a00c40898fc10195044e00c80b1011a04e44fe89d304120234018812d0f3a1f2400c80b108760ffc03b40cb8032251c0d389d2811b032c4a6808d1e2d044600c8960811b04dc00c80b10412032c00c8961200e033c2368951011a257c1d482b312a5023600c80b105060232065cf170196044409b8019022608240584113803226840ba89a2822304dc08880f101960f540898bd50a720d5c25682d682a70acc4e1411380320f4c4fe4111847a015a065c0a10626023604680cb01e2)) (q (ReplayFast.packedGroup 6 0x28fc51e8a79148102ee027874f0f0601ac49d82750ca2009c7df82f504b61d2c3c28dc30e4e04bc07e831f176208a414882cb029a2ab40cf81f101760ca411840e78a66013a03ec3c7009d01ae027804d02c2271a026c06b1bf2013c23e804f009a276c7eb849a80d7013c035804d809a277a035c6e701cd0136089806b009e260c0a38955009a275403e81111275051e03589830226013c0bc893b028e275413f823f132d044602789550db204444d48149089605b2089c16513b9044617580f9009d01ae0b2804f13ba0bc4035828f127605fc07cc31b0c361e5c41184d706ae1b6c07c844c80d726a40ba809b009e0cec035811302f20abc49d816513ba013c08889b880d726a4027805709a605f44aa806b027205944ee8025109e04ec4dc8dd9055a265c121896c82fb1b640a4804e82eb05d40be893b030a013c6fc827f12a906160c287971d010616044804e82fb05f40ba417f82ba25520bec025009e136c20684751ba505d60b2817482f305740274175863627744ea82f11bca29e20b2c165009d04ee18d82f1050200d42c680a7027636b20b6c04f097a0c1c09b802500ae136407a847308420f3a07cc0f90cde11a402b404d863601320b2cf93026237aa0a4c9df00ae0c9c22c8dc30f2e1cbc4ee8fb9135104c63618617026205ba09ec12519cd04c637f84bb0abd044e23c82a281cf077c1108996819f412c1b2406b82ba24ea01cc06b0ae60a9c81081ba802b04c4000c16d00020ae406b400182ca00540898105019e09b400080eb04b612d47308f2b0e961e1405a805702022f3c01c813d030500e6337867901961bdc1ec40158226041401c8165019e185c0b784b502da0ae415e80d7019a096c7308f2b0e9600543c280fb0526039c33780f902023bac02b413b8c8e167433b830082270acc0b64067862a019a045c24d01e1019e15c80f0807305b406a80cf0572035c1598149020a12d4173813a80030004009401583ee0ca417f817f042a38cc08980671dfa00540458ceb007202c4174826b0a5905ce269815882df004c0a4818d0135059e6fe8274811f09c4047812882b302d402b403189720ec401841518136054452a8a7482a316c42d78a508297052c2ba414f8ac632220a5c3410092372208ac4b71b95034e642812318f502d6021811502b6033c05a80d701d61484082825b07760344065832101be004c25a812f05ee1adc32e80d31c6e051c3a585a502fe03543c582ff16cd04561db81f48213091c04d40b5857202d2026c2ed009a0cf205ac59502d9002e17e80b509ae1ae400540f780c22cec7c08c8e816b135c6f8409f8aa20c0a04ec4d50911026e07b809f13f23e4c07b809d12ba057c04d82b52089029e18d8b86813702744ae809f13f21aec09c809b0592270407b809d12ba027c4fc809b016a27ec26f81010cf23ee40ae814f1362250c4ed846f014d026e4e0898b01ee02744ae815f139e27940ae8943013e27e407b8701016a27ec19086b9013e27e4800809b136102d607b809f13f212ec04e895d09be05f43778251022a282a053c0a7090602d204fc09d12ba03dc0a581090f32027c14689b0813f04243cc8dc70d8603dc04f858713ca054420d8942813f0c1404e895d01ee027c0a5c15d1285027e0a589cf062a04243cc8dc70e9a1e5c41180f7013a257401a83a30b4a025410b8191096e0b9402b86df013e27ea0a8c09d12ba057407b41098296273c07b810913f6040c10641098296273c1788108829702740a8895c813b059c0ac8057013a0d5c4e7409d82b2015c26a816701ee052c4fd82d50cde027408189c08297056402b814b13f2059c193816f0882250a0b7c16101ed056607b816f139e05640b989c101fa0c7c0b789cf029627e40b380f7096a03ac36a8ef10cde135c16a89fa82e705bc15989ce82df03dc26c8167063205bc4e0861b0f2e10842398743020627ea0b7c167029627e407e825b05ee1adc07b8ddb175627ec3cb81870452267a0a5cea302960f4407b416793620abc4e0816f0576059c4fd817312e9059e07b8fb913f20ae40b389ce82e70ae44e780f7030e090c4cf416f81ee3ee44fc82b9139e0bc402b84d5055e12244e0415982c2250a0a9c6691b9105460af80f6801704bc2d7800a829f120420a8718805700ac06a8fb9131900ae178814f00ae25fc36f802b1059053e4c582ad049e258a000c7030001031e1d8840d09b6031c1fe402f8a2e3492007c02f0c960b8c169800f0b4a1fda098c13102933a8c00941318262302c0ad80db020a035c26180fd05ee096c18f80cb1c263a243ab875900ae1e043c382910292039461e865104e60af40e380cc8293096c07e831f1c261d643c382910eae1e046288271027b072409dc2bd019904c608280d70262032c76783b700ad04c637b8000823b041406b8ecf0195044e17f8b8a805b16bc069400b85fa1ba40698391102e00b46e18173029e002c0a840bf8b7602fa088c1350d2a1e62000c001090d0436000885c820b00044df40fb8002267207bc00113e503c600089cc81bf00044f140db8002256a06bc001135d03560008988819f00044a040cd800225ca065c00113ed032603b8c3c81870c9c26b8695104e1d5c36d814f0cde056205cc2fd05ee24d2058c1d503a62c5a055c1f71e3e37b2054c5431e99029635f86c1015d) (ReplayFast.packedGroup 6 0x15c00082d50cde057c4a7881304b603ac080874b1e562f3c15e8785129207240c140758002057c4af4035857201f402b800104060074259831f006a40a44d9403580fa015c08384d5063e0ae400082d50cde080c26e86bd05161c3c00e84b3027e02e481484591de21d5c3ac80e5096e11f414c874d1b8e1e1c0b28733013625f42d786cb057a19444b38443010e0384748807502d1007601a89ab04c600d44d5801d016a279a00ec01d12ae027426b808d127a214c053813b1375029e01a82af1355027600089e9020627a44dd808d127a00744ab807d06e6015a046c01d12ae000404689e9020602744dd408d806a26ac05a89e7003a255c1788ddb055e26ea01ac03513ce3a8c01a89e70262026c00e895713920bac04689e909ae091c226816b1331023600e8957139200d44f38001020601f44dd8057021238bc4cc866f011900d600e8957000200d44f4810300fa26ec02b84d5098224f40bc8161139100d617b801d12ae000401a80f9139100d600e8957000200d402b8161018624f201ac01d12ae135c193800101fe0f240b0893c803b00744dd803502e627a201ac00102be00d44e481310e023e0c04d824d130900d6000815f1392057449e89e7096a0a3c18d82ef10a6000401a81d10b1a14dc07286511b92015c269852b014e16742b081be803b00040ae893d02be2724429801d13d205b44f381a902761e64269869500ad05b60b680b5135505b6000815f139200744f4816d13ce0004767825300ad05b600e89e900020a3c0b6401d867200040bc817b130a00744f381350f321a540b7817500ad05ee597824d013505e6000893d02f205744ab4179927a02760bc89e705e201f404e805682f30004222833713320426000823f130a1c14084417582e626ec18a8101096a1b0c429828106e604d4368803517fe26ac4ab87970f3219442d28537012a0ce41ec87850e9a19bc14a81830cba09740728175013612642d3821b05f6068c4b74175844e00020b9c103000105be37a800082db057449e416b81fa26ec1ab8057000214c407c89e882d324cc4d084c1132105962098c0b1e95056e0ae800082b30f2c74c40a18142093c04d411185a20b3411983f10221055e1f68da682ab022c06d8cc10a0a32c20a7c0cb029b33ec0908d18829330740658c38811b1bbc0464147828e35a40668d70828f039c0138d9a8267036c06a8d68819f0e3c21a80cf06e904be6bf900d1a2904b66cf80cb1b0d04a60948d6f1b0e036c65a41298252359406a8ca28253022c0138cac823b0e541704111859a3c4206cc05701a232d2048ccbb01be328a020c0d100ad00de356854a8043036402080370042024413c811102a9046e0318f128227136466f4029807e0d9428b802882230a8413c410d878e0002082c161000103ee0af800081eb1f8475f81991c1503c62b88ffa81db35cc0458d9c814325ac0508994804f0e0401340e78706009a06fc37f004d036e1be802681af0dec01340d5870e009a068c46f004d03361c5802681970e2401340c5870a009a02cc059029d02a631680a881772a8c16e40b59f72000204fc04906ca10c42ef408f8a8e098203ec07d0d260b6416f86bd07e60452045c379004d01f605a85f080eb07dc17f832905d101b608d84b703f500160ed800480d712dc0004043807e010a033cd1300ce048c0938c8080cf33c4672812518f1014e02983af004d01462018026809f1094398404d86da18cc7b440439036027c1b2402980c60f9c08a8374802b01d401340138c8e00ca000c015055e004c0008056802702d42f880428003041400a8067008600a40098001009a19bc02780f105e20eb406d833d07b22c143cc86f31b8e026c1df80df1412035411f861301f5013e0b48042809b005415c8001002a19a407a8b01020a040403380430052004c183813701e205ac178833d06721e5c3c2829504b20a2415d82c1041e2d2a021c0cb0086000400a810502b6036c2ca8bd500ad010e0658029002603c41788043020a122406d804d0f2e208c36f8158809b00a400980f103520412014c6c302de00a407880150576093c066404389ae0132014c001053e005600a816b0086000401480b500ae031408e40298002010c185801501e2035c0bd84eb0026013c07d812d0f2e1e643c28dc700522ccc06f8eef01363f5c37981f900ae0f6407681048053005407880d70002010c185833909d6013c07d812d0f361d243cc8dc70f021e5c0bd80130d7a014406f8eef01363f5c0fc81eb00ae146c014405180da0002014c0e50f0a005407883170d6e0004185820101ae0bac09b810d020a143412d815702020ba40d082710ca60a4409481f1011e0694014877702661d7a027cb3d0087013c0218057023a035400a80f1056a09240664043802a010a027c01502d6013c04d80d5002a022a027c569002a0142026c17301b500561598014804f01344e38ea3004e0ae44d44027804e01ac49d8e61009e204c259825515c5009e027874b1b86009c03e80ba804f039c3a58dc300ae034401389b91762277a013c2ab0d16034402780270e96370c0c08ab8804f1d2c6e1804f004e039c02b807d94fe155403e40e7809e02ee0af895480fb26e408189de804f013c38782b31372013c03e806b12760bd43a988210e9e1e0c06880e704ea194401380bb02be))) (q (q (ReplayFast.packedGroup 6 0x1ac6c484a701aa10b46cd403f9c5a003400183f507e600fc3bc80911b12072c06a8d9b086610d402ccd3f19ba36a46a98dab19fe01643ec8096807f124400680030262001c01f80a38146362201fc08f019100360018007193e32dc2a3803f06ca023c035800d019238fa01fcb1b000e0ec4018842d022601046584003800e00fc64f8b1b01de32c40628ca9000632f4019c17b07ce3922001c0ef196203146548b1b000e00cc0018193008100ce0778cb1018a32a4323816b01de32c40628ca9163615ec0038e2d191a01ac75281cb006631f4090c17b07ce3a62077c0c3198100fe065803f002a04fc098877901de38b421a806b086610b408e8cf50242032c0668007184e35240308d93025e3cec04b857119ae1d7c6c8879f053903be00380ee827f032c0668d7f02c2368a077c11d184e034a01fc0cb0af6051c08e8d5e8003018c01f800081a710b401840c1818203bc03880cd01a605846d840ef808203bc020846b035903be06080d3164e2c940358e310329034e0698d8d019a32aa069c0c501aa32e2060c46b006e3c64054c0c1196602a407740c1803a034c0608d8500a2036c6b68d05008a01ac0d18ccd00120f0400140d38152034a060c3e701823114623811481830fbc00a856b00ae1de47fd83ed01a2353c68d8da519b208ac07f8101018103be6598ca1011632ac0b08cc481a7034406a8027024a015c6b18c17182a343c09f8e30815334142a3808f001a1a340358e3f032a02a409380d5173238c467b40a980d62c94064408d818a0354069407582f601ac0b2406d9b3e35bc06b8d86808735a40aa8d7e804701b403a8d9f01ce35ba000c5270001002601186cd0012010c031837502f216ea021c0230d9a02a4077815f02c2030c01a8053085e05e47814009804602a40af81610186002401a80768013057c0618008804702a40b080c30046145c2a6805300c606241ba402382f202a407781610186008c0298d571036052c7e48011001a34ac1fe805100ca019a011c05102c2018c0af802500463b241e28f0f007a05a428c804308be0b4c7199010808717747a6856c804702a40b080c300c606cc2ee85e1061a010c042807f038a0234011803d007606c20d9c0630a3e16842cf837514a63b5c0428f1b0726008c01e81c5011a06c603081b11b0a004c67841b188ca037c6b1801319d902a607781610a8618d434f81690bba02a42d081b1031207720d8c5431036052c0068e3e835b01ac00440af815e170c1984193827e064a076c0511b02026a046c08d01da031406b8d6a819f188c04d4001819e00020aac155000103d607a8000806f00dc000402980520002089c1130001010e021800081f303e4000415382a600020a5c14b0001045608a8000806300c400041ab853200020d4cf930001031e0638000834b1c640004019803200020d1c351000106861378000833f09fc00041978d1e00020cac4690001064620c8000831f125c000418d871a00020c5c5410001037606e800080ab01540004089811200020c4c3410001061e6e48000830b1a5c00041838a9600020c0cf7d000105fe26c800082fb11ec000417b89b600020bcc70b000105d620a800082db104c000416b881a00020b4c7010001059e387800082cb142400041618a0e00020afc501000104fe27f800081e713f400040ef89f60002071c4bd0001038625d8000817312e40004087810e0002051c0d51b35027605189d28127000409b81f70616013c04980b9013a40ac0f380e1065e099c174849f01c503862bc81c08173013c0828093036e0afa04ec04f00de03bc0f38093061603cc04e409381260cfc00040ad88220002049c0010126013c0da8019061612f409b81db1c6617fc05681030171024e02781b10366062c18581f7026e127424f8e9105d208b42128092815726d41ab89d2809f040c02780e1020a0afc0558149027d05761cb815d17be321a0aec127024a33a20a4c3ed031104fe00084bd027e014c3568f22827f0004599830b205607dc0ae85cd0b2e07bc10883490292125c09f414980021a8c6e4813f80ae005c0338219013618a43158d1e8157000408280e1057e040c027830b03ee057409b80ab1e12084c2a781e900a60e9426d809f06d63a82055c001020a040c084830b02ba3c240ff840d01560622061c5050001013e00081f7027e062c25e813707c6030c16d804f043e08d2027c00109b612f40c581f701860b6c1d2813707e6013c253413f80020c2c25e8063199104ee315809a826311cc00040878a0e021a08ec503000104267f08000820f25ac4a4835712cd0146028801c820711f400040e1865e07dc061c3a7046502e626d8f02814f3894000409d83ee3b046f640919c7e00346824079881601cc23f807902390146028809a811b362c6b080df1b05021e0368075040a039c6cf4075819a009c6ba406d812232d201ac03500da30840668b0c80db03540628b14806b0524588400b85660004751815f021a026c01a801d096625444e1800b138a01f415c8057134a0d3c745899280170c9c005403580020f1c751809b01f600d400e82b900da253c075807480db000423e84b7051612cc09f831f01fa021c00589b52052059c36a80570ca219bc61e806d08d1021e4fe820b136501d6016895e806b007425982b9006a0004101807500fa) (ReplayFast.packedGroup 6 0x2402881d71b0a360c030801319e2026c74c83f31b010066005800702060e4c0318ec71e1e0214695817b014e037402b80a30b760344076400b8226002a00ac06b021d002e0818015000e00d4005806b0b65003604680e7195d002e0bf8103002a12440b286a30d32002c15d8491001900560b080150a1e003a00ac161000e040c3598015026e038c03b40158226001c08181610d660dbc00582bd002a17cc02c4015820610f4021806b0bae1992006c103076e108415281948017002c0b08007001a040c04280350b7d0036042800b02f20024001800702060dc40298e2d00a200d4012869902d200341578f1d01ee05440a981950042085a006c0070006040c0298e2d00a200d400c8151042e01ac02283b7032a178c064400b810a040c0138007020602140118025001e0674019801b1891001e0068f190d5a1a9c34d8103001e009c21c816d0136001c054801d0102002c0018c97198616b42d785a902e21594323812a801b3c64356800d0206060c0058026801b3c64356810301b2163c2c580a5057a3c6435686a7031218c4081817f004e00340c3400b802a002a007c037006200a40078001209a00ec08e83ed00c63c3c01e801f199e048c663403d8106340200fc03d0e6a38ac3f3801f1af6037c6d3401f8ab6188400f403d9a5a037c69e403b80760f8a01bcf19001d00c6007808503da003c0428029004a0004031807f1e363c3c01e803100da03cc01b8c35007e078411240378052000400780631e3600c403680f3004a00dc06b8c19007e190c09d40378052000400780631e3600c403680f3004a316401f8daf0c86033a018c12319de022c67c40298726003e081800f004f04a401380290062363c06a8cba806303340628cac805304a4013812d1969009e0c781830121006e59480cd18b1003e0078023004a00040ae8049003603440928057165205fc0c98eda8037008c0b68d9f013602f4001861902ad003e0078cb5002a05ac005400f808205fc34d8eda8003000468b816b0002345c05680011a2e006c0078d210002345c5db8bb901be03346888029190d003e0008d17004e0eac0bd800f0002047468b40278002345c08e80011a2e02b46438bb7177234740138d1101de0242000c00100aa012c0188d11176e2ee405b8c8701aa00da02ac04b0062344469080cb1cca321a025c17d030500c6018808b006f040c68e4031806e0e6c018403787fe063404740319a3a0634045400180020ffc03a400187fe06340008c870196036c6908d11031e0242000c18d07fe00046888e4d011d006e08e8d1c801f347400780850726344406f81ed1a41003e5db8bb91a3a321c01380cd1a223484006815c800b07140bd80d3003600dc007800500d20dac0c2804b00620d7c00d40318c6617dc1a28030809705ac0bd8297020600d2018c1c5014100160e2817b0036003c1ac8004801f015402e40058206034c012816b001e00c400281c5003600dc1d8817b1a9a0d14296806f00e20354645804b01ea11d4212842302c501c66a381cd039d01be6a680c503b2073a01bc0631eb1006e0b580b9038a393c08d800701a605ac0618052800b05ac037800f0af201c400280a506b60092002c071038a1a0478e8579076200c4291835b06ba0014057842b0165001601b81c50d0215e4224827b000a06bc0b14005838a148c1b380570d0205ac0028579000e01bc0388f5900320d741ad80371d5e1dac224827b00623c74340832f0af201bc0b18377003610ac1118b371f2e02ac07f80cf170500de037816b02f602e40078037068a059201bc1c500de01c47ac8007076202e41c7803708ae1de2038c1c5017205ac03780071c9e040c7898052806f02c407481d90665001e3588036800b0014003405980d6032202ac1030321013e18d815b126a151402a801c808f040c0cb4007800e06640534019873a0182005c16d001603840b4829b003215ac2cc40199d46162c00c816901c205b40f186a70da60444505400b80e205b400e809b017e163c0238f4d0a3202ec005805913a227f418d824703c60aec4d0804f13661a844a2400b801604144a240bb857a0074258816d00e2011c2c78f4d0012169402c81e305760ad41f7814902ee02ec4ca84a11321016634d81a0808f05b404d801d000616bc02c89d1057604845578046824305b404d801d000616bc090849880b305b40828058824327f44d9801d02da274418d86a1128a024c02340bf803a05b404d8977017e16bc0014113826206b2060c0c11965039e0a681270279034e0818182815f166c05740a38206069202dc55d0afe3a1c02d409782b624d2047cd1701ae3482040c543017e16640c0808080b3026c005801d0b5e2512021c04300b230e40138c0680b303340738c0280872c5458880df161100fe03184f91a5500360ac808e8007003400181611981000e00181610019000e001800d004e04746d1400d800600340618cc10006003406d80c31b2d00361a681550086009c6544007817205ac7934003800e000c0068059007e05ac04b80370145025e0b580d31e5900fe001803f00b3313c60685470d1900fe001803f012e044c00380331c5a0fbc1f687790122072c09080588227001c077c3e70229025e01f81611af100fe006803f1abe04cc0618d78807f05ec0068003000e00fc08a80070122)) (q (ReplayFast.packedGroup 5 0x26c002801d00020efc41087290b5e005c004824d026a0e441278247012a00444bf82b512c500461578010802f005c04b810d0136001400e8001077e20843948135049e269415a8966802f043404d8005003a00041df881f0e4e3984004c15b0029000600089c302e627f40048945055e26cc00b82eb01f1002600089c302e627f418d8005003a1a841674001800a007414583150012138c4a284b30d4204d44d987970f3219a46e188230e9a050407281870576015c4bb86df020229fc4fe895f02de0f64000869b00722f14134400982b6257c07e828b001227f426b8bd5089a015c17585951365002603e816f02b6002200cc24d12610056086809b000a00744a283bf10421ca4271824f175624bc15a8936802724d40498990802325a40858992800b02e4002816b008d0016002801f067618c401280110762045402040118032001608f8103030605a400f833b0c6200840ad800506d2004c24f80110149004e086817b002601ec1b3811f076202e42538145018e005415a8142800b0014497801b12ed00861b38057000a007c19d816300f2295c0834019803e0cec0128019021a05ec02b8103030605a41d88005003e0cec05c809b0c62043c20f802306360a1c010815b033e091c49989a112ca264c14082ad009d0086086817b003e0cec012816b0136058c23a824d021a007c0158020804704340bd801f067600940b5809b0046058c23a81a68047043400f809b033e091c4d14021803e0c6c4a5897d011210da00fc1030306000c006816913a2007c0ad801b1271007e006800512d601e40b1401b82fa066a00cc6310131005e0ad895e802b05ec11d401382ea01ca008c06b1ff9003e00783270632274a007c95306362582006c167001706340014009802e015c10c8000800f0d9c001c00b0012001c001800d056a040c04383e30022004c02f800e80270584001400d8016015c001800701a205840128103001e312428780330d65002600680850012000a006c00d02ce0acc00580fb002e003a006c0070016000c009813702b605ec1f38015084a045c0064013810a058c09c83e702f6040c01280331d320584359850f02b900360b0800e8013001c08180868007040c00480b9032e001c00c803500a6002c001854d079a05ec0c1818b0146043c0b38361093e05ec14b8425009a01a42ea837502c611d4017400382f6002c00480b90032040c00381650d32040c0298035004a0d7c02b80d100061de40028e35013e109400680f100ca3c32006c10300ce00340a786250a5e0304648805b190500260818007003200d4029800b1c5a05ec0d5810d004a015c06886990d46) (q (ReplayFast.packedGroup 3 0x34000800f02b624e4005809b1b8e0022007c10d001a001400380570016000c36c8001003a026c4a9800f02c6027422c80ff02d21d5c1cc8dc7132a159c157809280131ba40b489d08007000400689d302f605bc0d580ad00050006086809b067600040b481a9001209345058119131d002608680050002042400481a9003a026c18d86a1003100260868001035202d404d824d12f9000619d8009074200540008009021a026c002801d077e208439488171b860bc419d8bab048e004400b8173001e186c126801312f9005e086809b000a00741df88210e520bc45d5872f12a10046157859512a2400c02b4009821a) (ReplayFast.packedGroup 1 0x86800700ae002c00680030002001400e809b001e056c49c8009104e1b7c4db816913a200b407582af134d00260868005003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30210 : (runProg 6 (evenMask 217) (s30210,get4 s30210 0) p30210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h64 h72 h76 h80 h92 h99 h103 h106 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s30210 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3842,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,Z5064,Z1095,Z1095⟩,⟨Z2041,Z6540,Z2041,Z2041⟩,(R u103 Z2821 103)⟩,⟨⟨(R Z190 u72 72),Z4167,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u92 Z1347 92),Z5425,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u124 Z2285 124),Z6771,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u12 Z522 12),Z4546,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1529 93),Z5974,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2477 80),(R Z7282 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,(R u124 Z3302 124)⟩,⟨⟨Z894,(R (R Z4802 u8 8) u72 72),Z894,Z894⟩,⟨Z1833,Z6178,Z1833,Z1833⟩,⟨Z2651,Z7799,Z2651,Z2651⟩,Z3564⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3879,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u24 Z1151 24),Z5208,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 (R u106 Z2110 106) 109),Z6606,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,(R u24 Z2847 24)⟩,⟨⟨Z281,Z4247,Z281,Z281⟩,⟨(R u92 Z1392 92),Z5526,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2324 109),Z6846,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u124 Z3090 124)⟩,⟨⟨(R u12 Z567 12),Z4690,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 Z1566 29),Z6018,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2512 113),(R Z7387 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3328⟩,⟨⟨Z941,(R (R Z4824 u8 8) u72 72),Z941,Z941⟩,⟨Z1855,Z6244,Z1855,Z1855⟩,⟨(R u113 Z2713 113),Z7825,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3997 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1205 24),Z5275,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u106 Z2184 106),Z6638,(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R Z2890 u88 88)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4327,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),Z5624,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6877 u64 64),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z694 u16 16),(R (R Z4763 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u80 Z1642 80),Z6074,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2532 49),Z7553,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3388⟩,⟨⟨Z986,(R (R Z4845 u8 8) u72 72),Z986,Z986⟩,⟨Z1940,Z6370,Z1940,Z1940⟩,Z2764,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4031 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1281 93),Z5336,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2230 99),Z6678,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z447 65),Z4463,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1495 93),Z5757,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7169 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3258⟩,⟨⟨(R u80 Z819 80),(R (R Z4783 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u106 Z1756 106),Z6118,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2586 49),Z7745,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3489⟩,⟨⟨(R u92 Z1023 92),(R (R Z4870 u8 8) u72 72),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1974,Z6420,Z1974,Z1974⟩,Z2783,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3850,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u24 Z1108 24),Z5093,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2053 u8 8) u39 39),Z6548,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z2828⟩,⟨⟨Z194,Z4186,Z194,Z194⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨(R u45 Z2303 45),Z6798,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u124 Z3033 124)⟩,⟨⟨Z538,Z4567,Z538,Z538⟩,⟨(R u93 Z1533 93),Z5990,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2482,(R Z7319 u64 64),Z2482,Z2482⟩,Z3306⟩,⟨⟨Z920,(R (R Z4808 u8 8) u72 72),Z920,Z920⟩,⟨Z1837,Z6196,Z1837,Z1837⟩,⟨(R u124 Z2659 124),Z7803,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3883,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1160,Z5220,Z1160,Z1160⟩,⟨(R u109 Z2122 109),Z6614,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u24 Z2856 24)⟩,⟨⟨Z291,Z4262,Z291,Z291⟩,⟨Z1412,Z5542,Z1412,Z1412⟩,⟨Z2329,Z6858,Z2329,Z2329⟩,(R u124 (R u92 Z3094 92) 124)⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4730,(R (R (R u12 Z586 12) u16 16) u28 28),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u93 Z1581 93),(R Z6026 u64 64),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R Z7500 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3339⟩,⟨⟨Z958,(R (R Z4828 u8 8) u72 72),Z958,Z958⟩,⟨Z1862,Z6264,Z1862,Z1862⟩,⟨Z2737,Z7833,Z2737,Z2737⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4003 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1212 24),Z5312,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u106 Z2188 106),(R Z6650 u64 64),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u113 Z2921 113)⟩,⟨⟨Z343,Z4374,Z343,Z343⟩,⟨(R u29 Z1476 29),Z5666,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),Z6951,(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R Z3182 u64 64)⟩,⟨⟨Z722,(R (R Z4768 u8 8) u72 72),Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6084,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2552 113),Z7607,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨Z992,(R (R Z4850 u8 8) u72 72),Z992,Z992⟩,⟨Z1948,Z6380,Z1948,Z1948⟩,Z2771,Z3741⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4043 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u93 Z1293 93),Z5363,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2238,(R Z6688 u64 64),Z2238,Z2238⟩,(R u124 (R u106 Z2988 106) 124)⟩,⟨⟨Z465,Z4506,Z465,Z465⟩,⟨(R u93 Z1499 93),Z5805,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7187 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3263⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4787 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u103 (R u99 Z1797 99) 103),Z6140,(R u103 (R u99 Z1797 99) 103),(R u103 (R u99 Z1797 99) 103)⟩,⟨(R u113 Z2603 113),Z7749,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩,⟨⟨(R u92 Z1030 92),(R (R Z4875 u8 8) u72 72),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u103 Z2006 103),Z6428,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2787,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,Z5129,Z1140,Z1140⟩,⟨(R u103 Z2061 103),Z6556,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1381 u28 28),Z5480,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2315 109),Z6811,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3044⟩,⟨⟨Z556,Z4599,Z556,Z556⟩,⟨Z1552,Z6002,Z1552,Z1552⟩,⟨(R u49 Z2495 49),(R Z7361 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3310⟩,⟨⟨Z927,(R (R Z4813 u8 8) u72 72),Z927,Z927⟩,⟨(R u99 Z1847 99),Z6214,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u124 Z2671 124),Z7808,(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z3979 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1195 u88 88),Z5234,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u106 Z2171 106),Z6622,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z2869⟩,⟨⟨(R Z295 u72 72),Z4294,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u92 Z1444 92),Z5573,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 Z2337 45),Z6864,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u124 (R u92 Z3098 92) 124)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4753 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1591 93),Z6038,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z7540,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3353⟩,⟨⟨Z967,(R (R Z4834 u8 8) u72 72),Z967,Z967⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6278,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2749,(R Z7842 u64 64),Z2749,Z2749⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4011 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u24 Z1223 24),Z5318,(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2212,Z6658,Z2212,Z2212⟩,Z2946⟩,⟨⟨(R Z347 u72 72),Z4383,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u93 Z1486 93),Z5679,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),Z7029,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3206⟩,⟨⟨(R Z748 u16 16),(R (R Z4772 u8 8) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1734 u42 42),Z6092,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2556 113),(R Z7617 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩,⟨⟨Z999,(R (R Z4857 u8 8) u72 72),Z999,Z999⟩,⟨Z1961,Z6388,Z1961,Z1961⟩,Z2775,Z3760⟩⟩,⟨⟨⟨Z141,Z4123,Z141,Z141⟩,⟨(R Z1328 u28 28),Z5380,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u12 Z2260 12),Z6696,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3011⟩,⟨⟨Z502,Z4515,Z502,Z502⟩,⟨(R u29 Z1504 29),(R Z5950 u64 64),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2457 u16 16),Z7265,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3294⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4793 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u103 (R u99 Z1809 99) 103),Z6150,(R u103 (R u99 Z1809 99) 103),(R u103 (R u99 Z1809 99) 103)⟩,⟨(R u113 (R u99 Z2613 99) 113),Z7754,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3503⟩,⟨⟨Z1042,(R (R Z4893 u8 8) u72 72),Z1042,Z1042⟩,⟨(R u103 Z2013 103),Z6436,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2805,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1145 u88 88),Z5159,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2070,(R Z6566 u64 64),Z2070,Z2070⟩,Z2841⟩,⟨⟨Z256,Z4218,Z256,Z256⟩,⟨(R Z1385 u28 28),Z5515,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u109 Z2320 109),Z6840,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R u92 Z3085 92) 124)⟩,⟨⟨(R Z561 u76 76),Z4619,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1556 29),Z6010,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2507 113),Z7377,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3319⟩,⟨⟨Z932,(R (R Z4817 u8 8) u72 72),Z932,Z932⟩,⟨(R u99 Z1851 99),Z6226,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2677,(R Z7814 u64 64),Z2677,Z2677⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3990 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1199 u88 88),Z5252,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u106 Z2179 106),Z6630,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z2880⟩,⟨⟨(R Z299 u72 72),Z4314,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5616,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2357 109),Z6872,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4757 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z6052,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2528 49),Z7544,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3375⟩,⟨⟨Z980,(R (R Z4839 u8 8) u72 72),Z980,Z980⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6292 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2754,Z3718⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4026 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1254,Z5328,Z1254,Z1254⟩,⟨(R u99 Z2220 99),(R Z6670 u64 64),(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u124 Z2973 124)⟩,⟨⟨(R u65 Z434 65),Z4426,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1491 93),Z5723,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2409 109),Z7156,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3211⟩,⟨⟨Z776,(R (R Z4778 u8 8) u72 72),Z776,Z776⟩,⟨(R u106 Z1749 106),Z6102,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2575,(R Z7629 u64 64),Z2575,Z2575⟩,Z3463⟩,⟨⟨(R u24 Z1008 24),(R (R Z4863 u8 8) u72 72),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1967,(R Z6400 u64 64),Z1967,Z1967⟩,Z2779,Z3765⟩⟩,⟨⟨⟨Z177,Z4147,Z177,Z177⟩,⟨(R u92 Z1336 92),Z5418,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u124 Z2274 124),Z6756,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3018⟩,⟨⟨Z512,Z4531,Z512,Z512⟩,⟨(R u29 Z1508 29),Z5960,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7271 u64 64),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3298⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4798 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1829,Z6158,Z1829,Z1829⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z7762 u64 64),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3545⟩,⟨⟨(R u93 Z1076 93),(R (R Z4899 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u99 Z2021 99) 103),Z6444,(R u103 (R u99 Z2021 99) 103),(R u103 (R u99 Z2021 99) 103)⟩,Z2817,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3843,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1096 24),Z5075,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2042,Z6542,Z2042,Z2042⟩,Z2822⟩,⟨⟨(R Z191 u76 76),Z4175,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u92 Z1348 92),Z5434,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 Z2297 45),Z6772,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u124 Z3030 124)⟩,⟨⟨Z524,Z4547,Z524,Z524⟩,⟨(R u93 Z1530 93),Z5976,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2479 80),Z7285,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R u124 Z3303 124)⟩,⟨⟨Z904,(R (R Z4803 u8 8) u72 72),Z904,Z904⟩,⟨Z1834,Z6182,Z1834,Z1834⟩,⟨(R Z2652 u60 60),Z7800,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3566⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨(R u24 Z1154 24),Z5209,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 (R u106 Z2115 106) 109),Z6608,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,(R u24 Z2850 24)⟩,⟨⟨Z282,Z4254,Z282,Z282⟩,⟨(R u92 Z1394 92),Z5531,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2325 109),(R Z6847 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 (R u92 Z3091 92) 124)⟩,⟨⟨(R u12 Z569 12),Z4691,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u29 Z1567 29),Z6020,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2514 113),Z7390,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3331⟩,⟨⟨Z945,(R (R Z4825 u8 8) u72 72),Z945,Z945⟩,⟨Z1856,Z6254,Z1856,Z1856⟩,⟨Z2731,(R Z7826 u64 64),Z2731,Z2731⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3998 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1206 24),Z5279,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u106 Z2185 106),Z6640,(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R Z2891 u88 88)⟩,⟨⟨Z340,Z4354,Z340,Z340⟩,⟨(R u29 Z1469 29),Z5654,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),(R Z6882 u64 64),(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,Z3158⟩,⟨⟨(R Z695 u16 16),(R (R Z4764 u8 8) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z6078,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R u113 Z2549 113),(R Z7556 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3427⟩,⟨⟨Z988,(R (R Z4847 u8 8) u72 72),Z988,Z988⟩,⟨Z1943,Z6372,Z1943,Z1943⟩,Z2768,Z3735⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4034 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R u93 Z1286 93),Z5339,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u99 Z2232 99),Z6680,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u124 (R u106 Z2984 106) 124)⟩,⟨⟨Z455,Z4470,Z455,Z455⟩,⟨(R u93 Z1496 93),Z5759,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2420 109),Z7175,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3259⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R Z4784 u8 8) u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u106 Z1758 106),Z6130,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2588 49),Z7746,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3491⟩,⟨⟨(R u92 Z1024 92),(R (R Z4871 u8 8) u72 72),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1975,Z6422,Z1975,Z1975⟩,Z2784,Z3774⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1111 24),Z5098,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 Z2057 103),Z6550,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u1 Z195 1),Z4187,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1360,Z5448,Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6800,(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u124 Z3035 124)⟩,⟨⟨Z550,Z4574,Z550,Z550⟩,⟨(R u93 Z1534 93),Z5992,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2490 49),Z7330,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R u124 Z3307 124)⟩,⟨⟨Z921,(R (R Z4809 u8 8) u72 72),Z921,Z921⟩,⟨Z1838,Z6202,Z1838,Z1838⟩,⟨(R u124 Z2663 124),Z7805,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3885,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1167,Z5223,Z1167,Z1167⟩,⟨(R u109 Z2128 109),Z6616,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u24 Z2859 24)⟩,⟨⟨Z292,Z4266,Z292,Z292⟩,⟨(R u92 Z1440 92),Z5547,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2331 45),Z6861,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u124 Z3095 124)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4731,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1582 93),(R Z6028 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z7523,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3341⟩,⟨⟨Z959,(R (R Z4829 u8 8) u72 72),Z959,Z959⟩,⟨Z1863,Z6270,Z1863,Z1863⟩,⟨Z2742,Z7834,Z2742,Z2742⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4006 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1214 24),Z5313,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2189,(R Z6652 u64 64),Z2189,Z2189⟩,(R u113 Z2928 113)⟩,⟨⟨(R u103 Z344 103),Z4379,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1483 29),Z5674,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,(R Z7015 u64 64),Z2382,Z2382⟩,Z3183⟩,⟨⟨Z724,(R (R Z4769 u8 8) u72 72),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6086,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7611 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3451⟩,⟨⟨Z993,(R (R Z4853 u8 8) u72 72),Z993,Z993⟩,⟨Z1951,Z6382,Z1951,Z1951⟩,Z2772,Z3756⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4046 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1304,Z5373,Z1304,Z1304⟩,⟨Z2242,Z6690,Z2242,Z2242⟩,(R u106 Z2989 106)⟩,⟨⟨(R u12 Z471 12),Z4507,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1501 29),Z5806,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2424 109),Z7207,(R u109 Z2424 109),(R u109 Z2424 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R Z4788 u8 8) u72 72),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u103 (R u99 Z1798 99) 103),Z6142,(R u103 (R u99 Z1798 99) 103),(R u103 (R u99 Z1798 99) 103)⟩,⟨(R u113 (R u99 Z2604 99) 113),Z7751,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3498⟩,⟨⟨Z1031,(R (R Z4889 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u103 (R u99 Z2008 99) 103),Z6430,(R u103 (R u99 Z2008 99) 103),(R u103 (R u99 Z2008 99) 103)⟩,Z2789,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1142 u88 88),Z5136,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2064 103),Z6560,(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u103 Z2833 103)⟩,⟨⟨Z244,Z4210,Z244,Z244⟩,⟨(R Z1382 u28 28),Z5495,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2316 109),Z6812,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3051⟩,⟨⟨Z557,Z4605,Z557,Z557⟩,⟨Z1553,Z6004,Z1553,Z1553⟩,⟨(R u49 Z2497 49),Z7370,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3314⟩,⟨⟨Z928,(R (R Z4814 u8 8) u72 72),Z928,Z928⟩,⟨(R u99 Z1848 99),Z6216,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u124 Z2672 124),Z7809,(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z3982 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1196 u88 88),Z5238,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u106 Z2176 106),Z6624,(R u106 Z2176 106),(R u106 Z2176 106)⟩,Z2874⟩,⟨⟨(R Z296 u72 72),Z4306,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5575,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2338 45),Z6867,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4754 u8 8) u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1592 93),Z6046,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z7541,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3357⟩,⟨⟨Z968,(R (R Z4836 u8 8) u72 72),Z968,Z968⟩,⟨(R u109 Z1905 109),Z6280,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2750,Z7844,Z2750,Z2750⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4013 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5323,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R Z2214 u35 35),Z6660,(R Z2214 u35 35),(R Z2214 u35 35)⟩,Z2964⟩,⟨⟨Z406,Z4402,Z406,Z406⟩,⟨(R u93 Z1487 93),Z5707,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2394 45),Z7087,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3207⟩,⟨⟨(R u80 Z755 80),(R (R Z4773 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1735,Z6094,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z7618,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩,⟨⟨(R u24 Z1001 24),(R (R Z4858 u8 8) u72 72),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1962,Z6392,Z1962,Z1962⟩,Z2776,Z3762⟩⟩,⟨⟨⟨(R u12 Z150 12),Z4131,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R Z1329 u28 28),Z5381,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2269 106),(R Z6700 u64 64),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3012⟩,⟨⟨(R u106 Z503 106),Z4518,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u29 Z1505 29),Z5954,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7266,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4794 u8 8) u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u103 (R u99 Z1810 99) 103),Z6152,(R u103 (R u99 Z1810 99) 103),(R u103 (R u99 Z1810 99) 103)⟩,⟨(R u113 Z2614 113),Z7756,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3505⟩,⟨⟨(R u29 Z1044 29),(R (R Z4894 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 (R u99 Z2015 99) 103),Z6438,(R u103 (R u99 Z2015 99) 103),(R u103 (R u99 Z2015 99) 103)⟩,(R Z2810 u39 39),Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1146,Z5161,Z1146,Z1146⟩,⟨Z2073,(R Z6568 u64 64),Z2073,Z2073⟩,Z2843⟩,⟨⟨Z267,Z4230,Z267,Z267⟩,⟨(R u92 Z1388 92),Z5521,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2321 109),Z6841,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u124 (R u92 Z3087 92) 124)⟩,⟨⟨(R Z562 u76 76),Z4679,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1557 29),Z6012,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2508 113),Z7381,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3320⟩,⟨⟨Z933,(R (R Z4820 u8 8) u72 72),Z933,Z933⟩,⟨(R u99 Z1852 99),(R Z6232 u64 64),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨Z2681,Z7818,Z2681,Z2681⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3991 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,Z5256,Z1200,Z1200⟩,⟨(R u106 Z2180 106),Z6632,(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z2887⟩,⟨⟨Z300,Z4315,Z300,Z300⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5619,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u109 Z2358 109),(R Z6873 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4758 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,Z6062,Z1606,Z1606⟩,⟨(R u49 Z2529 49),(R Z7545 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3382⟩,⟨⟨Z983,(R (R Z4840 u8 8) u72 72),Z983,Z983⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,Z2757,Z3719⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4027 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1255 29),Z5330,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2223 99),(R Z6672 u64 64),(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u124 (R u106 Z2975 106) 124)⟩,⟨⟨(R u65 Z440 65),Z4427,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1492 93),Z5724,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z7157 u64 64),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 Z806 80),(R (R Z4779 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1750,Z6106,Z1750,Z1750⟩,⟨(R u49 Z2576 49),Z7741,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3465⟩,⟨⟨(R u92 Z1017 92),(R (R Z4864 u8 8) u72 72),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1969,Z6410,Z1969,Z1969⟩,Z2780,Z3767⟩⟩,⟨⟨⟨Z183,Z4151,Z183,Z183⟩,⟨Z1343,Z5419,Z1343,Z1343⟩,⟨(R u106 Z2279 106),Z6758,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3023 u60 60)⟩,⟨⟨(R u12 Z513 12),Z4534,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u29 Z1509 29),Z5962,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2471 80),Z7272,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3299⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4799 u8 8) u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1830,Z6162,Z1830,Z1830⟩,⟨Z2628,(R Z7765 u64 64),Z2628,Z2628⟩,Z3546⟩,⟨⟨(R u93 Z1077 93),(R (R Z4900 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 (R u99 Z2022 99) 103),(R Z6446 u64 64),(R u103 (R u99 Z2022 99) 103),(R u103 (R u99 Z2022 99) 103)⟩,Z2818,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3845,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1099 24),Z5088,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2044,Z6544,Z2044,Z2044⟩,(R u103 Z2823 103)⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4182,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u92 Z1349 92),Z5437,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u45 Z2298 45),Z6773,(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R u124 Z3031 124)⟩,⟨⟨Z529,Z4550,Z529,Z529⟩,⟨(R u93 Z1531 93),Z5978,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2480 80),Z7312,(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3304⟩,⟨⟨Z906,(R (R Z4804 u8 8) u72 72),Z906,Z906⟩,⟨Z1835,Z6184,Z1835,Z1835⟩,⟨(R Z2653 u60 60),Z7801,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z1155 24),Z5210,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 (R u106 Z2116 106) 109),Z6610,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,Z2852⟩,⟨⟨Z283,Z4258,Z283,Z283⟩,⟨(R u92 Z1395 92),Z5533,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2326 109),Z6856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u124 Z3092 124)⟩,⟨⟨(R u12 Z574 12),Z4694,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u29 Z1568 29),Z6022,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2515 113),Z7493,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3333⟩,⟨⟨Z953,(R (R Z4826 u8 8) u72 72),Z953,Z953⟩,⟨Z1857,Z6256,Z1857,Z1857⟩,⟨Z2734,Z7828,Z2734,Z2734⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3999 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1208 24),Z5284,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u106 Z2186 106),Z6646,(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R Z2892 u88 88)⟩,⟨⟨(R u103 Z341 103),Z4355,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1473 29),Z5661,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2363 109),(R Z6883 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z708 80),(R (R Z4766 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u92 (R u80 Z1651 80) 92),Z6080,(R u92 (R u80 Z1651 80) 92),(R u92 (R u80 Z1651 80) 92)⟩,⟨(R u113 Z2550 113),Z7559,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩,⟨⟨Z989,(R (R Z4848 u8 8) u72 72),Z989,Z989⟩,⟨Z1945,Z6374,Z1945,Z1945⟩,Z2769,Z3738⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4035 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1287 93),Z5350,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2233 99),Z6682,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u124 Z2985 124)⟩,⟨⟨Z459,Z4471,Z459,Z459⟩,⟨(R u93 Z1497 93),Z5784,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2421 109),Z7180,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3260⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4785 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R Z1761 u97 97),Z6132,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2590 49),(R Z7747 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3493⟩,⟨⟨Z1025,(R (R Z4872 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1976,Z6424,Z1976,Z1976⟩,Z2785,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1114,Z5101,Z1114,Z1114⟩,⟨(R u103 Z2058 103),Z6552,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u103 Z2830 103)⟩,⟨⟨(R u1 Z206 1),Z4190,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1376,Z5455,Z1376,Z1376⟩,⟨(R u109 Z2313 109),Z6801,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3038⟩,⟨⟨Z551,Z4583,Z551,Z551⟩,⟨(R u93 Z1535 93),Z5998,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2491 49),(R Z7331 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R u124 Z3308 124)⟩,⟨⟨Z923,(R (R Z4811 u8 8) u72 72),Z923,Z923⟩,⟨(R u99 Z1845 99),Z6204,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u124 Z2665 124),Z7806,(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,Z5229,Z1191,Z1191⟩,⟨(R u106 Z2164 106),Z6618,(R u106 Z2164 106),(R u106 Z2164 106)⟩,Z2867⟩,⟨⟨Z293,Z4274,Z293,Z293⟩,⟨(R u92 Z1441 92),Z5550,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2332 45),(R Z6862 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u124 (R u92 Z3096 92) 124)⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R (R Z4751 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1583 93),Z6030,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2522,(R Z7530 u64 64),Z2522,Z2522⟩,Z3351⟩,⟨⟨Z960,(R (R Z4832 u8 8) u72 72),Z960,Z960⟩,⟨Z1864,Z6272,Z1864,Z1864⟩,⟨Z2746,Z7835,Z2746,Z2746⟩,Z3671⟩⟩,⟨⟨⟨Z87,(R (R Z4007 u8 8) u72 72),Z87,Z87⟩,⟨(R u24 Z1216 24),Z5314,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2199,Z6654,Z2199,Z2199⟩,(R u113 Z2933 113)⟩,⟨⟨(R u103 Z345 103),Z4381,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1484 93),Z5676,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),Z7020,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3195⟩,⟨⟨(R Z745 u16 16),(R (R Z4770 u8 8) u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1712,Z6088,Z1712,Z1712⟩,⟨(R u113 Z2554 113),Z7612,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨(R u24 Z995 24),(R (R Z4854 u8 8) u72 72),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1956,Z6384,Z1956,Z1956⟩,Z2773,Z3758⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4047 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1307,Z5377,Z1307,Z1307⟩,⟨(R u12 Z2249 12),Z6692,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R u106 Z2991 106)⟩,⟨⟨Z491,Z4510,Z491,Z491⟩,⟨(R u29 Z1502 29),Z5812,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2435,Z7249,Z2435,Z2435⟩,Z3292⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4789 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u99 Z1799 99),Z6146,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u113 Z2605 113),Z7752,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩,⟨⟨(R u92 Z1035 92),(R (R Z4890 u8 8) u72 72),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u103 (R u99 Z2009 99) 103),Z6432,(R u103 (R u99 Z2009 99) 103),(R u103 (R u99 Z2009 99) 103)⟩,Z2796,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1143 u88 88),Z5139,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2067,Z6562,Z2067,Z2067⟩,Z2835⟩,⟨⟨Z247,Z4211,Z247,Z247⟩,⟨(R Z1383 u28 28),Z5497,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2317 109),Z6813,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u92 Z3082 92) 124)⟩,⟨⟨(R Z559 u76 76),Z4615,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1554 29),Z6006,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2505 49),Z7372,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3317⟩,⟨⟨Z930,(R (R Z4815 u8 8) u72 72),Z930,Z930⟩,⟨(R u99 Z1849 99),Z6218,(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨Z2673,Z7810,Z2673,Z2673⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3983 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1197 u88 88),Z5243,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u106 Z2177 106),(R Z6626 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,Z2877⟩,⟨⟨(R Z297 u72 72),Z4310,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5589,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u45 Z2339 45),(R Z6868 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3105⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4755 u8 8) u72 72),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1593 93),Z6048,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2526 49),Z7542,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3359⟩,⟨⟨Z969,(R (R Z4837 u8 8) u72 72),Z969,Z969⟩,⟨(R u109 Z1906 109),Z6286,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2751,Z7846,Z2751,Z2751⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4014 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u24 (R Z1226 u8 8) 24),Z5325,(R u24 (R Z1226 u8 8) 24),(R u24 (R Z1226 u8 8) 24)⟩,⟨(R Z2215 u35 35),Z6664,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R (R Z2967 u42 42) u60 60)⟩,⟨⟨(R u1 Z408 1),Z4415,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z5719,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2395 45),(R Z7106 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3208⟩,⟨⟨(R u80 Z756 80),(R (R Z4774 u8 8) u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R Z1736 u42 42),(R Z6098 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2558 113),(R Z7622 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩,⟨⟨(R u24 Z1002 24),(R (R Z4859 u8 8) u72 72),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1963,Z6394,Z1963,Z1963⟩,Z2777,Z3763⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4134,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1330 u28 28),Z5388,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2270 106),(R Z6708 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3016⟩,⟨⟨(R u106 Z504 106),Z4519,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u29 Z1506 29),Z5956,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7267,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4795 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u99 (R Z1815 u97 97) 99),Z6154,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z7758 u64 64),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3506⟩,⟨⟨Z1065,(R (R Z4896 u8 8) u72 72),Z1065,Z1065⟩,⟨(R u103 (R u99 Z2016 99) 103),Z6440,(R u103 (R u99 Z2016 99) 103),(R u103 (R u99 Z2016 99) 103)⟩,Z2815,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1147 u88 88),Z5163,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2082 u72 72),Z6602,(R Z2082 u72 72),(R Z2082 u72 72)⟩,(R u24 Z2844 24)⟩,⟨⟨(R Z268 u8 8),Z4231,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u92 Z1389 92),Z5522,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u109 Z2322 109),Z6842,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u124 (R u92 Z3088 92) 124)⟩,⟨⟨(R Z563 u76 76),Z4686,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u29 Z1564 29),Z6014,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2510 113),(R Z7382 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3321⟩,⟨⟨Z934,(R (R Z4821 u8 8) u72 72),Z934,Z934⟩,⟨(R u99 Z1853 99),Z6238,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u49 Z2682 49),Z7820,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3994 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1202 24),Z5268,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u106 Z2182 106),Z6634,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R Z2888 u88 88)⟩,⟨⟨(R Z321 u8 8),Z4317,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5621,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u109 Z2359 109),Z6875,(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4759 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z6070,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2530 49),(R Z7551 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3384⟩,⟨⟨Z984,(R (R Z4843 u8 8) u72 72),Z984,Z984⟩,⟨Z1936,Z6352,Z1936,Z1936⟩,Z2762,Z3722⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4029 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 Z1267 29),Z5331,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u99 Z2224 99),Z6674,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z441 65),Z4435,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1493 93),Z5739,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2411 109),Z7158,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u80 Z807 80),(R (R Z4780 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1751,Z6114,Z1751,Z1751⟩,⟨(R u49 Z2577 49),Z7742,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3467⟩,⟨⟨Z1018,(R (R Z4866 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1971,Z6412,Z1971,Z1971⟩,Z2781,Z3769⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z4154,(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u92 Z1344 92),Z5421,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6759,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u12 Z518 12),Z4538,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1510 29),Z5966,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2474 80),(R Z7277 u64 64),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3300⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4800 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1831,(R Z6166 u64 64),Z1831,Z1831⟩,⟨(R Z2649 u60 60),Z7797,(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3547⟩,⟨⟨(R u93 Z1082 93),(R (R Z4903 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2027 103),(R Z6448 u64 64),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u103 Z2819 103),Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3847,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1107 24),Z5090,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2047,Z6546,Z2047,Z2047⟩,(R u103 Z2827 103)⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4183,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1353,Z5442,Z1353,Z1353⟩,⟨(R u45 Z2300 45),(R Z6778 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u124 Z3032 124)⟩,⟨⟨Z531,Z4551,Z531,Z531⟩,⟨(R u93 Z1532 93),Z5980,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u80 Z2481 80),Z7318,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3305⟩,⟨⟨Z907,(R (R Z4807 u8 8) u72 72),Z907,Z907⟩,⟨Z1836,Z6194,Z1836,Z1836⟩,⟨(R Z2654 u60 60),(R Z7802 u64 64),(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3882,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1158 24),Z5218,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2121 109),Z6612,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u24 Z2853 24)⟩,⟨⟨Z290,Z4259,Z290,Z290⟩,⟨Z1406,Z5541,Z1406,Z1406⟩,⟨(R u109 Z2328 109),Z6857,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u124 (R u92 Z3093 92) 124)⟩,⟨⟨(R u12 Z580 12),Z4719,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u29 Z1569 29),Z6024,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2517 113),Z7496,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩,⟨⟨Z957,(R (R Z4827 u8 8) u72 72),Z957,Z957⟩,⟨Z1859,Z6262,Z1859,Z1859⟩,⟨Z2736,(R Z7829 u64 64),Z2736,Z2736⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4002 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1210 24),Z5308,(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u106 Z2187 106),Z6648,(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u49 Z2895 49)⟩,⟨⟨(R u103 Z342 103),Z4366,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1475 29),Z5662,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),(R Z6916 u64 64),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z715,(R (R Z4767 u8 8) u72 72),Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6082,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2551 113),Z7606,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩,⟨⟨(R u24 Z990 24),(R (R Z4849 u8 8) u72 72),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1946,Z6378,Z1946,Z1946⟩,Z2770,Z3739⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4042 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1292 93),Z5351,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2235 99),Z6684,(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u124 (R u106 Z2986 106) 124)⟩,⟨⟨(R u12 Z460 12),Z4479,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1498 93),Z5788,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7182,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3261⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4786 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u103 (R u99 Z1796 99) 103),Z6138,(R u103 (R u99 Z1796 99) 103),(R u103 (R u99 Z1796 99) 103)⟩,⟨(R u113 Z2602 113),Z7748,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩,⟨⟨(R u92 Z1029 92),(R (R Z4874 u8 8) u72 72),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u103 (R u99 Z2004 99) 103),Z6426,(R u103 (R u99 Z2004 99) 103),(R u103 (R u99 Z2004 99) 103)⟩,Z2786,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3857,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,Z5118,Z1127,Z1127⟩,⟨(R u103 Z2059 103),Z6554,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2831⟩,⟨⟨(R u65 Z221 65),Z4199,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1380,Z5469,Z1380,Z1380⟩,⟨(R u109 Z2314 109),Z6810,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3043⟩,⟨⟨Z555,Z4597,Z555,Z555⟩,⟨(R u93 Z1536 93),Z6000,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2492 49),Z7360,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R u124 Z3309 124)⟩,⟨⟨Z926,(R (R Z4812 u8 8) u72 72),Z926,Z926⟩,⟨(R u99 Z1846 99),Z6210,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u124 Z2669 124),(R Z7807 u64 64),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3978 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1193,Z5233,Z1193,Z1193⟩,⟨(R u106 Z2170 106),Z6620,(R u106 Z2170 106),(R u106 Z2170 106)⟩,Z2868⟩,⟨⟨(R Z294 u72 72),Z4290,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5555,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2333 45),Z6863,(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u124 (R u92 Z3097 92) 124)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4752 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1590 93),Z6034,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2523 49),Z7539,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3352⟩,⟨⟨Z962,(R (R Z4833 u8 8) u72 72),Z962,Z962⟩,⟨Z1870,Z6274,Z1870,Z1870⟩,⟨Z2748,(R Z7839 u64 64),Z2748,Z2748⟩,Z3675⟩⟩,⟨⟨⟨Z88,(R (R Z4009 u8 8) u72 72),Z88,Z88⟩,⟨(R u24 Z1219 24),Z5317,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R Z2211 u35 35),Z6656,(R Z2211 u35 35),(R Z2211 u35 35)⟩,Z2942⟩,⟨⟨(R u103 Z346 103),Z4382,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1485 93),Z5678,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),(R Z7021 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3205⟩,⟨⟨(R Z747 u16 16),(R (R Z4771 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1733 u42 42),Z6090,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2555 113),Z7616,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨(R u24 Z996 24),(R (R Z4855 u8 8) u72 72),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1957,Z6386,Z1957,Z1957⟩,Z2774,Z3759⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z4122,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1327,Z5378,Z1327,Z1327⟩,⟨(R u12 Z2251 12),Z6694,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z2999⟩,⟨⟨(R u106 Z492 106),Z4514,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u29 Z1503 29),Z5858,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2456 u64 64),(R Z7256 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3293⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4790 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u103 (R u99 Z1808 99) 103),Z6148,(R u103 (R u99 Z1808 99) 103),(R u103 (R u99 Z1808 99) 103)⟩,⟨(R u113 Z2612 113),(R Z7753 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3501⟩,⟨⟨(R Z1038 u88 88),(R (R Z4892 u8 8) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 (R u99 Z2010 99) 103),Z6434,(R u103 (R u99 Z2010 99) 103),(R u103 (R u99 Z2010 99) 103)⟩,Z2802,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1144 u88 88),Z5156,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2068,Z6564,Z2068,Z2068⟩,Z2840⟩,⟨⟨Z255,Z4215,Z255,Z255⟩,⟨(R Z1384 u28 28),Z5512,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2318 109),(R Z6817 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3083 124)⟩,⟨⟨(R Z560 u76 76),Z4618,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1555 29),Z6008,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2506 113),(R Z7376 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3318⟩,⟨⟨Z931,(R (R Z4816 u8 8) u72 72),Z931,Z931⟩,⟨(R u99 Z1850 99),Z6220,(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u124 Z2674 124),(R Z7811 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3986 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),Z5249,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u106 Z2178 106),(R Z6628 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z2878⟩,⟨⟨Z298,Z4313,Z298,Z298⟩,⟨(R u92 Z1450 92),Z5599,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6869,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4756 u8 8) u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z6050,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2527 49),Z7543,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3373⟩,⟨⟨Z979,(R (R Z4838 u8 8) u72 72),Z979,Z979⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6290 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2752,(R Z7848 u64 64),Z2752,Z2752⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4015 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R Z1227 u8 8) 24),Z5327,(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R u99 Z2217 99),Z6668,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R (R Z2970 u42 42) u60 60)⟩,⟨⟨(R u1 Z414 1),Z4418,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1490 93),Z5721,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z7147,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3209⟩,⟨⟨(R u80 Z758 80),(R (R Z4775 u8 8) u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1737 u42 42),(R Z6100 u64 64),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2574,Z7625,Z2574,Z2574⟩,Z3462⟩,⟨⟨Z1005,(R (R Z4862 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1966,(R Z6398 u64 64),Z1966,Z1966⟩,Z2778,Z3764⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4146,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u92 Z1335 92),Z5389,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6712 u64 64),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,Z3017⟩,⟨⟨(R Z506 u76 76),Z4530,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1507 29),Z5958,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7270,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u124 Z3297 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4797 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1818,Z6156,Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z7761,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3519⟩,⟨⟨(R u93 Z1070 93),(R (R Z4897 u8 8) u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u99 Z2020 99) 103),Z6442,(R u103 (R u99 Z2020 99) 103),(R u103 (R u99 Z2020 99) 103)⟩,(R u103 Z2816 103),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1148,Z5164,Z1148,Z1148⟩,⟨Z2083,Z6604,Z2083,Z2083⟩,Z2846⟩,⟨⟨(R Z270 u8 8),Z4246,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u92 Z1391 92),Z5523,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2323 109),Z6843,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u124 Z3089 124)⟩,⟨⟨Z564,Z4687,Z564,Z564⟩,⟨(R u29 Z1565 29),Z6016,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2511 113),Z7383,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3325⟩,⟨⟨Z936,(R (R Z4822 u8 8) u72 72),Z936,Z936⟩,⟨(R u99 Z1854 99),Z6242,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u113 Z2708 113),(R Z7822 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3995 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1203 24),Z5273,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u106 Z2183 106),Z6636,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R Z2889 u88 88)⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4323,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u92 (R Z1460 u76 76) 92),Z5623,(R u92 (R Z1460 u76 76) 92),(R u92 (R Z1460 u76 76) 92)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6876,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z671,(R (R Z4762 u8 8) u72 72),Z671,Z671⟩,⟨(R u92 (R u80 Z1638 80) 92),Z6072,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u49 Z2531 49),Z7552,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3385⟩,⟨⟨Z985,(R (R Z4844 u8 8) u72 72),Z985,Z985⟩,⟨Z1937,Z6362,Z1937,Z1937⟩,Z2763,Z3724⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4030 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1278,Z5334,Z1278,Z1278⟩,⟨(R u99 Z2229 99),Z6676,(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u106 Z2978 106)⟩,⟨⟨(R u65 Z446 65),Z4455,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1494 93),Z5742,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2412 109),Z7165,(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3242⟩,⟨⟨(R u80 Z813 80),(R (R Z4782 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u106 Z1755 106),Z6116,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2579 49),Z7743,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩,⟨⟨Z1019,(R (R Z4867 u8 8) u72 72),Z1019,Z1019⟩,⟨Z1972,Z6418,Z1972,Z1972⟩,Z2782,Z3771⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4155,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u92 Z1345 92),Z5422,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6763 u64 64),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u12 Z519 12),Z4539,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1528 93),Z5968,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u80 Z2476 80),Z7278,(R u80 Z2476 80),(R u80 Z2476 80)⟩,(R u124 Z3301 124)⟩,⟨⟨Z883,(R (R Z4801 u8 8) u72 72),Z883,Z883⟩,⟨Z1832,(R Z6168 u64 64),Z1832,Z1832⟩,⟨(R Z2650 u60 60),Z7798,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3559⟩,⟨⟨(R u93 Z1083 93),Z5061,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,Z2820,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30210 ok30210)
