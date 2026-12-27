import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s17932 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 116553870327838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362575917) (lf 7305649318299359805448) (lf 4362575917) (lf 4362575917)) (lf 15503777959) (lf 13087014936)) (node (node (lf 1712271) (lf 1135002771931004974) (lf 1712271) (lf 1712271)) (node (lf 57729796874309) (lf 7674674278363839266836) (lf 57729796874309) (lf 57729796874309)) (lf 132506990739664) (lf 10939531328)) (node (node (lf 95668720124038) (lf 6443040832) (lf 95668720124038) (lf 95668720124038)) (node (lf 102762974726248130400518164) (lf 1044943972181000240) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 115457101795695841518534718) (lf 1135039058432458864)) (node (node (lf 35737416622125) (lf 1135019264605683788) (lf 35737416622125) (lf 35737416622125)) (lf 1810645) (lf 3490125) (lf 1144026463994478616))) (node (node (node (lf 4630585349) (lf 139646433230878) (lf 4630585349) (lf 4630585349)) (node (lf 516143) (lf 1044909887320358920) (lf 516143) (lf 516143)) (lf 62129722466349) (lf 116561319460894)) (node (node (lf 17044108140563) (lf 8855401021365870575662) (lf 17044108140563) (lf 17044108140563)) (node (lf 100344827939109294114947084) (lf 1107967979624464406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980549813) (lf 13087014984)) (node (node (lf 7046832165) (lf 139646433083456) (lf 7046832165) (lf 7046832165)) (node (lf 103366625961301253300994070) (lf 8707908156658962727000) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1729451534465237088) (lf 131948911771672)) (node (node (lf 64324987412517) (lf 1144052852273938510) (lf 64324987412517) (lf 64324987412517)) (lf 17047478486) (lf 3539287) (lf 1135039055815114776))) (node (node (node (lf 13355786375) (lf 1144008871808335916) (lf 13355786375) (lf 13355786375)) (node (lf 1728707) (lf 8560181037701221892104) (lf 1728707) (lf 1728707)) (lf 130307497500845) (lf 107213927219244)) (node (node (lf 48929945329673) (lf 1144013269854847028) (lf 48929945329673) (lf 48929945329673)) (node (lf 100949364644900102929465358) (lf 1062939679261065252) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577896681) (lf 10939531342)) (node (node (lf 59926672416781) (lf 112155421147208) (lf 59926672416781) (lf 59926672416781)) (lf 53332287332425) (lf 3359023) (lf 95663954444312)) (node (node (lf 3825524759) (lf 9372081014206750490710) (lf 3825524759) (lf 3825524759)) (lf 1925315) (lf 3309923) (lf 1135002771930857502))) (node (node (node (lf 1155205) (lf 1144008871808598060) (lf 1155205) (lf 1155205)) (node (lf 126458200121538) (lf 6789068429939049660430) (lf 126458200121538) (lf 126458200121538)) (lf 140203773485231) (lf 98962489499700)) (node (node (lf 86441664369572064459407374) (lf 1144013269854961716) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14430150867) (lf 972868784883105830) (lf 14430150867) (lf 14430150867)) (lf 1007723) (lf 1144030866671910996)) (node (node (lf 26941189349415) (lf 1135039055815114824) (lf 26941189349415) (lf 26941189349415)) (lf 1810643) (lf 3375425) (lf 117653516058648)) (node (node (lf 4362543129) (lf 1130522266879852612) (lf 4362543129) (lf 4362543129)) (lf 16443547845) (lf 3506559) (lf 131948912050206)))) (node (node (node (node (lf 1335429) (lf 138546787237918) (lf 1335429) (lf 1335429)) (node (lf 8389107757) (lf 747672308155727880) (lf 8389107757) (lf 8389107757)) (lf 13282160193960349040712) (lf 139646432993304)) (node (node (lf 114358739894408) (lf 1135002771931070510) (lf 114358739894408) (lf 114358739894408)) (node (lf 57729259970569) (lf 738672805482364950) (lf 57729259970569) (lf 57729259970569)) (lf 16443662515) (lf 131948912074816)) (node (node (lf 3288653861) (lf 112155421147200) (lf 3288653861) (lf 3288653861)) (node (lf 9003002018649834406084) (lf 8560181064089500958776) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1148555359906676926) (lf 1144046259834699888)) (node (node (lf 62126769446959) (lf 9372081008709192351820) (lf 62126769446959) (lf 62126769446959)) (lf 1826911) (lf 3457359) (lf 138546787237912))) (node (node (node (lf 13221568645) (lf 783720899605282860) (lf 13221568645) (lf 13221568645)) (node (lf 8523341871) (lf 8560117987306438590472) (lf 8523341871) (lf 8523341871)) (lf 132507057873069) (lf 6442999838)) (node (node (lf 5838675991) (lf 1144009971320225838) (lf 5838675991) (lf 5838675991)) (node (lf 8117504253868195217548) (lf 8781695096670051434518) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 9298262528114529304756) (lf 954875276826345539)) (node (node (lf 3825606665) (lf 1135023662652096576) (lf 3825606665) (lf 3825606665)) (lf 9076798002144061571270) (lf 3547567) (lf 918828887084204056)) (node (node (lf 93091568025198314593337380) (lf 9371909876321398472788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 12986944728738600517712) (lf 3391835) (lf 94562295316510))) (node (node (node (lf 13355901063) (lf 918828888426643500) (lf 13355901063) (lf 13355901063)) (node (lf 46734412128261) (lf 9076689871766028861448) (lf 46734412128261) (lf 46734412128261)) (lf 8855504637150434525356) (lf 107214061174830)) (node (node (lf 10330573028832560988180) (lf 1135006070465953844) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 53331750412365) (lf 7674674287159932289060) (lf 53331750412365) (lf 53331750412365)) (lf 16577667257) (lf 138549404860494)) (node (node (lf 90673421238059478307651596) (lf 1144026463994478664) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 12691760790363645214744) (lf 3391797) (lf 98960341893144)) (node (node (lf 11437260579666500304918) (lf 9372081028500401651824) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 8929278100447367282850) (lf 3482023) (lf 98961281417246))) (node (node (node (lf 1679501) (lf 7527082325669036064814) (lf 1679501) (lf 1679501)) (node (lf 1035945575395639430) (lf 738668407435853838) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1974385) (lf 1144021519816441908)) (node (node (lf 1466531) (lf 9298122882434240004148) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 1107976775717486630) (lf 1744981) (lf 1744981)) (lf 2056427) (lf 1080981571400237142)) (node (node (lf 25841409253391) (lf 112156629123148) (lf 25841409253391) (lf 25841409253391)) (lf 1827019) (lf 3506497) (lf 139646432968728)) (node (node (lf 1007679) (lf 7231763262812585050120) (lf 1007679) (lf 1007679)) (lf 1892455) (lf 94568939094040) (lf 5235081246)))) (node (node (node (node (lf 1597575) (lf 1135023662652096542) (lf 1597575) (lf 1597575)) (node (lf 1548461) (lf 7674593206973476683784) (lf 1548461) (lf 1548461)) (lf 7449976939) (lf 10939269150)) (node (node (lf 945853788350218387) (lf 9298077843139431333934) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1663051) (lf 828744798566744086) (lf 1663051) (lf 1663051)) (lf 68727329169461) (lf 138551552344128)) (node (node (lf 3825606695) (lf 1080976068271767616) (lf 3825606695) (lf 3825606695)) (node (lf 9003002017000365523092) (lf 8707755023276515573828) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8523849793) (lf 1144052856904466556)) (node (node (lf 7583834161) (lf 1144030862041055310) (lf 7583834161) (lf 7583834161)) (lf 6510338079) (lf 3391829) (lf 1144030862041055256))) (node (node (node (lf 13221666949) (lf 9297969755648862617644) (lf 13221666949) (lf 13221666949)) (node (lf 11806208975238779568176) (lf 7969876220142187741192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 139104396091621) (lf 138549404860446)) (node (node (lf 14362534034) (lf 98960878862388) (lf 14362534034) (lf 14362534034)) (node (lf 44535523139655) (lf 8560036937906308562980) (lf 44535523139655) (lf 44535523139655)) (lf 13798732086116386390102) (lf 112161125564492)) (node (node (lf 3154485291) (lf 1135024762163740736) (lf 3154485291) (lf 3154485291)) (lf 9076798001593970114710) (lf 3490073) (lf 1135001672419213336)) (node (node (lf 134702322573461) (lf 9298239993616737894484) (lf 134702322573461) (lf 134702322573461)) (lf 106994141370981130044981282) (lf 3318163) (lf 1080958476085461022))) (node (node (node (lf 4899151881) (lf 1144008871808450604) (lf 4899151881) (lf 4899151881)) (node (lf 954875284410613892) (lf 8781623031379431981064) (lf 954875284410613892) (lf 954875284410613892)) (lf 62129856700463) (lf 1135002774548742190)) (node (node (lf 1220749) (lf 918833286473154612) (lf 1220749) (lf 1220749)) (node (lf 53331750395977) (lf 7674737337554715590692) (lf 53331750395977) (lf 53331750395977)) (lf 15638143161) (lf 963886874261880899)) (node (node (lf 130303739076749) (lf 138546787237960) (lf 130303739076749) (lf 130303739076749)) (lf 761939) (lf 3359031) (lf 963869282075574296)) (node (node (lf 466997) (lf 882786895388696596) (lf 466997) (lf 466997)) (lf 7852564517) (lf 3449251) (lf 1135006070465789982))) (node (node (node (lf 13758734477) (lf 9371756733043346669614) (lf 13758734477) (lf 13758734477)) (node (lf 40136939708425) (lf 1044913185855242254) (lf 40136939708425) (lf 40136939708425)) (lf 62129454063665) (lf 5235015715)) (node (node (lf 125906229502117) (lf 1144013269855109172) (lf 125906229502117) (lf 125906229502117)) (node (lf 64327403610181) (lf 7969885243834116915238) (lf 64327403610181) (lf 64327403610181)) (lf 114852565098911132447113276) (lf 131948912312387)) (node (node (lf 91277957943849737030778894) (lf 7896161338824648720460) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 6510321749) (lf 3162439) (lf 6443040792)) (node (node (lf 1548467) (lf 6789077433839769534472) (lf 1548467) (lf 1548467)) (lf 16040927463) (lf 13086752792) (lf 139646433034270)))) (node (node (node (node (lf 1335443) (lf 1135024762163740702) (lf 1335443) (lf 1335443)) (node (lf 532543) (lf 882780298319101960) (lf 532543) (lf 532543)) (lf 9224444023324234301610) (lf 112163272884254)) (node (node (lf 14295408787) (lf 8855392014166615818286) (lf 14295408787) (lf 14295408787)) (node (lf 1053954476615417994) (lf 972859988790083606) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 16443662549) (lf 13086867528)) (node (node (lf 7046897703) (lf 117653516173376) (lf 7046897703) (lf 7046897703)) (node (lf 48934106488855) (lf 7969930297422576746566) (lf 48934106488855) (lf 48934106488855)) (lf 8389533793) (lf 5234737176)) (node (node (lf 12148170899) (lf 131948912312398) (lf 12148170899) (lf 12148170899)) (lf 8523604047) (lf 3539285) (lf 1144031961552699416))) (node (node (node (lf 4764852231) (lf 963864884029161516) (lf 4764852231) (lf 4764852231)) (node (lf 680003) (lf 9002893888271801679880) (lf 680003) (lf 680003)) (lf 139104396091565) (lf 94568939257900)) (node (node (lf 31337759301653) (lf 963869282075672628) (lf 31337759301653) (lf 31337759301653)) (node (lf 61028197556239) (lf 891802890870849572) (lf 61028197556239) (lf 61028197556239)) (lf 17114783959) (lf 1144026463994478659)) (node (node (lf 26941055131685) (lf 139646433230912) (lf 26941055131685) (lf 26941055131685)) (lf 48934106603545) (lf 3473695) (lf 918829986595848216)) (node (node (lf 9002839869819446395028) (lf 1135024762163822678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1925351) (lf 3490145) (lf 918829986595848222))) (node (node (node (lf 1155085) (lf 8855401020266358947884) (lf 1155085) (lf 1155085)) (node (lf 1630279) (lf 9003056017858387312648) (lf 1630279) (lf 1630279)) (lf 132507192090799) (lf 98960543318068)) (node (node (lf 10551816850382935736334) (lf 963869282075787316) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16174948557) (lf 9002947946860493013028) (lf 16174948557) (lf 16174948557)) (lf 135255501242552) (lf 1080980466318344259)) (node (node (lf 1062952877763674252) (lf 117654187327560) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 680011) (lf 3359035) (lf 4832362520)) (node (node (lf 466969) (lf 101158828245019) (lf 466969) (lf 466969)) (lf 15638241445) (lf 3416479) (lf 5235015710))) (node (node (node (lf 11745222791) (lf 954858784151830574) (lf 11745222791) (lf 11745222791)) (node (lf 57730333745223) (lf 828743699055116308) (lf 57730333745223) (lf 57730333745223)) (lf 132507057856721) (lf 116553870237760)) (node (node (lf 1026919682161262724) (lf 112155286896704) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 102762089264516544363790356) (lf 1107986671322202160) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1139548160517701820) (lf 138551552344160)) (node (node (lf 1071952929991475342) (lf 8855401037858544992332) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8389369941) (lf 3375437) (lf 954875276826345496)) (node (node (lf 1466539) (lf 6125057697579801018376) (lf 1466539) (lf 1466539)) (lf 16040911047) (lf 116553870237720) (lf 112156629106718))))) (node (node (node (node (node (lf 1106053) (lf 117653516173342) (lf 1106053) (lf 1106053)) (node (lf 8389140541) (lf 7674584199774221926408) (lf 8389140541) (lf 8389140541)) (lf 9076870068535266164902) (lf 131954482479128)) (node (node (lf 1155209) (lf 1144009971319963694) (lf 1155209) (lf 1155209)) (node (lf 44535120437257) (lf 8560117993903508357140) (lf 44535120437257) (lf 44535120437257)) (lf 7986913395) (lf 6442999872)) (node (node (lf 126455515504802) (lf 131948912115776) (lf 126455515504802) (lf 126455515504802)) (node (lf 134704738771141) (lf 1062958370958917680) (lf 134704738771141) (lf 134704738771141)) (lf 1148555360443678942) (lf 1135039055815114819)) (node (node (lf 62125695688749) (lf 1144026463994642508) (lf 62125695688749) (lf 62125695688749)) (lf 16980353229) (lf 3539277) (lf 117653516173336))) (node (node (node (lf 9463472261) (lf 1135039055815114782) (lf 9463472261) (lf 9463472261)) (node (lf 516127) (lf 1098953083654111240) (lf 516127) (lf 516127)) (lf 68726792233005) (lf 117653516083230)) (node (node (lf 17044108140551) (lf 9298122879135705120814) (lf 17044108140551) (lf 17044108140551)) (node (lf 130306155323589) (lf 7305739397988488773654) (lf 130306155323589) (lf 130306155323589)) (lf 16443547861) (lf 138551552344136)) (node (node (lf 3825508361) (lf 963886874261880896) (lf 3825508361) (lf 3825508361)) (lf 103367511432038939215151126) (lf 3293443) (lf 138546786844696)) (node (node (lf 64325255864341) (lf 963886874932985940) (lf 64325255864341) (lf 64325255864341)) (lf 6510338129) (lf 3211609) (lf 1144046255204073496))) (node (node (node (lf 10134610055) (lf 94564443029548) (lf 10134610055) (lf 10134610055)) (node (lf 1613893) (lf 8707754990291166740488) (lf 1613893) (lf 1613893)) (lf 139104127393965) (lf 1144008874291871788)) (node (node (lf 48932092846089) (lf 918833285130944564) (lf 48932092846089) (lf 48932092846089)) (node (lf 100949364644899552838074382) (lf 1071946878650023972) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577896665) (lf 6443089987)) (node (node (lf 59926403915789) (lf 954875276826345544) (lf 59926403915789) (lf 59926403915789)) (lf 53332287332377) (lf 3457327) (lf 1080959575597105176)) (node (node (lf 7986421799) (lf 1135039055815114848) (lf 7986421799) (lf 7986421799)) (lf 1925283) (lf 3309929) (lf 1144009971319816222))) (node (node (node (lf 11610988677) (lf 9298239971626505338924) (lf 11610988677) (lf 11610988677)) (node (lf 117661100425350) (lf 675618012652552206) (lf 117661100425350) (lf 117661100425350)) (lf 140203773452463) (lf 107214464090164)) (node (node (lf 1351843) (lf 954862083492184116) (lf 1351843) (lf 1351843)) (node (lf 16309199059) (lf 1044926379994775590) (lf 16309199059) (lf 16309199059)) (lf 2072827) (lf 117654187327555)) (node (node (lf 26941189349391) (lf 1144046255204073544) (lf 26941189349391) (lf 26941189349391)) (lf 1810635) (lf 3408193) (lf 6442975256)) (node (node (lf 1515700) (lf 1130522267014070342) (lf 1515700) (lf 1515700)) (lf 16443547813) (lf 3211649) (lf 138546787123230)))) (node (node (node (node (lf 1597573) (lf 139646433083422) (lf 1597573) (lf 1597573)) (node (lf 12685058221) (lf 6789149491433807593480) (lf 12685058221) (lf 12685058221)) (lf 16175145191) (lf 139651063988248)) (node (node (lf 10134659219) (lf 1144009971320029230) (lf 10134659219) (lf 10134659219)) (node (lf 57730333810761) (lf 7231862349700968775702) (lf 57730333810761) (lf 57730333810761)) (lf 16577880243) (lf 131954482479168)) (node (node (lf 3825524773) (lf 954875276826345536) (lf 3825524773) (lf 3825524773)) (node (lf 8117540287063797563540) (lf 7674737355146901635140) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 9408965512754617893054) (lf 1144052852273938467)) (node (node (lf 4362477613) (lf 963886874261880910) (lf 4362477613) (lf 4362477613)) (lf 6510338135) (lf 3539279) (lf 139646433083416))) (node (node (node (lf 11074117765) (lf 810742495222071340) (lf 11074117765) (lf 11074117765)) (node (lf 8523341855) (lf 9002839845076273135624) (lf 8523341855) (lf 8523341855)) (lf 139104127639757) (lf 13087014942)) (node (node (lf 5838725143) (lf 9298239972726016966702) (lf 5838725143) (lf 5838725143)) (node (lf 8707800064226900869260) (lf 747687701318516772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023543) (lf 954875284275494988)) (node (node (lf 7046897713) (lf 1144030862041055296) (lf 7046897713) (lf 7046897713)) (lf 9076798002144061571222) (lf 3211529) (lf 963864884028997656)) (node (node (lf 93091568025198314593337364) (lf 1080980466318442580) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 843877) (lf 3440987) (lf 918828887084204062))) (node (node (node (lf 13356032135) (lf 9298077842039919706156) (lf 13356032135) (lf 13356032135)) (node (lf 97926681115941660810297348) (lf 7969930263337716285448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 9298226494919463764140) (lf 95668451147822)) (node (node (lf 10330573028832560988168) (lf 918833285265195060) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 62127843434573) (lf 8560118002699601379364) (lf 62127843434573) (lf 62127843434573)) (lf 16443580633) (lf 138546787237955)) (node (node (lf 90673421238057828838834188) (lf 116553870327880) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 14564384981) (lf 3424565) (lf 918833285130780696)) (node (node (lf 11437512784544570687510) (lf 1130511267736879112) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 7852597349) (lf 3195253) (lf 954862082686615582))) (node (node (node (lf 13758734477) (lf 810743596881182766) (lf 13758734477) (lf 13758734477)) (node (lf 44535120453701) (lf 7674584203072756809742) (lf 44535120453701) (lf 44535120453701)) (lf 7584211049) (lf 13086818368)) (node (node (lf 1351717) (lf 9371909858729212428340) (lf 1351717) (lf 1351717)) (node (lf 64327403610195) (lf 8560118003799113007142) (lf 64327403610195) (lf 64327403610195)) (lf 2072701) (lf 1135024762163740739)) (node (node (lf 91276186993368266130636814) (lf 1080976068271784012) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 1728715) (lf 3522881) (lf 112155286896664)) (node (node (lf 417835) (lf 8559928836122088685576) (lf 417835) (lf 417835)) (lf 7047274567) (lf 98966985670680) (lf 116553870278686)))) (node (node (node (node (lf 1204363) (lf 1144030862041055262) (lf 1204363) (lf 1204363)) (node (lf 16980091053) (lf 8560036922513145774088) (lf 16980091053) (lf 16980091053)) (lf 109412288176133265261412394) (lf 4496818206)) (node (node (lf 1220629) (lf 9371864819434403758126) (lf 1220629) (lf 1220629)) (node (lf 5302231115) (lf 882787994900496406) (lf 5302231115) (lf 5302231115)) (lf 13724936101522781798484) (lf 139648916504640)) (node (node (lf 3288653833) (lf 1135019264605519936) (lf 3288653833) (lf 3288653833)) (node (lf 9003002018649834291348) (lf 7969930296323065118788) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 8523751521) (lf 4295213080)) (node (node (lf 1466419) (lf 117654187327566) (lf 1466419) (lf 1466419)) (lf 6376054863) (lf 3424597) (lf 117654187327512))) (node (node (node (lf 13221798021) (lf 918828887084367916) (lf 13221798021) (lf 13221798021)) (node (lf 565315) (lf 8560172030501967134728) (lf 565315) (lf 565315)) (lf 132507057823949) (lf 138546787147806)) (node (node (lf 117657878806662) (lf 918833285130879028) (lf 117657878806662) (lf 117657878806662)) (node (lf 61028331806791) (lf 9002758795676143108132) (lf 61028331806791) (lf 61028331806791)) (lf 17114783987) (lf 112156629106755)) (node (node (lf 11745468587) (lf 1144031961552699456) (lf 11745468587) (lf 11745468587)) (lf 1777753) (lf 3359007) (lf 810743593928343576)) (node (node (lf 134702322458773) (lf 9372026969911710318676) (lf 134702322458773) (lf 134702322458773)) (lf 1892581) (lf 3375457) (lf 1135001672419213342))) (node (node (node (lf 9740205143286557491204) (lf 954857685445673004) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1026932878448541828) (lf 9002983960264349253640) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438324271) (lf 1135002771931029550)) (node (node (lf 1548437) (lf 8855355988668131672116) (lf 1548437) (lf 1548437)) (node (lf 62128917192781) (lf 7969930278730879074340) (lf 62128917192781) (lf 62128917192781)) (lf 135256306680024) (lf 963886881576763476)) (node (node (lf 846771849111306380) (lf 139646433083464) (lf 846771849111306380) (lf 846771849111306380)) (lf 761931) (lf 3408183) (lf 98962489376792)) (node (node (lf 3825639449) (lf 82466593529878) (lf 3825639449) (lf 3825639449)) (lf 15906709733) (lf 3187075) (lf 1144013269854748702))) (node (node (node (lf 25840603750411) (lf 95662343979054) (lf 25840603750411) (lf 25840603750411)) (node (lf 48933703852103) (lf 738671705970737172) (lf 48933703852103) (lf 48933703852103)) (lf 132507192107241) (lf 10939383872)) (node (node (lf 810742502000967812) (lf 9298239976024551850036) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 64327403610133) (lf 1044936275599491120) (lf 64327403610133) (lf 64327403610133)) (lf 1139548161054703836) (lf 131954482479200)) (node (node (lf 131403384938639) (lf 8855392030659290234956) (lf 131403384938639) (lf 131403384938639)) (lf 6510321741) (lf 3211591) (lf 138546787188760)) (node (node (lf 1548459) (lf 7231799291609604079624) (lf 1548459) (lf 1548459)) (lf 15638257863) (lf 13086818328) (lf 112155421147166)))) (node (node (node (node (lf 1597587) (lf 1144031961552699422) (lf 1597587) (lf 1597587)) (node (lf 4362592303) (lf 891787497708060680) (lf 4362592303) (lf 4362592303)) (lf 1941613) (lf 5235040286)) (node (node (lf 14295408773) (lf 9298113871936450363438) (lf 14295408773) (lf 14295408773)) (node (lf 1679437) (lf 1044917583901753366) (lf 1679437) (lf 1679437)) (lf 16443662517) (lf 116561319460936)) (node (node (lf 7046750217) (lf 6443089984) (lf 7046750217) (lf 7046750217)) (node (lf 65426915254295) (lf 8560262136579375169606) (lf 65426915254295) (lf 65426915254295)) (lf 8389533761) (lf 116553869934616)) (node (node (lf 16308936883) (lf 138546787385422) (lf 16308936883) (lf 16308936883)) (lf 6375989279) (lf 3359063) (lf 131948912312344))) (node (node (node (lf 4765048839) (lf 94564442964012) (lf 4765048839) (lf 4765048839)) (node (lf 1614019) (lf 9076680864566774104072) (lf 1614019) (lf 1614019)) (lf 132507057627309) (lf 94568939323436)) (node (node (lf 48929945346069) (lf 98962489475124) (lf 48929945346069) (lf 48929945346069)) (node (lf 61028197523471) (lf 936838887815643172) (lf 61028197523471) (lf 61028197523471)) (lf 16577781975) (lf 1144026468625399884)) (node (node (lf 26941055131661) (lf 1135039055815114816) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348809) (lf 3490079) (lf 95662746484760)) (node (node (lf 9002857884217955877012) (lf 1144031961552781398) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1990887) (lf 3514795) (lf 963865983540641822))) (node (node (node (lf 1155211) (lf 9298122878036193493036) (lf 1155211) (lf 1155211)) (node (lf 47834058006599) (lf 6789140486433576091660) (lf 47834058006599) (lf 47834058006599)) (lf 140203907735783) (lf 107214463828020)) (node (node (lf 10551960965571011592206) (lf 98962489589812) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16107839692) (lf 9076734923155465437220) (lf 16107839692) (lf 16107839692)) (lf 134155989614776) (lf 1080980471888609364)) (node (node (lf 8707709974640019669132) (lf 1135024762163740744) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 679963) (lf 3391803) (lf 112155286831128)) (node (node (lf 4362543157) (lf 108856349163547) (lf 4362543157) (lf 4362543157)) (lf 16443613413) (lf 3473789) (lf 116553870213150))) (node (node (node (lf 95667109314694) (lf 963865983540789294) (lf 95667109314694) (lf 95667109314694)) (node (lf 48933166964745) (lf 936830091722620948) (lf 48933166964745) (lf 48933166964745)) (lf 132507124990184) (lf 116561319460928)) (node (node (lf 8412526040113556504708) (lf 5235081280) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 102762974726248130400632852) (lf 891820483057057840) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9335178535360133824700) (lf 139648916504672)) (node (node (lf 1071961176664260750) (lf 9298122895628379537484) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8389369933) (lf 3391821) (lf 112156629106712)) (node (node (lf 2056363) (lf 738665108900970504) (lf 2056363) (lf 2056363)) (lf 16040911015) (lf 117653516083224) (lf 1080976068271767582))))) (node (node (node (node (node (lf 1138821) (lf 6443089950) (lf 1138821) (lf 1138821)) (node (lf 4094074925) (lf 8560027915313891016712) (lf 4094074925) (lf 4094074925)) (lf 1908841) (lf 138546787147800)) (node (node (lf 1712269) (lf 954858784151896110) (lf 1712269) (lf 1712269)) (node (lf 57730333745221) (lf 7674728321559367811092) (lf 57730333745221) (lf 57730333745221)) (lf 16577896691) (lf 13087014976)) (node (node (lf 126455045701766) (lf 138546787188800) (lf 126455045701766) (lf 126455045701766)) (node (lf 119311307415701) (lf 7305793459875714990136) (lf 119311307415701) (lf 119311307415701)) (lf 1148555360443678910) (lf 1135039060579942512)) (node (node (lf 4362477615) (lf 9298239989218691383372) (lf 4362477615) (lf 4362477615)) (lf 1810637) (lf 3359055) (lf 6443089944))) (node (node (node (lf 10000343173) (lf 1144046255204073502) (lf 10000343173) (lf 10000343173)) (node (lf 1040447) (lf 7231952413996934955016) (lf 1040447) (lf 1040447)) (lf 139104396091627) (lf 117660831105054)) (node (node (lf 2080579607) (lf 1080959575597514798) (lf 2080579607) (lf 2080579607)) (node (lf 130305886822541) (lf 8781478923887937257494) (lf 130305886822541) (lf 130305886822541)) (lf 16443547829) (lf 139646433034307)) (node (node (lf 7046897701) (lf 116554675683392) (lf 7046897701) (lf 7046897701)) (lf 103367511432038939215052822) (lf 3449251) (lf 139646432690200)) (node (node (lf 64324987297813) (lf 8855401042256591503444) (lf 64324987297813) (lf 64324987297813)) (lf 6510321753) (lf 3277145) (lf 1144052852273938456))) (node (node (node (lf 11208351879) (lf 1135001672419442732) (lf 11208351879) (lf 11208351879)) (node (lf 46734412161093) (lf 8781541966586139164680) (lf 46734412161093) (lf 46734412161093)) (lf 9298240007368016167116) (lf 95668450885678)) (node (node (lf 10330428896601853558792) (lf 98961281581108) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1712209) (lf 1098968476816900132) (lf 1712209) (lf 1712209)) (lf 16577798361) (lf 13087014990)) (node (node (lf 90673421238059478307651620) (lf 1080976068271767624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933972287513) (lf 3506479) (lf 1135002771930857496)) (node (node (lf 7986421783) (lf 1144046255204073568) (lf 7986421783) (lf 7986421783)) (lf 1990851) (lf 3391851) (lf 98960341893150))) (node (node (node (lf 13758472325) (lf 9372080991117006307372) (lf 13758472325) (lf 13758472325)) (node (lf 126457193447558) (lf 6789077437138304417806) (lf 126457193447558) (lf 126457193447558)) (lf 1144046262788374758) (lf 1080971125033140276)) (node (node (lf 1368227) (lf 963869282746941492) (lf 1368227) (lf 1368227)) (node (lf 16309215443) (lf 1062940778772693030) (lf 16309215443) (lf 16309215443)) (lf 2089211) (lf 117660831187030)) (node (node (lf 26941189316623) (lf 1144052852273938504) (lf 26941189316623) (lf 26941189316623)) (lf 2056413) (lf 3440961) (lf 131948912050200)) (node (node (lf 499763) (lf 6124958618387998687240) (lf 499763) (lf 499763)) (lf 15369543845) (lf 4496539672) (lf 139646432968734)))) (node (node (node (node (lf 1204359) (lf 116554675683358) (lf 1204359) (lf 1204359)) (node (lf 1548469) (lf 7231871349203642138632) (lf 1548469) (lf 1548469)) (lf 16175145189) (lf 95662008287262)) (node (node (lf 12013707411) (lf 7822338317239982850094) (lf 12013707411) (lf 12013707411)) (node (lf 48933703852041) (lf 7674584207470803320854) (lf 48933703852041) (lf 48933703852041)) (lf 9224480056519836713138) (lf 138549404860480)) (node (node (lf 2617548809) (lf 963882476215304256) (lf 2617548809) (lf 2617548809)) (node (lf 9003002018649834406036) (lf 7969885260326791331908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523849841) (lf 1144052854756982908)) (node (node (lf 7583703085) (lf 1080980466318344270) (lf 7583703085) (lf 7583703085)) (lf 6510338127) (lf 3178833) (lf 116554675683352))) (node (node (node (lf 13221601413) (lf 7527082324569524437036) (lf 13221601413) (lf 13221601413)) (node (lf 17114325167) (lf 7305793433487435923464) (lf 17114325167) (lf 17114325167)) (lf 139104127639725) (lf 131948912074782)) (node (node (lf 10134634630) (lf 9372026949020989390894) (lf 10134634630) (lf 10134634630)) (node (lf 8707854109071898132620) (lf 6789149506826970382372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7986896983) (lf 963882476215304259)) (node (node (lf 7046832137) (lf 117654187327552) (lf 7046832137) (lf 7046832137)) (lf 9076770979996205891734) (lf 3408153) (lf 94564442800152)) (node (node (lf 93091568007182266614972436) (lf 1135023662652194900) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 942181) (lf 3473755) (lf 963864884028997662))) (node (node (node (lf 7305658333200028598407) (lf 94564443078700) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 125908377247941) (lf 8560262102494514708488) (lf 125908377247941) (lf 125908377247941)) (lf 1957999) (lf 95663954616366)) (node (node (lf 10330573028832560971784) (lf 7822338320538517733428) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 53331750412361) (lf 8707691955289546227748) (lf 53331750412361) (lf 53331750412361)) (lf 16443580601) (lf 138551552344142)) (node (node (lf 90673421238059478307602444) (lf 6443089992) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14564376788) (lf 3506485) (lf 98961281417240)) (node (node (lf 1515577) (lf 1130512367248523272) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 3211639) (lf 98962489376798))) (node (node (node (lf 11610988677) (lf 8855247898978539700270) (lf 11610988677) (lf 11610988677)) (node (lf 48933166964805) (lf 747675606690611214) (lf 48933166964805) (lf 48933166964805)) (lf 7584210993) (lf 112161125400640)) (node (node (lf 3557138469) (lf 1080962874132398132) (lf 3557138469) (lf 3557138469)) (node (lf 48933972369429) (lf 7305793449980110340134) (lf 48933972369429) (lf 48933972369429)) (lf 8389566573) (lf 1135024766928781398)) (node (node (lf 91277957943850287122169894) (lf 1135019264605536332) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1126021967398977738) (lf 3547567) (lf 5235081240)) (node (node (lf 94905178124558540946620442) (lf 666607514862911496) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 7986864231) (lf 10939269144) (lf 6443040798)))) (node (node (node (node (lf 1335435) (lf 117654187327518) (lf 1335435) (lf 1335435)) (node (lf 2072765) (lf 9002758780282980319240) (lf 2072765) (lf 2072765)) (lf 16040960235) (lf 13086752798)) (node (node (lf 46732801155093) (lf 95663954706478) (lf 46732801155093) (lf 46732801155093)) (node (lf 15772262603) (lf 891795194289455126) (lf 15772262603) (lf 15772262603)) (lf 13724904574675183108148) (lf 139646432993344)) (node (node (lf 7046832167) (lf 1144026463994478656) (lf 7046832167) (lf 7046832167)) (node (lf 1761367) (lf 8707800059272789360708) (lf 1761367) (lf 1761367)) (lf 8523751489) (lf 4832083992)) (node (node (lf 434227) (lf 1080981565829988430) (lf 434227) (lf 434227)) (lf 8523604055) (lf 3473749) (lf 1080981565829988376))) (node (node (node (lf 1105927) (lf 94563235004460) (lf 1105927) (lf 1105927)) (node (lf 581699) (lf 8707745983091911983112) (lf 581699) (lf 581699)) (lf 132507057823917) (lf 138551552344094)) (node (node (lf 14362534022) (lf 98961281515572) (lf 14362534022) (lf 14362534022)) (node (lf 44535523106831) (lf 828752495148138532) (lf 44535523106831) (lf 44535523106831)) (lf 16577880279) (lf 112163273048140)) (node (node (lf 11745452171) (lf 131948912312384) (lf 11745452171) (lf 11745452171)) (lf 53332287348821) (lf 3408159) (lf 95661806960664)) (node (node (lf 9002857885867424759972) (lf 9372081013107238862932) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1876163) (lf 3408225) (lf 1144008871808172062))) (node (node (node (lf 9195012228) (lf 9298113870836938735660) (lf 9195012228) (lf 9195012228)) (node (lf 1026937276495052932) (lf 9076770936559321677832) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438094895) (lf 1135014320159031342)) (node (node (lf 1810573) (lf 9298077846437966217268) (lf 1810573) (lf 1810573)) (node (lf 62128917192777) (lf 8560226089090658467876) (lf 62128917192777) (lf 62128917192777)) (lf 135256306679992) (lf 116554675683395)) (node (node (lf 1062952877763674276) (lf 963886874261880904) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 778323) (lf 3424567) (lf 1080962874132037656)) (node (node (lf 532537) (lf 936831191234076694) (lf 532537) (lf 532537)) (lf 16443580645) (lf 3219847) (lf 4832362526))) (node (node (node (lf 43433863667727) (lf 918829986595995694) (lf 43433863667727) (lf 43433863667727)) (node (lf 57729796874311) (lf 7674584206371291693076) (lf 57729796874311) (lf 57729796874311)) (lf 132507192107217) (lf 5235040320)) (node (node (lf 1026919682631049378) (lf 9372026952319524274228) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 64327135043605) (lf 1062950674377408560) (lf 64327135043605) (lf 64327135043605)) (lf 1139548161054703804) (lf 138549404860512)) (node (node (lf 855780147877691534) (lf 9298113888429124780108) (lf 855780147877691534) (lf 855780147877691534)) (lf 8389402717) (lf 3260743) (lf 139646433034264)) (node (node (lf 1564851) (lf 7305586267904576503816) (lf 1564851) (lf 1564851)) (lf 15638257831) (lf 112163272884248) (lf 954875276826345502)))) (node (node (node (node (lf 7158066364012550996100) (lf 131948912312350) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362592287) (lf 936823494652854280) (lf 4362592287) (lf 4362592287)) (lf 68727060930637) (lf 13086867486)) (node (node (lf 14295670933) (lf 9371900848231422787630) (lf 14295670933) (lf 14295670933)) (node (lf 100344827939109294114947140) (lf 1062931982679670806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16980549861) (lf 117660831105096)) (node (node (lf 3825606693) (lf 131948912164928) (lf 3825606693) (lf 3825606693)) (node (lf 65426781003799) (lf 8707836089169320017990) (lf 65426781003799) (lf 65426781003799)) (lf 8389402689) (lf 117653515780120)) (node (node (lf 1089970077883973778) (lf 139646433230926) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 8523603999) (lf 3408215) (lf 138546787385368))) (node (node (node (lf 10134560903) (lf 1080958476085624876) (lf 10134560903) (lf 10134560903)) (node (lf 1630403) (lf 7674737322161552801800) (lf 1630403) (lf 1630403)) (lf 139104127590605) (lf 94568939520044)) (node (node (lf 48929945346057) (lf 1080962874132135988) (lf 48929945346057) (lf 48929945346057)) (node (lf 100949364644900102929465414) (lf 972867685371478052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140204310421719) (lf 117653516173379)) (node (node (lf 26941055082509) (lf 1144046255204073536) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348761) (lf 3522847) (lf 954858784151683096)) (node (node (lf 9002857885867424645268) (lf 9298239994716249522262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 1892547) (lf 3539297) (lf 95663954444318))) (node (node (node (lf 11610988683) (lf 1080958476085887020) (lf 11610988683) (lf 11610988683)) (node (lf 98531217785703672605851654) (lf 828739301008605196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192058031) (lf 918841538447507508)) (node (node (lf 10551960982613777399830) (lf 1080962874132250676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1728595) (lf 828753594659766310) (lf 1728595) (lf 1728595)) (lf 1024123) (lf 1135023662652096579)) (node (node (lf 1062952877763625100) (lf 138546787385416) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 104576584825608356753915930) (lf 3506491) (lf 5235015704)) (node (node (lf 35737953542169) (lf 891820486613844036) (lf 35737953542169) (lf 35737953542169)) (lf 15906676933) (lf 3383707) (lf 117653516058654))) (node (node (node (lf 1171597) (lf 95663954591790) (lf 1171597) (lf 1171597)) (node (lf 57729259986953) (lf 1062930883168043028) (lf 57729259986953) (lf 57729259986953)) (lf 132507124990160) (lf 117653516083264)) (node (node (lf 1368103) (lf 116553870278720) (lf 1368103) (lf 1368103)) (node (lf 102762974708232082422267924) (lf 972885277557686320) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2089087) (lf 139646433230915)) (node (node (lf 1071961176664227982) (lf 9371909871923351961676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 14832804045) (lf 3440973) (lf 1080976068271767576)) (node (node (lf 1126004373065187498) (lf 6789140484234552836104) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 16577781959) (lf 117660831105048) (lf 1135019264605519902))))) (node (node (node (node (node (lf 1204357) (lf 131948912164894) (lf 1204357) (lf 1204357)) (node (lf 8389107765) (lf 9002749773083725561864) (lf 8389107765) (lf 8389107765)) (lf 7584161865) (lf 138551552344088)) (node (node (lf 1712265) (lf 95663954657326) (lf 1712265) (lf 1712265)) (node (lf 48933166948361) (lf 7969930269934786052116) (lf 48933166948361) (lf 48933166948361)) (lf 16443662547) (lf 131952334995520)) (node (node (lf 1035923583015338118) (lf 139646433034304) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134704470204565) (lf 8560172056890246201400) (lf 134704470204565) (lf 134704470204565)) (lf 1148555360443547838) (lf 1144046255204073539)) (node (node (lf 7583703087) (lf 9372026965513663807564) (lf 7583703087) (lf 7583703087)) (lf 2072797) (lf 3408207) (lf 131948912164888))) (node (node (node (lf 11074084997) (lf 1144052852273938462) (lf 11074084997) (lf 11074084997)) (node (lf 4228243487) (lf 7305739390291907379208) (lf 4228243487) (lf 4228243487)) (lf 132507057873101) (lf 10939531294)) (node (node (lf 47830836387863) (lf 1135002771931267118) (lf 47830836387863) (lf 47830836387863)) (node (lf 8707854109071898132676) (lf 7969885235038023893014) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16443416757) (lf 112163272900684)) (node (node (lf 7046733833) (lf 1080980466318344256) (lf 7046733833) (lf 7046733833)) (lf 119311441649815) (lf 3482023) (lf 94562295316504)) (node (node (lf 93089501971846011145191444) (lf 9298122900026426048596) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 6510288977) (lf 3359067) (lf 783720896249823262))) (node (node (node (lf 11208417415) (lf 7822338316140471222316) (lf 11208417415) (lf 11208417415)) (node (lf 55531042086981) (lf 9002902895471056437256) (lf 55531042086981) (lf 55531042086981)) (lf 9298240007368016167084) (lf 95662008434734)) (node (node (lf 10330573011789929414664) (lf 98962489540660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 44535523156041) (lf 1107975676205858852) (lf 44535523156041) (lf 44535523156041)) (lf 16577798329) (lf 131954482479182)) (node (node (lf 90673421184014633310388236) (lf 1135019264605519944) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (lf 53332287234073) (lf 3375413) (lf 1144009971319816216)) (node (node (lf 7986274327) (lf 1144052852273938528) (lf 7986274327) (lf 7986274327)) (lf 1990819) (lf 3285391) (lf 918833285130780702))) (node (node (node (lf 1417357) (lf 810743594733699118) (lf 1417357) (lf 1417357)) (node (lf 1035945575395639430) (lf 7305586271203111387150) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1080995317913796782) (lf 1135006073083625524)) (node (node (lf 1400995) (lf 8855401024664405458996) (lf 1400995) (lf 1400995)) (node (lf 14430134419) (lf 1098969576328527910) (lf 14430134419) (lf 14430134419)) (lf 2056435) (lf 1080981565829988419)) (node (node (lf 61026184060967) (lf 954875276826361932) (lf 61026184060967) (lf 61026184060967)) (lf 1827027) (lf 3473729) (lf 138546787123224)) (node (node (lf 499755) (lf 639585917098639368) (lf 499755) (lf 499755)) (lf 9003074085041038983332) (lf 13086474264) (lf 112155286896670)))) (node (node (node (node (lf 1335431) (lf 1080980466318344222) (lf 1335431) (lf 1335431)) (node (lf 16980091061) (lf 7305658325498614562824) (lf 16980091061) (lf 16980091061)) (lf 131957033582820) (lf 107214463729694)) (node (node (lf 14161191059) (lf 918829987938271278) (lf 14161191059) (lf 14161191059)) (node (lf 57730333745161) (lf 747680004737122326) (lf 57730333745161) (lf 57730333745161)) (lf 2007157) (lf 138546787147840)) (node (node (lf 7046750245) (lf 112156629106752) (lf 7046750245) (lf 7046750245)) (node (lf 9002984002601856041108) (lf 8560181070686570725444) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523849825) (lf 1144052852273938499)) (node (node (lf 62126769446957) (lf 1135023662652096590) (lf 62126769446957) (lf 62126769446957)) (lf 8523620447) (lf 3375445) (lf 1135023662652096536))) (node (node (node (lf 11074183301) (lf 810742497369554988) (lf 11074183301) (lf 11074183301)) (node (lf 4362543153) (lf 7674728314962298044424) (lf 4362543153) (lf 4362543153)) (lf 130307900154029) (lf 131954482479134)) (node (node (lf 117657878806662) (lf 9372080992216517935150) (lf 117657878806662) (lf 117657878806662)) (node (lf 8707854109071898083468) (lf 7674593222366639472676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8523800663) (lf 963882483530252364)) (node (node (lf 7046897673) (lf 1080981565829988416) (lf 7046897673) (lf 7046897673)) (lf 9076798002144061472918) (lf 3424537) (lf 1080958476085461016)) (node (node (lf 93091568025198314593222676) (lf 1144030862041153620) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (lf 942183) (lf 3539291) (lf 94564442800158))) (node (node (node (lf 1122313) (lf 1135001672419491884) (lf 1122313) (lf 1122313)) (node (lf 1026937276964839618) (lf 8707836055084459556872) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826572574799) (lf 107214061436974)) (node (node (lf 253979) (lf 7896125296833490157620) (lf 253979) (lf 253979)) (node (lf 62128917192783) (lf 7674728330355460833316) (lf 62128917192783) (lf 62128917192783)) (lf 16443449529) (lf 139651063988302)) (node (node (lf 130304812884133) (lf 131948912164936) (lf 130304812884133) (lf 130304812884133)) (lf 778333) (lf 3522869) (lf 954862082686615576)) (node (node (lf 4362543157) (lf 1130522262853320712) (lf 4362543157) (lf 4362543157)) (lf 7852564549) (lf 3309943) (lf 1080962874132037662))) (node (node (node (lf 13758472325) (lf 9297969756748374245422) (lf 13758472325) (lf 13758472325)) (node (lf 57729259987013) (lf 8560036925811680657422) (lf 57729259987013) (lf 57729259987013)) (lf 7584161841) (lf 112163272884288)) (node (node (lf 99517413499013) (lf 1135006070466150452) (lf 99517413499013) (lf 99517413499013)) (node (lf 64327135158293) (lf 7969876236634862157862) (lf 64327135158293) (lf 64327135158293)) (lf 8389566557) (lf 131952334995552)) (node (node (lf 91277957943850287122169870) (lf 1144026463994495052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 1810525) (lf 3195205) (lf 117653516124184)) (node (node (lf 1564861) (lf 675614714117668872) (lf 1564861) (lf 1564861)) (lf 7986798663) (lf 4496818200) (lf 138546787188766)))) (node (node (node (node (lf 1597579) (lf 1080981565829988382) (lf 1597579) (lf 1597579)) (node (lf 1564735) (lf 828737101985349640) (lf 1564735) (lf 1564735)) (lf 15906726059) (lf 112155286855710)) (node (node (lf 12147925139) (lf 954858784957300782) (lf 12147925139) (lf 12147925139)) (node (lf 13758980235) (lf 936831191234248726) (lf 13758980235) (lf 13758980235)) (lf 16980549875) (lf 139651063988288)) (node (node (lf 3825524745) (lf 116553870327872) (lf 3825524745) (lf 3825524745)) (node (lf 65426915254343) (lf 8560262135479863541828) (lf 65426915254343) (lf 65426915254343)) (lf 8523620417) (lf 112155286552600)) (node (node (lf 7717953587) (lf 1135024762163740750) (lf 7717953587) (lf 7717953587)) (lf 6376054815) (lf 3490133) (lf 1135024762163740696))) (node (node (node (lf 1543577607) (lf 954857684640202796) (lf 1543577607) (lf 1543577607)) (node (lf 614467) (lf 8781532959386884407304) (lf 614467) (lf 614467)) (lf 139104396091597) (lf 783720904101576748)) (node (node (lf 117657878806662) (lf 954862082686713908) (lf 117657878806662) (lf 117657878806662)) (node (lf 43435743043599) (lf 882795691481890852) (lf 43435743043599) (lf 43435743043599)) (lf 17114783975) (lf 1135019269370642508)) (node (node (lf 15772016811) (lf 138546787385408) (lf 15772016811) (lf 15772016811)) (lf 48934106603593) (lf 3440927) (lf 95662343831576)) (node (node (lf 9002857885867424759956) (lf 1080981565830070358) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1876131) (lf 3440993) (lf 95661806960670))) (node (node (node (lf 909820592747806859) (lf 963864884700430380) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 8412670172895966150788) (lf 8707908112678497615880) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203907735787) (lf 98966985769012)) (node (node (lf 120958896734348) (lf 9371864822732938641460) (lf 120958896734348) (lf 120958896734348)) (node (lf 12396716473473078771784) (lf 8781587017975575740452) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 135256306548920) (lf 116561319559252)) (node (node (lf 1062944631225090188) (lf 1144030862041055304) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1007711) (lf 3522871) (lf 1135006070465789976)) (node (node (lf 4362543129) (lf 936831194120192022) (lf 4362543129) (lf 4362543129)) (lf 15638241477) (lf 3391869) (lf 112155286831134))) (node (node (node (lf 11745222795) (lf 95662746632238) (lf 11745222795) (lf 11745222795)) (node (lf 44535120453641) (lf 747678905225494548) (lf 44535120453641) (lf 44535120453641)) (lf 132507192074449) (lf 13086867520)) (node (node (lf 1026915284114751620) (lf 9372080995515052818484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102762974726248130400632900) (lf 1098979471933243440) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1139548161054572732) (lf 138546787385411)) (node (node (lf 1071961176664260774) (lf 9371900864724097204300) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 6241820749) (lf 3293511) (lf 112155421147160)) (node (node (lf 1564843) (lf 7969669054559328321544) (lf 1564843) (lf 1564843)) (lf 16577847527) (lf 13086867480) (lf 963882476215304222)))) (node (node (node (node (lf 1089541) (lf 138546787385374) (lf 1089541) (lf 1089541)) (node (lf 8523358271) (lf 972852292208689160) (lf 8523358271) (lf 8523358271)) (lf 68727060930605) (lf 116553870237726)) (node (node (lf 954862087049461892) (lf 963865984212058158) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 100344237589254090412032012) (lf 1071939182068629526) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980549845) (lf 6443040835)) (node (node (lf 3288637449) (lf 138546787237952) (lf 3288637449) (lf 3288637449)) (node (lf 65426780905495) (lf 8707908146763358076998) (lf 65426780905495) (lf 65426780905495)) (lf 7584096321) (lf 6442696728)) (node (node (lf 1482805) (lf 1135039055815114830) (lf 1482805) (lf 1482805)) (lf 17114587351) (lf 3424599) (lf 139646433230872))) (node (node (node (lf 11208302727) (lf 1135001672419377196) (lf 11208302727) (lf 11208302727)) (node (lf 1663171) (lf 7969885227341442498568) (lf 1663171) (lf 1663171)) (lf 139104127590573) (lf 94564442988588)) (node (node (lf 31337759285257) (lf 1135006070465888308) (lf 31337759285257) (lf 31337759285257)) (node (lf 100948774286038799349235726) (lf 1044925280483147812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 140204310323415) (lf 117660831105102)) (node (node (lf 59926672416805) (lf 1144052852273938496) (lf 59926672416805) (lf 59926672416805)) (lf 48934106505241) (lf 3391789) (lf 963865983540641816)) (node (node (lf 7986421811) (lf 9372026971011221946454) (lf 7986421811) (lf 7986421811)) (lf 1892515) (lf 3195235) (lf 1080959575597105182))) (node (node (node (lf 13758472331) (lf 1135001672419639340) (lf 13758472331) (lf 13758472331)) (node (lf 98531217821732469624815622) (lf 8707691942095406694412) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 140203907735727) (lf 98966986031156)) (node (node (lf 10551960982613777399822) (lf 1135006070466002996) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 5839167571) (lf 936839987327270950) (lf 5839167571) (lf 5839167571)) (lf 1040507) (lf 1144030862041055299)) (node (node (lf 1433647) (lf 139646433230920) (lf 1433647) (lf 1433647)) (lf 1827037) (lf 3522875) (lf 116553870213144)) (node (node (lf 3825639449) (lf 1130512371275055172) (lf 3825639449) (lf 3825639449)) (lf 15906676901) (lf 3473791) (lf 6442975262))) (node (node (node (lf 1171593) (lf 1080959575597252654) (lf 1171593) (lf 1171593)) (node (lf 48933703852101) (lf 7305739396888977145876) (lf 48933703852101) (lf 48933703852101)) (lf 132507124957392) (lf 117660831105088)) (node (node (lf 385063) (lf 117653516124224) (lf 385063) (lf 385063)) (node (lf 102762974726246480931749908) (lf 972886377069330480) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8523800687) (lf 139651063988320)) (node (node (lf 3288719405) (lf 1080976068271931468) (lf 3288719405) (lf 3288719405)) (lf 16980353237) (lf 3457357) (lf 1135019264605519896)) (node (node (lf 4362575925) (lf 7231862342004387381256) (lf 4362575925) (lf 4362575925)) (lf 16577781927) (lf 6442999832) (lf 1144026463994478622))))))
set_option maxRecDepth 524288 in
private def p17932 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x72283c507157e04445584507823204ac555450387f6041a045c047011514061648b6881b3033c06c40df819e037a278c4dd09e1038606780e081bb033c06e40db819e036a27dc4df0a0113e62b6855689ef15b429e44f58b7616e2279c5bb0b2d13a62dd858089cf16ec29840018b620002258c5c90afd12562e8854a8827176420943cb8bb20f2a1d7c5d9075d12362ec857a879f17741e744198bba1542209c5c508250ec62e083b086bb16bc1ae44098b560d72200c5ad06b90f3e2d3835c879716a41ae41ed8aba07b21d7c55b03d900062918000875b0fe40de43ab81c62dba171c4e705c50d2627184f8865f0e6c5b2431f89ce123218cc4e50a050c5e2728506820703940814299847e0a6207dc0e301f503e607180f881eb038c07a40f781c603da080c0e50201094611d825084af08ec12b431389d21062182c4e309ed0bce27184f484cb138c279419d81d20672079c0e301e5094e27184fa849f08ec129415d8476093a082c04704c901fe02383ee809708ec5a9401f803e2b44082803900fd007e025801e80ff01fc535415782ae07cc0ae404b8802012c0208b4e84d30fe45a741d1882a1112082c105003f2abc0e8801e84bf00a42df41d1822a2aea082c01f15a20fac025803f04ca2b6c0e88ad304f20c5c19785770b62170c2e7804b007e099456d80e5003e04141fd8ad708d613fc20483ad09610746025803f15a2007c12f826f03a1097e1348ad1009600fc1328adb01ca007c1f5823504be2a342e685770b62170c08283fb05e62b5a12fc04b007e039400f83eb046a04141fd8ad701620c5412f85770b62170c179c4cf15b20f2c235840885d30e7c28542699576007c0958ac880ff01fc025426781ca0ffc081426581ca2d0a12ac5b5049717642c8404b9576280c096801e80770f3c2c84035809609a200fcabb006a2b5400f83f3047a044c01d8a02817b012405e403595aa007c1f9823d006a2aba061c37d061900ee0208264806b012c132401f95aa030c00f8a03007a00fc5468aaf006a00ec56440358186007c01a8a02803f030c001801115a2007c56a827b04e22b4c56784d1098a132c1eb803704aa2b2456d8ad914ea06e41a580bf0346045c3a88aaf063e011c54640c395a2007c56a80c309a22b4c13d826d14060746567802900a9030e5648abb15aa0444189403787ae0c142e940218bba15640f6401f95aa007c010804b00922abc546803b0082012c5018aaf022e2b22010c01f15aa008401b803d007e2a34557803b898e071c56d403795aa007c50182f3140600845688047151a00dc56984c7065a1dba01bc4d100432b240108035807e099a010cac9140600ec5648a03006e00d40088047151a2b445698a030186008201bcac9006e011c01dc117155d00de5648a8d098a00ea010c021006e2b64260803b838a2b6a01bc319046a0ba41a485a30b4a17542e385cb0aea097c1d583af03a21252010c3d707aa2b3c0108ad8803f2b54193803714062b545688b7b09a2131c2668ad315b62b641f78aaf00760cbc2b985d50ade015400f802904962b3a189c3ef155d0c3e187836106252dee56483ef04cf099c5574025804a01525bcc23b04a914ae1b583690651099e0888aba817b0fcc133405389660f2201bcad507de0bca010c0bd006e0084125852b00a50bce557811315750ba617482f296ef10542244b7588e60fc423345d38476174a179c2f105e62b3c2e98a748a5714ac2b743ef87ea2d621e7c5d90b6a0ea2197c23507de0c5c12f424b84660f3c178824a865b0cb41b3832e968b012c5a24b6b85c20caa181c3e106062daa595c23b16551dbe05e83190edd17361f7831f04bd16fe01e805484c3001c00180ac837b08f413041b9837a07c40dc40b5876212c42df85d50b9902c605a800d01612dce071802b01e52dc6098816e96df0f9407d455f83da15b42af45558ba21552171c2e309192db62ea85ca84bb08d412e458d81ca0fec1e4452b8baa14aa2b8c5710b19164e2e8859296d708ec01482548ba700c412a45718ba615c25b4c29306e60a7a5b3c0cf0446029406e4b65819e089c03a80de96c70c8c5b0c5250a6d2d7e5af8939126a143449b4b5f96be271428889c296bf145428d89c696bb1e6c3ce851b0ec513e61c184f896b71394259850706ce1232297c5d10a5d142e116850a96b303940824267847a099a156c37d0559022e04580b28a1713942854b5785c20db25aac13302a52d4e1f2803304a50c9e1f98b4e84cf0c9c1334b51811a07f20d9c02f0366027a131c23d04c52d3e11e8264968b08f45a2459f87220e6c42645338b3e14ca5a6c2bf1697149c29c4b49873e14262728508968f14643f14b45880209925a1c3ff0209041e07281069683022c056459f8bba16ca04cc09b013200722c2c13302f509a611e840104d1153e2ee85848a5314a42a7459b89c613e22c4c5dd0b35149e29385888a7f176429f45258a4a167a282c4e50a09111e20a8446967f04cc0bb4b3d81ce03a40fe4b3b8266056259cc1ab0ac615262ec8548966f08fc120836c966b06540d54b3385be0c8a598c23d07f201241324b2f8266082c0fe4b2d81260322595c3e104a915ae294856a8a8717242a145418bba1502594c2e10619175e2ec85d6964f1584592c5dd0a6514ee2dd853a9647033c1c8821d01b9) (ReplayFast.packedGroup 6 0x12e45f74bf583a6072a5f9c093034d2fc623a815697a7144440f4395872a2f4a537c21314dd1bee37d86f495af0dfc56b4bef86962daa5f6c0a7019110f61c1843d0a631274132442b87060d24182842b087a14c25f5c49f04c92fa6476851511e12f9e10e823097cb12641714b7584462dd22a5c0330a9516be0558397039616bc06e4be3892a14da251c4a3079115660ac8155005615625f0c24104760c225bbc46116ed2f065e082f297bf0e7411580dc96a708ac5a9444f8dfe1bcc22786c497bb07540ec876297b708641184bd9867e24b25ebc0a9014a20525eac04702f11bee34085110df5297634285110dfd050e57a8ab5028629725e9c4af09f52f461be8b288b8f083c2e34b5786fa2d5a5e7c5110f3d2f3629b852f01911ac635886b500392f2e59b83850d692f16253838117892e662478b989793217c2888860978f04c45dc4bb5872e0ce45da4bc5813a2ca25e1c53b03d92f060da83df01ed2efe29b852f01892ef61a2824505ee0d6414e4bbb87be111a594c34b16512ee622885dc824b049457149f9941627e40928a12976f116c282442788ae109a5b1c2df0b530e5c5b1412d825a2afc2d48a20825b04b408d8127155504b64fd810f141104a6094812d02262baa5d9cbb30a6d06de17284b5093606da5dac2df16c52ece29780ca976302944f8403d807a02b25d7c1f902a52dbe1c08b6e975b03fc0ec8a0a975716b413385049753092c2964b33886a2cca5d3c1e10c012e9605281ca96f30e045bc4ba3873a2d9a5d0c20f170515b621c8a70884f109c2b64b9f89422a325cec43b02ad2e6e21c85ca973303ac0da4b83886e0d2259fc0ff114d0ffe099822d08be29b402283ff167d2cbe0388b82833306645974b9787362d9a5cac21b043a1ef25c9c561164a0cbc4cc4b9183f207cc2914b8f8f2602ac38f41b783360c7a07bc1b5036e00bc07b4b8b8c7a19041e4456989ce15a2377c6ef0de60f225c2cb8517160f225c6c19b09362d6a5c5c51b0ddd0ba625c82e89713066400e4b87894a13525c2c51b0de5177619782270bb92e0e1c280d69703117c23f404582ee01140bd4523967a148c0fe4045808a2d625bfc0ab01b1056e0ad81ba96fb2c9c1184b7b805a095a5bcc09d01ad2dde23183c88b1708442c54b6589ee2d925bac0ab072e03725b7c20b013a01c406b415b83f2056a599c20b01e204cc0aa445988b211741e4457f844615fa0a8c38102a106a610281a880df0f84037430d87020c322e4c38b1665138616485c881b70e5c06d441389c2104a538c20f14e115ce1f985728b9b08242e641b187b203e2046c1b101190c1e1f083068a0700cc2814a8d870e2a321d5c033075505460a883df01f2026e04d80d680df05741c2806e861b0274253830c964702945914b6396c603725b4c397014e0372599c33516652d96149837706b929c625082f294df110c1a44a6d845a117c28249eb87360c5c18c8217089a160406f4053896e014a244c3db0b1902360468488860f00c418349e593ca27ac096811b14d927ae538811314dd27964f289e7022a27aa534ca6914da04344f3415180560f7c0a880f696a70e7406f425d84ea09725a6c4cf06092d0e25c832896570fec5ac4adb882a2dd256cc4970609163620a858c81df03bc0a94ad7893e0c1256ac47907a6103a569c3b90895036e05380da95a302740f14433884e10cc1e44acf842a0e1c546859b092e0532187c4a7061d2b2609a817a8b930dcc2e4414d886210941e4406f87c202cc5bc806f01ad051e0a681e7028d2aee1c783910fc92abe1c0849f151b08541824a7585be0ce417d45cb870e172a0a4c20103020522535c22d02fb12e41cf831682f305f40fb8178829304c40a442a7886e0a9a501c45f0edf08b428445df896214e2245c045020105be098807502dd0676245819c8bbb17440b745d9808e04022eac3df01e9174e1d785530391174629d85448b9f03fc0b543e387c60f7c129435b8356151c2a6802109e60d6c17d45cd88460dec27845cb842a166a0d4c1eb027206a22e4c2930541171e25083048b8b0f6c5bb435586aa0bea2e1c43508520f2202ec06300b91706099822d02f5017602e801c8b7f090c15445bb855216e61ee8b788a5314a42cc45b185260a722d7c5550a6d16b61fd81028b57117c1168177008a05ea2d4c10d15c5169e2cc8529035d03861cd807501c116960a985a387be03e2160c2930581165e21c859a8b2310ec2c5c06b02b116065a582c087fb0ff40de431d80ea0e6c26f84550582161c2c58527079613dc2ef80e1063a13ea2bfc39b0156096c5a680e08af70bbc27845778b260bda0cec08d033915d623b840e8803149c2004173808a05ca2b7c04906550f961f2856e8ae70f5c2074489891206722b8c02d04a115be0198b78816700c4059432780920c9a2b6c295062515761fa81028ab7164c204455987c603e22abc20b167500fe01f81008aa3129c171425d856a09722a5c3e501f114f60fb81588a070f9407b42af804e03ca020c041064d0aae1558363055d05ce0b985028a63125c1e44523826e0f22183c30704ad0c6e55e831b158d141e0e38ac688e300a41eb824e87d700a4020805485af141c5658aad022a2ad2059c3071655001e2df8007007a02ca12ec3eb08e209742b882d68a170f74127405b80b6)) (q (ReplayFast.packedGroup 6 0x8f405b83bd066e09fc0088b5907de09c40898af087df08ec0898aee866f09fc05b823d04762bf41388afe85b70b6c34585170e110b6e28f8a4c85070294054862484ff02dc143827b047608f4136801115f6044c1f78aec84db284c13d828f050e2c3a05bc0b705b609fc136840f08f2172a136c0b7047a08ec16d827f076a002c19b8479050629c407c84cd13fe30d4227826d023a2862227c11d14350cde11e823b147a0a16136827914650a0e05b8283066e0b6c13f83bd076a08f4008800b0476090423c8a7104ca03e41af89ff0652131c5ac8c350216283a141c49f15a502de11e8283050a1bfc52586e5016e0bc451f40b78dca08f400d8011047618ac05b80ab13ea09b44f9428585061be411d82db04fe113c142826d04f228cc23c8477146a28dc27684ff1472130451d444f85061be416d827f081e11e423b8a5314a2130427f8a54850b08f411d8a2d050a290423c84771486291427684ff148e13045244283850608f4287851d0d2e292c33f833b147e096c33b42838d22145c38882830676278a141c2db04fe0ef4008840f08ee287c0c28b590caa02040bc427f84fe0a0a207c23d04762b2a178c25b0d890b6e16d823b047a0ed41de840e85b70bc4518823b047a272c1e083bd047e090413682db0a1a127c1c1833706da0e7c36984650682113c522450d847a0bc4518826d050a290426086c70a1a0d1c30185130a321c444f1ca4b0dd914361e083bd076a08f41e282410dde1b9437c83290a1a0e7c37f46c7867e0cec30042db85b609fa178ca3107820ef41da823d078a0bc418a86c704da0cec19b86ef13c62b4c35a84450df210745214ad3847609045974a4d8a261a5a363c23d05e228fc12d86c5047a0bc451f825b151a1b1c28c86cc85e308ec11e83bd076a0bc4207cad3081e2932369c6db0dae144c37042f194620f041da823d0476090413682f1066e278c184837f088a2c4c52142f1876a08f4518826d148e0f0411d824105e2278c184835f06fe2f842228a4309da1c1437c85130e210bc651882f10db61b5c28f867a866f1b4c37283370dad2c4e35786e9083a1bb2518c23b076a0ef4518823d145a09e42078a3294970e7c5f04a3d945a273e1428a40850708f411d8283146228fc1358a4a850708f411d89cf04ee0a0c58649cf847a08ec5898271163109fe4e7823d047609fa517c01b0022002c00b82c7059a1ac213fc27f145a09cc517427f84fe09b451e49cf850e273a5f0c23d04822d0a4f1c37d17c12786258829c93bf123c18849cf847a08ec146827b1615273620a841702f50ee61d983b9089125ae093830701ad250616982cf12811b0616882d5059a25aa325c6c10c4e01d4325457587e215d24e5c9cb139e278c13889e0939727344e5827b13bd27361368287139930f610e81ff032a08c40b48560978f01d45e34c3b814a2d9c0e98bcc9873062c1184c378a2e23d261aca2504da289a507ca0f04da2832500c0ed03be2ad24ffc9ff04da2802529ca4f09da294a01dc371071600ec53a4c33845a1412618c0ed003d30be1f981bc977301d42c0425d80ea2ee207ac0f301ea000c1d98b58807300e412e443f842610fa5bfc22316fd0c76115831c985b30b447e83430eb130b61a383410ebd2b7e61385b292ab0d1c1a189548d3b1b4c34e83350d351b4e19d83410da5287650e810d15bd2dee1c783910716206a584c21d16d10a96016824e824f0a9409343e7944a09bc5134251960e09c458440f1894a03c2019c03304a103c607883e696f3284c565ca3115962932558cab106212c6e25383109423042408f8a1082ab038c0aa4b17841a2de22a8c19b0aa104460888c2c9427284c58b827116350556073815495a7284c5188acb84de28fa509c27d05122c324d3c37306e2242a1ecc37306e222321eac3e5055506d61ea83d90369056e1ba8371125104ae095875f067a248a095c343066a1d82094c1290f1e0cf44d3412986860cd43cb4115868624aa019c03302b504460948111022a04ac50541118252284c0888a289563012c0dc4a0587662b4a4fccb75126104be1ee815c824f0f745bd41238a66037208dc123025e046c087812713f104be091812f023227e208dc9fd02362ab2091ca051562042c09189f895632bac0868a28940b2b2c55881171409056e105802d0062056a616cc2d15ba2b8c0978a08985b30b45108119142d30b608d811715e530ae1ba83730ff930a61ba83731225309e5928b6697132cf45c481fc984b0dd41b9837112e905a611380cf02d1128e24c84a297d70dfc5f54c23843e08744104c2196ea239260fc22716d12dce0bf8b728b8b2a342e285ca983b0f6c2244c1b8a7e05125b9c13102d9140e28185d516e60aaa60cc0a7179a2da20b4cb250832008406c81690391305e0ca8bfe982b03b445d4c1387a60f6c26a4bd787a6111a5c7cbd7171d30460e788ee981f0e04185443f887e12741794c0d832a16be11185ae965f0dfc184409b84222cba036c381042201b404d4395844a0e52605c225073a02945dfcbbf01b930260ff81aa980f02545fd4c05805e054a0b0c1610391300e04a8a74980314d45ffc131040a0eba2c5c43b0b152e960ca81d317492ff610384f097f714d42a481aa834314fc1d781a102892b661098ad897f3073c5be4bf782a610541ef844497df) (ReplayFast.packedGroup 6 0x2f02232c21315b210fc2cd842d01a5116620a83f901a50eae15583ab003d10ce56b8beb03e207bc5ad850508b6051a215c38d1015094e16f838b0641048e1c88123075100b6016812704ae0f84129400b80162e22207c00b09450f26005842a8743002c5bb42f58016148a16dc00b1721014e005805285af002c2c642a78016122211ec00b0b8508ee0058458829b002c567414780160532092c00b08650266005809880bb002c02e40d380160f2200ec00b003902de1cf84b9063101865ff856280b703b40a340398016018402d40118256004200dc6c11282251200bc29b05a20b244a0894e8023249449683390ec5002e008800b002e0d2c00580390e12034c56b823c802f00e41d082d6801700e4092800b002e19dc28b86ce8017119405b801b001608545cf809f05e902de01c8125002e08f401c8125054e08ec09282a705b60d7c01c80170036002c28b85c7016e182c37086bb013e19a416481dd012a2a042b28a868477103c11d44658072049400b823c85b700e4092801705af119411e412580220b6c01c412180ce054a08ec22b16d1043e16b810f023a04840848aea821f043c08581248a67007c5088a1c84ff2ab455a811313f9043e56e810f15e502de19980b70d360d0c2f9423b802e006c005823b047a17c410a8b9f15ae196c33d809f012a2a1413f866a866f0e1c24f8283813e035a120cb7d161108f611e87110a3a1a5a11ec517066d041e1c883a8802300e4008801b015a08f41208017020e155c29982830c061994374833d0af630ea141c5330a3e17c433f865b0cee0a0c5b381d3067a0b3c29b8b250a5e16cc06483a901260dcc10a89cb0cdd15ee04a821515ae1b6a2b2c4cf1519041e083862e8483004400d80ad0aca08f611e8241073e12e41984565802e2e7c2abc5570aca1a2c28e87048acb0b3c28f86768aaf14cc2b285190aad1596301862f0d161ba4382837507dd155e28f8690847f02ac5b141078a3e185200bc23f002e155c08382150ac9041e11f8017020e11942b2c57b002e0e442b2851d0d99041e11f80170712041c353861d0d7e17dc1b983ef05a21a62083c389047e005c083848f151a15ec2b2c565002e176c2ee851d0c0d1776164801707de147437643ef867a113c5844107847e041c1f786af0bea2c2429a824b0bb62e7c56b865d0d5602541b88a748bb7147435b43ef87120d7c1b982c90bb60ea41f7851d0d462b5c34e45db8036002c2d985b5164a123428e85db173e2b5c2e5809f0836035c02c84e08bb7181c58486ec820f186431285e70592041c2bdc51d0c69041e19e8b9f15ae183c2bd8620815f08b40834017847a006c00880170bb619dc33585f1016e0d2c33f825b0bfa196c2ee84c914da02bc30a864900f6029c03a8a668bfb02744f145dd8cfe17c411e801b002202bc30a80a703be2a8a2edc66b016e155c1a64597889e0cba2bdc095007515961ba83730d6d14ce1c683910c3911de04a8c3a889f14cc1d4440f881e19ba1e2c32f052601d41648580876b10dc2e54365842610e417940d58426165a01cc3b50cc6180434281dd06ca2a3410a838701aa08f41e282f501ae01f423b84cf09962a0453c8a7f14c200e454143c5876a0d94005821500362b5c04f43c181da062c55a43b5973e0d92153c2d907060a9a1b2c6f90d0a080c1b2844f0af61b5c3698601078214bc2b28231076a29721e0c0d50d420ef61a2805101990ed61e083bd076a0f140c5818517160ffc327457b8d0a1be45d38601089e03541c08a5d09ca2cdc1c4839f0c561b9405385fd177d155e11e801b002209041cf84b9015a0cc2261cb09014e2f32227c21d0c5510160c0836f826201d42ee423f847e08ec1c282d900d20aa21b2c36f042a1a145cf8ad706c90dbe37986f90a361a121b2c215070e1bcc06a83c1076a006c008800b002e027c4e580d70d62019c3208449031e108453e42f180d22c5a083c45f02f5035634284c3070e1be410186c509860d941af8bcb05260e143508a2f07021b5c1228601012a198c1c386f906de0bc420283bd0022002c00b80d50c56033c1cd844f0af6106c2ab81070c9e015403d807513c915ee26e829d0af212c41e785db0af5113e1e083b5047a08ec227844b16222c5413e80871469130e300809307820ed411d84c30dae0254331820d1396035c04286b500ce1a8412286c5173e28bc227844b1629130e04986850c020f041de83b5003600441e2823b0482005c384831113ea1be44f1834b099e130c33186e503ba297428d86ef0c5602bc53680a70c9e01ec362807514c927d604982410476127c18842f185e20044005805493e70e6c06782df16ca2c224f1c23b04820e0458d49cb870a01a406b42f185e211da384c23b0482303a37fc387010a1b1e10a80d68cab021458b42f5870e021406b42f18d8e180417a86d30bfa1344265823b14560bc451242f58d8e08ec32a8a330da628a42678a5905e30bd436b834b0d420bc437246d383b21802363c601047a11dc36385fd14811b1e300823d09a219540ec8a268cab18042fec0510d410f9e1c185c685130f9c13e8289160914365628ab30226281a23bc0b70d4111962718387166d113e37c84230c81103e1648676854f08fc11d82a687df0cec1a385fc866f143c34840b78016004402a80b684ff19bc122867a816f))) (q (q (ReplayFast.packedGroup 6 0x2b5c33c8a8d091e08cc11c82f70b1e153c08380b70cea1134341838d05f9041e546848f047208cc10a8ad70cf20bdc12585b50dc60f240834409854e102437383b50d59102610a8ad7151a172c1c38119005a2e0c34443c9859e19d2083c1070c450a9e10a8387046608e411b829b0792172c5468ad70836123c4b582570812046437186d1054e1b9a207c51f0dcd102614d8257046608e411b86fd0dbe1c1c153c2f705a627842ca4119892e0f6c119823502fa02dc1168109054e2b6c5868aed161e2d3408c8b0487930a6c1198239046e172c5578a8d0132106c12b848f08120bdc2ca84b1053a0f2437183070df9102636883070dbd0f2616882c90d7a1a94183c45b016d0bf611a8237059e0af213fc37506f61aca12bc2570daa0ddc359425786e20dcc354425384a619e211dc233047208dc1b882fc8387070c2ff838b047208d411d85e4838702a40e142538a3e147436c83b50db9070e0e1825704a609fc10a8ad70c3d09fe1e3863284a708d411c838b0642168427b80cf04fe03740f4825306ea19e4557868e84af18a413f8682805b08541c3802d066e00c4183825707ba0bca1e1c5170d1d070e0e183c30c6618a41e3c51d0c250f0e3148371071608cc11c8a8d091e0bdc12585b50752186c16782c90c5a0ed430b41c3847208dc067827f072e029c0e185a10a4a13dc06e81e908120efe1b886828743092c0e0437f89ee2d9a14ac2950031094e11c823504a50d7623e849701590c7610d821d0c190bf62ad82f884ff0e5c0e18b611611094e0a6859d064108f60678239046e0d7427b80dc847702ac19085a109ee2dd20e3c5770811070e11c8235014e0c820e0c2fd06a20c020d2c0d1180a027a0bbc293063905560998558829b08dc11c83ca828f08440338b3a8013002432d412580120dfa086c00904a5042e00486408213002422c40e9801212f2073c00908c9039600485da8073002401c40e38012103a069c0090791030600483a080a7002402940bb801208f2056c00904750266004814c80bb00240a3405580120492012c00901310076004805c803300240694015803a0026004801503aa08545468b9f0032078c0418108802b180c00a40198942071a00ac025002a1a1c00480e501c6015431c818d003204b2012c5ed004a0156004801501ca039c07182130886054c30080850a650056301800902aa00542f68025173e078a012c00901d2122408481df0cad00560048155002a0394071818b025a006400480e9091204240f081db0bd500662668a8c802b039407186390c7a00542f4812d03c2042431d84d100a20d1c50f40158c7218f40c285170c6e05dc3214009801209fc0bb81c28013002407380e3002a062c0c2811f0c6d005600480e701c619140bf811f0c71003e5938b668013070c00480e5001e038c00a802504fe0efc0bb807b14d2192c00c851d0c55006632880750d910026004800f003202b2004c0e301ca0024301812c8013039400484d1098a0702004c0e501c6002455e8ae1021a180c50f400981ca002400780e3017629cc53b810d00aa27b205dc0e301762a2406084c701c603942838aaa8183038c55a810b03722b140d183c2817702ec08580e3037203040d283c28217039426081c081830394573810b15ed02ee07280e30c0602ec06084cd0a19030624781a501d2038c2f5820d037502ee05d80c113dd0f0e3058656877f1844318851d0c4d0ede0ff862483870f0c1df83b7078e070c3408b850de91806343868105a619b20e1c6010a3a070a300c68d0a3e1c0213fc6fb0c02183c349410981ca038c13f81090c0d196e1c080991651099e2d682670631127e23f841509010dfe1bf849f17d610c4212830509a607c420582e301a5193e1bd829306b90bce10a82f28867145c28787668627152c15542538626127c219401b866a094a00bc01700350a1613d82848c93060c5e3447388e62f5a0fdc1f703f50c76067831c806704bc01942db84462e920fdc1fb05b519061cf84bd062d162e099858a8c6b08344e5415584260552317c06b173918ae32280750ce5048611681fc823f0844090410981ca038c13f8109023e282a312c21d17f22dd2310c1cf032a30220aac43902a905de07280e702ed187623a817882ef08b40bb460b8c16197a30cc39116cd18560c0823082ef117c0bb460f8a1e1a32305c51d0ccd180628e85170e190cde1c386c6838f002400c83368387146434341c18c0207040e18a908383071c0e08adc8c032be40e08aa08a1b14343008ae7021a288a09ecacd15ea04f452f4607942e043456e46038012003c02a44438886084c0aa4601823e042450a45fd895e16ba1b1c4af06c517de05385c28b370e7c5f7436987220e741cd899c86c706545fa4313896e12cc0a38bea85af073c60642cb884a0b2c284835f06d2166c0f98312859707bc0fb859b06c60c4a160c2cb058105ee0bd82d702e917d61428a2c8be713741bc83ca8be312dc2318c32897f0ddc5de44bd897e12f406941a183422ff22f3c1dd0b85148e53a852316d1095619a82df0752095417d45dd873e0c622edc3870b962a342328c1c8b8708742c9cbcd01b9163612d8aa68af72c94197456597720cba2abc0a71769148e2c98536838307140e08ae883872a840e18a8e89470c141af8317167a014a244c20f0942) (ReplayFast.packedGroup 6 0x220a233c51912211196482850f120d118e495850f12511166289892a88a3137424881d3032a02541ad40fb9222144c48a402f836e129400c402b81f600bc015833684cf0e7c13343f5868608d21aac52d0a5e092c2db835507510df61be824d06150cb608185ad07ea11ea194c22302450a0e196832904c20b84141428986ea0dcc3bf4251851209421efc73d06821cda0a9c15907be054a221c37506e62242220c9130a1e245221cc8c10a1e22fa217c30701660062212c34112c9103e1a3812288130a4c03a89ea87c30f8428f85170a3a27221f0c3e10a1e144c49d43e1927a146449f415d924e0d0c3b240f188fe11f420580ba806703c40ae83e100650126170832900922daa200c34b05c20e7c25c859b07cb1774598832882af0f940ab43cf8fd60d0c38a412189ca04cc09043c980862d021e3c51d13090d861c887f285cf1104217801885070d84173828287870d1c1a18956877f12a420584d2863f0b9418f43a586e20e921d8c37106e61fd21d2c37312ed0dfe3df8b9b0f810d3e07f81c882db079c0b642e98fca143c3f1409f88be0ba2006c00d0006027a18ec799068626a217fc48f0c410bf604a86208597084c56b4155842610e40aa836480bb117c1658a0306be29b425b84b305e6017429842f7887e014a179c05318650b0e1b8837312e1030610a8a8d087a034c24b80c081cf10fc0738ad90183030425b8c328583025406442a7854e147c28b89be854f24bc289893280130cbc48c4001800200241d840018012000205ac00901690a7e1bc849117f90a760a4891884ff14743b0425380b2090c14f423d8a321474497423b8a1e147449942399262145c4e042378736264a11ac0a50245058629a8537075e15540b04149873608d2093c48f083606ac0938148804308042bc857d0b06008424a856b035208c211ac45100ea0cbc5a582c0829703ac0a54233871e0b24107c293065e01d422a8580838f0b1423f41c3858a0ea20b7c4e30b8e29c410784a106c20d7c21884250946014c0fa831f0632116c02e412597d60d2c0928431084a053625d84b5003102ce22b82ca80631144113816e801300c400486d5016617fc1a2869e824f0164085c093066d037e2948620801300c4314803100121b0a037c21100ce035a004c0310bfe00c455786f70472033c1cd84dd00121acc1bf864e801300c455786f701660ccc2ff868300de01d432685110dfa002408586e280df00c40378683038e08742ff8aaf0dee026c31f8209073602cc11a823701be14e459285270ac20b0c118869f089a14440c0833f0dfa193417486e280df00c4341803100de0874314406f806201bc314410b867e1a7a037c031155e1bdc03783c880130b841c084e50972166c1cf82e9065201241b6846108c60022037c0310bfe042c359809d0cc2077455786f7040e024c288806f0dfa0d3c27781270c9a2d9c29a8b250a9215840d7823101d60604317863e824f280c536839f09560b5c371406f89ba144437e8629077e1b8c1cb806e821700c455786f706f6137408586e30c52146c28886f1077e1bf2085c031155e1bdc1bd85ff09ba1b0c1c9862900df029c11e40318062070c05985170cf20d0c2f74031838602cc01886df06861822018c0b3029a070c11d806f0061042605b85cb07f2041a037c06f02121b4419e85f882130d0c19a85fa820f085405b80d301321054072406f8b960ccc037839f084a10c454680e90bba0fe40848b4f090e15ba037c5cb151a0f6c0378415016d01be074810b0bba08b41fc8466806308540188a8d020e01bc1c880cf0b96106c546848f046608e411a823713ba0e941d383cf161615e42c7829d010a0cdc04982ff04a61aa2018c27f042a00c40378127066d09fe13f8233046a0a9a13fc27f070e0ccc37f85c70972027c130832c854f0e9c585427f873e0ccc1738b4284771c3c36e83350475070e0a680b303862abc3878605067a08ee375868f063a147c38141c3829a2abc1e1414d878e14741c884dd06ea033c0a6853516ce17ba083c623066a187a059c1070386143c08381c30786041c0e18517047500c601880b30b720bca11dc27f0126041c0e1838f09be2abc33c823b019e184a13fc10703860a9c13f85130d110a9e08381c3071e137c1198aaf173e0ed401685170bde19e432c809513a208ea13fc1c30a2e041a0e1c1c3020d071e03485ff162e0bda0e1c68303862abc0e34257810a11fa0e3c6830c520e7406784df046608e411b86d50a221bdc28a8a8d0de2123c1da8257038d049e09382f28387144437b41078386041c153827f0d1e1a0c33e837509ba08e411a8237073e14643448a03016e19d4323844d0c260e3403a80cf08020b0a13fc27f0dd60c7417e8702863b0e7c37b8235046e280c05b86cb0ca60c742268633071a01d41618b4b01bd0bf628f86f684ff137428e86e30c520bf413f83bf0793146c37843bf819e0e7c11a8237140602dc361864d089a0e6c03a814d0b0e0b0a17ec629073e146c3788a0302fa02dc361864d03de07dc2268591080a18fa17bc1dd0cc10026071829700110a9e0e186fd020e1c3c28e86948233024c4e54107854e172c08386b9086e1c1c34a851f0df9041e10a82a7020e046437186ad1706103a08cca8d0b96085456b838700de0462083c21515ae19e420483bf042a)) (q (ReplayFast.packedGroup 6 0x2b5c05185170a3e0c041b183a881470dcc05140cd88a60dcc00080cd022a05545578b9f01322a342e5845d0816123c20d847f058a1bfc1c780930386145c1e183a883871f6c3e287a90faa1f640e98195040a09140d585b109d21532066c00106e60e4406685170a3a10bc557809908ba102c23f83a3038510be1b984a5085d03361c8800106e60334557809908ba102c23f8c2d038503361c88373097e03341d444bf868e1192229c5b3164a114c30c815c88a716d42a4800108a604545578b9f01322a342e5845d0816123c20d847f058a1bfc04984bf0a2e18843e944bf849612343ed84bf0fa91116108806716761114280c2110266019c0a9442b859210aa27ac133023d13be5f98336899f01dc03c801485d309142d8415d82ba145c28f882482bb1f8428987e4822b0ba428b851d104d028e05182d30a260452051c37302ba028c1d4449d87220f7a229c39115bd10be1f783a888570b4c403441389ea1512207c22101fe2dca168c2d10ee90f161c883c487df0b244d043e98e52211c41683df868611da1ecc2d1081d0f3e16882c912a108a611484df182d0e3e1c6838f10150f1e5b3873a87871c941a387f0874f0f7c1a3834311090e8e1e1877506821e421b1c2d105a6258a1aac775048a1e42180c7a3068626ca17dc51f078d095626e864e846b0e2c11a4233844a08ca128c3e116bd05562b681548493073c61e423586e2095201dc33d007508ce054836281cb02640724197872e0fba00bc21b043a1efa000c2330002005c0cb83a3074e145c28e8235059a1ddc4b7896d080205bc3f9896708ee232a11ac76b1292251c200816f0fce250c23b88c28467000400b819705a20b243b683a3074e145c28e895312a210040b787e9129611dc4624197800205b60748909059a23e2074c2d1059223ea066c2c9009d028e16482d3123901ce039891105922472039c2cf05a62422016c75b05921d72000c001005a145c28e807308861d143e088af043a100405280cd113501ce016851f0a2e000403987c311261d1c456839106e6049444e8343075216d4246824b151a172c247841b097e222a039c02d0a3e00040be81ef042e2b5c1ec8073014613041fa8898814713043df407389821d0a016c00110ea1cd43db8373005a2204287888302fa085c052840102460d0c43c402d87220dcc01688830a2621fc092887906860ea42da848d04962a342e5848f083612fc439402d84460294091834310f22b5c0f7817c8003000428b851d005a01cc4c488270f4a26841c883730a3a145c1978b250b6612941d44073805a086c28e839f00e6028c25c8401184a0294091834312ea10244c740a3985602dc0eb844d101210041c6881106860ea42d985bd0a8215ac050c21b030a03fc0b6823080e70e7c391877f097210243c4402d8a3e145c01680a101d201cc28b851f014603a409283c280e700b405080a3024a0e941c883a90b6616f4592856b065e086c5cf8b9b11c201cc42840e98a2e147c05181250f220e9407483410ee903a61c883a90b662c94197878a81471e8c4c38aaf06e60e4410d89b306860e1c1d485c70b7a23d42b581dd03fe1252050c7ff0e4a20941b9812510260d0c050842b0751028610d85bd0ad62e7c5cd87d30f6a01ce0ee81ff0c2900b60168073098205f40f78ad709720e7c10d80a1046a0d0c4b98409131902861b9837112e501ce26084b9073e1df42048786805b00b40be81ef15ae01cc1a383ce80e705f40f78ad7076213040be81ef15ae203c03985b509de0ea2039c549151a2e7c24782fd0f9d00b62608720800303a4000802d15760ba40278c29088201cc1a38233120d01ce1d485b3164a0cbc027c9210a1e247a016c001185203a41cf84b9005a0e44027832f08122c942d983a906861004485404f82fa085c05281230686100448b402d82fa07dc0f781f5016e12e461487d70fc614643f0830708ae12d43ec84010fb60d0c1d485b50a921234016831f00321f5412285b10a02108c02c81530f5100b6247802f0f8a081c04a81d316690006074802d0722013c00080fb024a269c4858343075216cc592832f12110006016804f01d209242898387042a2a342e585c715ae123c20d823306e6137c1138391019e247433888b5122e02645cd809506860fa441a8123075204c410280a3014216cc2da85bd0abe2c94125819716a60c0417d807300020d64229841284932454490837307220cbc0a48b25127a16cc0928115822a0ea2027c02d044e03a40be81ef15ae269c02783f51215013e25c839f044e102402740cd8686048a027c17d03de2b5c11a8343122d00b607487d706e600b455d87e50a261f8409287db06860ea42da824b04921f52016c7d706e603a41cf84b9016e05f40f78ad70fb60d0c54685cb02122e7c016848f093a125c08387c5085e0ee41f8809503a6019c1aa8283019a133c02782510fa903a63ad871301d210cc3b4839f0972141a074c7130eb603a43b482330eb903a63898a8d0b960f6c074876502921d72074c39f016603a4283c4090eb9092609287db048a2e7c3e28095151a123c180424780ce2c5a000c249048e0002277c38d100d13061838098897b2d9c3ad44bb80ce022225ac38d07221f62258c37306e21de2254c1810e5d12961a38964892b0614118448983ae08c2243c8810a1e) (q (ReplayFast.packedGroup 6 0x28601682db038e0004074838b021a08cc59285b30ac214dc29285390a8614d4054833d00760ea411180cf0716033416882df0aae006c2558a6d05f6244c4b6889103ae0acc05042fb8a3a17cc1588908819b0b141c08b17013a01bc03e82fb045a117c53680af171a11fc25b80cc860b103400c42fb82da14740eb830485b700b40868223000203a41c58233164a158429b85550a5e14d406780a9067a00ec05182db187606540e984ab012629b417d82d106cb0e0403742fb85f6244c182c89106b2212a17dc4dd0a3a081c1d78875026220ca168c90b0a3a25d2161c90d0a3e25e2129c2fb05a108ce58484bc838f235428e88b2821b1ff428e87d681d325ec28e890c807700b401d810d06ea262455783a4807703a4086835100022abc16183b1067a029c01d410d838e0e1c10a8305091e0004016810d12fa1ffc48a8b090b8e2abc29a88d7083225da0e3c02d021a262428e8914821b03a45cf80e9070e0854182848f005a043419e8aaf038e1f1c3fa8c03046613e42cc41c7814e047411581c704a623320e3c5370aaa08ca086c517005a000448640e98a2e00b4220403b844612bc2d4402d80020234016851f0a3a0dcc074803b042a2a345cf8ad7091e0434164842b11ba12744c6410d832e0e3a01dc08d005a000428e851f01d20dcc411803b032d03a64de8817042a2e7c56b88e7093a269201dc2c9133d00b6046800101d20e840598b9b0b962a3420d8431091e05bc02e810d0132014c22d840b06320e2401681c700750d860ee81ff046100ee19e8373032e0ea42da8549091a092c1b084e100b20cdc049803b0c421f2a1b0c7c918062002016c1d7005a25541b983a90592200c46c8477131500b62d985bd164a15ac1c683590059035605980d506ca10fc17b835f06c10e86074808d0a2e0dcc0008b7b151a123c5cf8aaf07420f3c164880b091e2c2429a824b11c2300c4c843cf867a0ea40cb85b50fa6106440943a1955e2e7c1ef437f83ba0d62095c1d706b103a6000808d0a3a03a428f83cf02550b4e593835882570dcc09582d307160cf40cb83a90f6616f4100856b03ae086461c43598402086c30a42d386e6206410e895b014a0f620fecb250ac21222095c3730256065c1ff837f06e60e2c19e83a90b7a15ac2db852f0b6616242a0819703ae114c04980a90422019c06b835f070220442e484ab06321134050412b86e620641c883ff12b6228c1a383a90b662c94197899681d3023400085170a3a2704413851d0a2e0dcc1f78196811b03a42528a8d091e08541b98001011a1f843ee82d307160cf41d48b9f15ae16d43e284190fb5023607483a1094a172c54683db08360854272837300020e440958449082e105425182d308ce0cf405383a9024616cc2da82170b12123428281fd09560c8c1ac82a100b2023419b4467842a2e7c56b88b9093a248a095c39107421294546848f070e0dcc00084bf05a60b2c5cf80e70256119c1d480a70b6a048c125822710f2300c43344bf81d20004251c4a3125d129607484a1000208f4251c0a7067a0dcc1118073024512865a387e0847b08f449844198496300a1c7c7cf024a203a129c4af16c5076605281d90b2503a6000838f094202a419e838b06e603a43ec829305920ea42d985b50b121234251838b041a0dcc00d832104a61f6a074c33d06e6088c0748122871f00041d084a101520cf41c58373071e29b4255816d075216cc5928589064a2dd41e3c4a30fb10e3e054833d07160dcc1c787d90f8a1edc1648195075216cc20c834e871f0cf41b9838f067a0e2c1b980e9078d128e12d87d489430dcc3ee80a504460f6447f43c78752048c2d98227164a0f1a233c4b506e61f7448c887b085f0b242cb425385ba129c04e8252874704c40ca820501da0d3c0bf8c1b0aa50e86000842f173e0e841d1442f80020dcc233833d07422a34557848f094210bc460849d125512863ed87c50152028c5d48c02885f0cf41b980a704560474091853705921554217446796f60e8c3ee88b9155e04ac23b892288a70cf405480c8885f08cc45a43e9868e23fa1efcb7b103626a41ef88ea8787124460143a3847624c21d0c115009e029c19e8373071f0b24194438d96461eb21b1c7bf031e1e9a1b0c49706320d5622d8018869f08841a7401d841613942508a71087e10b4251400b89ca08b40cc8133041602bc2d58077003a03bc00542538702035c1298310869f07641a74125812a00ea07dc33d17d9016e102818d03be03b402d814500b207ac277405b831a016a016cb670f750006000802d01f61d6c28b8a6b0f0103ee016800114d603ec28b851d13120e1c10a8ad70b8e25dc46b849d0ffd03ee000802d14d603ec2208125173e242c459849d0fad0c061c6836085a3119c48942c190962abc1f441fb83f6147c289876883f71e8c28b87648387070c420851d10c9070e28b850f107d028e0e982c0805b0004051802d0e26145c28f8725013e1c82016c00114d6028c01681c30f46147c3b441c387220dcc00082d10ed214743d281250f222a3404c848f08ba102c23f83550746070c37f402d8146145c28987650a2e0e440518433005a04943af800106e62a3404c848f08ba102c23f8759185a1bfc12281c38752024c1d085b4819b10340fd40a3800229ac1b98453019a05741288391042a) (ReplayFast.packedGroup 6 0x17541d54187840e13742eb81a080f7150c2b3835880b70aac156824d05290016002807a8027016c537801282ab2f644804013973e004a0a4c3f70031023e0478191030a2292047c87d030e24d2009c149002622ec02d8133035e019c19b811f0fbe024c07581d3032a039c49c8ba30a6a2a342a4848f0359004e02d814902aa05240d781d700b6039c5f4805b01ce084c0338b3b085a04cc08f80eb066e024c1c381af09c607fc0ca81a70a8e2c941658a8d0366004c047829906da0e245b3831710390526102814882d306ac12283450a9a13cc0e041498292243c43e893505ee1f7a0a4c16911a2081443588ed02921f320b4c05b173607fc10c81af00b6019c19b8093151a123c0b4881d0f7a06240fe416982d22254310839b184e151a0b4c1dd03fe065431080a50a8e0c040b442059736016a0a4c14911b506be02d8a6f004105c603a817080b72e7c02d40b3870610dc1328497170607bc21e80b300a62edc00c413980ee2b2202dc05b076a02645468aaf0042123c09c883b105e212442981ff03ba065404a83770356151c2a68b2509e6300c42b83070f5e2e8c430413980b606bc04c840b08ba11fc37f809300ba0ed40108aaf027222ec3e688e3118e08640eb80a506d20d142c9413980b606bc04c840b08ba11fc37f8aaf001a2d04049805d151a123c10a83b5070e172c4b580210056081410f87df121e24e4492890103a6065411180a509be0ddc1a2824506b62a2c09c8a92843f016c1da8021005607740f183c0835f016c1da8021013206bc45d886b0f9a075c1ac80a50ac22c946108bdf060e23c20d7c05b076a008401581af03c608ca0d7c3b50042172c20d81dd03c6087c0d7423390fa05fc50041af835e1f7a10fc3c110fa02941d1420f870610dc16c843d06ba09920d7c3c10f99063e1ce820e80b7063c02d883a831f2e7c02d88bb040a1d8c10a8a8d15ae123c492809503be03b40d7854d09ce0ef448040df86a20c8202dc0df103a037c0c7805b12fe0e0c42e879b138a0e74067821f09be08040eb8b670b8e14d459288ed0a9215840ca8361075e06a42478a8c831f037c02d897f0182037c42e88a500b625fc40e8383031e073c2e388ec831f2e4c1ac410996fe17445b84107872e08da06fc10706ae041c10a805b10921ebc4e5809300d2037c0c78857073e167c0eb80a50b860ccc5cf84b902120a0a0c7c21d16d22c942b080c1173e20a441782fb06c1041e06f8107062e0e1c611818f0ac22c941b48b66831f063c1b085150b8e23c2083c18f0402037c10a82190466272c049810703ae08c42b18549173e2a3417f87cc820f085411989cb012608640c7820101be03045cf8a8d020e123c0fec19503f908ce10c818f0402037c02d87f903ae08c42b08b2516ce0e6c4b4410790d6192446d40df804208cc38f872d01821d04324878480b7016c40e8215070e016c14d8021043a037c4e28ba30a6a2a342e38ad70a92123c47682fd1355037e10a829b173e2b5c2e58a8d11da26ac1dc8107091e0ddc04a8523136d016e02d80df06af145443040df842a0a6c0108b9f15ae2a342e2882f0f5e214c24780b7012a08741bb852310ad016e1c380df053600842e384210a2a08640c788f106c2158c29f854900b50c8e2b0830186ae309a0fec1dd16720d8206fc18f04020a6c0108b9f042a2a342e28ad70432123c05b81fd102a1f344068377012a037c60141fd83fa2da418043178a2a2082180cb97132500ae10a838707c600aa17dc189030221720bdc1f9033605ea169c2d3065d0bde0a4891a81cf08b4073835f0ede0c5c23082f685d30ba4254876485d306240c1872683d7117c53684b7008905c60f5817085b72f0c19742d1881a10d424040cd8436033215ec56b04a9098e27b8254806b00d40de41d5832a17f2093cb250ac207541ac402184c61d8c093802102aa0ffc5e7879c80431cb43b1871f05a21e7c288879d057a06543b181cf0e5a1c7c168879f09be033c10c81270ef6098c04c85cb151a2abc205845d0836123c3c6847f00420ddc162877105d21e12168c0cf024e1d8c3bd826308be08b404f805d140614143c9879d06ce0d7c1c4878509562dd426e837b05260b5c29a87530bae0f2c2e682df091e1e3404e830d09922ac2093c741024e1e743b182030e3e1d043c2832f164a15843b1821b17ba1252160c21b039e06540308358824f1d8c13182c1057a08040e7819506b2158c2e58a8d0a7e152409342c197361cb215ecb9f0ea5098e3bd879b16ba098c3b1871f070e1e140a4874101ce08ca131cb5d0f361dec3b1872d031e1c7c1c385c70ea61e140a485150e821e7c53583b70f2508ce28a879e838f06041db410d84b20af2074cb7904da17d201ac3f9006a05e403c826280f7000c03d40cd83aa1252051c02d04a6028601d80a102de00b401d80a1000203341808b9b00ba028c3e388b3105a21a411981d705a5028e016803b01420004066833d0152085456b805d1736074c07487d70f721eac3fa83590ad2028a074c02d007602841808001019a085456b81d300ba2e6c275823305821274592890b111a15841ac40cd842a1fdc5cf8ad7119e12744b840a1805a0b6c0e3800101d20e2c0868233164a158429b852501520cf401d80a106a20dd46128c2906462c5c0eb84ab00ce29b442583590885))))) (q (q (q (ReplayFast.packedGroup 6 0x17c0cf80710c6a024c06d8ba1022a0e4411181d881b708b422f8b8d05b204aa02fcb9f01462e7c0cf807105fe08dc1f082f10c6a29ac049805f0a3a146411e891d124e01de16f80a70722033c30c816f0a6a14dc2f9852504c9017e11b812900be24ec07d89bc80bf147c11e892901b6247a02bc13500ee0a5c02f805680f301e40bd416f84460d02051c0a3046d052e232851d0a2e2592093c03b03f503de056812a81df10cc3b4851d0f49013e027851d0a2e2682074cb7901d209b414289ce80cb06d407b4029810e020c2dd8065010e00a2063c133041603ba014c0290551027613180e080e300bc08c80c700e2086c28e8b9f0e4602ac04e8127048e1cc2093c12716e9027618a81290f1e0dc40918789059a1dca038c0c700e200bc08c8713044e2e7c3b384330ed2032417e8535048e14fc25384dd0e26089c0678727026208241d78193041208341788b17013a1d6c02c81bb0846052a064c75f05be0dc418a80110e26033c1c5816f0ece0bf426e80ab0a6a14dc1e581230a4a006c158875c818f01c40178119018e0324050833d0c6a024c07dc1d70985032628e80a1067a02a40eb8ba10c6a0d7404987b3019215a41ac40c7818e0bc405040c781420d740f680a7067a089c5b485370a5e028431a8093018e03ec5d0815b0246149429a80cf07160a4426e824b106e04c410483af037e0c9413b88fc8497056c5b485370a5e14d4125855709560c5407d8a75039a123c1a684d6852308345d0815b044e2da429b85250a5e14d412580a7067a24a416f801b1396024c17c80c704e224120f6c0a103da0bc43ed41ed81422e8405487e306ea0cf41c581ed07521f6416687d483db0b7c19e838b0b6616241e3832080e300bc08c81ed173e08dc05182ff044e01c428e851f05fe089c123836c80e30bfc5b48535014e0cf4051824b05fe033c1c5824700e20e1404d815b0126048c17b82c51276249c16f85f305f20a442df42fd96ea1c4a0f6c02f02322e7c0f68237846e0bf20f6c2ff044e083405182f103da147c1c741ed8146029c19e822702b6048c5b4853b019e0e2c4e580930b260bdc49d8927107a13741048557026206fc0f642f7859e0bda17fc3890a3e128210fc391065e0b342274213859e0b344b0416182fe0dba095c47d08fe102c02a402f805e04ac0468161005a2e7c28e879682c3087c017812b011a058428e897a82c305bc28b897c811b2434046876082570004017c21f023200bc0b083e7042614744cb832f164a15841f3835d0f2e04ac42d421387ce089c498837512321d8405282ff02460b3447f4161805e087c0b0811882cb04c40bf85ce82c32f140b081650a2e14745d0839106ae26844da832f06e22c942d98213084a0ea21abc1b7044e12e418380b7089a115c00c840d170e073403d8731109e211442a82cd06830dc41fa4165978a2e840b2846306ae0d0c1a083a10a1e1da21d0cba112090d5e5d08bc502ca013c1978b250b66056c1c883a9059a11920b2c1b7060e02dc02a8457003210340b242698ba2103a0b2c2d9090105865e28268805f087c08c8ba1005e1f7428e8818805f2e8408a81b702fa12e418380b7053a0584226845706660d5c0178019081a13540e6839702ca14743d9807b80f6103a0b2c4b50fb21f543d482cd02ca103a1cbc1f703de164214ec1b709720c1c05b8457005e006420684d2843f046414e821f125e14745cf89bc843f087c0004377878a267a10fc24d07ce139425c839f02fa02dc10b821f07120ddc1c7c51d06db0e443d0836d03ae02945918593164a024c2b0809b06b2218a1bbc3e707121d94126817d09ca12e41cf80b7043e249c1f38377042e0fd41c6c91d059a240a1c4c4a10a3a208a14ec51f071208f43ee83e7053a0b0a1c4c0010a32147c12684e507ce12e41cf817d016e128410b821f1252056c3b383f5059e247a1bbc37506e226c21b6c9b106861e821abc37506e220420b0c39f0972166c1a5816100922d020c4c357031206043d843578fc2060c3d443178fc20b3c3ec42b7866a0812132c2b10035090611182058156048a0f4c457005d036e16f80a706860dc41c880cf059e0ea409185b30b6a07a4592858907960adc06d411982321ccc433851f0a2e1474436887110de02cc05041198232099439a4119823200ec1f38241090d046610283170a3a05bc3e0831703ae02941c880a1041a0bc41d381190b850c5e3db8223014a05bc4408375062e0bc41d3812310ee0b34439420586ae2e7c102435786ae0c5a1aecb6f04d30b64134435b9102146443f435790fe0f9c28c8880862f1cd4016887486271d5401688d2860322f428988c0855f096c58c4111821e0abc08842ff867a0fa217ec7670a321d9217dc91d05ef146448f42b7856e006a126c3e107060932165c33d066a1e42156c51f186d0a6646a802d0ead0a561da88f684d301ac21d83d50c5d099628b874704ca147c3a1426582de14743a242058a3e0812126c5c707c1090628b851d115d08de28f851d0f4108ce0c0818910c5087e5ab834b009209a42954213859a2592102c51d1155070628b851d11ed059620983a882c714744794161894e2f4206cc0cf014a058406c816502c6174a0d9c2d900d610ec189862e835f304c22341ad843a090202dc05500b5038611380e083570b6428141a1803e) (ReplayFast.packedGroup 6 0x70421c4031829600c4166804e80630b640d58c3080371f1428e87d08023026402d8a8d091e085406f838b00e2004409381fb15ae272c19e815d0126031c0538593003606240ee829080370dc4291401180b6085400d89cb0126037c0388099151a123c008851f002e028c3aa833d01f5005e00b82151396024c5378071151a123c3e781210e4207fc0fe4011955e08544e5809314de01c4546848f07160c540088039024a00c43ae8c3b116900c619785390a8600c461d882b0c9222f2018c2e90eca00c439340398fb60c5c11a401b80b6037c0388099151a123c1c380730a3e0c4c06d801b0b8a01bc04980a28037036c0388313002e2abc2e5841b151a123c18a80b1039e065405580a316ea0b5c049853709560cdc2aa85250a0a0c6402c807d010607240fa836701fa024401c804d04b2006c4c6897304162262039c09900e6039402d80df07160c5455789a700220ea42d98b2505fa00b405487d701c221d204cc05b076a037c1c58315013200ec07180e70a2e1d1c3c08aaf026a048c3c540e780b6037c07183b5013200ec3b487350eb61d741b980e702ed038e02d83b5013200ec0bd409980b62abc02d83b501be0e2c03880a10216088c08e815301321d3c3a680e30e95054e1328225056e1cf204cca8d091e028c04986ff0132102c22d847e823b028418a826501ca004407382408217016c1da80a1151a123c38d87170e320b2404c840b08b6095c085823481c70cd409140a38c422f8c5ba405b81be0e2c02d8071014608dc19e82ff014e0474071851f02a5038e05388ab127623cc07181dd03fe024c0d6809b0465047602d823705fe029c19e851d02a5038e49d85e711e5028e02d80a281b71c8401687fa80b7016c144407780ee24fc114888080ef13742878c17110501863a28789080a1cc202dc0770a3a047406f807103660b6403480db00b6272c049806101c60cec07d87450eae071c3984061862a02c428e807103b21f0440487d10fde1ecc05481d704360b340ca835913aa275c03040db80e20c541a6819701b6038c0ac8789131e127446f40e3908a23240e3888881b720240ac87ee80ef037c038811d05b201a41c5831500ee016c4e5809301b61d7414288b518761f6206dc0710716036c071833b059a049410f807506a615fa092c11918761cd2071c38b0eb222c419e8c3a80b707c40f781f302da109c0718b5b00b5036e0d982d901b501de06f807100ee1d7445a8917093a1f6203bc315023a037c038834d032e0b64092815900ee24120cbc1bd07fa0eec1d983be80ef0c541a680b1040a056403b88fc824b07643f187c50faa1f6c24882cd024905b625b8bb681b71f143ea87d90f520b3406d412386e610ba08ec0df0142076413181230a3a1d143b9833b043e1e22073c2c901421d6a072c75d005a242206fc11d01be030402e85cb151a0f6c10a822d09ca2e7c2f880e7092e039417a85c51866067419b807d1399037e1c5816d0a3e147414a82ff133e08dc19e80a7161214dc292821312c2065c12d80de852b05b408e8a6d0956147409580a103b20b5c02f829882db05b42508237067a029c0a9c2fb0942054c14a837506510a561c58315120a096c19483510642168427b89f8849b22fc28c88bc82db04740958123985205b405081d904461d64055833b0245081618a834d002207643ac80ab0b19047608e81fb049a145c08e878b05120ed41268517023a0c540bd8781043a2abc1b982c9026a0812144c11d01dd093608e80ef023a1d7410a811d062a2b5c0bd8011016202ac01a834d0b1a1d620c4c459124d0476144811d007606241da824d0a1e017c460424d80be22fa0c4c24d06010476144803b033e0a541f0811d05b206cc28781c3035603b40c4801e852b00ec034833d07160ed419b815d012630ea08ec289067a045449f80a7023a14dc29781df0196014448242898076017c14482918a3a145c14a82ac851300ec03481dd051200ec19e838b076a0cdc0ae80930bed0a260ee81ff00be00ec08a83e1035a06cc0c581c2844b1ce4164873a82a7054c1c64221844a0884441428591f60cec48c41598676056213fc39b0ac909b611b8b5c82cb08840b241ab836606aa0dfc3790785031e10e81be80c7018c063426589620082083c391020d098e1448020849704644354071833e01c2017c19f005d00b614d802c847f081c228420b89c2177c07041bf8456089c441407980f224a2095c2d908be29b4259812a834306546004189920e0b344904159859a0aba0a9c2d5059e23ea004c00910f504a622f8b8101920f4c179412183120d8a06dc0ed0341032622f847c80f314644934057940a11ea021c04317a90076116801c802b1394116819904160484105813300d6015c063815902a601e400a405f833e01c402f80db000202840df8a0306ce017414481d9044607b4064823f0a3a1dfc0948788847f032406d800100be02840cf8071037e01740f681d904460a2450183670eb61d74094c0ab0592048c199830c8193036c000805f0142067c03881bf00ba07b40ec822314da12ac064851d025208fc3c741ed84fe1e5a0ecc7230a3a1c4a0dfc05f01b602845cf80ee83771e6428b876082f71c9428b8712826b0b2c18e40db80be0f9c0cf8071026a036c077413580be067c0388ba1026a0d1c06d814a826b)) (q (ReplayFast.packedGroup 6 0x8242788b99028903561cd80d4828711b4554410d84b62c0201cc039028503f61cd821d03ca08040ff80f7023a162c2808147038e10a41498ba3014a17f429c853702c6149c2aa81b7029a072c0e480bb015a03c427f80fd0816100c162810c83cf027c5368163095606b40f285ae82d708740e88075065e14e459285430ac22f9c0f3820502d5073e02f81e1039e064406d809904a208cc0e8825d065e079c592856117cd08ce2f88a6b02c606b4100801701ed08ae26f84dd00f100be01780e282d3081c248809502d1076e0ed8124844f0864054822702a5055e13480e081b3004c0e7400d81b20032097c12f02ad089619c822484530e741158bb301b90036052800d06460922112c1dd012a130a030c09d02b201d4125404983aa01d40fe4045809202a200bc22d0266005c033821100c20112110c3d707ba120210fc0ff015107c60f88bae8337071c288807a80cb12cc24d8b8d033613540f78064802f005400b421780d610ec16c82aa842b17740de400180022e520aac00102a9023e000808e80270004009402180020082109c001171d083e0008c22841700045ee420580022cfa0fec0010e3d07ee000872c83db000441441d980021ef20eac0010e81074600088a6839f00044e141c7800226020e1c0010a41070600089a28377000440641ab800224920d2c001112d068600089ac833b00044d741978002215a0c4c0011325060e000895882f7000440a4177800224b20b7c001136d058e00089b882c300044dd415d80021fb20adc0010ff1056600087cc82a700043ef414b800220720a0c0010ec504fe000890e827b00044804135800224d2093c00111a104960008752824700044724121800222ea08ec00111dd046e00088f0823300043c9411580021e7a085c0010f350426000879c81f700043b840f78002217a077c0010f5d039e000884c81cb000442440e3800220ea06fc00110b9036e000899a81ab00044cc40d38002246a063c001111d030e000889e8183000445240b380022252054c00110f9028e000878481430004402409d8002236a04cc001103d0246000895c811b000449c40838002208203dc001130501e600089c680ef000445440738002257a038c001129901b6000888680d30004421406182662fdc59d405f800224da02ec3d303a1016e101818503c22f9a027c0ff01562a3a024c0ff15c900ee0f7853c807304f409f814114b500c600088ef00560752014c001005100be0008bc8805b000460a883a80570004608402997a6208200dc0011339005e11684e5070a005c034821100da13d42d18b3a802f0844037813316a20692008c0cf013900360e7800c801f2e8c0528bb2801b07fc5ed400986fa030c24c80f680030024007801b000200345cf82ac801b006c004800103f6003c28b851f042a057456b849d136500060078017000202dc0be81ef01a60fc41fd83f906920e0c5378ad7002229ac01784b9073e0032000c001002d006e0048029001e006c5cf83008053006c00b800f00120044535802f117a22d40be81ef15ae22dc3e282cf02de1d2200dc01b0012003c0fd821502ba2b5c24e81888037067c00b800f016e0e7c25c817d03de2b5c0008a6f01a60d241fd83f907e20e0c006c0690056272c141800d16822d34198836b0052046a00bc00f0012004400b801b0a3e2e7c473401780220024153800f0036147c01682c3018229bc450899510b2086c0c0879506c21584592832f002d00b601687948037004400482a7001e24bc00d80c114de21ec41c813103062464060887b04ba1f7200dc0110119003e004801104a2003c535801b005e016c28f824c80370024008800f05fe09440be81ef09720e7c00d851f0a3a00e411b849d006226c201cc00904a200440078a6b0036147c28e88ab05fe02dc226837704a5006e0048011001e0bfc128817d03de12e41cf801b046e127403c80318b360d2c0248b411395006e00482510022003c535835b05fe02dc2268253078a0bea007c23d0a3e14744de4009807600241078001003500260048011001e000402f81b3038600c401c403b8012006c000804f0a2e147401d83b5115d00ee027821b00120044017801b000206cc1da829101de070c0c083610ac22c9401d8114809f00241108011005e006c00081b3076a03bc01c81c3022a033c30c80770a6900ee197804e8037004400d8009076a003a00dc011001200ec0dd400f847608e2004c011001229ac02e812b014207b2004c011005e002406a80b30982023405087830e561cfc00781cf0ea1003e1ac8561164a0cbc38e4009802200bc0048119003601c41c88001016e06cc22680730a3a018441881d7001d01ce2008749116a22dc0b782cd11610026008802f0012000405b817d0366113410b840100e6147403d839100c20774041800f093a226a041c49d10a9003e007835880f71474008802f000206cc0ec87b30f82077403d407380e6020c04881610e6a127443c40918e4e127441b40838eba127448b407382b61c4c3db87e30f521f6c0988343047d0026008802f03da00b4004851d03ba228c4bd81b310b6265c1ac8561164a0cbc40c4009805a00bc498890d036620e426e887b0fba033c113800880e322e428e88e880130684004405b82c622f202cc2270211015602a847d0902013622b83048073) (ReplayFast.packedGroup 6 0x134455a40ab899602ac00f80bd1572023c55b80210546004c0628108815702f40558ab8817b02f454484d1098a2ad40e28ac681db082407681df012a12442d381be820b136c26c810508fd04360d581bb035a0702070c189035a028202cc393019e038403a810d00b1043e0ec81ad0185043629a85390796150c15c81648217067428881aa80230b7c00880d2807700ec2c24105890a052200ec1f703de0072034c28700d1040e140806881b70a3403440bb84f601a205bc27900d102ae13b8068814f09d4034409984e601a2047c27100d101c6137806880d709ac0344063851e01a2022c28b00d100461cd8010806715c40974019845a07aa006ca6b001a005e06f8006801b003401981fd002e05640ee8019000e005c0ac8195080206cc0dd815b02d201a2006c0330406005c006824b03aa02cc0ee839b080206940ca8b670922301a006c0190066137400b839f0972001c0d98021008a0034093809900bb0b1c034400d89ba0032022c00d013900ce05480170242081c0a9840101a606ac2488141032a074c052809517f6038200cc01703c6001c00b839f09720c1c08180b702fa115c0fa8111081a0064172831f099601c200bc39f036e005c0e6800708d20c1c5018401053a00c405b817d09a2113422b81ef03ee006401980c1008a05040a980a901a6038c0528156808b089c02240338b2202ec0194045806a08c42b08b250a820114077840f03b1011602281d5172e02ca022c32f081e039a01ac18b030a07b200bc17d03de07d405b81b70972005c26a8007060e07a200bc3f1036a006422b800680170d140344007802e001c23480130016094401a8c33098e02dc0588213008900d6234801304da11a40098251001602dc0588213006a0116022846f0285011654f846b153500d6234801304a2002c05b82130162023c2ae81cf151e146c10f400b800e11a4009825100c6133426383f1001629ac0be8267011e07d418f803504da073c28d821f15ce13b457282e700b900d62348013020a11a40098251001629ac0318473011e099c0be851b00d60112005c0a708d2004c12880b104da084c0e7851b006a002c04785ad043e2a3a01ac469002609b40e7851b00c611cc071841f031a00d2031c469002602ac13681cf0a36042c06d8062821711a4009825114d6099c10f8ae301b7101c03440ab88d2004c128808f03220634071800b014f078c003406b8a36107c20e80e3027e01ac01d40638162084c54d405184fa01a201ac0b104262a72003c0350216146c00380e308d2063420f801300a2087c2d68ae508e62eec0874051806a042c28d800701c611a40c6841f0026094453580d302ee014403483ad04b62c0a028c10b0a3611a4009825114d605dc0698035000e038c0c681af08e601a41fe8407021900d6234810b0a36054c0098251016e05dc055820b0225001e234810b0a36018c054801304a229ac005814101b6054c0bb8141014e034c034803500a2096c5518007144d044e05b80b1152211b455240638216146c234815302be004c1288141014a082c0478a91043e018c56e410b88d2004c082c1cf04d903f619f806881f7096c03440e980a201a206cc1410a22045206ac0db03b6050204fc0e900d102461228068801b065410e81dd03fe0032034c069027901ce214845708f901c625c83e5065501b61998b2c80d3004c04880fb01aa01cc28d801700d2060c04f815d00e201b405280e1164a158402d406981f6004c048820301aa01cc28d801703ae036403683ff00d205740c581ac81b3057407d80130122080c06c40d58026035207bc4eb01bf11a401840db83c2077c09040d983ae06140d640d58a220242031c0471656041461985d8803b169401d40158a36005a005c06309ca08b40cc84cf003a0054005858508c21112062cac109da2b12060c2030412038a04cc159024e0274204824a8063004c018810880f304cc04080850c3a00ec0ba406f85a202b40784031802600c202acb8d00a900c6018809880bf05c41a74031802e004c02f803100f2075c10c801300de058c5b48537164a15542b080c1030a062c0e883ff01ed030605281d70432004c0f3823103a207941a7406f8026027c0e8806f01b501e600980a500be075c10c8079174614dc59285550ac2030411881e50392081407e80da8183004c02f80c1031603da060c01300be01e405281d70432004c0c281d11666018c2c5839d0122093c0288bbf0452024c1998345061e0682037c18502d500c6009805f023a005c01884fd00de03040e1406f83ae004c049809503420e04200806f02c603dc1db8c0d030212ac53681d08183178c5b68013023a07fc0ca80a503ae0864060852d0aa6158c06281c902262f9a060c013023a07fc0ca80a503ae152431081a701d60f4406a8163013e03040e880db0ac22c9407040d583ae089460684ad09250306009809f02fa07440fb8359023e03da018c01300be04740ff8195014a075c10c80cf00f208ac1ce8ba3006214d429b8b2502c615241d785550ac207245f380c102262efa060c013012602540d08381165201bc24781a901ed005e009801702de094409a814b018203542b040c181b2042c02d8a6b01810356085814b164a03545b3401781b204d4101810b03ae004c128814b035a023c0c585f1002e037a0a2c5d70a7e))) (q (q (ReplayFast.packedGroup 6 0x2c9400dc017002614440148115172e006a013c5a30362120200ec001000d000e24f81048003037c00180c109ba004c16c80270a22000410d801d005e020c03d801b02620604169842306f60cbc02481cd005614d40c9820d02890076013800104360b6401080df0026000c01a800d0caa013400e8033065e03bc0ad815902f600dc098818108460dec07d856313b6061a019c0a1183e062200ec2d9000614e459285270ac200cc01b801d01ce0dfc04e401d8526007201bc0ef06fe0562019c0e506fe049a00ec0750736033c00680df09ba000c16282bf01f6065c16081228003009c16c802101be137400182c5006600d400e800d070219540f680010166031c0ec81070186092c1bd84230526033c58480fd03ba14d460c848d0bae0f2c04985b10b9a0b7412189de8067037c013851105b2008400180c109ba004c162820f005e020c1b4807b0036033c1bd84230526075c5b38535164a12342b082a10b622f9c032813b0caa0ebc0ca804e804f0b6401080df09ba000c16280d301c604fc0a9837b08460a4c067839b16ce029429a8537091a175c1e5852f0b62173416e824300d2123c1c0865506220c2406a806c804b062c017401d88be08b401a800300260b640408087015e05e409b8b45003a112c23c83db07ba2d242848505013e0d9c1af831101161324109820b1546014404789f0803b0b640018081010a021c057845f02f207cc116845f027200d40108b17070203540f180f501ae00e401280ef008603a45d840038006051c19680328007021c040808500662d1416c846908ea00740108003004e00ec02583330062082c01b80e900ae003e288800f02a5015e046806500c100de0a7824702a1000e23c82d9010e00cc5a280850102106c23a8435003a0084074846900620404001824f00c601ac02b834b00b600da02bc0e900ae0164030ca2d13d228dc28882bb0035015e055806901d228da00ec0350b822eac0808003048e0072013cbf1004d00de06980ab02ee03ec5224033810e084403382d9004203a403c80130066074405981d901520e6c0f0805704962c5c01a803680af07640008057177e024c04a80d70702069202bc0a503b100ce03382d9004203a405b8057141206140908b17006601a45064057816e019c16c802101d201e416280b900ae018458b80350066029c0388a1880af0b6401080b700ce03a405d8b17006a00cc04080568173061406980b902a5015e02b89e881770b6401080e9058a027404081590172279a05bc2d9004203a405b40b9830a04fc149816704fd02de0cf81e3175902d6111820f02a501660c28058807700ec01384790096027a055c08d01a6115405440a781520234069813f031e054a048c0a502a501c616c803500ca004c03880910a220682038c03500ca004c0384065833a024403d4057802601a402b80910335015e02b81a080b3031c04881a480570164288802a80b7061401b4059822a077408d40578a220672027c11b0a220482026c1bd075a30bc02b403580220b6400680b1042600841a68087006a03a44fb4035801603f40e04011809e004402c803500ca11f4240845b009900d602c80c9039a0034058803480b30034058820b006a006600c8417025100d600880df018213f400a800d00b202a401a810e80b3089c00880df0182003410984fd002a016401a80ab069a2a6202cc4dd02a606ac0bb80e301a60de416f817f00b1013e06a800d0162084c00880df09fa00540f18a91009e00d400c813701d204a404389f0809f06ac0bb812101da038a008c20b001a037c26e83ff009e13f400a80a7044e02c410980110356080c0c2810c802300440a980a102f6056c101818505be0e4c06689d30579004608380dd164a158402d8010814f029c054401182ee004409f40ab821a08c407083390ac215ec0bd40a7818606940ec80c713e602ca051c07301330d5407840718a22071a028ca25160a0144583406b9432286c0388a2080c7027c285806b00c602dc0288a4e80c7290c0318b1c80d7295c59080bb163d01a60d58091027d015601a80a902fe038a027c39700a9012606782da802b045400a81fb00d205040ea818103fa003408c80a30162084c0248a630916013a034c0210256001a00ac115004229bc084806903de07dc0a08591002901a6010805514de09b202ac2170c5e05b416c80550a950116288801a80830884152402796aa07bc2c240238046009c0f840378a2201da00fc01f156a01044fd8037157a045c55580bb014d007e02089fb006e2af40318abf098e00dc0228a8906362b1c02089fb157a018c55f8069156e0f5c0358ab907e6036c00f857515aa13342b98ac315822b1410a80f707da10441e684ed090613fc38580b480d7010403589fa808b011455f804113f600dc55e80bb064e2ae2022c04113f600dc0318abc808300dc55e8041157202640624041818a00dc55e804500822afa035c03701762af201bc06b006e04b401b8abf00d627ec02880a7968a2ae2035c037157e021c00f8103014e2adc1f58ab8806f02ac4fd808709a202ac4fd80bd1572007c0358ab706062b1401b8a7301722ad40dc81a3024902e605589fb017a2ae42688ab5017e007c0358ab7006e097c53980b915110316043801e817f02ac04389fa815702f455c808f156e00dc53980ab017e) (ReplayFast.packedGroup 4 0x5dc00181ab053e04840db80ad0152087c02f4003978a0d2c0f180028027007400b8013003614440c58185005e051c03b401b803a004c012841b000e007421d801b00b6005a00dc02100ce001c00080170406007401584f501d6006c29a85490bae08bc288806f00f6007c08d8195053e069c014c10b01260d9200fc0130052005c288822b036e2c5c0b089f30215007600e801e805700ac069401f802e036400f8b450066034c0a980a5000e00d454a8a9705660ad454f817314c500d6023807f165611fa015c045002d007e105801700562b74019808d0282054c10f80a51522098401a801f09ea140407c403581a6054c0a08ba30a6a175c27b80a5152202c41cc89d9178a06ac01a8a790c6a00e409f80e304aa0bbc2e64035812e03441e4803d0111007e079802d003d00ce1058017040600ca015c20b016a005c0f18035006e080c0154037802e02340a08153006e00e612381ab02a62e8c29b852f09ee033c05280d30732026c09f825500860bb407480ca806b001c0f1820b016a005c01a80d3011a05040a980e307322e8c067853509ee175c01c813f0b9a095424782dd0076010c177810b07020c440208b168087017453d403b82a602940498ad10b260bac0d540398c6a00de04980e9181500d600b80c1006702d4015c2310ac2)) (q (ReplayFast.packedGroup 3 0x3e16880a2801b002c0008003002201cc16880530aa20262005c0030012015423484fd001a00c410980b10416005406080e913de00fc547821f01fe043a004c00100120324001400980020064001c20b000e00040158013011a0e640a98141016a005c5d1853b0bc20024240847f000611341ed84fb0956134c19980e9001d002600e801b00aa082c00380010026054c0a0808d002e03a40078c0b0666002c0aa809302160b845e2838100120c2c2a581e3005a11c44fe401b8026050404681530416005c074800f1816002c01440038a76178429b85550a72150c29a85d7000205040488153090211fc20d844d072a) (q (ReplayFast.packedGroup 1 0x140018011001e12cc123849900260b8a006c00d0016000425d4013804e07c2006c00d00160004001801100e60b44029800f17ca07e40118027023d) (ReplayFast.packedGroup 0 0x7001a01f400580090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17932 : (runProg 6 (evenMask 217) (s17932,get4 s17932 0) p17932).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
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
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6261 := (m.poolC false [10, 39] [12] 0 0 (by decide))
  have Z6263 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h14 h20 h27 h64 h72 h78 h80 h88 h100 h103 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u76 := (R u80 (R u78 (R u72 Z814 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u84 := (R u20 Z989 20)
  have u91 := (R u27 Z1360 27)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s17932 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5285 u79 79) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1502 29),Z6797,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2617 113),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5540 u96 96),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1830,Z7240,Z1830,Z1830⟩,(R (R Z2892 u88 88) u128 128),(R (R Z4534 u96 96) u112 112)⟩,⟨⟨(R (R Z983 u84 84) u91 91),(R (R (R Z5712 u96 96) u100 100) u112 112),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z2162,(R Z7654 u88 88),Z2162,Z2162⟩,Z3237,Z4714⟩,⟨⟨Z1203,(R Z5809 u112 112),Z1203,Z1203⟩,(R u109 (R u78 Z2362 78) 109),Z3677,(R Z5028 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5306 u79 79) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 (R u27 Z1564 27) 29),(R Z6823 u88 88),(R u29 (R u27 Z1564 27) 29),(R u29 (R u27 Z1564 27) 29)⟩,Z2750,(R Z4228 u79 79)⟩,⟨⟨Z513,Z5573,Z513,Z513⟩,⟨Z1948,(R Z7341 u88 88),Z1948,Z1948⟩,(R u124 Z2985 124),(R (R Z4572 u100 100) u112 112)⟩,⟨⟨(R u20 Z1002 20),(R (R Z5731 u96 96) u103 103),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2211,Z7818,Z2211,Z2211⟩,(R u64 (R Z3285 u60 60) 64),(R (R Z4933 u76 76) u79 79)⟩,⟨⟨Z1316,(R Z5837 u103 103),Z1316,Z1316⟩,(R (R (R Z2433 u79 79) u103 103) u112 112),Z3724,(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5463 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6850,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2779,(R Z4352 u112 112)⟩,⟨⟨Z580,(R Z5607 u96 96),Z580,Z580⟩,⟨Z2001,(R Z7507 u88 88),Z2001,Z2001⟩,(R u124 Z3080 124),(R (R Z4630 u103 103) u112 112)⟩,⟨⟨Z1111,(R (R Z5753 u100 100) u103 103),Z1111,Z1111⟩,Z2253,Z3536,(R (R Z4974 u76 76) u112 112)⟩,⟨⟨(R u27 Z1368 27),Z5862,(R u27 Z1368 27),(R u27 Z1368 27)⟩,(R u113 Z2516 113),Z3773,(R Z5233 u79 79)⟩⟩,⟨⟨⟨(R u78 (R u72 Z284 72) 78),(R Z5502 u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R (R Z1812 u100 100) u103 103),Z7042,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,Z2828,(R Z4451 u112 112)⟩,⟨⟨Z750,(R Z5631 u103 103),Z750,Z750⟩,⟨(R u109 Z2110 109),(R Z7571 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u45 (R u29 Z3125 29) 45),Z4672⟩,⟨⟨Z1149,(R Z5784 u100 100),Z1149,Z1149⟩,(R u109 Z2314 109),Z3614,(R (R Z5006 u76 76) u96 96)⟩,⟨⟨(R u20 Z1430 20),Z6544,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u113 Z2556 113),Z3885,(R (R Z5264 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5290 u79 79) u103 103),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1509 29),(R Z6806 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R Z2649 u60 60),(R Z4119 u76 76)⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R Z5549 u100 100),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1834,(R Z7308 u88 88),Z1834,Z1834⟩,(R u113 Z2928 113),(R Z4539 u96 96)⟩,⟨⟨(R u20 Z990 20),(R (R Z5717 u96 96) u103 103),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2183,Z7699,Z2183,Z2183⟩,(R Z3261 u128 128),Z4720⟩,⟨⟨Z1210,Z5816,Z1210,Z1210⟩,Z2382,Z3684,(R (R Z5034 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5426 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u29 Z1568 29),Z6833,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2764,(R (R Z4235 u79 79) u112 112)⟩,⟨⟨(R u27 Z522 27),(R Z5580 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1972,Z7384,Z1972,Z1972⟩,Z2997,Z4595⟩,⟨⟨(R u20 Z1006 20),(R Z5736 u96 96),(R u20 Z1006 20),(R u20 Z1006 20)⟩,Z2236,Z3339,(R Z4957 u76 76)⟩,⟨⟨Z1329,Z5842,Z1329,Z1329⟩,(R Z2457 u16 16),Z3735,(R (R Z5211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5476 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1730,Z6854,Z1730,Z1730⟩,Z2783,(R Z4380 u96 96)⟩,⟨⟨(R Z588 u16 16),(R Z5615 u100 100),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z2032,Z7514,Z2032,Z2032⟩,(R u124 Z3088 124),(R Z4642 u103 103)⟩,⟨⟨Z1119,(R Z5760 u100 100),Z1119,Z1119⟩,(R Z2266 u60 60),Z3564,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u27 Z1381 27),Z5871,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u113 Z2521 113),Z3830,(R (R Z5239 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u78 (R u72 Z288 72) 78),Z5512,(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R Z1817 u103 103),(R Z7083 u88 88),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2840,Z4468⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5641,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2136,(R Z7576 u88 88),Z2136,Z2136⟩,(R u109 (R u93 Z3151 93) 109),Z4680⟩,⟨⟨Z1160,(R (R Z5791 u103 103) u112 112),Z1160,Z1160⟩,(R u109 Z2319 109),Z3618,(R (R Z5011 u76 76) u96 96)⟩,⟨⟨(R u29 Z1476 29),Z6738,(R u29 Z1476 29),(R u29 Z1476 29)⟩,Z2575,(R Z4062 u76 76),(R (R (R Z5269 u79 79) u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5296 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6810,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u49 Z2682 49),(R (R Z4210 u79 79) u96 96)⟩,⟨⟨(R Z455 u77 77),Z5557,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1871,(R Z7332 u88 88),Z1871,Z1871⟩,Z2965,(R Z4548 u96 96)⟩,⟨⟨(R u20 Z994 20),(R Z5721 u96 96),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z2187,Z7736,Z2187,Z2187⟩,(R u64 Z3268 64),Z4732⟩,⟨⟨(R u20 Z1219 20),(R Z5822 u103 103),(R u20 Z1219 20),(R u20 Z1219 20)⟩,(R u45 Z2386 45),Z3708,(R Z5041 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5441,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1627 u16 16),Z6841,(R Z1627 u16 16),(R Z1627 u16 16)⟩,Z2771,(R Z4246 u79 79)⟩,⟨⟨(R (R (R Z561 u76 76) u79 79) u91 91),(R (R Z5598 u96 96) u100 100),(R (R (R Z561 u76 76) u79 79) u91 91),(R (R (R Z561 u76 76) u79 79) u91 91)⟩,⟨Z1978,Z7495,Z1978,Z1978⟩,(R Z3020 u60 60),(R Z4602 u112 112)⟩,⟨⟨(R u29 Z1044 29),(R Z5741 u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,Z2241,Z3437,(R Z4964 u76 76)⟩,⟨⟨Z1343,Z5848,Z1343,Z1343⟩,(R u49 Z2505 49),Z3756,(R Z5218 u79 79)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z5487 u103 103),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z1760 u100 100),Z6865,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2797,Z4414⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5620 u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z2041,Z7531,Z2041,Z2041⟩,(R u124 Z3098 124),Z4651⟩,⟨⟨Z1140,(R (R Z5766 u100 100) u103 103),Z1140,Z1140⟩,(R u45 Z2298 45),Z3572,(R Z4985 u76 76)⟩,⟨⟨(R u27 (R u20 Z1415 20) 27),Z6193,(R u27 (R u20 Z1415 20) 27),(R u27 (R u20 Z1415 20) 27)⟩,(R u49 Z2531 49),Z3861,(R Z5245 u79 79)⟩⟩,⟨⟨⟨(R u78 Z293 78),Z5520,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1822,(R Z7112 u88 88),Z1822,Z1822⟩,Z2859,(R (R Z4521 u96 96) u103 103)⟩,⟨⟨Z927,(R Z5646 u112 112),Z927,Z927⟩,⟨Z2150,Z7598,Z2150,Z2150⟩,Z3183,(R Z4695 u112 112)⟩,⟨⟨Z1174,Z5796,Z1174,Z1174⟩,(R u45 Z2330 45),Z3642,(R (R (R Z5016 u76 76) u100 100) u112 112)⟩,⟨⟨(R u93 Z1485 93),Z6768,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2602 113),(R (R Z4080 u76 76) u96 96),(R (R Z5276 u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5301 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u29 (R u27 Z1554 27) 29),(R Z6819 u88 88),(R u29 (R u27 Z1554 27) 29),(R u29 (R u27 Z1554 27) 29)⟩,Z2731,(R Z4220 u79 79)⟩,⟨⟨(R u78 Z492 78),Z5568,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1920 u103 103),(R Z7336 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u124 Z2975 124),(R (R Z4560 u100 100) u103 103)⟩,⟨⟨(R u20 Z998 20),(R (R Z5726 u96 96) u103 103),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z2198,Z7769,Z2198,Z2198⟩,(R u64 Z3278 64),(R (R (R Z4929 u76 76) u79 79) u103 103)⟩,⟨⟨(R u93 Z1286 93),(R (R Z5828 u103 103) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,(R u45 Z2396 45),Z3715,(R Z5046 u76 76)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5458 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6845,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2775,(R Z4326 u96 96)⟩,⟨⟨Z568,(R Z5602 u96 96),Z568,Z568⟩,⟨Z1993,(R Z7503 u88 88),Z1993,Z1993⟩,(R u124 Z3031 124),Z4619⟩,⟨⟨Z1096,(R (R Z5746 u96 96) u112 112),Z1096,Z1096⟩,Z2246,Z3464,(R Z4970 u76 76)⟩,⟨⟨Z1357,(R Z5855 u112 112),Z1357,Z1357⟩,(R u113 Z2511 113),Z3762,(R Z5226 u79 79)⟩⟩,⟨⟨⟨Z247,Z5495,Z247,Z247⟩,⟨Z1765,Z6871,Z1765,Z1765⟩,Z2817,(R Z4427 u96 96)⟩,⟨⟨(R Z745 u16 16),(R Z5626 u103 103),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u72 Z2072 72),Z7543,(R u72 Z2072 72),(R u72 Z2072 72)⟩,(R (R u124 Z3103 124) u128 128),Z4659⟩,⟨⟨(R Z1145 u88 88),(R (R Z5774 u100 100) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R u45 Z2306 45),Z3589,(R (R (R Z5002 u76 76) u96 96) u100 100)⟩,⟨⟨(R u27 (R u20 Z1421 20) 27),(R Z6449 u88 88),(R u27 (R u20 Z1421 20) 27),(R u27 (R u20 Z1421 20) 27)⟩,(R u113 Z2552 113),Z3875,(R (R (R Z5260 u79 79) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z5535 u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1826,(R Z7227 u88 88),Z1826,Z1826⟩,Z2878,(R Z4527 u96 96)⟩,⟨⟨(R Z933 u84 84),(R (R Z5708 u96 96) u100 100),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z2158,(R Z7641 u88 88),Z2158,Z2158⟩,(R Z3208 u128 128),(R Z4704 u112 112)⟩,⟨⟨(R Z1197 u88 88),Z5803,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u45 Z2335 45),Z3671,(R Z5022 u76 76)⟩,⟨⟨(R u93 Z1493 93),Z6793,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2613 113),(R Z4095 u76 76),(R (R Z5280 u79 79) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5286 u79 79) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1504 29),Z6798,(R u29 Z1504 29),(R u29 Z1504 29)⟩,Z2626,(R Z4108 u76 76)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5541 u96 96),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1831,Z7242,Z1831,Z1831⟩,(R u49 Z2895 49),(R (R Z4535 u96 96) u112 112)⟩,⟨⟨(R (R Z984 u84 84) u91 91),(R (R Z5713 u96 96) u100 100),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z2176,(R Z7655 u88 88),Z2176,Z2176⟩,(R Z3258 u128 128),Z4715⟩,⟨⟨Z1205,(R Z5810 u112 112),Z1205,Z1205⟩,(R u109 Z2363 109),Z3679,(R (R Z5030 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5308 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u29 (R u27 Z1565 27) 29),(R Z6826 u88 88),(R u29 (R u27 Z1565 27) 29),(R u29 (R u27 Z1565 27) 29)⟩,Z2754,(R Z4231 u79 79)⟩,⟨⟨Z517,Z5575,Z517,Z517⟩,⟨Z1962,Z7344,Z1962,Z1962⟩,(R u124 Z2986 124),(R Z4584 u100 100)⟩,⟨⟨(R u20 Z1003 20),(R Z5732 u96 96),(R u20 Z1003 20),(R u20 Z1003 20)⟩,Z2212,Z3325,(R (R Z4935 u76 76) u79 79)⟩,⟨⟨Z1323,(R Z5838 u112 112),Z1323,Z1323⟩,(R u64 Z2443 64),Z3726,(R Z5053 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5468 u100 100) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1712,Z6851,Z1712,Z1712⟩,Z2780,Z4366⟩,⟨⟨Z585,(R Z5608 u100 100),Z585,Z585⟩,⟨Z2003,(R Z7508 u88 88),Z2003,Z2003⟩,(R u124 Z3081 124),(R (R Z4631 u103 103) u112 112)⟩,⟨⟨Z1114,(R Z5754 u100 100),Z1114,Z1114⟩,Z2255,Z3540,(R Z4975 u76 76)⟩,⟨⟨(R u27 Z1369 27),(R Z5864 u112 112),(R u27 Z1369 27),(R u27 Z1369 27)⟩,(R u113 Z2517 113),Z3799,(R Z5234 u79 79)⟩⟩,⟨⟨⟨(R u72 Z285 72),Z5504,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z7056 u88 88),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,Z2831,(R Z4452 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5633 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z2115 109),(R Z7572 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4675 u112 112)⟩,⟨⟨Z1151,(R Z5785 u100 100),Z1151,Z1151⟩,(R u109 Z2315 109),Z3615,(R (R (R Z5007 u76 76) u96 96) u112 112)⟩,⟨⟨(R (R (R (R Z1460 u76 76) u84 84) u91 91) u96 96),Z6576,(R (R (R (R Z1460 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1460 u76 76) u84 84) u91 91) u96 96)⟩,(R u113 Z2557 113),Z3888,(R (R Z5266 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5291 u79 79) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1531 93),Z6807,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u124 Z2659 124),(R Z4120 u76 76)⟩,⟨⟨(R u65 Z434 65),(R Z5550 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1835,Z7310,Z1835,Z1835⟩,(R u113 Z2934 113),(R Z4540 u96 96)⟩,⟨⟨(R u20 Z991 20),(R Z5718 u96 96),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z2184,Z7733,Z2184,Z2184⟩,Z3263,Z4729⟩,⟨⟨(R u20 Z1212 20),(R Z5817 u103 103),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2383 45),Z3688,(R (R Z5035 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5432 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1569 29),Z6836,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2768,(R (R Z4236 u79 79) u112 112)⟩,⟨⟨(R u27 Z531 27),Z5582,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1973,(R Z7489 u88 88),Z1973,Z1973⟩,Z2999,Z4596⟩,⟨⟨(R u20 Z1007 20),(R Z5737 u96 96),(R u20 Z1007 20),(R u20 Z1007 20)⟩,Z2238,Z3352,(R Z4960 u76 76)⟩,⟨⟨Z1330,(R Z5843 u112 112),Z1330,Z1330⟩,(R u49 Z2490 49),Z3737,(R Z5213 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5479,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1736,Z6856,Z1736,Z1736⟩,Z2785,(R Z4402 u112 112)⟩,⟨⟨(R Z590 u16 16),(R Z5617 u103 103),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z2033,Z7516,Z2033,Z2033⟩,(R u124 Z3092 124),(R Z4643 u103 103)⟩,⟨⟨Z1120,(R (R Z5761 u100 100) u103 103),Z1120,Z1120⟩,(R u124 Z2271 124),Z3566,(R Z4982 u76 76)⟩,⟨⟨(R u27 Z1383 27),Z5992,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u49 Z2524 49),Z3843,(R Z5240 u79 79)⟩⟩,⟨⟨⟨(R u72 Z289 72),(R Z5516 u112 112),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1819,Z7087,Z1819,Z1819⟩,(R u64 Z2845 64),(R (R Z4516 u96 96) u100 100)⟩,⟨⟨Z883,Z5642,Z883,Z883⟩,⟨Z2139,Z7582,Z2139,Z2139⟩,Z3158,Z4687⟩,⟨⟨Z1169,(R Z5792 u103 103),Z1169,Z1169⟩,(R u109 Z2322 109),Z3619,(R (R Z5012 u76 76) u100 100)⟩,⟨⟨(R u29 Z1477 29),Z6742,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2578 49),(R Z4070 u76 76),(R (R Z5270 u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5297 u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1535 93),Z6812,(R u93 Z1535 93),(R u93 Z1535 93)⟩,Z2705,(R (R Z4211 u79 79) u96 96)⟩,⟨⟨Z459,Z5558,Z459,Z459⟩,⟨(R u45 Z1873 45),(R Z7333 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R Z2967 u60 60),(R Z4550 u96 96)⟩,⟨⟨(R u20 Z995 20),(R Z5723 u96 96),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z2188,Z7741,Z2188,Z2188⟩,(R u64 Z3272 64),(R (R (R Z4926 u76 76) u79 79) u96 96)⟩,⟨⟨Z1254,(R (R Z5823 u103 103) u112 112),Z1254,Z1254⟩,(R u45 Z2393 45),Z3710,(R (R Z5042 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5455 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6842,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2772,(R Z4247 u79 79)⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z5599 u96 96),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1983,Z7498,Z1983,Z1983⟩,(R u124 Z3026 124),(R Z4603 u112 112)⟩,⟨⟨(R u93 Z1070 93),(R Z5742 u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,Z2242,Z3460,(R Z4966 u76 76)⟩,⟨⟨Z1353,Z5849,Z1353,Z1353⟩,(R u113 Z2506 113),Z3758,(R Z5220 u79 79)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z5489 u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1761 u100 100),Z6866,(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2802,Z4415⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5621,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z2044,Z7539,Z2044,Z2044⟩,(R (R u124 Z3099 124) u128 128),Z4652⟩,⟨⟨(R Z1142 u88 88),(R (R Z5767 u100 100) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R u45 Z2299 45),Z3574,(R (R Z4986 u76 76) u112 112)⟩,⟨⟨(R u27 Z1416 27),(R Z6245 u88 88),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u113 Z2549 113),Z3866,(R Z5246 u79 79)⟩⟩,⟨⟨⟨Z314,(R (R Z5532 u96 96) u100 100),Z314,Z314⟩,⟨Z1823,(R Z7203 u88 88),Z1823,Z1823⟩,Z2867,(R (R Z4522 u96 96) u103 103)⟩,⟨⟨(R Z930 u84 84),Z5648,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z2152,(R Z7637 u88 88),Z2152,Z2152⟩,(R Z3205 u128 128),(R Z4696 u112 112)⟩,⟨⟨Z1193,Z5798,Z1193,Z1193⟩,(R u45 Z2331 45),Z3644,(R (R Z5019 u76 76) u100 100)⟩,⟨⟨(R u93 Z1486 93),Z6769,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2604 113),(R (R Z4084 u76 76) u100 100),(R (R Z5277 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5302 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u29 Z1555 29),(R Z6820 u88 88),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2734,(R (R Z4223 u79 79) u103 103)⟩,⟨⟨(R u78 Z503 78),Z5570,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1924,(R Z7337 u88 88),Z1924,Z1924⟩,(R u124 Z2976 124),(R Z4564 u100 100)⟩,⟨⟨(R u20 Z999 20),(R (R (R Z5727 u96 96) u103 103) u112 112),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2199,Z7776,Z2199,Z2199⟩,(R u64 Z3279 64),(R (R Z4930 u76 76) u79 79)⟩,⟨⟨(R u93 Z1287 93),(R (R Z5830 u103 103) u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,(R u45 Z2397 45),Z3716,(R (R Z5047 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5459 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6846,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2776,(R Z4330 u100 100)⟩,⟨⟨Z569,(R (R Z5603 u96 96) u112 112),Z569,Z569⟩,⟨Z1996,(R Z7504 u88 88),Z1996,Z1996⟩,(R u124 Z3033 124),Z4620⟩,⟨⟨Z1098,(R Z5748 u96 96),Z1098,Z1098⟩,Z2247,Z3465,(R (R Z4971 u76 76) u103 103)⟩,⟨⟨Z1358,(R Z5856 u112 112),Z1358,Z1358⟩,(R u113 Z2512 113),Z3763,(R Z5229 u79 79)⟩⟩,⟨⟨⟨(R u78 (R u72 Z275 72) 78),Z5497,(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1770,Z6948,Z1770,Z1770⟩,Z2818,(R Z4428 u96 96)⟩,⟨⟨(R Z746 u16 16),(R (R Z5627 u103 103) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z2077 u100 100) u103 103) u112 112),Z7544,(R (R (R Z2077 u100 100) u103 103) u112 112),(R (R (R Z2077 u100 100) u103 103) u112 112)⟩,(R (R u124 Z3104 124) u128 128),Z4660⟩,⟨⟨Z1146,(R Z5777 u100 100),Z1146,Z1146⟩,(R u45 Z2308 45),Z3591,(R (R Z5003 u76 76) u96 96)⟩,⟨⟨(R u20 Z1424 20),(R Z6457 u88 88),(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u113 Z2553 113),Z3877,(R (R Z5261 u79 79) u96 96)⟩⟩,⟨⟨⟨(R (R Z352 u79 79) u103 103),(R Z5536 u96 96),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1827,(R Z7230 u88 88),Z1827,Z1827⟩,(R (R Z2888 u88 88) u128 128),(R Z4528 u96 96)⟩,⟨⟨Z934,(R (R (R Z5709 u96 96) u100 100) u103 103),Z934,Z934⟩,⟨Z2159,(R Z7643 u88 88),Z2159,Z2159⟩,Z3209,(R Z4706 u112 112)⟩,⟨⟨(R Z1198 u88 88),Z5805,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u45 Z2337 45),Z3672,(R (R Z5024 u76 76) u112 112)⟩,⟨⟨(R u93 Z1497 93),(R Z6794 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2614 113),(R Z4099 u76 76),(R Z5281 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5287 u79 79) u103 103) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1505 29),Z6800,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2628,(R Z4115 u76 76)⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R Z5544 u100 100),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1832,Z7249,Z1832,Z1832⟩,(R u113 Z2921 113),(R (R Z4536 u96 96) u112 112)⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R (R Z5715 u96 96) u100 100),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z2177,Z7688,Z2177,Z2177⟩,(R Z3259 u128 128),Z4716⟩,⟨⟨(R u20 Z1206 20),Z5812,(R u20 Z1206 20),(R u20 Z1206 20)⟩,(R u109 (R u78 Z2364 78) 109),Z3680,(R (R (R Z5031 u76 76) u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5309 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u29 (R u27 Z1566 27) 29),Z6829,(R u29 (R u27 Z1566 27) 29),(R u29 (R u27 Z1566 27) 29)⟩,Z2762,(R Z4232 u79 79)⟩,⟨⟨(R u27 Z518 27),(R Z5577 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1969,Z7349,Z1969,Z1969⟩,(R u124 Z2987 124),(R Z4587 u100 100)⟩,⟨⟨(R u20 Z1004 20),(R (R Z5733 u96 96) u112 112),(R u20 Z1004 20),(R u20 Z1004 20)⟩,Z2214,Z3333,(R (R Z4936 u76 76) u79 79)⟩,⟨⟨Z1327,Z5839,Z1327,Z1327⟩,(R u64 Z2447 64),Z3729,(R Z5056 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5471 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1723,Z6852,Z1723,Z1723⟩,Z2781,(R Z4378 u96 96)⟩,⟨⟨(R Z586 u16 16),(R (R Z5609 u100 100) u103 103),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z2030,(R Z7509 u88 88),Z2030,Z2030⟩,(R u124 Z3086 124),(R (R Z4632 u103 103) u112 112)⟩,⟨⟨Z1117,(R Z5757 u100 100),Z1117,Z1117⟩,Z2257,Z3542,(R Z4977 u76 76)⟩,⟨⟨(R u27 Z1370 27),(R Z5865 u112 112),(R u27 Z1370 27),(R u27 Z1370 27)⟩,(R u113 Z2518 113),Z3803,(R (R Z5236 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u72 Z286 72),Z5508,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R (R Z1814 u100 100) u103 103),Z7057,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,(R Z2834 u103 103),Z4456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5638 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2121 109),(R Z7573 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4676 u112 112)⟩,⟨⟨Z1154,(R Z5788 u100 100),Z1154,Z1154⟩,(R u109 Z2316 109),Z3616,(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R u29 Z1469 29),Z6735,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u113 Z2558 113),(R (R Z4055 u76 76) u79 79),(R (R Z5267 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5293 u79 79) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6808,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u124 Z2665 124),(R Z4199 u79 79)⟩,⟨⟨(R u65 Z440 65),Z5552,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1836,Z7312,Z1836,Z1836⟩,Z2942,(R Z4546 u96 96)⟩,⟨⟨(R u20 Z992 20),(R Z5719 u96 96),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z2185,Z7734,Z2185,Z2185⟩,(R u64 Z3266 64),Z4730⟩,⟨⟨(R u20 Z1214 20),(R Z5819 u103 103),(R u20 Z1214 20),(R u20 Z1214 20)⟩,(R u45 Z2384 45),Z3689,(R (R Z5037 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5434,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1594 93),Z6839,(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2769,(R Z4239 u79 79)⟩,⟨⟨(R (R (R Z559 u76 76) u79 79) u91 91),Z5583,(R (R (R Z559 u76 76) u79 79) u91 91),(R (R (R Z559 u76 76) u79 79) u91 91)⟩,⟨Z1974,Z7490,Z1974,Z1974⟩,(R u27 Z3015 27),Z4599⟩,⟨⟨(R u20 Z1008 20),(R (R Z5738 u96 96) u112 112),(R u20 Z1008 20),(R u20 Z1008 20)⟩,Z2239,Z3433,(R (R Z4961 u76 76) u112 112)⟩,⟨⟨Z1331,(R Z5845 u112 112),Z1331,Z1331⟩,(R u49 Z2492 49),Z3738,(R Z5216 u79 79)⟩⟩,⟨⟨⟨Z139,(R (R Z5483 u103 103) u112 112),Z139,Z139⟩,⟨Z1755,Z6863,Z1755,Z1755⟩,Z2787,(R Z4403 u112 112)⟩,⟨⟨(R Z591 u16 16),Z5618,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z2035,Z7517,Z2035,Z2035⟩,(R u124 Z3093 124),(R Z4644 u103 103)⟩,⟨⟨Z1121,(R (R (R Z5763 u100 100) u103 103) u112 112),Z1121,Z1121⟩,(R (R (R Z2290 u76 76) u100 100) u112 112),Z3569,(R (R Z4983 u76 76) u103 103)⟩,⟨⟨Z1413,Z5996,Z1413,Z1413⟩,(R u49 Z2527 49),Z3852,(R (R Z5242 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u78 Z290 78),Z5517,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1820,(R Z7095 u88 88),Z1820,Z1820⟩,(R u64 Z2849 64),(R Z4518 u96 96)⟩,⟨⟨(R u20 Z894 20),(R Z5643 u112 112),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z2140,Z7588,Z2140,Z2140⟩,(R u64 Z3169 64),Z4688⟩,⟨⟨Z1170,(R Z5794 u103 103),Z1170,Z1170⟩,(R u109 (R Z2328 u77 77) 109),Z3620,(R (R (R Z5013 u76 76) u100 100) u103 103)⟩,⟨⟨(R u29 Z1483 29),(R Z6752 u88 88),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2586 49),(R (R Z4078 u76 76) u96 96),(R (R (R Z5272 u79 79) u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5298 u79 79) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z6815,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,(R u113 Z2708 113),(R (R Z4212 u79 79) u96 96)⟩,⟨⟨Z475,(R (R Z5561 u103 103) u112 112),Z475,Z475⟩,⟨(R u109 Z1905 109),(R Z7334 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2970 u60 60),(R Z4551 u96 96)⟩,⟨⟨(R u20 Z996 20),(R Z5724 u96 96),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z2189,Z7743,Z2189,Z2189⟩,(R u64 Z3273 64),(R (R (R Z4927 u76 76) u79 79) u100 100)⟩,⟨⟨(R u29 (R u27 Z1255 27) 29),(R Z5824 u103 103),(R u29 (R u27 Z1255 27) 29),(R u29 (R u27 Z1255 27) 29)⟩,(R u45 Z2394 45),Z3712,(R Z5043 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R Z5456 u96 96) u103 103),Z88,Z88⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6843,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2773,(R Z4248 u79 79)⟩,⟨⟨(R (R (R Z563 u76 76) u79 79) u91 91),(R (R Z5600 u96 96) u103 103),(R (R (R Z563 u76 76) u79 79) u91 91),(R (R (R Z563 u76 76) u79 79) u91 91)⟩,⟨Z1984,(R Z7501 u88 88),Z1984,Z1984⟩,(R u124 Z3028 124),(R Z4604 u112 112)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5743 u96 96) u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,Z2243,Z3462,(R (R Z4968 u76 76) u96 96)⟩,⟨⟨Z1355,Z5852,Z1355,Z1355⟩,(R u113 Z2509 113),Z3759,(R Z5221 u79 79)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z5492,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1762 u100 100),Z6867,(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2807,Z4416⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z5623,(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z2047,Z7540,Z2047,Z2047⟩,(R (R u124 Z3100 124) u128 128),(R Z4655 u112 112)⟩,⟨⟨(R Z1143 u88 88),(R Z5768 u100 100),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R u45 Z2302 45),Z3575,(R Z4987 u76 76)⟩,⟨⟨(R u27 (R u20 Z1418 20) 27),Z6261,(R u27 (R u20 Z1418 20) 27),(R u27 (R u20 Z1418 20) 27)⟩,(R u113 Z2550 113),Z3868,(R (R (R Z5258 u79 79) u96 96) u100 100)⟩⟩,⟨⟨⟨Z320,(R Z5533 u96 96),Z320,Z320⟩,⟨Z1824,Z7207,Z1824,Z1824⟩,Z2869,(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R Z931 u84 84),Z5649,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z2156,(R Z7638 u88 88),Z2156,Z2156⟩,(R Z3206 u128 128),(R Z4702 u112 112)⟩,⟨⟨(R Z1195 u88 88),Z5800,(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u45 Z2332 45),Z3647,(R (R Z5020 u76 76) u100 100)⟩,⟨⟨(R u93 Z1489 93),Z6770,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2605 113),(R Z4088 u76 76),(R Z5278 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5303 u79 79) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u29 Z1556 29),(R Z6821 u88 88),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2748,(R (R Z4224 u79 79) u103 103)⟩,⟨⟨(R u78 Z504 78),Z5571,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1945,(R Z7338 u88 88),Z1945,Z1945⟩,(R u124 Z2983 124),(R Z4568 u100 100)⟩,⟨⟨(R u20 Z1000 20),(R (R Z5728 u96 96) u103 103),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z2205,Z7777,Z2205,Z2205⟩,(R u64 Z3280 64),(R (R Z4931 u76 76) u79 79)⟩,⟨⟨(R Z1304 u91 91),(R (R Z5831 u103 103) u112 112),(R Z1304 u91 91),(R Z1304 u91 91)⟩,(R u45 Z2398 45),Z3718,(R (R Z5049 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5460 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z2777,(R Z4350 u112 112)⟩,⟨⟨Z574,(R Z5604 u96 96),Z574,Z574⟩,⟨Z1998,(R Z7505 u88 88),Z1998,Z1998⟩,Z3037,(R Z4627 u103 103)⟩,⟨⟨Z1107,(R Z5749 u96 96),Z1107,Z1107⟩,Z2249,Z3467,(R Z4972 u76 76)⟩,⟨⟨Z1359,Z5858,Z1359,Z1359⟩,(R u113 Z2513 113),Z3764,(R (R Z5230 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u72 Z276 72),(R Z5499 u112 112),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1788,(R Z6971 u88 88),Z1788,Z1788⟩,Z2820,Z4436⟩,⟨⟨(R Z747 u16 16),(R Z5628 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2083,(R Z7567 u88 88),Z2083,Z2083⟩,(R u45 (R u29 Z3115 29) 45),Z4667⟩,⟨⟨(R Z1147 u88 88),(R (R Z5781 u100 100) u112 112),(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R u45 Z2312 45),Z3595,(R (R (R Z5004 u76 76) u96 96) u103 103)⟩,⟨⟨Z1425,Z6535,Z1425,Z1425⟩,(R u113 Z2554 113),Z3881,(R (R Z5262 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z5537 u96 96) u112 112),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1828,(R Z7233 u88 88),Z1828,Z1828⟩,(R (R Z2890 u88 88) u128 128),(R Z4531 u96 96)⟩,⟨⟨Z936,(R (R Z5710 u96 96) u100 100),Z936,Z936⟩,⟨Z2160,(R Z7645 u88 88),Z2160,Z2160⟩,Z3211,(R Z4707 u112 112)⟩,⟨⟨(R Z1199 u88 88),Z5806,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u109 Z2360 109),Z3674,(R Z5025 u76 76)⟩,⟨⟨(R u93 (R Z1499 u77 77) 93),Z6795,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u113 Z2615 113),(R Z4100 u76 76),(R Z5283 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5288 u79 79) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1507 29),Z6803,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u20 Z2647 20),(R Z4116 u76 76)⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5546 u100 100) u112 112),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1833,Z7265,Z1833,Z1833⟩,(R u113 Z2927 113),(R Z4538 u96 96)⟩,⟨⟨(R Z988 u91 91),(R (R Z5716 u96 96) u100 100),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z2182,Z7691,Z2182,Z2182⟩,(R Z3260 u128 128),Z4719⟩,⟨⟨(R u20 Z1208 20),Z5813,(R u20 Z1208 20),(R u20 Z1208 20)⟩,(R u109 (R u78 Z2365 78) 109),Z3682,(R (R Z5032 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5312 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u29 Z1567 29),Z6830,(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2763,(R (R Z4234 u79 79) u112 112)⟩,⟨⟨Z519,(R Z5579 u112 112),Z519,Z519⟩,⟨Z1971,Z7363,Z1971,Z1971⟩,(R u124 Z2988 124),(R Z4592 u103 103)⟩,⟨⟨(R u20 Z1005 20),(R Z5734 u96 96),(R u20 Z1005 20),(R u20 Z1005 20)⟩,Z2224,Z3335,(R (R Z4955 u76 76) u96 96)⟩,⟨⟨Z1328,Z5841,Z1328,Z1328⟩,(R u64 Z2452 64),Z3733,(R Z5208 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5474,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1729,Z6853,Z1729,Z1729⟩,Z2782,(R Z4379 u96 96)⟩,⟨⟨(R Z587 u16 16),(R (R Z5612 u100 100) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z2031,(R Z7510 u88 88),Z2031,Z2031⟩,(R u124 Z3087 124),(R Z4636 u103 103)⟩,⟨⟨Z1118,(R Z5759 u100 100),Z1118,Z1118⟩,Z2260,Z3563,(R Z4978 u76 76)⟩,⟨⟨(R u27 Z1380 27),(R Z5868 u112 112),(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u113 Z2519 113),Z3823,(R Z5238 u79 79)⟩⟩,⟨⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5510 u96 96),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R Z1815 u100 100),Z7059,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R Z2836 u103 103),Z4462⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5639,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2122 109),(R Z7575 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4679⟩,⟨⟨Z1155,(R Z5789 u103 103),Z1155,Z1155⟩,(R u109 Z2318 109),Z3617,(R (R Z5010 u76 76) u96 96)⟩,⟨⟨(R u29 Z1470 29),(R Z6736 u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,Z2574,(R (R Z4056 u76 76) u79 79),(R (R Z5268 u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5294 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1533 93),Z6809,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R (R Z2677 u84 84) u100 100),(R Z4204 u79 79)⟩,⟨⟨(R u65 Z441 65),(R Z5554 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1838,(R Z7320 u88 88),Z1838,Z1838⟩,Z2946,(R Z4547 u96 96)⟩,⟨⟨(R u20 Z993 20),(R (R Z5720 u96 96) u112 112),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z2186,Z7735,Z2186,Z2186⟩,(R u64 Z3267 64),Z4731⟩,⟨⟨Z1216,(R Z5821 u103 103),Z1216,Z1216⟩,(R u45 Z2385 45),Z3707,(R Z5040 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5438 u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u64 Z1624 64),Z6840,(R u64 Z1624 64),(R u64 Z1624 64)⟩,Z2770,(R Z4240 u79 79)⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5586,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨Z1976,Z7493,Z1976,Z1976⟩,(R u27 Z3018 27),Z4600⟩,⟨⟨(R u20 Z1009 20),(R Z5739 u96 96),(R u20 Z1009 20),(R u20 Z1009 20)⟩,Z2240,Z3434,(R Z4962 u76 76)⟩,⟨⟨Z1333,(R Z5846 u112 112),Z1333,Z1333⟩,(R u49 Z2496 49),Z3741,(R (R Z5217 u79 79) u112 112)⟩⟩,⟨⟨⟨Z141,(R Z5486 u103 103),Z141,Z141⟩,⟨(R Z1759 u100 100),Z6864,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2795,(R Z4404 u112 112)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5619,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z2038,Z7523,Z2038,Z2038⟩,(R u124 Z3094 124),(R Z4648 u103 103)⟩,⟨⟨Z1139,(R (R Z5764 u100 100) u103 103),Z1139,Z1139⟩,(R u45 Z2297 45),Z3570,(R Z4984 u76 76)⟩,⟨⟨(R u27 Z1414 27),Z6004,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u49 Z2530 49),Z3856,(R Z5243 u79 79)⟩⟩,⟨⟨⟨(R u78 Z291 78),Z5519,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1821,Z7101,Z1821,Z1821⟩,(R u64 Z2858 64),(R Z4520 u96 96)⟩,⟨⟨Z926,(R Z5645 u112 112),Z926,Z926⟩,⟨Z2146,Z7590,Z2146,Z2146⟩,(R u64 Z3170 64),(R Z4694 u112 112)⟩,⟨⟨Z1172,(R Z5795 u103 103),Z1172,Z1172⟩,Z2329,Z3633,(R (R Z5015 u76 76) u100 100)⟩,⟨⟨(R u93 Z1484 93),(R Z6767 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 Z2589 49),(R (R Z4079 u76 76) u96 96),(R (R Z5275 u79 79) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5299 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1553,(R Z6818 u88 88),Z1553,Z1553⟩,(R u113 Z2714 113),(R Z4219 u79 79)⟩,⟨⟨(R u78 Z491 78),(R Z5567 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u109 Z1906 109),(R Z7335 u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u124 Z2973 124),(R Z4552 u96 96)⟩,⟨⟨(R u20 Z997 20),(R (R Z5725 u96 96) u103 103),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z2197,Z7748,Z2197,Z2197⟩,(R u64 Z3274 64),(R (R Z4928 u76 76) u79 79)⟩,⟨⟨(R u29 Z1261 29),(R Z5826 u103 103),(R u29 Z1261 29),(R u29 Z1261 29)⟩,(R u45 Z2395 45),Z3713,(R Z5045 u76 76)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5457 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6844,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2774,Z4314⟩,⟨⟨(R (R Z564 u79 79) u91 91),(R Z5601 u96 96),(R (R Z564 u79 79) u91 91),(R (R Z564 u79 79) u91 91)⟩,⟨Z1990,(R Z7502 u88 88),Z1990,Z1990⟩,(R u124 Z3030 124),Z4616⟩,⟨⟨(R u93 Z1083 93),(R (R Z5745 u96 96) u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,Z2244,Z3463,(R (R Z4969 u76 76) u100 100)⟩,⟨⟨Z1356,(R Z5853 u112 112),Z1356,Z1356⟩,(R u113 Z2510 113),Z3760,(R (R Z5224 u79 79) u96 96)⟩⟩,⟨⟨⟨(R Z244 u77 77),(R Z5494 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1763,Z6869,Z1763,Z1763⟩,Z2815,(R Z4426 u96 96)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z5624,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R Z2055 u8 8),Z7542,(R Z2055 u8 8),(R Z2055 u8 8)⟩,(R (R u124 Z3101 124) u128 128),(R Z4656 u112 112)⟩,⟨⟨(R Z1144 u88 88),(R Z5773 u100 100),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2304 45),Z3579,(R Z4989 u76 76)⟩,⟨⟨(R u27 Z1419 27),Z6263,(R u27 Z1419 27),(R u27 Z1419 27)⟩,(R u113 Z2551 113),Z3874,(R (R Z5259 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u72 Z329 72),(R (R Z5534 u96 96) u103 103),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1825,(R Z7215 u88 88),Z1825,Z1825⟩,Z2872,(R (R Z4524 u96 96) u103 103)⟩,⟨⟨(R Z932 u84 84),Z5652,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2157,(R Z7640 u88 88),Z2157,Z2157⟩,(R Z3207 u128 128),(R Z4703 u112 112)⟩,⟨⟨(R Z1196 u88 88),Z5801,(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u45 Z2334 45),Z3649,(R (R Z5021 u76 76) u103 103)⟩,⟨⟨(R u93 Z1490 93),Z6772,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2612 113),(R (R Z4092 u76 76) u103 103),(R Z5279 u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5305 u79 79) u112 112),Z35,Z35⟩,⟨(R u29 Z1557 29),(R Z6822 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2749,(R Z4227 u79 79)⟩,⟨⟨(R Z509 u76 76),(R Z5572 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1946,(R Z7339 u88 88),Z1946,Z1946⟩,(R u124 Z2984 124),(R (R Z4571 u100 100) u112 112)⟩,⟨⟨(R u20 Z1001 20),(R (R Z5730 u96 96) u103 103),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z2209,Z7782,Z2209,Z2209⟩,(R u64 Z3284 64),(R (R (R Z4932 u76 76) u79 79) u112 112)⟩,⟨⟨Z1307,(R Z5833 u103 103),Z1307,Z1307⟩,(R u109 Z2420 109),Z3719,(R (R Z5050 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5462 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6849,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2778,(R Z4351 u112 112)⟩,⟨⟨Z579,(R Z5606 u96 96),Z579,Z579⟩,⟨Z1999,(R Z7506 u88 88),Z1999,Z1999⟩,Z3042,(R Z4628 u103 103)⟩,⟨⟨Z1108,(R Z5752 u96 96),Z1108,Z1108⟩,Z2251,Z3528,(R Z4973 u76 76)⟩,⟨⟨(R u27 Z1364 27),Z5859,(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u113 Z2514 113),Z3767,(R Z5231 u79 79)⟩⟩,⟨⟨⟨(R u72 Z277 72),(R Z5501 u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1789,Z6987,Z1789,Z1789⟩,Z2822,(R Z4450 u112 112)⟩,⟨⟨(R Z748 u16 16),(R Z5630 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u45 Z2084 45),(R Z7570 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u45 (R u29 Z3121 29) 45),Z4671⟩,⟨⟨Z1148,(R (R Z5782 u100 100) u112 112),Z1148,Z1148⟩,(R u109 Z2313 109),Z3596,(R (R Z5005 u76 76) u96 96)⟩,⟨⟨(R u20 Z1427 20),Z6536,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u113 Z2555 113),Z3884,(R (R (R Z5263 u79 79) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5538 u96 96),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1829,Z7239,Z1829,Z1829⟩,(R (R Z2891 u88 88) u128 128),(R Z4532 u96 96)⟩,⟨⟨(R u27 (R u20 Z941 20) 27),(R (R Z5711 u96 96) u100 100),(R u27 (R u20 Z941 20) 27),(R u27 (R u20 Z941 20) 27)⟩,⟨Z2161,(R Z7653 u88 88),Z2161,Z2161⟩,(R u64 Z3216 64),(R Z4708 u112 112)⟩,⟨⟨(R u20 Z1202 20),(R Z5807 u112 112),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2361 109),Z3675,(R Z5027 u76 76)⟩,⟨⟨(R u29 Z1501 29),Z6796,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2616 113),(R (R Z4103 u76 76) u112 112),(R Z5284 u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17932 ok17932)
