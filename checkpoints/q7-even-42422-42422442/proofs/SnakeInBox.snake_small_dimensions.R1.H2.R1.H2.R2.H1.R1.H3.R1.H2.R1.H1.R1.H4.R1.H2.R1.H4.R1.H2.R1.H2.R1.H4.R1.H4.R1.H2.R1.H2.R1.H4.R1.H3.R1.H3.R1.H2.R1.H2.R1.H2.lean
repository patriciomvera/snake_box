import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s32869 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 90117) (lf 90117)) (node (lf 15101075613) (lf 1135017067729715228) (lf 15101075613) (lf 15101075613)) (node (lf 1400987) (lf 972862741730230294) (lf 1400987) (lf 1400987)) (node (lf 1925315) (lf 738671705970737172) (lf 1925315) (lf 1925315))) (node (node (lf 4899086345) (lf 105563585798172) (lf 4899086345) (lf 4899086345)) (node (lf 31339370061861) (lf 7896026211044618059816) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729259987013) (lf 130852286480464) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 7305739397988488773654) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96216999387271) (lf 15033958467) (lf 96216999387271) (lf 96216999387271)) (node (lf 25841409253391) (lf 138553498910766) (lf 25841409253391) (lf 25841409253391)) (node (lf 5436448841) (lf 972852292208853000) (lf 5436448841) (lf 5436448841)) (node (lf 7986913385) (lf 8560262117887677497380) (lf 7986913385) (lf 7986913385))) (node (node (lf 5838725143) (lf 1135002773273034768) (lf 5838725143) (lf 5838725143)) (node (lf 9002857885867424645268) (lf 138553499238486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401685) (lf 1044912086343778316) (lf 5973401685) (lf 5973401685)) (node (lf 3375385) (lf 1044936275599589432) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (node (lf 29140078338053) (lf 7379472335485979164702) (lf 29140078338053) (lf 29140078338053)) (node (lf 1564735) (lf 1062939682415673380) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 7305739396888977145876) (lf 16443613413) (lf 16443613413))) (node (node (lf 1138699) (lf 105563720015902) (lf 1138699) (lf 1138699)) (node (lf 128104447402121) (lf 1135024765116530728) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 6789032397843495747592) (lf 57729796874249) (lf 57729796874249)) (node (lf 909417) (lf 1071939182068891670) (lf 909417) (lf 909417))) (node (node (lf 44531361898509) (lf 138552155930691) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176664227982) (lf 1008922876843819060) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 9002983960264349253640) (lf 1744981) (lf 1744981)) (node (lf 729145) (lf 8560118003799113007142) (lf 729145) (lf 729145))) (node (node (lf 3825393685) (lf 963875883037933584) (lf 3825393685) (lf 3825393685)) (node (lf 105015777091751) (lf 1098963530357309448) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 6051198666989325418510) (lf 123159866671304) (lf 123159866671304)) (node (lf 3522847) (lf 1071965570347876420) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 8412526040113556504708) (lf 954868684722700318) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115624304824) (lf 10402529328) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911047) (lf 1098959680724140052) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217707533) (lf 918841537910636588) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772000427) (lf 138551351410732) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 675614715459846152) (lf 15772262603) (lf 15772262603)) (node (lf 16577896691) (lf 828752495148138532) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 864776900026007568) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 1008922876978036790) (lf 12282405043) (lf 12282405043)) (node (lf 990910679573217428) (lf 7969660049559096819724) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 16510730430) (lf 891813885987192880) (lf 16510730430) (lf 16510730430))) (node (node (lf 1302683) (lf 6198817663272125448220) (lf 1302683) (lf 1302683)) (node (lf 31339772813353) (lf 1071941932861472780) (lf 31339772813353) (lf 31339772813353)) (node (lf 120960373571738) (lf 747675606690611214) (lf 120960373571738) (lf 120960373571738)) (node (lf 3457325) (lf 972886377069412422) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 878297594512916496) (lf 10134560903) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 6420241649148895789096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504451858498) (lf 10402529348) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 128108407095464) (lf 7305649325995941199894) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 6346382602072256233604) (lf 105565330628662) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130303739125925) (lf 1008906383766503470) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871693) (lf 8560036922513145774088) (lf 130305886871693) (lf 130305886871693)) (node (lf 134705544077493) (lf 90165322743844) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840616371454885892) (lf 7822176171160722800656) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101716973740181) (lf 138552693751892) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415315) (lf 9076536751577721241612) (lf 135804250415315) (lf 135804250415315)) (node (lf 3326217) (lf 127550328799280) (lf 3326217) (lf 3326217))) (node (node (lf 10551960965571011592206) (lf 1135002774078341148) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516157) (lf 828747553519894548) (lf 516157) (lf 516157)) (node (lf 15101296856) (lf 891790796914212878) (lf 15101296856) (lf 15101296856)) (node (lf 3408183) (lf 1071984262045827152) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 123158188507292) (lf 1008922875233206300) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074909) (lf 1071941933532561430) (lf 4094074909) (lf 4094074909)) (node (lf 8929278100447367282850) (lf 8560027921910960783380) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110510650499207) (lf 918841536836894748) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999397) (lf 963875884648546344) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120453641) (lf 1062977065811017832) (lf 44535120453641) (lf 44535120453641)) (node (lf 1067481769849749676) (lf 9002839852772854530070) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11745239183) (lf 918844280247222307) (lf 11745239183) (lf 11745239183)) (node (lf 91277957943850287122169870) (lf 1135007173735530548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513254010118275088) (lf 891787498379329544) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 974937) (lf 9003056033251550101540) (lf 974937) (lf 974937))) (node (node (lf 47832447049751) (lf 7822230214356251344912) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508503) (lf 698140414741495816) (lf 65424767508503) (lf 65424767508503)) (node (lf 729175) (lf 8707754992490189996044) (lf 729175) (lf 729175)) (node (lf 3522841) (lf 8560181064089500958776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 872488965) (lf 3408215) (lf 872488965) (lf 872488965)) (node (lf 99517413531813) (lf 1008901984646184990) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575607) (lf 91267719888934) (lf 12953575607) (lf 12953575607)) (node (lf 7047274567) (lf 8707691946493453205524) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624254603) (lf 783718705078321192) (lf 13624254603) (lf 13624254603)) (node (lf 128105521160329) (lf 864790096044785708) (lf 128105521160329) (lf 128105521160329)) (node (lf 99135754527527676485877768) (lf 9002641686692668473352) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 909361) (lf 8781623039076013375510) (lf 909361) (lf 909361))) (node (node (lf 26939175837705) (lf 123159530987604) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288719405) (lf 138553498959924) (lf 3288719405) (lf 3288719405)) (node (lf 102762974726248130400632900) (lf 9076861008551869251592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664527069) (lf 1044926379994939430) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 5973155863) (lf 7896107262643771342864) (lf 5973155863) (lf 5973155863)) (node (lf 135802102669479) (lf 666609718919331852) (lf 135802102669479) (lf 135802102669479)) (node (lf 1007709) (lf 6051207674188580175886) (lf 1007709) (lf 1007709)) (node (lf 3260709) (lf 127550328799300) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3252619) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 7527172388865490616350) (lf 56628003282983) (lf 56628003282983)) (node (lf 680003) (lf 129750627352624) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 9002983966861419020308) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 105564794544174) (lf 95117487743115) (lf 95117487743115)) (node (lf 1417261) (lf 7896125292435443646508) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 9002686722688942260232) (lf 15772246155) (lf 15772246155)) (node (lf 16577880243) (lf 972867685371478052) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 1134992877668237328) (lf 12013707411) (lf 12013707411)) (node (lf 16308953267) (lf 138553498976310) (lf 16308953267) (lf 16308953267)) (node (lf 1098999269854716052) (lf 6051207673089068548108) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 3227907) (lf 1062950674377408560) (lf 3227907) (lf 3227907))) (node (node (lf 33537050976269) (lf 7526983236581629083676) (lf 33537050976269) (lf 33537050976269)) (node (lf 466999) (lf 85221681004558) (lf 466999) (lf 466999)) (node (lf 6241755165) (lf 891790796242944014) (lf 6241755165) (lf 6241755165)) (node (lf 3440943) (lf 1098987168514834502) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 900827137522073616) (lf 11208351879) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736550504384708614) (lf 130852286480452) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726059) (lf 7305658333195195957270) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046286980775231620) (lf 123158390030390) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 846771849111306380) (lf 954868685796442158) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1062970472097464460) (lf 972852292208689160) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1103514964915290292) (lf 1107975676206022692) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136348821) (lf 6420241635954756255760) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447573) (lf 1135019269705793608) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415255) (lf 76971183046668) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293453) (lf 135247849717808) (lf 3293453) (lf 3293453))) (node (node (lf 10671546511) (lf 1135006072613273628) (lf 10671546511) (lf 10671546511)) (node (lf 1007679) (lf 972862741596012564) (lf 1007679) (lf 1007679)) (node (lf 843811) (lf 1062927584633421838) (lf 843811) (lf 843811)) (node (lf 3359035) (lf 1099008059235991632) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 6641584558137745408030) (lf 319523) (lf 319523)) (node (lf 12953559197) (lf 828752501791981604) (lf 12953559197) (lf 12953559197)) (node (lf 7315693637) (lf 747678905225494548) (lf 7315693637) (lf 7315693637))) (node (node (lf 110512261111941) (lf 123156242333724) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727649128457) (lf 7896107275837910876200) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852101) (lf 1071986464089030764) (lf 48933703852101) (lf 48933703852101)) (node (lf 7449960495) (lf 972859988790247446) (lf 7449960495) (lf 7449960495))) (node (node (lf 96217938911367) (lf 954873085252239432) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015105872015) (lf 963875885453852724) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 9002902895471056437256) (lf 5839151123) (lf 5839151123)) (node (lf 7986683961) (lf 91264028901414) (lf 7986683961) (lf 7986683961))) (node (node (lf 118209782210711) (lf 7379517363785671557136) (lf 118209782210711) (lf 118209782210711)) (node (lf 93694038668630720082395158) (lf 828747552714588168) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123709622509781) (lf 1071933684510752780) (lf 123709622509781) (lf 123709622509781)) (node (lf 3473693) (lf 1071957873766563896) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1409392645) (lf 3391835) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 1135006072747491358) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819292335) (lf 91269867634726) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 972858889278619668) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 123158389915688) (lf 1155085) (lf 1155085)) (node (lf 1044936279962468488) (lf 864791195556429868) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107668906121) (lf 639585919246123016) (lf 128107668906121) (lf 128107668906121)) (node (lf 893009) (lf 747687701318516772) (lf 893009) (lf 893009))) (node (node (lf 10035389090457605750796) (lf 123159665205334) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 26941055115281) (lf 123158188703798) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762974726248130400518164) (lf 5534689831825006821388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 139104597278908) (lf 1044926379995037734) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 5973155849) (lf 1008918476381323280) (lf 5973155849) (lf 5973155849)) (node (lf 135801968320663) (lf 85221546786828) (lf 135801968320663) (lf 135801968320663)) (node (lf 1007699) (lf 6789140487533087719438) (lf 1007699) (lf 1007699)) (node (lf 3211559) (lf 135247849717828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764803079) (lf 3449251) (lf 4764803079) (lf 4764803079)) (node (lf 88859811084653856798556166) (lf 7896125284738862252062) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 46734412161093) (lf 101165472186424) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 9003074038853966594068) (lf 7047028777) (lf 7047028777))) (node (node (lf 112709673787525) (lf 138550142591022) (lf 112709673787525) (lf 112709673787525)) (node (lf 59926672416805) (lf 1135023665873322028) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928820162629) (lf 6789140484234552836104) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852564533) (lf 1098968476816900132) (lf 7852564533) (lf 7852564533))) (node (node (lf 7748434236364146507923) (lf 7379409277394614468624) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 123158725656648) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 738667307924226060) (lf 65426915254295) (lf 65426915254295)) (node (lf 3449251) (lf 118753161936944) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020038606860) (lf 7527028272577902870556) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115288719541) (lf 85221681266702) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101304989) (lf 1062927584633159694) (lf 15101304989) (lf 15101304989)) (node (lf 3211569) (lf 9076843028238220197958) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13356032135) (lf 963877532305375248) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 864790095776350248) (lf 22542605918217) (lf 22542605918217)) (node (lf 127008023060679) (lf 1044943975603830854) (lf 127008023060679) (lf 127008023060679)) (node (lf 1941613) (lf 891795194289455126) (lf 1941613) (lf 1941613))) (node (node (lf 25840603766799) (lf 112163072270412) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709974640019669132) (lf 7527172397661583638574) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13624729743) (lf 1098953083654111240) (lf 13624729743) (lf 13624729743)) (node (lf 16577880279) (lf 8707755005684329529380) (lf 16577880279) (lf 16577880279))) (node (node (lf 954862087519248530) (lf 7527046280379342618640) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 134702591025301) (lf 138553499123784) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116066455) (lf 1098955282677366796) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293455) (lf 1062977062656868400) (lf 3293455) (lf 3293455))) (node (node (lf 10671595665) (lf 900825489059938332) (lf 10671595665) (lf 10671595665)) (node (lf 1548467) (lf 1071941933398343700) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 6051207677487115059220) (lf 1990885) (lf 1990885)) (node (lf 3350935) (lf 9076861061328427384936) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 1400995) (lf 7895963155152276619294) (lf 1400995) (lf 1400995)) (node (lf 16980091061) (lf 972867689868099620) (lf 16980091061) (lf 16980091061)) (node (lf 6778560549) (lf 972858889278455828) (lf 6778560549) (lf 6778560549))) (node (node (lf 7379454313395251101828) (lf 138548934631452) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 1135019267558309928) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166948361) (lf 5239505895649074839560) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 8560181045397803286550) (lf 16040911023) (lf 16040911023))) (node (node (lf 6420178585566483398790) (lf 138551888470088) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 855780147877691534) (lf 1135017069340327988) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 1071931485487497224) (lf 16309215443) (lf 16309215443)) (node (lf 7852597305) (lf 1098969576328527910) (lf 7852597305) (lf 7852597305))) (node (node (lf 963870385950048390) (lf 1135007171319611408) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 972862740790706184) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627905638600) (lf 9002983962463372509196) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3408159) (lf 108857020432452) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 1008906382692761630) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564847) (lf 1071947981182058534) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8560181044298291658772) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217674763) (lf 105564660326444) (lf 42334217674763) (lf 42334217674763)) (node (lf 3154468875) (lf 918839888643194924) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296258696) (lf 6789068426640514777096) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 860209) (lf 747687703466000420) (lf 860209) (lf 860209))) (node (node (lf 9731956877) (lf 16913268803) (lf 9731956877) (lf 9731956877)) (node (lf 11215841098488869093392) (lf 1135017069474545718) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 134705007239381) (lf 6789068428839538032652) (lf 134705007239381) (lf 134705007239381)) (node (lf 2015470) (lf 1107976775717748774) (lf 2015470) (lf 2015470))) (node (node (lf 237595) (lf 1135023663994273808) (lf 237595) (lf 237595)) (node (lf 9076626847213796245654) (lf 891797947766325260) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810587) (lf 7969732108252646506510) (lf 1810587) (lf 1810587)) (node (lf 3424553) (lf 1071984262045827140) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 96218610196615) (lf 1135023664933797918) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 1044936279022436408) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108541542568) (lf 6125057705276382412822) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293049477) (lf 123157382455348) (lf 95118293049477) (lf 95118293049477)) (node (lf 90673421184014633310388236) (lf 864790096179003438) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947140) (lf 6789149491433807593480) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 134706483601589) (lf 828752496758816804) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 3557007381) (lf 6346436645261274316816) (lf 3557007381) (lf 3557007381)) (node (lf 64324987297813) (lf 123158994092108) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 738667310071709708) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 1044943972181000240) (lf 3383707) (lf 3383707))) (node (node (lf 121506572181645) (lf 7527046286976412385308) (lf 121506572181645) (lf 121506572181645)) (node (lf 105565532897460) (lf 738675560972320788) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 891790796243107854) (lf 16980353229) (lf 16980353229)) (node (lf 3424565) (lf 1071975465952673872) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2751537159) (lf 138548129325072) (lf 2751537159) (lf 2751537159)) (node (lf 57727649128487) (lf 1008905283852206120) (lf 57727649128487) (lf 57727649128487)) (node (lf 8486466154191170060422) (lf 1107994370387132486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127639725) (lf 1062931982679670806) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9961448974183116652550) (lf 116561118134339) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189316623) (lf 1008922876441165870) (lf 26941189316623) (lf 26941189316623)) (node (lf 13557612686) (lf 7969822176946659196936) (lf 13557612686) (lf 13557612686)) (node (lf 16577650871) (lf 1062939679261327396) (lf 16577650871) (lf 16577650871))) (node (node (lf 2080563219) (lf 7379481334988652527632) (lf 2080563219) (lf 2080563219)) (node (lf 9002857885867424759972) (lf 138553499156556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108004270018969750) (lf 8707691942095406694412) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3457297) (lf 1108015258624950320) (lf 3457297) (lf 3457297))) (node (node (lf 15100797073) (lf 123158188490780) (lf 15100797073) (lf 15100797073)) (node (lf 1564843) (lf 85222217875478) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 675621313334919188) (lf 1990887) (lf 1990887)) (lf 3227973))))) (node (node (node (node (node (lf 90119) (lf 3227975) (lf 90119) (lf 90119)) (node (lf 15101075601) (lf 7822338307344378200092) (lf 15101075601) (lf 15101075601)) (node (lf 855787295240175770) (lf 972859991139221526) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925283) (lf 6789140490831622602772) (lf 1925283) (lf 1925283))) (node (node (lf 4899282953) (lf 900805692213190684) (lf 4899282953) (lf 4899282953)) (node (lf 26940786647049) (lf 1008906383363850280) (lf 26940786647049) (lf 26940786647049)) (node (lf 40136939708425) (lf 1044953871208480856) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 828744800177422358) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 9731956871) (lf 15033983168) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 864791196093300788) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 1044909887320522760) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913369) (lf 8707836070477622345764) (lf 7986913369) (lf 7986913369))) (node (node (lf 5838921751) (lf 864790094165737488) (lf 5838921751) (lf 5838921751)) (node (lf 1499191) (lf 698134917183275016) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 891789697402585100) (lf 5973401685) (lf 5973401685)) (node (lf 3408153) (lf 1062950674377506872) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7527046288075924013086) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1071946881670430756) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 828743700665794580) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 123156242350110) (lf 1006739467) (lf 1006739467)) (node (lf 101716168319113) (lf 138553498861608) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 630578719991365640) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449944145) (lf 1098960780235767830) (lf 7449944145) (lf 7449944145))) (node (node (lf 26939175854089) (lf 138552156905548) (lf 26939175854089) (lf 26939175854089)) (node (lf 8781505959233624260750) (lf 1135023666410192948) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 8707908112678497615880) (lf 64327403610181) (lf 64327403610181)) (node (lf 7047159865) (lf 891803990382641190) (lf 7047159865) (lf 7047159865))) (node (node (lf 5972877333) (lf 123158188392464) (lf 5972877333) (lf 5972877333)) (node (lf 105015777091735) (lf 1107970729612066824) (lf 105015777091735) (lf 105015777091735)) (node (lf 778333) (lf 666610813397794830) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 1098987168514752580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3457393) (lf 11074117765) (lf 11074117765)) (node (lf 1368103) (lf 963875883977457694) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 118757658394672) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 1107966880113098772) (lf 16040911015) (lf 16040911015))) (node (node (lf 42334217805837) (lf 123156845584428) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452171) (lf 7527172396562072010796) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 7305586267904576503816) (lf 13758980235) (lf 13758980235)) (node (lf 16443662547) (lf 90164517273636) (lf 16443662547) (lf 16443662547))) (node (node (lf 1543675923) (lf 7379400270195359711248) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1135023666544410678) (lf 12148170899) (lf 12148170899)) (node (lf 9003002018649834406036) (lf 8559955859918876213260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 101160438923312) (lf 3162371) (lf 3162371))) (node (node (lf 1269907) (lf 6346391615862070296604) (lf 1269907) (lf 1269907)) (node (lf 3825655861) (lf 698140415144149006) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 747675608838094862) (lf 1810525) (lf 1810525)) (node (lf 3506477) (lf 1044943972181082182) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11208302727) (lf 105564056190992) (lf 11208302727) (lf 11208302727)) (node (lf 8486322024707362447522) (lf 864785697729773608) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 12027664485213765386246) (lf 118757658394692) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449976939) (lf 738672807629848598) (lf 7449976939) (lf 7449976939))) (node (node (lf 7526974222789667537028) (lf 900819991971561526) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125901) (lf 1135007173332877358) (lf 130303739125901) (lf 130303739125901)) (node (lf 129757137707210) (lf 828737101985349640) (lf 129757137707210) (lf 129757137707210)) (node (lf 1135041812513980628) (lf 972867685371641892) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 99516339626131) (lf 7895963147455695224848) (lf 99516339626131) (lf 99516339626131)) (node (lf 134702591025331) (lf 123159665180758) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748119) (lf 747674507178983436) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178765) (lf 129749620490288) (lf 3178765) (lf 3178765))) (node (node (lf 10551960982613777399830) (lf 864790094971043868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 499763) (lf 85222083821588) (lf 499763) (lf 499763)) (node (lf 843877) (lf 7969885230639977381902) (lf 843877) (lf 843877)) (node (lf 3424567) (lf 1099005860212703312) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 123158188507280) (lf 1135023664799580188) (lf 123158188507280) (lf 123158188507280)) (node (lf 4094009373) (lf 1098963531296833558) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 8707601874500905631764) (lf 1876069) (lf 1876069))) (node (node (lf 110512261111943) (lf 954852741669879836) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112224777) (lf 123158188589096) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333745223) (lf 1071984265065775208) (lf 57730333745223) (lf 57730333745223)) (node (lf 1135037413930401964) (lf 9076626829067826954262) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938911371) (lf 918844280247222339) (lf 96217938911371) (lf 96217938911371)) (node (lf 96218744414351) (lf 900825490670551092) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 7969885227341442498568) (lf 1728595) (lf 1728595)) (node (lf 974905) (lf 9076843009546522525732) (lf 974905) (lf 974905))) (node (node (lf 100615985488019) (lf 1008905282241593360) (lf 100615985488019) (lf 100615985488019)) (node (lf 30239992635415) (lf 738675560167014408) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973385289) (lf 972854491232206860) (lf 5973385289) (lf 5973385289)) (node (lf 3375389) (lf 972878680488017976) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 1409359877) (lf 1409359877)) (node (lf 95119098552453) (lf 864790095105261598) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575599) (lf 828753601303609382) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476787339) (lf 878297596123529256) (lf 11476787339) (lf 11476787339)) (node (lf 828755251310133384) (lf 7527082324569524437036) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 5460875831733246869512) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449747505) (lf 9002983967960930648086) (lf 7449747505) (lf 7449747505))) (node (node (lf 44531361882121) (lf 138552693514324) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941189333009) (lf 900825490804768822) (lf 26941189333009) (lf 26941189333009)) (node (lf 102762089264516544363790356) (lf 6051171644292049518604) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664527037) (lf 891803991053746214) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825377289) (lf 1008916277358034960) (lf 3825377289) (lf 3825377289)) (node (lf 135802102669463) (lf 698140415009931276) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 675618012652552206) (lf 778323) (lf 778323)) (node (lf 3309861) (lf 129749620490308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1006706695) (lf 3375481) (lf 1006706695) (lf 1006706695)) (node (lf 30239724199943) (lf 7822320294045380313118) (lf 30239724199943) (lf 30239724199943)) (node (lf 1630403) (lf 130852286480432) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 8781695095570539806740) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787531) (lf 105564793757742) (lf 112709673787531) (lf 112709673787531)) (node (lf 26941055131685) (lf 1008918478260371500) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 9076473698983914684424) (lf 1679437) (lf 1679437)) (node (lf 1108019665060905138) (lf 1044925280483147812) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 14161191059) (lf 6198817656675055681552) (lf 14161191059) (lf 14161191059)) (node (lf 16308920467) (lf 918844288031883336) (lf 16308920467) (lf 16308920467)) (node (lf 1761367) (lf 7969669056758351577100) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 1071957873766367280) (lf 3293443) (lf 3293443))) (node (node (lf 10478020865789331144716) (lf 1008893188418813980) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 3825639465) (lf 828747553117241358) (lf 3825639465) (lf 3825639465)) (node (lf 15101305045) (lf 78070694674446) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 1107994367903793222) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 918813493921341456) (lf 13355835527) (lf 13355835527)) (node (lf 1384489) (lf 864786797241417768) (lf 1384489) (lf 1384489)) (node (lf 14430052551) (lf 134150821412932) (lf 14430052551) (lf 14430052551)) (node (lf 16040943819) (lf 747680006884605974) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980976582788) (lf 109964049014856) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 1062952877763674276) (lf 963875885051199534) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1062970472097464460) (lf 1044909887320358920) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041811574325428) (lf 891802891542118436) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 117110136283269) (lf 6715389541134645952528) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859493557) (lf 1008922878185996360) (lf 134702859493557) (lf 134702859493557)) (node (lf 135804116164807) (lf 972854491231944716) (lf 135804116164807) (lf 135804116164807)) (node (lf 3162383) (lf 1044953867785797680) (lf 3162383) (lf 3162383))) (node (node (lf 12819095703) (lf 864791194482688028) (lf 12819095703) (lf 12819095703)) (node (lf 417835) (lf 972858891627593748) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 1071934784022380558) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 1108015258624950352) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 864783498035396638) (lf 417827) (lf 417827)) (node (lf 16980123837) (lf 90170355908644) (lf 16980123837) (lf 16980123837)) (node (lf 7315693605) (lf 6789149498030877360148) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261177481) (lf 123155771842588) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 1008916278968647720) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874309) (lf 1099008061853302892) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958123) (lf 1044917583901917206) (lf 1958123) (lf 1958123))) (node (node (lf 10671480967) (lf 963880277192015907) (lf 10671480967) (lf 10671480967)) (node (lf 131404458746023) (lf 123158188687412) (lf 131404458746023) (lf 131404458746023)) (node (lf 14430150867) (lf 972852292208951304) (lf 14430150867) (lf 14430150867)) (node (lf 958569) (lf 91264834207782) (lf 958569) (lf 958569))) (node (node (lf 819742003734659206) (lf 7527091316375616405520) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 93696104730989123407855654) (lf 85221278515208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311441764553) (lf 1098955282677628940) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 1107986671322398776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483134469) (lf 3440987) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 864791194616905758) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 972868789379727398) (lf 12819292319) (lf 12819292319)) (node (lf 7986798631) (lf 1044916484390289428) (lf 7986798631) (lf 7986798631))) (node (node (lf 15944059559947) (lf 138549740724264) (lf 15944059559947) (lf 15944059559947)) (node (lf 1044936279962452104) (lf 1008906383632285740) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 127557845983430) (lf 7969633025762309292040) (lf 127557845983430) (lf 127557845983430)) (node (lf 892977) (lf 6789149506826970382372) (lf 892977) (lf 892977))) (node (node (lf 10035389090457605750792) (lf 138552827101251) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3288703017) (lf 138551351492662) (lf 3288703017) (lf 3288703017)) (node (lf 134704738771155) (lf 6051198665889813790732) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104060407996) (lf 1062940778772955174) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1261056277933637652) (lf 1135019265947697168) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 7010591510958326464662) (lf 76974068727820) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608356753915930) (lf 738668408778031118) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3227943) (lf 1044953867785797700) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1543626759) (lf 3187075) (lf 1543626759) (lf 1543626759)) (node (lf 88859811120682653817520134) (lf 1008918477320847390) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 42336097181701) (lf 891813891691561016) (lf 42336097181701) (lf 42336097181701)) (node (lf 128108608430249) (lf 9076861015148939018260) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293082253) (lf 105565197197364) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926672416781) (lf 1008923975818592300) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 738665111048454152) (lf 44535388872717) (lf 44535388872717)) (node (lf 7852433461) (lf 1107975676205858852) (lf 7852433461) (lf 7852433461))) (node (node (lf 1220629) (lf 7526983229984559317008) (lf 1220629) (lf 1220629)) (node (lf 31339638464533) (lf 138551888445512) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 6789140486433576091660) (lf 65427317907527) (lf 65427317907527)) (node (lf 3482023) (lf 127550328700976) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663780156267462668) (lf 1008898685977034780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107974313) (lf 1044920335231418382) (lf 101717107974313) (lf 101717107974313)) (node (lf 14832804045) (lf 1098956382188994574) (lf 14832804045) (lf 14832804045)) (node (lf 3195187) (lf 9076861042636729712710) (lf 3195187) (lf 3195187)))) (node (node (node (lf 7305658333200028598407) (lf 123156242235408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7379508369780556333096) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1062958374113345606) (lf 15503909063) (lf 15503909063)) (node (lf 7315497005) (lf 82468741185558) (lf 7315497005) (lf 7315497005))) (node (node (lf 25840603750411) (lf 112163071557699) (lf 25840603750411) (lf 25840603750411)) (node (lf 1062952877763625100) (lf 1135017068937674798) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040681615) (lf 828737102790721544) (lf 16040681615) (lf 16040681615)) (node (lf 16577880247) (lf 9076689887159191650340) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087049461892) (lf 1008900884195016720) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702859460757) (lf 1008922878454431820) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108004270019068102) (lf 828739301813977100) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3375377) (lf 1071984262045827120) (lf 3375377) (lf 3375377))) (node (node (lf 12953313437) (lf 918839887569453084) (lf 12953313437) (lf 12953313437)) (node (lf 1548459) (lf 1098963531162615828) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 6124994653782087483412) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 9076870070726705397868) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3244369) (lf 1204363) (lf 1204363)) (node (lf 1466531) (lf 1008898686111252510) (lf 1466531) (lf 1466531)) (node (lf 12684992669) (lf 1044925280483049499) (lf 12684992669) (lf 12684992669)) (node (lf 15906709733) (lf 1044916484390125588) (lf 15906709733) (lf 15906709733))) (node (node (lf 900812293645844612) (lf 138551552606236) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 128104447402149) (lf 1008922876038512680) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259970569) (lf 5460866824533992112136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 972859988790345750) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 954875276826345539) (lf 1187857) (lf 1187857)) (node (lf 1071961176664260774) (lf 7822338320538517733428) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 1098953083654373384) (lf 14430134419) (lf 14430134419)) (node (lf 7852466233) (lf 828753595465138214) (lf 7852466233) (lf 7852466233))) (node (node (lf 963870386419851398) (lf 900825488254631952) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717107957927) (lf 1044920334828765192) (lf 101717107957927) (lf 101717107957927)) (node (lf 123159866687700) (lf 8707908114877520871436) (lf 123159866687700) (lf 123159866687700)) (node (lf 3440927) (lf 972886377069330500) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 1135007172259135518) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1564831) (lf 101165472088112) (lf 1564831) (lf 1564831)) (node (lf 15638257863) (lf 972858889278717972) (lf 15638257863) (lf 15638257863))) (node (node (lf 15944059559941) (lf 105564659540012) (lf 15944059559941) (lf 15944059559941)) (node (lf 7181033515) (lf 954868685662224428) (lf 7181033515) (lf 7181033515)) (node (lf 1044953874296258696) (lf 666607517010395144) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 7047094321) (lf 7969741127546529169444) (lf 7047094321) (lf 7047094321))) (node (node (lf 9731956873) (lf 16913268931) (lf 9731956873) (lf 9731956873)) (node (lf 1466419) (lf 7896125297933001785398) (lf 1466419) (lf 1466419)) (node (lf 121510599237781) (lf 666609715228344332) (lf 121510599237781) (lf 121510599237781)) (node (lf 16510730430) (lf 8560262118987189125158) (lf 16510730430) (lf 16510730430))) (node (node (lf 253979) (lf 1008923973939544080) (lf 253979) (lf 253979)) (node (lf 9076653869361651826838) (lf 85221547048972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 8560027918612425900046) (lf 1728715) (lf 1728715)) (node (lf 3457321) (lf 1099005860212703300) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764917767) (lf 756694357259911184) (lf 4764917767) (lf 4764917767)) (node (lf 127005338443943) (lf 1008923974879068190) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 1062950677531951160) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 738672805482364950) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112710479093893) (lf 123158390014004) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 1008905284254859310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344237589254090412032012) (lf 747672309497905160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664461525) (lf 7969822192339821985828) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704491029) (lf 6420223621556246741008) (lf 5704491029) (lf 5704491029)) (node (lf 93089501971846011145191444) (lf 138552156880972) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511405016791359471638) (lf 7969732107153134878732) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 1062958370958917680) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 1008900885000323100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 101717040857256) (lf 747682760227078164) (lf 101717040857256) (lf 101717040857256)) (node (lf 16980353181) (lf 78070694838286) (lf 16980353181) (lf 16980353181)) (node (lf 3506485) (lf 1098997064119550032) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4899020807) (lf 138551552507920) (lf 4899020807) (lf 4899020807)) (node (lf 31338833174537) (lf 1135006073418580008) (lf 31338833174537) (lf 31338833174537)) (node (lf 1646665) (lf 118757658394704) (lf 1646665) (lf 1646665)) (node (lf 130307900154029) (lf 1071939182068629526) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9961448981879765196810) (lf 117660630409302) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 61026184060967) (lf 1135023666007539758) (lf 61026184060967) (lf 61026184060967)) (node (lf 15973564558) (lf 8560117987306438590472) (lf 15973564558) (lf 15973564558)) (node (lf 135805189939383) (lf 1071946878650286116) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3691175955) (lf 7527055287578597376016) (lf 3691175955) (lf 3691175955)) (node (lf 9002857885867424759956) (lf 1008923978502946900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 891789696731480076) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3522833) (lf 891813885987291192) (lf 3522833) (lf 3522833))) (node (node (lf 15101075615) (lf 138551351279644) (lf 15101075615) (lf 15101075615)) (node (lf 1564827) (lf 85222218039318) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 7969669061156398088212) (lf 1892547) (lf 1892547)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 155655) (lf 155655)) (node (lf 105563720745104) (lf 1008918477186629660) (lf 105563720745104) (lf 105563720745104)) (node (lf 1548349) (lf 1044920335768289302) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 7305649324896429572116) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 900827138327379996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 1135007172930224168) (lf 57727649128485) (lf 57727649128485)) (node (lf 48933703852103) (lf 1062968269717995608) (lf 48933703852103) (lf 48933703852103)) (node (lf 1135037413930598604) (lf 7969822184643240591382) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 96217938927759) (lf 16913006755) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 7379517383576880857140) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5436448785) (lf 1062924286098440200) (lf 5436448785) (lf 5436448785)) (node (lf 7986913337) (lf 9076770951952484466724) (lf 7986913337) (lf 7986913337))) (node (node (lf 30238650327059) (lf 7379508356586416799760) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 698136016694919176) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973401673) (lf 7969885229540465754124) (lf 5973401673) (lf 5973401673)) (node (lf 3424537) (lf 891813886658396216) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414891845003001860) (lf 1008900885134540830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 1107975678689460260) (lf 4228309023) (lf 4228309023)) (node (lf 16443547813) (lf 7969822183543728963604) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 123158389833758) (lf 9597722763) (lf 9597722763)) (node (lf 128105521160357) (lf 864786797509853228) (lf 128105521160357) (lf 128105521160357)) (node (lf 99135754527527676485877828) (lf 7969624018563054534664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944113) (lf 8560262110191096102934) (lf 7449944113) (lf 7449944113))) (node (node (lf 44531361898505) (lf 963886874261880899) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189365801) (lf 1008923976355463220) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 9003056017858387312648) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872483031964266987576) (lf 91264834371622) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 3825393673) (lf 138551351181328) (lf 3825393673) (lf 3825393673)) (node (lf 135802505339063) (lf 698136016963354636) (lf 135802505339063) (lf 135802505339063)) (node (lf 761939) (lf 6789068429939049660430) (lf 761939) (lf 761939)) (node (lf 3195173) (lf 1107994367903711300) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 30239724216359) (lf 123158188507166) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 127553751547952) (lf 581699) (lf 581699)) (node (lf 16577781959) (lf 8560262109091584475156) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000833945388945089052676) (lf 138550009159724) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15772016811) (lf 1135017068803457068) (lf 15772016811) (lf 15772016811)) (node (lf 1925323) (lf 675614716265152520) (lf 1925323) (lf 1925323)) (node (lf 16443662515) (lf 891802890870849572) (lf 16443662515) (lf 16443662515))) (node (node (lf 82814444134824463330082835) (lf 7822122127965194256400) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16308936883) (lf 1008923976489680950) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109332) (lf 8707529812508821061644) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3195139) (lf 972878680487821360) (lf 3195139) (lf 3195139))) (node (node (lf 1269899) (lf 6641539521041959993372) (lf 1269899) (lf 1269899)) (node (lf 3825655861) (lf 738675560569667598) (lf 3825655861) (lf 3825655861)) (node (lf 6241820749) (lf 828740400520232974) (lf 6241820749) (lf 6241820749)) (node (lf 3359023) (lf 1062958370958999622) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355786375) (lf 105562780491792) (lf 13355786375) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 7527046293573482151976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736542807803314182) (lf 127553751547972) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040960235) (lf 8560027923010472411158) (lf 16040960235) (lf 16040960235))) (node (node (lf 7527046280383705464964) (lf 123157517459510) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304812884133) (lf 900825490267897902) (lf 130304812884133) (lf 130304812884133)) (node (lf 120960038027404) (lf 74771354484744) (lf 120960038027404) (lf 120960038027404)) (node (lf 1135041812513980596) (lf 1044925280483311652) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 117110136283283) (lf 1008898685171728400) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 138552827969622) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804250415303) (lf 828739301008605196) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 130849266335792) (lf 3195149) (lf 3195149))) (node (node (lf 10551960982613777399822) (lf 7527082315773431414812) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 499755) (lf 891797948303196180) (lf 499755) (lf 499755)) (node (lf 827427) (lf 972855590743834638) (lf 827427) (lf 827427)) (node (lf 3473719) (lf 1108013059601662032) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 123158188490896) (lf 1135024764311224348) (lf 123158188490896) (lf 123158188490896)) (node (lf 12953559221) (lf 747687708499165220) (lf 12953559221) (lf 12953559221)) (node (lf 7047258181) (lf 9002749779680795328532) (lf 7047258181) (lf 7047258181))) (node (node (lf 92918464454789) (lf 954848888547205148) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339370061833) (lf 138551351377960) (lf 31339370061833) (lf 31339370061833)) (node (lf 48933166964745) (lf 1099005862830047336) (lf 48933166964745) (lf 48933166964745)) (node (lf 1135037413527748780) (lf 891795194289618966) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10671480971) (lf 918844288233209928) (lf 10671480971) (lf 10671480971)) (node (lf 131403384971431) (lf 918839889180065844) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839167571) (lf 8560181037701221892104) (lf 5839167571) (lf 5839167571)) (node (lf 7986815065) (lf 9076861023945032040484) (lf 7986815065) (lf 7986815065))) (node (node (lf 118209782145171) (lf 1135006071807967248) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 747682759421771784) (lf 34638307581975) (lf 34638307581975)) (node (lf 729173) (lf 1044912086343876620) (lf 729173) (lf 729173)) (node (lf 3391773) (lf 1044936275599687736) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 2483101701) (lf 2483101701)) (node (lf 125905692598437) (lf 7379508364282998194206) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575583) (lf 91269867536422) (lf 12953575583) (lf 12953575583)) (node (lf 7449927751) (lf 891794094777991188) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624270987) (lf 105564391890984) (lf 13624270987) (lf 13624270987)) (node (lf 1044936279962468516) (lf 1008905284120641580) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 639585917098639368) (lf 119310502125705) (lf 119310502125705)) (node (lf 893033) (lf 8707908120375079010326) (lf 893033) (lf 893033))) (node (node (lf 44533509398541) (lf 138552692867139) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288719401) (lf 954868686333313078) (lf 3288719401) (lf 3288719401)) (node (lf 102762974726248130400632852) (lf 639588116121894924) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104597410012) (lf 7969885243834116915238) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 5972860937) (lf 1135017066924408848) (lf 5972860937) (lf 5972860937)) (node (lf 100617327796375) (lf 738675560435449868) (lf 100617327796375) (lf 100617327796375)) (node (lf 778315) (lf 6125057700878335901710) (lf 778315) (lf 778315)) (node (lf 3326245) (lf 130849266335812) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1543577607) (lf 3408249) (lf 1543577607) (lf 1543577607)) (node (lf 56628540203047) (lf 7896107270340352737310) (lf 56628540203047) (lf 56628540203047)) (node (lf 1663171) (lf 134150821412912) (lf 1663171) (lf 1663171)) (node (lf 860233) (lf 9003056024455457079316) (lf 860233) (lf 860233))) (node (node (lf 112710479093899) (lf 900815593925050414) (lf 112710479093899) (lf 112710479093899)) (node (lf 24741897609229) (lf 1135019267826745388) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921925) (lf 6125057697579801018376) (lf 44535388921925) (lf 44535388921925)) (node (lf 2007157) (lf 1062939679261065252) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 6715326490739862650896) (lf 12013723795) (lf 12013723795)) (node (lf 8929043885775664726162) (lf 954873085050912840) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254343) (lf 8707538819708075819020) (lf 65426915254343) (lf 65426915254343)) (node (lf 3326211) (lf 108856349327408) (lf 3326211) (lf 3326211))) (node (node (lf 10478164980977407000588) (lf 1134993977985187868) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 466997) (lf 85221681168398) (lf 466997) (lf 466997)) (node (lf 15101305037) (lf 972855590743572494) (lf 15101305037) (lf 15101305037)) (node (lf 3506479) (lf 8560262136579375169606) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 918841536031588368) (lf 11208417415) (lf 11208417415)) (node (lf 26940786663461) (lf 7379481348182792060968) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 108862053679174) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 9076545764274534137878) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 109964048269379) (lf 1171471) (lf 1171471)) (node (lf 1062944631225090188) (lf 123158188638254) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129757137707148) (lf 1062924286098276360) (lf 129757137707148) (lf 129757137707148)) (node (lf 2023543) (lf 7969885242734605287460) (lf 2023543) (lf 2023543))) (node (node (lf 810733704834072708) (lf 864785696119160848) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 101716973625493) (lf 1135023667752370248) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1044912086343614476) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211535) (lf 1062968266563715120) (lf 3211535) (lf 3211535))) (node (node (lf 105014031999119) (lf 1008906382558543900) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558540946620442) (lf 1044920335634071572) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1892581) (lf 8560262105793049591822) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 1099009158747635792) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 1351843) (lf 7379454321087469649950) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 891802896575283236) (lf 12685058221) (lf 12685058221)) (node (lf 7852564549) (lf 747678907372978196) (lf 7852564549) (lf 7852564549))) (node (node (lf 756683911430455428) (lf 123158389817372) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 89464347826477860678582280) (lf 7822338313941447966760) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535120437257) (lf 1108015261108060268) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943791) (lf 891795194960723990) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222791) (lf 123158725681224) (lf 11745222791) (lf 11745222791)) (node (lf 131403384938639) (lf 138551351476276) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309199059) (lf 1044909887320621064) (lf 16309199059) (lf 16309199059)) (node (lf 958553) (lf 972868784883105830) (lf 958553) (lf 958553))) (node (node (lf 963857191810515078) (lf 7896026197850478526480) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730989123407855638) (lf 891797947497889800) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509769) (lf 8560262104693537964044) (lf 123709622509769) (lf 123709622509769)) (node (lf 3522845) (lf 8560262128882793775160) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 7379517371482252951582) (lf 125906229502117) (lf 125906229502117)) (node (lf 1564855) (lf 1044926383417786406) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1098959680724041748) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 783720904101576748) (lf 24740957888523) (lf 24740957888523)) (node (lf 1400875) (lf 1135007173198659628) (lf 1400875) (lf 1400875)) (node (lf 118760746303624) (lf 5534689829625983565832) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315529777) (lf 747687702660694052) (lf 7315529777) (lf 7315529777))) (node (node (lf 10035389090457605734408) (lf 16913268771) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 3288702993) (lf 7896107283534492270646) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530389) (lf 6124985642184786214924) (lf 119311307530389) (lf 119311307530389)) (node (lf 1139544861982818492) (lf 1071947978161913894) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1261056277933637640) (lf 7896161305839299887120) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 9076653869361651925158) (lf 828747552983023628) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 7305649321597894688782) (lf 1810643) (lf 1810643)) (node (lf 3309863) (lf 1062968266563715140) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617368583) (lf 3219847) (lf 2617368583) (lf 2617368583)) (node (lf 88859811120685952352403462) (lf 1135019266887221278) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943860034904130) (lf 101165472284728) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 128108474212521) (lf 9003083046053221351444) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 112710479126669) (lf 954862087988478004) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926403915789) (lf 1135024765384966188) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162573) (lf 8560027915313891016712) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104664576213) (lf 828752495953510436) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1946329107) (lf 7895918111459421437968) (lf 1946329107) (lf 1946329107)) (node (lf 64325255864357) (lf 954875284074168396) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 738667309266403340) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 108857020432432) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 1134999475543408668) (lf 10537312397) (lf 10537312397)) (node (lf 106115288719529) (lf 1062934733740933134) (lf 106115288719529) (lf 106115288719529)) (node (lf 16980353237) (lf 828740402130911246) (lf 16980353237) (lf 16980353237)) (node (lf 3375413) (lf 1044953867785797712) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 123154966536208) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 7527082322370501181480) (lf 31339370061863) (lf 31339370061863)) (node (lf 14430036103) (lf 1071965573368102982) (lf 14430036103) (lf 14430036103)) (node (lf 13429720636300764741676) (lf 972859988790083606) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 81604190059559036492267526) (lf 112163273834572) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1433647) (lf 7822338317239982850094) (lf 1433647) (lf 1433647)) (node (lf 16040648847) (lf 7305739390291907379208) (lf 16040648847) (lf 16040648847)) (node (lf 16577781975) (lf 972867685371740196) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087519248516) (lf 1135001673761390608) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 134702322458773) (lf 1135023668020805708) (lf 134702322458773) (lf 134702322458773)) (node (lf 972895731106496662) (lf 828739302619283468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3408145) (lf 1108013059601662000) (lf 3408145) (lf 3408145))) (node (node (lf 15100797085) (lf 954868684588482588) (lf 15100797085) (lf 15100797085)) (node (lf 1548443) (lf 738675561106538518) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 675621311187435540) (lf 1876131) (lf 1876131)) (node (lf 3178821) (lf 9076897092324469669996) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3375445) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1134999475677626398) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 1044925283906158628) (lf 16980091053) (lf 16980091053)) (node (lf 16443580645) (lf 1062930883168043028) (lf 16443580645) (lf 16443580645))) (node (node (lf 900812294115631238) (lf 105563719753758) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 101716168335497) (lf 1135023665604886568) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 5534653800828964536328) (lf 57730333810761) (lf 57730333810761)) (node (lf 1958063) (lf 1044917583902015510) (lf 1958063) (lf 1958063))) (node (node (lf 9346855575561) (lf 123158993141827) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071952929991475342) (lf 1008918478797242420) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 1107960283043332104) (lf 16309182611) (lf 16309182611)) (node (lf 860249) (lf 7305739406784581795878) (lf 860249) (lf 860249))) (node (node (lf 7896026205551422750854) (lf 918839886764146704) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107957911) (lf 1062934733338279944) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311374647496) (lf 9076842996352382992396) (lf 119311374647496) (lf 119311374647496)) (node (lf 3473695) (lf 1044943972181000260) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 900825489194156062) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575609) (lf 10402431024) (lf 12953575609) (lf 12953575609)) (node (lf 15638257831) (lf 1044916484390387732) (lf 15638257831) (lf 15638257831))) (node (node (lf 24740957921293) (lf 900814488306475052) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745468587) (lf 963875884916981804) (lf 11745468587) (lf 11745468587)) (node (lf 127557845983368) (lf 675614714117668872) (lf 127557845983368) (lf 127557845983368)) (node (lf 663601) (lf 8560036937906308562980) (lf 663601) (lf 663601))) (node (node (lf 9731940489) (lf 6198808649475800924176) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1008918478931460150) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771093) (lf 7305577262904345001996) (lf 134704738771093) (lf 134704738771093)) (node (lf 2015422) (lf 9076861025044543668262) (lf 2015422) (lf 2015422))) (node (node (lf 221203) (lf 1135024763505917968) (lf 221203) (lf 221203)) (node (lf 9076653868811560468630) (lf 1044920335097200652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728667) (lf 9002749776382260445198) (lf 1728667) (lf 1728667)) (node (lf 3375405) (lf 1108013059601662020) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4765048839) (lf 878294295977984016) (lf 4765048839) (lf 4765048839)) (node (lf 127004935774343) (lf 1135024764445442078) (lf 127004935774343) (lf 127004935774343)) (node (lf 97926681115943859833552900) (lf 1071957876786708536) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1049465172316979368) (lf 6789140491931134230550) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 112711552835717) (lf 138550546030644) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421238059478307602444) (lf 1135006073821233198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939109294114947084) (lf 747672310303211528) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104664461493) (lf 8560118002699601379364) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704687637) (lf 7379454313390888255504) (lf 5704687637) (lf 5704687637)) (node (lf 93091568025198314593337364) (lf 963886881375436884) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 103367511432038939215052822) (lf 8560027917512914272268) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 1098987168514752560) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 1135001674566696988) (lf 1302559) (lf 1302559)) (node (lf 105565532897448) (lf 85222083657748) (lf 105565532897448) (lf 105565532897448)) (node (lf 6376054815) (lf 972855590743736334) (lf 6376054815) (lf 6376054815)) (node (lf 3522869) (lf 1108004263508508752) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1140924421) (lf 810737553593761820) (lf 1140924421) (lf 1140924421)) (node (lf 57728185999399) (lf 864791195287994408) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453701) (lf 127553751547984) (lf 44535120453701) (lf 44535120453701)) (node (lf 139104127590605) (lf 1098960780235505686) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9961448981879765196806) (lf 117660629778499) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 34637904994319) (lf 1008923975952810030) (lf 34637904994319) (lf 34637904994319)) (node (lf 15973531790) (lf 891787497708224520) (lf 15973531790) (lf 15973531790)) (node (lf 1112522164304265398) (lf 1098968476817162276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5838659603) (lf 7895990169053459496976) (lf 5838659603) (lf 5838659603)) (node (lf 9002839869819446395028) (lf 1135024768069320788) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 76971183210508) (lf 1777753) (lf 1777753)) (node (lf 3358995) (lf 101160439021624) (lf 3358995) (lf 3358995))) (node (node (lf 12953297041) (lf 7527172387765978988572) (lf 12953297041) (lf 12953297041)) (node (lf 1466539) (lf 891797948437413910) (lf 1466539) (lf 1466539)) (node (lf 1892515) (lf 8559964871516177481748) (lf 1892515) (lf 1892515)) (lf 3342661))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123155906789520) (lf 1135019266753003548) (lf 123155906789520) (lf 123155906789520)) (node (lf 4094074925) (lf 1062934734277804054) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 738671708118220820) (lf 1990819) (lf 1990819))) (node (node (lf 92918464454791) (lf 918820090991370268) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833158153) (lf 918839888374759464) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874311) (lf 1071975468972752984) (lf 57729796874311) (lf 57729796874311)) (node (lf 1135037413930598572) (lf 8560117995003019984918) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10671497359) (lf 16913006659) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 1008906384169156660) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5436416017) (lf 1107960283043233800) (lf 5436416017) (lf 5436416017)) (node (lf 974953) (lf 8781695104366632828964) (lf 974953) (lf 974953))) (node (node (lf 47832446984211) (lf 7527082309176361648144) (lf 47832446984211) (lf 47832446984211)) (node (lf 65424767508519) (lf 698139315229851656) (lf 65424767508519) (lf 65424767508519)) (node (lf 5973401673) (lf 8560181039900245147660) (lf 5973401673) (lf 5973401673)) (node (lf 3490073) (lf 7969885253729721565240) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1089541) (lf 3359063) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1135001674700914718) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 91269867372582) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 8560117993903508357140) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 138549068849182) (lf 11476770955) (lf 11476770955)) (node (lf 128104447385737) (lf 1008901985585709100) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135164195684672269221896) (lf 8707493781512778776584) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 909393) (lf 8707836062781040951318) (lf 909393) (lf 909393))) (node (node (lf 44533509398543) (lf 123159530078275) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941189365777) (lf 1135024765921837108) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 9076842994153359736840) (lf 64327135043605) (lf 64327135043605)) (node (lf 1007723) (lf 972868784883269670) (lf 1007723) (lf 1007723))) (node (node (lf 5972877321) (lf 7527172381168909221904) (lf 5972877321) (lf 5972877321)) (node (lf 101717107859607) (lf 698139315498287116) (lf 101717107859607) (lf 101717107859607)) (node (lf 761931) (lf 666610815545278478) (lf 761931) (lf 761931)) (node (lf 3227941) (lf 118753162035268) (lf 3227941) (lf 3227941)))) (node (node (node (lf 738671712145571973) (lf 3539313) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 25841275035655) (lf 138551351296030) (lf 25841275035655) (lf 25841275035655)) (node (lf 614467) (lf 129752774836272) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 8707836061681529323540) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 138551552737324) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 7822338316140471222316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1663115) (lf 8559964864919107715080) (lf 1663115) (lf 1663115)) (node (lf 16577880275) (lf 90165322580004) (lf 16577880275) (lf 16577880275))) (node (node (lf 10134659219) (lf 1008892088101863440) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 1135024766056054838) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 9002677717688710758412) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 1044936275599491120) (lf 3219847) (lf 3219847))) (node (node (lf 1286173) (lf 864778000342958108) (lf 1286173) (lf 1286173)) (node (lf 3825655849) (lf 747682759824424974) (lf 3825655849) (lf 3825655849)) (node (lf 6241820701) (lf 78069889368078) (lf 6241820701) (lf 6241820701)) (node (lf 3408175) (lf 1071965570347958342) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134610055) (lf 900799095143686160) (lf 10134610055) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 1008900885805629480) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821732469624815622) (lf 129752774836292) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726091) (lf 8781388851895389683734) (lf 15906726091) (lf 15906726091))) (node (node (lf 7527046286980976582794) (lf 123157516673078) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 918839888777412654) (lf 130303739076749) (lf 130303739076749)) (node (lf 129756131049612) (lf 74772159791112) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135041812513849524) (lf 1071946878650187812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 99516339626117) (lf 1134999474738102288) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916265447589) (lf 16913268928) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441649815) (lf 891789696731316236) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 134148203872304) (lf 3244301) (lf 3244301))) (node (node (lf 86441664369572064459407374) (lf 1008905283046899740) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 516147) (lf 85222083919892) (lf 516147) (lf 516147)) (node (lf 843843) (lf 1044913185855504398) (lf 843843) (lf 843843)) (node (lf 3506487) (lf 1071986461069115472) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 138553498763292) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 90170355744804) (lf 12953559213) (lf 12953559213)) (node (lf 7047258149) (lf 9076536755975767752724) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499205) (lf 963856087936163868) (lf 110510650499205) (lf 110510650499205)) (node (lf 57728186064937) (lf 7527172394363048755240) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729259986953) (lf 1108013062084804712) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 82468741349398) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 954873077803057219) (lf 11745222795) (lf 11745222795)) (node (lf 131403384971407) (lf 954868686199095348) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718232147) (lf 8707754990291166740488) (lf 7718232147) (lf 7718232147)) (node (lf 7986815033) (lf 828753594659766310) (lf 7986815033) (lf 7986815033))) (node (node (lf 100615985488007) (lf 864791193677381648) (lf 100615985488007) (lf 100615985488007)) (node (lf 65424633159703) (lf 85221278351368) (lf 65424633159703) (lf 65424633159703)) (node (lf 729161) (lf 1062926485121794060) (lf 729161) (lf 729161)) (node (lf 3440925) (lf 1062950674377605176) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3359067) (lf 4630585349) (lf 4630585349)) (node (lf 99517145063557) (lf 1008905283181117470) (lf 99517145063557) (lf 99517145063557)) (node (lf 1581247) (lf 891803996086911014) (lf 1581247) (lf 1581247)) (node (lf 7449927719) (lf 81369229721620) (lf 7449927719) (lf 7449927719))) (node (node (lf 7453250302387237781643) (lf 900812289282998307) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1044928033423917192) (lf 1135006073687015468) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 6789041405042750504968) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315726385) (lf 9076861016248450646038) (lf 7315726385) (lf 7315726385))) (node (node (lf 44533509398537) (lf 123159664312387) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288719377) (lf 963875885588070454) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726246480931749908) (lf 639588118269378572) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104597409980) (lf 972868784883367974) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 5973155861) (lf 7896125277042280857616) (lf 5973155861) (lf 5973155861)) (node (lf 135801968418967) (lf 747682759690207244) (lf 135801968418967) (lf 135801968418967)) (node (lf 680011) (lf 738668407435853838) (lf 680011) (lf 680011)) (node (lf 3162407) (lf 134148203872324) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617319431) (lf 3424633) (lf 2617319431) (lf 2617319431)) (node (lf 88858040197222780681601030) (lf 1135017067863932958) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 135250333057072) (lf 1728707) (lf 1728707)) (node (lf 860201) (lf 9076843000750429503508) (lf 860201) (lf 860201))) (node (node (lf 95117487743109) (lf 954858789453594670) (lf 95117487743109) (lf 95117487743109)) (node (lf 26941055082509) (lf 1008922876306948140) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 738665108900970504) (lf 44535388921869) (lf 44535388921869)) (node (lf 7852679221) (lf 1071946878650023972) (lf 7852679221) (lf 7852679221))) (node (node (lf 14161207443) (lf 864777999537651728) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 963880284305670216) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 6125057699778824273932) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 5369266224) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606868) (lf 864783497901178908) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 466985) (lf 891797947900542990) (lf 466985) (lf 466985)) (node (lf 16980386013) (lf 1044913185855242254) (lf 16980386013) (lf 16980386013)) (node (lf 3178801) (lf 9003056051943247773766) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355901063) (lf 963859940119330832) (lf 13355901063) (lf 13355901063)) (node (lf 31338833174565) (lf 1008901985317273640) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 972886381565771846) (lf 13490512007) (lf 13490512007)) (node (lf 1071986469458493610) (lf 828744798566744086) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 25839664226311) (lf 109964250579016) (lf 25839664226311) (lf 25839664226311)) (node (lf 1062952877763674252) (lf 138551351427118) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16040681671) (lf 1071931485487235080) (lf 16040681671) (lf 16040681671)) (node (lf 7986667575) (lf 8560181053094384680996) (lf 7986667575) (lf 7986667575))) (node (node (lf 954848892909928580) (lf 7379472327789397770256) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134702591025317) (lf 1135024767264014408) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116164759) (lf 1062926485121531916) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244303) (lf 1098997064119550000) (lf 3244303) (lf 3244303))) (node (node (lf 855771350710796430) (lf 1135007172124917788) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564861) (lf 1062934734143586324) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 9076861011850404134926) (lf 1925349) (lf 1925349)) (node (lf 3506491) (lf 9076861052532334362712) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 1368227) (lf 7527028273677414498334) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 90170356006948) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 81369229557780) (lf 7852564517) (lf 7852564517))) (node (node (lf 900799099506311300) (lf 138549405122588) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101716168335525) (lf 1008918477991936040) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745221) (lf 1099009161364930670) (lf 57730333745221) (lf 57730333745221)) (node (lf 1958119) (lf 7969885235038023893014) (lf 1958119) (lf 1958119))) (node (node (lf 11745353871) (lf 138551887462467) (lf 11745353871) (lf 11745353871)) (node (lf 131404458745999) (lf 7527172400960118521908) (lf 131404458745999) (lf 131404458745999)) (node (lf 14295916691) (lf 1062924286098538504) (lf 14295916691) (lf 14295916691)) (node (lf 958521) (lf 1044926379994775590) (lf 958521) (lf 958521))) (node (node (lf 963870386419851410) (lf 1008906381753237520) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93696104703966975552176150) (lf 85221278613512) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123709622493385) (lf 8707836057283482812428) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359007) (lf 9076861034940148318264) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 7527091324072197799966) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 1062940781927301158) (lf 12819226783) (lf 12819226783)) (node (lf 16040927463) (lf 891794095449096212) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 878297596391964716) (lf 42333143932939) (lf 42333143932939)) (node (lf 3154485291) (lf 900825490133680172) (lf 3154485291) (lf 3154485291)) (node (lf 127556839325832) (lf 666607514862911496) (lf 127556839325832) (lf 127556839325832)) (node (lf 860241) (lf 7305658340891777351716) (lf 860241) (lf 860241))) (node (node (lf 79724190736521) (lf 16913268899) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288670225) (lf 1008916279908171830) (lf 3288670225) (lf 3288670225)) (node (lf 134704470319253) (lf 666609713886167052) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577847487) (lf 1098969576328790054) (lf 16577847487) (lf 16577847487))) (node (node (lf 1261056277933621256) (lf 1008922874427899920) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 9076653869361651925142) (lf 85221546950668) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 738668409583337486) (lf 1810635) (lf 1810635)) (node (lf 3326247) (lf 1062977062656868420) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (node (lf 100617059377319) (lf 1008922875367424030) (lf 100617059377319) (lf 100617059377319)) (node (lf 97926090784102505085681668) (lf 972878684984377400) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108541542600) (lf 9076897043945958047764) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 112711552868493) (lf 123157383241780) (lf 112711552868493) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 138553498894380) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551661581) (lf 747672308155727880) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576181) (lf 7305739405685070168100) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 46731190509587) (lf 1134993977179881488) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864341) (lf 963882483328925772) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 7305649320498383061004) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 3547567) (lf 972886377069330480) (lf 3547567) (lf 3547567))) (node (node (lf 12684861589) (lf 864785696924467228) (lf 12684861589) (lf 12684861589)) (node (lf 106115288703145) (lf 1071941932995690510) (lf 106115288703145) (lf 106115288703145)) (node (lf 14832803997) (lf 7969822180245194080270) (lf 14832803997) (lf 14832803997)) (node (lf 3391797) (lf 1062968266563715152) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1140924423) (lf 123158389719056) (lf 1140924423) (lf 1140924423)) (node (lf 26940786663433) (lf 7822230227550390878248) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503777927) (lf 1098987171132375110) (lf 15503777927) (lf 15503777927)) (node (lf 139104127639757) (lf 1044917583901753366) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9961376916589078724614) (lf 116561118781524) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 26941189349391) (lf 1008918478394589230) (lf 26941189349391) (lf 26941189349391)) (node (lf 15973564614) (lf 828737103596027912) (lf 15973564614) (lf 15973564614)) (node (lf 16577781943) (lf 1044925280483409956) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 864786795630805008) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 1135024767532449868) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108004270019068054) (lf 7969822179145682452492) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3440913) (lf 1099008059235991600) (lf 3440913) (lf 3440913))) (node (node (lf 12953313425) (lf 963875883843239964) (lf 12953313425) (lf 12953313425)) (node (lf 1564851) (lf 747682760361295894) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 6789077440436839301140) (lf 1925351) (lf 1925351)) (lf 3195205)))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 1597579) (lf 1597579)) (node (lf 29140078370853) (lf 864785697058684958) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091037) (lf 1044925281758674980) (lf 16980091037) (lf 16980091037)) (node (lf 15638241445) (lf 828743699860488212) (lf 15638241445) (lf 15638241445))) (node (node (lf 900812294115631236) (lf 105564056305694) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 128105521160359) (lf 1008923975550156840) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 630578717843881992) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449976881) (lf 1062931982679932950) (lf 7449976881) (lf 7449976881))) (node (node (lf 26939175854093) (lf 123158994116684) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176664260750) (lf 1135019268363616308) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 8560262102494514708488) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 860217) (lf 828753596270444582) (lf 860217) (lf 860217))) (node (node (lf 1543675913) (lf 954868683783176208) (lf 1543675913) (lf 1543675913)) (node (lf 135802102669491) (lf 1071941932593037320) (lf 135802102669491) (lf 135802102669491)) (node (lf 123159866687688) (lf 9076861010750892507148) (lf 123159866687688) (lf 123159866687688)) (node (lf 3490079) (lf 1062958370958917700) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 918839887703670814) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953559225) (lf 108862053597232) (lf 12953559225) (lf 12953559225)) (node (lf 16577847527) (lf 1062930883168305172) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143965709) (lf 918828892922937388) (lf 42333143965709) (lf 42333143965709)) (node (lf 11611234443) (lf 123158188621868) (lf 11611234443) (lf 11611234443)) (node (lf 1679563) (lf 6789077433839769534472) (lf 1679563) (lf 1679563)) (node (lf 13577299093589848621104) (lf 8781397866791225835556) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 79724123619464) (lf 6641530507245635469328) (lf 79724123619464) (lf 79724123619464)) (node (lf 92487031301390908245950482) (lf 1135019268497834038) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1098999269854716114) (lf 666609716033650700) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1949886) (lf 101159633616944) (lf 1949886) (lf 1949886))) (node (node (lf 1286299) (lf 138553498664976) (lf 1286299) (lf 1286299)) (node (lf 1515577) (lf 1062934733606715404) (lf 1515577) (lf 1515577)) (node (lf 1663131) (lf 9076536752677232869390) (lf 1663131) (lf 1663131)) (node (lf 3391789) (lf 1108015258624950340) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 783715955024183312) (lf 9597689991) (lf 9597689991)) (node (lf 127005875364007) (lf 138553498779678) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630279) (lf 108862053597252) (lf 1630279) (lf 1630279)) (node (lf 128108541313192) (lf 738672806824542230) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 112711552966797) (lf 105565331415094) (lf 112711552966797) (lf 112711552966797)) (node (lf 95119232770189) (lf 864791195690647598) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104664330421) (lf 891802890871013412) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 7527028265980833103888) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716973740197) (lf 123159530963028) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748167) (lf 9002749775282748817420) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293449) (lf 118753162035248) (lf 3293449) (lf 3293449))) (node (node (lf 10551816850382935736334) (lf 1008901984511967260) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105565532881064) (lf 81372115238932) (lf 105565532881064) (lf 105565532881064)) (node (lf 15101305049) (lf 1044913185855406094) (lf 15101305049) (lf 15101305049)) (node (lf 3359031) (lf 1062977062656868432) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2751602697) (lf 105564056289308) (lf 2751602697) (lf 2751602697)) (node (lf 57727112241161) (lf 7379517376979811090472) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933166964805) (lf 129752774836304) (lf 48933166964805) (lf 48933166964805)) (node (lf 139104127590573) (lf 1107967979624464406) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9731956875) (lf 15033958563) (lf 9731956875) (lf 9731956875)) (node (lf 61026184060943) (lf 1135024765519183918) (lf 61026184060943) (lf 61026184060943)) (node (lf 130855441318030) (lf 74772159954952) (lf 130855441318030) (lf 130855441318030)) (node (lf 974965) (lf 1107975676206120996) (lf 974965) (lf 974965))) (node (node (lf 3691241495) (lf 1008901983706660880) (lf 3691241495) (lf 3691241495)) (node (lf 9002857884217955877012) (lf 138553499222100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48934106603593) (lf 972854491232108556) (lf 48934106603593) (lf 48934106603593)) (node (lf 3277077) (lf 972878680487919672) (lf 3277077) (lf 3277077))) (node (node (lf 15100780689) (lf 1008916278163341340) (lf 15100780689) (lf 15100780689)) (node (lf 1466523) (lf 85222218137622) (lf 1466523) (lf 1466523)) (node (lf 1990891) (lf 6125057704176870785044) (lf 1990891) (lf 1990891)) (lf 3162439))))))
set_option maxRecDepth 524288 in
private def p32869 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1114897819f1c0e450c7708c1708b2132c26b8d59008207540ba816f2006006c074512d851a3b1a865cef7227a44b48ae8ef5219645963848efea17318cc85c515f8cca1a22865d15d1dea457c75c804f22621d7442a87f70362432c76c515f8c76085c8af91639db20a7c8b0c3a904cd457e8a9915d8c76456e25591598c36195a8a3c1f707b944d62a58383033144b677b8eeb228e3b6489a912d1d71452e31a90baa26b014422282170c7a417c14f8e6304ce0ea477f91352201451e028912f010a1d843f8880722961c8477a9159228d443e8878684a2b3455c0d281ab1cc6381c2b49052a2af0ec48a7515584a2455477d82fb1d8d432e7708443005e116c886852521963bf41b88e06a2ab13d46db82f91d8d454e0d88ef4a13b42743fb50cb805e116c88685211dfa18748655151853e197a89ed13d1df1453e0d28e62a29b084431a8252a29742d475c51498c7a417a8a3c70b1dfd451631890baa287148422d8ee0a283069476c513fa25e42ea89ec6b31d8d44b6028912f225a021289dc1e91b6d44e617c8250a26f1114108863504a6119c1c1854b0df944d63ff913390a61d6c898c085225f00bc770512d8ec244ae3f88807216944a60d88ed8a24f0754020907aa24b1114318854d08cd448e22d9121a042200288fcefd0a4e381a88ec7f1100d446e00480150a7a0dc40b951198dfa18fc8385117906a1ed288ad0d10fe9158e2b185c0a2270eac77f511185f60942887c5ff0dc5443622186150a46116a885c7f1100e42ca231c44508c544262d0846b0b35441e026802f08b20214265819f0236048c0948e071b6e440c6ac51058082440e0ea90c2a1d30e3c87451018c62155423350ff906a1d7a87ec06101350eee322806508f10ee61dc83f7077543ee30e865ca1f3014c0518006a1d3084487450f784220be412880f521eb1ecc879c8490edd43c630285f921df159c23c50ed801a00240c950eb80120652874c62b00b2094a873c2a9070312c404f437d87020fc41be501f80e2407a815c4392055066e21a873c832f066c00a81968473085402182388dd712fc27c46e7828e05b2346c6eb0be21b9a345c68d0bde1a2a872c5cd09d91f0642287c0a1c71b4c5b040ad89fa13dc0568118a1c31ffc85a50df856e0c2286ec0a501c1436e36086e4a1b310c41d950d78c0e009286ac1470329434e0608a04a1a3214c3ff90b28447083c01982d50445433e0528118a19b404c20186c90699432e36086e8a193085c863c64704d140be215902e8fc721443f150c585d60bcc15f80e2a187029407150c1838a06fc07150bf8a2a1b2a84bd0971ec142f610c82bf004942ee0289098a1730e1c12950b7802e182285ac6352167111423250b18682100a857c3f508020ba2856c2170c861822855cffd0eb542a60a785630a3d429e0a4816ca14b0a74321806304c9428e02f907ea143263436989b8a13f02143d2c7a5213b21543ae47cf90a61f3a84dd08b103142662228465010a1ffc429875a9043214441050979ece1c047b45095823213e2849c6090d8e1702848c6370cb1423e1e48b2a909f083c80e82268ea31d44427508d88861162230c44508c1422e42987fea11316e42df84e4a10f083c111508580c2025a841c4430c1a124c22c47a78ece1e9a840c6c30b8141fe15e80ab023141f636f8730a0f7051c0b740eb88761cfa073c0e7001603aa83cc6f90e7941de0dd842502fe078a83ac6db0daa1822839c42f0e7a18fc20985cf0e6619948335071885e1cfa837c5dd037606040f0906d8ab220ac3cd506b8bb21cca834c4c50d261cfc1fc866ea0cf1cc439986c10c4218220b8c171001a05d2832c215007e18941b782a3047d027e04f800901391d1e00387470e891e164288784a0c710e43a050618c3e0a6c32d505f842e0e9c14f8266a0bb183c111505b8aca11e282cc20b0ba2081282bc349080541560f4905502311c3e3878f8b1f1a1c347c9470f8e1e3f543888fe48e1f1c8c3878fdca0ab006c0ca5053828e0662828c5130b81413e2e985c0a09b15b42e04bd797ae17023fdc8350ff5412e0f4819300360462824c8550f491eb636086fc8e9f1d3c3d640af838a02ba823c6410c920c6a822c5cd208712fc272504184d2190c3238740a07f191c133503d8d3a40ca81dc21704d140e62068440a06f05340c95035828e064a819c4bf09f540c62ff86e4a05f0af418f502d8ba61502815c69d0e7d40a6207844090831fe43b3c8490ecd1dfe420877ea04f1b0437147dd8b9a13923abc7570fb940962e7902388321cca810c8550fed407e3248266904f216441347bf90ae1efa415c751105540763fd88350f55406e2ec84eaa033103c808483f8fb221443c747938bd61e4c41f50178c9e01fc67550158cca1a1a421c2bd0635198631c86568cbf197c2f686608ea71d4c4214323877a0ff419150138432086c2015011857a0bba807c4c30b8140363a9877902611e3642b878ca01708a420a82e88faf215c3eb5009889a113c2e050078b021434296500586be4002801c34120030af420a84028eb31d64413855887d70c241f583949fff1e8c7fec8530f5d1f2e42287ca8f8b21643e245438a26150a3cbc8590f2d1e7e41b879e90731054175479390a620e23aac7550f253fee0dc80bd03a204c47fcc78d10ae1dd27fbc4c509ed) (ReplayFast.packedGroup 6 0x3b1c6db82f922e9444e154844500b6444c2588ef51dc2068c2a78e070f9e00f46ac8095006a04ec7638db70146448c75c86350e8a0be42338179228f451c401512380b6111410b863d04ce09941d482f51dfe4664880511380b60aa4222809f0136003c013803d00763b847038d59028604ec7638db70e8a3ae431e82670cba43ec1d4860b1dfa3bfc2939123220115362a5854d2226066288ec63500ba0844222813b1d8e36dc05182f922d20f740fb8193032e05042a5800708ce44743a651698c6a08441c183ab04aa3bfc3db911d2249451e424876f01e943e68a390ec8e8b18d402e8211088a028c17c90f90e9a1d2c3a287f1106a215440387b50eda119c12a818901e945567758ed922aa197c2588ef5035206bc7318e070f9e00f46ac809502763b1c6db91690146015c10b863d04ce09941d882f51dfe46768cc9124a2d33ae413a9168a2ab3b6413582a11d723b1c8aa84b11dea462631a805d088a0f242c4914d22fa119a8aac26b1db2462404b83c9079a00f48aa8990a3134674731813d23123562883d14d21720e0c8838efea33f18d402e84450f621edc42a87f10fee201c233854b0b3a450c01a8ee0a33b18d402e8445070a45343db813d02761fc46ac8db7100e028c87b818108cd466e859919981f2465e8798802a22f445c12a51918c7219628c4d169027636da8b4c63500ba084422282f90146094487b87b10f6e077442a87f10e8a201c233854b21aa065470381410062001a8aac98522a3266c1a0840d06ed44b675c8ed902763b1c6db827505f229fc536910ba1b210c41fe8318a2071fdc42a805d22d11f3e01d813d01291ebe3e787aea19718d402e910a862300ec134c13d012d01de77b90cb04d20c448a88ed900ee440c73190ef1dea06b47038041225244b477e51298c2a3b82881c31122063b1a2f2c5e50bc60e1412943119dd60c44763505f8a7a455477043118236048c0948db71ab20c4477a81b1035a069c76c8e071cc601040ea81e90dce40d41e88204862346440948d59024636dc03f80770236305c8c48ed923163bfc8948eb9042e18f482f826504ce398c188830b0736067c2018e07232b10fc1b483dea317182c8c55191825235640918db70236464477a81b1035a069c76c8e071cc601040ea81e90dce464e1eb8204a32304a46ac81231b6e01fc03b860b0236462476c829f1d7244a477f918b9dc2185477e86c12316381c0cf8e6303d2463e2b4918d8756065a8c5c3710a7a1ba28c4c1a50356398c70381e9008207540a3907b032a1644103518586e20f7a8c1c36906c2100a8b6c5cb0bc142e610890b8a2a306940d88e6321de3bd20bac1d501c501de03f807702ea09a68c28d5882eb460c76381751dd609a477f91511d7218cc108811b2206398c0f490cf05ea09443d888550fee43bc77a916d1dc143be31d844b21dd440e31d844b182e069c0cf8ef51c0e12ac8818479097e157c2e091878bbe14ec2d0515182ea3bac31d844b22a2417c76c81b11dea43be25590eea30b04a476351839b6e46060918ec6a2a3398c0ba8eeb034e069477a8ed909564542895c5fb0bfa00920bac17522563ae28bfc445071e44048a6917da22e2012895c2691dfe44a4763511f8706447c8a65129842218c4028811b024636dc8948805106a1ed48a6825107060e3c17a904b1cc505d61348eff00a23b1c09181291b6e3564894880110aa1fdc89784450c7a085c60b912b1db2417c14f8e6304ca099c0cf843106160e6c7038403008207548a1836902e944a631890b284d33b1c0918db704d23bac82d8ef52252069c7318571075607a40cb51078ad20662134c2691d723b1c8978635088a013c108811b024604a48838db71ab23b648be914d04a20e1417a8e6303d2433a8bec7b110aa1fdc895c1a50356398c7038147008207548a1816ea23f44ac3db5107825235640918db70c6a013c1088639023644bc770917308b2094417a90b50ffe214c3ad910688b304a46ac84450f621edc42a87f10fee201c22c845b08ce132c2a591030f5a447a8bdc5271df9441e222804f2096398c85a819f1002381c42a80410fee441a8b9c445009e0e0c1d5914d1cc61ec43d7885510a61fdc3ad9107033e0104703516d805e110c0948d5908b2116c26585252206381a82dc44b0c7212ac82d4269842e18e4134826707520ec48a7d14f1db1455e31690b2a207010408d8123220636da134cec7024636dc14f8ed90c7209a289fc7171df909a610b915704d210e418a873ea1973bdc865913f22da45ca8bac2552217442c3db516da27e18f4770861122da3be21c3c04f070e094c899d1330f5d455630a8efca27f4554305913f22f245d28b1c6c5080545562f1913f0bca458c75c804f22621d7c41a87b522a9458e89f863b042e458c305913f22a645e631d84ab0cad45de2f190baa27f3bac2f1913ea25b07541b886e6a1973bdc865912d22da18f48b9516d8c3609ac32c513d842e099a896d12d227a45b48baceff0e123bd28b6d1730c7609ac10b82671dea0ea4894513da25a18ec225826b095611e487d856522d944b67758ef904d644b476c913d22e73ae48b8c2771d8d45be3818efca2db3bf48b5c6ff1dfd45a640090b4a27b014422282170c7a417c13382651cc60ea41d08eff2202200442a87f72279459e0d38ef4a27b)) (q (ReplayFast.packedGroup 6 0x201c6ac863920bd356676c8ef71ab2187489f4d5980e611ec32b8ef680ef01dc7754c178542026a3fbc1dd03290d8677587f706c11dae429876a8fef3bdc3fb87ff855201cc23d865f1ded1fde03b8cd28fd312fc2e043619db20d843908ef486c30d84775476f807a026a1b0c3611d7218d402e82111db21114039847b1dee3b1c13a807719a6438488e85f30bea186c7708ef91ab236dc17c87ff04a21ec43d9885510921fdc3b787e9182e381c0a3803d004a3bf605080f8982f3b843058c17006e11723f4c4d70fd1356677b911d0c363be477085f50be60d8403b8cd321c23ae476c8ec704ea01cc23d8efd028e00f488b9107004a046c09b87b10142356442a803505a6135c3b280c69dfb3bdc88e861d1dfa438476c807308f644a43828efea25315a42ce859f0b96151c28b912383d2065288ec36100ee334c75c8ed91d8e09d431a805d042201cc23d911d1b6e0be412887b310921dbc3ff80f901461fa2883c05d220d44761b0807719a6438475c8ed91d8e09d402e807308f63bdc3308eff21721edc3f888070276025c00681e90c6a017422281950a9611a288dc6c70a8d444e09d8096a1c30d8403b8cd31d723b64763863500e611ec73183850342381c88b811b2345417e77f855508d11ffe08f87e98622356203bc07700e50e1e084809e86c33b6477b87e9070e3bfc1b0861d0e0a3bf23f4ce631dee3b64039847b2282334c150919c86c33bdc31e807308f60d8432e475f90b21fa41f643879dee18f410b80730762099c1b0c2a119a601de2418ee080e73bdc03b807300d636dc0328cd300de398c0388eb90092459c76384ab042218ec13b812305f244c43af88350f6a1164127863307063bfc2b286fd0be2195a039c0771dee3bac1c3807300c63ae402f8db71d8e0be402480611cc618d410882a9088a002400983611dea153c2338801100a215441a87f70f6a09541c183db1dc2068c70383711dfa44342918615006a11546ac84cb03aa04f4071436180c63ae402f8db71d8e0be402480611cc618d410882a90012005425890e7023604f46ac83611c0e446c77e9129233e09541c1838f07b60f7477f836903fa18e40b7865d1dc214ec83e861b1df20bcc27682d309ae2b321b0c14300621d12039cef700ee3bac1b08eb90c6a334c0398ec700ce36dc0248277024644cc22cc21104ee44e2039cec706c23ae40248e631dd6334c82f807f22fe3bfc31c81a71dea44bc0cf8e0700e618d41c38445001200540948d59231607540b78ee1223a45cc3fa845910a645343ff818308cd417e6698e63225e0d847758eb9009245c40428635088a1d843af87f1106a201c3da84670306453277dd0590bc2082a60bc61d22f63b821b0ccd300da398c8b380691b6e01b47318387053e18f47758049002e002400a912f033e381c88d8c1723020d8260bcefd075245aa1b0c445182e0f6c1ee826306c20da421582f508060c3477d91571002200c42a88490fee1dbc88e80f902de028c0ea8d58870f3bac1c38ed900c2398c88980631d72017c6db80611cc63b6422280490012005400984b10342381c8968087224643847638853023e1fd46ac81d51dc205bc071852120be132c22a512d9d723b647318385225a027a891c0631d723b640308e63070a017c6db80871d8e264417c83cd12f226141a090d8870f3b647758cd322a63b640248009229e01b40338eb91b6e44bc22281ab1c0e0e1c08e90e11ab2214c89387f522390e1e31a827b042244bc2228085070e1d743af8eff10aa20d42b487f70f6a44748a6907b0b360e0c0fa8196a23f186c8af511da0be450a2a6c5e3216502761c2914c80ef3bdc03b8cd30a9a046c04e84af223a0aa404f511d895e046c76c911d21de3bd48aa8096a23b046c7318ed9095e45a288bc03d012d02762a6811b00ee334c77b8eeb013a0aa404a911d22923ae488b8ec6a23b01dc6698ef70a9a0274154811b012a00f470390e71dea068c731409d9dd6046c76c911d013a0254258803d2245447676c911d1cc6111408d826b05423ae4763821100ba18d488b8097096245d488f8467100a20d43da914d04a20e0c17c913b2069447e2a58eb900ba051c88f8198a2eb3b64891d1231de9445e31a805d0422046c005800d0076356408f8db703d204640c990b505ea0e0c88b8804a23b046c8ba911d013945d602d8445023609ac1508eb90c6a0e148a687b70fe2201c233854f1dea12c48b4d175012d153603b8cd31dee45a42a651a5842e407a8d1c211027a04ec6ac8db701460be402a825522df43d407c51698c76112c257847922d243bc2b88ef51dfe468c76c82a921f645ba8d1c63b089612bc23c91690ae23bfc87787111de945a6257916923430aa432f51699cc63b648898ed91cc612bc82d9169233b026c8bac03d0342381a8b4ce631db23bfc1c482a1077226440d08705211e381c77e82030a7a16822a4c03d012915162a285b50a914596051919ca2ab00f4891c1af1c0d4476258911383523bd287cc40f05d11536775844500ee334c77b91550552444c73191491d72017431a90f909623bd4770911d012a003401d854d1ab2119c40188490ede448c87681dd03d236dc76380a305f203d2891c3ab22c944763e78d59006a447287cd1131cc6452475c82a901360aa404f863500ba084487c813b0706) (ReplayFast.packedGroup 6 0xe0c8294031a2d211146d78eb11aa2084485a8c1f014600c440383830e9a05040cc51a384d6046c039847910b246b431391899dc245ba386cdbb0e1a36fa8b7cdaf1d623b3c6a8805522dd306e030809b04d6025c09e811b03d601cc8d991a7234646241b9848722d23af460d8d5ca36701848d687ff0e71410682091b18d7636ea8d7c05505f218ac1285041a0aa1aec75e86352096410460f51ad8c8211e28d3c29d1dba121c76b51a39b76121c6da51899d8a121c765517f9b76124c6d951339d7a124c75a50f59d96124c761504b80aa0be412890f501f93b8635d86ab1e0d307e85a917d2299306e17c80a30c6a4502441c0f521ea093a1b9cdb51aae028c75b8ec505f201548c580f9028e43cc0cc87b30706093a17bc37d05ee36f21abc4d321050bde1ab8b0a83d7018404d80611dc20bdc1508097027a07ac8d1885709fa18dc8ce904a83d7046c42b919d10aa220c0a390d5038207ac0f884f920f61b9c22684c7004a404c1b9853e9107215c135918b22e606bc8b48db91d9245c475d455380ae45c217ed13321690bde1df806122fe0ab410b918900c201cc7708097023645fc18884fd077e0ab442a9055234e1c7c0e4c44502ee3b2c6dd8c1b183e3c2c6ae8e0900ae18c405180312166200c40390f301f203dc17b82fd03ba06540a0874d0426244c2a981e30f321d2420281c903b6220a8d5c4d31dbd46a60188746a34f1a7480f517f877e018442c82ac9dc30184770809722fe468e86a919f83f2167a8bfc06122fe215c8ce84fd0c6e412c770519d8b7613e28c5cec51b6a3adc7028d5704220be402a8031014603e43b690f30f66093c12883830bce06640a08746a313051c27c844d098e00928bfc07322fe4606243847d1dc945fe0308073077e0ab442c917b9dde124c76f4ee1877e01840398ee110ae41ca770c2ad10b23b828bacec5051e3bba8b9d1691c0236846ff9171a16a18d417c9132a2df028c181914181f243d41284ee19dc23bb42438f00a26f42d431a82f904ea44ce40387b704a144068808ecb04ea3af2880c27d051e3ac287bc64304c941ce8398eed08fa3b8a839c491090a3b7a82ed16f04a9415676286bb1ddd412e32b859d0b3e18742e58546a08307747fdc383032d3b8624e84851ddd2166324847890af18ec23c48558b6e13e2429c05d226d1d1608f874490a3015487b484988163fea422c041228120f62c791889077019c825483780ce415241ac217208120ce03691329063012c7704459809e11622f2c0590bc920be02e917e90371114880409d80ba02723f9c20f20b91fc68399070839f06e40e741df8376077a0f2c1bb03c9089e1078226844b083c11241d1837207420e9c1b903a5072e0dc81ca839b06e40e644558886115222bc44308ad1176221845c83cf06ec0f341e38376078a0f0c1bb03c109561088254849f08441274467888a119a128c21104a111a622284688f431fcc3d047958fe61e523c4c7f30f111dee3f9877a8f0f20dc3c3474d8fe21d323b0c7f10ec11d2e41a874a900b20d44024771906a1dc23b4c8350ed120564228814901b211440647bb908a1eea3bcc8450ef1202e428880a8fb321443ec47b990a21ee23e9c8570fa51d2642b87489023215c40847eb90b21faa0a2c85902891f7e42c87de8fdf212440d433f90aa0cfa3b2c8550ec91d0e42987428bd720f42f547ed907617aa2d9c8330b651fae41785b28fa720c42d943ed8fde0fb23bec7ed07d91d263f583ec867f1f4c19f41458efa0512003c749000d1d0e3a180068e971d2c003474d8e9a001a8abc05722ad43c603790f0a2d701843e7514d80ba45321ddc44b0775429610b90a48447184c11150a9889e42a285ac05d2169418631e906082a3070c0a842c784320b1a132c21704c9098e10b826283b706fc0ed4241842a090211fc215047d08ee10a823a847b085411e4261842e098223cc44b08f10d3610d834c8a3f113c28f41ef838207ba81fc06d207d1ffe32287fea29301b48a45079886a41e28b4c05700ba36b28b3c3fd07f20ed28b0c3db081a0f728aac5130ae5454e3b587f4a29f0a7477542f38ae219141d587ac85db0bb41f982f2a287028c07c514183aa05b489fc01b01c1400e256844b0aca0eea189c6650d090c36218900284cf0a740318217214a190c186831304cd44ce0a39132a2770d3c0b9513980c60a7476c47b78fe21eda899c3b10331099e133839b8736100a898c4bf09d144be3328ff6a25b18fc3328608a07f085c1d8903ea2530bd407c511d87520f72888c17901ed441e25f84f69db3085c76c481f90ae207a77bc4451ded43be108830304a14386293845b8886116a763c4ef0b81094e108825280e701cc7634465888a0e0c232914ca18f106420144658f6e1fc4232505f823a0212232c80708c9407e03682170762431a77fc62921653bae10b8eea9df3043c0124ef78a9e119a77ac21122213bae1d3901e9dc318ac22c40738d7201ca76cc64722c13ae617184029cc71a748314e078b9a1fa26dbc06f21dd01ce0398ec680ef14d42e040739dee01cc30d86b31df101ce039847b1dee01dc669c63b0cad1ffe225806f0ae211e21b0c61d0cad01de03b8cd306c21ffc77b4d5988f6197a1b0ceeb06c201dc66980631d7218d40308e630092111477b8ed91d8e09d404e87b70fe2))) (q (q (ReplayFast.packedGroup 6 0xc4730805300e602744bc809f023604f46ab80a3235603e43b588190a1125e613582a912f244dc52686bd1d61293602b917123763b024bcc2a90b32398475b8ec512f2049c17c805304d60aa476b8385049e1ecc87980f9014604f46ab4a35946a29340bf8b34946b060c0c08a3483d707ac76acdbb1b5e399e35d807294ff094c8be8466942b46ec6d841eb813a00c403981eb14fe027c09e91bd013e046c50a916f1cce014c77390b52346201c0bf81810f6e095417c8ecb1aa2467c7614a7f83d60274018807314fe049c548c6b71d9529fe8de805304d6264409e8a7f15223b5475e8d4f233e3ad276acc1f02fe468a548ca911ccf3af435d8eb09523307c0c491a294ff3bbc75b8ec51aae18ac78349858706307a0f5c03100e601948d68e670136009c01d803d03d63b840298ecb1d623b0c6a88e010422110c05183570286261250aca7f06462a440c08a1494ff2a440c18a7e9ccf019423c8627235a0274018807304d607ac733811b06224622733c065012e00ec8c089919352060c0c0899106462542578c2f904a107ae73286a31ccd027604e807322fe1664578409d813a07ac60dc2a10cbd07ae04e806310b2414a04ec1eb006201cc60d904b013e046c09e91b300a643d423e809d0b3e080c1ee83831aaa3b0c0518eb50c6a0be482e409d80e6306c87a847d1d6a01cc60d904b013e046c87a847d1daa02747614007800e03e204ec275013943d68998072a097306c03990f52096049c762847d1d8543d675b847d1d69412e0398c1b21ea0aa476a8073183609ac899847d013b01cc018910b00a644cc31a809d0f6a20142348ec30302412a899c6bd1d89442e35e8e5aa1eb306c829d05300e53c1e05191c09dcf18ac31a8eee932b06044ca4c1b806201cc03283bb10ae46b423c8627234e014c87a809b013e00ec08d91331836028c773830322163c2c2498ee89dcf3c1c2498ee6a1eb01cc018806510ae11e431391a700a609ac18890f51836049c051913323830be48a051bf824e412a0f5c1eb00e5442e1c7905c92f33b5c7308eb7070a3b1409382f91322442c4bc513780ae397472c91371cb546f672c80551cc2399472d827922e146ee1c28c1e9dab3b5c23e8ed4a3730a840318098a36f085c321913d004a0d1c0a85101a2023b7475982791d8146d62f1908ca367398423e8e5e800f43cc00351a79cca124c72f519f806a18a41ab918ba242119a8bdc03506ae18a488a51758fde1fe20f5d07300ca215c0f58ee309263c028b9cd490a9e356a2ccc06510ad0dce37e8323886607ba17bcc150b8107262188322806301cc0308031001a009c01d803d03920dcc0ca819903ba0e0c8ba809f023616640fb8ef31b5e45a46d091490c7a36c487d82f6a2d345a46d68c1f216a18d440387b7065a0952779c0572346220c81f863d04ca0bd407e876d21e6408440190b30bc618c47748d611d7f134c846488380ae353c75a9151014603dc2a6c76d21e64084401854d211916668ba809f023600c40068061032a07740cc83730392215c01e803b004e01cc6da8d571dbe381405184d303f2220c31e826505ea166422b87f50ed603ea2ccc5210a4a166477648839d8a36d46ab80a30706220c75b8ebf00aa0be41d580f51de643cc3199172910736d46ab8ec51d6e049c441517583920a84018808d04d60184006819907060dcc42b803d007601cc8ba8c1f1b5a46048a886eb134d45d66da8d570242462a1b9c0610392215c018803b001a01cc839819503ba0dcc8cf809e9d7f3adc76b82751d890dce578806104d60a841b948838146015417c888295e336d423e8db286e746041b9847d1d863ad431a904a839301cc0e49040930b1d0c3fa41c9930a027c08d8061006200340cc8383032a07745788073007645ec01e802709fa21540fc86eb1d7e40fc1d3864304ca0bd4549917500ae072407e862921e6200c8595175a2ea3b5a75fcebf22de015c8d18d4f1d6a3af4051835722a603da8d1c057216a200c87980f701fa028c17c8d50a2df3bbc75b82791d893afe1b98a8f183e4542578c0730062003401d898522f6018423c8859235a189c0ca8199013e0774219811b09f60c8425f8af11b7634ac6d98dad1b5e134c13c8a8e95e345bc8d191511d7e3ac417f8af0a347469c13c82f91dca468c6ae51a79d9e3b0c6a883032347134c578516fa2de2a3c8259150a2f701848bf8c1b20a60484051847910b2189c8998055032a06640ee838301ee43d487982f922e71ecc12a498580e62614820cdbb0d7636ba4c2d17300e60184018803b04d600340ca81dd03320e0c820808d007a26148c088550dd645ea8c0c127024235428bdc26b00c20e0c8208c1f00ae269c8a883b1039218a4859880321e603dc05186bb1aa145466a784d31d6926160138eef1aae3b7c70281210146134c1ab87f90ece03140ac898507a645428b9c061006200340ca819908661ffc8d68740a08345fc60d812101464104829d18122f5410623c88590c4e44cc02a82530f6643cc07b4c1b9aba124c6aa41eb893a1244772403180c2026c030803110ae07ac039826b05420aa47598db11d823b5c31a82f900aa049c12887b321e603e40518097027a354a018c1eb00c201cc04b809b023604f460d91a300620a7476e86bb1d8100c6135837320823ac40188c1f22e6) (ReplayFast.packedGroup 6 0x15c42a8255232e118a001cd5d00ae01cc07b80f30542018c3e7863d04ca0bd401884b108f6452481f80031ab63c1405186312335000e02b8d55103243540ee80031de643cc01a8803224a358240cc8191aa606bc699481980ae028c01a80f9103243cc2928803224a383a6aac0571aaa45947744d5d81ee03cc01884af1dbe0a8403187cf1aae01cc269847b09fa3b147028edb1de121c602b846310e2200c8ce90f31dfa46da4cac03101e612bc27e48559dc6153c72f46698f2a0742079c0f700c600c423d807301e6117c02b8855053a44e43e786691e1635743188121014642cc40190f301f20bd485284fc8cd3215407b8063053a1f3c89c80731b7a01cc0798057006211ec31490b3100643cc42a80f700c60a743e786bb132a354485280a32251029e33480a69033028c26988189b6b10a4220485580e6215435e8eca90ab1aec42a4db380ae455c17f9198932b1aec3518ece81f7191c13240f3806201cc07984ad20a903ce03980f701f60a7403187cf006211ec35e918101e63b2a441c349217d095672f8d5500a6450a079cec31aa20d5c26980f281fb0b1430440fb806236d412a400381fa000c07d42559b66095242acecb0e3e3b023f7c5bf09f111562fb8684874b19b4053c0a7058d095612a8eef09623bb212ac4ad095e3c0207bc0f700e61af46d741759b5e12bc8d840f7806201cc0ba8eb101ee3aec2588e6081ef01cc0ba8eb1024e265402b83a5006211ec07b8e590a9e118c40088030eca43cc3f78255027a1f3c009803b1cc9095675a81271a9e45440518035018e0ca407c40f7824e11ec030916b1a9e015c75a9151006a220c0ee90d51bfe149407b84570bd244520bac0730d7a00c412a84b108f6265403990b5100240841d28ee71d923b0c72d8855023646040d181a900761f3c7008ec1002600540ea817502da05bc26583710a423b4430a845490ab2654039803108f60e947738e5b04aa12c4764854f1d86117c75b813d10a93ade85a88010422015c22291a31aa2028c01a81790e8d0956018847b132a01cc85a88070f6e200c879863500ae117c548812705f203f412a8eb702fe46f2548ca9100e53b9e85a88010422015c222806122d646048d18d5103ba028c86a81951c0205048d44eb79dce03f24cac03100e626547588eb7095e398635d8ebc9c0b1844051803505a621060638841211926560398031074a3c2482a8edf09623bb4762847b0eda355c01d813d22d61f3c7308013002a26540d18e0503aa05d40b6816f0ba60dc48ce853e8edb0be409380550ed93c2602a847b095a12bc03287cf23023c246ad8f011d92028c7fdc62b04f24702784d1811e0e1aec17c80551dca35743b6c0a3006a134c07c876d20421d9484680c70bc60ccc8e04f078e3a3b2a773c1dd1ff6095276dc6370c361962732c5090346132c0ba8dfe9b7b04843838d609b6b1c743908edc9b671c7c76d4dad8a4a115a695c61d2321306e2e685e0942b174c4dac4bf09c5265673081a91dad261621a840292fb03f40bf82549227018404a48558afa21542f089ba90df173c39647f790aa17821cec39d03311c6e1b8853e81ef110c09080a309a603dc3fa845681ef1dac3a180f702821fda1d2c03108f609ac1d284b1095e194c154871b1d661c8475d471b90de36c46dc8db50e361c446de8dbf0d82261437e486f80aa21bc77691711d9121be2a885530e423b5a2a8c7211d810e96018808b01260244135847b00e60ab450a8dbb1d7a3b2c2a98eef095a3c0477289b50aa2189c3198f0b18360f541d281ef1df51546732826b1d7a154c777844b05f2049c02a8af1237e47043d881dd014200040519021221a357478485511e1619143d683d5040a075448945519cca3af4376838f0aa22654437897d034600942188e0902920ef24dacf01136a189c3198f0b0756306e3d687151e1126d67808127237e07740ca90d5029e16342c489b5137629362e58540946b05fc1274a158d6e01ca4c8c1d502e125e684590b483d7173427140f38ff21fbc284409d8ba6410a018c07300620274079806310b207ac6d48db500b622bc04d8027007600f46d98d2b1b42134c4bc8dbb0c7a068487d8db11b7a44e430a85271b7e1174890881a92f3016c8bd48af854241020f5c0f3183607aa40cc0f922a6115a2cfce611cbe352402b80a309a615362a680f883d703cc0318859013a00c403981eb00a6167c04d8027007600f440c86bd115d244e0d18e08915f3b2c761917b1aa1206604f811b00a63bbc76f8d571c0a110c1ab84d30146050c3fa87f90ed61d0c3b38913115e031c0c080f5064a3b122cfc0730062027407981eb00a6018c42c829d103225e40938991027a28542cf820303f22d3c0c08a3c942b285435d8edc942b06a46ad8f010c5242cc400902106ae3b8a4bccecb0c520c448598d51100240841ab8ec290333bbc38f8ed686af00d41ab41eb9cca1aec72d40f381e636bc0f585991b6a36b40188da9013a206404f91690706060c51a81f7169d206613582a9142903ce0798eb10d7a01ca079c81900ae01cc2228031013a07ac4bc809f0236084431a90b51002201c3db8a4d027a468c0bf817904aa0be40798d510e8e00d47614b358c2a116a526d0b5100643cc02b809f0236396c17c80f9014604f46a4481983d6166475b8ec505f2)) (q (ReplayFast.packedGroup 6 0x35547bc8c95050209d47868dbb1e7936c600183811aa929de0d08e5294e7132c85991212119210602a884088c7355431380031ef212c47f5846304d60a0432e861f1e19118e0018f7908c629cc79e86350c5e3f4c7f98db709ea3abc6f78059070a0be41274a73800612c431383bf192a018c1508dbb1f7e1dbc87d8f0d1ca60df47fa83530a4e29cc53b847d1fa621642c88a7888c7000c25885e3192a1ec43d9904921e6118c79e8063054236ec7df876f1e1a00dc7294463800612c47bc86350c5e3f4c7f980651b6e13d47578def00b20be409380f90622118a536c033059e421a01bc03706a6089242ac059070a094a420c0a3023e47022d9c8210b651536312823e8007000c6d04179807e026a001c179000601944208f0d007e12bc04d417990823c341538ff11fde0a8c2a6400390823c340bc8fef1fa636e47f8848b10aa000c13582991e7a25e42a98f7890ab04f40bc40039b622104786803f1b3e000c11f841514d9000e7f78fd31b723fc4245862910aa2104786803f0c4a3efc7fa8035221a1fd4845800321fa3aba536cdb120223fbc7e98db91fe2122c42a88411e1a00fc0bc8f791b7a3cf453689789b7b018c04d4a6d84f20be45364db99fa63fbc6dc84851fd536e60bc897910823c34153861f10aa3f4c0bc811b027a36e26ddc2a7007e018c4aa4db99ef2367c0518db31fe618dc32e4db190823c3401f8f791fd61aec7f882a712fb187c11e48559fa605e4049808908f62104786803f1ef2325425989550c3e3cf411f88551f2e09d42a9897890ab3efc23d88411e1a3fbc832836d1fea394c30a803710a925e609d8dee90833efc01c861902f2046c7f78f79027604f46f78feb1b3e124416784d301462102457c13d1b3d1c8e01c8619135e0d4c388c7fd0e9e08922cfc2a9013505e67f78f7902f2167c7e988af0e463c343888027007a00ec7df8e531b3e11fc29282cf1ab91c460bc80610e223fbc0bc859f1fa61c8c78689790c323efa4bcc70d1fe23c34457806112f225f47df81470072394c4d787fd0e9e08941a98db1012925e63868ff11e1a0d3c4bc49af8a4a116a4bcc8af00c202541508f3d1f7e00e411289790f4525f6457806112fa1ec4400809505423cf402e8635229a44d4233497da0423efc01c845b0a4214940b98e528e4705e47f7803f12fa3fc43918f970546244a4bec03f02f20a9c48948af9ef209ac4388f0d007e244a438c28504da0a047f88f3d22923e5a2cfcfef1ef221c4013803f007a00ec7df8f0d1ca6367c29282cf115e167c16789af1ab922be7bc847b095e35741428ff090e305e46dc908488c7028c6cf417982f2367c01d84631fa601943868ff1095e025a401c26b0129153e0ea820688c73abc4578def02f2367c01d8fef08be15e4231854f1e7a018c8dc80991fe20a742a6454f80a63de431a854f100e1edc578859f84d6027a2a7c9a91fd5118e7f584630b3e3fc2231c47b1d5e153c22f8def00a63de47f5812708c6200c40384fd21e61edc31b897d1e7a0a84031845f09fa09942a482f510e125f60298f7905f218d44be48af82f2367c01d805f115e02526dcc4af1b4136b620d82ea9b530aa46d0c70d1fe1358601d80969353153c242846682f33abc7f781791bde26a402f8d609abb1864843901d08b526be2488fea93533de44d48fd3095e21424d4cfef1d5e26a422f854f0af202c47df8feb09ce134c4d749a99ef204b47f548af9fde3abc7bc81a91f2e0aa4428cff10d763faa0bcceaf1fde3de4051811f135211ec0bc81dd1aba36842a4826b10a23cf414e88ae90a33de442886350c563f4c2578ff09b43014c7bc806500c63f4c79e854f0c6a0be48a384669abb357475749558c7a187c3a2d13d04ca08fc186823c82f326a423d8f79023e028c75780531fde36847e985790a9e06a44aa8f97034605e47298da90e8a3cf4031829d0a9136a601a8fbe9b4302c42578fbf1fe23fac2738443006a134c1ab886b12a61fd40bc874293533de408f80ed1d5e3fbc6d48da11d5e163c4d4818112a136a67f78da91b5a16244d44dad9b5a07ba6d8c2a91f2d36b62168587134136a67578fef1b4315e40328d61812e00f46aec1a31ca5355638f8ff09a931c4c7fa4995a0920892457c1a91f2d2156292910308b5206601f80948e2311ec04b470d9fd6167e35d8f788a9b1c8c7cb44ed8072116c11285212275139e27385b709d914ee31a805d05f60bf212ac0371b5905d6324810904c903de18a8643207503ce18a90f680ef095c08b819680b714ec03b40318a420d3c0b8400380b63bda000c00101ee01cc00180f31b5222bc0188db902ea13f45e28267034646546d04175800203cc6d480311b7206a46d84031800200c42588ed481e7000407b803100e603cc81f8dbf02ea36e412a91490e2236c212ac00101ee03cc039803102ea36e481f870c82eb12c482040f3800203dc150829d1b761c7c6d84003800200c40ba8072800303dc031807301e60a843e7918101ee03cc15080630f9e18f413282f5006212bc258847b00e6357402b8003132a09540008d5b0146134c01a854c8003018c150863d04ca0bd43e7825500ae167c8b98d49175a118c4008803204243cc07c81a3000234cc8868d5f0352354c1b88267087e0f7a2cfc057014600d407c859f21e6153c401846284ab) (q (ReplayFast.packedGroup 6 0x1c3401b41ed8ec6000c694870d1ca600ac2328ff10c3e399431b803101e63cf431a85e5042a118c64a800d047e0d7c1b783671b52008c00d814f0d9618243368403062e07b43b281188ec7000c694870d1cbe394a38cc52716691c362328ff11cca179401880f31e7a011476a870d028e18d40018d29009e118c01881e9224640d42a5838314fd11960018d2908ca3e5c0d58e5320ba1c62232ce65006203cc79e8635000634a4027846308ca21c41b68eaf1ca600ac3b1914d04a20e0c17a883b0ecb046c85d47639cca00c407990cb1e79119601887650ec6394c6df8eaf1cca00c40798f3d0c6a000c694804f08c626bc11f846521d926be0018d290056440c6aa476580061d9469445e5800634a401880671d5e17947f88765833e394c3b1d05d1a911c36732803101e63cf4757846323763e5a2f2c03100ce3abc004861f10e208fa079c06901e500c60018d290e1a3cf43b1803104e226bc0228f0c806325e40018d291bde012c7df802f1b6202143ad8ffd0e1a3cf40188af11ef113b61a78224806300c44bc80031a5237bc0258fbf005e36c4042875d209240843b1870d1e7a178c315845b1fe214846ac8f0d044a0d3c0b88f7914da07546cf40c58bfe1ba2018cf97006225e40018d291bde012c7df802f1b6202143ae87650ec6071c0ea8d9f014603142698fea806325e40018d291bde012c7df802f1b6202143ae904920421d8c27680451e1a186422d8031044913b64bc80031a5237bc0258fbf005e36c4042875d209240843b185e5034a3abc0a3907b09da1484786845b06ea18547fa45e592f2000c6948def00963efc0178db1010a1d6c7fe875d20421d8c3868f3d02e21b9c2908eaf0bca116a6d8cdb11bdd39660c287469b63000c77e8d28935f1d8c3868f3d000634a4138827b04fe3c347cb8ed51fe11d8e0018d291ca61d8c72f496b805612644d747639ca61d8c7f88f790e1a3cf40018d2904fe00ac6f7804b024646bc3da90ff1e1202123b1c0031a5200ac3868f3d1bde012c4b58f0d04e236c47e986351ef2048c57887b521fe1d8c042496b9ef20a9430f8e650c6e000c694802b0e1a3cf46f7804b04ee048c6d88fd30c6a116432e88af8f6a11ec87f80848e1b000c694870d1fe222bc7cb91491d5e25ac01b4dff8f4a08924b5c70d1fe222bc7cb8f79000634a46ac8f0d050625ac7df4d59808a3b524b5c70d1fe222bc7cb829f1dbe000c6948def1ef2048c025896b0f5643fc6ac808492d739943868ff1115e3e5c8688ff50c2e3b7c0018d291bde3de4091804b14da08946cf834f12f202140ea875d02e24084290845a915f000c694904b000634a47bc828d115e3c340168def0096048c4b5875d209239647fa81b103563fbc729853d1f7e449c30c8a6d1b3d13b630c84ec915f000c694870d1fe2325414d90f3115e01146ff50f38006412c69450e1808604fa868c61d053e4242852c29b047d0c36132830d2279355630586251aaa3efa82fc06d074e44f282ec0450c4a0dd411f50558c1e29b2829c66d058d412e0d28eaea083052c28f503f8bfe17bc3744ff38052012c82f4eeb852e3baa785c55f0b813c262508fea9e0b132c8464ef39de63de2388c04103aa449c3738521069e1c4422d4efd824a3faa6dfc0031a52067c6df4ef786da05b238cc7191fe93bd60978f789de704bc7f54eef8c3226ba774d0d10f45255614d89549dcf13c42e04ee38c5e3bd276fc0031a52009c016802b1e1a394c76ac2a50c3e3ade1b6823e9d6b00bc7df4e5986aa3962732cf790d523fca4b5c0031a5225ac0424e618c32423272fc1ab1f2d396630b82249c1f186475f4e058c5a00a409590ba8cdf13043374dff8356394a6dfc1e91d5d2146317804f024a0c0c04290ab04a1118e23188511fe2000c6948f7904ee0a341418f3d1f2e3c348a48045006e3aba6ddc63b1b7312ac32e4db1800634a40cf81ad1d5e36dc7f74da9833e3aba6aad0e11fe929de3b18fd292f3000c694896b9f7e12547f548af80da2552438c0031a5206940cf8f9706da394a428c0031a520a447bc476d8c920992231c0031a52118c78682831ef11d8e2448fea88c7000c69487631f2e118c79e82771ef11d8e0018d29051a3de2231c26b000634a47bc82911fe2187c8a4823f1d5e0db401bc19f1ca5000e2318003006e3e5c3868ff1027a439a231c4631fd63de46cf812d10a23abc7df8443006a134c43888af1bde028c029876300ca018c7e98f3d08fa1db23b1c8511d5e367c7bc876f0136394c01f81431e1a083c16787430ec6031a457c13b013d21c60018f79096222ba428c0031ef221c42588850915f1aec7f848719b3e118c7df8f7921fa00fc78682ed10e20b3c7f5884589a6139c5324463806e36a47cb403780063de46aa84b11fd622bc01b8d9f025a25e415384631e1a0bb475782cf1b6e25bc7e9847d1f7d118e0bb8f791fd600dc6cf812d115e35541df82a705423c341768f3d07720b3c1c2896a806f22bc0018d55096200ec8428eaf1f7e355401d8979054e3c3401c8619115e000c25891b91e7a36e423188550f6241248438037044a0b24729834f108925e66d888af915e04f46cf8db91fd6000c6aa84b11f7e139c2698a8f08fa3f4c0328db70ede29dc75748af9aaa0a8479e8979023636e42318f7900aa470405188ae9b73) (ReplayFast.packedGroup 6 0x1abc6338027177e465c61080450006322424d829117aa3fcc3ae902106ae31fa001cc67232e308489d9193000544ee30f826b04ee30dc31e86588007319c8cb8c210c3e2fbc8cc875d0eb640847fe908b0e32324c8cf800318e642d461b829b2276466a001c61f0c76468c255905b0cba000c14d82a5186e42e462d51a397de319c642915104a9467e028804f009a31cc61b8c070c760a6c82f919b8356316a8ccc129035a067c0428c85180e01446db8c72a32f0a0c0ce87ab0ff6464c8cace0f18fd464e24a8c7e958f2b1c8a9c15b13b143ee051811f018d1ad635a8b9694cb00fc8c98a6521f6023c258897122a6047c09680f317a1464e0df89d9007a00fc1fa83ff038202340ac8aab23260dda87dd0fb158600fc0df89d9004e29940ac815b08ba1ff43a78651044e307287dc03f007a465431b914321f546560df89d907ea16e41ff85bd06fe151c555815f158d450e0df89d9007a00fc1fa83ff05520ddc8a15189894213d4638415582aa1d0a8c0c6370cad45fe0df815913b145ee84e8084a2e7149c56347d1a0921f428b8c12f02522eea8b7c3a721d9451e8a38c6898232edc24a8bba97eb070c0e081ab033e30445fa83a70325451e24a8c80a287056455548c18c7a099245fc3fb0e7d22264449143177d222616782d3184121b643682ff05f230e2436c5bf0b7216f45e382fb17ad1abe1fa840105de16fc2dc86af188e2ec443684e9181e0b5445f84d5188121b65d88c4707ea100417785bf038606fc2dc81c5042a22dc01284eb187a09ac22584d70c2200d461f88c1111202f4436916f121a423404987fd171e1d848a3516f8902120c62282a7171d45a622584f8916f070c0e291688d5f1abc1fa840105de16fc2dc84e922de0b4c45b516f8d6a2eea45bc8b7117d45ae8558084a2d308f410a85f3004922fe0e181c5117e23040125157a2ae09b41418b8ca2af303413b8b8aa2a7454c14282791819454e60e826d18691abe0e181c50d5e009463383f508020bbc10a8c21177e0b3c2df85b909d6454445f46af87ea100417786af177e16fc2dc84eb18ce455c8a98c20a2af30dc2258c730c6a319c01a85f3047a09ac8ab8c89054e2e740949165890642ea8abc6bb18fd1abe2df81c30b72071410b8025089617cc27586af177e319c639803522ae308411e826b05320a6c5ce8c890252126c8afc6292175455e6339153859e23048a8c4d318fd451e02880848d5f16e42df84eb0d5e16e42df84eb05a2230445bc8b7176e13445dd46af8be61abc16988c1116f135c26a8c608d5f2eb411e829b0d5e2ef245ac1c3038a22dc45a8024a2870b445d641e18302078283ec5d5083241f289dc36f047544de06181d0a26b188429f466b8cd61702899c219042e0c62894c5790af6144c2d0512585860c7a891c6d70dba182216ec5f90bda1ba216cc2dd07ca0b62890c40b017a074288acfa91a2a120c7e1510d9e1613e2885c41f0e613de62ed8f78899b16bc266852aa1ef1b3429643218d3a0c7619083f9063943d63388732a1e710e439f41e7867a079a868c5cf0e65098e3238262a197146c0a850c788ea1baa84cc4130e65412e2da85769feb01a413043b58ffe21641da40af898e02ba7f8c6230479031631080c50d113fbe363851e9fd70e9c03690349fa71f341844fbf8c4608ea3e6c79f0f991f0e2b2847883a71f0c3aa81d29f2f0adc19482da9ef3107c3994f3d8a1a16042ac4f0d8c42457a07fc4c701fe02ba3f6c74b0fd93c2633286210d09394e2e7841d086a1ccc39e873f0cf2394a76fc0cf1dbd3bf615e81090d3a10e418f4ef584520dda779c63d0cad3b7e06480249dab08a41554eb586ba1d5e3ab88249d5f173c39841e7884a17740c486ef03ce0e54732c7e30f35397e32182629ca718fc8334def84e23c5a6dfc795104936c61748623047d36a611483789b43144c2ba4d9f88e618221c9c245072516662f885989aab03c46d54d498f961f920bcc2a302f134a684086e8992b05640e74b3586fe0ff41754a7f87f20baa2d6c5ad09b914ce29985c094ef060c1ca49af880e1714061897982be074a4afc105063d21c6312823a8ecb1e343c1476385d20b0434245998bfe1a12231c257063107663bc879c833b18645364037850229b2018c4af0b31000e0018d291d6a00dc732803109ea3f4c0018d291fd612240ce84630ec500de732803109ea3f4c0018d291fd61224279819d1b4200dc2318c950eba1d6c8109049211642d48598f3d0bc6085c034829b053e3de47868f9714da00b484382251b3e0b241a980a51ca601047df908d099603a40ec90090b82052c01247639dea0212386c63504a1179637486e30682431a232ca6d0252427a18bc5e304a106767328031000634a4028819c81ef01a407b41ed805a04a484f9054806f00c473284f5000634a47798fd3006e3c34732803101e63cf431a8979000634a4016804f08c6426201bc0311cca000c694803709ea29da01bce65006200dc0cec4f51fa500de2f28e65006203cc79e80031a521c34729802b0ec607b401b8eaf062e0dbc7fa819d0e323efa0cec0031a5218d4027846300621fd47fe908b229a119c1c1854b1b7e067218bc7630e1a394c2328ff10c3e08fc0218d9f1f7e118c0018d291fd6139c09584d314ea257c1ef815903fa274201bc0031a52))))) (q (q (q (ReplayFast.packedGroup 6 0x45c464580030c36112c2df840103860fd42dc81c504aa2ebc02789d109ca2edc042875b1ffa3b8c64b8bc093a3304412acc8b0c76112c12a847b02aa000c2df85b909ca454c8a391a7009e3b8c3d8904913a246a424a916500e546a63558c6093a3070c0e28215004a11ec30d865b0456274434551a79862125461651538006186c20081c307ea071433286890cb60ba41158215004909560aa91711916000c30d844b0b7e10040e183f50b7207142728255192f199434482e9042a00941158eda84ab00a431d844b038607148a98215004a01148d3804f010a1d743ad90211ffa3b8c6408c6917e2134c38c8255192e321c2558360a34f454c0e281c308960854012804523472f6c0cf81ad17ee36dc61951538052454c6188c2d181a06748cfd01d1c1d454e014804f010a1d743ad90491ffa3b8c611819d18d1322e8958155177a2e6c63e8c3518ca467c645804f04ee04a401484d3092a02143ae875b20423ff484685e308b2454a8cfc04f04ee04a40148ee30f6a43fc042849518c9466e0d58c58a333070c0df80451ded465e1468c58a32b45bc6024db3975e30e46178db3178d2ede014802f176d464e4bb832912d940c68188686a2ff0a7c32c51738c361a242fb86568f4f1e9c06349d187ea16e44e84bad805a00a45d65165850606728a9c4f517a545460088608a2870a6c32c513ba2762e5c2498b92a277126c2508c60a2571ae40aa4ac9833e2b245fd50d7a2be317a856c5bf09ed36ce051811f1b653fae35d8b969d6f0a1482a4e058cca42b2648c1c3037e16e42de816f0e3605b2564c1c30382159c0ca4aab8c1a30f254ac23305d12a3e0958c4094eb09ac149828b18763adc6074987838606fc0b748f58386071430290d6908b0ba442241559882055435b8c4482ab000c2df81c30b7207140aa87f5130e009462084e5176230f426986010c3610041fa83fb0d120ba432c82a5088223d24e8c3610e61261e1fa8401042a0ba430180030c36211684486888feb070c0e2912a82ab0554135800304773b6c45f42238d4e3b6c62541558006186c2df840107ea16e4111866502aa2e3c01f823785d208da0aac2230006186c332815500ea310c61e8bb10b7216f4620908909a608ec3448bdd008e150411586af8a4a2a52111c155188630f45d88223171e3104117823b8256126401381c1008a303c70787fd0ec202140d881a7009e30ec5fc8feb184d08be0d68bdc844730f40aa8c43007a2f7429285bd0b72150401f8bb118824224269822f1529055661e8027176210041fd81550c4e18dc31e863b063630fc1118b8f007e00f42588c412112134c23e822f151d088e111916482ab30f40138003176210041fa8155007a01145c782e9181e08ec6258c41025612547028e0f187e1ff46db876117f2013404244eb88f612ac61f8e05188108ee30d85bf0b72199411bc4e50d11055661e80270006186c5d881bf17ba0554332915908f612ac2588c3f188242245c7804700a204ac2698689010a08cc115875d14ea2744810815f08ad05565ee8c3d1762312c11b803f171e310424a8e0502aa30fa11bc047096230f4001861b1762310484484d30cba08be6078bdd08020fd41fd83ff038a070404682a105520c6c61d837702320d4c5e48121130d088e0e281c10236047408c8bc880f3070c0e081948007000c03c8c3c82ab36dc0cf8bf880f3000c5d88c470d5e0fd420082ef0b7e16e430884d709d6088c16a8c0f007e01145c78bdd00f206b46214079808a2f7401f8b8f004e06fc2dc85bd00f2276484687f51ffa055411d8625189a151c2938b1b02b2280a0aac04517ba00fc5c781c3038209ac0cf81ab17f230ec8768195052e0e0c2b38c27229a30fa03cc03f171e08bc11b80790936120c6228dbb187d01e6117804517ba00fc5c78443004e06fc84687f5108a242454789fd00f202d40aa4845808a2f7401f8b8f038606fc0e0819f03562fe461d90ed032a0f442ca8208844716e42df84eb00062ec462384d70d5e0fd420082ef044600fc0228b8f17ba2114444c1ab187521164228bdd06de45fc555484597ba16e42de8c4d0a8e45ca111c5b90b7e13ac0018bb1188e135c30886af004e0fd420082ef181e21145c78047044622241b887351599088e5c78c0f09ae184461d828704461eac3fd908d13b31254620488989ae07045118611037e05c4290845d0ffa1d3c111808304e22b0c6138feb17f206040d38ac90b26310a422cc0f037e2764013803d17ba05640df82270f561fec8a9845c80071abc1fa840105de16fc2dc86b3177e13ac6338003173a00fc44488451922023c63f8971825a134c4b84c9198e631fc269847d1585299607687ee908b1acc1fa840105de1abc6338003173a00fc6108619007a2fbc44485b90b7e13ac5df884509ea2f5408f8c9118fe134c5618a6509223212648c08f22a225c2422c6b30d5e000c5ce803f1842319c5df8027227632444228c89092631fa422c6b30d5e000c5ce803f18420fd420082ef18ce2efc89d8889007a2fbc63f85b90b7e13ac2699143108944ee20083fb04d609b41428c37191218f413284af070e0c7a648c19d0f561fec8ca40038d660fd420082ef0d5e319c5df80270252465c61080450006322489d919318e613d43528c90a327126c148915ea2771acc1fa840105de) (ReplayFast.packedGroup 6 0x6142f38c69892a319a2f3c0a30242012c61b85e7180e00a47f9875b01ea0be462345e7986e00a402585e718de3fcc3ae875b2042320c7fe8253070631a2641c5e31d7e319a637c4890942127c6398c891b6e3212634c75b2116070c0e090b518e601bc0c94743860618bc8a045e7986e061613b8c4681eb08443b58ffd04a2093c07a85e7030a1d0a4bdc2f912f5317602f800298af12248c4476d80e21db260fc1bf038208125d6cbad184e0a4461a4bad84ee09fc6224ba780ca13e25c1c5bf09f5242660381a518b51ad65c789090d6a2e72484cb8f12121aa45cf490994c224241358eda9213199453086370c3602644848b8500ce2e240348b8d00d62e5400b801908020fd42dc8b831db60a9417486870cae11ec417906717452e0e0338b8900d22e340358b9517220e1460f847b14d3186c8c04a61971e25a67f58b9a92132e0c5c788b7013201240518ba7172a01c45c689091ff62e6a484cb8f01322e9c5ca807100de0fec076840106322e3417c896914d22e245c1800907ea2eb4484861b14c2315c1744a6997122e341fd83ff17220ecc13a838514d1315e6dd8d591732068c5c34a6192fa29825d6c969171e02645d38b9500e22e3417c83fb01da100418c8b8300120fd41778b9d12fa0b4c530d15714c125a65c78099174e2e540388b8d05f20fec076840106322e0c45b83f5175a0bbc5ce82d3027e25a25d6cba7172a02642378bad0c362e9c6698b94975b09ac04c8ba7172a2e3c0388b8d1706028c45b8049173618ac8e04ba781da2112484c2c912112e960df81c1040d25c630d865a92130b3c7f88b8a916f242445b897122e22e0a547c1c3037e00ac5d68ef7174d25c648488b7025a04a45cb49438c6a11a2484c8b70132017c4848ba5025a2f42484c11f024e2eea45bc099176222dc5e48121188122de02f8a8f171d02d645b80b50902125c63748b798be31942458c62816b02d463848b58c5621020aac055238102d623f8c82813302d4001809902aa24248958c7d05423b6a1c3d169004905560aa8387116a2ef43528bc0916b055405a8099070e22d414c88b707ea100417485bf0b72139427b812d0532085c0e181bf038a112c012808d0122250c62e89710926322a45ac38702aa22d445bcc810d4a31f245ac0b50132085c2df81c3038a22d401f8c56916b055405a8099070e22dc2df85b909ca10041fa83fb05d242b43b6831f116a3174084897098bb46a46344c57804a112c27b48b7859222dc62e8c56916f00fc45b4c8b859e307262ec8b5059e3b821c3c5bf016a026420083fb054218f4132831f070e13da62bcbbb059e01ca1c3c4af070d2c5e5e982f91869269e60682f9178925be88f84fa9287269c4a180c312dd22d635d8bbc908b16fc22f84f88133242405a81c3038a0264636844b108a085401f8024908b21146188bbb016a055420083f507f60ba403982cf04da04ec18c8bd105f2298404688b4908b02646368bbb02aa20145e8811f1089201620083fb038a070408c84f5063502666188bbb016a05542df81c50382117c02e8635162e046c08f8bd1023213dc34d82f5013201cc13682510f621ed4824880520aa29b485a8c7d0c16200e23d8656813318d402e803f18c2200c12887b5100a42d423d848101320a9c63e4b17962e117c05a85bf186704ec27c4b17986202d40e181c50382211408c82f5162e085401f8c61004a200c31a805d04a221743da82a7100a31f424090b4962f18d402e8bbb02aa01cc13682510f6241240ce8c60908b30c45dd80b502aa10040e183f507f6071418c8bd105f2218442f8025007e0ba403982cf12d108de22f90ac816b24245cb823718da01445db815522e22eec89580b50b7e13dc27c8c33182230c40798b1704d621140394c33846e24246368b9709063182615cc2d182309dc8a54b17853603ca561c109027d27f6042875d204245dc84649098d7a05520abcc2318ba35645f840b58b7e070c0df85b9038a07045de8b9b18fa31c40149171091211140288c2b15860b3c60e821509ca12dc63289fd1212243405a8025008a2fb40ab875d010a09dc146819f186a465462c4157a0421d1c0ab845695872ef45cd8c7d18e245c461584890b7e070c0df85b9038a304460e821509ca12dc4fe8ac3121a0094022823317da056458b4c1180a212240148c109857134c6324c11850621168bb8464846f0554895884518fa2e6c5de81c50386112c11b8217004a009c6328bdb183a01145f68c11033e3012608c1c50386112c10b8025004e2ef463e8bdb183a01145f68eeb23352f6e24a919f22c9211611b800308020fd430d88bf0cca3b6c14d8844976b0a7c76d4baf975e318c24a8c7a975f126424f8c6097572eac0d28bb495eb36dc4e8c19f17fd1abe0d58c5684ab0fec1ff905b1b6e0eda11bc9d104aa2e5c5c18c8b0c76000c30d844b0b7e070c2dc85bd038a2bd43328237042a00942728b93008a454c34484d3170e12ac1158b990a821aba11bc00319162bd4332861b0b7e10041fa85b9046d2bd612a8b9702aa1aac5cf49d184aa2e345cb8b831916000c30d81550b7e10041fd85b90b7a09ac13a9157172235646dd84e517262e1c2a08b9909a6149476d831b173e0bec57a42558006322c30d815504aa09ac13b828d22ae30ac6ac8dbb17b606b4619425582aa)) (q (ReplayFast.packedGroup 6 0x2ef480e8bd490b7216c0424a738eba408435d8bd490b7070c0e28049009e00945e3813910b51fce307844b016e25740f6823b037e071407490c10592046c53987f30f5643fc042804f009604e45e34a73800607140df80e905ce1aec607495d8c1e112c0f680750006009c017802d005602dc6098be30c4630dc173824106da0ac2307c1ed000642b43328a730c1e00bc62b460f8476000c0df81c50c1e2f3c5d6811b01c603844ae82c905ce1ff45dd8072975b2f3c5d68c6c92bb132c4ae8c60979f183c11d812f17fa1d74042804900a2012c5f28139179d2ff6097823b000616fc0df85b90b7a0714810904917fa420c26580e905920b9c3f98bad05ed2ff611d90d68c1f000c332823b0012305430784cb01a22ff4810895d18af1aec6304c158086002411d85bf0b7216f416480cf17fa41243f982f7175a04bc0394bfd97ca1d744008085025e3bfc6364be5838a0704028804f009630bc5e783150231183e0218041047606fc0e080e70236183c3ae808500a2013c0268be5185e2ff40d5916f18a5183e11d8003209230545f18c130c1e089434483590c4231aa60ad049204208ec306845b175a2f9460a8bdb82ba0892539c23b000630fc0288a7312b202143ae902120922ef45ed8bd5899631048418c3c977b08ec00182c905ce1fcc6074a7380a2256408d823b000606fc0e28a7301c603842658c4105920b9c61e9083181e1ff45ddc74f0fe529ce08d8629047606fc0218c0f177630f4555862914e52eee07382c91dd21fca5d6c23b22bd2c5e16480e8951f30fc85d8959805e30f21abc027217507b645f809912b201a41ab88b7162e07b46228c71177a30d40148c1083db0d5c4ac8b170132012445b823b03da1ed487f8bb7010907b611d835712b22c5c45b81ed0c522edc85d41ed84760d5c4ac8b170006199404c806700d2012400b8019116e16fc2dc85bd187e2ee46178bfd03da43a417b8c790c4618fc5478608962f315c63e848f18d92a3e6388bb9185e2ff46368029094202143ad8ffd21d231e438986c118ed29d61fa85b9142f419c1fd873c92bb183484644598c6a11624acc7ef06af22dc04c8075047610041fd807100d60c644ae90af055e04fc1ab895b065225624aec075013201c44ae82b100de22dc1ab8a1700ea44ec602919918dd285e035806f00e2012411d8a75177a30145e98c35162e285a53ac23b00120124038806f00d61aec484cbd117fe2eec6188a750052028c17c890894eb02147f98a8e86af0264035823b179231145d88c4109423fcc3ae902106ae30f24aec099116e01d411d8a75188a3104250895c94eb02640358071116e01d411d8a75162e2eb44aec06b08de04fc4ae4bad894230c417c8bd094eb0fec04c806b080201c418c88b700ea04fc4ad423b800609ac11d8bd5175a31a461b809900e209ac11d8bd518d230dc04c8bad00d229d2634cc69188a0a2c6074c6985220a0c60e4a7597aa16fc53a84fe97ab08ec5ea826b0d6a2e3c5cd8c37050a2e2a53ac23b04d62eb43218c6920be29d41488283180a30743118c370132002411f836d18df067c5f64a75847609ac5fc8c450516303c3118c370132002453a819f17b931a66348293052230ea634d197188908ee135823a98cf36cc6134c37808630da62ec63d0c3645fa62dd157184e303c1388b8e988f18f48bf4c378c460b9c11e4c2181122efa603c13701312f565ea8bef801200ec04c4bdb87ea16e434586890c421cc25eacb9d04d602545dfc13d01312e762df8b9c974f16fc04c8b9d80be2e9a001c00318fd299601e816e942f00a47f980a3121303d43ad45e79ffe421a274c40107ea06fc0e280e301ce010c1754187a206398205bc1c3038a085c0388024800702dc6108c670c3200e42dc85bf09c6061c5ea8003177e0fd40df81c509d2046c4848b9d092a012c2f38085070e1d741649021209203a422d8225008214841a78bef0e32324c399868c921310041fa81bf038a00ec17580e88bcf02dc6108283188d13a605b8003177e10041fa818585d606121c3c61900720e1684f9086830f02dc0018bbf08020fd41758139030b16fc0df85b909c6039a05bc003177e16fc0e185b9038a085402180b7186e06140c3802518ce138c22590c118e6046c6238385026e2e740178c10870b000c5df81c5008616fc0e18187042a0e1a0c3c003177e010c2dc85bf09c643040c38a6502722f520c3c049030a02dc61b806500d601bc5ce8bd5180e0494633802f188e0be413b86bb010a32243ad861f0c763ff4127838518b60a9432c418598d2061c0328184830f000c5df8043042a070c0e2802508960616633847d18e502de2df80b700d231ba05bc003177e010c10a85bf03860714012844b09f2000c5df80430b7216fc27181392181000e05885e717aa320c6428c5d173a06145ed8c5d173a04ac2f38bd50162322c64480030052013c042875b21163ff43ae82110b7e16e405884e9037e0704035806718e6301c48484450c6a453423382a50312061c50b89c1016e1d1a645cc5d173a04ac014804f010a1d74810835718cd321661b806901312f6e6108bdb18cd320e62e8c6998d22e725edcc5d173a00a45ed8c4698bb179c5ea80b118b9179e2f38b9d01da16fc05884f900ca000a2f3c0ed0b7e02c42f3809918df01c427c45e7986e) (ReplayFast.packedGroup 6 0x29d2111c00303da055c30d866521121a120abc051047622dc042875b1ffa1d7404c844500f207b42df85b90b7a088c117806d2176178c2f4862d17822f5c604846501461d1c0a181a502ad08be22f8c6710da1c32111c8b7013201a460890bb0c5a30e203cc1ed0476000c1178c3f0712310403c895910a6026411184ea90a725641ab822f187e0e242df8c3d0e221fd609c84f88e2308ec00181bf038a038c07084cb05920b9c607861910a1088e31c915880f331041ab822f187e0e240f6823b187a00bc03c863909d61fd203cc22303da30f4017822f187e0e242df80790e2213dc00b80190006186c11d83f50b72199430490670d821a143438c4d09960b241738615181e2146846901d210d1c4603c8223187a00bc1ab822f187e0e24028823b0b7e23d438880850eb63ff48458853184e13e411d822f187e0e243888851189618b45474851838a070418a813902311c466208c3f00a216fc0e0811b024a2f2486784f705ea0c5417e8c2680f308bc2df84f7047608bc61f80510712310461e802f09d601e46278631044642ec0e0811b024a2f2418a90ce80f3313c31881c30382309c4178bf900f2152c2338193100e0e0c3db914c89d7313c2758125179201a40338c27105e2fe2275d145189d088e0f68711187a00bc6208003045e30fc1c480510c3608ec2df840107ea16e404c88b71762139400c8017010a13ac269875d0eb6312c8108ffd0cca18dc88f908d0c12088c1748615054a0a6c6268c3b184e1b0485c8c4e8e2308bc03a84b487131224620422f845e276461e422f845e01ac5e4844b06ae02dc61381ed0476000c1c48c43095629a4625895910a231021c4c22f00de1c42117c44b06ae02dc0f6823b038607140128959187a27641c48c43045e1c460d38bf8877b132c58b422f988630f410a8c0f0c3202641178c3b0e461c445ee422f988632441174389984e0fec1ff905b1b6e12ac62783bd17f20e3c471435786ae30f44ec8009013201041ab8bdd03da000c1c48c5d11110e261ab8389187e002404c802703da08ec0018c271882183c62588510d4a2f22307c63b0012183c04c47f389ea0c621c4c0090132000c0f68389046d1abe17a82fc86af0d5c0048099000607b485683898c6e183a17ec63505f90d5e004809903da000c31d838922b60d5a352c13910090d5e027863b008601040138009000608ec5d783570d4a2f645f3812f010a0e1c3ae875b059240847fe8e611dc6132c88f8bf08d4b2ebc0278043004e08ec00186a50eba1d6c8108ffd1dc61abc09787f312d6423460c8c8709960e1c164911e8fe7010c00186190c1e308a357c0731dde31ea352c085035a04bc63d460f801e004430d83f50b72199450b868501ba1a1a1c4c6a50c1e07b400480990086010411d800307f64574357812f07122ed439f46af800607b4352915d0fe605d40d686ae903705740ad893e82eb16f42dc8009013201042a0823b000610040df83fb053e2ed43b6831f02ea25840ad893c8fe707b400480990d4a000c020915d047610041fd85b917d206c45f0829f176a1db418f85e102ea25921c4cc6117ce01cc62a872318f50d4e1a9838916091c660ac81ca8d4b07b400480990082468a307c60f03da002404c8041092a2ebc57a8be68d470a7c6dd460f80120264020835797c606b45648c6283db01d40f6913b03da319424a8c7c83db08ec3078c450fe630d440d8c7103da1a8c31a835683db183c3f98c35009e07b46228c65005e01d411d80030d461a940428c1d0eba188c61b82e704824084158836d06de2fb438c8c8c9037183c3f98c35009e07b46228c65005e08ec00181bf038a206c004806b0d461a945e98085183a1d743ad82e720423ff40748af1099646d240dc44b0c1e07b40e181c510363074418c2150086009240dc1ed0fe6183c61a8c450476013c632802f0d4602143ae904920421864352845b044a01040ae8bec8fe7183c0f68c450382206c22580b700822fb435181ab0fe6316402691948fe7183c0f68c4518ca206c22580b70086307430c804117da01c4017823b010a1d7481090490fe6116a40dcc65005e08ec00181bf038a31c4028881b183a0b9c02180e90d46132c4fe481b80a23194352804117da1a8c30c8051005e08ec00181c1010a06ac3ae875b18b24084824908b08b61c641128521191a0d3c31086e90d82323c40d91948d4b319430c802f047606fc0e286a3010a0e1c3ae82c920423c1407446a3825e31f2307c6a30c1e00bc630460f8d46318442d86a30c1e1a94618804f188208ec27a8bd1024645ac41846a58d461a9242dc6a30c1e216c35284f5188225760918bd090b707b4307844b016e01043518be70476183c0f6860d0d46216c3ae90212092116c038844b016e010c30687f290b7021442d84f50d4b32043528c4090b7012c5e846a38d761a8a3f9cbdb17e91a8e0f6860f12ba1fcc42d8043008208ec6078c3d15562f743518bc9009602143ae902120922f6c22d485b825e04945e486a389ea1a8c62547f392ba183c22581ed0476070c0e280b70fe6132c5d6885b14e602143ae875b20423ff45ea9083182630b410a8831004a01ac5e64a7383860714024804f004a0854606485b83da25743f98bad0c1e112c05b8075047608741578a73010a012c42d4bad837e071408d812f01c2))) (q (q (ReplayFast.packedGroup 6 0x266a1cbc06921910e262178b5108722b9421d8a3d086a2cac47788eb08420fec25f85cd0b82410c1ab868f0d261cdc34b85e105ee0e245a785190ac618240bf861b0c4239dc73e87011cfd0e2651e899b01e217740f2879d0f960c2415b8ab701be08121abc35709f50e1e341906a83a302fc0e84357a19e01ac27b4353a11e06ca17ec22905650bde572832f13350a6e21d81ee8483010c173824084ab0a5c76c424f8c5200bc306858d0b12462c22d4237827244120c3c39907ce0e5a0bac5d3097e41420abc1c3038a20c205ac621221d01e632287c28093000c20081c307f6071403c8255016a2e3c5cc8049170a2e5c11b824f172a112c5c9849102ea2e3418c82f9030e055c466829b0049055e03c80b50092093c5ca844b046e000c0e181c5030e055c10a82f682af01e412a80b5049e2e5411b800307f60124200817506322e3c5c28b8d05f2061c17e823b08de0fec200831902ae324415542fd9726112c5cc81c30b7216f40e28b870a82149446782f788de00920c3c5bf0c1e13ea0bac25500f202d45cc8b97046e1ad4001824f172a2e4c248844b171e01245c28127047602dc0c3804117162e1c39181751721093e0248844846f02d403c8a60809301e405a823700d62e5412a8b9900ce2e240348b8d0c6a16f42ba8049171e08ec5cb84850a7626a44178b9f100e2e8c3db863f229a0e0c3d68715174108de12a8079016a2e6435a823b038208dc86782f5172e093c5c68805172a121417e424f846e17a405a8079173e0d4c5c7423780f202d409c86b4816b02d411b805f180d08de05a8bbf00ca1fba05acbef0476000c0e181bf038a0d5c23d846501324304070871109960b241c3824f042e009422580b50d5e0a8411b885c849f2fbc0e281bf08ca026407082c900064304265871106ae11ec11d81c1049e433c40282f505ee0c5c1de424f88ca02645f780030e220d5c23d90c1070e07140df80e10592132c11d840103860fec18c8237049e269c42f88610049093e11d835708f6000c5f7846501321c4486084cb038a06fc07082c9070e0e2418b84af18ae319211bc24f062e08da232c35708f62fbc12a823b000616f403280630116017c030857508ca22dc3888389000111961fd8401063207044ad894b12c606045fc8bf705f22f0a1c4c1c5037e038416490c10996000c388823b070e0c5c275435797de2e7404b40b5a182000c0e281bf01c20b24265871104aa08ec05a838708ca307463283178c320e2212ac255062e0194256855284ab0c5c03c8b8f04aa12ac4b443538d562e5a12ac25500f2000c18b835322762e6a1a9c61b19a5095603c86b5062e112c00183f507fe0d5c5cd861b1b6e2e24316806b0272416c4028ba3016e1a8c0c38041172209545c58b8706ee0d4a316c5bf14d213ea1abc0790c590c5e1ab8079062e18b67f58b8e862f0c5c03c8b9b06af0d5c2df862d0aa70c4404c4357862e08ec2df847b06ae2fbc3528c4518e21fd42a98c3509f21abe2df8c070bd213da2a9c7f5038a070402e855317a6301c35781188feb018c02f8c350aa62f4a352c6a518421fd2388c1bf038a1c423fac003037e07145d3871185ce0382352cba708f608ec09e8465070d18b602f84f889d7317c6168553179911960df81c501c6132c07082c918ae18341c48e66877b317c17e8c2c85ef16fc2dc85bd05ee303417ec05d05f90e2601c8850870f303c61e80390e210d5e25b831780f20c5c2588b970d7a2e3a18bc0030c364604856424f98c2049c5e6423780e6049c5e241ed8072186484341578386071445488ab004901e600181ed00f211ec30d918102ae42b2117c06b1009055e03c800303da0fec14d8baf20b61cf203cc07902ae08bc35e8c6c845f08bc1ab844b016e0e24352844b06ae02dc11b804f00962f1a11bc44b06ae01e427581c503860e2401288f5045e08dc35e8c60846f08542258357016e01e411d802f010a1d743ad90211ffa08dc12784cb1cc242344d38316849f08ec1ab844b016e07b40018215046e00bc042875b1ffa18ec03c861b037e071407482c90cae0e1c23589a704a2093c31983830dfa309211bc1bf038a303411b83bd070d0e260f68003053718ec30d846f0cad08de6068c2d005a45ec730422f800607b42df8099211208bc0358237215e25ba117c23b00f2055c04c88b72112012400b8019000607b430d8bb9005202143ad8ffd0fde01a46178ee318ea199431b822f0d0908de11d835700f2055c04c88b7046e4224024801903da01d420083fb016e01bc0358319027e2edc042875d08ca2eac1ff83fb0766070414d8c2d17ee2f1c22184d3014621ac4a98e5913250a6e1c481a517f60a6c5e1446580060a9476d8b82871331445e5829b89a625ea11bc049003231b405b806f00d62ffc48481a518a9055e0ab8bb702ae00b40178c13000607b41ab8157005e01e411d81bf038a0b9c0c380e1185a154c09c8bcc82af055c11b4187853630da0abc15708be01e400181ed0c3608ec33283890d0a1a1c26582c905ce035c23286eb0bd218b40978c31030e3182316c051070e30aa2f4c1c503820c54034811889d704bc4ae446580a201cc609812f13f90e261ab815700060e2422f85bf0fe90e260df81c501c61a0c0704223803242da0abc00303da026400c801702ae18dc111822f8cca) (ReplayFast.packedGroup 6 0x2fda39dc6370e752fde15d8b0497eb1bbc5f8c50d17df17742a94bcd8d262f325f6cff902692f963b281b6977b171c5de4be3a19e0024861474d975e00ec3a64bdb97b63b2c6f78cea97b72f8c13f828b1d612f5e83e8b5e977b056c0e7436587fa0d941754af5877a03ac31f88f4952f0f3c545454f882a0dd417381da8577105415d83d70236110411483d7082a0fdc1fc842d0a9d29fe53f844085770a545eb82bb152d1ee620a885f05d616e41b78734857710ac08d8ba517ca046c103842b07a20aec3dc864317792a5e57a829520fa2a6c20a8387152e17145eb858d14de0efc08d843d174a2f9410389d302b602fc0e687910f1e1de43c281b302ee07bc5c1c0ed07330cbc1cc4af597b62f5c14a8415023641f45e58ba520262f941038b9d077a03ac31f8af50cf20d7c47a872917060044316834506fe2f445d84b838236081c5ce8b8317630cdc80b4af5979610543978af517621b5c160915097cb10542ed86a51ef20dc41b18eb903b52ec620a83871ef21cbc1b790c49707244c5c1809486bf10541af8bb097c7333c1398cd697bb056c8034bdb887a2f5a57ac41515ea1cba5ecc42b08811eee20a82330f752f5e20a8bd5885e11025e9c011004605ba5e8c549007a00540b74bcf8e7e1cf43498850979b1a5c8914bcb882a1b7433f872e979302fc0e64bc784ea336a5dbcbb70f352f1623684fc978718f41594bc18a1a154a5dfc11b040d2ef682f88e303dd2eee2408d0897730d041d947b9857a1ee25dbc78503692ed608d832b048a2ed478c87130e2a3c5c8738f14974701fc5d18bb49113018444447f582360cac1228bb51d62027c3e7809508f6358c0138f110c32089c3d587fb0fea3c4a5dac32b048a335a5d8c2e108052ebe01d8094975b32b4696812b1b952e7e20a8b9e824332b464f812119cd2eae66b8dc1023a358a5d3c46b09ed2e8e0308b8297430ff41744b9f846a18741bc4b9d8cb2424439dc6390e752e66005811897171f7c3c549d98d1e1cfa3e4c06103310a565b389d9087a40ac14a47bb80760ba23dcc11706310a565b389d907ae0f44551807f16920efc5808aab0656108c3dc8a5f06a605fc3ce879b0f761f8c14a8707030d1ee60e08b6713b20f5c1e88aa300fe2aac580832b1692108c1df8415106a03ac3478b8b08060ad418387c90f72193c14a4b8b87fa0d8c42f8f191db61c4c78b49d996ce10546da8b9914be2e2c5518b67082a2d24220842b16022aac078832b078e2762131ce5f04c61cea5cccb67082a2e462168440971f207c3c14b8d80c644f25c5cb67082a1104216822916ce105408d844107ee0fe42a7c3770a9e402a3a6c01301c50aee08b902e857305dc0bd81ef01da0aec18485eb05721d325c4c11b04152e1e8768912860b1e7407887cb06092e160bf839490b3175c42c4b8380be07ba5a2d19d0ae92a4e03f808115252c1608d820c906b10ec41a43539602297c1a98b4895572aac5a44af586de0baa578c6710e5d2b2623584b492df100c14d866d12dd23d680490668c8f398c47a86470635258e3768e62906b20d44b1885a8d232be41228b4085770aec348830895572a8c1228b00951f11ac27e4a7589ae3df2539c3f706ed29a6160840294c310d439f4a17a01a1e724b4c11312d1079621381e493fb045477c411183860d0c800410b8222042a4eccdc51fea3c3a424c0f1084e21224d4c7c10f21269e076829a932727b40e88b3c92f7277c0e88af692df0434163496b8dc60dea0b3c16302ce00924b4c10d004920d680f883500d20a6a4b1c0f7106a01b40f74961830606ca4aec2b50805256e1fe83f3080203f24acc3fd07e60de2085c10b0049254e5a2818114711b2e1a286ca927f0de41bd893d808a08f2484c3430049214637b885091eb0c6c471831e8987130426182c681fb404c07e840291c701a489e48cf87ba08a415748cd868a100a455ca0903a22dca454c5f10bda1bf242fc41510bd222602f829a90db40ac576486b80c60982430c2bd082a012480282e890bf0bac42ec35f0805216e21d874090b305a40ed46998d321822429c2b5060d21463798608909317740f2435381e20d4a422c433080520f60c485dd03c520c62dd84e28e8711ac2bc424f8902093a2d3c0550e8513362d384cc83c317740f0482f88123252402c4151b511fd60198e0e873b00e46ae433f829a0e720dec05515e105160de81448427084c19f47ef879e20f23e1c40b0c511c8e01c8e608e1b0174386471180c24352380c61f21491ad613c91ae8483188c12040b7889602da357c41321a11a962ed910a8d4701c442c462d885e41c4896873c8c53172489b460f84ae43622f4c5c7224107462e481d08b7b10dc08b81ee8b6f3d7c0d38e728ac719142b5847887d710941e4817f03be1e743cd87cb0fc60faa191c1910645154e83681e28a770fe41f782ea8a4b13ec2db85e089d717740c081e288cb0cd442444638862118a1dec43b0e790e261fe83f104520baa17bc38905ee10bc1f7873316a50e662828130871310bc1c48b5085ef10bc5a882f70713173c5a9435382fe077a17bc439085e2b9421d8a3d133603c42108435165605fc0ef879b0f0a1e743bc839907122d2c5a883ef05ee04c405880bf13e2076c0a9842f086a2cac21d8a3d02fe17842be8352873310bc1c48b4b0a0a)) (q (ReplayFast.packedGroup 6 0x7040dc842f081e0b2405380b10e321e3c3aa87d9126a24e45808b4902b2108c19e835b06ba087430b86d30d9e2dfc27082b505c60fb43938c2918921e4c33a44e18ba6100c17584e104421702640c60910a21a5c3a04c7f808205b263ec9e7017e2c7263dc34b080531e600d800d01c531de00d80e287ff0ffc85f4c75881207445bc471988121c62455c4090fea22aa639d049210d31c60ae8a0898db10741c34c51842a085c1564c31885a2fee1ed84409723057c6284af7846e010437381ee959703bc4d4c40f0f79257601d80e2829306e40588041039605b43c5814912ba1d7a077d02b01dd269e3c681ca92f719c484c47c588261cc23dec42917f503be0778bbe8bd71b3c36885ea8ea7057c14ac6d306b903be582875313b6029c55680ef0826070421690130eca2b2c08d80e7052a03ac1de863f0a0a1a4c47a81590baa05c469f475381de104c0e0842d20261d9414a80eb0d1e029c4d4840717220efc3de8a6f13be25ec57b83d5066a1e443c786730a0a2b843a987d902b20cf435f871306b91ef605380ef0826070421690130eca0a544d48b91077e101c1de86ed01d61a3c19382b718da274c61883d51f2e27b43de833d08461f143ef89a7072931b615b8327014e104c14a89a90236039c63649a993ce2b6c3078b1d081618a67cb89a90c5131be209844098db056420581cb1a6e1e440b887c10baa43d416d4b9181de104c5c8477d8fb21df2618c6710ce641ac5024bfb87aa1102307c6710ce641ac58e430982ea2e020e4c25703910ae621287df0f2e0e440ef824301da0c62077c0ef177d0936618878e81df03bc58242218a2e14541a640ab861e02aa077caa30c1e2d245078bfb15ae029c5948409067a05641e281cb0f1e1f641ad822106ba1b3c368878b0fbe1f1421680ef20562c02077c335127224d415b842301d60ef434786ed06120c1c1ca80ef049a0ae2307c3d5141e2fec3078b01085a2b5c19a80a7165210240ac83cd03961e443c787790f821e147cb86b1026241e407681ef170205dc2c481b2934f05dc4d383088c1f10b422083f107e6183c0f4846285970b2c1f64c6b8c4240c260ec2b713b108e660e80a70471319e174862318cd31a61458f4698cf00fc11f43cb8c3e0bb211ccb29079608e260ecc1d085240a260ecaa3160a3074053840f16522d241e082388feb10242e3815f039d08e659487f515ae2fec10f8d6504723b0241ec4251079318e53c83c31505317e3c787d906b531760c485dd072a39940f14c59878e0f2c5834c1d823630741064c578c3a1b92628c83f06b9313e00680150129153617782eb00861532626cb0101e2297a625c32f066e29ba622c01d001e038a621c58d036530fe33384fa985b199c27f4c0999ce1adc6754c07801205ba5fbc419185a1cd25dad07b0d292eb620c801122460dec02283789757004c00480e49747106436f85d50e692dee23684b696d70f24598472388f61c8a5a2c58f0b1a2daa578cb31078e2a2a553c46b1689296e0c1817f14b507660ec81de952717fc2fb86fc90d71e143cd47f595ae0cc455142c38c421a1a053d02b014d02be16180ae8d333d2476082d51ac91a561bb8c3904791a4634a8698860b17dc34342f3881a2f6215dc31f0632190c89e42958d22276c05f8aca815702ac82940a782360bcc20c80a7052a06fc105843b0243404c15d411d82422eb408e81251ad10b1e2c68b7a8577176c0df8f7915ea19940754295960a029e179841918120a5408d843d174a0aec2ed8f790d4a0dc41b180a703b50aee1798c0920fa046c5d28419087a404c14a83d707a20efc10382bb106a03ac1de87f50eca0c1403f89d31506301c1638af08ecb1764835867715e90c165fb811b01ce1a4464f830517a2274c54d815b1a6d1a4605e90d2860b327c4358bd11ac634dc122869102b627b215dc9df154e29bc57c807f02b617a43b282ba85e70bcc182866d83e62d9a182cc09052a046c10583d707a22fdc5808ad7056e297c213830485e7302408d8207041a10fc1eb83d116022d241de80eb0876098c14a8c09058e2a8c03f8bb4858f18fc5fb81c10876404c08d837106c61b043d68403074a19b4163800b0026007c05580950c120a6c5d586e10c3a0bcc2b482450972274c54d8a9302b632da3fac34f154e2acc533807f17462ed41b787f495fb162457e4a778dde29da61ec51b0b8130ee3cd8c318f0a06ca617c4fb09fa13146cf4c099812105c0df8c2f0bb63de4618843b01d6404c3328af498730ddc312837a985f30bc5b34c3580de0662422c341108930c65c48c2f9812105c5ea4bc18bba160c5e04c2d86f2188c49f4c2b855a0acc031903a86a7130c201430594be0d4c5558304984b109457040a7814e100a611c37918430fdc2204c07881602f419382b7180e26a416d4c1d97222efa3f6c6232029092e126824b0fd9019e03381928f2709343c94c198c7a40ea604cc0916093056867800921b9304e3398d8e8a63171c0ad858d0a6130462838134981b0f3c0da4c09977e10b481c49d9884e1f144ec8308980f102c2f488aa97ff2f348384bfd85123c5a5fdcad7017a283a5fcccd9199a0a246704bf797ee0c9c1958a6697ef29bc1988aa685772be42c681b6852b0a545fb85db037e0aec20a811b17f219e4105843b20262bd25fcc2951ef2) (q (ReplayFast.packedGroup 6 0xebc439842f0c5a1cf21d7c3af132e262c1e181f31316251c83886930d2e0ebc4cb833d10ee21cc217873d137e104c83385d5136e0c0636983008c5b081c312c411015626fa1d7c7bd082626fa1cfc78b0faa10240ac882f06ba170c366873080b3046c1d78059041502ce0c08cbe80b310bc02c902b073e02cc20881bf20261cf483886930d2e02ac376868f18960ebc6268a5f16920fac58044e198b2318a1cfc0b3082210bc0df90130e7a41c4349869701561a3c02c902b18960ebc83c8441073e100c15a8a5f189a2c045c084271fa60782055c1bf0155079e1e783cd14f105160c08bb680b3016405981bf205613848388411085e1a4c34b90130e7a02ac0a24059875e2e2421780590e79052652d895280b302cc20881bf085e404c838863f0d260164055c5db11e901661d7902b189a0ebc05984110f7a10bc22083d7205641c4349863f01560b241df826b037e046c31281e70a961bc431681491ba62c141cb84f500ce088c14a8f191eba39f4305822d0806016431a8ed1214611a46788801005a31ca316d071016610442178441037e175c289905109e6374c3898dcf055204740ea854683cf0ebc0f34625837e1b04336868d18ae189428985210bae170427784f31b9e37246e38daf09020e72055c0b3082210bc0df90130156176c3528f790d82188431640ab885e02cc208844107ae1ef405541e783ce2d223bec4250ef902ae21780b3082211041d781bf023640ac0559071140a1a340a48c4d1ba5281681583af016606fc626863f140a374c38987151b9e37348c78dab159637445a2c61b20292b2e3a08b4902ea296a502c7ad18d605d43a08dd08c5b40243164819885e1cf2312c6250dc9079e5948b8103ce297a336c6c10dca17b43d6414982922ca214ac3d507ae0d32111c295044618222a4c05f1732025a033cb0500cd02ae2178b0520e21cf405590cc875f02cc3368121887606fc20f812086130eac1ec414d875e053211cc3cd162502ce08d820d0236081c2a4823906121754217840f01d60ef422080b304d6029c08d8337061e30c483c83ab0b360a6c27a8819097601fc5a28ce890332b2c04f45498236081c2178239081e1104059826b014e046c1de8c3107560a6c19b81130a922064502861f1739281680b80b28a9303ac1de842f0472103c0e080b304d6029c618844107560a6c27a84f3066e41e41d4854917b62e74502807f0c3a166c02d8ccf196e33c41ac8b288a930ef42178239081e0704059826b014e30c4220839f14d20eac14d8113066e1bcc809811b0a9202543e7801105da32043408a0f16522de40ac80bf1a6d2c1600d8015023128e68049092906b272c5178a39106a295a111c223003e046257bce131c4e09cc7014acb89ea12ca502c4b50cbd08e611c8b048ecb0704809876492df3c1c764430f885e104c5ce861d0c361cba11cc239177d05360a68a04847308e420980a7016609ac61880eb077a07042178441061e25ba502c6c90699264e2128c5c84732d9c08d820701d61a7411c430f873e0eac201830f053508e605380b304d608e421f811b040e03ac1de8ba5085e30c44b7c39f075625ba4bcc4090b8e25e215cc17f057125860369036926b076c82e82e89157056463848718cb22f6a41fc8711f7e1cba41ac33d06011f8e30b90868f271914849477d8f361f8c3bcc33d07862e123a4c5ed0c4630aa1a8c3c306b90b5e3df874906a20b5a3a0cb790ce62b5a393d013083a24da368c41d080513861978aec860310245c887f4852b007400b8118844310d464086930e8103be21d81c120260c0439940b3960a40ac08d8207016603bc05383090b8617541108a9b13a629e43fa815f08121e3c3ec882109c22a0c19e83c505291b3e1e1839489c341e454f83878da6401a110c3090baa103c1c380a702e2088450489e713be0574502832f0497141470b4221881e10bc22083bf061217542e18387014e088456d8c7d163a2c842c6815b039a1e443c787790f0a06cc0bb8b8305350886207842f08820efc3de83090baa0e1c20488ab02b21e3c3ec822115c22be419e829484430c242ea840f02b20e1c455842f08820efc3de81c12026092c1104309881e10bc0e0901321320c0633c8af484970cf42118409077a1bb43c587910f1e1f7c3bc87d9072a0d740bb86cd0da60a6c39880ed0baa2dcc05f83988443102407581c113262cf40ac87910f1e02fc282832f0ef21e1409880ed05361a4c0bb8af5036617542c68b4082f71f843c6882e81672a8c0778acb0166283a0a4c6d316fd02ce5df80b3028b0cbc58040b3814e2ca40a28835081e10241e68c750f161e443c787790fb224d449c8b0116920564211833d06b60d7410e86cf0da2052405982b505d105265bc80bf038206e421780a702f61d7c0a48e1106020e620bdcaf717bd05160538b29106a103c0e0842f014e10241e684e1126a24e45808b4902b2108c19e8221056a1df41ae86d30d9e1b445bf80b30f020c2405dc58912c102ce21181b90ebe16c43938bb3185202cc05d824b02f605123bec40903721f543ed875f0eaa16a4417467582b210240dc867506b616a43be422196920cf41e682ef05d2100c340821d045619d42e185c716fe1e4c11090a70a8d1e4e36286e48e3320fc41746758812056462f882e89c30f3420484cb106a) (ReplayFast.packedGroup 6 0xe125fdc7331ef2173c1044bf98072116a3e2c5cf0f892f7e0e382089793165c2f04bc7895a026a5d7c137175d1e4e2258792977f017c8894bb78c6a09b40de8fff03d92ece1689086974b0b446ad4b998ce626ca321c6370c860aba5c4c15b049a2ef2427c17f20ee0f0c61d47b3897e413a3b7c619109d1da6030876e806f00cc16790fb0f661da42f187ab006d1ece0de90fb0ece1eca5c2c1a51d352e0e01e8dbc96ff1034611484f909e1172132c06304c92d0600a8c0694ff103c53f4b3588261cba592c5d103b5150e2e585910a85084e25f81c1042603ac1de867d0cee1a5c51c4b218d2e13da337c6770cdd2c7633e86db0e692c1e03488c095fb17245e4424f80a2093a087c61d188d02be08780ae95ef1004024867107ea0bba56dc02d00e503d602980f4876b01bc1da4acba21212dc2d04aad850a09b47984a79838631ea53ac56712d529be51780e894b734042498d1e945f006c0b7428f851e0a341408cd49413102c5604a058026002407449e799ce09c478949c993923c6c13b8cf293930a345e349c399ca3c4413d8f3e83cb03c40f24985823a048c08f8127194525ee097812d193125ae037847892a7004c00480e0921324247af44ff89fe24240978cb2921313fc6f247e78fc234043f38d1e91cb020c60648d79c8e0b4c6a040e58036003407248ab829605ba451c26d0506337241fc215107d22462ed873490b3105c42c485d89363e9a422c1c110891f863f08fb309063f3241fc21905d51f9e2408d0a8fc3123c24d8f9a8f8f19c402447bf85a20b3c6c7479f99ce09ec789479d825a32923b2cca119c604b467b4365882a0d923a8cca30e4f345c26b8cfe8ceb1064891873489c7176427145b7842a16da314c0bf1385189641e88fa81a3034401243798dc20de229cc00b00120462299c5390a65183e53a8f8e8b6f085c15545b1882a2cd2149c0c1017a2722145c36710b909fe1a0898484fb16c413e827f04e60a2c5fc427d8b620a4c13e8bf884ff334413f8eb28b6316c42db826f050e2fe22dbcf2104e233ea2d8cedd1d7a09ec66a456b88f217e428f45538ad63b9a288c0bf13ad143e20b81bf2026242420144ff8246049c68944e18bf217b437143ed9ad60b5476443db8b7613fa1e0c37b0d820e7e61c896a872739d4674819f1c310c1e2db8ce684930f244c7424788761d92109c5d520d21cb4399907507de1a5c39f41e7818619cc314417b82f640ac21790710e7a1a4c34b830703ee0e4c1098aad03ce07f44f3421394f22b6c1968a2f085e103c22083db0c9e41e41d58b25030239dc1878b2883cf07dc517902b15b6109c53c88d711b641c434b86930d1e10bc39e840b03ce2c1c12283250f8e1efc59484130c1e419c7cb85d901862c720f3c42f0e7a1bb4838868f070641e459285dd056e102c0dd842714f2079c0c0858909d6154c3ce879b0f3e16c4288850f0f961e1441583ed04260c940da855d1002091c124808321650e4e0bd902b20e21a4c34b830703fa05ec2178393073e103c5fd439f82f640ac83886930d2e0c1c0fb8393085e1cf437684e1073e189420983c114bd1896217873d0dda0e7c1ed84e104c6189433a83c187822c0233ac42f0e7a1d4441f830f202623d42ea817111562bda1e0c427141e2d2433a8ad6873f138450d89d3150629bc551842308260e7a1c9c17b205641c43498697060e07f483c817b205641c43498697060e07dc217873d0782103c0f383930fce1f843a8830f0e4e23d42ea81711156166c3278e1b1c8a0cb457e4873884e13aa3f3c393114622944e58a29065a193c0ac8a5f061e0ebc0b88e1a878305ec81590710d261a5c18381f70782104c83c8a5f03ce1f821e0c17b205641c43498697060e07dc217873d078241e40f386250fc21d4441f830f202623d42ea81711156166c3278e091c8a087c5698581159d1f8650284271601189645188a51396289410f8a5f0c9e056441f830f075e05c470443c1a0f20e4e50d89d314de2a7c2138a1b03ce254a192c3250fcd0c1e217873d00b221cc312805912ca25fc196898b085e1cf437690710d1e251c448899707820cf4211824507261f843f2878d0f960c1c15b8973081e21dc43987f5136e0ebc4df4891a0f22244207805912ca262c32789bb128e21dc43981590b1226fc18783af02e2166c722489180b22594327897f065a262c4b9821f137e104c41f830f1d9520d63528f0d1ef11f9e15b83068ceb087c15b833d0ce91d462dc897b04750ebe2ea90750e6105ee1d781fd02f60f343a883c9160d05ee1d781f7085e1cf437690710d2e1a4c815817b11b6235c5178adb13ce109c3a88b0702fe2ca420990670baa2c840ad87798b1a0e560d987810f061f7c3c6839507c62ef23a8c7bd08262ca20bdc3af03ee10bc39e90710d2e1a4c8158a5b02f6104c41a8751084e30923a8c6ed0ea2225444889ed20ce05fc3bc85d50fce2824455878718851d463768751073f0cf43bc87df073d1d4620486ed11d2239483381590b8617540e78b4102e21e3c2c686d30ea21c9435c86b71c2d20d645188a520ce175452b86d3106905ee3768a5f141e2d2458084230ef205ec3f385a30f3e41da0bdc17b0ef1296e81587bd0826297c5809079084e28165078b8112a70564336c5890c5b060461d84ea875f41c434b869300b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26200cc24f0032177c3e84019889a112c27c8019003e04e42ef809920111a5606b90448c0b060473941e78816079a300c3d70881093e12780108bf719c435f45f3891e33fa2f2cbbd02b62f922c9c41d0e65113e0ac81b2870f29cc220423f8b8e0e1a059c7f51b7e14b2008c923120600440bd403788262f52011c16d0a8900460088c471161004611f81c700460044059816f089e0f440fb85fb04d6006489e88e91252163401b8023114a064c0bf8df31bea37ec13c82770b4237f42588cb4889f0f3c13580370046006422788e903ee22940c9817f1bed113e01b8be11c3e10342f980110c0a0d04214887b0bca0e7c1bb869505be0b8444d8d391c52135c48f423fa0fa24ea059c34f139100de2258019002200dc3258919112a1804059823f1162240c22780750136164c259444f847e22c401b88ef0ca2245201bc037016622543d6815d1252221422747ad806e2722227c0370166225443b81530be6181422785d70a8e029c37245938b2624c40fb8895114a06040ac88db079e2e542c48903036a1e045ea879707a220f44744037806e112c2268c32806f00dc458823f847e22540ac88db188e240a11fc23f132621da11fc11b02a617cc302844f1392029c0ae89290bae151c44286e4806f00dc02c8876816705644e44037889602cc01b84b5122902ce22580b3047e020c25b89148e8b107c0ed423f81661d142258d03047e245423e9114847f112c25b40b3879e09ac2fd85f30046006432e823f0f5a236c0ac815d112a24a42c9893103fa07c41ef88a5032a02ca3d6c23f0be609ac2fd865d0f5a22544c9c1fd12051eb6481840d02a618042c985fb0c0a1eb4217887b121b1bf439e47ad881a24c42fd8bd503ee0f444c988e90f5a05243778cca847f17ec2f9826b0cba067c486823f172a2ecc44a86010b26240c4e18bd387a236d25d9c5f30c0a2ecc44286e297671b7c49d423f833e17cc13585fb0cba0f3c01180190022181446d823f0dd205642c9889503fa07c41ef81951cba0a0c737490d82a6113c48688db02b2057444a89290bae151a486c153121a2e5443d8902972b106449d490d84d6054c2f98011121a10548b0823d06f924360cf85fb0be609ac32e890d07ba270c2c9860103fa22524e1c5fb04d6006489e88e90046181449881990dfa1bbc73f82771cd924362fd826b003244f4474819f0be619741e78153004618141bd89c3121a164c49881990dfa1bbc745490d833e006449486010a4e225474481f1206d1d16225890d0e8a12d2486c26b0bf617cc22589150cba020c6864745879e09ac2fd85f308960064008890d19ea314c7a0827705063c743a28ed6921b09ac2f9844b0032181448688a513262ecc76c8bd319862e5467e81811262164c49486012012149c44a85db0dc634425e9c44b033e39a413b8e70976724344c988a504d617ec2f9844b176624c40c086591d312ece225844f0af5264e0118019032a164c3008923912a2466442893a9223103443d490d838224342cd90090baa24ea486c5930c0207c444a48ef8896192c25b48c7867a0f1437789929137113434180d7203522160df85db201121ee1a083d106f521a61a083d108520eca300c15b1251007e2258019089a007c8159094849f21a412786010be6112c00c8011089a007c44284b509f203b460d85e10b86173c2e8868501c6025415382ed10f6248c44d88c708cb141423248858be6310c1274869806e112c22684f9187204ec25a89188fa3113422787d0849f112c25985e1006e23bc100888500220064101809710d2112c00f85cb0b9a24445e9890d01c6056c05f8d3d1a8234ec6a1824f19351f460e085c08f5f0a141368f3a86733d6c76282d51acd00de01b844b0672312c23f849709223f0a19cc037184611ec00c8011067211fc2488c59054e315c30c809708963d541508f2b04d6046c09d813d1bc21ebc6c1433998b2308c23d80190022025c3e8844b0672308c7a682a11e4609ac09d813d1bb221046bd47d188960ce46118f4d05423c8c1538c5704d611ec2f18c250236112c09d813d1bb235ec3d7c2f9059e1f445364339806e308c2428c5905423c9431a8037090a308c62c8f4f05423c941538c5708f60064008809704d6308c08d813b027a376c6be82f9037a0b3c3d783388c27184c5d94c4b8896312c7ce849d1f31312e24584851f5130e62e785e0806f00dc61c8c4a806f308c2258c59006e3cb41508fcd18be3e6a01bc44b1f36318c7768c5904d6308c7e084931f9a0aa47ab8f8718ba04f401b84d31b091f463e8833898c7112c7cd8c5918460a9c7e68c5f89263f0262ec01108f6006404b8c2298b3308c23d80190022026a62bc44b20e601ca626c2cf1b2d312e6258fa709023f52625c48708fa3eca3f0c7e1091a128c24c8f9c989311fc2458d02988f0f5c618c40d17a9308e6118c308edf00e43b74c438bf6195a61cc5f30bf6200a618c44b18623404685847d1a2530c62258c31091212547cd4c3188963e9c2418fc09847308c2258c30806f04f409d8d85006e378a5ddc49b177530c66158cfd090a33fa615c49108fe3422611c499184530a61a084151de9309600c8011012d272643b80a711b5270e4e489c29847112c24f848d1f31301e09e8d8b00e60b3c7af439b87420e6a2fbc5ed0bee1a221c2c051005a) (ReplayFast.packedGroup 6 0x23dc3c0843f0f2e13ac47d4175884e102c00b884b109a1e5c3c684eb177a1f0c0e588fb11ee23c4058809902e90dae29881c106060644138801d08760dac39e83d9075617a608381ee8a6300641388862887f16442f043e78b2245b2181c01903220efc138800f002e008410a88b910c610fc44f88ff03fe21fc205830307a6234c0b6815907ce150c47d8195030216246fa8df103660b3c4d3878287cf21fc0ac88f718560c042c685c70bca1b4c3c783e71c922f3441088fb0a6239042ca849511d50c0e205889f077e237c1ec817f060623dc287c58d17110c0e2e5830302a6236c226c8df11f6189443580ba8607086c10a837f0832241217fc30305fe3c4a21fc1f911fd0e3605e81ca871712d415484b2859717f42fa8217001e005c10a80970cae0aba08cc57d0bc1007621d901280330644226843f04e223fc00c857d0b1a162447b88fb003a150c36f8904803b144c2e5871a803309c408d8c4911be086400c801d0d32227a00ec153077e0864212817f03661e043cb81df01e2232421c9182803309c408d88df11fe22e41df8217001e085400e801911ee04640fa80e110fe06e420580bd02b62e242f48d331a6a2ea469b838d07161d54165411984e2237c08d85f5002e0084303821b042a08140c9889f082e05fc1bf86e3130a09c444f811b002e007421c88c9023209ec6aa401984e2237c45c811b001e086400b8021003a1d141028193113e05fc28784391192046400c474584e2046c62488ff0bfa0864303821b0876100c1b5854312191a6621d9182889b10fc0c8827107b110fe0c883d3087e10d41388985120910fe13888d31172046c0078021003a038443f816d017a056413d8d368823380469b82d51c390ece43e888b11a906462db8c5104e210444758093096212bc21f83cd0792234c46f827104f6312445c86030bea085c10d869908660ecc0f481910dd623ec34488f10b12113234cc219040a105c13f443f8b6e31441388217001e005c10a8097096212bc13d8f3f1e823b047878f450c3218d402e858d0b12462c5fc441198a217f42fa880286ab176c3a2427b90c60cd445c4271885e003c10c8017043600741388413130a100c02480990ce241ac074427184f609c410c8017043610fc1aa427b918a09c413d8219002e086c1aac403037e22cc04c427b882210341388355116617d430382150dca09ec495869905a21c5c6a946998ce2085438b86989257085416a82d30e2e3b0213dc27b05aa0b4c76848b3801e007409e80e084f7357c1688d7084e30d5449b843f0b6e22cc21f88c50822003c00e827b04e224ac070427b842e085416a82d304f509c610b821504e20b4426682751a9d09c610b82151ac6327c1388d50926f086410d8403189224ae101893691bb2374369892a86ab01241aa901298773aec13c8f0084f7333c266827b1d61225e67182711e1d0d56208840d0bea181c21f86e5112e237449b86030bea085461d81590d0e38a472883551c1531260078017003a06fc07080988f8f086410d840f107e1f1c2014c438d06107441f488b82b2222a61dc00f004208040b6487d82b6057443e4c33801e00740708c6d1889189631288de985721fc3fa88f6930b06fc20f90128d9f0cf4367497b8dea1ce208ec11d130a25ec65881291a5d2e665cc89749387070c0e28025003e44ca3f3c7e7198a3a0c0d58df88fcf1f9c65d81a51c451f9e0d0819f19ed1f8618f89c306310aee00982ba81c71f843f38c2b189233f2009c0130012038a617c46b0dd52fd62c08bf4984b17240ad82d908a21e443c788151042136c2d7852a984718748134bff955e1cf25fec6f50de218223e4c7c9001a42125e6d007179a13aa5f0c46b0ae9229615e83192022229417441e39876078a5eac59518712f4e20c8730979f173c39e8aaf0e7d02ce2e3815f01652f060c08bc0979b20843cd4bb38d2e1a4c30445e7805a09c402785e704a50b9617082e508052e5613b8ee2971b22a48c84aaf8c7e1ccc332891e8c8319943208608898b131434984fa842709fc37e40118022084a33ac0110ce9143e008850e875f00441d741678022059a110c01104411a46008869094e700445e64a71802230ba4fec01117fd279e0088bce939300444fe4969802225a2085c011021503f600880fc92b700444ad4851802221424e1c0111c09264e008912292bf004476f493b8022394a498c011236d24a600890bc9247004483a47f180221fc248fc01120cd18260088608804b00440124387881a0e1a48cc12521750ede022895484c3412475b40fb81f60edc13040f9824e03e248acb1f0ce62aba481c63d05422e32477c097007a076a134c03b00ca09a2474c03d2109236e28985910a7d0b660ad81cc843f0ff41f9837681a3087c16c40cb8022032c06848b1879a29c2452c0110c4638120abc01102ae0262451c00d21d5226e44d88a31b1613446bf48a389aa135c7d3489b9fae365c2698fb4912b20844094885886e257a421c42b108521ee06982e890ef054c0e747eb88162ef2226c6731ed909be880826f05020a141368f2084df11341378bfc8fa30b541678f6286170c2c1cd47ad890e128467e46bf80e6228c4f344cd9d663b0413b8cd0889b3c3c1398f46889714340ad84cd0fd5093e2068bd2803303c41938daa80230064008401f8272)) (q (ReplayFast.packedGroup 6 0xfa61f485cf0fa10fa62f383e9126617841f385cd0ba224b449088990b8621e410189068b87056c2e1844308922bf43c788210b1a14aa1f4c5e70bc217742e185cb125a160c2ab83e910511f462f385e083131bbc212818917dd179e2cb85950afa110c224883f103e179c3e88863042a21fc44085c7111b056c295487f8bba155c41687a1083e17f421084ea90c71f442cb821511f11f462ca8597107e207c2f3857d07d21f444964851840222323e8c5c7120e080444c43e98bba155c41687a103761f441f484ea8bcf249449985e70b8e223c10088fc907f165442885dd107d2146414857d0aae20fe499821511f91ebe21a85fc8bcf15f422184490a5214ac366815b0d4a223a2abc449088a06042ab438f871e179a1b9c7af18750b7e191837285170b7c145410b821607ba3f8c63b09f91f4e05f81e501e20cbc50b46cf905e2e2c36747d1888e11243e9427b84f613ec8ce829b0f7f1a5c4b547938cee037a3a1c06b10ad1c963df87248dcb187436083ab0e861ba41ec86918baa16da33ac04118ee05ba007c42f0826176400746418cca30b214cc2990fa114c6310866701bd003e00785308b6f003c2db4605801e1812312c00f0c8118260078bb28c0f003c5fe4603801e2aba2fec00f179d032e00780ca8023003c00845f5801e19d2266c00f14710ebe00783ae82cf003c0b340ab801e02aa226c00f0f2508860078220887b003c34843b3801e29ca18ec00f14e10c0e00789fc8597003c31242ad801e272213dc00f12d1042e007810a84e3003c428426f801e23d211ec00f1325088e007895e8433003c49d4217801e248a10ac00f0fe103f6007891e81bf003c3044025801e0092011c2e5047900868b18730802f041c106400f802e037c007826b0f9e026446480210bfa17d410b8219042a1964011826e81bf03f410b8215001e316c464826b043209ec06f821b899a0f7a07ec00f04d617f42fa8217042a196413740df842e08540078c5b04e200841358219079e0c74011c3df07ba106413f40219192241200cc1a3035a32f2007c21b11fe22b407e8219042a003c00c841d05d20084431800f0b9e178445680fd001e310c10a8219083a0ba462281f9060600842fe85f5042e04f415786570b9e1cc401183d320fa0efc22640238bea181c42586e8804308041018c32801f22b410b8215001e0aac0118904801f008409e800f11aa008e21e82ca801f22b42fe85f5042e08541568657096212bc0078021918a2412007c5fd0bea22b410b8215055a195c23d830301fa180c10c8223001e31143428dac801f17d430386e5115a03f4164800f0042132c06f80230765088e2fe85f5115a085418180fd0c06086430388390d0a23540fd82f304461baa10dc8ad01fa103c10d883e90c707fc431444d8b2a21fc44f88f702b6113246bc05b0b392356431801912090ece2fa86070dca003c010816d042a0ecc46e8e0d062e38d2456c8c91159234e83c83dc9193086410a8271081e0bac10dc6710092086a462c219042a43e413848b988321ba2019c0a3006509ee13585fd0bea085c10a865904f5225e2c88c1a899b105413f436b886e1b4218ec217042a13341b5889684b3096408a831c800f014c0518006868f0d1c86548b38bfe1a2232ec61f0c7612bc32e48918912246207ac0f50f45222e28a87b290fb1ffc1de487b883e2242438c61d0c361cb20ccc00d001206623e8c03f1b790d2621883fd06921f82392c7d11ad1007600e87248233109408c42d98b8e0b6211fc15f047d21ae2dc85e0909b124c5dd484b8b962f22401c04f17291f1e2c891548f4f103c5ec47558b96236a3a4c29d17051d162ec8b1c8e87187486d436987f2256a0ebc36903ae05c216bc40705ad106e20d89348e4b070457a471b8c361d22371c3c914ed02ee1e480ba8d33003c5d640ef883a03ba312c43513cd18165fe873c8b6f104c217853197fe41c210dc219043610bc201443f883621ea019c0330f4e421a1b5c217042a1334136828319b10c0e2fe85f518a216dc049865685971f1c13840198596107400e811b00320c0c217820a86070b2c20e801d0032046c18143318b7613bc2b94303930a081a165c2710032046c106820b0876261213ec5950e8509ee1ee827c83b70dc41ec401984f6080413d86a503b626142e78019065e10e4464401983ea227c08d801700420c0c00c82cb01be17842ca88f111f606542828604860717f42fa8217002e085445687cf10e1076e13d841f0b9e046c0078219002e08540ed820105d222e400c8095115a01fc1e78331230a338a13dc11b186609ec181887f06d635a4282904511e110466b486b11add0dae05e80bf117231b44784303823630cc181427b84320854181827b083a0ba2181c219042a104c17482708323412c2f041758a1a02ca07ec53101fa07fc13888fe81fb09c407e8904803b070400e411982fe2fd207ec36b0a620c0c0c88271117208242e78119041221fc205889f077e17f42fa8217001e086400b80210c0e086c10a86e311a61ba41ec816d02b205d446484630862270c09d813901fa0abc395841111ae165c1b0417590fe234c0ac85cf08161b342138175087e1a6431246e3877e0f4c36f88df11ee05fc5c446998bea181c1f386e88c4b1bb40cd844c887f085c10a87250c960abc03a85e5036e) (ReplayFast.packedGroup 6 0x25140ac89888cf70b04177466999ee3c7c13b8f4286970d2c86545fb87920f3458145f3a1c62c522f8c3c914f917ae340867b01bd164e25f8f0a8aaf445442685f31f31042e21b810a8a5714642bb4449807a0d52178c2c105e10f6e1ed857487cb19fc3744391848a0e4216fc5f11165082e00a800902e507962f5813083a3364c6be85271a7d04c60f28131041607340e8820483cb082c09881cd03ea0792109c5970969079625f85cf0382170400883bd01d630e407786c70d2e42a428f86fd05be410c00690dc83a312fc0df85cf0d4a30e47bc90810a6619f433b80df0b3a04ce2368b20826340ac2238b570a0a073410585cf03a22bac1f28a43026627dc2e481e702622af4338859282672d5c521841f0f5e14140998b11165e0f14521819707b205fc7414133883e1ebc59785fd07f21a940df8b570a0a0ecc36b87390426079409986390c8a2d3c03a84b687cb2bac0e6820b16ae173c09080ef13ee079c55e4399829e30d21c3c6c7029e147a195c67f0cf2037a105c20b041a04840e641d1865e2baa0e6c447039a0cbc1cc41cda0562d94223855714ba0734224842f20e220641008a0d0dda1a3c57f80f107d62d1c07885cd03a2410c5b780b10a56141c326877b136a211c2fd41d18b9a212c1658b7d208602c44da82d90d021e2c60e8ad4839b2d945bb844703a2155c52e85eb141a02fc2e48399084e03c4193832b15aa2a8420787bd168e05fc0ef87990f1a07344178153164e0f5c114838683a32ddc22484470aae29740e88aff08560f922f5c20108910f9610083e514190746217820103a228321f2c1d1073340ac57f41d1817e03c41cc80f10ee61dd44ec878d07ca07422f3c2710779036e0e38204800f036c00345d781b617aa2d6c0db0e95161e06d8746826302fc098455ba27e06522abc1fb089114be2c58c248a57020460845298c361cea0f2c32f0102141c099413181e204c43b987750f2e20442d681e485fb0f5c17e44df919a084a224c059088f26ec4de82151341111620e85fc86471df483b4017802e0c8a221c5130baa1cb439986db04f70fbc1fa86050cd61cfa09ac6930c09036e09a8529124e036c4978583026a240413d8529124e171c06d892f0886112422388d902b614ac40e8827088a093c473444784f611243e844458dde112422285890306156a137c5190d95036e06d81350e7a10bc480415f8e7e22fc1f7826f0b82199c39940db826a1be447386f5127209ec22184470a52249c2e3852f0d26181c06d88d908322f2c11e860311861cbc2ec840b0ce2247406184df0cd2205a06dc27b0b8e102419e86d3078a057c75a80da86030cf41e283008a5f04d483889008a5304d449c86911201129e42d8513094e0a6a06dc27b088611240af852e819b033406d802489b7187430d887a89b3144c2eb86df02d2151a253c4f50af512962ed85b687d303b46174187848a061a13dc135112624040fe805910e904d6252827b026a23f41f488ed0afe110c22484a710c62202253c27b026a23f41f488ed0afe07d4450887f120d09ee25284a7114212940fc886507d223b428383e9094a23b409a88fd0b0e07e44328081038223e4221852911e612fc3d9851704f6411401d8cfe894f04d425288fd0bba0fa447685870aae20b43d084eb084e40ac46544a5842a07ec45388190dda085409a83e9089224cc3c4818117de109c81588d083b31a048724135894a080c2f384a5026a16442be880b10ce21e40ec891b094e202440f88291019076643c8867094a04d42c8857d03b2129c404881110a2110c22380bf0b92136a0ecc867094a13640ec8823040220a444c41d990f2219c09a857d03b121e6433880b026a16441f4890b121e245c26cc5c5094a04d42be84430892111c35787c50ce21b3426c48679016046c1f4850710ce242a406c201110d202e09a85911016129410a892c901721e44148823101a04d42be83e91016245c28384a6901720943ca8823101a21e409a857d07d231b43f588bd1016129a414c5c7026a15f4414487990f2129410a889890f30804252480b8a0e22f2252c907094a04d42c888f907d223b42be84430892202c43281ff1102171c0ad852b104a1e543f588bb18da1404479480b87d2141c47644a59016002409a859111f20fa4476857d0886241c252888103fe21940408cff0622445c1aa480b826a164447c83e911da15f42218445094a22040ff886501023e6467f8475012d12961f488ed0886112422285c702b614ac411880d0c9a1292099c42302fe03c40994135826a2232294c3e911da110c22381f51102172405f84a70a52136a09ac80b07d20854101820110ce179c8158899122e234405f858f065e04d2407c5b50bc1202e60d82151241179e2f388788e771cec32b47899266161c48b47778f12203a0ecc80d094d04ce0ec8132894f110c2228081094d16ce2d9852a826b02042218445026a129c40587769027019404b45299016204a26cc4d9112a14a2433c5010a0a219a44fc3fb07ea17f2447c4390bf91f4636980b287d31f441f4888d9872241a1f4c7d107d2220422184490afa16542cb88fd11f2218e2e3815b0a5620943c4879501762ef44708907080a1eba1f4c3e90fa207d4450483f9b7e2ef2414c443089222323e8c21507d207ec45345e7842a21922e1c41f0bf9))) (q (q (ReplayFast.packedGroup 6 0x9be59e8b7304af05fc1e4850e848b27b44ef89d302fe09120b3c109001e0424110816701a108ee2c482c682cf10bc20c907106061cf4349872f11521a22084c22101a2291411d8aed0212237c5ac4109857e2cc45b5825716c61a74084816684af176c0bf84250b12046433688b316be054c28586df0a8d08ee52282211662034412b82d704762d8a12bc329166205fc2128b5903ce27e45b5823b16c613645af85c50b1a095c0a981e3036616ac3c1881f21ee1a9212bc4d90bb60d5409c813d04ae136c36e8acb0ee5095e262868904de0c742fc85f4847704645eb422181a208841e88036844308ec52280d10832237c16b874515da2d8c4fc842709d61e643c687eb04422d7a11dcb590ce61d144fc843d08161f0c0f3879115da1f0412b823b15151d1606884190987176c46e40d58fae0d42068c0d102f62f7a068c17b01a2176406a89f881a303440bd8abe86bb162444640d186ba130c068817b148a2d6459885c903ce10940bf86cf12c62bb2068c0d1098705ec58940d182f6071c5ac8673087a1f0c0f3879115da1f0412b80d115150d761ae84c3106a3de435286210d123de433386a50c42176c0df87390f762a4a261c35d0733176c20f88dc86bb05ec4fc418b8bb2062a110cba30dbe1d14138822083df176421d835c820f041c473418f8bb2130c08384fb074a410a0c5c433020e07bc0c7818b11c108fe11f87570ea50d760e084bf020e07bc2e0839923390b5e2ec84bf11ce1b6c16ac10311c10b363eb878d039e072c1ad835d0b520b5416682d691cf176425f86eb0db611d4470c0cb20851f363e690de87ff1d142ec9033098a1a5c3018609042e0ffc44548df821240f2138c6770cfa09c246ec7310e66236e31082ca81ab035482147758cfa1dd246cc6030e7909660818024847708ec19980d104b20b6a3a9c4090ea521b620489790da62e423b1c9791b7e08fa162c51305890afe4fc8abf03ce21b2137c69307661824303826e81ff0afc07f46d19566079c570443d957e030c4fc43638a1a16043e8425996260ad420c8258869b08fc6df89ae84bf10642fe425b84e2066a010c7c50d5e188420985cf040610ac15e87a70ae61b44010820106c60cac21e884304be096c1a6800d18f21d8a46ac7310e6618843448665187d15362ca8ac886cb0d942a648d19f523f5424c8d14869313bc8264117822e0d22465cf3f1e86134c6b248c98afe2fc2462c181111909160c38d490489230e1e1888d911a20ba126c24d105d1d662d28758917b060c0c08a36917722ec4f2815d140522ee0ac815b163522ce21286ef17dd209e413878a849b05641e6824c9163010453745b3a0f60dfa267c44b05b2134c26785b2904f209c79e444b8f16112c3c748ad884e22868158aee911b0564126488380b605ba416c183030228ca225c8210372112a072c51f00360054072882c90f721ec8c940d98016002406c882c910301fc60647e1830606044a64321881a065c451834107a21ef45da42578212095c190431f88460c7a26fc3cd130508864418220878f18fc26f439187fa0fcc1bd431f878e0e4212fd02f108619a412f832a81a30ccc06842c58baa44d422141678bb610e4831831f02ce1bd41fe82c507ba08f45fb4167883e10e40b3906288630f5c5ec4259886242c20b3c31f224a1bc437a825907fa0b141b48167047a22023dcc5db1ef217dc44945b78d3a16da38dc3cf116116de0848a8e864b04443dc86710cfe012443088cd044604043f042458846091419242c1885e1cf437a86f10b6e16e4446832b0582217a0c3c3c7030d18a6060862885ff0f5c38d42fb91420bfc6e582fb1b85229e3398a26889f0f3422748a19eca3cd417c8dea87cb144c1f240238c46008a09ac13520e10d462048350875b0eb44b0489980be2eba428c11b10a11976153865c912b0f5c34640118baa0042055c41f0155224e20c823d0e6122365e58606910f030c4b6488184620dfa43fc15b161d21ee19783351549211e19a8ab890271124409482d82ce0d52224c03b08911eee4168d288ae701244238af686df18ec2b9421f807e00f410f87ba86bf0d7c1b7872e84e709cc039467b81be0cac33d487989b6195a1c7c633071d21d68be870c90cf37340928ce890cb339c739819f1c2d09ce556827290c738bc0cf8e8e90bf103c42f844084e73c4c1398f60826b10bc09a4669857a103c3344851809222dc423c67109d120c63698a58905b175482843cb8c360f2a414cdd51e86048c67b48239ec234540918de6903b08a410f900a8f3f144c2a0874b012d150601e85408e9701840328da0868f06341a3439d89320e72116c22d055d019e0338be08cd340643a582ea86e70dcc7648f1504e63daa13ac6690f3e0a3413a481b9a26362c0948f5e8ee71dcc7b7481788e618dc27b4763857a103c6d8901888ab17b422a42ed8ec60bb2408c0131ac109d613a8cdc901b38ec689819f1d3514e631b85f9063905ce582853902e50bbe177862305d1202e82b85ea90130c044c14351867a05641a844a38946125c67f47b38d2e25ea3d0cbcb0f1303ac1de86f10c1116d62da88308efb181c39c477b82ca40b23bac5d90be91dce70c85271ea10f9620e85b50a321cc41f2873286d70af41b5474b8086430a3a3c4ef1e151ba628c832a8db7070c61e46cb9036) (ReplayFast.packedGroup 6 0x14841ff89fb02b609f45238b65020630046018dfb08622d6c2e684bf09ca17040a580ca8207056c5238b6716ca43540ca8be917d6053c2188e0716b501be5a081031bf601bc27c427d9d36106c71d41cf831a2d4c0e78b610b1609f45ad84510a023e9a13ec27d208a2d9a13ecb6703fe073c0c68b5304fa17342f08b6684fb2d844fd80b116b6140429741cf87ce2d9a0c6cb6703fe2d9c0e783e716ce073c2ca8c1b13f6101c5ad8b6102b62d9c0e785950b1a16dc57781f903ce291c56080c9031a37ec13e817f0df22cca0c6c1cf16ce16542358437031a00dc25a44378b1a2ccc1e48e2507160f72219c15b16ce07e452384270729101e5b381cf0b2a101c2358aa7027612d2203cb610b1a05c45ad8b67039e1654893907b011e011425e889b0d16186c20a82ec839f2d9c5b28407148e17740c081cf0b2e2d84286857d03fe06244fd8b330b8e056c0cd81e30dda0f8408841cf96ce0fcc5b381cf22da2d820e7cb6703fe073c2f0443182b6171c2c1850d0bba06ec26741cf96ca160c4fd818116ce17345ad81cf1d361adc35886a71d4a3a9c1fe8ea8839f056c2e385830a4217740ee81971146066c83d86ed1c762fac5e0844b07c2073a20dcb4121a9101e0fc8b6683c717740c0858317822f3438281e287ff07fc5b343fd8c360c4a1f9c1f9148d0fb630f9142878b019423c43c389e23c2a06bc8311461034e06980d70786234424a8fb28787128442e43b999c63d0c0958d64872704946e2438999c63cfc24a8f4286f720a4093812f195d0de654e86d314f50d965a9857f16c10b7e16f851e848b01644d1418f8d3a10e43234107848a0d940c7810720650dae416813086cb09140c783fe86bf0af4207901915ee202a1aec6d316850d5631e83b886a7144455c434592a6358219ec06103290c9633e86770c0d0c8e5ec83f308c50c8643f830382b205744fa42ff8306230a12cc0c904b10b5e1fe836485ab14143e942cd8b8e2f7206bc57d01ad09162e982448333033c0cc42c78206431a07fc1c106d5032606480fe82bf057c39c42c18e4a01ca15fc2bf07da0b4c5d242bf9e0631347b64293897e1eea137cfdf1f52135c6c6410787ea222c304867d020d0976061833d078a21b211fc33d078a08fa122c1c30a2e1fa211ec5bf06a508ee08c898e847318a41498a228443145c3bd41018202007a105c5ed0bde1dd2104c4ff10ce24220f8c03f21c107be329865501bd076e0b28024837310342184199857a105454a418f8ba60b5207dc0fb10d1062e60c82aa82930cb47b54111904e2ef2085c3d706f50416118837881b300ec86e40d381a6035e06b84a311a1035e248849d093e340a069ca5b1a2503460cf8e3e806f023c0448024802f034406b80d1083a005c01b81c101a60af44428105086e233445283190222033c111806d0215034e01b81f701a500661c980191bea069c65b40d381a62a5c0f780d907ba005c83e80d1179600dc3c4859b04763d1206cc01701a22f2c01b81c1083a0d042198a690bcd034e00b80d1006e41f45e5822903e210740c7843b01de03ac2f482cb0f121ca43048199068a16ca01bc01701a210740698037057a0bcc2158324806f005c0c580d301a2036483e8bcb083a00dc21782c10372098c5ce835f0b36052411d837314362a6c08c8a9e8293166c541823b06e5036620e822907ae11045bf8a7f07f21b5c805832b027a2f0c76a40d381a2005c06c82bd0412034c2ed86a52016106a06cc20901b2062c1ee8af103de03440c586a5002e3de42ed854f0cf241f45e58149087e39bc1fc8605032d063e5e58229083a1ccc39783890a7616e436b8a690e7e1cf40b1c63f01bd036606880170316082411480d306aa03647bc86a502c610fc33c81db047a24a4043825d1da905260bb80d10316063c0a4418b802e093c0c541ef95da0cb4545418b831608220dcc5b911b222fa0b6c00902d9005e0bd80171dfa034200bc01715da2d640dc80d1166227e42e48b1313f20564204833d08460f0c20e81cf06021e2c3c78b5f0fbe1f642ea86e306a22d8c36685130e6a19e433f86070412129c0bb853f0afa22320dcc0d103e22914069835502a62cc42118b13078610743368b631ef21ecc33c83af041640d40c7c67f0c0e063c2d091290aee11cc374418f88d615ec2dd85190c122e9a00bc23915da2c4c5ac8435031e29140f880170bd227e45b181770b920d720c7cb130472109c0c589f902b219b483c8b628317034420e84c281af035c34185d92261059e0ac81b303722232083c4bf09c50346068810703ee2afa083c0d103ee40ac06881f113f2059c57681e716b2062c08381ee831710640c7884482cf03440fb816711be062a0dcc7590f01062e0688b5903e20afa0b3cb1301a22bb40b381f113f205640dc8329079a101c0c58b31067a108c16687830176041c5b1418b831603420b3c0d116b2079c0f889f881ab41dc191884f0f321c0c06a41098e123b4a068c0d102122afc51281fd085e276c83e8acf02b6059c559842502fe1cf437683c90ef1059e83e81fd144a10641e890790f7a166c569832114ce16240c083cf1d09042608481fd02ce272c0078a5303ce40ac514416781a204241108167085e1cf437690710d1e003c83e81fd08320c0c81581350e5e0bfc122840b04de079c368825715f1)) (q (ReplayFast.packedGroup 6 0x1f941fe87cb10a6217a162ccf51d02067c710421d867208746ab82d11b11087616782d31de1082e417815917c9077e09781291ae9072e1e785f08377075c498408381060042071c4bb01c5065621f8d7309a235d20c7c4b7058a0042071c0e30021029e053800e81771144008400f937e003c25289a2802302ec5a9818f085a02ec0088b4b0b922d440dd907d161606542be8591169e0f3417f88c5111a0c3c51e817704320a6c55b841b01da11920ddc0bb169a072c0dd8b0a839702ec0088b4b16a2173c0c7842d08661b5c12f8419087210d421d873315ca0c3c51e8119169e079c21b8ab6837702ec0c7842d06020d8c1879079169d004605d8b51113e173c0c7842d0fd2306c25f850b0afa00445a687d1161610cc12f820b07660fe439c91070cde1132008c4bf1836041c008851e832b02ec61c8b50829b408c0b840bb85ee07ec17b8215017615642ab82f7031e10b40ef8409105e1fd40ac83cd0b5217245b681cb16d202c41a88195158a103c2a18af308560af480c88b705d20874172833b06b61f543ed81bb0f0e0c3c227835f208e05322a1c557031e10b40ef882f0b922da43fa8b6d079a05642ac82f7084e19b444b8b6e86a30d4417b41df963202ee2a782f7042a02ec2ac855705ee063c21689ad16da2ef40ad87eb05b20f8457e8ac501622da440c90710dda18fc5e08b6f0de2157205dc24f031e10b42ab854302a60c3c17b907d0406077c4d6879b15fa1e145b4889701762dba2a1c2f70ac6150c37081348ac720642e591190db2446a2acc559149d15762f590e48ab3155c0c7842d0aba28b483e8a4b02b61fac5108c6d14922bf42ac455d8aae063c2168409105e05642e481cb149231b451080bd0ab3153c4a8455785ee08542ab878b0f2e077e17b8a4f20562bcc10181df1359155e0fd82f68a7f08a45bf444f85ee063c2168b6f0b12113c0c0853e8a9f080c17b453f83f6293a203cc7918fd0bde02c84071355045625f869d1cc6441c27d81150ac5063e17b818f03fa2d4217bc1ff05ee08045a942f785ee170a29dcf790d4a18842e184350b9e1a242fb883502be1ce42b08a928a5f14bc37f87131c9d14be72687071cad0d465a982031359077e07884271092077c0e6817f06a1147e44f85330d4a081220dc41b133514462718d4089ff06040bf8a80820713fc0814175933e05d44c144ff89fe38e423e8e3289ff121c2498e2c85733de459a886f057110b650089ff042a27c21a8d079061f2cac59b8215167108362c6899e840f07e413e418f80b226aa0a4c2bd031d03ee1a0842901f5003e103820d06a226fc216907d07ae26dc4b2858d0c9e03ac187800f0d3a166c0a4897e885b26fc4a3898b0d2226dc1808363132e41e42234351885a31bc4df42b9802e083215ac71906a106ee21281bb0ebe0ad415c44f985663bcc155443d887a22f459d41f7840607da275c6d3141507de00b824f16520f3400b81fd141e093c5948e630dda07dc52f86f9170216240c0816689cb173c00b44e389c606b40d18c9c89c734c40d38c9a89b718bc87743538c320892190c0c106a602f44f9430386420c0c4f1437787ae0dda26cc5cb20a10e5e15782b307520e5a267c6a90d72392a262c505018234fa261c68d02e21b2c8508e2a829b16443e3814d1b4107ce08d883b0239003e02c800e818302fc06082da801f003c5b380171346003e0bd82450986005c26281f32056003c02c89b1128e25cc0f3897e898b1e84261c0a704fa26fa253c67d0f25091613e824489470f4c61444739d0633dc0d38f8a86ff0dfc1a083dc8437086c1ee446f914643f2162c2c50aae21343d6446388ea11bc2ce444b830227da221cb9f232110fe7c18f8f09a635e221ec8bd02fe2942178c3dd06ed0b162ab82c5092a11f468642c59a0612247ce427b883a19e4178401d913e173c2c8851308860b142e0820504f600720b3c1670b4622320a5c589029510de3d9832a8867173c5e9443184460f2a20dc1f9080f005c5b843ff814e2b5c00b897285b7276c4eb821513b9074e20581d305b50fce6a28d79035e365a182c5ed06090f8e2e689b4871b109c07887cd10910df674e8f8d034238f20abc8a714a904060e1810102ae0ab21b2c9d117cd055e0048156863f302c3898c0482af02640ab818588020fd40248671030909f600b81f716cd08c67f28d9d09a63ef20e7c65921222f120d9c3f117410656205838c803b199c00e418d93de27ac10a89ec829f27ec05f8b5a820738bc71e84811c6d0296052813712b901be4508b6700de040c5b2859116c215f41ff89fb02b6171c0fc8a4720f22ccc0bf83c9118610cc0d98b89162a1bb43c0878307c6282439e87df0f1a0fe418f82d9151a02c4805410396ce040c1f9414b879a059a081c06f0bba06045b381030f3620ac0a787850f321e340ff89fb03ba152c2be818d16a640ac57784270296156446485a516c220bc58a81950596073c4728a8c839f1b841a083d3046204141be840510ed0656037857d031a2d4c5998197079206d424484831d1d053e2be855d02971bb4377819b1665040e43988a080df052c08181cf16ca06345b0836500dd052e8b68b668207073c5b28b6703f20604523406f8a420ffc4fd8b67039e2d940fc8a4702b609f40818b4100de2fac25f843116b5040e0e78b6703f2) (q (ReplayFast.packedGroup 6 0x1cb43b1823f0186263c138899c88cf1b343698983014e0bc2232c9c7017e28fa1e3c3c70e7d11861c2835f1f5d116e16082bf06f6087222bc337065e29aa1b9c37304e60cec13e8f291ea609b4772408588f60212229c47b0a11114623d845a889f11ec22b444d88f64232221c47b08cd10de23d90b2886711ec230401189520042216c4990021106e24d80108813125c00843ff8a0600421fcc58f00210fc6283801087db125400843e9892600421dcc453002101ee03d80108767127c008439d8b0a00421c9c48f00210e3624680108713122c0084387891200421c2c48700210dee242801086ef120c008435f890200421adc47f00210d2e23e8010868f1284008433b893a004219cc65100210c9e326801081f70f4407d431d864e0e320a7c14f05e10c5e1eb853e861f10341bb42d787e20b5a06cc13701b10c0602a84da85ff18f41f6417b82f6224a17bc3b3014d0bc603789a484bf15bc1c340a78866029a0b6c25f014d005600a816c85d304c410a81cc855718cc0aa427d89220042069c0d308e509ee2c5801081ab0564212817f04f6168c06a427b879a0ad444687030d9d098e39988b90e59096630f893c84830af4207842b0805020604080108467233c1ec42239b9e33ac0928f6083bf0ee40ef8764843f1e7440d41998bbe0f0a0b9c63b024f0f0c23c410f8c6e173c43885970cad03162e7887122f20312072ccb71976049c65540c5843e1a947bc81ff0b9e21c42be822308f6165425881990ca6043c34480c50bfe199c07285c0821f107c44785cf1ef219e444982c904d607fc100813103ea107c0878173164a09043d7826282e707fc2e78f790cf2224c0fa820102a6086422285fb084218b44a7410f8b9e3de433c80ab112607d410081ff021e173c3528f790656420433c80ab112607d420f820103fe05cc0ea823304320f642fd81970fce0dec1c9423389e61ce2087c2c90d4a3de420f810f05ce05ce59281730239043e1358233021e096435e8cf70e16347212ccce519ce333c282831684670aac3d783d8845701cc67b82831e85088e10f859d10f218dc4bd421f8d4a3de429986d50a6218e431b873883fb003400a809a83671af43538f4a82a3069c141839d1d1d034e0fe81b11709032640680c9034606b466240cf8c9218f40c740c99c7637e40d38cba808f034c25e80108063005c20e8031019e011c1158222808f011c0a8801704061c6c0188009083a03244608151077e005c067820304660ba40d981cb0886459a023c031019e087c09f8151077e005c0048099040613940c7871b0466011c0d9827b08da1a6210fc151077e00c400b8203043e1c6a0a8c15109ca1074399867f0e62040c0ccd0911a561ce20a8c017040608641ee4047802200240068047031e034c0b58ee7078615aa064c0cf0332404415e8c67158500de28080108063005c27285e102a2096409f8031019200dc00b81f903fe139420e8595095a165c3998731233a19e413e832b11261b140b8830e8207040c35c86b71e85040e7c686bd1e8d00c60a88259027e139420e810307961cc419d836100620ce2081c01709ca1784272841d0e6619e408183af04fb1a5c0a88259027e13f480187388207139420e801702a20964399867f002204fc57b8203019207fc2ce910d04fa05c41788171020509f6272859d083a09f439942f180ca13bc1a58024858b1adc35e8e1a82070c0c0814259827609640a88af709ca1074162818f1dce146c28e851705e211b4195873285e300442ce80d285cb005c27285e0858b0b9431c82c50e710b960a883cb058a0964272841d0cf614740af42c5827609640a88af709ca107427a84f3031e17041e586370a3a19ea111c2e907f211120e7c6390e71061e26a860e82a3139420e873305ca0b9c33c80170406139420e85e1027a04e40c381511096164483e83af039e085e31b87f0839f00440c786a3055e0f7c38d83890d7a1ae47c64151802e07e420e84e50e6217840a8867f002e080c20e82dd042e16740e78b7a842f0d0c2fc8347063a190c1784151802e07e420e84e50e62178433f832b0d861b140a882170b2a0cec2b3818e842f1b0c362815105ee005a0c3c4e5002e04e409e841d0e620b9c33f86790192088c0c382ff042e0b1217fc47705fe13f2162c679083a13943988301002e07e42f0867f0406046c164846305ba16740c7865908f609ac10c826387b217ec0cb87e7058a1af4760826319c50c0600b84e50bc21b7c449859d08c60c020c3c18708ea0cec0c743518a2e151a1a5c31d09fa43c41a5433b8a720d8219cc63709f9073e33f8679002e12ac0e7919d03de1b14187c15105ef08640cb42e58cf2005c0ff84e5083a0b9409e813905ee212c0b8889308da0c065e282ff8c6e063a17bc5e10e6214f42ce42e5802e07fc1f3817109ca09f633f8679083a1cc41d9877c84c70e14016917683fb344c0d48cc4830f00dc2a640a7802e029a0bdc4e50b9e029a0a6cf790299016602c800f002e2d9c0bd842f081a180402c800f002e10bc13e8a5f1546193c0fe824f141e2d24815907116022aac131868f0e7a0cb40c38f170dda2de432f8b8d07d20faa0c3c1e7099605ec17a90710e7a1bb41ff824f04c6061a169c46b0965061e02c800f049e1a3c196842705ea005c3278b49155605fc0c38c271e2e) (ReplayFast.packedGroup 6 0x36dc739819f1c2e182c30d829f1e26461c1e18dcb1ec606540848f6482d713bc3a388d6800b005c32a80bb0772132c15484890c3e186c30e860b04d601cc247816b080e00143d8904903da089416482c1069e13a40738bab0ba2215c1ec81730eaa064414f8db720b61d1c0e482fb15f505ae30d861d10dd001624780170caa02ec14f82a90912187c30d861d04d6101c002822f02d6416443e829a82d7172c2dc829f055213d40358743033202ec1358301092217cc0b5842d00f63f647718f2e82d701cc2658d17064a328c168816b15a1124679b8d1b10063fb2117c655002e123c14f8491045e05ca248c26b0caa1224154829f002e123c05d8407000a132c2f082a90912187c30d861d0caa12441e582c1023a25d2248cdb70552039c009885702d61d542f986751c82346c1a4c19f1d4506462f981619a3610b47ed40058c3e01cc05d83b90c3618742f681c7037e1744178808119ce345c1928d1b19ba328c30987a90efe00140ea8cba800b0d640b0800502863b8c6628d19069225aa0b9c06b0e863b9c2a981730ada0642203c2a90912187432a83d709220f2c10084cb0026101c42b8755137202042278cba8923132c30f861b0402039c1608751010225d2247c65509120aa4245861b0d6612320b5cc790b6220e433a816b1251122e67383771ea9005e30d861d091621bc00b448d9f8a0ddc68b448b890e01ba244c0590c361874437865500b20f8c1f880371366080c037448784060162242c48506960e1c68244859f3e0fb4687446988d218d466e83771e49120e521817f165d120627a818e88ff012c042447d96aa171c4f9437f86fe0f7a23dc47d08f60fb41f48cfa88fb3df467b841b1f1911ee67983471f0111de74e83ed1d250ce604183391a2911d61bb83ed1f8d11ce7ef83ed1a4511b61f4841b1a2d119e27589e8887f17e42f685f704c506560398adb007233fa0c3c43f030e06521e3c3c70e79115e0ad815d1389113e505815908672c8c0ad89e886e73f5c7e28a751d3d0c46023817906e50c060d88f511ebe0fb467441b5873a02040da42719f1a3df41af8f8483f317340cd8271136904362e681c1097e170407583bd0ac213d431f86c703f217340fa810d0226410c18085971fde26d400685eb01c10c0621d83110b6a14a40c742d78ac222a2122c0490d661ac4620414989ea1ffc14d41178b2a306a07fc337048a115c0a48301151a173c07f841d022e0b5c39a411781fe19fc08b41498602052422b43c387861d0a1ffc27b07fd0aee07382bd05750ffe05d8d0087df379c2048dda871735f46c684091b150d367d88fcb06ee3472180c337066a298a0d8c1b1076609f467241b199ce10b47a74109841e18bc18086630f621edc2eb899480ef01dc76483f9000301dc7648109069a000403b84b90002333c03b8ec903623b040d38e5b035a38041c58ed106e21b921c5c0770e2a3b221a6c0771d92000466781a71cb606b4700814703623b041a68ed30ae20eac61a434d80ee1c24764400187de01dc00084af12dd0006762800100ee3b2431886351da63ac489c855080033b140008ec300e63544269803507de01dc764834d100240842c6844e800301dc1f784b31d8a3b2401d813d0002396c489838b05423b043f78eb080033b141a688070f6e01dc76483ff034638043e7843311321d2c0004433827a07545e843ff80ee0fbc259826b07160a8476088551d610d361a6843307df01cc03b8ec904fa3b0a1a6c0770b123b2211bc6390d82298437e41cf901e15d203bca9100ee333c258834d1d8a3b0c1a5807280ef01cc1a68ec5070e073c02c859500ee18c431a8ed31d620a7c76081ab034a38044198e5a80ef0d34762838700b216540e786530caa09ac761802f00a222446d784371002201c81087b70ec2021408d812b1aa2177c1f784cb046e396c41b82f500ee1c3475843ef981e113430886150d4e3b347688ecf0cca037c279908086c3426c22941cf839e186c3588ecc839f42440e78658846f08dc1f7434d80e612ac1a6863b0956400c769836123423b443828ec087df067c700434d999e0fb476143318106347a192c4d309ae345a149c8a312a6156a12ec1eb186e1f7212bcc15208908fe2c488808477165423587f6841b027c1ff8ca2831309fc1e9895882eb290452b821514b1058e360816281b7003c06d82e9031226740ba82470f5e08ec4a74175801e036c174858108ce148420f841902ea25020c4c00f01b60ba40c4841f083210744a08983069a25b20c4c00f01b60ba428685810bfa1ebc21d898f0312253a06dc23f001e173c2909079131e036c4a081211ef2170c124894f0c4210e4106817f04ae26743d9825d0d821cdc195815f10f615842b78e7484bb1ecc83c889f0b9e1ce430482f721020f64198859506c20c9c01b8f8c84af003c7bc8621113e173c192873905ee0a4a06dc00f20f2263c11f85cf0a42036c12b86c1064a098c36e880884af036c636896d081641e44c783bd04ae253a06dc99d04ba0ef406d425d801e41e44c7823f0b9e148436083ef04c61ccc36e841d130609744b643ef8d821bd4007872b0656223c4b681e712ed08fe00785cf0e5a029c3528731130625041f7841d0e7a25b411f813120f20c944c7825d133908fe00785cf0e6210744b683ef0e7a1a944a080a71306))))) (q (q (q (ReplayFast.packedGroup 6 0x46b43228738815307fc0188199027e0104074801b038a02a44414199831e01ac00f8199093614d20a6c49b029914d62ce85351dcd1186230855707d20d2c7e745579f460e147dd45539e9e3d4c1c28f4c898f131c71e4551870a3a4a2a7ccc519820fa4663454d9eaa0d7c7a744619fc611847e44195832a1f8c03945479f963f941af8fb08a833cac1af8f248a3f3ea47e18f611e622edc6f3412780d6049a263ce3706be38ba0edc5c10a82147c26381da8067134c019453b87163f547af8de5116a3cba293c4a10f3d0e261c485268a5314c4294446f813e081c23743498276145a02dc05b0692016c29d8d010696342a29dc05b070e0fb47cd43898a760cec1c4453b8a760dec13e8f9c8a7714ec7d4454381ee43ca29fcf7d1f1a10247c5453b86b63f0a1c4c527071210247cc453989320714807453786de0f0c2dd881686df0f0c192836e8a57144c28f412f8a5604bc6c981291a3504be097812d195114ae6b88f67025633c224bc52b0a6e0dec24b45379efa0d6c7c245318a620dec13e8f4c8a633d541ad8f4e866707247b540c386662a1c06189ce8a573e1c7c5834b1efd14a67ab8f5f06963d42293c5271f4e3e6c1c28fb28a4f149c7e0835f1fa9149e1a583e91f990d66039834b1dd901661ac80588a4b409402c41b1836201620e7c1cf00b1097612e80588a472f5402c451f949a016211dc23b00b1095e12b8058822f045c02c41f983f20162086c10d00b106660cc805887c70f8c02c410f821e0162062c0c500b107ae0f580588a3b14ec02c451b9d5e016228bc7f700b10ba617480588a13203c02c44d989b20162283ce0700b1007600e805883b3076402c45038d2a0162280c5c300b1111622280588043008402c44fb913e0162279c7af00b113ae447805887cf0f9c02c44e990960162272cc3900b1136e435805889af45b402c44d58f8a0162268c52500b112f660d805889771abc02c42198432016210ac21500b112e63ee8058896f164402c44b38b2e0162254c59500b112862e5805883eb07d402c41fb83f6016224fc5df00b112762e880588937173c02c44998b9a016224bc27d1ef512562fb803108a9124e530866504b512465498738891f072c1ee8102891b04f4023448b8e46427403d44898c760f0a242c51d0c1104de02c85cd208604dc375441b890a106c68e83e91a4d106e20d83ed1fc912167de8d07068e3ec223ac059177e00ec82241ff83fe0162234ce29030e22ea22fc5e100b111767478e9506be3a72216ce331d26068c7d9441d8b063a4475585271bf5101e1f8803706010c6e3f9831a8803411402c4213842601621e1c65f000a195a1dcc1810b1239d21d9c6171bfd0e3e5c781b6871b1b840b14201840201621bbc3770246049470b43779b4e04bc6d1436186c210da1b9ce730d6e39da1acc41d1d5e1ccc19586c10a550d560e281c300490d3619283550cad0d261d9837b04fa33f2192c65f000a1982007c00f03f6255a180c00f133a08544d942fb9682445a175c00f042a25d2168c73b000a197a117c43b02d9080e0cf8d4a83ab26cc4a480c312e907260e4827d08123d820e4cf4f06763d4a0d8c5950bc106466b088ee82e701ac0c7416ba2ea11320b0c5372081054e242816a82a30a7482f410984ee013c457880280f700b41418084800b0014244861b00f604243598f8e8213187430d848900f61acc38b8fe880f71224002807b1e85034685080f101ad01ee30e84890e2e3d9a02ec1531a31005e4519084802301744a1400584d6195424482a9053e042430f8073000a065430d816b0c261e8c7fe908b091e33fc7928f99009e45341c184690a9622a4377834c800b01ec0088489055236dc002886319fd001603d845f002215f4244861b0caa17b40a8800501a20dca002c489053e01ec6db81510022187c154819500e6042430e86550c1609ac30982d10f561fec040800508ba14842ce8565002e149c1a440179c2a37e41c78e42800b005c002800e82a301ec008861f09120aa403981090c36187468b8d1b19760b441ac852702e61dba03dc61f09120aa40ca807302120a7c30d861d0caa182c135807b02c2054468b8d130c26148c3d587fb08ba05ce002805882a301ec21686b31fad01ee02d8fa71f5633fc792861305a21e8c7fe88031f5a13d46ed81bd0c6609ec7d887ff02a1016e02d8fa719fe0e347cc405b80b610b41bb8fc080b734241ad8d128023004403d861f091201cc13581090552065432a861b02d6184c3d18ffd053e123c6308cff1e4a3e64401845902a6376c279805a80f7187c244807304d6042415481950caa186c0b586130f46422c03d859c82d712347d5407b8a960a7c15484890caa01ec6848cdd00ba11a203dc54b0caa186c24482a902120a7c03d84690d663f120a9c4751f59004632a91870c3626d4008861f091201cc084861b0c3a0fd420088510092318439a82eb05a21d045cc800504062ae2008c61f091201cc084829f077e186c32a826b078605ac27d84c702a600443598faa82a73ccc34f8f348023117c2be81530c9605cc0088777036d05ce3598de91fce200c31787b1108241246c781ed0082075458b41098552122432a8f4f036231047af8ce7091636dc739819f1c2e461c0b58489055219540d88f5f18823d3c245826b0c3e01dc30e8f6719ce) (ReplayFast.packedGroup 6 0x3a720a3c0c10419030e0a38270813b030c04e84b30cbe121c09e853502a741f403741518d7e053635e8bda807300e42a9834b07d23d62061c4b3064e12cc25b8487040e053432f81ff02363d8405b80f5092a054474e8153027604f46f38d8d1f52030c01a8155065a05e40c0817d113a001a0bccabd006201ba0aaca890302284a0a9c65f090e007c19c8a8c82a312dc259846f14ea063a0a6c48700de12cc32f848720fa007c1ef871b028e01940354147828e0d2c1f48f88828f3e041c28f7a8287126c43840f98d7a3dc207acf630d723f7a05bc6b3016d033e0328747235902de3568f6081431acc7b0400380061acc25981ff02e2121c35883031c2d00b601686130f4a01ea04dc48707bd000e25980cf00061a347bb84870be5000e259800303fe05c2001c0a10006026c05b819f0d7a3a7a001c2070952065c21a84a9040e065c24f81ff090e028400184b301ea298439e86f304be0ec433580f90e360c0c71440f983de0ac207ac48706121cf2067c4bb096607fc0a680cf06063872067c1ff060602de35e8e3e814312cc04480930f9e121c0ff84e707be1c6c0b88468813733b435e8d1680a7014c0a94063832e01868c7819a80a71224029846d08e5014e02984891f6d014e68283471f55011e023838507d238b2023ce39069638ca01fc03f0a8e0fa41c28fa4807f3f447f2834b1f7900e62a68f60806700fc01c803300a604ec24484ce807f00e4244803f0066016c09d8de106b6376a01fc039007e0dec13e8039006604ec2448dd8807300cc023803900c209f419d813b1bbd018601c8047006604ec1f74039808e00cc01c813b1bc900e60238033027637b41f48ddc806700e401980610d7a0cca030c3c301da085a019c0ed0066085c1e18033806600e47af8053048603b47ea8279027a14ea02acb45206500e601c8053808e00fe244805a807300e4029806300c2026c1ad8055007e01ca04dce2f035e46847be4061891214c201fc2a7007e197487e8e3703463a5202ac03900c600cc17c835b00aa09b409e809b0c4e18ec12880611b05026e1e1806380a600e41c481c9019e01940d781a30a7e05e4039809b0812018c3ff8e9c813700cc7d486b5027a1ec4130838a80c700e41c4806500a6033c0d7853f02f201cc01982430622072417c805508123f94319813d04a20e2c030c7b120920672029c0390066046c01e805307120724032809b04d601843ff8147004a0284031840905563f92031c03d071201940a380250142026c135803302363ea4315815480c300e4029838900ca072401980611d1e3ea40d486b50a7e1ec409e817920920e2c75b807280c300f401c80530712019404d826b0066072417c811b08123a740d4853f027a05e41c58073014600d407a819c80a7122403180531d1e0d6c74a4053807a081c0ff907b07ce1c4201cc033023609f41bd8039007a014c24480631d1a01843b4814704d6009405085a703323e82031c1a92342125a029c039007a0cec13e827b0066015408d83890392319403282f9013609ac10381ff027a360405185a71f7246b427784d901f241ec0ba87711d261ed451a4039867609f4019824300720e240e48e33085a01940d787ff1f023ef409e83110c6621046c0403986f609f41e1863b0c6e14a43558fa0806700cc01c805304fa0cec1bd8f2909123c8a029cf2508120d6c79884891e5500e601c8053067609f403180b70c7a0f0a05bc3891c6610b432481af02a23e02031c063007a1d2423c8f81071231940d486a31d2607fc0ed40538072018c13d805307121a8c0ff8143019e00f43a4853f035202dc01e838903fa10240ed8e9c83fb00f474781db8ada41ec37384a103b5050e1c481af034614fc8a78e8f08123a72067ce2f081238f2029c29900c618f4150890308f2196c4b881fd118207dc01d803d0c3a10c41608545157500e60678046806708740198f2f0c9200e41e18046807319241e18fa7053201cc01c820f0c9201c4351811b00a61d2414e914f1c76026c1328e9b00760bd40a180070715014e0298e9b0ae21c3a029c0731ebe3f541428fa70c3200e4107811b00a604f4603838b210e028c3d187ab0b5a1dac8884033843a046c15f83e907da0d6422d8f3b06660a64780803909e23e541408033027a3652278c2991e02083c32480650e920a748a78e4501360994752803b05ea050c0038d9488b7122410e40338c320b3c0194359808e337c067c0cf07850afe10e8f270d460afc29b8046857f192435182bf1ea21aec7d942bf853207fc15083e708f2196c4b881fd14ca00ec1e584e711360afc5638e30843b0e2402d821d1e4e418431e82a108f2196c4b8848700760f2c273889b08b62ae210ec35900b60e241a58f2d20c218f415084790cb625c4243803b0796139c44d821d15710d6602d83891f4e3cbc830863d054211e41ac865b12e2121c01d87250796139c44d8ab8899f37746f1834b1bc911e60318c1686670ccc1f48f5081fb126c07e41998c6e0f0a035c3e70331007e250845f07ce07140c784a100d613c400f84790a66125439640a98062126c0c780a9027e01ac21f801f024d02a624d80a903fe121c0188139099e155e20c88d4899f126c0c7859d11aa0fd43a38303099e385c35b8e1a8a6b1c6c1ef847a838b00c40ff813f140a12dc0c7819988f2)) (q (ReplayFast.packedGroup 6 0x6740c7403f831e04dc01f4063840e018a01fc389090e07fc103815308c207ac0e486ff0e2e028401f918f0185054e1c4859d090e07fc103853d008e0564050819703ee054c4f183cd00c2030a0acc389010606840e480c302b2080c1e98076840728ac0c08b1083ef081c24381eb08c2065c46d80b682a7121c0a941eb87121674250818f0d9a07ac050871106a20cf20f5c389010615f40c7807503d62d5c24185c90e2e030c10583d3162107ae1c4857d031e01d40c0882d147e172438b80c304160f4c51541c98896271a0cec401039235820cac5fb07b2030a0a6cd831b0e0fa46bd41299b1a0d7c6be40f3826213540e640d99cd6067c70a40d58a3e0b3c6c64095810600cc04f4077905a120a038c013040900ee1f1803b220e09ac76d86eb0932410c44c818e807712f4135805308c600ec25f84010f9e097435f8077029900ee13580d900761db40388ed91cc501de25e8dbb0c360f8a01dc26b00760364324849907c6186c6dc845e807709ac14c80d900e2126403b90430076025424c80d900e2410c01d8bc7091901de06a828f00ee0a1c1448cea81ab0354668807705223b7206cc6eb01e6441a06ac0d519f60a1467140d5850631a2068cb15164e06040ee80a50942117c2598271064e0fc40408e9d03523452052c20102e205e43468487131a02945f98e410a0a1ac435386b700fa394472a8e4d0a0e1a5c5a281950bd502960bc89e9090e263459185c7014a0cbc0fd8a3101a2109c0f18b2720e2206483c868f0dda0fac58440a5a0562b72010c02107aa0de419b832d0da60292010c2010042119a052d0a103ee2bea010c6d3004207ec52c402181aa0d72009c487040207ec00980e718f202945f180210cd211542cc80d910861e9c08082bd081e09041cd829511c503661fe8480802707ec100848707c641c4009805f01b2433c34d8128802741c427a818f0c6e004c1e1405b896a016a0cac6c7103104a621581fb090e103c06e907f0bd629e415640138026126425e84bf095607ac89784f70ce2186c31b8049099a2062009c1fb0402121c073801318f22f8c2078573004241fc33487a70c360ff42cc86850482210c7fb829507364692091cd690d721aa46c681991b2101f65ad820316b601f40918201023604a4838842f081e110415490910e9a0f2a091c123023601f45ad8129081e2064217844103f62954153819d05d206540c083ab057d06760fd840f085e110425483e720f2142411183d7117605c4162819c844712a45c38be0832b07ec136843d057d04a6345811b054e2b3407383350561048e138807d16b6046c04f83f11032080421788110246103c4d4844105460f5c17688a907ce22ec0b8819c824709c41f8868b159a0cd47b086ad1ec501f603e82e70602101c0408ce702520c1203ecb5b040601f4091812919ce1a9c3588cef07fa33b2094c6bd0d661aa468b83fd1a31048e03e811b16b6080483883fd04461af435981290246363c0ca8de884472d6c03f807d153241c41fe842f0402046c50381fb14aa088c07382b183aa1042111cb5b081e26a41588440832b004c07381fb0cd2433a03ecb5b17620c1403e82e30502065435b8481044506561408f610d5a3d8c3458f0906260b247b3860b0c4606547a787ab0ff61132171c3050402046c35e86b30d521ae40948fdf1fc2208c6c6868b03f60b8c2178be3031e0c5418d430598121af435c8d148407121c180401980320324096820281cb0ddc07242e7890e2d6a0e5c3d703950b2e5ad83d7112a05c445d852e85831284029845e857f0dcc35e86b91d390ac61eb8b3f01aa2c7a155c2ab0d661ae475642ab9cf21ab473b42a784022d6a150c62102c50a661f18c3708010a0614086a70d6e3dca140cf610d423d920c2c8a915261a1434384010a0e0b9c0c2427d8c421b0416586fc84f70cdc13cc505017e2fb457e4271864a066439c41e583fe0792136c1fb032d07560ea826d018202f4503426d83aa030456642658a3214542ce4261896e149a12fc031223e18dc1e184e50a4a000a027c633009e22bc1294251a0b206c2121c15b139908d61e48b2d14662f04597421d9a861c4c6a3421787922ac2106c8871281080e2718511040632920fec52b0066368447480e283df030c38b846080cb0f1403285f683b73b1c39c405587c61004281813900a9055609b815480cb01948d684752065072602f86ea82ab358420040f9840e04c2050c45d0392028474640f5834a055474c83471d2902de05b86b70d6203e205bc0b701e9072e100817083930fa41a58e988353228c243908482f305e4219419d9c7a1ae470b4179869e057422740a18aa2117204ed0190ce210ac43082f2808f011c26340838b3a014e25b809d035212cc04f819d02f207ec25080a10106014a0d7c1af0a9d020e0c7808312d6072c22a4083839a07240408083035d07260e6854f030207244ab41cb8d4625ac3df84bf20860c1442183568393020419383f11a290286259809d033a19c41f18407064e02820d7c32708ed06a63488178833b12cc32f41798966197c259809d013e12dc0c7853502f211ec0e5843502fb0d0435183b5177105e61ee84b3013a027c29a818f096e40ac21a8a6103360b2c349838d029208140df885902d2105c1bf83c7046a0e92041c0830302252a0aac3870726) (q (ReplayFast.packedGroup 6 0x378402580291c6e00d474a81a5034e3e147e084b313220d3c1b8836d1f9201cc56d8283076601ea01ac0291c6e001c011801f0426449a014c0230272378410380071a123d5400f811b035a06ac0cf802b1f823e1474a84a9231e065c1d38fcb1e5618cc13b81bd215611fa011c207000e34247aa801f0236360c01480230952019c7c2818f006a38dc0cf8e952292463c0cb8f2b1f960e0c13b804e806b001c0c78f990046019c7c2801f096612a46848d83005207fc1038f5502362d046ac90d500e63a54141861914da01340a2403382e2075c1b883d30a362a32011c00700b5007e00381ff00f21224019849f00f2007c2af85650e7a0fec0ed401f8066019c23d801f093e121c03c80570d46008c27a91ad0d2604fc502822d04b608ca011c03300f21a8c033847b0e72298445f86450466049c01a401f803e00cc24f807900ae008c3518055055e140c1f190430fda00da011c03300f2157c065401f806601e42448023003e02a2011c0890ce20124019849f00f219f4283904304ca04e43128022811300cc03c8489093e121c1038bfb07ea02242ce85930151022603c8489142a007a03cc27100f1021e003813e80f3001c0c740578cbe015a035cb93172e0fa45cd40578066020c243800700ce234c23d403981b2337201bc139006b00cc39c8007027e07fc81984fd140a01e2011d03309fa122401981c50151001e00380010046015c05b86710092019c08182a3053a021c0ff806b050200d401c9003019e126c24c82cb016a00dc84b406b816e19c402486b90d7a01cc0008007027a04ec24f80f501a900d600083e70069015e043808d00ce167c0cc81b31e861aa47c8403580d600fa011c001012a197c2439079091d000609e8487000e12c402b813b0046023c0498067023602dc35b81030d723d3c6b48dcb07be183401a80a3069e11343fc87fd0ece1d3c06382c91fe20004327822480af008c35c8067000e232c02b84cb0112026401184b10126125404d84870276127c0b4868b151a0c3410d82e10d6e09ca0b4c093013600c42ab4057800e12c405b4023800e12c405b80230996125402b8f610d523f84332817d0126046c24383df02f60bc2011c093011e001c25880b700ae3d8409e8d8d02d23ea401a817d004611343fc813b0ece43ec0ce416985920b3c0b44057800e12c409e84ad02361af46b68f531eb206ec01a80570276373a02bc05708a6178c0b5419d9bce1af46e7417d800e12c4057c0670205001e0338033069212bc00381028047186430a807320ca3f8a003c03301260224047813d0276136c1a480af033a12bc0ff811b08be12f4274849b00fa06ec01181c90d7a3ea47ea8de71e623a7401a821105f2068c0038e3d028205ba011c13d00660d24257819d097a117c24d807d03760b4c0498089011e04ec26d80af040e05f40cb833f04620e8c01181c98d7a3632011c1bb0d7a06ec6f38f3104de18cc420802304e506ee7b08d6d09a63d4a0cec6b7033902be284914f0eda13a426880af0376099a0d0c4e902e1067635c871d1ebd05f62b8918c82e718d43188f3882c3058412941699fe201ca0b0c183088505661a98072828b1e94042405780ae0d82070c041145e038209bc05f02e5043e0a281e0820f34540c787070aca106a07ad003019e1ce2065c4010a0e0b1c0e180ca80cf1c7c38580f920f2019c24385fb079201bc24d84e502da00c40d88439042e09c456f8329007215947ba406781f20f9c07c90790e421c7c1e783c9079a043c10a810705ea080440c83bf00ce12a42b285690ac209c407a81fb026e141c3758549173504de203818f05f60df2033d07903f6142425e813700ce08ea09bc271080e3f52083cb09020e2a12087c3c901f241e438f85fb04922ccc24d816d045e10e45198adf01e206c413883f10102379c2a48d14820f06e45714105856e02f40e940f981f204142438819042a41c402381cd079e0f241e6868f16122664542831703722ad457181fb063a28ea082c0f90bf604140b6842120fa08bc3858234820b0f2459940f9a056041407c819d086a1c5c0d0821909e614042028205079a2c444f18aa915b206a40f38b0f020e2c32082c0f9033a10d40b68a6103361bdc379870b077e0f3c546810f020a01bc1024105868206fc20b816910b209fc08284a306d20e92087ca4716ca2d84456813681f306740cd86f30e2e0efc087822f068207d41e78a8d02b203e40e089fb16c20b340d48825080a28243ca839f100a0b640b08507029d05660cd843502b213a40be803e82b312840ac8324821f0f340ce81a1040e04c42798405086a1404530819b0e2e278c27281a9161e12cc0a4810f007d06a641f82cc83430f3458a419d83f6121c10a83cd049e054a0acc4b308bd054e51880d1131904de5e08a46802f005c01f83251031005e0198017013e00fc00282a9069a00cc098839d032e04dc74b8e9106963a6a09bc03306d504a633282a0808f1b0488c403f831e00fc0948017014204dc0a98047026206045238a61086a111441a8204808f054c09483890b3a020c0c781a907aa028406181a1008e14f40f74153807e04a40c787c901420dac17481810306085451d4129807e0e242ce84a1026e07ec0c781f51022101c094815306020534106415386420536077814e825304a40a64137807e) (ReplayFast.packedGroup 6 0x3e4261409585a202ba047c08f000208540fd8095022e12f4259844712ae266408c89b8812b00040fd881920e218fc24c832704e212fc25e8693012a111c45481970fc230142664095800215f40fd88190dda080410a84b700ce255c4cc89b912921094049c17f00a9023e000808f088e263c049894f0232231c4cf898320fa0bc2049c0010876263c047844703060f242c486ef05e205b4090898302ce2502047c001097a12dc4cf80db05e102360008201097e126436d82ad02023c2c82180dd068a00da044c1e900c5021e10f8ce8810b09a4200407b895a03d203cc49b04c5008e0e1802280e712dc0fe406f837e0312036c4a905a501a6259822080c712a45f040618936180a02dc49b01dd015e25b8da080ab056c1ca405180020c841068300804300841a781790d1a05c4369807d0a0a3902010c34f02f21a340b88b7514160f342e48051153a008415a8e2b07aa2d0a010c34f02f22dd40b8824b069e0cd4197802115a21e9c57d405180fe09ea027c3bb007d01361b880a680970004073868b0096013410a8b55064212cc040804e809b012c34582150a421a2c338847d064227cc55c884700a2056c0828ae680970004345867101ce0304282804b0a42013416d83351ad1014600080e7087213ac879816d0e56447c0b883030439012e345804b096608544fa8abb03ce40ac574404b8002030434580e70102012c02782151575013e0009173080e17dc25b8ca3078a00fa026c2d90f1e20843c888150b9213742d7857d02b614b436680a702e20742025c0010182132c07385050ce60cd46c79173064e35b2022cd950e263662021c40d021500de2549107031e18dc1e1818e806b3e4c3838f8c806700040cb84470fc20afa018c001189e0cf2017c001070100b60008efa805712a4553401f9bf237d40968d308023000460f400d80020812003c09101160092001c0010a2612dc04083f9064e09841b78d1e8003121c00f806f093606c40008207003e126c01884e5096610fc0018197000e14940bd86650921001e0038001090e07fc0b883d90bf61f9c081825f0365000e003801f09ca12cc27d8031093600040ff8a61086a097c0b68003031e13d404384ef0022006c00680e88003046c243800105e100a625984bc8003007c08b8000804f17740c0858902b6171c0f183e103522e24382811080030b941f186770cfa121c103825b032e01dc243801f00ce0afc25580010d4e1af47378e7b07b218dc0bd4023893212143f4401185be1702000c0070001002643a80108003016c0048001000e3314033802319ee007c25984a903fe121c01383d3005232ec01a803300961afa014c20703fe121c0148b5d02b627da014c18102ea056c4e3402782e20c0c65d4023998a007c2548207090e01da000c01f0012008c000806719ed008e00f84a900c5002603a805b040e00a40138009004600dc243802d07ba0e0c0228e8f1cd600ac0178042808b01841ee404380a2007c08d8042805b007c028811b04d60a940398adb010a1d6c845802d231e05cc21b402d803e046c042875d209239cc7478e6b005a122c0f681091d3e132c164911f1d4100de243802700520a7c026402b9ce609dc735402980ea063a013c00900ea008c0c7805b004e019c7414027803e12cc254820703fe228c0cb907b0706019c0138051003e046c62a8e231efa00ac042875d0eb640847fe914d1e3e01b44aa8073005218640ae8450804f01d413a802700da31544aa822a804f0a340d58e168013009c00f817700ea002406984b30fce06940ff8171069e2d042438c55004601440c78f7d005209641db803104ea2a32014c02f1e8601d400f811b00e608ac03d86191bfd009e00f817700ea002406984b30fce06940ff8171069e008c028811b04d6063c7be802f010a1d743ad9049006e3c7c17f81588013008c0288009004e05dc03a801f02360c1c43284b303fe121c01a817102de01cc56d834f06e205047b386170dfe3da47a780290eba0214135911d0d7d00a6107801f204241242c38723044e132c16480b9116235a2013c00902ee008c0288075003e046c0138029060e21942598041027e081c0ff848703ae05c41b88f670a36291c0bf86ff1ed2013c78986bf008722bc8a64029808a2192004c17700ea00a4135828304ee01cc02a8009008a07c40218099031e121c1ee83df06ce00e41858b0680ab007c02a84b300520a0c0398277052209ac0bb819f03fe121c1ee803500ea0d9401c8e3d12aa1c044be8069010e0e84145405580520a0c039817700ea015a014c17700ea00a456d802f0056015402bc0e31ab2032202ac01f096607fc717803586da05c2014c01f0046014408d80850eb6422c02a8075034e00dc0148fdd01c63cbc1d4829f090e0f72014c01f0046014408d80850eb600dc0cf908b00aa1d748248075096600d409f81ff090e015c014817080af38540278e4280ab15543188442809f01a488e825507520a7c2a18396806f422c7fe863502c100d60cf802300a2007c08d80850eb63ff401a84870272369c22c8e15006e01cc14b804d87ba012e88e819a806f007c0118051023602143ae904900ea063c717829f0c3213b41ef4035803e12cc028811b010a1d74824899100530d3c1b8836d00e6089430c86171f5d008e00f811b1eaa001c68480230272)))) (q (q (ReplayFast.packedGroup 6 0x9c01689fb0042029402c84a90102040402f83d7013e041a02fc4a90202019c01a85650185016601080a50102040432f83c3027e06e422a8126805b08540048134801f0024013802d09d2117c24d800f0b1a282a007c009026a00b4274845f093612f401080a50a12019c01381dd00b2003c02f83d707a2034c06c80630196060408783b90146352a02fc4bd08be126c03e806701323e2a02cc06700fe27541eb8f8b011e014c6eb80711aed003e007807101d100b626b808107f212f40808009026a019c22f8f8b1a26126c04f802107ae0292004c1dd001200b404d84b700b201d40f2857d037e1274033810f01da04fc03d807280b3026c25b81e503ba0404040818102623312004c2010136017c2ce854b00b206fc24e81dd006e40ac5b0807d020209c405d809d013e01ec05f826b00ce3df46ed8fa91f320a7405380090a81027605d808119fd017e0ee802d840200b202cc09b037e07742528037005a3de40a0859c802f020420f849d07fe046c071805f00b2005a01bc0370979026e24e81b103ca0604100845f0afa13a404e80a116c2026c08c8b328143127422f81bf083e3de428d80cd00de0afa04ec49d0402117c2be81b103ca13a40ee81970732026e8158b6103362bbc28686ed014e41ba032d02b015d00ae04081b6804f00ac0e381dd004e0194006408d8dd640cc8d680c50801019604d81c703ba206425e8065011a1594375406584e2077407c83e3013a06040508065035d02360468108813b0414200409b826e02041fc8101038e024c10a868b04e2019c03e85c90136082c04e8915064e366a04ec0671aea0f5c0904095838e0032013c02b03ba071c0a28137004e12640e381dd2056206483880af09d21bb434980cb07c61a1c16185dd0302410c454814b01c22444097402780fa40ac013405d8132304a015c095028e017409b807d028e00ac013c027015e032a013c5dd004e13a40648afa805717240a381c703ba10ac01580cb0302162412680d1013a0bcc1e883d70026042a015c0d508560af4207846b01b600ac18c83ad0805036e15e840f01b6004c89782ef0d0902be254846b0a2e41e405781ce80bb02540408101028e01740e38117020201f404d812280bb339c18286a90912066402e4147838e07740a2c2150019037606e8400826f071c09ac1dd001902560e3803b83ba12f4006881920e218fc09b803b0de6025201dc693103218fc01d8133028a424409a41458d020f8a09ac693103204d40b1826d09fe0c7a09bd0710d26206431f84bd13520914099c4bf0932141c16b84cc821b08a418740ad865618245e281370159033624d84bf210204cc2534097877a070425e810d0a0e0a6c36390a880930124035c4890332441a024c6710092100425f849909524434785806b026e063c06e809680d712fc24c84a908020334081818f1e16020403540cd880212fc24c86db037e033409b910c828312a424e8141040206fc83c851d0f6619e40bd80ab032a0f940ed4141878601bc22a413f8912066427e412783f6004c05f84e719461c9c03e4059893a12f43528f790892190431081270d1201642bc863f07b504f64d482c08277365c3568d948263065c21a82d103361ffc01f40898a12022411d41138c121ce2042c0850dd6044c0aa40f396c22d6c0ad8130810f13242e0400f810e003a010c021001d012e025800e803f007c00740038006003a000c00101e504e60008250826309e400740d181a2003a070c00101c104be000815280e30004038412d80020bea00cc019001d04ae0008184824f0004842412580020982090c00f0002051a08fc12f001d0476232800e823700040c841178002204208ac1b5001d044611f800e8217000415d41098002095a082c001052503fe07f800e820700041a240e581ca003a080c3f1001d0206040800e81f3000417440f583e6003a078c4c5001d03be0ef800e81d3082400740e78472003a071c0011025036e000866881b300045c340d590a2003a069c0010e99033e0008130819700040e640c985aa003a063c0010ce9031600089528183000462740bf8002152205ec00112b902e608e800e816f2bf400740b58002439a056c001015902be000883a812f000404b409f8002027a054c0bd001d029e078800e8147047c007409b817e003a04cc505001d024e00080e680ff01fc007408f824a003a029c12b001d00ce19a800e80230cdc007c0010022206401986f9088e162410082152056023c4d4894912ce193c02989b9004e003a029c00109d2014c138809f0661023e0008011040208541758001011e039c3458b99130207541948d6e8067004404984e904e207ec26b84b70065024e008902b00020854100899910321bb40fd8001079225244dc898112ae163421180928023000417880db133e13a483e902b12ee0fe426f8011088e000406d899f20fa260c0478301013225042e488c503ce253c02d896c8133000406d899f20fa260c0908501129e10d4463898e802300740fa87b30002144c2508011040a170420f8f790cce0eba00ec001003901ce039803e812b17ac1f140378002167425f84990a0e3c2c88681150a9200da047c08f012a07e417840958002085401d8967000241e41008819042a10a41ea89a9097a02542598099081a0d040dc83c1047a038425c40998002) (ReplayFast.packedGroup 6 0x3c00384e90036001402088ab130e141a002c00f000e006c001800509d2002c127840d1032446445480470d9224fa005cb4100060764838800b00460374012401b800607ec0078007000a13a45a090d5018e0bcc07d8215103241c4454831300ce061c03e4005801e001c274801d06ea000c0fd800f1682435401080e1000a085400d4005803a0dd45a0802101c2000c10a80048043000c0dc800105fa26a40c5400580020014159401d800607ec007800709aa0c5c2748b4101c2435400d80e10801001600284b909ce1304343401b8012000407381570d16353465381a51af1001e00382710006020c1eb801a801f00040328081001e197c014400f801e0dc40328375000e12dc000801d0dba13e200ec4e10786006a007c065001e09c400dc00100ce11ea007c00309aa019400384b71682020400083d706da197c1938d250012197c040800100061c4c37f8d271db207ec006c1511439001e04083f90002000c0338cf907ae0dc432f80211a41000600182010036001c0078001004e024483d88ab00c5001e00780010952009c00d8003000e00ac206804307ae3082000c009001a009c0ba800f0036022c04883550006001c26a800104020074016840d00860f5c1c883f7078d00760018201004e00746188170803b009c00d81cb0005006e16080031032002400681750006001c26a8201003a000400d802d81ae0024001800709aa003403a8067009e273200dc009003600740068031005a00bc0608fef000e000400184d5122204ac51d8183055500b600480070002000c006817509aa00ac4888a3b03061072015c0090006080400681750b1a001c26a80d708ae392200ec065001d006e0608003007a08040b74007803a003c003802b1a5601b2003c0090066003c00e84a900561b04006800307ae00d401b86e10402001c00d8165068601a405e810d0d1600b2003c5130942022c0488355000e00ec04380de807711c437d819300ad00de0158035001e0074611806c806b003c291801c806700740158003002e12840d8800e803b003c274801c805b039c0ab83f2803b000c01580470852007400bc2dd002d00ae40c8002804f13a4007401d881a0f4422040178d1a40fc20980fc801f000c00b8125001e206200bc0030402000c10a80670012003400b812d139a00240068175013e0fe403a800302b61794013840b0f060294513878d07ae0b64058881c802f0024096800d02ea0fe41a783cd02ba1b4c3468e491c5602d41938e4c801b07ec001c00303ea003427480030876003404082d1002e0074014c3270202345200ec43b05a2222403991ad0776216a00bc00d005200744fd4003801a13a400480170052271c006907d14560f341938003083e13cc13883d900ee065c74340178012291a006c009001a291c006802903ea27ea006c009005a00ac006849b1ef21a9431086d703ea05d451f803302720bdc08987b3002e15840af4033801a00ac016841909d613cc11786a50dae3de431082f702262a4c13e82370f721914056803e805700ac006c033001a002420f8033005a28fc5158099079a1a9427982dd207e0f6405584e500de00d2019c1f5005a016c049817100520c0c07889f28017002c4558538805b00b40df8f790d4a07d406680368053071c00681c70076012402880590052033c2c4805b01d60ef4049805500c2101402282b90d9a06a401984b3027500ce02d8055038e024c0198410808b071c04983bd01d604a40258044805300a4016405980a200ec0e384fb02861394259800d00b603ac1de863f00b2124c3328133223d016615c86c100f1014608083270102017c0048327020200ec0e3805100b231b40818d8d0152021450f4059807601ac028c49b038e045c1388009064e04046c680510239012601d849b038e012402c8101064e025403d811700ba01446c6407b80b201c604083270202017e1388d1480bb016404a819901d501460a6805080b3148c01d4055838e0142024c03b0a460122019c03315750126001804900d602041fc832702023d840048067007600cc50f8abb048e10142f2404998da00ee0048049148e00ec254808880770024523805500b200ec54680ff012e01fc07940598012033c02a8b61148e071c16688250f2a0b6404b814e80ab13a4024403b80121b3452383bd0dda019c06785890876070401d8b610be6105411483c703120af45998aef0306108c02a404f8b12056c1c782cc80930024523843b05a203ac1de8049029200fa024c0090076291c1de80eb0c7e019c00186f116c2056c01387830f1a02dc16c807d016217ac273403b801200ec52380eb077a10ec024802905a205240394049958202a40e380930d16017403e403b80122824560803b00ce291c5b0807d0a1e079c0bb85bd15dd00ee0e3802d812e0032015c22f0019009e1fc802a80431c4c68f400f84e2013a004c1dd0012003c01680490196060402c80210076100408280710dd612ac15f4021805a0024013802100be2752010c009004e00b44fd805909d2012401080a50196060408887810f2e20f4127818c80bf0024013802d13f601642748021188e029202cc02d001e012406581810012009c4fd857d00ce020c0408115021e1e0407680a70f2e20f40c683d506462782024c00f0952016402483e280b3003c25b84a90012)) (q (ReplayFast.packedGroup 4 0x28ec0c18243003d001e004800303f605d40008011002e02e400c800b000a219400384a901f2085440c90711476011c07b8183023e00e466282770029001e00181fb000a0004040800f000e32ea00bc017003300440058001205603d200bc011000a000400c40118012000c0fd801102ea128422f8009000607ec0088175000212cc03840158012000c00581fb103244643648047042a001406b80431439004e66387131991001e1eb80068023004c004800303f60014100800101ca056c00840138026000a008c2151399002e008800b027a000a008c00b0942000c10081fb08be0f9c25980110802004c04640118012020400182010002024c08080e71945003e00080810cbe0c9c68a400d80ce03ba005c00303f6000c127800900ce05d42c680050006001c00583d5001a171c007808100fe284436983630166223450c850b02ee12a42bb80171c91003e0028001196e1af465d400d8012000c00282010002270403f8011196d002e0048175000e001400080031972388c029808f1a72004c6d240078012000c1008456800b001400380150006002c838800d04e246b401f400d800a001c0d0400b800a001c1f38170800f0804001400580060804007800709d2003c002804d06da000c1e883d7168207ec40c8b8d1db20024000800c800b) (q (ReplayFast.packedGroup 1 0xf9c25980f90102085440c82711476011c0c18012800b002400b800303f605d4003800509520402002c0090022006400181fb0016001410080f9042a) (ReplayFast.packedGroup 0 0x2000c008800c8007002400c8017000607ec0058001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32869 : (runProg 6 (evenMask 217) (s32869,get4 s32869 0) p32869).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 53] [60] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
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
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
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
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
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
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h56 h60 h64 h76 h80 h88 h98 h103 h104 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u103 Z2422 103) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u48 := (R u64 (R u60 (R u56 Z3281 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have good : Claims4 f s32869 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 Z819 80),(R Z5155 u62 62),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1496 93),Z6266,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2516 113),(R Z7203 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u12 Z159 12),(R Z4147 u32 32),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1000,Z5357,Z1000,Z1000⟩,⟨Z1821,(R Z6614 u104 104),Z1821,Z1821⟩,⟨Z2779,Z7344,Z2779,Z2779⟩⟩,⟨⟨Z332,(R (R Z4535 u32 32) u48 48),Z332,Z332⟩,⟨Z1160,(R (R Z5579 u48 48) u62 62),Z1160,Z1160⟩,⟨(R u56 Z2042 56),(R Z6841 u98 98),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u60 Z3054 60),Z7546,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4824 u62 62),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1359,(R (R Z5855 u48 48) u62 62),Z1359,Z1359⟩,⟨(R u60 Z2245 60),(R Z6995 u98 98),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3432,(R Z7691 u98 98),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z5212,Z900,Z900⟩,⟨Z1553,Z6382,Z1553,Z1553⟩,⟨(R u113 Z2553 113),Z7239,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z194,(R Z4211 u32 32),Z194,Z194⟩,⟨Z1025,(R Z5406 u62 62),Z1025,Z1025⟩,⟨Z1837,Z6720,Z1837,Z1837⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7373 u104 104),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z357,(R Z4615 u62 62),Z357,Z357⟩,⟨(R Z1199 u88 88),(R Z5633 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z6866,Z2136,Z2136⟩,⟨(R u64 (R u60 Z3071 60) 64),Z7582,(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4853 u32 32),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1391,Z6018,Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u124 124),Z7039,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3467,(R Z7737 u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z934,(R Z5261 u32 32),Z934,Z934⟩,⟨(R (R Z1654 u88 88) u128 128),(R (R Z6462 u88 88) u104 104),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u113 Z2613 113),(R Z7269 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z263,Z4336,Z263,Z263⟩,⟨(R u93 Z1077 93),(R (R Z5462 u32 32) u62 62),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z6769 u98 98),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2921 113),(R Z7501 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z406,(R Z4757 u32 32),Z406,Z406⟩,⟨(R u93 Z1281 93),(R Z5688 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2184 u98 98),Z6910,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R Z7634 u88 88),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5057,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1415,Z6086,Z1415,Z1415⟩,⟨(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z7095 u88 88),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R (R u109 Z2328 109) u111 111) u125 125)⟩,⟨Z3531,(R Z7769 u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3996,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z983,Z5313,Z983,Z983⟩,⟨(R Z1786 u39 39),(R (R Z6538 u98 98) u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7311,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z294,(R Z4471 u32 32),Z294,Z294⟩,⟨Z1128,(R Z5527 u48 48),Z1128,Z1128⟩,⟨Z1960,Z6812,Z1960,Z1960⟩,⟨Z2992,(R (R Z7523 u98 98) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z484,Z4792,Z484,Z484⟩,⟨Z1336,(R (R Z5736 u32 32) u62 62),Z1336,Z1336⟩,⟨Z2218,Z6957,Z2218,Z2218⟩,⟨Z3359,(R (R Z7661 u88 88) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R Z746 u16 16),(R Z5113 u62 62),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1468 29),Z6190,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z7137 u104 104),(R (R (R Z2482 u104 104) u111 111) u128 128),(R (R (R Z2482 u104 104) u111 111) u128 128)⟩,⟨Z3574,(R Z7804 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 (R Z826 u76 76) 80),(R Z5173 u48 48),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1506 29),Z6278,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2521 113),Z7209,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z174,Z4156,Z174,Z174⟩,⟨Z1004,(R Z5367 u32 32),Z1004,Z1004⟩,⟨Z1825,Z6654,Z1825,Z1825⟩,⟨(R Z2783 u120 120),Z7350,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u103 Z336 103),Z4553,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1172,(R Z5596 u62 62),Z1172,Z1172⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z6848 u104 104),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,⟨(R u64 (R u60 Z3058 60) 64),Z7554,(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨Z531,Z4831,Z531,Z531⟩,⟨Z1370,Z5966,Z1370,Z1370⟩,⟨(R u60 (R u12 Z2252 12) 60),Z7004,(R u60 (R u12 Z2252 12) 60),(R u60 (R u12 Z2252 12) 60)⟩,⟨Z3439,Z7699,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z920,(R Z5230 u48 48),Z920,Z920⟩,⟨(R u93 Z1580 93),(R Z6403 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2578 49),Z7243,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4258,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1035,(R Z5432 u32 32),Z1035,Z1035⟩,⟨Z1843,Z6728,Z1843,Z1843⟩,⟨(R u64 (R u56 Z2849 56) 64),Z7379,(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨Z365,(R Z4656 u48 48),Z365,Z365⟩,⟨(R u56 Z1205 56),(R (R Z5645 u48 48) u62 62),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2157,Z6876,Z2157,Z2157⟩,⟨Z3201,(R Z7591 u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u12 Z575 12),Z4862,(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1395,Z6035,Z1395,Z1395⟩,⟨(R u45 Z2300 45),Z7054,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3493,(R (R Z7742 u98 98) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3854,Z88,Z88⟩,⟨Z943,Z5268,Z943,Z943⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6475 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2617 113),Z7275,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,(R Z4378 u32 32),Z276,Z276⟩,⟨Z1095,Z5475,Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z6776,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2934 113),(R Z7505 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4766 u62 62),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1293 93),(R (R Z5700 u48 48) u62 62),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2188 u98 98),Z6918,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z3321,(R Z7638 u88 88),Z3321,Z3321⟩⟩,⟨⟨Z688,Z5064,Z688,Z688⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z6122 u88 88),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u45 Z2338 45),(R Z7109 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3539,(R Z7773 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z988,Z5328,Z988,Z988⟩,⟨(R Z1791 u39 39),(R Z6554 u98 98),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2714 113),Z7323,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z298,(R Z4496 u48 48),Z298,Z298⟩,⟨(R Z1142 u88 88),(R Z5535 u32 32),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1974 u104 104),(R Z6822 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2996 u124 124),(R Z7529 u98 98),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z504,Z4799,Z504,Z504⟩,⟨Z1345,(R Z5759 u62 62),Z1345,Z1345⟩,⟨Z2225,(R (R Z6974 u88 88) u104 104),Z2225,Z2225⟩,⟨Z3378,(R (R Z7665 u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u80 Z755 80),(R Z5125 u62 62),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1476 29),Z6206,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2498 49),(R Z7147 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3589,(R Z7809 u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5195,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z6358,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2528 49),(R Z7215 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z183,(R Z4170 u48 48),Z183,Z183⟩,⟨Z1008,Z5376,Z1008,Z1008⟩,⟨Z1829,Z6674,Z1829,Z1829⟩,⟨(R u56 Z2791 56),(R Z7355 u98 98),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z343,Z4564,Z343,Z343⟩,⟨Z1191,(R Z5602 u32 32),Z1191,Z1191⟩,⟨(R u45 Z2096 45),Z6853,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u60 Z3062 60),(R (R Z7568 u88 88) u98 98),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z557,Z4839,Z557,Z557⟩,⟨Z1381,Z5986,Z1381,Z1381⟩,⟨Z2269,(R Z7012 u104 104),Z2269,Z2269⟩,⟨Z3455,(R Z7708 u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3735,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,(R Z5245 u62 62),Z924,Z924⟩,⟨(R u93 Z1590 93),(R Z6418 u104 104),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z7250 u98 98),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R Z4296 u48 48),Z247,Z247⟩,⟨(R Z1040 u88 88),(R Z5443 u32 32),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1864,(R Z6740 u104 104),Z1864,Z1864⟩,⟨(R u64 (R u56 Z2854 56) 64),(R Z7489 u88 88),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4676 u48 48),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1213,(R (R Z5658 u32 32) u48 48),Z1213,Z1213⟩,⟨Z2162,Z6901,Z2162,Z2162⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7606 u104 104),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4871 u48 48),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1406,(R Z6054 u88 88),Z1406,Z1406⟩,⟨(R u45 Z2307 45),Z7084,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3500,(R (R Z7746 u98 98) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3861,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z959,Z5279,Z959,Z959⟩,⟨Z1723,(R Z6494 u98 98),Z1723,Z1723⟩,⟨(R u60 Z2648 60),Z7284,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z286,(R Z4415 u62 62),Z286,Z286⟩,⟨Z1108,(R Z5492 u62 62),Z1108,Z1108⟩,⟨Z1936,Z6795,Z1936,Z1936⟩,⟨(R u60 Z2961 60),(R Z7509 u88 88),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z455,Z4774,Z455,Z455⟩,⟨Z1316,(R (R Z5712 u32 32) u48 48),Z1316,Z1316⟩,⟨Z2199,(R Z6947 u88 88),Z2199,Z2199⟩,⟨Z3333,(R (R Z7645 u88 88) u98 98),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u16 16),Z5079,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1440,(R Z6138 u104 104),Z1440,Z1440⟩,⟨(R u109 Z2359 109),(R Z7113 u88 88),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3546,Z7785,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4028,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z5341 u32 32),Z992,Z992⟩,⟨Z1799,Z6578,Z1799,Z1799⟩,⟨Z2734,(R Z7334 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z308,(R Z4518 u32 32),Z308,Z308⟩,⟨Z1146,Z5542,Z1146,Z1146⟩,⟨(R u103 Z2016 103),(R Z6826 u88 88),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u127 Z3037 127),Z7534,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R Z508 u76 76),Z4804,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1349,(R (R Z5781 u48 48) u62 62),Z1349,Z1349⟩,⟨Z2235,(R Z6979 u88 88),Z2235,Z2235⟩,⟨Z3388,(R Z7673 u88 88),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z805 80),(R Z5138 u32 32),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u93 Z1485 93),Z6218,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),Z7174,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3613,Z7835,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5202,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1533 93),Z6374,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2532 49),(R Z7231 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z190,(R Z4183 u62 62),Z190,Z190⟩,⟨Z1018,(R Z5388 u62 62),Z1018,Z1018⟩,⟨Z1833,Z6713,Z1833,Z1833⟩,⟨(R u127 Z2831 127),Z7364,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z347,(R Z4584 u62 62),Z347,Z347⟩,⟨(R Z1195 u88 88),(R Z5615 u62 62),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6859 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3067 60),(R Z7575 u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4847 u62 62),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1385,Z6002,Z1385,Z1385⟩,⟨(R Z2290 u76 76),Z7019,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨Z3462,(R (R Z7733 u98 98) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z5253 u48 48),Z930,Z930⟩,⟨(R u127 (R u93 Z1594 93) 127),Z6434,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2603 113),Z7259,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z257,(R Z4326 u32 32),Z257,Z257⟩,⟨(R u29 Z1056 29),(R Z5455 u32 32),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1868 u98 98),Z6753,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7493 u104 104),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4703 u48 48) u62 62),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1222 u32 32),(R Z5670 u62 62),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2174,Z6906,Z2174,Z2174⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R Z7610 u104 104),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4887 u62 62),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1410,Z6066,Z1410,Z1410⟩,⟨(R u109 Z2317 109),Z7088,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3510,(R Z7755 u98 98),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z968,(R Z5296 u62 62),Z968,Z968⟩,⟨Z1735,Z6510,Z1735,Z1735⟩,⟨(R (R Z2676 u120 120) u124 124),Z7307,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z290,(R Z4451 u48 48),Z290,Z290⟩,⟨Z1118,(R Z5510 u32 32),Z1118,Z1118⟩,⟨Z1945,Z6807,Z1945,Z1945⟩,⟨Z2982,(R Z7514 u104 104),Z2982,Z2982⟩⟩,⟨⟨(R u12 Z471 12),Z4784,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1327,(R (R Z5720 u32 32) u48 48),Z1327,Z1327⟩,⟨Z2212,(R Z6951 u104 104),Z2212,Z2212⟩,⟨Z3341,(R Z7654 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z715,Z5093,Z715,Z715⟩,⟨(R (R Z1462 u76 76) u124 124),Z6178,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2363 109),(R Z7128 u98 98),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3566,(R Z7799 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),(R Z4043 u62 62),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z996,(R Z5347 u48 48),Z996,Z996⟩,⟨Z1815,Z6594,Z1815,Z1815⟩,⟨Z2769,(R Z7338 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z323 u39 39),(R Z4527 u32 32),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1154,(R Z5567 u48 48),Z1154,Z1154⟩,⟨(R (R (R u103 Z2025 103) u104 104) u111 111),Z6832,(R (R (R u103 Z2025 103) u104 104) u111 111),(R (R (R u103 Z2025 103) u104 104) u111 111)⟩,⟨(R u127 Z3044 127),(R Z7541 u104 104),(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u12 Z513 12),Z4816,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1355,(R (R Z5809 u48 48) u62 62),Z1355,Z1355⟩,⟨(R Z2240 u111 111),Z6987,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3395,(R Z7680 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u80 Z812 80),(R (R Z5143 u32 32) u48 48),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u93 Z1490 93),(R Z6246 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),(R Z7180 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u80 Z823 80),Z5158,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6267,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2517 113),Z7204,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u12 Z161 12),Z4149,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1001,(R Z5358 u48 48),Z1001,Z1001⟩,⟨Z1822,Z6630,Z1822,Z1822⟩,⟨Z2780,(R Z7345 u104 104),Z2780,Z2780⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z4536 u32 32) u48 48),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,(R Z5587 u32 32),Z1167,Z1167⟩,⟨Z2043,(R Z6842 u98 98),Z2043,Z2043⟩,⟨(R u60 Z3055 60),Z7547,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4827 u32 32),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1360,Z5954,Z1360,Z1360⟩,⟨(R u12 Z2246 12),(R Z7001 u104 104),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3433,(R Z7692 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z5213,Z906,Z906⟩,⟨(R u29 Z1564 29),Z6386,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R Z7240 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4234 u48 48),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1029,(R (R Z5410 u48 48) u62 62),Z1029,Z1029⟩,⟨Z1838,(R Z6723 u104 104),Z1838,Z1838⟩,⟨(R u56 Z2846 56),(R Z7374 u104 104),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z359,(R Z4616 u62 62),Z359,Z359⟩,⟨Z1200,(R Z5636 u62 62),Z1200,Z1200⟩,⟨Z2150,Z6869,Z2150,Z2150⟩,⟨(R u60 Z3072 60),(R Z7588 u98 98),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4854 u32 32) u48 48),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1392,Z6022,Z1392,Z1392⟩,⟨(R u45 Z2297 45),(R Z7041 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3488,(R Z7738 u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3829,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z936,(R Z5262 u32 32),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6466 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2614 113),(R Z7270 u104 104),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z267,(R Z4351 u48 48),Z267,Z267⟩,⟨(R u93 Z1082 93),Z5464,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),Z6770,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2927 113),(R (R Z7502 u88 88) u98 98),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4758,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1286 93),(R Z5691 u62 62),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2185,Z6911,Z2185,Z2185⟩,⟨Z3317,(R (R Z7635 u88 88) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5058,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1416 12),Z6106,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2329,(R Z7099 u104 104),Z2329,Z2329⟩,⟨Z3533,(R Z7770 u104 104),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4006 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,(R Z5316 u32 32),Z984,Z984⟩,⟨(R Z1787 u39 39),(R Z6542 u98 98),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2682 49),(R Z7312 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z295,Z4474,Z295,Z295⟩,⟨Z1131,(R Z5530 u62 62),Z1131,Z1131⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z6818 u88 88),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R Z2993 u124 124),(R Z7524 u98 98),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z491,Z4793,Z491,Z491⟩,⟨Z1337,(R (R Z5738 u32 32) u48 48),Z1337,Z1337⟩,⟨Z2219,(R Z6959 u88 88),Z2219,Z2219⟩,⟨Z3372,(R (R Z7662 u88 88) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R Z747 u16 16),(R Z5116 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1469 29),(R Z6194 u98 98),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2490 49),Z7138,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3575,(R Z7805 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 (R Z828 u76 76) 80),(R Z5176 u62 62),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1508 29),Z6282,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,Z7210,Z2522,Z2522⟩⟩,⟨⟨Z177,Z4162,Z177,Z177⟩,⟨Z1005,(R (R Z5368 u32 32) u48 48),Z1005,Z1005⟩,⟨Z1826,Z6658,Z1826,Z1826⟩,⟨(R Z2784 u120 120),Z7351,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z340,Z4555,Z340,Z340⟩,⟨Z1186,(R Z5598 u32 32),Z1186,Z1186⟩,⟨Z2083,Z6849,Z2083,Z2083⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7555,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨Z550,(R Z4833 u48 48),Z550,Z550⟩,⟨Z1374,Z5974,Z1374,Z1374⟩,⟨(R u12 Z2257 12),(R Z7009 u104 104),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3451,(R Z7705 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z921,(R Z5236 u32 32),Z921,Z921⟩,⟨(R u93 Z1581 93),Z6406,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),Z7245,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z232 65),Z4260,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),Z5434,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,Z6731,Z1852,Z1852⟩,⟨(R u56 Z2850 56),Z7380,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z366,(R Z4666 u62 62),Z366,Z366⟩,⟨Z1207,(R Z5653 u32 32),Z1207,Z1207⟩,⟨Z2158,Z6887,Z2158,Z2158⟩,⟨Z3202,(R Z7597 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u12 Z579 12),(R Z4863 u48 48),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1396,Z6038,Z1396,Z1396⟩,⟨(R u45 Z2302 45),(R Z7056 u88 88),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3495,(R (R Z7743 u98 98) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3858,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z953,Z5270,Z953,Z953⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6478 u88 88),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2628,Z7279,Z2628,Z2628⟩⟩,⟨⟨Z277,(R Z4379 u32 32),Z277,Z277⟩,⟨Z1096,(R Z5476 u48 48),Z1096,Z1096⟩,⟨Z1924,Z6777,Z1924,Z1924⟩,⟨(R Z2942 u125 125),(R Z7506 u88 88),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u65 Z441 65),Z4768,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1299 93),(R Z5708 u32 32),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2189,Z6925,Z2189,Z2189⟩,⟨Z3325,(R Z7639 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R Z692 u16 16),(R Z5068 u48 48),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u12 Z1427 12),Z6126,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2356 109),(R (R Z7110 u88 88) u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R Z7774 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z989,(R Z5329 u32 32),Z989,Z989⟩,⟨(R u103 Z1796 103),(R Z6558 u98 98),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2719 113),(R Z7324 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z299,(R Z4514 u32 32),Z299,Z299⟩,⟨(R Z1143 u88 88),(R Z5536 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1975 u98 98),(R Z6823 u88 88),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R Z2998 u124 124),(R Z7531 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z505,Z4801,Z505,Z505⟩,⟨Z1346,(R Z5769 u48 48),Z1346,Z1346⟩,⟨Z2229,(R Z6975 u88 88),Z2229,Z2229⟩,⟨Z3382,(R Z7667 u88 88),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z756 80),(R Z5127 u32 32),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1477 29),Z6207,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R Z7148 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3591,(R Z7810 u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5197 u32 32),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1530 93),(R Z6362 u98 98),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2529 49),Z7216,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z186,(R Z4171 u48 48),Z186,Z186⟩,⟨Z1009,(R Z5377 u48 48),Z1009,Z1009⟩,⟨Z1830,Z6678,Z1830,Z1830⟩,⟨(R u127 (R u103 Z2827 103) 127),(R Z7356 u98 98),(R u127 (R u103 Z2827 103) 127),(R u127 (R u103 Z2827 103) 127)⟩⟩,⟨⟨(R u103 Z344 103),Z4565,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1192,(R (R Z5603 u32 32) u48 48),Z1192,Z1192⟩,⟨(R u109 Z2110 109),(R Z6856 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),(R (R Z7570 u88 88) u104 104),(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4840,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1382,(R Z5990 u98 98),Z1382,Z1382⟩,⟨Z2270,(R Z7013 u104 104),Z2270,Z2270⟩,⟨Z3456,(R Z7710 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3737,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z5247 u32 32),Z926,Z926⟩,⟨(R u93 Z1591 93),Z6422,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2590 49),(R Z7251 u98 98),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z249,(R Z4306 u62 62),Z249,Z249⟩,⟨(R Z1041 u88 88),(R Z5449 u48 48),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1865 u98 98) u104 104),Z6741,(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨(R u64 (R u56 Z2855 56) 64),Z7490,(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4687 u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u56 Z1214 56),(R (R Z5661 u32 32) u62 62),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2165,Z6903,Z2165,Z2165⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7607 u104 104),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4874 u62 62),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1407,(R Z6055 u88 88),Z1407,Z1407⟩,⟨(R u45 Z2312 45),(R Z7085 u98 98),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3501,(R Z7748 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3866,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z960,(R Z5280 u48 48),Z960,Z960⟩,⟨Z1725,Z6498,Z1725,Z1725⟩,⟨Z2664,Z7285,Z2664,Z2664⟩⟩,⟨⟨Z287,(R Z4426 u32 32),Z287,Z287⟩,⟨Z1111,(R Z5494 u48 48),Z1111,Z1111⟩,⟨Z1937,(R Z6798 u104 104),Z1937,Z1937⟩,⟨(R u60 Z2962 60),(R Z7510 u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z459,Z4775,Z459,Z459⟩,⟨Z1321,(R (R Z5715 u32 32) u62 62),Z1321,Z1321⟩,⟨Z2206,Z6948,Z2206,Z2206⟩,⟨Z3335,(R (R Z7646 u88 88) u98 98),Z3335,Z3335⟩⟩,⟨⟨Z696,(R Z5083 u48 48),Z696,Z696⟩,⟨Z1441,Z6146,Z1441,Z1441⟩,⟨(R u109 Z2360 109),(R Z7115 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3555,Z7789,Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z139,(R Z4030 u48 48),Z139,Z139⟩,⟨Z993,Z5342,Z993,Z993⟩,⟨(R u103 Z1808 103),Z6582,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u56 Z2750 56),(R (R Z7335 u88 88) u104 104),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z314,(R Z4519 u32 32),Z314,Z314⟩,⟨(R Z1147 u88 88),(R Z5549 u62 62),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2019 103),(R Z6829 u98 98),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u127 Z3038 127),Z7537,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4808 u48 48),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1352,(R Z5797 u48 48),Z1352,Z1352⟩,⟨(R Z2236 u111 111),(R Z6982 u98 98),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3392,(R Z7674 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u80 Z806 80),(R Z5139 u32 32),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1486 93),Z6222,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),Z7175,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3620,Z7844,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3691,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5203 u48 48),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1534 93),Z6377,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2549 113),(R Z7232 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4184 u62 62),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1019,(R Z5398 u48 48),Z1019,Z1019⟩,⟨Z1834,Z6714,Z1834,Z1834⟩,⟨(R u103 Z2832 103),(R Z7370 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z353,Z4595,Z353,Z353⟩,⟨(R Z1196 u88 88),Z5618,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6860 u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z3068 60),(R Z7578 u98 98),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4849 u32 32),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1388,Z6006,Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u124 124),Z7022,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3463,(R Z7734 u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R Z5256 u62 62),Z931,Z931⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6450 u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2604 113),(R Z7265 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z258,(R Z4327 u32 32),Z258,Z258⟩,⟨(R u29 Z1057 29),(R Z5457 u32 32),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1869 u104 104),(R Z6756 u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u56 Z2859 56),Z7494,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u80 Z384 80),(R (R Z4704 u48 48) u62 62),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1254,Z5674,Z1254,Z1254⟩,⟨Z2175,(R Z6907 u98 98),Z2175,Z2175⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7612,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4889 u48 48),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1411,(R Z6070 u104 104),Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z7089,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3512,(R Z7756 u98 98),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,(R Z5298 u48 48),Z969,Z969⟩,⟨Z1736,Z6514,Z1736,Z1736⟩,⟨(R Z2677 u120 120),(R Z7308 u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z291,(R Z4452 u48 48),Z291,Z291⟩,⟨Z1119,(R Z5516 u48 48),Z1119,Z1119⟩,⟨Z1946,(R Z6808 u98 98),Z1946,Z1946⟩,⟨Z2989,Z7515,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z472 12),Z4785,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1328,(R (R Z5723 u32 32) u62 62),Z1328,Z1328⟩,⟨Z2213,Z6952,Z2213,Z2213⟩,⟨Z3351,(R Z7655 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z722,(R Z5097 u48 48),Z722,Z722⟩,⟨(R (R Z1463 u76 76) u124 124),Z6182,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),(R (R Z7129 u98 98) u104 104),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3569,(R Z7800 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),(R Z4044 u62 62),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z997,(R Z5350 u62 62),Z997,Z997⟩,⟨Z1818,(R Z6602 u104 104),Z1818,Z1818⟩,⟨Z2770,(R Z7339 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R Z324 u39 39),(R Z4530 u32 32),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1155,(R Z5570 u62 62),Z1155,Z1155⟩,⟨(R (R (R u103 Z2027 103) u104 104) u111 111),Z6833,(R (R (R u103 Z2027 103) u104 104) u111 111),(R (R (R u103 Z2027 103) u104 104) u111 111)⟩,⟨Z3045,(R Z7542 u104 104),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z515 12),Z4817,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1356,(R Z5838 u48 48),Z1356,Z1356⟩,⟨(R Z2241 u111 111),(R Z6992 u98 98),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3399,(R Z7688 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u80 Z813 80),(R (R Z5146 u32 32) u62 62),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1491 93),(R Z6254 u98 98),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z7181,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 (R Z824 u76 76) 80),(R Z5160 u48 48),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨(R u113 Z2518 113),Z7206,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z4152,Z164,Z164⟩,⟨Z1002,(R Z5361 u62 62),Z1002,Z1002⟩,⟨Z1823,Z6634,Z1823,Z1823⟩,⟨(R Z2781 u120 120),Z7346,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z334,(R (R Z4546 u32 32) u62 62),Z334,Z334⟩,⟨Z1169,Z5588,Z1169,Z1169⟩,⟨(R u56 Z2046 56),(R Z6843 u98 98),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u60 Z3056 60),Z7550,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z524,Z4828,Z524,Z524⟩,⟨Z1368,Z5958,Z1368,Z1368⟩,⟨(R u60 Z2250 60),Z7002,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3434,(R Z7697 u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z907,(R Z5217 u48 48),Z907,Z907⟩,⟨(R u29 Z1565 29),Z6394,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2557 113),Z7241,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4236 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1030,(R Z5420 u32 32),Z1030,Z1030⟩,⟨Z1839,Z6724,Z1839,Z1839⟩,⟨(R u56 Z2847 56),Z7377,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z360,Z4651,Z360,Z360⟩,⟨Z1202,(R Z5638 u48 48),Z1202,Z1202⟩,⟨Z2151,Z6871,Z2151,Z2151⟩,⟨(R u60 Z3076 60),(R (R Z7589 u98 98) u104 104),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4857 u32 32) u62 62),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1393,Z6030,Z1393,Z1393⟩,⟨(R u45 Z2298 45),Z7042,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3489,(R Z7739 u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z941,(R (R Z5263 u32 32) u48 48),Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6470 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2615 113),Z7272,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z269,(R Z4362 u62 62),Z269,Z269⟩,⟨(R u93 Z1083 93),(R Z5471 u62 62),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6771 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2928 113),(R Z7503 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z429,Z4761,Z429,Z429⟩,⟨(R u93 Z1287 93),(R Z5693 u48 48),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2186 u98 98),Z6912,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3319,(R Z7636 u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5060,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u60 Z1417 60),Z6114,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2334 45),(R Z7107 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3536,(R Z7771 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4007 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z985,Z5318,Z985,Z985⟩,⟨(R Z1788 u39 39),(R Z6546 u98 98),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2708 113),Z7314,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z296,(R Z4494 u48 48),Z296,Z296⟩,⟨Z1139,(R Z5532 u32 32),Z1139,Z1139⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z6819 u88 88) u98 98),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R Z2994 u124 124),(R Z7525 u98 98),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z495,(R Z4794 u48 48),Z495,Z495⟩,⟨Z1342,(R (R Z5741 u32 32) u62 62),Z1342,Z1342⟩,⟨Z2223,(R Z6971 u88 88),Z2223,Z2223⟩,⟨Z3373,(R (R Z7663 u88 88) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z748 u16 16),Z5118,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1470 29),Z6198,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2494 49),(R Z7145 u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3577,(R Z7806 u104 104),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 (R Z829 u76 76) 80),(R Z5181 u62 62),(R u80 (R Z829 u76 76) 80),(R u80 (R Z829 u76 76) 80)⟩,⟨(R u93 Z1527 93),Z6350,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2525 49),Z7212,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z179,Z4163,Z179,Z179⟩,⟨Z1006,(R (R Z5371 u32 32) u62 62),Z1006,Z1006⟩,⟨Z1827,Z6662,Z1827,Z1827⟩,⟨(R Z2786 u120 120),(R Z7353 u98 98),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u103 Z341 103),Z4556,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1187,(R Z5599 u32 32),Z1187,Z1187⟩,⟨(R u45 Z2084 45),Z6850,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3060 60),Z7559,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z554,(R Z4836 u62 62),Z554,Z554⟩,⟨Z1377,Z5978,Z1377,Z1377⟩,⟨(R u60 (R u12 Z2258 12) 60),(R Z7010 u104 104),(R u60 (R u12 Z2258 12) 60),(R u60 (R u12 Z2258 12) 60)⟩,⟨Z3452,(R Z7706 u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z922,Z5237,Z922,Z922⟩,⟨(R u93 Z1582 93),(R Z6410 u98 98),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2587 49),(R Z7248 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4270 u32 32),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1037 u88 88),(R Z5438 u48 48),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,(R Z6736 u88 88),Z1853,Z1853⟩,⟨(R u64 (R u56 Z2851 56) 64),Z7383,(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩,⟨⟨Z369,(R Z4667 u62 62),Z369,Z369⟩,⟨(R u56 Z1208 56),(R Z5656 u32 32),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2159,(R Z6889 u88 88),Z2159,Z2159⟩,⟨(R (R Z3205 u125 125) u128 128),Z7598,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4866 u62 62),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1400,Z6046,Z1400,Z1400⟩,⟨(R u45 Z2303 45),Z7082,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3496,(R (R Z7744 u98 98) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3859,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z954,Z5271,Z954,Z954⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6482 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u60 (R u56 Z2645 56) 60),Z7280,(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z282,Z4382,Z282,Z282⟩,⟨Z1101,(R Z5479 u62 62),Z1101,Z1101⟩,⟨Z1925,Z6793,Z1925,Z1925⟩,⟨Z2946,(R Z7507 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z446 65),Z4772,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1304,(R Z5710 u32 32),Z1304,Z1304⟩,⟨Z2197,Z6927,Z2197,Z2197⟩,⟨Z3327,(R (R Z7643 u88 88) u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z693 u16 16),(R Z5071 u62 62),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z6130 u98 98),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2357 109),(R Z7111 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3542,Z7776,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4016,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z990,Z5330,Z990,Z990⟩,⟨(R u103 Z1797 103),(R Z6570 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2720 113),Z7330,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,(R Z4515 u32 32),Z300,Z300⟩,⟨(R Z1144 u88 88),(R (R Z5537 u32 32) u48 48),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z6824 u88 88),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2999,Z7532,Z2999,Z2999⟩⟩,⟨⟨(R Z506 u76 76),(R Z4802 u32 32),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1347,(R Z5772 u62 62),Z1347,Z1347⟩,⟨Z2230,(R Z6976 u88 88),Z2230,Z2230⟩,⟨Z3384,(R Z7668 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z767,(R Z5133 u48 48),Z767,Z767⟩,⟨(R u29 Z1483 29),Z6210,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2506 113),Z7152,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3593,(R Z7812 u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5198,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),Z6366,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2530 49),(R Z7219 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z188 u76 76),(R Z4172 u48 48),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1014,Z5383,Z1014,Z1014⟩,⟨Z1831,Z6682,Z1831,Z1831⟩,⟨(R u103 Z2829 103),(R Z7362 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4572 u48 48),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1193,(R (R Z5606 u32 32) u62 62),Z1193,Z1193⟩,⟨(R u109 Z2115 109),(R Z6857 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7571 u88 88),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R Z560 u76 76),Z4843,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1383,Z5994,Z1383,Z1383⟩,⟨Z2273,Z7016,Z2273,Z2273⟩,⟨Z3458,Z7712,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z5248,Z927,Z927⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6426,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2591 49),(R Z7254 u98 98),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,Z4314,Z255,Z255⟩,⟨Z1042,(R Z5452 u62 62),Z1042,Z1042⟩,⟨(R (R Z1866 u98 98) u104 104),Z6748,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u56 Z2856 56),(R Z7491 u98 98),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4701 u48 48) u62 62),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u56 Z1217 56),Z5666,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2166,Z6904,Z2166,Z2166⟩,⟨(R Z3209 u125 125),(R Z7608 u104 104),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4883,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1408,Z6058,Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z7086,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3505,(R Z7749 u98 98),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3868,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z962,(R Z5283 u62 62),Z962,Z962⟩,⟨Z1733,(R Z6502 u104 104),Z1733,Z1733⟩,⟨Z2670,Z7287,Z2670,Z2670⟩⟩,⟨⟨Z288,Z4442,Z288,Z288⟩,⟨Z1114,(R Z5497 u62 62),Z1114,Z1114⟩,⟨Z1940,Z6800,Z1940,Z1940⟩,⟨Z2978,(R Z7512 u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z460 12),Z4778,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1322,(R Z5718 u32 32),Z1322,Z1322⟩,⟨Z2209,(R Z6949 u98 98),Z2209,Z2209⟩,⟨Z3337,(R (R Z7652 u88 88) u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z708 80),(R Z5086 u62 62),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1444,Z6150,Z1444,Z1444⟩,⟨(R u109 Z2361 109),(R Z7120 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3563,(R Z7797 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,(R Z4031 u48 48),Z141,Z141⟩,⟨Z994,Z5343,Z994,Z994⟩,⟨(R u103 Z1809 103),Z6586,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R Z2759 u62 62),(R Z7336 u88 88),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z321,(R Z4520 u32 32),Z321,Z321⟩,⟨Z1148,Z5552,Z1148,Z1148⟩,⟨(R u103 Z2022 103),Z6830,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u127 Z3042 127),(R Z7539 u104 104),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4811 u62 62),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1353,(R Z5800 u62 62),Z1353,Z1353⟩,⟨(R Z2237 u111 111),(R Z6984 u104 104),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3393,(R Z7676 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u80 Z807 80),(R Z5141 u32 32),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1487 93),Z6238,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R Z7176 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3632,Z7846,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3707,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z883,(R Z5206 u62 62),Z883,Z883⟩,⟨(R u93 Z1535 93),Z6378,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2550 113),(R Z7233 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z192 u76 76),(R Z4209 u32 32),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1023,(R Z5401 u62 62),Z1023,Z1023⟩,⟨Z1835,Z6715,Z1835,Z1835⟩,⟨(R u127 (R u103 Z2833 103) 127),(R Z7371 u104 104),(R u127 (R u103 Z2833 103) 127),(R u127 (R u103 Z2833 103) 127)⟩⟩,⟨⟨Z354,(R Z4603 u48 48),Z354,Z354⟩,⟨(R Z1197 u88 88),(R Z5620 u48 48),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6861 u104 104),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7579,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩,⟨⟨Z564,(R Z4850 u32 32),Z564,Z564⟩,⟨Z1389,Z6010,Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u124 124),Z7025,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,⟨Z3464,(R Z7735 u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R Z5258 u32 32),Z932,Z932⟩,⟨(R u80 Z1638 80),(R (R Z6454 u88 88) u98 98),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2605 113),(R Z7266 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z261,Z4331,Z261,Z261⟩,⟨(R u93 Z1070 93),(R Z5458 u32 32),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1870 u98 98) u104 104),(R Z6767 u88 88),(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨(R u64 (R u56 Z2860 56) 64),Z7495,(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u80 Z390 80),Z4752,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1255 29),(R Z5675 u48 48),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2178,Z6908,Z2178,Z2178⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),Z7625,(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4892 u62 62),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1412,Z6078,Z1412,Z1412⟩,⟨(R u109 Z2324 109),Z7092,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3527,(R Z7757 u98 98),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3988,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z972,(R Z5301 u62 62),Z972,Z972⟩,⟨Z1737,Z6518,Z1737,Z1737⟩,⟨(R Z2678 u124 124),Z7309,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z292,(R Z4462 u62 62),Z292,Z292⟩,⟨Z1121,(R Z5519 u62 62),Z1121,Z1121⟩,⟨Z1948,(R Z6810 u104 104),Z1948,Z1948⟩,⟨Z2990,Z7516,Z2990,Z2990⟩⟩,⟨⟨(R u12 Z475 12),Z4789,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1330,(R Z5732 u32 32),Z1330,Z1330⟩,⟨Z2214,Z6953,Z2214,Z2214⟩,⟨Z3352,(R Z7657 u88 88),Z3352,Z3352⟩⟩,⟨⟨Z724,(R Z5100 u62 62),Z724,Z724⟩,⟨(R (R Z1464 u76 76) u124 124),(R Z6186 u88 88),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u45 Z2395 45),(R Z7130 u98 98),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3570,(R Z7801 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4138,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z998,(R Z5352 u32 32),Z998,Z998⟩,⟨Z1819,(R Z6606 u104 104),Z1819,Z1819⟩,⟨Z2777,(R Z7340 u88 88),Z2777,Z2777⟩⟩,⟨⟨(R Z325 u39 39),(R Z4531 u32 32),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1156,(R Z5572 u48 48),Z1156,Z1156⟩,⟨(R (R (R u103 Z2028 103) u104 104) u111 111),(R Z6839 u98 98),(R (R (R u103 Z2028 103) u104 104) u111 111),(R (R (R u103 Z2028 103) u104 104) u111 111)⟩,⟨(R Z3049 u124 124),(R Z7543 u104 104),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u12 Z516 12),Z4820,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1357,(R Z5841 u62 62),Z1357,Z1357⟩,⟨Z2242,(R (R Z6993 u98 98) u104 104),Z2242,Z2242⟩,⟨Z3401,(R (R Z7689 u98 98) u104 104),Z3401,Z3401⟩⟩,⟨⟨(R u80 Z817 80),Z5148,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨(R u93 Z1493 93),Z6258,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2514 113),Z7182,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 (R Z825 u76 76) 80),(R Z5163 u62 62),(R u80 (R Z825 u76 76) 80),(R u80 (R Z825 u76 76) 80)⟩,⟨(R u29 Z1505 29),Z6274,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2519 113),(R Z7207 u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z173,Z4155,Z173,Z173⟩,⟨Z1003,(R Z5364 u32 32),Z1003,Z1003⟩,⟨Z1824,Z6638,Z1824,Z1824⟩,⟨(R Z2782 u120 120),Z7347,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4547 u32 32) u62 62),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1170,(R Z5593 u48 48),Z1170,Z1170⟩,⟨(R u56 Z2049 56),(R Z6846 u98 98),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7553,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩,⟨⟨Z528,Z4829,Z528,Z528⟩,⟨Z1369,Z5962,Z1369,Z1369⟩,⟨(R u12 Z2251 12),Z7003,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3437,Z7698,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z35,Z35⟩,⟨Z908,(R Z5220 u62 62),Z908,Z908⟩,⟨(R u29 Z1567 29),(R Z6402 u88 88),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2575,Z7242,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),(R Z4247 u62 62),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,(R Z5426 u48 48),Z1031,Z1031⟩,⟨Z1840,Z6726,Z1840,Z1840⟩,⟨(R u64 (R u56 Z2848 56) 64),Z7378,(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨Z363,(R Z4655 u48 48),Z363,Z363⟩,⟨Z1204,(R Z5641 u62 62),Z1204,Z1204⟩,⟨Z2156,Z6872,Z2156,Z2156⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7590 u98 98),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u12 Z574 12),Z4859,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1394,Z6034,Z1394,Z1394⟩,⟨(R u45 Z2299 45),(R Z7045 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3491,(R (R Z7741 u98 98) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3832,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z942,(R (R Z5266 u32 32) u62 62),Z942,Z942⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6474 u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2616 113),Z7273,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,(R Z4364 u62 62),Z270,Z270⟩,⟨Z1091,Z5474,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6773,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2933 113),(R (R Z7504 u88 88) u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4763 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1292 93),(R Z5696 u62 62),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2187 u98 98),Z6914,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3320,(R Z7637 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z671,(R Z5062 u32 32),Z671,Z671⟩,⟨(R u12 Z1421 12),Z6118,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2336 45),(R (R Z7108 u88 88) u98 98),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3538,(R Z7772 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4011,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z986,(R Z5322 u48 48),Z986,Z986⟩,⟨Z1789,(R Z6550 u98 98),Z1789,Z1789⟩,⟨(R u113 Z2713 113),Z7316,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z297,(R Z4495 u48 48),Z297,Z297⟩,⟨Z1140,(R Z5533 u32 32),Z1140,Z1140⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z6821 u88 88) u104 104),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R Z2995 u124 124),(R Z7527 u98 98),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z502,(R Z4797 u62 62),Z502,Z502⟩,⟨Z1344,(R (R (R Z5745 u32 32) u48 48) u62 62),Z1344,Z1344⟩,⟨Z2224,(R Z6973 u88 88),Z2224,Z2224⟩,⟨Z3375,(R (R Z7664 u88 88) u104 104),Z3375,Z3375⟩⟩,⟨⟨Z750,(R Z5122 u48 48),Z750,Z750⟩,⟨(R u29 Z1473 29),(R Z6202 u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),(R Z7146 u104 104),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3578,(R Z7808 u104 104),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5185 u48 48) u62 62),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),(R Z6354 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2526 49),Z7213,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z180,Z4167,Z180,Z180⟩,⟨Z1007,Z5373,Z1007,Z1007⟩,⟨Z1828,Z6666,Z1828,Z1828⟩,⟨Z2787,(R (R Z7354 u98 98) u104 104),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z342 103),Z4563,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1190,(R Z5601 u32 32),Z1190,Z1190⟩,⟨(R u45 Z2095 45),Z6851,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u60 Z3061 60),(R Z7567 u88 88),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z555,(R Z4838 u32 32),Z555,Z555⟩,⟨Z1380,(R Z5982 u88 88),Z1380,Z1380⟩,⟨(R u60 (R u12 Z2262 12) 60),(R Z7011 u104 104),(R u60 (R u12 Z2262 12) 60),(R u60 (R u12 Z2262 12) 60)⟩,⟨Z3454,(R Z7707 u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3733,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z923,(R Z5242 u48 48),Z923,Z923⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6414,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u49 Z2588 49),(R (R Z7249 u98 98) u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z244,Z4273,Z244,Z244⟩,⟨(R Z1038 u88 88),(R Z5441 u62 62),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z6737,Z1854,Z1854⟩,⟨(R u56 Z2853 56),Z7390,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z372,(R Z4675 u48 48),Z372,Z372⟩,⟨(R u56 Z1211 56),(R Z5657 u32 32),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2161,(R Z6893 u104 104),Z2161,Z2161⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7605 u104 104),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z581 12),Z4870,(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1402,Z6050,Z1402,Z1402⟩,⟨(R u45 Z2306 45),(R Z7083 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3498,(R (R Z7745 u98 98) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3860,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z957,(R Z5275 u62 62),Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6486 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u60 (R u56 Z2646 56) 60),Z7281,(R u60 (R u56 Z2646 56) 60),(R u60 (R u56 Z2646 56) 60)⟩⟩,⟨⟨Z285,Z4394,Z285,Z285⟩,⟨Z1107,(R Z5489 u48 48),Z1107,Z1107⟩,⟨Z1928,(R Z6794 u88 88),Z1928,Z1928⟩,⟨(R u60 Z2950 60),(R Z7508 u88 88),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4773 u32 32),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1307,(R Z5711 u32 32),Z1307,Z1307⟩,⟨Z2198,Z6946,Z2198,Z2198⟩,⟨Z3328,(R (R (R Z7644 u88 88) u98 98) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z694 u16 16),(R Z5077 u32 32),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u60 (R u12 Z1433 12) 60),Z6134,(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u109 Z2358 109),(R Z7112 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3545,Z7784,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4026,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z991,(R Z5335 u48 48),Z991,Z991⟩,⟨(R u103 Z1798 103),Z6574,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R Z2731 u125 125),(R Z7332 u88 88),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z306,(R Z4516 u32 32),Z306,Z306⟩,⟨(R Z1145 u88 88),(R (R Z5540 u32 32) u62 62),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2015 103),(R Z6825 u88 88),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u60 Z3009 60),Z7533,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R Z507 u76 76),Z4803,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1348,(R Z5777 u62 62),Z1348,Z1348⟩,⟨Z2231,(R Z6977 u88 88),Z2231,Z2231⟩,⟨Z3385,(R Z7670 u88 88),Z3385,Z3385⟩⟩,⟨⟨(R Z776 u111 111),(R Z5136 u62 62),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u93 Z1484 93),Z6214,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),Z7165,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3595,Z7825,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5199,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z6370 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z7230 u88 88) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4182 u62 62),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1017,(R Z5385 u48 48),Z1017,Z1017⟩,⟨Z1832,Z6690,Z1832,Z1832⟩,⟨(R u127 (R u103 Z2830 103) 127),Z7363,(R u127 (R u103 Z2830 103) 127),(R u127 (R u103 Z2830 103) 127)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4583 u62 62),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1194,Z5608,Z1194,Z1194⟩,⟨(R u109 Z2116 109),(R Z6858 u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7572 u88 88),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R Z561 u76 76),(R Z4844 u48 48),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1384,(R Z5998 u104 104),Z1384,Z1384⟩,⟨Z2279,Z7017,Z2279,Z2279⟩,⟨Z3460,Z7725,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z5249,Z929,Z929⟩,⟨(R u93 Z1593 93),Z6430,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2602 113),(R Z7257 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,Z4316,Z256,Z256⟩,⟨(R u29 Z1044 29),(R Z5454 u32 32),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6752 u88 88),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u64 (R u56 Z2857 56) 64),Z7492,(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨Z380,(R (R Z4702 u48 48) u62 62),Z380,Z380⟩,⟨(R u56 Z1220 56),(R Z5667 u48 48),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2172,(R Z6905 u88 88),Z2172,Z2172⟩,⟨(R u127 Z3255 127),(R Z7609 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4884 u48 48),(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1409,(R Z6062 u98 98),Z1409,Z1409⟩,⟨(R u109 Z2315 109),(R Z7087 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3506,(R Z7754 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z967,(R Z5293 u48 48),Z967,Z967⟩,⟨Z1734,Z6506,Z1734,Z1734⟩,⟨(R (R Z2675 u120 120) u124 124),Z7290,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z289,(R Z4450 u48 48),Z289,Z289⟩,⟨Z1117,(R (R Z5501 u48 48) u62 62),Z1117,Z1117⟩,⟨Z1943,(R Z6806 u88 88),Z1943,Z1943⟩,⟨Z2979,Z7513,Z2979,Z2979⟩⟩,⟨⟨Z466,(R Z4782 u62 62),Z466,Z466⟩,⟨Z1323,(R Z5719 u32 32),Z1323,Z1323⟩,⟨Z2211,Z6950,Z2211,Z2211⟩,⟨Z3339,(R Z7653 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z709 80),(R Z5091 u32 32),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1450,Z6154,Z1450,Z1450⟩,⟨(R u109 Z2362 109),Z7121,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3564,(R Z7798 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4032 u48 48),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z995,Z5345,Z995,Z995⟩,⟨(R u103 Z1810 103),Z6590,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2768,(R Z7337 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z322 u39 39),(R Z4526 u32 32),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1151,(R Z5554 u48 48),Z1151,Z1151⟩,⟨(R (R (R u103 Z2024 103) u104 104) u111 111),(R Z6831 u104 104),(R (R (R u103 Z2024 103) u104 104) u111 111),(R (R (R u103 Z2024 103) u104 104) u111 111)⟩,⟨(R u127 Z3043 127),(R Z7540 u104 104),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z512,(R Z4815 u32 32),Z512,Z512⟩,⟨Z1354,(R Z5805 u62 62),Z1354,Z1354⟩,⟨(R Z2238 u111 111),Z6985,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3394,(R Z7679 u88 88),Z3394,Z3394⟩⟩,⟨⟨(R u80 Z811 80),(R Z5142 u32 32),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u93 Z1489 93),Z6242,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z7177,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z894,(R Z5211 u32 32),Z894,Z894⟩,⟨(R u93 Z1536 93),Z6379,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2552 113),(R Z7238 u98 98),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z193 u76 76),(R Z4210 u32 32),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1024,(R Z5403 u48 48),Z1024,Z1024⟩,⟨Z1836,(R Z6719 u88 88),Z1836,Z1836⟩,⟨(R u56 Z2844 56),(R Z7372 u104 104),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z356,(R Z4604 u48 48),Z356,Z356⟩,⟨(R Z1198 u88 88),(R Z5623 u62 62),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,Z6863,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7580 u104 104),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4852 u32 32),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1390,Z6014,Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u124 124),Z7029,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3465,(R Z7736 u98 98),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,(R Z5259 u32 32),Z933,Z933⟩,⟨(R u80 Z1644 80),(R Z6458 u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2612 113),(R Z7267 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z262,Z4334,Z262,Z262⟩,⟨(R u93 Z1076 93),(R (R Z5459 u32 32) u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6768,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u56 Z2863 56),Z7497,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4755,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1278,(R Z5678 u62 62),Z1278,Z1278⟩,⟨(R Z2183 u98 98),(R Z6909 u104 104),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R Z7633 u88 88) u98 98),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4896 u48 48) u62 62),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1413,Z6082,Z1413,Z1413⟩,⟨(R u109 Z2326 109),Z7093,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3528,(R Z7761 u98 98),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3994,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z980,(R (R Z5305 u48 48) u62 62),Z980,Z980⟩,⟨Z1765,(R Z6534 u98 98),Z1765,Z1765⟩,⟨(R (R Z2679 u120 120) u124 124),(R Z7310 u98 98),(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z293,(R Z4470 u32 32),Z293,Z293⟩,⟨Z1127,(R Z5521 u32 32),Z1127,Z1127⟩,⟨Z1949,Z6811,Z1949,Z1949⟩,⟨Z2991,(R Z7522 u98 98),Z2991,Z2991⟩⟩,⟨⟨Z478,Z4790,Z478,Z478⟩,⟨Z1335,(R (R Z5733 u32 32) u48 48),Z1335,Z1335⟩,⟨Z2217,Z6956,Z2217,Z2217⟩,⟨Z3357,(R (R Z7660 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R Z745 u16 16),(R Z5110 u48 48),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1465 u76 76) u124 124),(R Z6187 u88 88),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u80 Z2474 80),(R Z7131 u98 98),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3572,(R Z7803 u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4146 u32 32),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z999,Z5353,Z999,Z999⟩,⟨Z1820,(R Z6610 u104 104),Z1820,Z1820⟩,⟨Z2778,(R Z7341 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4534 u32 32) u48 48),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1158,(R Z5575 u62 62),Z1158,Z1158⟩,⟨(R (R u103 Z2029 103) u111 111),(R (R Z6840 u98 98) u104 104),(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7544 u104 104),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4821 u48 48),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1358,(R (R Z5845 u48 48) u62 62),Z1358,Z1358⟩,⟨Z2244,(R Z6994 u98 98),Z2244,Z2244⟩,⟨Z3417,(R Z7690 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u80 Z818 80),(R Z5152 u48 48),(R u80 Z818 80),(R u80 Z818 80)⟩,⟨(R u93 Z1494 93),(R Z6262 u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2515 113),Z7202,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32869 ok32869)
