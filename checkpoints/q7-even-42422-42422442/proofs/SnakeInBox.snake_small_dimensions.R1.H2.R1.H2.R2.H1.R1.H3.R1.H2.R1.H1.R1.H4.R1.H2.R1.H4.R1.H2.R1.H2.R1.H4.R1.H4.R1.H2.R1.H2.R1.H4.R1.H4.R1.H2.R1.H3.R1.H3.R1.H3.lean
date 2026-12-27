import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s26451 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506557) (lf 155653) (lf 155653)) (node (lf 8781505959783715651726) (lf 8264952078723155656732) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750363153) (lf 1071941932861472780) (lf 53331750363153) (lf 53331750363153)) (node (lf 13651122103080490516530) (lf 7674593209172499939340) (lf 13651122103080490516530) (lf 13651122103080490516530))) (node (node (lf 42334217805837) (lf 918821190502998046) (lf 42334217805837) (lf 42334217805837)) (node (lf 516147) (lf 7895990184446622285868) (lf 516147) (lf 516147)) (node (lf 12691900407449987498056) (lf 1130500274633703462) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 136905775554793) (lf 8707655926492527198244) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1286173) (lf 1116998268757762112) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 7822284277342989189172) (lf 581699) (lf 581699)) (node (lf 843877) (lf 1130533262801600592) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 1107993268392230980) (lf 3490077) (lf 3490077))) (node (node (lf 1333091880531165192) (lf 1008900880973791248) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 114912455614661) (lf 9150539935839179931724) (lf 114912455614661) (lf 114912455614661)) (node (lf 8121032777) (lf 90165859352584) (lf 8121032777) (lf 8121032777)) (lf 3391821))) (node (node (node (lf 1597579) (lf 109962102112272) (lf 1597579) (lf 1597579)) (node (lf 12953460911) (lf 9298059818845317169180) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 1071941932995690510) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389332) (lf 9076734909961325903884) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9961376916589078724614) (lf 918828892922937388) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 2056363) (lf 9150449846254446313516) (lf 2056363) (lf 2056363)) (node (lf 1728715) (lf 1130538757541249062) (lf 1728715) (lf 1728715)) (node (lf 974959) (lf 1044925280483475492) (lf 974959) (lf 974959))) (node (node (lf 14966841503) (lf 1008918473160097859) (lf 14966841503) (lf 14966841503)) (node (lf 117111747322053) (lf 9298167918430513791028) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990851) (lf 1071984265065775208) (lf 1990851) (lf 1990851)) (node (lf 3424553) (lf 1108013059601662040) (lf 3424553) (lf 3424553))) (node (node (lf 26941055082509) (lf 864791188308672528) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663115) (lf 85221546491912) (lf 1663115) (lf 1663115)) (node (lf 68726792233005) (lf 96762929217544) (lf 68726792233005) (lf 68726792233005)) (lf 3211609))) (node (node (node (lf 1105927) (lf 774708756574732316) (lf 1105927) (lf 1105927)) (node (lf 12148170917) (lf 9150359766565317345310) (lf 12148170917) (lf 12148170917)) (node (lf 134155184283858) (lf 129752774836244) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298276040563618513108) (lf 8560081961807954444302) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 26939175837705) (lf 954858789453594670) (lf 26939175837705) (lf 26939175837705)) (node (lf 12685058221) (lf 8264952088618760306734) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 1130538758212337712) (lf 8389369885) (lf 8389369885)) (node (lf 3318163) (lf 1062940778773020710) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 1008923970718318659) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 7527172407557188288576) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 738667307118723080) (lf 15638241445) (lf 15638241445)) (lf 3359031)) (node (node (lf 103915728511117) (lf 963882476215304208) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082885) (lf 114359611817992) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104127590605) (lf 1044943972181000200) (lf 139104127590605) (lf 139104127590605)) (lf 3342691))) (node (node (node (lf 4899020807) (lf 963856087936163868) (lf 4899020807) (lf 4899020807)) (node (lf 16577454263) (lf 9298023791147809767454) (lf 16577454263) (lf 16577454263)) (node (lf 135254830145746) (lf 134150821412886) (lf 135254830145746) (lf 135254830145746)) (node (lf 1117028513516142774) (lf 792723697592205334) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 10182981046450943836164) (lf 1008906383028650038) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 516127) (lf 9298059828740921819182) (lf 516127) (lf 516127)) (node (lf 778327) (lf 1130538759554515012) (lf 778327) (lf 778327)) (node (lf 3260687) (lf 8781541988576371720240) (lf 3260687) (lf 3260687))) (node (node (lf 127005338427527) (lf 918820090991050768) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 9150548936441364922432) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798663) (lf 936826793187459080) (lf 7986798663) (lf 7986798663)) (lf 3547567)) (node (node (lf 61026049810471) (lf 8264852999531353325596) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027382927) (lf 85221546557452) (lf 14027382927) (lf 14027382927)) (node (lf 16040960209) (lf 1099005860212703240) (lf 16040960209) (lf 16040960209)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 89620666875920) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 9150404801462079504412) (lf 3288719405) (lf 3288719405)) (node (lf 15101206733) (lf 738675560569667598) (lf 15101206733) (lf 15101206733)) (node (lf 16577880275) (lf 7674638245168773726220) (lf 16577880275) (lf 16577880275))) (node (node (lf 112710479093893) (lf 1008913529518686238) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564861) (lf 7896017206044386557996) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 936839992360697894) (lf 680011) (lf 680011)) (node (lf 136905708437736) (lf 7305793448880598712356) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 85837127663780156267462668) (lf 1135014321366990912) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1630403) (lf 9298023803242437673012) (lf 1630403) (lf 1630403)) (node (lf 843811) (lf 1107999867945271376) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 8560226107782356140102) (lf 3440927) (lf 3440927))) (node (node (lf 1400875) (lf 918829986595848208) (lf 1400875) (lf 1400875)) (node (lf 1044949476249747652) (lf 9298122895628379537484) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 136904835915977) (lf 792724797103849480) (lf 136904835915977) (lf 136904835915977)) (lf 3211601))) (node (node (node (lf 872488965) (lf 112163272884240) (lf 872488965) (lf 872488965)) (node (lf 7717953587) (lf 9150503880653881835548) (lf 7717953587) (lf 7717953587)) (node (lf 48933972254741) (lf 90170355646484) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104933028083) (lf 792711602964168718) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 11745222795) (lf 963864884028997667) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 7822338316140471222316) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 1130512369932877872) (lf 1663131) (lf 1663131)) (node (lf 1024065) (lf 9076843009546522525732) (lf 1024065) (lf 1024065))) (node (node (lf 1581215) (lf 1135019267223158860) (lf 1581215) (lf 1581215)) (node (lf 125907571875973) (lf 7896071254737473241142) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315726437) (lf 1108013062084804712) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 9076897090125446414440) (lf 3375405) (lf 3375405))) (node (node (lf 90671650296583557193433100) (lf 900825483422728208) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 59928820162635) (lf 10402037768) (lf 59928820162635) (lf 59928820162635)) (node (lf 16980484331) (lf 1098975073886666760) (lf 16980484331) (lf 16980484331)) (lf 3440987))) (node (node (node (lf 4764803079) (lf 783712101566103580) (lf 4764803079) (lf 4764803079)) (node (lf 1098981675319574692) (lf 7084360459103108497438) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1761367) (lf 90170355646486) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 8560226076996030562318) (lf 2023543) (lf 2023543))) (node (node (lf 10035389090457605750796) (lf 1008901980485607470) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 16980091053) (lf 9150404811357684154414) (lf 16980091053) (lf 16980091053)) (node (lf 15101304989) (lf 1130517868833275972) (lf 15101304989) (lf 15101304989)) (node (lf 3482023) (lf 9076861025044543668262) (lf 3482023) (lf 3482023))) (node (node (lf 88255274414894044026257412) (lf 1117015860944044099) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023060679) (lf 9150485886046581620800) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 891789696731021320) (lf 16443547845) (lf 16443547845)) (lf 3506487)) (node (node (lf 130303739076749) (lf 1008922871206674448) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306155323533) (lf 127553751547912) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 1107994367903711240) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3178861))) (node (node (node (lf 1138699) (lf 1116999920441557020) (lf 1138699) (lf 1138699)) (node (lf 1107989974220161190) (lf 7896161313535881281566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 1130500274499485732) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 936845484885409814) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 47832447049751) (lf 900825483422752832) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292335) (lf 8265096203806836424750) (lf 12819292335) (lf 12819292335)) (node (lf 1843423) (lf 1044943975603830854) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8560226095687728234544) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981061849222) (lf 1134992876326060048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874309) (lf 9298276011418640646208) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 1098956382188716040) (lf 16577798375) (lf 16577798375)) (lf 3260741)) (node (node (lf 91277957943850287122169894) (lf 7084324429206577840156) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 792718755963994124) (lf 14966907023) (lf 14966907023)) (node (lf 15906709713) (lf 738667307118788620) (lf 15906709713) (lf 15906709713)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 94562496643088) (lf 1335429) (lf 1335429)) (node (lf 3288719377) (lf 7822284264148849655836) (lf 3288719377) (lf 3288719377)) (node (lf 1843409) (lf 882790748645785614) (lf 1843409) (lf 1843409)) (node (lf 2007157) (lf 7674728317161321299980) (lf 2007157) (lf 2007157))) (node (node (lf 918820095354028164) (lf 1135014319085289502) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 1810643) (lf 1044926383417786406) (lf 1810643) (lf 1810643)) (node (lf 2072701) (lf 891802892078989348) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 954873085252239432) (lf 1302559) (lf 1302559)) (node (lf 46734412161093) (lf 7896125296833490157620) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925349) (lf 129752774836312) (lf 1925349) (lf 1925349)) (node (lf 3227941) (lf 9076861042636729712710) (lf 3227941) (lf 3227941))) (node (node (lf 11745468587) (lf 1116988373152940048) (lf 11745468587) (lf 11745468587)) (node (lf 127557309112518) (lf 9150548947436481200212) (lf 127557309112518) (lf 127557309112518)) (node (lf 1117020816129425608) (lf 1044926379994693640) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391829))) (node (node (node (lf 1409392645) (lf 123151745310736) (lf 1409392645) (lf 1409392645)) (node (lf 8929043885775664726162) (lf 9150548916650155622428) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762089264516544363790356) (lf 107762541953044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104933028069) (lf 7674584203072756809742) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745353871) (lf 1116987276527599660) (lf 11745353871) (lf 11745353871)) (node (lf 4094074925) (lf 9298077842039919706156) (lf 4094074925) (lf 4094074925)) (node (lf 6510321741) (lf 1044931880975925296) (lf 6510321741) (lf 6510321741)) (node (lf 8389599297) (lf 792724799788285990) (lf 8389599297) (lf 8389599297))) (node (node (lf 1843393) (lf 963886881576763476) (lf 1843393) (lf 1843393)) (node (lf 8412670172896167502018) (lf 8265042165009354391606) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852630117) (lf 1099008061853302892) (lf 7852630117) (lf 7852630117)) (lf 3506477)) (node (node (lf 90673421238059478307602444) (lf 1008911876090232848) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162573) (lf 91269867290632) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639725) (lf 107758045659144) (lf 139104127639725) (lf 139104127639725)) (lf 3375457))) (node (node (node (lf 2617434119) (lf 864776894858919964) (lf 2617434119) (lf 2617434119)) (node (lf 11437512784544503578662) (lf 9297969747952281223198) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 65426780905495) (lf 138001863180310) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 9076861011850404134926) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 1135014320159031342) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 7822284274044454305838) (lf 4362592303) (lf 4362592303)) (node (lf 16980353229) (lf 1130531062973005892) (lf 16980353229) (lf 16980353229)) (node (lf 3227913) (lf 882802289893998640) (lf 3227913) (lf 3227913))) (node (node (lf 1026915284114751620) (lf 1135030259721961539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 8265060184905422045248) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 1107962482066030600) (lf 1892455) (lf 1892455)) (lf 3473723)) (node (node (lf 8707709976289488486540) (lf 1117010363385823248) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117504253868195217548) (lf 130852286480392) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958123) (lf 1098992666072973320) (lf 1958123) (lf 1958123)) (lf 3342701))) (node (node (node (lf 13624254603) (lf 774708756708950046) (lf 13624254603) (lf 13624254603)) (node (lf 16711688375) (lf 8265105202209998159902) (lf 16711688375) (lf 16711688375)) (node (lf 66526963769431) (lf 936838892849070116) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440393817) (lf 747687704002871332) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10256777044239291965446) (lf 954868685058244672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1581121) (lf 9150548926545760272430) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 1130534361642156102) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 7674737355146901635140) (lf 3277077) (lf 3277077))) (node (node (lf 7046750245) (lf 1008893184392282128) (lf 7046750245) (lf 7046750245)) (node (lf 57729259970569) (lf 7896161336625625464904) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 114354578161672) (lf 16040911047) (lf 16040911047)) (lf 3211591)) (node (node (lf 131403519221927) (lf 9150359765465805717532) (lf 131403519221927) (lf 131403519221927)) (node (lf 1071971074081079438) (lf 936825693675937804) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 130857723298000) (lf 792710503452557324) (lf 130857723298000) (lf 130857723298000)) (lf 3449251)))) (node (node (node (node (lf 1335431) (lf 100066497314832) (lf 1335431) (lf 1335431)) (node (lf 35737416605713) (lf 9298023790048298139676) (lf 35737416605713) (lf 35737416605713)) (node (lf 14430150867) (lf 85221681332238) (lf 14430150867) (lf 14430150867)) (node (lf 68727597867061) (lf 936825694213242892) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 918828892453707908) (lf 819749701120606252) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 2056383) (lf 7527136367765052981292) (lf 2056383) (lf 2056383)) (node (lf 1827027) (lf 1071947981182058534) (lf 1827027) (lf 1827027)) (node (lf 1139548161054703804) (lf 8707800041680603316260) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10551960982613777399822) (lf 1135017070347386952) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 97926090784102505085681668) (lf 9150539922645040398388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 138005084799064) (lf 1990887) (lf 1990887)) (node (lf 3211559) (lf 8707908152260916215888) (lf 3211559) (lf 3211559))) (node (node (lf 15771984011) (lf 954862082686615568) (lf 15771984011) (lf 15771984011)) (node (lf 5167996939) (lf 9150593984532266614870) (lf 5167996939) (lf 5167996939)) (node (lf 16040943787) (lf 1107976775717404680) (lf 16040943787) (lf 16040943787)) (lf 3408215))) (node (node (node (lf 11074117765) (lf 136352529055760) (lf 11074117765) (lf 11074117765)) (node (lf 11363464594523139899412) (lf 9298275991627431346204) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134704470319301) (lf 10402594836) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 9002758783581515202574) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 44531361898509) (lf 1135014320024813612) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107757) (lf 9150593961442522431532) (lf 8389107757) (lf 8389107757)) (node (lf 8389369941) (lf 1071953478740197424) (lf 8389369941) (lf 8389369941)) (node (lf 3195139) (lf 882796792335859750) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1117009263874179139) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 8265096208204882935862) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1130537662861443182) (lf 6778560549) (lf 6778560549)) (lf 3375413)) (node (node (lf 130303739125901) (lf 1008916274136809488) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827885064449117683724) (lf 107762541953032) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676909) (lf 1098986069003108360) (lf 15906676909) (lf 15906676909)) (lf 3162467))) (node (node (node (lf 13355835527) (lf 918820090991370268) (lf 13355835527) (lf 13355835527)) (node (lf 93696104730988573316399126) (lf 7822284265248361283614) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116164807) (lf 127553751547926) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775308983) (lf 792724797103849492) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 46731190509587) (lf 1008905279020490804) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228309023) (lf 9298023799943902789678) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 1130534361507938372) (lf 1826911) (lf 1826911)) (node (lf 3244301) (lf 7674737344151785357360) (lf 3244301) (lf 3244301))) (node (node (lf 3691372583) (lf 1135043458626453624) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 747675606019325960) (lf 7047274535) (lf 7047274535)) (lf 3408193)) (node (node (lf 61026184060971) (lf 1135043453861691408) (lf 61026184060971) (lf 61026184060971)) (node (lf 8707854109071898083468) (lf 135250333057032) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1958063) (lf 130849266401288) (lf 1958063) (lf 1958063)) (lf 3309935))) (node (node (node (lf 24740957888523) (lf 864780749256523806) (lf 24740957888523) (lf 24740957888523)) (node (lf 2040001) (lf 9298167906335885885470) (lf 2040001) (lf 2040001)) (node (lf 66526426865737) (lf 1062939682415673380) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131113) (lf 7305703376888051138596) (lf 8121131113) (lf 8121131113))) (node (node (lf 1286299) (lf 1008911876090257472) (lf 1286299) (lf 1286299)) (node (lf 1581245) (lf 9298276001523035996206) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517712) (lf 138002668650576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 8560226106682844512324) (lf 3375389) (lf 3375389))) (node (node (lf 3288637449) (lf 864785690750451728) (lf 3288637449) (lf 3288637449)) (node (lf 57730333745161) (lf 9298167929425630068808) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 114354578178056) (lf 15503777959) (lf 15503777959)) (lf 3342663)) (node (node (lf 131403384938639) (lf 8264925057125391384604) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 85221547114508) (lf 1712209) (lf 1712209)) (node (lf 130857454665904) (lf 7674584201973245181964) (lf 130857454665904) (lf 130857454665904)) (lf 3391869))))) (node (node (node (node (node (lf 155659) (lf 3359103) (lf 155659) (lf 155659)) (node (lf 8781505959783715618958) (lf 9150395794262824747036) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513254010118275088) (lf 1098963530625744908) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 16577896691) (lf 8560036924712169029644) (lf 16577896691) (lf 16577896691))) (node (node (lf 81000834017446539126980612) (lf 954849988058832926) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 516139) (lf 8264925065921484406828) (lf 516139) (lf 516139)) (node (lf 12691900407449987481672) (lf 882796796832153638) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 16712130805) (lf 8781442902787499622436) (lf 16712130805) (lf 16712130805))) (node (node (lf 10478020865789331144716) (lf 1116999922857476160) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 614467) (lf 7896071253637961613364) (lf 614467) (lf 614467)) (node (lf 942181) (lf 1071971070926241872) (lf 942181) (lf 942181)) (node (lf 3522845) (lf 8707908145663846449220) (lf 3522845) (lf 3522845))) (node (node (lf 1333122667527847972) (lf 1116987273641295888) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 128106595147973) (lf 9298113888429124780108) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 1062939679260966920) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457357))) (node (node (node (lf 1597587) (lf 109964249595920) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 7822338307344378200092) (lf 12953460909) (lf 12953460909)) (node (lf 16309182611) (lf 1130534357884059662) (lf 16309182611) (lf 16309182611)) (node (lf 112434676557187077582258228) (lf 1062926485121859596) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 9961448974183116652550) (lf 918841537910636588) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 2056347) (lf 9298023798844391161900) (lf 2056347) (lf 2056347)) (node (lf 2056403) (lf 882802294390292528) (lf 2056403) (lf 2056403)) (node (lf 1720439936224313406) (lf 1062939679261392932) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 999903581552459918) (lf 1008918479804039244) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840344261) (lf 9298276004821570879540) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990819) (lf 1130534363923857512) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 1108015258624950360) (lf 3457321) (lf 3457321))) (node (node (lf 59926672416805) (lf 1008906378532012048) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772246155) (lf 137998104625160) (lf 15772246155) (lf 15772246155)) (node (lf 13429788191944845590604) (lf 1044931877552914440) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3277145))) (node (node (node (lf 1006706695) (lf 774704902311346204) (lf 1006706695) (lf 1006706695)) (node (lf 16443154611) (lf 7084333437505344225310) (lf 16443154611) (lf 16443154611)) (node (lf 134154714497220) (lf 134150821412884) (lf 134154714497220) (lf 134154714497220)) (node (lf 9298276040563618513076) (lf 7674728318260832927758) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 44531361882121) (lf 954858784151855150) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058205) (lf 9150395804158429397038) (lf 12685058205) (lf 12685058205)) (node (lf 15101305045) (lf 891820488761327684) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 1107976775717814310) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 1008923977362178134) (lf 1466531) (lf 1466531)) (node (lf 14430052551) (lf 7822320312737077985344) (lf 14430052551) (lf 14430052551)) (node (lf 16443613413) (lf 747674506507681800) (lf 16443613413) (lf 16443613413)) (lf 3408183)) (node (node (lf 130304007577741) (lf 1008918473160097808) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 138002668584968) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127590573) (lf 1062958370958917640) (lf 139104127590573) (lf 139104127590573)) (lf 3178857))) (node (node (node (lf 1140924421) (lf 1008892084880957468) (lf 1140924421) (lf 1140924421)) (node (lf 16577388711) (lf 8265042151815214858270) (lf 16577388711) (lf 16577388711)) (node (lf 135254360342726) (lf 135250333057046) (lf 135254360342726) (lf 135254360342726)) (node (lf 1117028513516011702) (lf 936838887815544854) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10182981059645083369476) (lf 1008913531129298998) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953575607) (lf 7822338317239982850094) (lf 12953575607) (lf 12953575607)) (node (lf 6376054815) (lf 1130517868967493702) (lf 6376054815) (lf 6376054815)) (node (lf 3326223) (lf 9002902917461288992816) (lf 3326223) (lf 3326223))) (node (node (lf 819750800901554310) (lf 954848888546885648) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 9298122889031309770816) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798631) (lf 78071231266824) (lf 7986798631) (lf 7986798631)) (lf 3178821)) (node (node (lf 61026049810447) (lf 9150296715071022415900) (lf 61026049810447) (lf 61026049810447)) (node (lf 16040730767) (lf 738675560435449868) (lf 16040730767) (lf 16040730767)) (node (lf 16040927441) (lf 1108015258624950280) (lf 16040927441) (lf 16040927441)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 85766403489808) (lf 1106053) (lf 1106053)) (node (lf 35737416622125) (lf 9297978754052024352796) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712333) (lf 747682759824424974) (lf 1712333) (lf 1712333)) (node (lf 16577880243) (lf 792710506137124876) (lf 16577880243) (lf 16577880243))) (node (node (lf 112711552835717) (lf 1116979577060089886) (lf 112711552835717) (lf 112711552835717)) (node (lf 1548467) (lf 8264952087519248678956) (lf 1548467) (lf 1548467)) (node (lf 614427) (lf 1130517866820010022) (lf 614427) (lf 614427)) (node (lf 2072827) (lf 7674728330355460833316) (lf 2072827) (lf 2072827))) (node (node (lf 12684861581) (lf 918844280247222307) (lf 12684861581) (lf 12684861581)) (node (lf 1663171) (lf 7527172400960118521908) (lf 1663171) (lf 1663171)) (node (lf 942147) (lf 1130538760359821392) (lf 942147) (lf 942147)) (node (lf 3473695) (lf 8707800060372300988486) (lf 3473695) (lf 3473695))) (node (node (lf 3154485291) (lf 954858784151683088) (lf 3154485291) (lf 3154485291)) (node (lf 114362699792580) (lf 9150593979034708475980) (lf 114362699792580) (lf 114362699792580)) (node (lf 16712016101) (lf 882796790993436680) (lf 16712016101) (lf 16712016101)) (lf 3244369))) (node (node (node (lf 1409359877) (lf 116559171977232) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 9298077833243826683932) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610133) (lf 91269867290644) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905641320661) (lf 1107963581577740302) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938911367) (lf 1008900885470511148) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362575917) (lf 7896125292435443646508) (lf 4362575917) (lf 4362575917)) (node (lf 9224371956932425629850) (lf 936845489918836784) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 991329) (lf 9076861023945032040484) (lf 991329) (lf 991329))) (node (node (lf 1843359) (lf 1135019264605519939) (lf 1843359) (lf 1843359)) (node (lf 125908377247941) (lf 8265006136212335362102) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 1130538761970434152) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 9076870070726705397868) (lf 3391789) (lf 3391789))) (node (node (lf 90673421238059478307651620) (lf 918839882200645648) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59928551710733) (lf 16844488712) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726093) (lf 1107982273275625480) (lf 15906726093) (lf 15906726093)) (lf 3473755))) (node (node (node (lf 1543626759) (lf 810737553593761820) (lf 1543626759) (lf 1543626759)) (node (lf 1499191) (lf 7822230222052832739358) (lf 1499191) (lf 1499191)) (node (lf 65426915254343) (lf 91269867290646) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147479) (lf 9002947934765865107470) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389090457605750792) (lf 1008913530592428078) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16980091037) (lf 9297978763947629002798) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 107762542116932) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 9076897053841562697766) (lf 3514795) (lf 3514795))) (node (node (lf 99517413499013) (lf 1117015865977405536) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503909063) (lf 9298059838636526469184) (lf 15503909063) (lf 15503909063)) (node (lf 16443547813) (lf 936825693675814920) (lf 16443547813) (lf 16443547813)) (lf 3359035)) (node (node (lf 6936768500368374268044) (lf 1117009263874179088) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629957) (lf 138004279394312) (lf 130306960629957) (lf 130306960629957)) (node (lf 1957999) (lf 114355115524104) (lf 1957999) (lf 1957999)) (lf 3244397))) (node (node (node (lf 1006739467) (lf 1134996726765027356) (lf 1006739467) (lf 1006739467)) (node (lf 1499317) (lf 8265096195010743402526) (lf 1499317) (lf 1499317)) (node (lf 48934106603593) (lf 882795697320525860) (lf 48934106603593) (lf 48934106603593)) (node (lf 2039929) (lf 1108015258624950294) (lf 2039929) (lf 2039929))) (node (node (lf 10256632915856606773254) (lf 900827140743299136) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12819292319) (lf 9150539919346505515054) (lf 12819292319) (lf 12819292319)) (node (lf 1827031) (lf 1130531063107223622) (lf 1827031) (lf 1827031)) (node (lf 3490065) (lf 9076734929752535203888) (lf 3490065) (lf 3490065))) (node (node (lf 8486322024707295297670) (lf 774706000279355408) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 8265060189303468556360) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 91262015406088) (lf 15638257863) (lf 15638257863)) (lf 3293509)) (node (node (lf 97318524510375) (lf 7527046286976412385308) (lf 97318524510375) (lf 97318524510375)) (node (lf 16040648847) (lf 1130500272888872972) (lf 16040648847) (lf 16040648847)) (node (lf 15906709681) (lf 792710503452540940) (lf 15906709681) (lf 15906709681)) (lf 3277175)))) (node (node (node (node (lf 1597573) (lf 107213926793232) (lf 1597573) (lf 1597573)) (node (lf 35737416622097) (lf 7896071240443822080028) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027432137) (lf 1130511268139532302) (lf 14027432137) (lf 14027432137)) (node (lf 68727597867123) (lf 882782498684698636) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 918828891447050372) (lf 783720904101576748) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564851) (lf 8264961094718503436332) (lf 1564851) (lf 1564851)) (node (lf 1810635) (lf 1130531060959739942) (lf 1810635) (lf 1810635)) (node (lf 8389566573) (lf 8707755005684329529380) (lf 8389566573) (lf 8389566573))) (node (node (lf 34636696838159) (lf 963880284506996808) (lf 34636696838159) (lf 34636696838159)) (node (lf 55531042086981) (lf 8265060178308352278580) (lf 55531042086981) (lf 55531042086981)) (node (lf 1990885) (lf 138004547862616) (lf 1990885) (lf 1990885)) (node (lf 3309861) (lf 1044949469739286608) (lf 3309861) (lf 3309861))) (node (node (lf 11611234443) (lf 1135002771930857488) (lf 11611234443) (lf 11611234443)) (node (lf 127557309112516) (lf 9150593983432754987092) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 1062940778772611080) (lf 7449976939) (lf 7449976939)) (lf 3424597))) (node (node (node (lf 4630618117) (lf 123158389325840) (lf 4630618117) (lf 4630618117)) (node (lf 1482805) (lf 9298122869240100470812) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632852) (lf 138001863180308) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028053) (lf 8560027918612425900046) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 783713206178758790) (lf 1116987273641484332) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4094074909) (lf 7896161321232462676012) (lf 4094074909) (lf 4094074909)) (node (lf 8389402717) (lf 1130531061630828592) (lf 8389402717) (lf 8389402717)) (node (lf 8120967233) (lf 8560081975002093977638) (lf 8120967233) (lf 8120967233))) (node (node (lf 123158188507292) (lf 1008922871206674499) (lf 123158188507292) (lf 123158188507292)) (node (lf 7822338331541218279556) (lf 9298059833138968330294) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693637) (lf 1130537662727225452) (lf 7315693637) (lf 7315693637)) (lf 3359023)) (node (node (lf 97318390292645) (lf 1116998268757737488) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551661581) (lf 137999849668616) (lf 59928551661581) (lf 59928551661581)) (node (lf 130307900154029) (lf 1044942872669356040) (lf 130307900154029) (lf 130307900154029)) (lf 3408225))) (node (node (node (lf 4764917767) (lf 900805692213452828) (lf 4764917767) (lf 4764917767)) (node (lf 11437512784544503578646) (lf 8264961087021922041886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 103367511432038939215151174) (lf 138002668584982) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113038991888536552793096246) (lf 792723697592205332) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161436819) (lf 864790095440904244) (lf 14161436819) (lf 14161436819)) (node (lf 4362592287) (lf 7896071250339426730030) (lf 4362592287) (lf 4362592287)) (node (lf 14832738461) (lf 1062957274601717828) (lf 14832738461) (lf 14832738461)) (node (lf 3260681) (lf 8781532981377116962864) (lf 3260681) (lf 3260681))) (node (node (lf 1026919682161262724) (lf 1135030264486920288) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 9150503900445091135552) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 78066667864072) (lf 7449944167) (lf 7449944167)) (lf 3506491)) (node (node (lf 8707709974640019669132) (lf 1135024762163740688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 138004682096648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943791) (lf 1107999865461932040) (lf 16040943791) (lf 16040943791)) (lf 3162479))) (node (node (node (lf 7453250302387237781643) (lf 783715955963707422) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2039991) (lf 9150548917749667250206) (lf 2039991) (lf 2039991)) (node (lf 66526426882121) (lf 1130517866685792292) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147497) (lf 8707610890496253411364) (lf 8121147497) (lf 8121147497))) (node (node (lf 1269787) (lf 954868679756505152) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 9298122879135705120814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510338137) (lf 1130537660177088582) (lf 6510338137) (lf 6510338137)) (node (lf 3162391) (lf 891820484265033796) (lf 3162391) (lf 3162391))) (node (node (lf 3288653833) (lf 1116979577059786768) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 8265096218100487585864) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911015) (lf 5905743880) (lf 16040911015) (lf 16040911015)) (lf 3227975)) (node (node (lf 131403519221903) (lf 9297933718055750565916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159822) (lf 936833944040112140) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 130857723297968) (lf 6125057699778824273932) (lf 130857723297968) (lf 130857723297968)) (lf 3187075)))) (node (node (node (node (lf 1597575) (lf 105564055535632) (lf 1597575) (lf 1597575)) (node (lf 4362477585) (lf 7527172387765978988572) (lf 4362477585) (lf 4362477585)) (node (lf 16309199059) (lf 1044920335231418382) (lf 16309199059) (lf 16309199059)) (node (lf 66528306044981) (lf 8560226075896518934540) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1171471) (lf 864785697394393132) (lf 1171471) (lf 1171471)) (node (lf 1466539) (lf 7822284272944942678060) (lf 1466539) (lf 1466539)) (node (lf 1827019) (lf 1130534359494672422) (lf 1827019) (lf 1827019)) (node (lf 1139548161054572732) (lf 8781587017975575740452) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86441664369572064459407374) (lf 954875276826345507) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 97926681079912863791333380) (lf 8265105214304626065460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 138005219033176) (lf 1892547) (lf 1892547)) (node (lf 3260711) (lf 9076861048134287851600) (lf 3260711) (lf 3260711))) (node (node (lf 8633859947400709554314) (lf 1008905279020367888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1679563) (lf 9298167937122211463254) (lf 1679563) (lf 1679563)) (node (lf 9224444023324234301610) (lf 882802288551657480) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599))) (node (node (node (lf 13221601413) (lf 138549404860432) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950764785700) (lf 7084324430306089467934) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 134705007206597) (lf 16845045780) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 7231916388498450808846) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 26939175854089) (lf 810743601377476654) (lf 26939175854089) (lf 26939175854089)) (node (lf 8389107741) (lf 9298167914032467279916) (lf 8389107741) (lf 8389107741)) (node (lf 6241820701) (lf 1130534360165761072) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 891803991590617126) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1117009268907638868) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9150593966940080570422) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 1130538762373087342) (lf 15906709733) (lf 15906709733)) (lf 3391797)) (node (node (lf 103915728511141) (lf 1117002666804314128) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 138001863180296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484301) (lf 1107993268392067080) (lf 16980484301) (lf 16980484301)) (lf 3195235))) (node (node (node (lf 13356032135) (lf 918841536836894748) (lf 13356032135) (lf 13356032135)) (node (lf 12282388647) (lf 7896071241543333707806) (lf 12282388647) (lf 12282388647)) (node (lf 135804653068487) (lf 138004279394326) (lf 135804653068487) (lf 135804653068487)) (node (lf 135805995245751) (lf 1098969576328445972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 29139004465157) (lf 1008913530995081268) (lf 29139004465157) (lf 29139004465157)) (node (lf 516151) (lf 7822320302841473335342) (lf 516151) (lf 516151)) (node (lf 6510338135) (lf 1098986071620747332) (lf 6510338135) (lf 6510338135)) (node (lf 3162383) (lf 891809489148756016) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952352403462) (lf 783712100156669968) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933703852103) (lf 9150539929242110165056) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986864231) (lf 792711602964119560) (lf 7986864231) (lf 7986864231)) (lf 3440961)) (node (node (lf 26941189316623) (lf 6346391615862070296604) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415751) (lf 138005219033096) (lf 14027415751) (lf 14027415751)) (node (lf 16040943791) (lf 134148203937800) (lf 16040943791) (lf 16040943791)) (lf 3482023))) (node (node (node (lf 24740957921293) (lf 864777994370547742) (lf 24740957921293) (lf 24740957921293)) (node (lf 136352328237236) (lf 9298275992726942973982) (lf 136352328237236) (lf 136352328237236)) (node (lf 66526963769417) (lf 1071946881670430756) (lf 66526963769417) (lf 66526963769417)) (node (lf 8121131097) (lf 7674638258362913259556) (lf 8121131097) (lf 8121131097))) (node (node (lf 1302683) (lf 1008913531800387648) (lf 1302683) (lf 1302683)) (node (lf 12953559217) (lf 8264961099116549947444) (lf 12953559217) (lf 12953559217)) (node (lf 15101321425) (lf 1044949473161969744) (lf 15101321425) (lf 15101321425)) (node (lf 3391773) (lf 8707800059272789360708) (lf 3391773) (lf 3391773))) (node (node (lf 7046832165) (lf 900814488306286608) (lf 7046832165) (lf 7046832165)) (node (lf 99135164195684672269221896) (lf 9298276015816687157320) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1908841) (lf 792723697592205320) (lf 1908841) (lf 1908841)) (lf 3457353)) (node (node (lf 7010555477762724118670) (lf 9150368772665060474908) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395977) (lf 1044920335097200652) (lf 53331750395977) (lf 53331750395977)) (node (lf 129757943038128) (lf 738667310608580620) (lf 129757943038128) (lf 129757943038128)) (lf 3416479))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (node (lf 8781505959233624260750) (lf 7084369465202851627036) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513262256791060496) (lf 1107970729880502284) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16443662547) (lf 7231916387398939181068) (lf 16443662547) (lf 16443662547))) (node (node (lf 95118293049483) (lf 963857187447529502) (lf 95118293049483) (lf 95118293049483)) (node (lf 417835) (lf 9150368781461153497132) (lf 417835) (lf 417835)) (node (lf 761939) (lf 1130511269750145062) (lf 761939) (lf 761939)) (node (lf 16712130793) (lf 9002803831672416895012) (lf 16712130793) (lf 16712130793))) (node (node (lf 10478164998020038606868) (lf 1135012670153392192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 680003) (lf 8265006135112823734324) (lf 680003) (lf 680003)) (node (lf 827459) (lf 1130534362313244752) (lf 827459) (lf 827459)) (node (lf 3359007) (lf 9076861041537218084932) (lf 3359007) (lf 3359007))) (node (node (lf 1333122666856742920) (lf 1135001672419213328) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 128107132035271) (lf 8265105227498765598796) (lf 128107132035271) (lf 128107132035271)) (node (lf 16712016103) (lf 1098968476816801800) (lf 16712016103) (lf 16712016103)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 112161125400592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105564995961004) (lf 7896125283639350624284) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 1098963530759962638) (lf 1744981) (lf 1744981)) (node (lf 112434528969722038816768052) (lf 1107962482066653196) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 96217938911371) (lf 954857689941966892) (lf 96217938911371) (lf 96217938911371)) (node (lf 9224227824150015983770) (lf 7527172396562072010796) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1728667) (lf 1130511270421233712) (lf 1728667) (lf 1728667)) (node (lf 1024121) (lf 8707908128071660404772) (lf 1024121) (lf 1024121))) (node (node (lf 1302685) (lf 1117004865827602499) (lf 1302685) (lf 1302685)) (node (lf 125908377215173) (lf 7379562420672666271798) (lf 125908377215173) (lf 125908377215173)) (node (lf 8929278100447367282850) (lf 1099005862830047336) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3506473) (lf 1108019656671527000) (lf 3506473) (lf 3506473))) (node (node (lf 59926672416781) (lf 1116992771199516688) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679437) (lf 85221680726024) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 1062946276330831880) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))) (node (node (node (lf 1543577607) (lf 878296495806578716) (lf 1543577607) (lf 1543577607)) (node (lf 12685058213) (lf 8264925058224903012382) (lf 12685058213) (lf 12685058213)) (node (lf 1098999269653364932) (lf 138005084798996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150688575524852891828) (lf 9076689875064563744782) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 44533509398541) (lf 954870335063883822) (lf 44533509398541) (lf 44533509398541)) (node (lf 16980091061) (lf 7084369475098456277038) (lf 16980091061) (lf 16980091061)) (node (lf 15101305037) (lf 1130512371275055172) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935))) (node (node (lf 1351717) (lf 1117010368419266646) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 7896107289032050409536) (lf 15503794375) (lf 15503794375)) (node (lf 15906676933) (lf 792710503452475400) (lf 15906676933) (lf 15906676933)) (lf 3424567)) (node (node (lf 103915460010125) (lf 1117004865827602448) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 10402594824) (lf 130306155323589) (lf 130306155323589)) (node (lf 130307497500845) (lf 1071965570347876360) (lf 130307497500845) (lf 130307497500845)) (lf 3211625))) (node (node (node (lf 4899086345) (lf 1008913529384468508) (lf 4899086345) (lf 4899086345)) (node (lf 135801968418983) (lf 9298059819944828796958) (lf 135801968418983) (lf 135801968418983)) (node (lf 135254830145734) (lf 747687708499165220) (lf 135254830145734) (lf 135254830145734)) (node (lf 9150697582724241866934) (lf 90165859352598) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30238650327059) (lf 1116992774085738550) (lf 30238650327059) (lf 30238650327059)) (node (lf 12953575599) (lf 8265060175009817395246) (lf 12953575599) (lf 12953575599)) (node (lf 778271) (lf 108862053744710) (lf 778271) (lf 778271)) (node (lf 3375377) (lf 9076689893756261417008) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981531652258) (lf 1008892084880637968) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729259986953) (lf 9150593972437638709312) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 1044913185854963720) (lf 6912794663) (lf 6912794663)) (lf 3195205)) (node (node (lf 61026049777679) (lf 6420241642551826022428) (lf 61026049777679) (lf 61026049777679)) (node (lf 13624729743) (lf 747682759690207244) (lf 13624729743) (lf 13624729743)) (node (lf 16040927409) (lf 6493893502061884063756) (lf 16040927409) (lf 16040927409)) (lf 3162487)))) (node (node (node (node (lf 1138821) (lf 86865915133968) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 7379562406379015110684) (lf 26941189365777) (lf 26941189365777)) (node (lf 15101206729) (lf 1130494775464869902) (lf 15101206729) (lf 15101206729)) (node (lf 16309182643) (lf 8560081960708442816524) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552966797) (lf 1134996726899245086) (lf 112711552966797) (lf 112711552966797)) (node (lf 1548459) (lf 9150395803058917769260) (lf 1548459) (lf 1548459)) (node (lf 12765570287955020955674) (lf 91269867700262) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 2056435) (lf 882795692824231972) (lf 2056435) (lf 2056435))) (node (node (lf 14832345229) (lf 918844280247222339) (lf 14832345229) (lf 14832345229)) (node (lf 1728707) (lf 8265042163909842763828) (lf 1728707) (lf 1728707)) (node (lf 106994141370981130044981282) (lf 127553751547992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 1044943972181147718) (lf 3490079) (lf 3490079))) (node (node (lf 3154468875) (lf 963865983540641808) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747652) (lf 9298167931624653324364) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 936839987327189000) (lf 15638241481) (lf 15638241481)) (lf 3342673))) (node (node (node (lf 2483101701) (lf 116553870237712) (lf 2483101701) (lf 2483101701)) (node (lf 12282388627) (lf 8265096193911231774748) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 137999849668628) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576213) (lf 6125057700878335901710) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671480967) (lf 1008900880973979692) (lf 10671480967) (lf 10671480967)) (node (lf 4362575901) (lf 8265060173910305767468) (lf 4362575901) (lf 4362575901)) (node (lf 1810525) (lf 1130517867491098672) (lf 1810525) (lf 1810525)) (node (lf 991297) (lf 7231916401692590342182) (lf 991297) (lf 991297))) (node (node (lf 1581213) (lf 1135019269370642508) (lf 1581213) (lf 1581213)) (node (lf 117111747289221) (lf 9150449851752004452406) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258181) (lf 1071986464089030764) (lf 7047258181) (lf 7047258181)) (node (lf 3440941) (lf 9076897092324469669996) (lf 3440941) (lf 3440941))) (node (node (lf 90673421184014633310388236) (lf 954868679756480528) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 59928820162629) (lf 10402054152) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726061) (lf 891820483057057800) (lf 15906726061) (lf 15906726061)) (lf 3539291))) (node (node (node (lf 2617368583) (lf 819744752848519196) (lf 2617368583) (lf 2617368583)) (node (lf 65424633159703) (lf 8264952079822667284510) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 96767425511446) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147447) (lf 9076734911060837531662) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389090457605734408) (lf 1116988376039227438) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1564735) (lf 7379562416274619760686) (lf 1564735) (lf 1564735)) (node (lf 16980353237) (lf 138001863344196) (lf 16980353237) (lf 16980353237)) (node (lf 3178761) (lf 7305793455477668479024) (lf 3178761) (lf 3178761))) (node (node (lf 810742502000967812) (lf 1135030259721961507) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 14430036103) (lf 7822338327135587500096) (lf 14430036103) (lf 14430036103)) (node (lf 15369543845) (lf 76971719622664) (lf 15369543845) (lf 15369543845)) (lf 3391803)) (node (node (lf 8707709976289488486564) (lf 1135023662652096528) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886822541) (lf 129752774836232) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927727) (lf 1044949469739221000) (lf 7449927727) (lf 7449927727)) (lf 3260781))) (node (node (node (lf 9597722763) (lf 1134992876326379548) (lf 9597722763) (lf 9597722763)) (node (lf 16711606453) (lf 9150539910550412492830) (lf 16711606453) (lf 16711606453)) (node (lf 66526426882133) (lf 891802896575283236) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147509) (lf 6494001601647080685604) (lf 8121147509) (lf 8121147509))) (node (node (lf 10256777031044682629126) (lf 918839888039215168) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819226783) (lf 9298113871936450363438) (lf 12819226783) (lf 12819226783)) (node (lf 14967038111) (lf 1062958374113345606) (lf 14967038111) (lf 14967038111)) (node (lf 3178773) (lf 1044931877553242160) (lf 3178773) (lf 3178773))) (node (node (lf 3288653861) (lf 783713199668314128) (lf 3288653861) (lf 3288653861)) (node (lf 57730333745221) (lf 9150503904843137646664) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 96760244633608) (lf 15638257831) (lf 15638257831)) (lf 3342661)) (node (node (lf 105015240155303) (lf 7895981168451274506268) (lf 105015240155303) (lf 105015240155303)) (node (lf 1071978771065159878) (lf 882790748511567884) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 15906513073) (lf 936825693675880460) (lf 15906513073) (lf 15906513073)) (lf 3309943)))) (node (node (node (node (lf 1138823) (lf 95668450738192) (lf 1138823) (lf 1138823)) (node (lf 4362477613) (lf 8265006121918684200988) (lf 4362477613) (lf 4362477613)) (node (lf 15101206729) (lf 936833944174329870) (lf 15101206729) (lf 15101206729)) (node (lf 66528306159669) (lf 7674737324360576057356) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 918828892453707914) (lf 878297596391964716) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1564843) (lf 9150404810258172526636) (lf 1564843) (lf 1564843)) (node (lf 2056413) (lf 1062940781927301158) (lf 2056413) (lf 2056413)) (node (lf 14020088509751603462204) (lf 936838888352776228) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 10551816850382935736334) (lf 1008916280780783688) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 46734412128261) (lf 9150503893848021368884) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876163) (lf 138004682096728) (lf 1876163) (lf 1876163)) (node (lf 3326245) (lf 1062963868517204048) (lf 3326245) (lf 3326245))) (node (node (lf 15772000427) (lf 864790088797028368) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 9298167936022699835476) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 1071947978161569800) (lf 16040960235) (lf 16040960235)) (lf 3539285))) (node (node (node (lf 4630683653) (lf 136350381572112) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 9150593952646429409308) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726246480931749908) (lf 138001997414420) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 139104933028021) (lf 6494001589552452780046) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9346855575561) (lf 1116999921515298860) (lf 9346855575561) (lf 9346855575561)) (node (lf 8389107765) (lf 8265096202707324796972) (lf 8389107765) (lf 8389107765)) (node (lf 6510321693) (lf 1062946279485440048) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 9002803832771928522790) (lf 3162371) (lf 3162371))) (node (node (lf 303139) (lf 1008922877850550356) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 7896125297933001785398) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315693605) (lf 1108015261108060268) (lf 7315693605) (lf 7315693605)) (lf 3457327)) (node (node (lf 97318390292621) (lf 1135012667535654928) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 96767425511432) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 1062957271447273480) (lf 16980484325) (lf 16980484325)) (lf 3473761))) (node (node (node (lf 4765048839) (lf 900827138327379996) (lf 4765048839) (lf 4765048839)) (node (lf 11437512780695877238806) (lf 7379562407478526738462) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103367511432038939215151126) (lf 10402594838) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775538391) (lf 936838887815544852) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 115460667555987) (lf 864790088998453300) (lf 115460667555987) (lf 115460667555987)) (node (lf 532543) (lf 8265006131814288850990) (lf 532543) (lf 532543)) (node (lf 16980353181) (lf 1130533261996294212) (lf 16980353181) (lf 16980353181)) (node (lf 3326217) (lf 9002893910262034235440) (lf 3326217) (lf 3326217))) (node (node (lf 8412526040113556504708) (lf 1135043456478969976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 9298077853035035983936) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986815079) (lf 78066802081800) (lf 7986815079) (lf 7986815079)) (lf 3350935)) (node (node (lf 8707709976289488437388) (lf 1117015860944044048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898132620) (lf 134150821412872) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958119) (lf 127550328864776) (lf 1958119) (lf 1958119)) (lf 3211631))) (node (node (node (lf 1155085) (lf 810737553727979550) (lf 1155085) (lf 1155085)) (node (lf 1581237) (lf 9298122870339612098590) (lf 1581237) (lf 1581237)) (node (lf 53332287332425) (lf 90170356072484) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121147481) (lf 9002758795676143108132) (lf 8121147481) (lf 8121147481))) (node (node (lf 237595) (lf 963875879145463872) (lf 237595) (lf 237595)) (node (lf 1581247) (lf 9150593962542034059310) (lf 1581247) (lf 1581247)) (node (lf 6510321753) (lf 1130538759688732742) (lf 6510321753) (lf 6510321753)) (node (lf 3277079) (lf 8560181070686570725444) (lf 3277079) (lf 3277079))) (node (node (lf 7046832167) (lf 1134993975837704208) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 9298113886230101524552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781959) (lf 91262015422472) (lf 16577781959) (lf 16577781959)) (lf 3260743)) (node (node (lf 131403384971431) (lf 7084333436405832597532) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065127054) (lf 1130517865075179532) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1071986469257216176) (lf 6493992581253686394892) (lf 1071986469257216176) (lf 1071986469257216176)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 105557613084688) (lf 1204363) (lf 1204363)) (node (lf 106114751783085) (lf 7896107269240841109532) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916691) (lf 1130531059349127182) (lf 14295916691) (lf 14295916691)) (node (lf 66528305913909) (lf 8707800028486463782924) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 17043571204107) (lf 864785690951942188) (lf 17043571204107) (lf 17043571204107)) (node (lf 1466523) (lf 7896071249239915102252) (lf 1466523) (lf 1466523)) (node (lf 2056415) (lf 1098969578946330662) (lf 2056415) (lf 2056415)) (node (lf 1139548160517701820) (lf 9002947946860493013028) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12819095695) (lf 954875276826345539) (lf 12819095695) (lf 12819095695)) (node (lf 97926681115941660810297348) (lf 9150548929844295155764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 1062977065811017832) (lf 1990891) (lf 1990891)) (node (lf 3309863) (lf 1062977062656868440) (lf 3309863) (lf 3309863))) (node (node (lf 1417261) (lf 1116991671687872528) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 9298276023513268551766) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 891809487940616200) (lf 1941613) (lf 1941613)) (lf 3490135))) (node (node (node (lf 13221798021) (lf 138546787147792) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764785684) (lf 7527046288075924013086) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269653364932) (lf 127553751547924) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 139104664461493) (lf 7674638246268285353998) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 44531361898505) (lf 819750800632234030) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953559213) (lf 9298276000423524368428) (lf 12953559213) (lf 12953559213)) (node (lf 8389369933) (lf 1130537658700693552) (lf 8389369933) (lf 8389369933)) (node (lf 3260675) (lf 8560226090190170095654) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 1135023662652096579) (lf 1351843) (lf 1351843)) (node (lf 12027664485213765386246) (lf 9298167919530025418806) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 1130538762775740532) (lf 16443580645) (lf 16443580645)) (lf 3424565)) (node (node (lf 97318390243469) (lf 1135017065582231568) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 108862053597192) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484269) (lf 936857579513495560) (lf 16980484269) (lf 16980484269)) (lf 3228003))) (node (node (node (lf 108862792384647) (lf 954848888547205148) (lf 108862792384647) (lf 108862792384647)) (node (lf 16577388723) (lf 8265006123018195828766) (lf 16577388723) (lf 16577388723)) (node (lf 1108007568553951430) (lf 129752774836246) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 135805189939383) (lf 1098975073886666772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801187861) (lf 1135006073083625524) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228243487) (lf 8265042160611307880494) (lf 4228243487) (lf 4228243487)) (node (lf 794719) (lf 1130537660042870852) (lf 794719) (lf 794719)) (node (lf 3211535) (lf 8560181059691454447664) (lf 3211535) (lf 3211535))) (node (node (lf 100617059360903) (lf 864776894657298448) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874311) (lf 9298113881832055013440) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 882783596853706760) (lf 7449927751) (lf 7449927751)) (lf 3473729)) (node (node (lf 61026184060967) (lf 7084261378811794538524) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 698136016963354636) (lf 14027415695) (lf 14027415695)) (node (lf 16040911023) (lf 135247849783304) (lf 16040911023) (lf 16040911023)) (lf 3359091))) (node (node (node (lf 42333143965709) (lf 900806791725080606) (lf 42333143965709) (lf 42333143965709)) (node (lf 499763) (lf 7084333445201925619756) (lf 499763) (lf 499763)) (node (lf 12691792317210438565960) (lf 1107975678689460260) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 66528306077785) (lf 792723700276658212) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1269907) (lf 1116998268757737507) (lf 1269907) (lf 1269907)) (node (lf 1581233) (lf 7379562419573154644020) (lf 1581233) (lf 1581233)) (node (lf 15101305041) (lf 1130531063778312272) (lf 15101305041) (lf 15101305041)) (node (lf 3440925) (lf 1044942872669519940) (lf 3440925) (lf 3440925))) (node (node (lf 7046733833) (lf 918828887084204048) (lf 7046733833) (lf 7046733833)) (node (lf 99135754491495030974873608) (lf 7896161338824648720460) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 8121032807) (lf 882795691481792520) (lf 8121032807) (lf 8121032807)) (lf 3539273)) (node (node (lf 8781505959783715651750) (lf 7084360458003596869660) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388905489) (lf 1130531059214909452) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 8560027917512914272268) (lf 1990771) (lf 1990771)) (lf 3441021))))) (node (node (node (node (node (lf 548883) (lf 3506559) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 8264961085922410414108) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 85221680775182) (lf 14027432137) (lf 14027432137)) (node (lf 16443662515) (lf 7305703363693911605260) (lf 16443662515) (lf 16443662515))) (node (node (lf 95118293049477) (lf 1008893184392585246) (lf 95118293049477) (lf 95118293049477)) (node (lf 11584834534455200006170) (lf 7084360466799689891884) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 761931) (lf 1130512369261789222) (lf 761931) (lf 761931)) (node (lf 16712114409) (lf 9076590807967389319204) (lf 16712114409) (lf 16712114409))) (node (node (lf 10478164998020038606860) (lf 1135012667535679552) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1614019) (lf 9150449850652492824628) (lf 1614019) (lf 1614019)) (node (lf 942183) (lf 1130537660848177232) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 936857580050448454) (lf 3408159) (lf 3408159))) (node (node (lf 1333122667527831560) (lf 864786790262095888) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 128107132035269) (lf 9150548943038434689100) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 1107975676205760520) (lf 15638257865) (lf 15638257865)) (lf 3178833))) (node (node (node (lf 1089541) (lf 112155286855696) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 8265060165114212745244) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 10402054164) (lf 64327403610181) (lf 64327403610181)) (node (lf 112434676557187076642734132) (lf 9076861010750892507148) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671480971) (lf 954857684640227372) (lf 10671480971) (lf 10671480971)) (node (lf 1548349) (lf 8265042159511796252716) (lf 1548349) (lf 1548349)) (node (lf 2056395) (lf 891809493645049904) (lf 2056395) (lf 2056395)) (node (lf 1024097) (lf 9003056033251550101540) (lf 1024097) (lf 1024097))) (node (node (lf 12953313437) (lf 1117004870861127756) (lf 12953313437) (lf 12953313437)) (node (lf 117111478853765) (lf 7527136373262611120182) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876069) (lf 1130537662458789992) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 9076861061328427384936) (lf 3522857) (lf 3522857))) (node (node (lf 59926403915789) (lf 1135007169977434128) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 137998238859272) (lf 44535388921925) (lf 44535388921925)) (node (lf 13429720636300764741676) (lf 1071953475719790600) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391835))) (node (node (node (lf 2617319431) (lf 783715955829489692) (lf 2617319431) (lf 2617319431)) (node (lf 16443154597) (lf 9150368773764572102686) (lf 16443154597) (lf 16443154597)) (node (lf 134155184283844) (lf 135250333057044) (lf 134155184283844) (lf 134155184283844)) (node (lf 9298262528114529304756) (lf 936826793724870670) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44533509398537) (lf 1008901984982138926) (lf 44533509398537) (lf 44533509398537)) (node (lf 12684992669) (lf 8264961095818015064110) (lf 12684992669) (lf 12684992669)) (node (lf 16980386013) (lf 936856485035114564) (lf 16980386013) (lf 16980386013)) (node (lf 3449251) (lf 9003056034351061729318) (lf 3449251) (lf 3449251))) (node (node (lf 3557138469) (lf 1117015863829921888) (lf 3557138469) (lf 3557138469)) (node (lf 13490512007) (lf 8265042170506912530496) (lf 13490512007) (lf 13490512007)) (node (lf 15906676901) (lf 882782497342062600) (lf 15906676901) (lf 15906676901)) (lf 3473719)) (node (node (lf 130304812884133) (lf 1135019264605519888) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724033677) (lf 16845045768) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 1098987168514752520) (lf 139104127393965) (lf 139104127393965)) (lf 3309929))) (node (node (node (lf 9740205138888510980100) (lf 1116978477548462108) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135802505322663) (lf 8265060166213724373022) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951430) (lf 792723704772952100) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1117028512710705334) (lf 882802288551657494) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 47830836371475) (lf 1135007172595253302) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953575583) (lf 9150503890549486485550) (lf 12953575583) (lf 12953575583)) (node (lf 15101321431) (lf 138001997561926) (lf 15101321431) (lf 15101321431)) (node (lf 3408145) (lf 936845485422542896) (lf 3408145) (lf 3408145))) (node (node (lf 1035923583015338118) (lf 1116978477548142608) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 9298167925027583557696) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040927463) (lf 1062927584632881160) (lf 16040927463) (lf 16040927463)) (lf 3227973)) (node (node (lf 91276186993368266130636814) (lf 6715389547731715719196) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845511) (lf 1130494775330652172) (lf 16040845511) (lf 16040845511)) (node (lf 16040730801) (lf 7674485122781442850828) (lf 16040730801) (lf 16040730801)) (lf 3211639)))) (node (node (node (node (lf 1204357) (lf 94568939094032) (lf 1204357) (lf 1204357)) (node (lf 4362477615) (lf 7527136358968959959068) (lf 4362477615) (lf 4362477615)) (node (lf 1712329) (lf 792718756098211854) (lf 1712329) (lf 1712329)) (node (lf 9224480056519836713138) (lf 9076590794773249785868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 774704907278172292) (lf 1134993975838007326) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1548443) (lf 9297969755648862617644) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 137999850078246) (lf 1827037) (lf 1827037)) (node (lf 2056427) (lf 7674737337554715590692) (lf 2056427) (lf 2056427))) (node (node (lf 990895282651873420) (lf 918844288233209928) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 9298059832039456702516) (lf 1613893) (lf 1613893)) (node (lf 1892581) (lf 138004279394392) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1062958370959065158) (lf 3522847) (lf 3522847))) (node (node (lf 7181033515) (lf 1008901980485435408) (lf 7181033515) (lf 7181033515)) (node (lf 127556839325892) (lf 9298276018015710412876) (lf 127556839325892) (lf 127556839325892)) (node (lf 16712016073) (lf 91265370996744) (lf 16712016073) (lf 16712016073)) (lf 3375445))) (node (node (node (lf 4630585349) (lf 123156241842192) (lf 4630585349) (lf 4630585349)) (node (lf 16308953267) (lf 8265105201110486532124) (lf 16308953267) (lf 16308953267)) (node (lf 102762974726248130400632900) (lf 96767425511444) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576181) (lf 6493992582353198022670) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11745222791) (lf 1008913530458210348) (lf 11745222791) (lf 11745222791)) (node (lf 8389140541) (lf 9150503889449974857772) (lf 8389140541) (lf 8389140541)) (node (lf 6510321749) (lf 96767425839152) (lf 6510321749) (lf 6510321749)) (node (lf 794689) (lf 7674638259462424887334) (lf 794689) (lf 794689))) (node (node (lf 1843357) (lf 963886874261880867) (lf 1843357) (lf 1843357)) (node (lf 125907840311429) (lf 9298023804341949300790) (lf 125907840311429) (lf 125907840311429)) (node (lf 7047258149) (lf 1130534364192292972) (lf 7047258149) (lf 7047258149)) (lf 3457325)) (node (node (lf 90673421238059478307651596) (lf 963875879145439248) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388872717) (lf 90170355646472) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639757) (lf 936856480001851400) (lf 139104127639757) (lf 139104127639757)) (lf 3318163))) (node (node (node (lf 4764852231) (lf 864780749122306076) (lf 4764852231) (lf 4764852231)) (node (lf 11437260579116744491030) (lf 9150395795362336374814) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 65426915254295) (lf 107762541953046) (lf 65426915254295) (lf 65426915254295)) (node (lf 66528440148023) (lf 1107963581578280974) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 7527136368864564609070) (lf 4362592311) (lf 4362592311)) (node (lf 14832803997) (lf 1044942876092203076) (lf 14832803997) (lf 14832803997)) (node (lf 3211529) (lf 7674728336952530599984) (lf 3211529) (lf 3211529))) (node (node (lf 1026919682631049378) (lf 1135030262339436640) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 7896125303430559924288) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 1044912086343319560) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440955)) (node (node (lf 8707655931444491223180) (lf 1008923970718318608) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8707854109071898132676) (lf 138004547862536) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648378493627318318) (lf 1062963868517138440) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 3309933))) (node (node (node (lf 11476770955) (lf 1135014318951071772) (lf 11476770955) (lf 11476770955)) (node (lf 1581239) (lf 9298113863140357341214) (lf 1581239) (lf 1581239)) (node (lf 53332287348809) (lf 1130512369127571492) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528440393833) (lf 7674593222366639472676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10256777044238822162438) (lf 918839882200670272) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 864796144030826654) (lf 8265105211006091182126) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1826975) (lf 1130533262130511942) (lf 1826975) (lf 1826975)) (node (lf 3195157) (lf 9076861030542101807152) (lf 3195157) (lf 3195157))) (node (node (lf 2617548809) (lf 864777994168942608) (lf 2617548809) (lf 2617548809)) (node (lf 48933166948361) (lf 9298077857433082495048) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577847527) (lf 107756703088648) (lf 16577847527) (lf 16577847527)) (lf 3162439)) (node (node (lf 97318524477583) (lf 8264916049926136627228) (lf 97318524477583) (lf 97318524477583)) (node (lf 999913480043151502) (lf 1130512367516958732) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 15638077617) (lf 1098955282677137420) (lf 15638077617) (lf 15638077617)) (lf 3342711)))) (node (node (node (node (lf 1204359) (lf 98966985670672) (lf 1204359) (lf 1204359)) (node (lf 3288702993) (lf 9150449837458353291292) (lf 3288702993) (lf 3288702993)) (node (lf 5839167571) (lf 1130517865209397262) (lf 5839167571) (lf 5839167571)) (node (lf 68727597867093) (lf 8707754992490189996044) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7527046286980775231620) (lf 810742501865848876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1564827) (lf 7379562415175108132908) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 1130533259983028262) (lf 1810587) (lf 1810587)) (node (lf 1139548161054703836) (lf 8560226089090658467876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10551960982613777399830) (lf 1117002671837872200) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 97926681115943860034904130) (lf 8265096207105371308084) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1876131) (lf 134150821412952) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 1107999865461997648) (lf 3162407) (lf 3162407))) (node (node (lf 15772016811) (lf 900818886352863248) (lf 15772016811) (lf 15772016811)) (node (lf 7181279307) (lf 9298276022413756923988) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 1098969576328445960) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 4630814725) (lf 136347495456784) (lf 4630814725) (lf 4630814725)) (node (lf 64324987297813) (lf 9298167905236374257692) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 138002668584980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641205973) (lf 8560036925811680657422) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 26939175854093) (lf 1135001675037114412) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094009373) (lf 8265105209906579554348) (lf 4094009373) (lf 4094009373)) (node (lf 6241820749) (lf 1130533260654116912) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 319523) (lf 1117009263874179107) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 8265060179407863906358) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 1130538762238869612) (lf 7852564549) (lf 7852564549)) (lf 3506479)) (node (node (lf 130303739125925) (lf 918844280247222288) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344237589254090412032012) (lf 138000520839176) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906676941) (lf 1071964470836232200) (lf 15906676941) (lf 15906676941)) (lf 3514795))) (node (node (node (lf 11208351879) (lf 918823944650850332) (lf 11208351879) (lf 11208351879)) (node (lf 11437512784544503480342) (lf 7527136360068471586846) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 103367511432038389123694614) (lf 16845045782) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 136905775440087) (lf 1098968476816801812) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 29139004465171) (lf 1008905283517022260) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228309039) (lf 9150449847353957941294) (lf 4228309039) (lf 4228309039)) (node (lf 9298167940976408625308) (lf 1071964473856475204) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3195149) (lf 9076680886557006659632) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 1135043453861691459) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 7896161332227578953792) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 738668406630367240) (lf 7047274567) (lf 7047274567)) (lf 3375425)) (node (node (lf 1433647) (lf 1135030259721961488) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 138005084798984) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 129749620555784) (lf 16040911023) (lf 16040911023)) (lf 3285391))) (node (node (node (lf 15944059559947) (lf 819744752982736926) (lf 15944059559947) (lf 15944059559947)) (node (lf 2039989) (lf 9150593953745941037086) (lf 2039989) (lf 2039989)) (node (lf 66526963769429) (lf 1044925283906158628) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528440295513) (lf 7231916400593078714404) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 253979) (lf 1008911880586788928) (lf 253979) (lf 253979)) (node (lf 12953575601) (lf 9298167915131978907694) (lf 12953575601) (lf 12953575601)) (node (lf 6510288977) (lf 114359611883600) (lf 6510288977) (lf 6510288977)) (node (lf 3326231) (lf 936856480538820676) (lf 3326231) (lf 3326231))) (node (node (lf 7046750217) (lf 783720896249823248) (lf 7046750217) (lf 7046750217)) (node (lf 57729796874249) (lf 9150593976835685220424) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 96760244649992) (lf 16577781927) (lf 16577781927)) (lf 3293511)) (node (node (lf 131404458746023) (lf 7822203199355556839452) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770662473870) (lf 76971719745548) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 130857723101360) (lf 7305649320498383061004) (lf 130857723101360) (lf 130857723101360)) (lf 3375485)))) (node (node (node (node (lf 1335435) (lf 109955994902544) (lf 1335435) (lf 1335435)) (node (lf 11879702701) (lf 8265042150715703230492) (lf 11879702701) (lf 11879702701)) (node (lf 16309215443) (lf 1062934733740933134) (lf 16309215443) (lf 16309215443)) (node (lf 68727329169461) (lf 8781587004781436207116) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 25840603766799) (lf 900827139401121836) (lf 25840603766799) (lf 25840603766799)) (node (lf 1400987) (lf 8265006130714777223212) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 1130537658029604902) (lf 1826971) (lf 1826971)) (node (lf 9335178535360133824700) (lf 9076734923155465437220) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966579343) (lf 963882476215304259) (lf 14966579343) (lf 14966579343)) (node (lf 97926681115943859833552900) (lf 9150593965840568942644) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 1130533264412213352) (lf 1925315) (lf 1925315)) (node (lf 3326247) (lf 1099005860212703320) (lf 3326247) (lf 3326247))) (node (node (lf 26941055131685) (lf 1135006070465789968) (lf 26941055131685) (lf 26941055131685)) (node (lf 1925323) (lf 9298276029010826690656) (lf 1925323) (lf 1925323)) (node (lf 68726792478765) (lf 936845484885409800) (lf 68726792478765) (lf 68726792478765)) (lf 3178841))) (node (node (node (lf 107763146522757) (lf 711654507528044572) (lf 107763146522757) (lf 107763146522757)) (node (lf 11363716799950764670996) (lf 8264916051025648255006) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 120960574963908) (lf 138004279394324) (lf 120960574963908) (lf 120960574963908)) (node (lf 139104664330421) (lf 792711605648752654) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 44533509398543) (lf 900827139535339566) (lf 44533509398543) (lf 44533509398543)) (node (lf 16980123837) (lf 7084360467899201519662) (lf 16980123837) (lf 16980123837)) (node (lf 6241755165) (lf 1107982275759226928) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 1044926379995103270) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1135023667417153620) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 9298276005921082507318) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 639588113840177160) (lf 15638241477) (lf 15638241477)) (lf 3506485)) (node (node (lf 130304007577765) (lf 954875276826345488) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114897932) (lf 138001997414408) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15906480301) (lf 108857557303304) (lf 15906480301) (lf 15906480301)) (lf 3309923))) (node (node (node (lf 1140924423) (lf 963856087935901724) (lf 1140924423) (lf 1140924423)) (node (lf 12819292327) (lf 9150449838557864919070) (lf 12819292327) (lf 12819292327)) (node (lf 122060220809414) (lf 138004547862550) (lf 122060220809414) (lf 122060220809414)) (node (lf 1117028513516142806) (lf 1108015258624950292) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 10182836931262867980292) (lf 864791188510081078) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516143) (lf 9150485876150976970798) (lf 516143) (lf 516143)) (node (lf 6510338079) (lf 1107993270875504708) (lf 6510338079) (lf 6510338079)) (node (lf 3244303) (lf 8707755012281399296048) (lf 3244303) (lf 3244303))) (node (node (lf 127005875364007) (lf 900805692213133328) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453641) (lf 8265105220901695832128) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 891790796242665480) (lf 7449927719) (lf 7449927719)) (lf 3506497)) (node (node (lf 61026184060943) (lf 7526983236581629083676) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040730823) (lf 1130481581190922252) (lf 16040730823) (lf 16040730823)) (node (lf 16040960233) (lf 1062977062656868360) (lf 16040960233) (lf 16040960233)) (lf 3195253))) (node (node (node (lf 42334217707533) (lf 900827138461597726) (lf 42334217707533) (lf 42334217707533)) (node (lf 499755) (lf 7527055302971760164908) (lf 499755) (lf 499755)) (node (lf 12691900403601495457864) (lf 792724804284579878) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 8121032793) (lf 8560081973902582349860) (lf 8121032793) (lf 8121032793))) (node (node (lf 1269899) (lf 1116998271643877440) (lf 1269899) (lf 1269899)) (node (lf 565315) (lf 7527136372163099492404) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 1062963871671484496) (lf 123709958095056) (lf 123709958095056)) (node (lf 3473693) (lf 1062957271447437380) (lf 3473693) (lf 3473693))) (node (node (lf 7046832137) (lf 963864884028997648) (lf 7046832137) (lf 7046832137)) (node (lf 99135754527527676485877768) (lf 8265096220299510841420) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258185) (lf 936838887815544840) (lf 7047258185) (lf 7047258185)) (lf 3375437)) (node (node (lf 8781442908838841073806) (lf 7527082315773431414812) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750395921) (lf 1062934733606715404) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 6494001588452941152268) (lf 7986913395) (lf 7986913395)) (lf 3473789))))))
set_option maxRecDepth 524288 in
private def p26451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a6280fd01f203239bc7478e9f008e140c2808e952006112c3bb87af0fda40ac74f9033849a398a815ce950cea194a80fc5270a0215a481385911d3214c42998e9d1d16180c1c18e951d1e407c33050198a4e04fc2b681690b22092c8158e9f1cc64064745853320663a6280cc3831d2a4064747502b8ada40aa81cd0231d15099e024900284cb099413382a48c43188474b5015a07204fc2b69014a033158480c4621a06a188281cce6f02e640de2f58e7aa06b409c74f90338bbe4092813c5690bd639ec0b9902b1cdd404609f81688c4340443428e9f0c4239bc0b990271cf51b06360876aa0631fcc3f246218c4240442b5902f827e4052808c62120463a2c74a90111cc540b63678066a05704fc80b50238ad60e0c29f8590a023011417f802f00ce1b3c3fa8765202119967d980668c433a6474786210cc91f7e3508e9e8c4319ac0248e950d0a1a1c74f8e9d200617fc34987710fea1f7c80686208fb3164c3ec46659d1e19942b48e9f00923a54801901b8ede1fcc36690228ccb3a6474a901b1cde05cc73d866520533a7c813c5e5204b1a8474d4665a03639bc2b2901f026e0124332902380ce00ac72a5021a00a1982332c3010d9e1b543fa87550f761de480286650681407e1258e6320330124180844d20320d0280ec7711f7540162fe850d0bca401280dc049060204fc2b681691cc6092c1318e9f1fce114480cc76f0eea1fcc3eb86cd0dea019c00080ee8fb31ddc3d787158fb2173a232c56b0e2a0e0c74582ff005e119238ac309069e403438a501784c605a280ac27302d1403e80781dd1d35404e17f802f20230c742148e54a01f0fac71881db0bca39ea806c42b1ca9402e37587069f673ecc3b25009805e3fca803c7fb0f6613e2332c4490cc940162c98e9aa0070c042b0844b068140060f88f989fff35fc0bb80651cde016c74785570602398c0208e95089a0d043bb87af0f8e19fc2c14ffd873a166a0dac1c1036a0a927fdc2ff1d2a3954226842906820c747b187709ff3070c04983a5079a3a2c017831a9fef002c00a85291d3214b40e18e8b079a024a7facfab0f853fce17f853708cb109c18e433d86020cf2231c463093211927f8c41908c13fbe30185490a493fb6214831c9fd73fa407747b9860e1ee2076c301068203b47f4cfe30ee93f9e2b0845106813f9629e86870b211b7e3f486de9fc71f5c37a4f6180b63d827f0c4ed08c12a3e15782a905562a3a7efc13d007205327eec39b07dd1ffe3ff872f8fb61cba7edc6190c3a2d727ecc54d02a93f5e036808e9fab180c3214fd38c0615243214e1d80fe38727e8c06d01653f3e03680928ccf3d3c152860b0461198e33185190ccd05ae09f857702d50efe17283be9f9b0c1c26184c506711d163f8874488470c1c289842306723f2e2678440832707340ea819301213f2622f865e9f8f01b40484fc581fe03e40484fc38836183a7e0c7711f7f1fd43ef4fbd803214927ddc565067f0c0419f4fb9860201541a047e18fae1f827dbc13f0ae614927dac4e907dd354606280c71aa126667da899f0c2e26627dac6190c3a27327d9c7f50d9d3ec63b787f30d993ebe0c881fa8f271fc43c946098a4a1a3430484aa8e2704d438981489f5b0bfc18d4fab8fe61dba7d4c49709520f42302c68d0c093e9e17f852d06d20c6a302c60509553e9631f869a813313b40914095812a003404c4fa387fe0322243c63b0c5a14921dfc191043a08021dcc3b9090e0efa7d0c4550d8e1c2234ec4d10d393e7e345869b0d3a180c2a185248d77002435d86b89f3b14fc198443b8f461b4a21cc439087612aa7cdc4f102653e6609f856d02cd3e5e11782a49f2b0c241c2856b069d3e4e7998a2900fe27c27c5c3071f153e46183813d007a00927c7c41909553e3628d850f1f170ce420383369f1314fc2f84f878a8a0f2c1984f858a8a0f2c19c4c23899612aa3f1c7f50ddd1f4e3f987d28d831b043f14c21984630842554f838a9a00f419a4f818f5e1daa38ac44908fd1b1636287149eff0094039c0ff00e507b60f681eb05493dbe7b7831c8f471f5c3d14f7d898a0e6c20483d09eef0f847be47059eee1c127bec3df04013dee09f816a9ef302c41004f77900a1ec27bac4cb087d3dce09f857902d53dc63b386d98fd21b627b7c0e31edb1da47b5c7d70de11f2e3f487ca9ed3180c3204f678b7616fc55d4f658d161a727b1c7f50ec93d862bc81688f3b1f2c3f487668f2f20143cb479b8dd61eca395c7fb0e551b1e363879a8e931e743db87488e271dac3d787129ebf0af47a64f5d8eca1fd43d04f5b8e7a1fc437e4f598eca1fd43e247fd8e7a1fc43fe4f57832207f27aac50f0cc13d4e2b786609ea309a414d82049e9f05040a182a49e9b06440e84f4b8d160b242e3869e8d931b2437480c88df71d64375c7fb0df51b2e36586ea8e771fec39d4f4986160c342554821904620840124f45882e1152115c22b1e893d1e15782ad14413d160c882c105493d0e07a84c102091ee62a483368e2f1fcc38b46b78d6e1ee428647358fb61cd2399c8050e653d0620c84408ff31fec3fc4f3f8eae3cf640287049e77201c386c7b70e19200e40288029e731b2c3804f3781ea01ec0838f3581921b9e37d87fb0dcd3cce7998aaf00fa260a799c07b01022712798c59b053e12aa797c39f07d9) (q (ReplayFast.packedGroup 6 0x1a1c74e85ff0cd63a5422786530fd61f5c38d80df02b50dfe3b28d7e86fb08cc3f6433788b640f206fc0df201e3a5a0c2c3e90955000674b80df0ad639bc09f805b02d209cc06f8e970ad600041a883091cde016c1a784eb027e05a4131833b066e061439387610efa0dfc23084191fca3a741be84270a6e0bfc74f86710bfe059c0eb8591126e176429d8e9b1d32156c2c985cf0a1a1f543fa87ba866f3a5c06f856b00b604fc0b4826300020d44184834f09d63a54230836f0922128420c841f1d1614fc19b8f9d0a4a00ec1fa47e789961102001c00301451dae7e581328ecb3a5406f8e9700020dbc81c40058ab600121fac5ab07a90fc61f8849b07e91d2e29b842d0c49037e747800101be3a5238cc0a30db71fcc36d40f1834a14cc1d986f081bf0d8c6bf4063900a1d2c14340058b26194c3f387ef0fea1d543dd86f70a1a001407740019d2e018c02080df00b601647378e631afe38c409b87190cd61a143438e951d3e3a741268563089e17fc32987eb0fde1f5c3aa871b0da61bdc0ad80ef01e2000404f80668e3301647188d7f00b639bc2b580411d2a05cc73d90231d1640a417f85eb1d3214cc809876b0eca1fd43d787190f7e3fe23f6c0d10e2b10a401a80e281bf3a5c06f80628ddf10ac23f46b989d213fa076c6030cbd037e74780ed1cde15946bf80df0cd61a143438e951d3e3a74133844b0bfe1ddc3d787ed2066194a06fc0ed1cde01040058e6300ba3dbc6bf8e8f0aca0c0474a844d06821dd43eb86f50ee21fd4377813718e6395401580d101de05cc125824d1cf63a7c17e86b904f637e411985eb01be038c080842508561c547eb8fc71d3a070434e8f689edf35fc747856506023a54226901b06811c5629f853d20563a2a076c04100ae38c47318d7f1d1e3a542268f6f017639ec2f285eb1d363a6472a855d202a164c068877701da1ebc04f87149edf398c6bf8e95089a3954638c02b0fb31f6403347e58a020cfa3ecc6d50eaa1de419e406380c635fa3b7c5e507e5111e09f8f608887110c24884468e3f1b04312471d860e0cda379c0a30dbe1dca310c525032e174c10045058eca1fd402a901c80db1fcc37940639d2e188403680630a0a1a1c74e85310a6e3a6474590411bf2030481b450580da018c8118e8b0a6640d474c426589421172036c06d0cd63a3c0248e950d0a1a1c74f82651d391196183803b207d01b60368e6f1d1e012474a84651d3e400c22587751caa398c3eb80d1049a1bd407744658092018c2828501204e3a642988e9d0c06398c22683410eea1f5c37a8e630ad2395433080d1049603ba18dc1d70b9d01b6747806d1cf601243ec406d809205cc05d8e6f1c6204fc2b6816904c6410c74f406380c619ac74a86871d3a017c18d8e8f0d0a3a7c2b584651cf61c747378e630ac6113c126806c8e3b15ac09f900102d2398c74d824b089e156c036446582e640bc737431b8d0a3a7c3438e9d1d2a19ac132d00308961dbc3f9879f201a11fa130c39b07e501b62ff86530fce1f943fa87f30eca1e7c232406380be018c0368df9018202d48248e7b1c6239bc09b82fd04c2408c7458e9505fe0994125871d1d3e158c38f81d702b61c643fa87650bd60c6c1d98e988e3f0bfc2f58e9907660c6c3ce871e8e3b04dc81390131d321dac1d987af0f9e1c7438f81d703e6056c2af8e9a8e3f08942f2819d1d361bc62c985a684c301b46fc80c11cf6412473782fd026e018c02f8e8f0aca1ae481490270de2098235cc30104f608cc74a8e551cc6113406883410ee21fd435c86ef001201dc06f46f183ae159418081370496056c731871f0eaa1de41a0844d1d2909862b482fd044a098413d826505823a2c0e98307053605040ca8fef049109862b283010496398c74a8e55089a03447f5834080db01b473781731cf60984814426585fe09ec1198e951caa398c06884291edd098613290231d160bfc2b5806d1cde05cc73d806300be409c74c8e9520261dac3b487af0fae1efc38e86f118e23fe4718425d84ba09840da4ff9826e179474d855f03ca40140ad824b0cc131c674a90231d1604dc6398c7105fa3fe40eb81f31d36157c0ad824b04f608cc72a8e6301a210a40714ff985fa15ac7e88225023a06d412e87df8c161982132c06d00c6017c7478e6f0aca0c040b98e7b026e3a5472a8e6301a211347fd83411d161dc43ba803b0fea1f5c3dd87650d721bd400480ef00d2092c1268ff91d3e3a642b4902083d70344077406d80c6017c0368e7b20023a6c3ec830920463a2c3ef82ff20023a6c2b6813f02ce07ac0b48c7318e2409c1328e990382042c2c98095074a0c6c3b587af0f9e168c3498e9d0a7a180c7fe85248fb3400474d856d027e059c0eb8e8f206a40642ae87d880db15b409f81690496017c05d8e3104c6398c74f90431d1e3a54036844f0ec61fcc37980ef01a23952821c56d027e059c0fc8e9b0ab6075c81a90430fb31f6474c5049818202d473d8e31208f07bc7cc406d80da15ac1848e9520263a2c01d8383004a0d3c1f4904588421182821c561067d4106184853b00760e0c81fc3cd066940f622c84aaa07713ac255502b885a3a7280fc55d0b9d40668008e9b202b157419f46219d2e188480c901f202a3a6280fd0190a621a1c74e5019a03239bc0b98e7b203e408c74585eb0a66) (ReplayFast.packedGroup 6 0x71478d84051ca23fec793817702fe05f47648eef1d56015c0f7816302ce096c12f850f02a6054412281b305493fee7d885ef1ddd3ec66f18d371a6a05cc0bc8ec91d56015c7fb4405805202d420241c58aba012401480c303833ec419f40699e56378c69b8d35038a3aac0be816f02f200b47938ec91dde31cc2b68e5100d207040b4805b1e223fec20280bd1f093fee6f1835106be0d647fd440580864052034cde3038a3aac0b78ec902f23bbc0be8f271bc631cc7288043202e3f6408581d7011e02542f78069074a3c6c05e840509ee3c8a80bc56d1a6e34d40b48c7300b617bc1f841c59bc60714764817702e63bbc79381bd200d07167958de31a6e34d40e28eef02fe405c7938f1b0a8215b40a98277081e16420e2c1c5037a05447ef850f0a2209040b481ed002a05940cd825f0549405e6f18d371a6a031c0bf8f271fee010402d80571e22394472f835f0056405673d8fb19f62019a0e2c2450389404e2a58152a01f123c230500d85823d32803c54102a1401620c903a9fff132c1f44ffd88520c720e2c1c502993fee78d8f050a7e1eda7fcc44d06b60d027fbc56d0a8208ae808816702a608ac0a84fef8a9a054a7f6c54d02a13fae2268f229fd306f40a84fe781a201ac0188051860201441264fd985fa08927c2c5ef1e353a3e01a82ff01a200243f643d98e86094a1e9c3d309260f623f2c0351f091f762df85f48f5b3a3c1cd848f07d907e60fc87dc849b014c12647898bfe3fcc32987ad0ed1165e339858280df06e42cb806e8f0f00cc1d784030f121e1c7b18fab0fc91bce0278e7b03be1bca7e4c1970a493f0e24c84a107e53eee277812280df01bc0cd43a7874e1d4a7d3c7271f4b3d642c14f718a6601ac01981a501063dc47d64f9d875a3e9a745ce8b08053e1e214847e9f0b10a418c4f83898a13fa7b9c39b079d3dbe3d187749e6f400c2258f369ec3131c34b4f518faa1ae27a5c5290b053cde3ba87a309013cc6215848281cf039c35d47f180661fc274fc53706393a7673e844f1d0d3a6e27782eb0245101620280a28f1b14fc19a46e38ad21a142c84405880a1b8c3c64e9987e60e6c74bc07101213a562b4868101d93a3e1cd83d09d171e2c3b34c6f8bb2059a402cc6d18de12aa3fdc2e91ea11f963f28fac8feb1ad43b147f38ae20d3a3f8c3af1f4d1fae24c84a107dd1fa60f887dd8ae6059a3eac48f0fa900267b580088fb715e41a747d78ad60d3a3eac49307dd1f062bb8fc88f7f0adc79b4423801e108a3dec68f1e611ede18387d48f5f0c1c7f7478586023f9a3b0c68b1f49041607a8104822b03dc08a411981ee04620a4c1350291041e07a8106821303d4084410381ea040a18bc2ff062d0c6617f8318863f0bfc18f411b81ee046a08bc0f7022d056e09b815a86830c041a0472786da1c9a387c7610e1d1c0e3b087028eab1edc3c246c38eaa1b0a371c7550dc51b563aa86d48d7f1ebc35f47778f5e1dda3c1c7db0f051dee3ed877a8e471f6c39146e98fb61ba239ec7f10e791c863f887208ea31fec3a846bd8ff61af23c0c7fb0f01180640286008ea720143a94741900a1d023d6c7d70fd51e2e3f4878a8daf1fd436b46b58fe61ad2300c7dd0c0114363e0850c8f571efc28647a98f7a1432246c7ad09191e9e3d4848c8f4b1eac24647538f4a12323a8c7a709190a1e3a982868e9f1d3c143474d8ea20a1a35ec74d050d002635e80088d6b1ad400446bf8d7e0022361c6c3001139ee027901484cf0d8c1334e6f827a3f62731c68d1f85395602a8fba813303ec04c469d8d161a72718c3071f0d37e61838f849aff0c1c7ce40d581fa0352307c68d0c1d066e0a0819a82cf04fc0b34165827e0592087c0f9021d055609e815482a704f40a9414f827a053a0a8c13d02a1058e09f816286670c1c1994339860e0ce22cdc68f0b351a6e345869a8d331a2c34c46978d161a5a1a7c309069d08c60a18230829b04f40a6412381f6048a34fc68b0d3d0cd6183833486630c1c1984c7380ae411a638c05b1ee524de1838f828fdf13447a547d5878e0cd20eac0250a36059a0e7c1cf051a07523ddc49307e51c9e01a872688cb1514232422b85d208aa380c701050e1edc3a9445b84b60a921f4c39b07a903ae088833f1fd203aa028c6bb0ee100066bf80511afe00040bb8e6f08b6016c0028e9f07d239ec09f857902ce07c4812479183ae028a37ac13f04c615dc0b2445b9cc6116c72a456389de156e1cd83ec82d304fc0b4816704b607b222dc0011afe3a3c0bb8e6f027e0fa473d855b00ae116c74f82630aee158c0b2445b800235fc0bb8e6f00ae38c41b2845118e202d422d8df88ab735fc06880011d1e0d9418081771cde04fc1f48e7b000a3a7c7f384510eea1f5c37a80ef0496156c0b44005827e00123bec7b30ecb1fec3c8472785fe14b47f6471b822204ca37bc6fb05e50936180824c8b9f10b418ec2ff0639158e0f883f08ab7058c2b981ef07e1116e1f48e7b00023fdc7ff43f58aae0cfa1f4c00102fe35fa1bfc0a900490936226834081bf04fc1318f6080a301147314007a00e1e42002c577202d000673180df1cf63a5c1bf86851d3e0004126856300a21a1c74e85ff0cd63a5422786530fde1d5437b80ef000e17942f58e9b1d3214c400240df8002014474b837f0d0a3a7c2b18137049a))) (q (q (ReplayFast.packedGroup 6 0x41866328173175d417e82f817b02ea319282fcc7702da324282ec28f053e074482d80fd01fe325482e8025027a417a82ec28f053e074482d8c9520ba417e0b68c78a0bb14540a8505b895203f424b80ff027e0094183851507ae416c5ff905d02a231e282ec30719a6068445183af19fe05ec2f18d1ca0b7125c254830707ae416c0d188a320ba417c0bd8bfaa0bf125c254830707ae068c451905d17da0eb42f18bf2a0bb0c1c1d983b1198e05ec2f18ccea0b71454183905b034a228c1d9815118d54166147829f03a22fa407e80ff20b204fc012817b0a2a416e0a88be2a0b32fa40ba8be4912b03f407f88951126009282bc1a317c51d8626682c50ec14156123814ea0a7020408349bb88ea11dc4dd45ab8b5616dc2925051861a0c2422f504f89da1964230504d859613547528f650c5241223adc7450eb5412e20c843ea09316d42d48524a08f18bc31e8524a08714642878644893712d4820427f842e019406641b18942126c23041ad836209fc0d6426188160982820c2b700f6041a81dcef91b9a0d647845015899e18cc752c2cb0d3539ce26a90149b070aac105903a8407360c75281771ce507fe101829503fd40fe2758460a07b082481dc18b035d40e62dd83ce8e731d0439c50378aee059281ac61f0479035621080d4a0670afc7b2502f8922118279dc4e505c2194479d502b80ae058a1d0c44707e108fe1588147047d01ce1d08072a053151c0a84f3b81d21a8c79d811a8357018c39481aaa04f151c0a747fd8ffa08ea812c28504754086113823aa03b152c2a3869ea03716a47cf50198b4212f434a501585963d927fdc73d0e593fce31a869a9fd716e42d685249f0b0b247c24fb189360f527d1c5450e393e6625083d49f2b1d143844f85898e3c427bfc54906693cc62b981649e5b015c1004f2b883a0352759c16f1d651e5638187949e4f072c2a381529e47106422f4f1b82b20942788c5bd1ec91d3611381590e9a1cd40f44f058c0a1912780c793085d3bbe188846b1e013b2617282009d57089c0314e5f9cbe0eda74fc2b1096e0204735c0dd0211397e3c186fe90031d544004e518a96053a713c541029d378e03f809f041a04647d18d378dd21c2a3dbc67d0ddd039e2168e9e808f039c02381f90f6e3b220fcc05703f11ede0238de302ee05cc3db8f2698df018c39481ae8f3300ac1b78ffc81cf378c0738ec90f3205dc79347198a9a1c623ccc0470f321ede2f28eee8f33039c76481731bc51b3e00581528b331e64229425b80760cca075c54d007a0ce2073ce5101ce3bbc023857304b63c9c2f18f1b18de39ac0758de30176010c005805b1e220d7c0bc8eab0a82054c0338e5f0466091c36786d101a23cb43f1878b01c6100c212842d074a0ce4782425b82fe378a073c0470ae6378c69b8d3503e2059c0b2801500161794793817d1d56097c12d8fb1054a06cc2cc819a8143019c36786cd1f561b6c19f833d0142142407345118a3a14443224791848e054a38cc03d0e391b8610385f48da714fc1c3803b0f6d173e3c187a48abf14fc798418587ca06120b4c78b0da103ae6f1802b1cbd033e1ac833e80d30e742cd40618ad60e0c7f240479e56378c030802700d23c9c06780471c4e00ec01c8f051d56397c0b781790a723b247778c731ca2010c2f78f1b017a019c3678f631ffa3c8a067c0eb019e3bba075cde302f23aac01e8f0506de3c8a023c0691e4e009c0058de3008e3bbc0b9817901823b24755856d007a40447358f051cbe092c02280d100ce1b34368806d0f1603bc22480eb1e363e547f58f1081d7378c06083af0805011e0348f27004e002c6f180eb1d9205bc755803d1e0a397c2e780eb1d9205a4788855f1bc6011c0e045cf9bc6030c7c241699bc605a406180b51e360f8472841699bc6011c03386cf0d9a3d8c36d81691ca20f8478d83af0fca3c8a0b4cde3008e01ac0f280a281d7378c6398f991ca2075c021806b016a019c38c86cc80d3009c005800d1bc605dc2a9817f02fa3b247778eab007a00e47828e5f1c4e0dc40348f111cd6378c02480d1080a39440f781630166092c07540698a5a378c1b8817d1d5605fc77781771d9234dc69a90190af239440b48043016a06ec1228067029e1b3c2a58f630b9e3cb2030cf2b1bc634dc69a80691c4e1b4c0308eab0dc23c9c0bb817f06ca3b247778ff31e211b860308eab0a82054c0a883511bc6033c777900d02e63b242b6859104da0592067cf231bc60dd47c240619bc6018403283511c4e34dc69a817d02de05e47938ec91dde04fc2b68c731ca239ac03587911e220c2402d844702d2059c3eb824b051a075c22484eb01461b847f180ef08c2033c2508f7e8f23378c1b18f228da7378c0148d371a6a405478886d31ca2010c05a80670d9e1b3436b86db0f223c9c0bb817f02fa3b247778eab1fe7016c2bc81691f6306ec122814c8f23378c05a806b00863ec4755816f1d92016c3c88f989f63378c0148d371a6a15040a8819d01060e947988f05075e3c6c2f78eef02e63b2402d8ff69e630e0c19a46d39bc600a480c8f271f623fec7778f1b18e6030c764816f008e3aac03385410d9e1b4c0a98f630f46091c72f8f2d1fe619ac79184f71e613fce8118f051fe63c8a80cc0591bc605dc0bf8ec91dde07bc80bc57902cd40566f18d371a6a) (ReplayFast.packedGroup 6 0x32c429780fd093e03fc82880250f9304f409f8c6702e231fa297ccaf03d632c424f84a50f9231fc0028cbf189a1184297835106c21f6c653452f889e19dc5da852f01fa03fc0be8c671f22328c61787991eba3e1a36cc35106da0dcc6518cab0a8a1b623e4c17717691ef60be8c668a5f14b42978ca3007a319a38ac0451899114622889448db30f1419a41eb97d212a407e849701fe07ac36c8025060e328c1938cab07a20ebc6578cab093e125c27f84f712451c46319869a8db32ed409e8c67027e05bc63f41eb80c217a40f58ca3176a32bc1b78011002601845f48cab1f520ebc36c85df0e2232e46558caf051e127c24b858f09fe13dc5c586a10d4a32fc80d8b8c8e2332ac657849f092e13fc27b8b6a8db312a424f85670ad60fb2193c5e900c107ae01e8c67176a30bc24f84a502de31fc002856d202232fc626824b008a32bc230844f03d63f8c3ba8267194e03c61c187d680c30a7c14781d11026018465a8be901e2328c5da8c2f195e00f463381a701f2127c252817d02de0c9c6588c7f000a15b465f8461189a404422789ed156603741358a88864f2ed401e8c67092e1294193844102fa05bc6588c7f0ada3f92078c06117d232d425480f9092e129418783b307ae03c46178caf087e10a4511807b137d03c624b84a9061e0f5c0308be9196a0ecc147829f03a230bc1878497094a1f24657406180c22f34030828f053e07444098011002603c40bf8d1c81e305e40788c788c430dbc68840f18a8212a414f829702e632542b6816701e214942cd81f90c4114d6119871480c3204c03087bd1742225429a83b31816178c53f45358f7a0184409828f053e07445d0889512fa0f7c5de8bc5034a009c64c8c0b175214d438886d90f9e020e03580b7010532662548497061e0d541eb8aa492fb204c3de8ba1112a12a424b8c99061e0ecc1eb897c9933302c5dc838714ff05ec5e4497d80c21ef4147829f03a22e8444a81a507c62e9405b897c912b2f140d2828f053e0744254849f092e0f545e083b109fe13dc55647cf87c62e9229ac535028a06940a4906102f608dc2b98bc91fca2f523e4c43f08522aa23dec7bd00c21f240bf8bfb0ace2fec409801100260a3c14f81d1052e05cc0bc8be517c61f3c0b385410a3a18823e4c17303f22f923dec06110261ef43e48a7f112a05fc1f18c1a912b05fc44a8ccf007a2aae0bc8c76912b03041ac889494ff0f7c0bf8ce88f9317ec3dec1790f7a41840d2828f053e074425480fd092e129407f8f910a820f5c82a844502e6320c6158c9d076610b455447bd80c2159c06081a510260a3c14f81d102ce1f242e987bc912b0ecc7b847c98bc60a3c14f81d10952125c1ea8001076225f23dec0130a823edc078c29d094a001464c406190260044009828f053e0744254849f052e125c14e84a50f7a22540fe87c902f205fc3e7806118f603c469047cf853a12945f18bfb01e315042b68005198d018624b84a91026127c25287bd053e0a5c44a81fd0f9205e40bf806107ae0804013801100260a3c0e880c101e21f3c1d98a7e8f9f06944be40f19556333c29980f107660d643e78f811f592aae0d2856d053a12940028aab0a82331e2928c99a0aa183a555c49f067612942338c6b189231f41d98451155501860088013053a129401e8be318ee15b429f80050a4a183c7f2806106a20e1c63681c500011f2614f8297112a07f424b849f095212943de88130022004c14e87c9061e302c0bd8bc90ada14fc00285250c1e3f94030838707d91f265d081a5051e0a7c0e8889517a2164c0eb84a9092e0f5c5dc80f107661f243e9897d203e308614f829717422ef40628f771781302e5dc803d175d29fe66183e1198d225644a8a7f175e41840bf81670ada31da53fc89520c205e40bd81670ada2f22451c04503d5225624b84a901fe03f47c883d7051e0a7c0e88895174205cc5f281670ada05fc5fd4895834a22541d98a7f042225f244acbb902e6320c0b3856d02fe333a422c3791995204e147829f03a2418c82d828f053e074407e8297092e03fc82e8c991842228c44a81fd027e00946058813180241645fd8f6511721a843528693180a22d43408c02902703e440988449817308407c884517fe204e03e8812912b308444a41d5827e075244ac89520ce12a407e849f01fe302c09f802506120fda610cc2120ae2ffa64cd05d20b60a3c14f81d1095203f414b849701fe0f5c1838025027e07f48338c0b112a308482f8bfe984306840d28c789817302c0ef81db1931302e254849f092e129460581dd1841419e07f80fb0165417682d828f053e074425480fd052e125c07f80fb196a2fa465c8c6720ce069c1eb8307004a04fc0fe8c7f112a07940598c0ea0b70a3c14f81d1095203f424b80ff20b632d45f4905d18ce419c1ea83d7060e009409f8c7f02e2178c658506798ce069c07e80ff11460ecc6518307004a04fc63f906582de2ed282ec28f053e0744831505b851e0a7c0e8905b20b9417e5f28bdd17c6076c0d18894a0b7416c254849720ce418c82f85e307aa4192831c0fd01fe418a833cbe502da05d45f1900717f5419607e80ff034a228c66383b11f2232240b68000a0c7054409e85150049228e07e80ff1142228c0124cc7998e0ec41d68bec998f2fcc1d98cc6a0c341840b681791761)) (q (ReplayFast.packedGroup 6 0x38e254849f18e640041fb40a181c60282585c55d0aca15846968c951a6a07c437a476f81fa03fc09f805b00490286050849f09520fe41f740e3979a02840718c7907f212a424f817902de32d464a805b0fd20fca050c0a117aa32d40718c7907f22c2c5e680570edd2c2e254849f01fe03ec05981f307d902860508bff07f22f5465a8b0b01fe03ec02c821f01652f5607180a117fe0fe414f828f040e0734585c4a901f2125c07f8095011e00ec1e74a8982e62f324e0c09b07dd038e5e680e3192a02845ff83f9138206f40b98cb481c70fe4254849f01c6015c5444ae3805e091c6208d310cca039a4e0c039095203e424b80ff012e3fb41e740e381422ffc07f803907f2125c25480fd1f220f3c7e240a187f201d40508c1f01c6325402b89c100c1038e5e68173196a0fe417e80e2956705f468e49c183de015c3f489c08edf05bc64a40a1979a026c1fc84a900ea127c3b780a100f22a2602d83ee8143026c1fc84a9093e0fcc3b78029017201ac54481f1008625ec6768c5d06020282552c79108812a261ba8d108edf325404d83f90952127c50d81730ede32d250ec4e50231286e64a81771a392706254849f12f60fb24dbc5831eb21fc24bfc1df13621f2635689d483bf1abc35589b2806303e407d897f0062077c03c80590f9126366588365194d00c601880f901f625fe208813292f7016c80b48c38eb20bca409cc7b02fa348229acf3312cd14be2978535016a02e45e04535974202f45f9452f974a2f740618c14806300c40efc5e101c703e424f849701f613fc099407780ee31fc0bf8c9080ef05cc0bb8cb0806312a424f83f2801301e4005829f051e00245d28057006201dc0e881df176901de018807900122e9402c84a9093e177c2f483ec806301e40048ba500ae2ec40188bb480132ed403c8077177a016c5d88009006305d45e44009976a01e403b8bbd00b60a5c04d829f03f62ec40ed8137175a2e84035804100160a3c297853b03be072c0a98233092e12941238bc5175211045ea842b01a200c4461800901c514be5da807900ee2ef402d829f00160a3c0e881dfa00e418203bcbc50676026c254849f07de2eb4226849f094a0cec22f8ba1176a014414f828f00ee077c5e885e10a5d01de5d6849f094a0cec22f809b053e0a5c03b82010bc211345d08bb500a20a7c147852f83a22f340d2897e80ef2eb4226849f094a0cec22f898d00a3014403b80b701762e8203bc05100f201dc5d08bdd00ae05cc5f2407780a203045d28051018201e402b80c517822ec4028807900160a7c147906102ea2f2480385e903a1014603c8be900a2303c05a8bb480a3010400580f9093e129402c8057176a329c63f8c4d018600a409b8565195614bc657845f06c6113450e807700a20344617452f995e0d442b2824d0ee21f8c0bb816f1962319c6178541070e054c068853519450c9e0bd800083d70c241f641c1936e257c040897a82d31764059407983d60704030852f02d201e4254849f0bbe0fb203cc4a901fa03e424b80ff17f62f2467d8ce90052204c1af830100920c9c4e081a118ee3e441e8838d199e286c4858079187a40b47b186bb01b20c624e0cbfb179233ec6748813064e01241af8029095203f407c849701fe05e463b813d1f220f441c68ccf14362a944878025029630f458580dd00ce3ecc18c432781fa03fc1d78a89199d05a629781eb01fa03fc4e08bc9151207ac29781c1138233ec5e4881317f603fc07e8309064e04fc0128027199e0dac1d7816918b1270603085df01fe03f41848327027e0094013833b038207ac254849f092e129455983d1202e001423087d715c6204c4e08d030d4234224e0c9c119ae1a8466f49c1893e129423083511382301463183af02d30114201816900cd27064e083af0d4230024e0c9c10c96163c4e24ae3893e129423084a9092e0f445d08bc117722eb46108bc517b20ebc22789c09567018429d832707061f6c24f84a50dc611823f2c6a117b10c9e3f28bb103822f045d0832700c207ac254829f01fa0a5c24b84a501fe41847c883d117722ea421f8bc5075e10a42ef81fd17a2077457147e5838207ac07e80ff102605cc8308be519123e440148ab3190630ac64683af0fca1db436a8c4b008a019a559cc8906d6320a4f6c6290d350c9e29781eb179205cc64841c183d614bc1938bc903820a7c4f6829707c208040b99017192107062978327179207ac5fd89ed01fa03fc5448d2119d215745e480c10052333c1ac804903812a267c88aaa94ff039c8048c3893db178403049bf8026149244ac89506b20dbc672489599860d8c665452f80c222542f0852e912b2254297c52f137e2f041b98bc4937f0de41bb8cf6912b07ac0bf88950f9e07aa4becbbd06c22f1244ac52f03d60a7c07e829701fe3e4444a8bb906ae2ef41f0820102ea405c5d84945810225da44ac0ff01fa3e44422c371108914be0f5817f0a5d147628e85c89027031c0608bf28a5f14bc5e247c98952127c1f646f380d602dc379452f83d603f407f852f0f922ee47c887cf82f62eba3e4c17f03d514be0f5867f0a5d1b6602483408a5f05fc2968175176214bc3938ba88a5f00145ec85551f4907ae3e781eb19620184657852f0db2313407e80ff0f9200941838309194e0e3c22689128f931f2465847cf83d6) (ReplayFast.packedGroup 6 0x2ec2a3804300f22fec00d800b005201ac7db815302a2091c0ce8c3d0c1e034437a81d701461b7436f86d70d761dcc36880830a12033c03383a5199e0d4449b4031805a26346538cb10e2a05f42ab8c67067e010c3bc805117d21b540148066805b00b4021853b00f2002c0a98275005a00c4021c039014100b601680430bbe2f4402287e4808700b402185df008a31ec3508c7c808705e42ef8043008b0a7c14b86f51e5a0012021ccbf0bbe1a8465c402da0c231fc8328c66800701042f58002804f00f403040038082000c0a2854700c206fc82a8027007a053c119802d0086302c5e48bc5175214b41b68ffd0ed23dac3f68bac808701140218c5902ee312a022cd0d02ee3232021c043187a3494667853701c9010e0bb8845185632740718c82805b01040018547037e053c119905500c200f42218027001600e40a28207093e1294022800508c200b40778043183630646038c2518222114071c0e3201103be62c8c4f184e31546318c610cee14b43cc84290bfe1c7a025c7e10c49010e021804b1a1a332c5fc8d17108a02d43328a7e8097012c2278d2919be311c29680e58f32038e7b687ec809703cc07c80fb009604e409d88a910be221415b81130355012e0718c4700963012071c043088603ec0718c3d188630c45f088450aaa19dc80484270f120bfc035876d14d2039436140e380962fec6018bed108a19dc80485ff0d81012e02180b500d63a3c6678cdb108a1edc21d8066805b127c2528461004e302c5e28ba917422eb45d28bd905fe1fb421480d100d6012c22786ed125e1ad2001c62100062ebc5e48135175a01145d2804b178a00b400287e917b21a845e8404580ae0f1a016c00b00b6038c5de897d1742155c7f38ba8800718843c881f10006002c02b87f5005a02d40718bfa805b18843c881f11a1a000c02d8ce9089a0d8c63b802d008a1f62001c6210f2207c463b802d1a1a011424f84a5000a34a423081c300061b34033835106c61f6c6744003889e01147d586db00da099c674897b088e075c0f7824b0fea000c07741c38c421e440f880f9078e1fd405a80bd17f633ec0e183c9012907c60be8c750c4207c41bc84a9093e129436c800b007600143f48be308c2204c2028c6d12f61f6c0f7838107e5101620283c718111b66022817d18ea18840f88c2900560c1c1bc813f095203f424f8497094a03fc3b78025100a015c2ab87f5049a1de436a8067016a038c5f141f182fa31d43108c6b18520de40be84a9093e125c252872708521d8c3b48fab0f461b6463e80050dea016c02b81f1100a1fd473d88128db30de433b847f089e3122071c0f901fe038a310c6d90c422f22360c6c10e951fd660d817d18111e4662c817d18911b6636c8c9102de31da36cc17702fa3192310cbb102e22eba1e3c0ff01f607bc05940e38386023a050c54703920542030c1bf205101065e68d11014233b40718cd300c231e429c804106a231742268179196a2c2c36c87711ec61e6462040a180c231e402080a119fe0e14559406181c6334c0208351014233fc1e3800b004e00e40308bcd1882188467683851a22347439387910eda1b540bb8067192a010c80b81ef183d1e461e38bcd001600e40308bff016a303c60f4621814233fc1e3800b00720184020833b01c617bc1c743c7878e347431085410f2118860508cff00820f1c68e8bcd070a33b402480e319a600bc688835101f203fc69890090eda1b5403385ef0826024402843c7979a15ec1e38ced06121dbc50d43c781c615ec020833b071d07062a5879081c7028467f80e3078e2ffa071c0a119fe01041c08ced179a01241c38d1d0aae34441a880fd093e125c25280ff01c631e47c8803d0a9a310450d8057183e317422f8791089a3f9c6988441085624ba071c0a119fe01045e68387156501065e6804103823472020c04119a6038c0058497094a05f463c854d0f22110438e41c18082334c071800b014233fc36985ef053e0a3c65a81d102f2401c63c404181c6010400581c10c4232d43fa8057183e2f3405d817f02f2347463c854115c6054a3fac621196a2a2464a4621979a070418780e3093e125c2528621192a016c6768c5d1a22117c620843f089a10a45b84621814233fc0ab85ef143507063108bcc81c7038c68e8bf319a630045f28bff01c634740308bf319a620846078c1f00d614b401982ff092e12a41eb829f051e03e45e680b50382257c40f81d3029631044cb80dd01ae0c7402187f4981f03fc07d8c0e90432f9403080e31a3a03fc07d8821181f02cc0f78c9502ee2f32410cbf319a6038c68e8c1f104230061b88bcc90432f945ff80fd01fe208405a8bcc97e703fc07e8f9118f2038c6078d1c97cb038c68e8c0101c634745f28ced061203f407f876f004a325409e817118f12f960718d1d01f203fc5f28c01011e06f45f94c0f82fa2f32600c03917e72f340be8c78878f00ec1e38fc497cb038c68e80a119fe2f741e38cd306ae028467f8bdd078e334c1d280e31a3a2f342968557005e2f547d64bdd853e0a3c07c80ff0122025401c81cc97ab01243b18fab019d038e5e68bd501c632540b9816f196a31e401c81bd20c5038e0508cff053e0a5c2b6816701c617bc7bb40e38ada40445ea80e3196a05e463c80390a82054c136859097ab028467f85ef00c1)))) (q (q (ReplayFast.packedGroup 6 0x47403e813b16a104862de82c10d31047607d8ad51656056460c88f711f61a2c160863f0c5e091c1218b59023a06d46218bb11a8637cc823806502fa2d1c2c38e02823b16f408e81211eca2b54595815916ca19342488493191a32640328b47081e0fbc1f98c711ea63b0a64ccddd0dea363a646c47908da2d1c5af834308bd092613a84a5058216f4739813b15aa09ac595815919220b0464c869f099a2d641248c431d6239642158eb484930b041498295049207440a580eb012200540b18c8c99332b541358b2b02b23244160863f048e2d640e681cf03260a5401d8c431d6239642148eac992b103c6394c918436084456a4c8d9d5a3ad42138eb099131a2c16087bd039a125c123869e990735ec0b88d8898fb0b0431e85c30d3131ee2de85f298f30aec0894c778b1e1c7a63ac2bb1e8531ce1a283f098db16fc62ac40b0bed29fe7f58a7f0a493106205839b18a9129613a8be9188102c60588204893f129424f845e98d70d5c6de4c41988209dc6234c65842205646c44c639b521a4c6d240318062072a630cd5b1bca030c71e4c5d891e124c1fb4c599ab6351405c8d9e98ab0d0c627c4eb07d9310e56a86f520562cac13b8b6518562d7c3278c4314ba027c0748e2a931b13ac4c64c2580ca3092626cd690d26359a625c065168d312627780a70245311e3528b64988740ac7dd4c4197d209d45b34c3d8c921a8a618c21f03220bb46184c25984a364261cc7eb08bd30ae81b8c7108c530966c683731b1d2fce5f98b3c97d330945f48c2b04321ab43078e730c6a16f455c4c2b97d2309416284d5021e01d416a86ad0c1e39cc5ff86350c5e18f42de85a917162ae44a589470a4a0aac179875d0dd2303c5bb85870d930d143644c298e5e1c2a600c191058a16f410f869f048e07325f4c21b185230ac16a827718021d643758c390d5a2fa261ccc2f18491d2e0c5874a986317647bc4c2f858a2ffa5d7c3fd175d30ae15682ab13dd30a610d8c25183230ac16a86ad185130ae61282c5027530a651a8b8b055a1bda612c2771849309e32485cb0d4530963548c218d5a2e7a60fc58f0721306e31a860e983316f41054c15868a0e2a608c19714fd303e1fe827e931b263422f4c0b8b7a39ca604c3430715301e0928a788def1bdc0894c05852a074a601c21b05e5300617983cb055a27ba5ffc5bb0d392fee2df81cc97f30ab40894bf382b22bda5f6c2ed02652fa651a811317152f961a183f097c70ff418883b897b313bc2ec8bd897c3124425083d697b302c41304bd1878e04ca5e6c48f1f612ec6347819505492ebe188875507712eb62758260900b13944024a1b86861b262078390811b023450d40ad8d921c2a053c0ad014d2ea607484e305e63cfc08b4aab8e821ccc0ac8aaa974310647e54b7180ca16040c3437f85ba046212cc12514b902be057837e8157079c1428258814b02ac0524b0b813e0b743cc4ae38e5e1bfa559c4130b7e17c2555cf1b050a079a3cec14b1f8d169e3ce85a695130b441698a44814f029c012492f85360a3414f892e814b02940124a7f873e166a50dc4d3021d265e11285f6931b12841f6497d83fa2114100495f80760e4a497cf4f1f920a92454c21304322a0a442c039200d207e168881e90bf015c002484580ae4042410c58f0bf1207e1678ac690270c1c1848388900b027c08c411581d204523faca2d02262dfa3b6c76d049107ae18581ea8f7b0b043de47e59e7e0bca3edc03b06711f6619083ce8f9f0c8422147bd839a090612082a48f6f16843a5479989c604623c8c2d302311e1e163808d03a11e160ca859a8ef300e47f4477381d2138c08b476f898241023b6c29b03a51d2e03f81ae8e4f17442ea852485870b0c087471f881e17e238ac4eb07e51b7e0c881cc8dbb103c2f845d78686118a2e9c5d30bae149236dc2dd1bc51b661a98786867f13a419f40a186f2028212bc4db04ad1b5e2a98f4a819f012406746d5884240fa0e2c35f03891b460298ff889530adc254440589d21012366c4e90355082e162820a83e30aec0f841c9898a0722360c54b20a91aee1b7900881cf00d407346b585724062332c54102a518e60298784878f13bc1e340e58a8e0392310c03d1fd9183e26a8ea48b8f016c3ed4595807a39ba284d025035112a625f9052887712fc37b9052880f24dc23281ca880b0e6c20483f287970aac10c82f2879312ec8204113897e044a1e3c2ed0162048a1e2cfa1022d0e0608c8d3701950cfe208829d87e6124c27f425788d23d1212ac6390881082e31a869883e3130408341c9873610241ea41c3882213fa0d5c4c5081213fa09dc5c70d3904e620583e8822701f408340f384220322077c2cf04160bca072c03903920552071c3c3079612aa051c25705020952050c52d201219f47d2408389960e6c802407780ee020c0bf81771c69020e72081731c6d01de6ac8d5b02ea3592035cd5902da355a033ce2f1c6a05bc6ad402981fa03fc0144045880e3f72018c5bf012100b600d8fbc805304f401c802480130e041e2893680070104001802d001201dc018804300f2016c01680090062010c03c807700ae00a2018c0310f7a32c2018c17f155500a600484a9093e00a41fb4009805a00245da8bc900861f3a014c595005a0a742528077006205fc0bc8ce91836316463b83010092) (q (ReplayFast.packedGroup 6 0x1db601e876c887710ec238847714d110ee536846914e5085615b82150875415e2479056a0db13441e7451d8a261472835d06b1b1e05b46c0506b82f205cc73849db80fa276a515c4b3096a12c4515496b92d6085482a400d801a002c059506987fe2d02833cf071e260d946e5426584ca0fb2832c54506611f6e2a287da93bf1c1408b424580fe01ec4ef4241848a0902831d06320ca05c40be8d8ea0cb36040bb8e70a0c73a846ea816f1d7d1db6160803b0ed940f681e8b6108ee2d5a830c4590309417e2a086e2a0bb1dcc4d0502d841a2b4a4bbc9772059416e2008b6ea0b302ec05f8dcaa05b40b453e8217130d25de10d8976a0af124c1f6496d92da086c82b496d92da083c4b750578422290a82aca3b042e25ba81fd03f16b611d45a45053859e094281fc47b08ee2d0a78dc2d71e3540f6238846916b50fde25083f6a06f01946324977841e08544bb503589b6114a816c211041225e2815cbe92053402c3b946238c56188a812c5210a2a1912694c4cd1a51407e31090271fbe0f4a80dc4cd090e1a6a80cc0dd11ee2fa2761c61d1d85405e308869aa013089c7964eab8a96190a58bcb171d562c8258bc619162d4006267904a805b3acc01685249fff054c00b8ffd8a2608c27fdc01d002e02ca016c02d004202ca4dfc1c10a9626fa7fcc23105493fbe2e186310d313fb672890270d2d3fa66ff8d4502ee38327f3ce7d0cfe39fa7f1c60b04613f2611388a985b222a27e2c4cd1ec939ae15984bb1cd53ef607a80f713c13eee266843c9f673fec0d64f95844e139416f865101d23c6c7ca811a811b0b1c0464fb1899e0b1c043810e9f5305c46e64c5985b631621c0c09f0701201616f88049f4318447614f9189da3fc258bc617162d3e3e72890270d313e1e1138ec29ef30afc3884f7181f2020a7b6c2a905562a2a7acc41f09553d1632a841f08b9368e6d08da306c236727a1c6550cae3faa304c5750c113cfe2ec85f29e5b062c15886bc8f0f16fc3c34eef856a1a523aac2270ea927b616489ec9d870acc11e8be89d67007c00c80b29d5718745ca4ea585ae3aaa380c2d7044e1c02674c2b317d23d6c6744e7b8c1a10841184e6f8b7a140c34c4e418d5229e23ddc48f0f7538f600e800f012131662708c589c5f0d0c1c843e38bf60f8c2f94e2b8d16133420c818508bd04ee164813a9be71bec5f44c999932253a388c4cd0e2108f606e823c9bcb16ec62a4de38b761a5a69ac4d11a6934de30186609a6b170431886968c2b185430d850c9a6315ac2924d2d89a216ec09c43e989a216ec1cd83e89a5318cc34b4d258c06410c3304235846a06a2361cf3f0ee518d63058634833f0b3c1e540db833e018a06bc0d701b61b0a690c1911e9a34760e686658072199268bcf3d19d934462ce8c549a1315040e74d0389d63fc2674c0dd206931562ec8c54989715b44224be9856612ec06e81048ee70b643b94a1d807a3fba47bc6fd0e7a08e2454c0e909c6094c7ca81168c6b003c11846278a7a190a11ecf5b0479188e31b85248a0707440e684a58072404a161c01f002202420f3c6270a06188a08ec26b04ea2fa42528d091ce6183c31788fb11ee412431e81e70ba618d45b281250586297459582d9023a12941628bff1a062d443b088a900ea2a7c0f3864d1896026c50e8fce98972d445ac8c4b0bda0fc4639857506962d1c1988eef16bd312e0ff83a1000a103c6258ce8943b287401d870b182a1ba46078b469a1309d45e881e69a070054005809299ff0084009808e8c7f0b1431f84cd0d3d33b61708a1c99d3369c672c6a11b5530562078c1499bf17641304cdb97ae1a4c5e74cd7868630e62758c389153086c45443a1874207fa667c3211ee9326635488f6991b050409f81fc98c30e7c802424f9f2a093a62cc6510d4522a610b8a9e83f708040fd857320211fd61628ff28e6f132c7c74733999e30820f4cc5918c202d405e8e0883cf079c08e827511522fa4092826b0e6d079e2528275023a22a464c8be915aa09dc5b2826b1656056416b811d153e062c50a807b056e0b143b087f516b21ccc1e481e903ce1bfc2e5809b0e5e40f42778fbb0b3a193414a86990d3a3d9404a8c8c99a7184c35b4c2198422d9a667c6a9188d1cde56a8a9f14ba2cac0c5809f05ba056439b81e6993309d409942c389aa0b0a244c7810eca0edc244842e8ba30e6c20583f30ba2326265cccc7100922a64548cb915a9332e3548aba998f1c341434cc380fe16840d64c6f89a604e23aac1af18de1cc42458755077532e6109820d153d2b8e57181ae996b102c7ff4cb1831606a2392cf390e490fa61f483cf00763f5a646c63f16b218d45b288f711f612442498c8d07ee166c7128575208d32be3548af68fff132c1e747b785721ad43ff87b68feb1ca437c82b700f61fd40d7859d0d391fd615b83c90fe91156327841708da03a422a4ca795c606a239bc7370e1a2012651c40f183d32762a1853d0be1326620583f30baa14942d58549079d32262518495087d320e37c82df1e7a2012638c07b1bc9310e210845e9803193c5f6c417078b138c1e242498dce0332121cfd100163f1a08ecbe9023904860908e7f1d66368a090cc8302ee05f4736411d823a09d4252821f032216f46008c8909aa2fb208ec275094a09242de82c104d639cc0998a150242) (ReplayFast.packedGroup 6 0xcec1c780090d16179c0678bd7084e336c5ba40cf8aae002431c80cf1a7118e62ab80a08b2f1a342bb82630cc115966688c3f01ce1d8c7d585650aee395464945658d1a197c330844904c6159464945398a7209546878d1b0aae18e468c8ccd1a1e00242cb8c3a8c731a0c75545978a5a039c7b187c50ac319e42c145398ac209540048d0f199a14b462b86390eee1f1c2cb43d7979e17b45db42678ce619b469342558f9a1504004893b0b1e1f9c12a8ccd1a3230ec07387631f5618e462b425592760954004844b04ce1dc43ba8f630f460f5c33886bb0dde30ca1ebc25512761f34324858f0a821f9c13387711ec6002466e83d7085231121ebc5390bd20f5a49dc7cd0b1e17bc12a893b06761a3424e84a3194a33843e08173190924ee2a0868f0d1a127409e893b0ad2197c828852492771f3425184950a821f9c21e813d1a3634f421385870d1e1a34292867b12750f5e2518495087a127419d845d1a66335468983d7008d22165ea86ba8fcf1a343458c890c811f3612a87e70bde1f342b488850d423302442c5690ada05cc3508ca08f9b15042c887cd04ee19923f3c5410bc60954004868f0d1a1a2c09e85ef197617a46978173193615b47f285251a721a4c48c47cd8a821a3c150868d052204f429285e9002607440a842558bd209521ebc4270ce2112c5c842558a820024347868d092a1a2c09e85e317a61a845ed85690a4a095474a86812096190212ac68b17ae336c48c858f12b219ec5e3400986a2002412a893721690956004835104aa1c6485a43d1894e12541e88043079d09563e6854106a209542c8856707ae010c44281bd0fce1b4c2fb47e7801242d21ebc4a7092a1f9c31083d10bd20f5a12ac00904aa287485a4255892a128c12a47e78542129c14884950b7e0f542f781d08f9b1f340048bcb19d60d8c85b47cd80121f341b290b88f9b42fc5df404b8afe24da004c04b00111ea6868813d0a9a425c304cc930b0305cc659457f894e12540138fb907a9012e02590d1217633441a88719126e28741238d27094618443f3404ba1760d441bb83790afe16040bb8ccd06120cec34784a70546127424a813d007a18842a68a1d216224dc38c819d212e18241198571074a10948608ca1193607043788c9f0f9a17fc0254581999a19cc24e8309027a125434784a7054615343048d1a8a1719ac3378eab19b9002685d90d106a22f2c5dd8621126e002429485bf179d00268688bcb219a002428590bb17760d4438c8425143a08cc8688bcb21ae1f343f085810c4a091c5eb4009827a42ec5dd854d212e2ecc09b90b10ae22f4c24e8309092a1a3c25382a30c122f6c2a88351007a43445e590cb1786002486b8bcf0f96164c3d485ff03822f5a86bd0b10ae22f4c49b83a50c42067400486f1179d43565d990d382ea2eda85dd0bb06da0dc45e350bba1a242ec5e550d1827a15046984f9d805e3e7284bc68f0d1a0c2484b50cf8cfa2f1a755c68d0d163aaa866cbc321970dcc5e350c999e619bc67a4eab848e3aaa698c68f0d1a0c2469850c7807206f47e750c586121822861c3b31f5943066458c85190e002464b50b38ae242c485950bf86c22f1a85ec3df17a542ee1b78d0ea1730de467350b79a1e0d945e350b5a16a2f1c6738359199942d685a8bbb06c6331285ac35506de2efa859c3df19910156645805519c542c6347868d027a0c1c2a68524862f14c421383ad062d42be3408fd49fe70b142638ff298470e6c6114539805e14cc18e431f8a720c7a252c24709493ee60de862088ff113423f45658aca3ee20a4c037029129960958a649be737cc1794e8d86b23a3224cc49909fd1c4e265843c863f1c4c18f50ad9bae1a4c6ed50ab8f3613e2854c2bf0d3131d663a900b022d429e2dd8d28a10b0afc5ff49638d56259a4b0c961210a16ec84284b512c6257415f869d12c1258e25a89630d66259a4b1c4b5095e258c8428f79214b1abc4ae50a38b5e01a238dc4f10e353fd67fa83f08d9f05940b1850f0d9d05360a6814f0016143c808491188ba244222ac4e308a931ee1118c7a9fdf133c21f4c1185923fba08ac2d90229176e2ed8c10853f0a7c001859d051e07423a6c2d70e99142615885088f1319c43c450a185b62b1284fc4eb04c9244e83c906706d336c41b48dd4922324c44898469122124c6237847512613abe6cf816f1d5d427624e83ee86ff027c1bf40b783d202ec05b80bf1a950fce24e84a707e5426e275845e9a7f031c0628d3e87ef12641fb5099802a002c04750978af2149284acb5d08d22d8a849c03b066942468488ee69feb1c541a747db879a1f6a75ec17d02de3af20ccc1990b3529fe82c9091018e358a067c6d71fea033a3b6c76d06650656292819514fd424682c8e46a0f736c483d8dd4a11f143c1a7401d803a003c049508d82da05e46c6507d827a41f23cec2c1039a1e740e8508b89aa1a7a844c121048232cc5db81771901421e24e84a707d9421625984b512d1258625a84b112c1420e1b88ef68c7f16f431f5081896a1efa414c82907f6208a83fc2ad020d41e683c8efd06b23c3283ec141039941ee1ab8dbea0f30d941b88ef2a0ef12c42578b4ca0ab1aac5a4496ba0aa086c4b550758a8e1722839cf39095141c629f871ca0df12cc2578b5c94e719343288b6094d312d425884af1445))) (q (q (ReplayFast.packedGroup 6 0x16c3f485fa814300cc004859317962eec2948553075a02845db80e717461fc43b187671ec61f2c3c587c50b463d2c3f38ba704ce2ecc0f7897a84cf2eec17f81370d6e184c0de8bd681cf00cc2e583f907a2431c1f940a18066172c2ce80a0819f109c3498b8281430fe43704033809e00cc0508bcb21a22efa050c033019e0f5c02780090d1e1a3424a868b094604f40508cc519d60bfc2998541037a30d42228cf301ce10b43b181e70a0a14920f3c5510ace15a42b68cf119ea321c2c985ff026e1ada050c0cf07ae434401980a11a46164c6688533037a349c68786bb084e1d9c3b487cb0fc21a4c33d85a30b4a079c1d9819d04663f7c5fe40a187be033a019c04f0066028466290b319b1028601980cf014242f40278bbe814315ec06783d7009e002405081bd19e6125434584a319ce0e3c21e8638814300cc06781bd07be34e41338c9b0ab20282133c44704c634ec2aa80a181423452019c0cf0066154c1eb85930012099c3e287c31ec61f4c0de831b08a22eec5eb850b81ce2eaa18dc31b12f511460de8f63001205dc6428c9f01ce30b2133c3d70a5200242c1866b1d56099c33c8bd71a7a05dc2cb8c9e84cf19ac755857b04cd00ce2a983d70a52013c0048cc5177e00cc7b187c502ee160c643866b0b2e3aac8644033801200cc5f784a519e6039c61a43d7809e0f5c6778bbf0bd233ac2f683f582fe32a21ebc13d21a20f5c68f85470bda425c65987c119250f5e1ef83d70bda335469785530bda2f3c01780090d1e1a3409e8177192e15e422389bf0496098c62f8d33008e344c227878887af0a8414c83f508a232040bb83d688a305d436c43f59eee25ea067c04f19c6434467e81bd1a0e033c664852d00120fd464584470496098c6298d0b0bfe15542c187c32062194c2278cf887eb013c67181bd1a0e33248688cfd0ab2033c29680090dde30da0dec68d0d16197a0a8c68f0d1641d2067c67d19f1013e06783d1009e114467e815117ea142c19d84a7093a0fd20a8c0cf07a20544027845119fa0cec2b08539037a34042ab8301001214b40198f630f8a3e041d98d07092a1a2c2518c37088a10b4554891b1706167c3d586130b0514e60df850a837b06740a880cf009e114467e852d0012340429c8d050b2606f45fa83b30b4e00ca0dec04f019e114467e81bd0a17142c6564539809e033c2288cfd0676129c24e85388ac314b400484a7093a152c2858cad037e1de46808bf5076600cc3b387cb0d8206743788d050a731dd464581771785142e0bf8bc288a3150432080cf009e00241e885410a16177c68281bf195a010c5fa86f3182e1a3c19d868d093a128c09e8d070a7215b402b90110a4a004c0a9885f04da342c62984670cda114229cc04f019e341c1e8850b0bbe34140df8cad02a200241508299092a128c64581fd03ba30dc222842d15b6231429c450b819e0cec843804f019e34042a0868f05421a34148813d0ace149400990070bca07440278151019e125434584a3094a30dc2228d07085a1416349893e809f054406783d100121a3c346813d0eee013c2a085670a4a177c3458505075a0952282c5e5196e142c0fc8c9702e62f3a027c777019e0f440278505008606fc5fe856117be07e42c08c810db305fc5d9458182ee434a282c04f0eee033c1e8833b094e12742fd87750a0a15842c090c717ce05dc5d14581981a05dc5d345618676129c24e89c08a0b0cec253849d17fa0fd601c81bd1f9e0fba027c77702a2033c19d8009094e1274027877507ea347c64985330a0a00ca1fac49d094e0cec06787770eea054400487f10b023d8c3e286d902ee19ac0a8852d0aae0024755856117ad013e0a8804f0eee033c1e88009037e0fd42c08cb30f8230740fc8c928f8305cc5e545818aae14b44db43f5819e0f440df877707ea1b643e081770b011f0636c8bb702ea2f2a36cc66b192619e47558c9e809f013c05c86d887eb0cec253849d0ee90956487892d0b1e1a944934151819e0cec1fa8cd102a2095466a415182a21dde19d80cf210d05463bb859d07ea33442a0868f05421a34148813d0ace149400981510f8217940e847c187ea33442a081f9190a1de4652817317751dde067850b8676129c84e43f5819e0f4400485570f82304c1fa87770f8e1f3465281bf19aa3d2c335850b19c2165c5dd881382ee32123f3c3b10172100a0dfc68f0d16151c0df85c88f9b05fc5dd47c1819e0cec5dd8177190a07e484343f5809e0fd23bac1f907dd1dc62b390868c833224346868b0d0e19022b2cfb7210d14e6347868d027a15042c3852488ff163c1c440338066430a12ac5df210d09362c78812819f1a34345865f049a09540678cd1179614e40048d27084e1aec3b487a308fe316a126c255019e14e4004866b049a349c33885651a55033e29c833b0d1a127425180cf0cd619f433b824d17ae34f40bb87c1193d09362a587e6819f155c29c8009019e2eec0bf8ca50bce17b466c8cd50dae1f0c7d5824d18a1033e346868b019e197e2a582471912191a067c5390aae14b400480cf0bda197c5eb8bab0ddf3e94073465f82fe028465e40cf8a72128c24a843d04aa0cec1c78009019e197c5eb817f1979197e32f8bcf02fe32da067c5390aae033c6998885179d197e3458639884e1a4c5ba40cf8a72128c24a843d04aa) (ReplayFast.packedGroup 6 0x99e0a8804b04be1a9c48a425f86120c1c12ac58f081e0e22123c30b060e40e20b4c21d1ebd05462088309061613a41f78151003600840958168845705ec0b68ebe83fb139c22f41e79dbe39e40d38e0683bb0b947d741bf898e039e27384fe80970c24183804b01ce05242f781dd037e05e40f341bf80960c1c18480e70292145428d85ef03ba06fc44a90b50036004c11581fd06b205cc75d41fd860e05cc75c41e7837e039c18483071d1a3a420eec1bf01ce0c241838ed106b23b6a0dfc0e706de0d8c18383090292225402590b50036004c2f78ecd02e605e475b8ff71d11052683c836306f20dbc77a40e786a2146c28a80e7029216440ee414981ce0d4428d85150b22079a073c1bf0d22012c28a8013060e039c6d881e70bd217bc2f1820b1bae36846ec81530a66164c6c08d73034616943e886c5029208dc3438dda81cf077434380e683bb0c2418381dd037b0d541b08db281cf039c0df81c5037a012c184830d0bd21a5c247868508b9071631981c4837f039c0df81fd1296254c183804b04aa091c1aa83611b6617a42f18db51b6e1a4c3508db90d0236ea12ac0e7037e07f44a589530096079c2f485e3215a376434086a11bb9091e18483071b5a0db46e085e90bc6370c6e286930d42371c3408dc883fb039c0df81ef8d4a254a0dfc3510a3614540df859103ce11ec0f5c6a712b106fe35382790d5e2422025c04b037d00de01b831e83cf0c24183907a838b0c1c1868fba837b24c44a1846b1269039e1838309216a06f402581c506aa0d8c5dc80e683bb36b41b68dc0838b06f40258307061242d40e28bbd01cd07160de804b060e0c2485a889501cd06f61838309216a06f40df80e786160c3407341bf86120c1c0df8db11b7e0d4c6e541bf86120c1c0df835f06d63bca0dfc309060e3bdc1ac8f06837b0c2418388951789054627481ea81cf13f427d84aa8097012c184830701cd03ae1b88c6a81cf033c6d6835b1b5d033e1b383551b79012e1b7804a8187087c806405580fa397a027c833023a236a025c309060e0dd41b18ef0806715541b6852d0cee3e9a013c25f08b500260678027009e33e40198a1d046642c43108009092a128c1238d07088230dc075842b0afe030c67e852b0fba15c42b9856f19c601540258d0a8187013c0618032819f009c0278cf9006642c450e82471a0e19f43388d0b0ad233f2027c033143a091c02740a18cae117202dc6a716f5013e019854d092a128c220803d1f15012e2ff90031f821892013c04b00660284067804f00b643443d480271a3d016e01990b119de33ac013856d195205cc643404f819e00cc050804b009e33bc01383f4809f0fe4019805b027a00cc2a690970af6013c067c0330142012c2a6813d179e2efc01390d1212e43545e540a181420cec1fc868f00660c1c346854d0aca012c01990b101ce05440678cb71966010c2b38beb038a32ea067c0332162039c0a881bd0ace033a0dec04b02e6325c64d8043038a2f9a0a8c33b07f21dc45e5404f809e2872073c57b0066287402790d4818742c48688770814300cc1fc805b8afe016c075404b8b3a0fe401990b10186012c2c380a081870fe401990b1018643442b885f4818700cc1fc90b10ee200cc1fc854d060e1a3409e87270be902861a2839080b700cc2a6803d092a128c552404f85420a8c14c817f211100ce01983f9009e030c4bd805b01ce04f402780c3212e149c0a890d1014200cc00481bd19a232cc01783ad1f5a031c74541bd827a013c06190970a96149c2238151014200cc00481bd1f3a3d8c3e2817f197a098c66085550cde160a0dec0a102fe3292061c0a1009e4344061860902ee05fc64040cf82e6324a061c151009e434405080330012033c668802f0a660eb47d687670f16100c02790d1014200cc1fc83d1017a030c60e90c717f9033e05088130066054405083f907a20eb40bb81bd019d054602790d100660fe41c9804f21a2028401983f907a2129c0a881bf1a3e05dc64b897b0af2016c3f481ef1fe905460a8804f21a2028409e8cb3196e05dc2a390971901054602790d10612028401983f907a21a3409e817f02e6347c64981510af23faa027c0a100660fe41e8804f03ba33ac0f38cef037e0fd20f3c04f198a0774675852d00660fe4050838d05fe0f4400484a7093a1a2c1d68f9d16de242c3b18f6302ee1f1464381bd0eea33cc67885930aa6334c36b41dd8142013c662802f00660fe41e88009027a15040ee8cef0a660eb47d687670f96079c0ce86f103fa33c20f3c04f198a00cc0ee8cef075a028401780090a663eb43b1854105fe1a3c346813d1c4e401c009852503ce091c67940a180660fe41e8804f001204f4050854121a233140ee8cef075a421c0fec68f0d1a159c292868b04a9077602790d1198a150401983f907a20024347868d0d1604f402185df17de33c41d782550a4a15a43508cf48143013c5df803307f20f4409e80a103ba2f3c2a381bf212e43520eec0a1061200cc1fc83d10d1e0a843468299027a347c66880430a8e06fc5fe90970a4a32cc1d78c930ae2031469181fd03ba2622073c7e903de0fca067cc9f092a1a2c251843d019e323a050c0a10b3a0c2401983f900121a3c346813d17962f4c5dd85710a4a152c5eb90cf01ce3d2c3e28f630a15039e5e585591766)) (q (ReplayFast.packedGroup 6 0x148e2618550838704c42bc85530386241441d812f025621ac44682d30436148c15482f28a471d643758bf90d9a24a20e1c5790aa6145c0088523003e1aa440d812f109e13a40d581c3012223b4261807d0c8e23c430f80dd1bdd15e62a988dd02621aa44694571882a20822b2c22719d115865ff80928ab3210403f88568aab105427f42c38022007c047813b0585154e263855188221ae22a6c6331e81152e1098df288071a9c46b41e9843e100a05bc1e9016e34fc6b080c11bcd06f6223801a829304744dc40cf8292244c06781bd1b59151e08e89d4802b00540058090808b13ac1a180448a7311b4600447989721d420cbc197214510de23c8311096e10da296c53d1ed114a626f837e8a4f01ec571849a88670d0c84d40a988d2105c27c877d086501ce0c88085015201ca292c4c704e3103435c41c78976037413841b7836e071c1524521859227b46088f650b62054228fc1911eae0a240e6451b8c0a10e432343d387a6165400045158b1e1a2224ec4df13be13e20cac03b0fb60ce42a4869e8027004c0ca44878026406a222c0130c450fce0098f428763004c2e8435780261c9a18dc013189102be00980ae814f004c05340a580260292186c013125d0c2e0098fea8613004c2e943078026413212fc013209107ae00985aa83ab004c823419b8026121a0c9c0131f3d05460098524804b004c01240eb885a2e0a04bc0830669018602483631e6d013e0a381ac8053004c014807880971aac3578b52805b17a434c4023804600b470c83ad1c2500b61d883b31ded008e78a8e23075e3bfa009c151009e1abc0098023009623aa011c3f30026097c296401b85ca08747ab40138036008c00982750939004e0119085003616f40968223057a14540098c1902a6064a011c151009e14a40a8804f04be149a00dc151009e04b400d84b3096a1114842886e803709e40a8804f00361aac41c401b84f204b400d83f902a2013c290802d00f6008c13f86e7208100b6355886880471aac2078916804303dc1708cb88037066c183801b061204b467f87ac80370544027830b0a72006c1858151009e04b402580130042025c0cd831b1c3e1a843558e210d0a245a00dc30b0046006c0098021005a147c110812d00c2024c0ea800101d60c6c0f5402d805a0c2c18483071e163bec78c8357121e227c009802101263874411402d833616742f8859d06160544027851b0a2a0c24009830d00421644049802d025a42a48198f790d02123c488854a8a431aac45a451f833617e2185c30706120e2a016c3090336147c28d8515061614842e483ed07e213bc01682210bed142e150850a88ff00048468eae8337066c1f9c151009d09360bc816d02f636420f5ce0102e2386a0cdc1eb03361abc23f852c83d7176409686ab033607ac41c824d0096208a0f5c1eb0042004c04886a70a8e066c184801b025202cc3ea83f308b62344496886f112201f404f8de687e7066c184801b004204a405987d50d4e13740f583070a9a40cc2ef838907e51536468892d11721b6c448454b80960c6c70c4547833607ac3558539049a249c1ff88388a7320a41ff8401121d14ae10b8e088337066c207804b0a5514b635786ab120514ae35788ea8337179c2f081eb00260084295812d0bb2024481984cd092e42a413a82bf0d16409413982f5033514ae2078528848f085c0a38df483d7102c12386ab03d60934123852980961a9c48c45278d5607aa285c0090399077610e81dc8a0b42ac5f440eb86120c1c075903b06ae0d946d740eb86120c1c77880eb1e1113ee27c84a78f061ed224ec2c904aa16f47e2902488ff0c24183804b08fe23aa1f9c04b07e5066e28f85150046004c290802102a608c4152819b0b7a073a228c70509f1111625a84b110b50e0616e838087e7208c44f890f10fe1b6c45f43ef8b7639ca12ac2c90b7a1a620b3c2c91e21045e16882f2809f059c08b8255009e08cc30783ef2049045e12a894b10ca045c35688fa848f1344123425586120c1c0258255122909c65f48795086507be3ac83ca82cf059c47d86a912a5059e08b812d10c9045e22282fd03de232c1f988db022e146c00d816711c63dec13c894b093a11440ac8e5a82cf236c08b851b0a2a006c009827102a6059c4a58451093a397472d816d1cad127628a85210c86191423dc4cd08b716f4819444585fa07bc1f9844488a30c1c18686110c3218744a98fbb1269111628a801302aa22bc46588db0a36006c0b38147041239b40ac826f11c510f637f872f028e06a20f7c279129607bc15f83f311b6040408b8515002600840a990850442248c20188af012e051c0408de8880716f436f43f38466013a1e8c2cb021d099e113864f115107167428e7502e6361208bc267025a23ec0e2888905a60c3418382671fde1aa44a983d109b220cc02782a907e6086c17987571e7a045c275894301d209cc47143f3823a145429086450c1d099e1f9895310ca14542908307009e08cc06e89350886099c32143f390ca0fbc21e8934838b0fcc4a58403038a24d40928865087b0374027440387e6252c133895287e704941f943f589da117a1f9c8650cd6145429083071066013c08e80dd126a110c32183ef860e0c341ebc4cd087d0f4634580f909aa3d2218fc58f0bf50c6e42a890f0102227a151c64908c5) (ReplayFast.packedGroup 6 0x173c2b085250256223a0e3c61d038d173e3548561026204ac43d405585fe0c0c5fc84bf00a9158629285608b5f0c1418185af097e1d4c37c8f85095220422d7c12f101516962e783b68b3f139435145618ac21aa42cf81310ab6207425c80f7060a0c0c27287530df231e436688ee8b3f17b409888f28ac304bc098883d10da241c07b8305060613942b0848d0e062fe4366892a8b0303dc1828303091a1c3c38181190172041a2b0c4ad04e1156e097813110a1155678087a68a8f13b479145398e661abc39986a70d562da2115c22b0b01048e4da821115b1029605281228a431ac42a34517823a26c2145c11d13ad08b60c8828b045a073430980390049128682d8b8c890f064410f8502888b0c0c1828750881316bc01844038b1e104c1c9405980b21f5a1f9c6af14f90f7658b8b1f1726187c5cf43c98b7e05a20a4c14916190ec627484090ab50046008863286af0044290431b802234c2009c01100250c2e008848686130044222430780224312171c01107e5097e00883b0840700441ab41eb80220c6a057c011015d029e00880a6814b004405241d580220c2a0e9c0110611066e00883068327004412f4151802207aa0a0c01103a9042e008819a811f00440c9403180220542012c0110049007e2c7871c8033050c2508cce802300c400f801103a6006404785a50215007e008803103a60064047801f103500c601882e280d701ac0b981791c5900c60088019025a00c2058c20301623b140b78dde816305f40b88d9280230f242ec82210022145c19f8011079208841ee85170282087c44d881b0bb202c443c809b19da1c1c375876f025e213a0a0c3c90442004429c8516827f13242a840b1827e050417680b087bb0f24008822107b90f267ec822300220b8e28b82e30aaa241420183c88aab1aa42cf451785c632621eec90505c6167a1e4c3c90d4a23fa161c4c30aa9007e357882e8023007c097801f05fa0494008401f803e023c17e810b90361ab441a401f811e0bf440d8207011e2024156827304ee206440b82c3059e042c179880f0eb20854375882517d2429c415401182661354165810f0596004400f8c0b0ac10b8e35782e2830b13ac7f881850442148c1e384190d061daa14bc6831741070e3108442830b176405084eb030a07fc0e184471e45070e32c8ff081431064275834b014106160e183c70bb2340c32c8297030a148c150c27902650a5e14c82a112f9061620c84eb01f2133c5d09005030a10fc1cf845d01421eba0e1c3c70bb204fc64681ff052e0a64172808307ba208413b81c30a2e004419a900102650f7620c84eb08220f7425584cf0265194e089849b15611906268869e8c7308b406a4633899a18cc69485b50b521a6c344828b0b0a398c0a846238836308a309c21f1e991826165908a8ba30b5c2e841438996050a0dbc009036d0be616c82f8862f0d9c18b45ef80123fda073c4c301cd17b626182708a9b13342a6450b89da4112186c53d215d0a5614a830c85230a4428545e1801231a2077c75f01dd02ae16b80aa8ba713ac71545d1841e2aaa2e4d0650ed9004e1ab80128b5701fc607424180120902186c2a1061915fe20c84328a5f1a2c7b843d181360bde2758cde83d306443c341d3859216f483e413d859207a2085c141027a0b242de81d2812701f42d1408f811e0b240a0813d0b7a074c73982c2811f004400f82f70126023c0858bfe85ef34b434583d10b560afc2bf82f71e9e125c81985ed04423acc29745ab87a2154c03c81330b2b0f1c112458389be1b6a2acc2b302250f4600c859507a213542ac43d1803216541e885598ab2160a2cac21b042e226a2acc5950ab1169e2f085ed03fd16967f981c28aff03ec345857e8b4714a404f80ac8b3f14e44a74597a05e13fa2cac07b00fa22822c9c417038d14e61e4840384ee070a1e4c6ad0d52255217cc0e90a710b9e2688de285c71a9c48240db89ce06aa03cc4d507a1006613a80190386164c00c81c300f20b9417382e30386006406d840285c7070c00c807905c61a9c47042e78d4e231a00cc07905ce0064172887310e221d4171887701b704fc09e820902b2051c736401980f20b9400c801f05ce02cc07b82e3059a036c1e48131025a165c2cf82f9100a20d4355882e85f3089c3838f2d05f10f2607b80db00f20b9400c801f05ce02cc1718011025a023c2cb83c9113220642ca884c8b2f004400f808f112e205c4258595841a027c63843c981ee01e4166822707921c1c402883b101e3de42cb882a879301e417182cd0b463cb47bc859481b701e4172801f05c60b34008813d1126233c45d88bd102a0ac411385a51ef204b44608847011e0f2403d80dd01b5169617288cd0d5604c446345a391ce22dc80488dc8b3f239435588e081b71be46f480db1bd5165e11380f70562062c79680630e0e1be44028be91011165603c82e505ce225c4388893114a21045f486f91e7a201440742f991621aac455414388261f6203cc13104f201e435386a5128d01e603c827902621a2c4aa86ab129d01e60a0801902860be415280f900f2004400f808e8b271a9c4554583827e04f42bccdff1a8a05bc6fa41c5838a15e475a816f1b51093612681208b0339c40ba8ea08aff0b9c15f8f4e8af305e40b68d9680630af40088141027a007c111803120f9))))) (q (q (q (ReplayFast.packedGroup 6 0xa72297c6a9037603fc2978a1315a61b345a7812b18f2320c52d452f825e06ea27dd02307e106ee35481ba89e713cc27d41bb8a5e09e435386a5173100861138020836706cc0dd82a48aab320c63c452f8d4e2d7a286c68d1f2d001e003861481af001c06b44fb800e1eaa27ac0070a1913ce00386be89b316fc62a40278b3a000c29d82bd03220efc00d85ad0ada2114018868d004d12e625c861f1ddd06be03f818b041a06ba25bc415063d02b60568cec891b3f0c20e80ae88ef3c548328ef688730c3c21741e9843e07a221ac2271e350ef61ff84f886f7086481643058d5e2d8a181c6ab0d4e2e72116c1d504590bfe26a845a81ff0bfc4e9855301fd0bfe35489af026203fa0e1c4a901ba089c0a388f681ff273c35789af0d5609e44e8408b8b7a13bc34580fb0fde1344696839b081641b430285490872022c10180130e3a0d142b140fd9ca2070a02ac5490661001e0038055096a0c0c18280ff091a137407a87530f1e0dec38183bd086a421449282ff095222cc22d8255099a184449c842f09ee03f423b448d8d56015223bc055105a11dc41b430b857e0c2a21ac4350d4e015221ac0ff09f60152201c58d0bf50ef602a86af01fe0154355890081ff09e407f437b800e015425a80f5060a0c0c26e848c81ff0ef40038055096a03d4182830309ba1a9c3a989070df2100c47a84b711e60dec21a80ff0ca2237a25bc007099a429c0b388ef0952227221ac00700aa12d4181830501ea1d4c37c8be904da2352201c00700aa12d4181830501ea1d4c37c854d11e62fa413b88d4877b1abc02a43018cae1954018405589b201542018949086a23e400380f505fe0c1418186a912a212dc49084bf0ea61be43bf878f060223641058c190b3a22b404083bc8603001c25f805509e622b40b38255099a1844180893289e7001c25f805505fe0c0c0408e9f077a24cc2ce8d28896f015421a88f90d52254426c84031292001c07a83050606429c26885bb12661fd434b84bb11b218443a984b689b30154003843511f20ab416a84d909ca13844438941078e20c446482130d5225441e786f712410f3e34580fb0736102c69684d10b762ffc25583cf0512108401d81ea88070154201843580aa001c41884350982254425f9085124110d602a843506060c1402a800701ea13cc3a986f9023a2364159810700ea15644909041115a1234387880507922322279c05509ca10d225bc78f060111161138ec2886b04a44434301800e0bfc18280dd086902d626580b4800f015400388630aaa001c02a83010b31100e35688f886030154003830112a2111402a8007025a218a180c00700aa218c1f78301096e001c02a89210806221c43184f301ee0c14181863289e739cc2ce82ff06061dfc1de84c980ea01e2201c055000e0494431430180aa001c431812d11f2169402a8007202a218a003c30109ea001a180c30108061aac4334403800e13cc180830506061604436840310ba11d4234885310c20d0c2ad8851025220fc07b87510e0e103c676809b1871100e1808f790d5e21421dac32108050c0600383b506021abc2644301800e0ed4180812d0d5e23cc23a88e88603001c1da8301025a1abc2974301876a1a9c18083430ac30fbc2c7840f032a0e22297c90108ee23ca1dac3b50d4e405418043b58d4e0ed427dc6ab12ad0ed600385610d56137417f8305060614bc49284b10d5e13dc73989010b3a049c1da888b09f61dfa2b0c561025a1abc4804561825a11c42b044c9825a0dee47a846911e50c8e7a283890646080a003c4c90d4e132426e80070cbe04b4483881d07de0dec477465f8d5e132626480068aab04b447c44c980aa04b447c85a50aaa015409688f9059613222aac055025a23e4092888709ca03dc17f8305060624cc35489510c1e18441f784b70aa9132602a86ad0991169635489508b331ab44a445618d6623d2003c55b10a2202c02a88630b0221b42b0885907fe12c417f8305057e137435588671ef22174003842f0c22166434c400780aa001c43145998b0221b402a886309ba158442c83ff09620bfc18283030b3a16f41da8843012a1dfc03f8bf70ea5160602a86a710c515862ad908510a1156e02a86af10c50dee1ff84b105fe0c0c1bd807889f703dc3a944b780aa13ec49984b7124113ee25784b112390c060968300876f129c1db44c98e222522222c6a911f1065616584d5032a01e21bdc07509f60eda180c6af120d028e0ac80a2827f13a466f40ff860a0c04222405580aa04c436688ef00aa1584474855b0256207443d83fd09ca12fc07ec2ff060a0c0c07a807d0b4902d61cd9005083203fc07e80b5069a3c8a05ac025065a10fa02ac13f0d9a01542b0890d104e247c2a884ad098e1324261892b10b2247423580b50256220205ac0f5055e0bfc182830106060b4c27185810f4a1d4c3a8877b0df21c1c1bd81f1016a046209fc05509ce1aa40d5855312550156208805509861ae202ac12b00aa220c09f812f10b904fe27280f7060a0c0c25f87530df212a44538f850d5224f202ac13f096e0c14181805501ee13943a987510e0e1be42cc8ced013613945fc837f109216be2ec833e8b3316bc354883c80ab158441f887d00aa2032222c4450b3101561fe80548c6713943a9460986660cc4005908e8b9f167430886088ac3) (q (ReplayFast.packedGroup 6 0x8be2ce8bdc845b08bc0af822c8eff1874537477d8d16133480243d788320f5a3bdc53b1a111de620f80e28eef144c7aa47759dd2373405d8e488cc3107c33040b589d602d23b8c3ff08021aac5b6422b845639f475881711dd9166632a85988edb34740e8476b9b9638640608ee68ebf0a941808fe308c11bce13c80828b671a342d982908b33195c34185988d63088c04145998b321a62244c21d03220af47938168837b0fac0de434986920e3a228c4df08a214a20bacd4f02ea350a23bcd9f1b1a05d46e643f59fa20d342314301894639ec15241d986023f8c5d8408389e2020c4bf80830de21692041c4f10106076409d853883b30fd40ec876101061abc0b38c7d04aa18bc10180130696415c207903f009612b430885bd1ce6415435583ff0de62d6c18884dd091213e21fac6af03b2059c26684910b7a39cc04184f100960ffc23b834307ea04ca23bc6ab160e285c5ad8b4909ba0e221c0c2b5056628620ecc083024713c429c40838de207643578323011a1a9c26e8b4b14321004032808316ba0e2413b8b088107102c0c28ad90246020c1c08a60871312d423a8504810703ec5e1808283b309dc27586af03b21d443b383890d4e298450c85590df23cf4676852901362b640c8821f0bb2061410086b105123d340e686650be50e261c486af03b21a9c53082c709ba1d4425883ff16ba1d7c10f85d90ed6163c6908b4b0b3a17a423a84768ed717cc17186e08ebf2b644028f3d0f6213e423a86ef16950e267d883890b891ade3fe8eee83b31abc3a883ff04ee1abc092875f0832413c3b38c310d4e137435b8b5514322b64597855900fa03d415982270df21bfc03188030dd23f8432486a303c60764064475f8ebe1d9c51586a709ba1b9c50c8be90dd61ecc27c84750dde0e7a3b3c6a716111d7e1ff87518d4e2d521b6c37906da36ba061c1d301850c162788bd08187087c0c882c1018607343ce85f3002a052c182473389d6004c101834b0e0915d62ba85690721172619885490b9112ce25984b514311c9e25a84af142119de7c886570ced1c3e5a18a0d17d22bf22e1c2c90922107c34d85c31ec91c161cd840b07d91c0e07d85d28de72d4c03e8a168d83266436046f189d614ba377c34319450e262758343081e163c36f8f4507120c941014323881613ac1a1858f06463102373c6a716b90e7e3538b4a821713341cf810b08811b0636089ca810b0b1c04246e18daa0b1c23186c5069a021236fc40f0db70d0c4c646058c0a29b236cc6d9160e2da430f8b5a8db33f6c584861716010d5e26a865706ad1b5e1188519202117162e290008d8b124480746c193b2187c4ce45c59efe2e822d9c5c50b6600c235fc41f1ea51ae616a86b785be4282359c34b0cae118a358c5b905c6118420f81d50c8e161434440a585da029233ec41f08c119de20c830906020cac389466f880241a21fbc3f72135197e68b87f6810b043c012c0850049170e2e186448c67064410f81ca8c2b1a9c53046058c3e185c5274477862211da2f7c6a70d5627622d8c6a70d5629ea244c4890f65169635786a7136914be12a81670d0640ba09ec1bb01e20afc2de825504de14bc30984a5027914be3028615037603c422d84cd094e04ec2d280ff0bde197c31985b108761aac578852f0125197e13a80f08c672cd45888b87088a2df22d8c3ff0b62137427c461584f203c2302c12901e117be3558a308b631ecc37585590b61129e09680f18376154c07843f185921c42078c1bb01e20fc41f7813287e303c40dd85bb09a204e42058f73007603ec277808b07de3f5c12f869681e303c45c283f1094e04ca243c2c90b7a121c12a44a781e228bc07f8b5f094e0f1c57744a797f21bac3ac811d16360b54154821305e50fc60788b5f01fe047458d81bb024a29c46058ab704320fc40788b8501fe2adc03f8b5f043206ec739859d009d0fc616982a90e56230a105cc29100903c610581bb17fe0a3c15384d10b761a5c1f7813b01fe102c09c8f7300ea426401d8fd704be13bc25385d907e203c42f844a78d5e284c52d8ad3096a041c805852884bf0e6c302825e84171abc10543058bde07fa105c4a7026603fc0dd8b4f094e284c26e83ff0b4a1aac5b08615078e2a7424d86f9056e03d4569830505be062c3df852700c6026c2ce820b1606089c74d8b288c2b0ffc16485bd04aa306460887110c522c0c5ab85590dd61ecc27c84750026080c5a285ad8b0a1b72253c6af0b590ee62588475062213e425383b88b5b06ec26a816701fe2d3c54e83ff00fe049452d858315a6137c25885d90d562d8480a819b16ae16b43bf87811e7a1ecc67684f9013611d464a8b448b631aac58e45ada02a066c7398b570b3a0ee41888b45068a158211ac72b05520b440c582351e59009604380248b4b12d42588a248b33170c2d8803086f729cc594430586f60c122c0c05920ad14be1088af0860b2a041098a9c86072e6c1818304837714bc098852f037603fc5b1859915e604bc519812b14ea16045fc86f91e7a1764676809b067d16660958a75100a1c1c375812f14662fe42c0c6cd1711156e15981068a5f0c140dd8b9b060709e4181409387fe024a182c1bb060a2e6a0ddc1bb026206ec29780ff0d521b345a7812b14b60b84272812f142631e437c8f3d09d210442ec81190136) (ReplayFast.packedGroup 6 0x14c357831302522afa189c12904ee0c4a1d1c9fb09362a121ccc79b09350c4e3558ad680a7014c357839900a60c4c357801702521d9c581827d09ba16f41f8813b04aa302c608872716022bfc308862913fa11a420b83ff0ae61ecc3b2842f0622004c10185ad15f90c4e02986af06260e6609489948627014c357812502520c4a1cbc6ab15190dee3558a0286272a1c4fe820d09360f6407a84b50df21bf4375859d04fa1d9c3c987b31a5213745808313160611a420b85730ea60fe41ff839515fe134483684390d2d0c4e26e849b0dd61ecc27784b5079e2bfc1ff908109f2026c23a85c315f90b163068230858311c42ea427d8d562c1a12bc6a707d90366209840280d70c241bd40538d5e09dc09481df0bea12d407a84f109ba0b7c1628017058204f41d185390d5609545ff863f11fa18440258b5b207a0ffc20b857300d61ec43d980d910061e5c3a986eb0eca1a8c12b903507320e5c089842f0b9a014c13e860106250e8e1358308858b13742fa84b509e214e43ca82c517fe1d8424d820d07b2012c375859d07fe1ecc34c8f650746420427c862f0406026c81f840f0f7519a62ba86688beb04a413b8125060116ce234846f1685098620084f88287102c1cd85b30286098438280590be917562348b188b6717541cd85b30406054419587fe8873184421c4527957a126c51c43d98316149a0bac22705ae3cb41ec417382ea05cc0bf8e028be70c347ea85430be51fd68138e270be50f4e000902707a51fc60bb8e2c849f089c0ac877301d2093a3f5c7eb1b0a3a9c0bb8e748fdf1fbc5a3436986da0da23f7c6a916f11fae3f5817102fa365a3f5cec702de37821b6c7eb06da1efa3f5c36706e60dd46d943619b9a419c1b08dbc86d30da46e547e99bae3c740bb8ec08fcf051c51f451b8a361a223f0c6fb0fa11f76266816688a7105c23684528fb31a84743474f946a1ab450a474d8d7a1d0c78d423f8c3a03745f48f5b047d08d633a8e8682071bac11a810282ab0b2c26a901d02a91d263568b1e81db410c07644f585aa0852114c2270e9a1d3c35087451e35035e1078454800f035c27a8007045208ea22ac2ad1be5028e32780e908aa1d24051423d856639ac30e823c838f105c23681c68edb16140ea876c8fab16142f9437fa0160dfa3d5c7ab0ee517462e887d38eae1f46168820f05e507be027872b03dd1f368328d7f0bf51f2e3288fc882bb06441728223057a116c2de8255092e057428147c78c2214223e2c40f00011f0e0408ca709511f0625f907e8f7f3be4789836f1b991ef6733844f1dad08261048cb08f5f103c6f647338d4e1cca3d6c6ab16c11eae386880718b10fb63558b22860f0c1c1f647a9850a08e21dfc97909522572184ca730c962cb2151c6af0d4e2a8a050c0a1061107761708f3d100633b404d83bf03ba172c22382a30d451e9e10b804e8f4b1abc4b7479d8d5625ca233c40f08cd1e5635786ab15411e3e35386ab15791e2e35789788f131aac4c14029801200a230ac6af0c291e1e3538a188ee3051c52043a18bb20e82399c6ab14711bce3558ae68ccb1aac33246f18d5628a236fc6ab155d1afe1fd83ff13791ac61fd83888caf0b7c804463d80fe276a0f5c63903d5188e311807d00fe2792311c94512b5170e2078cd68b330b242cc400f8016003a054c4190b8501ae26d80a880cf01ac03345b38d1a188a1c0c2a90701121e60c8486827b005c09e452d8d0214b228dc5490a3503be15580ee815312bc054429d89d20a72293c2b70a4d15ce25a84f889e718fc4ff449f8baa195c1a5909e88cf0b841a184eb1e7a200c08c809b17ca1fac2e58c3d08cd050616281410d350c563538b2e83b319640ec4313862a0c4c27944078d4e2b621d1c2c50c7a1a62180c6ab142d08be2078be4845b29f403f8ace83330e8c0cc415582aa00e403c421d89d61df47824029832200a20fccfff03f5020e001822f053d005e379808303f211ec00b85ee83f3020c13a808304de07e422d82550de2349436241f9802e1bcc2f741bd92f61bd423141b98d1e318200dc937080e073200bc08303721bcc0fc801704de06f4137846310be08b400d401785ca08740c882bd077e07742b985b304ea09bc0fd844708c6005c7f1849f054907e604181b9043a1e041728191057a07e413a826f060206f484d41f98372020c37983bf03ba09bc223822c837307e40dc84130d6216fc2fd858d0e66107c21946618d5627ea0fcc6610d6206e409d86f30b7e102c63685d507c607e42c8854108fe100402dc6ab00b519860dc80450d6206e437985bf09d6102c63685d51fba17ec2c8897b0a8211fc27b8a7f0c1738fc05e8da083830594798856d0be506e6041812d0d6209bc09481b90de630ac36f860b048600340e086608c1706e404186df0d6209bc61586f30c161986355805b00ca19820e0c5bd04aa07040e7460b88b6095463d8c5d0a7a182a332c6a715f119863538af918ca2cfa305c34b0b210ece3308462806f0ecc01b41b981061bcc0dc826f07d608b20dcc1b901061ac413786f304ea30ac2f180b70cca335c3b8847e8373020c13785d50d621bcc0dc83df045b118c35f909a837313ac0418781057a17ec05b81d50372107c34682f5054a182c230415d85221ef2014c15d045a00a4152400f801e1b5a3c0c00300a2))) (q (q (ReplayFast.packedGroup 6 0x195c1398b268193024c03780c904bf049430a40c9803a093c03780f70a521c1c139858881271abc127806f003a032415189e904be2a644bb84b509ba0ffc2ac86f9100601f415980f505be024c24e8a3b01363a6c5488ea503c61a8c62c864901e200442e18a9b0d622a5a12fc06f0d5e03244f482a3049e00742dd869d05ce429c1478a9b17d21be479e852904be28ea064c2df09ba1abc353824f00de0074158820d03160c042ea8321012a283c1ff84b100fe0efc5088273140a0324752848b17e2103c5068311076e0982064c6e50f62032413084f90136283423485c301e10efe1588d2904e6166c2ce8754864301bc18085d50d5e16ec34e82e7051e1c6c12f89dc8603062c00e820d05620c0212fc4d104bd0c0625a904100f610f2127c06f07b201bc3ca84f10a72007412783ef0096160c35586af024a297a12fc4ef07d2097a127c01d00de1e54122807b0316083415884b520821be479e852901ea093c02583ff093a026c35586af1d4a297c74d8b2c849f091407a879503160ac427885390d561abc7528a5f165a0fa474d42458d5e0c02037c24f048a01bc23d82ff04aa04f430882790cc21e1c3558aea80df04b413c8245064201bc3798623003a025412782bf04663e3c17e824686431aac5424245849e01bc00e824508f6116c17f8255095a184409e84db002e09e4094826f06420ffc1df85590d561ea21dfc6f90dd63cf43d98529087613e2190c6f10f0e1aac5c0424584f204b40378095049e0afc1198f8f003a09bc17e8129064209143b382111be90c8629483210e121bc43a283ff0962160c22889e713e219d421a43a78d5627c2190c5290e0e1bac25a855b0d561102127c24f04f21992153c79b0231093e094801d04f216c429487070dd6093c3c7849b025a1cca127c13d04de093c203406f825a01ba08cc4db080211bc27c406f84f2421400e87330cca01bc09485b080df12d429487070dd641045f4878f080604f425a82330a521c1c375832100b611bc1f6401d803a049403787f7003a04a41e784f112fe258485280f5056604644048be901ba1be437e86eb0f261ecc35784dd13560a9c09e82730f161ffc0c58ea4854f11a420b83a68233429415980f509e225fc1f882730f161ffc0c586af1d4a1be41df406f8fee13c41f7908517fe16ec09d90a512fe0f3c1538d290f1620240c5806f04e61ffa037cbe90df203d4752401d8fee1a2c11984f1023212144bf863101f2066c1658e731816146413982ef00f200740378ff88e031abc4d583b9135118c67cd848584f204b44b087f7023218c43ce8485027a03dc13786ab12ce269422089830566156c0c58700890b04b4242826f0d56259c4e5902b1349121623d84848c631aac4c8448585ba09bc3558983134a062c1588484823313743fb84f107de42142dd82e712fe1e9469486110c6218a41708809214a1e1c5f480f10df23cf408c809b04062eb2404c6af13591ffe35789a08ffb09e42f744a18d4e12823fbc5ef04f21692282c4b50a091f4e267810e899711a41cc43c585b203a41e2449d9e6a156a242c0f709950f161e2848509391f3e10f8f568f870aa460141178552045a3d6c0750771070e15881c28a0b2d7484a85048f53278c1278a088f2f187c3c3c4690b251dc63558a4e8ecf1aac3b8424f85ba093a3a9c6ab16b510c63578766874f10c41d384f88e4f1dcc79e87d28b131a9c56c8657165d13ce3568a7a895f12c451584f314d112362108432869316241a44309828e1232130c4af04c10bae1599018858b0adc3e141eb88920c2206cc5b701b106ce00481b282970bac0f5400f8296003a013c5df004d0a6e1d18ac0824708cc09140d381a60b120fcc29b03f1190e1648e6e8ac340542b0432d896a12c44f543218642156c03a86010f9e150c19646018f9e333c20d864280af015c30046bf8d66066a33bc2b1028e408231bc447024114d63d481a8891b085c5b8432b88360cac0e9840b09190f3680083cd00f10fa620583e880d3102c26885bb17fe1a5c2f88d351bca0a3431480688997089c6638772894313c435f84a1138d11067c98534865b2f847ba40a589961104221841d065a0292085c41902161df21cec4cb01f613b420c845f1fe219dc347839d066d10fe2678fcb087e18dc84946e7865a110a31fcacb1ef22b122cdca0b1ef2281214ac2950b3518f601d8bcc8c1b306c099414189aa39cc2d481408c172a6c2348a9c848b18f41228a3c8c03111c808856d072117d62b585908a4f149c4ec43bf877e26aa0f9c6af0dcd011602281f318810e7e357839e87330e642b945d58d5e1e1a2e6c35f1e19119e53f860b212110e62488f9887670ecc22f412384ea048a203c6ab0d4e2cfa201c6a70d562e5a034c5850bca17ac0348030824709dc35787ad04ee100c09183a30096005c3ca858303bd100e357805307f71aac52f412384ee048a1f6c40108a1048e617812287470fb41d186af04f22afa1f6c3a30d562b0a130c47504c10e8e13b83a287730fec1dc43cf8d5e261a1d1c05307b20fb433284df025a0f3c3b086ab13222bac234847515e204f456f83a308ce1be21e7c12d09be1d8484283cf0de61aac4c883ff09f21ec43d98f3d0dd60e8c137813d0ee62b221f6c6ab148d0f6635586af15ad0f3e25a84af13ed0c4e357840680a7) (ReplayFast.packedGroup 6 0x662ec85bb09a201a41f4840b1ee613ec2f84011803600640088045090e03cc06483ef1ce6167406c84dd0d5e405454c8a9b152e1eb403c40f38032011400d80c9202a0fbc739859d01e6132406c86bf01e21abc83b84dd0cde16cc27c87b30e561e9a079ce730b3a0fbc80a880909ba01e403a870101b30c040cd40c98022006c182405b85ce34d431481d300d1011600d8019008a1e5400b813d04aa16f40b386111ce6133435780f2808b011402d40938d5e40f202dc01b03be012c03f83ff0562067400c8233028e085c02d860f1ce60554308859d0002013c39687310e561cf436587590b56103c11d905505021f0a02dc01b03be085c025807f07fe00640088245093613d484086ff0dfa026c374872f0e7a16ac82a80c903be0ffc049805b20790326027859d028e13343e386968127077c26e839880b7176411740458036077c00c83ef048a126c37e873d0dfe1cbc03d82e70c22051c10b85088037004400c815d04f204b400d83a7008a004400c827902ba421400d86df04421764094826f01ea0acc2ac86f91e723cf43558a951482089c16c8ced050e026c0c48ec880370114008801902ba42140968095057e08cc7c782790442006a022c01100320574842812d012a0afc1198f8f04de09e402289630f12020402d809309ee26ec06e87ae812712a437e873d0d56272c4d284cd202e19da02dc081028e37ea022c6ab1389006e123809300fe1bc200cc4f100b614e400c858f0b4a004411985d9081e01bc2f8821f204e0a8c0a3800109ee0ffc1168bd9008a18540788273003603a4732401980b60e7c06c8011003207cc06480f909e214e42d28233024a185426f82610f621ed479e86e902320b1c0b0813d0ee6006a0b0c1910bb20ba43e782010a1a1db40af81d507c5046600885d900b61694200823305461fd40a385ab0002102c11640d98022016c00c81f3019216942008233040e087c151814700ca049430a84df04c21ed437480cd0b5601d4116840b07a503262d284010baa0e2426f83c70c29016e13c805a812701ec123405b80b604f43c781470bde085c00c840300220884119812d0e6603742ec87f51ca5016e00c84030bde0044110812d0e6603643cb8be9038e1e3c37f807b0126085c39783ff009e34445c7401b8d5e0c5200cc1190032004402d813d043e006c27880c90a71006e27882c70fa63ec40f4821f032214e42678233073e10fc00d846f08361074221876d010a404c281822b02c2075202dc11909e214e4008805b02320a8c0a3823301fa16940bb81e3045a0ffc3e2422d8d5e1d420f1c1190b4a0e7c23780651b0105de27885390b4a0ed41cf84010816000208cc12d00331abc00c80d90baa12cc27885390b4a04f4008821f02ee1d442ac86eb0f660464064839e82ef004410f84d881b304f4094827904de16c43e58406803b01d41e44019803a13c429c80110032016e0c281ba803300742ea85a50546126c37587b30dfe1cbc37486f90e8201ec25984f10a72004408c839f0b1e006404a875107fe01bc29c807b0466081c06680fd028e0b146fe8cc304e60a0c1428177165e19441284019803216743d3401d803a06ec008805b030a1cca02dc0110376036451581850bde1e3c82086ff0dd215fc2f7807b094209fc02d40d98442176462a840b073602d42db85f90636313a064c58f00df176438f401d80de1ff400e8a2b012a1a9c15986530dd61ecc08c82790d4e1aac00882210f1e3ccc5c7805b07fe103c295401d803a01be13c8732803b1aac3538011044212d43fe82790466149c37587b30232016c06c8600802301bc008813d003a0f641898c0b07e2095430886af13ea1e1c568401d8d5e004409e84db002e01bc00e80c904aa16f40b3813b0c2239cc25684cd01e6304431481e308d2105c3c38a0f077a1ecc3b2842f0622004c10185ad1419078e5088b4d0ab21bac3d981191686080c2c786dc81e71aac81e8a170b261d4a064c011002e01bc00e80c90d4e03cc8379095011a1d441ff845104bd03ce163808d024a1f4c3a8861500ea0ffc10885a2819301bc008813d003a17541c080f501921d441ff855900fa1be437f8f3d0dd214a430a86a701e6200c04d8e9b165e3a940f18c58819301bc25985d509e214e4008813d09b6005c00e86a705be03240f9850517d21e1c20086f90c220e7c401858f1566309c34440c9802216fc09e806f003a32d400c8075073e0a9c2ad40118d5e0042049c4db0995004603780930626093c00e84dd002240541f78e7303360654568822d159e16741ff83b9159a0d2413980f1158a11a432883c5024a290a008c01d00de024c1f989f500f61374189824f0192025456783ff00222b4406e86b10f5e2b32008c3ff096a410437587b30dfe1e0c37c88031e7a01ec3488d29099a1c442a682730c7e00442ce85b50b520a3c07883bb18b21dcc08c83950b96290c56684ef081e0c1a064c01d00de024c1f984b520821bac3d984dd0626093c17390a70c222b443c3826101e20c8c56640938d5e01bc06482a301260fbc1279015032a066c00e83211536182c23a8349152d0c861f78a9907fe41dc22881251475032635780c886030d142b040c9803a024c127806f019240541f78e7303361674180812509ba161452b8a5900fe0ee43648a54860303dc29485830e0e)) (q (ReplayFast.packedGroup 6 0xa400c812f024500a600c8c1b002200a400c812f0186048a014c01904d6004400c812f024a0364119804b019100660978018804b19e47904019802200644cd802504e62bec0968b050d522c84605812515162934361819e804b004400c8b1f0d5a02b200cc12d00321aa401240198022009400c89b100522a7c04480ab16a2029400880890052049452e801116560b640748227153e194404940ab80222cac11385a100fe194416d87a70e5e1d1c12980e904b10296308861f16b21b9c7e5832b0885022613980a4803f004420584d316b212e42ce81391ee617c4044858b003d00a6008812514ba03b40148018814b0094348853880e70ad425e85a10f6e0a1435b4025802200940398273167a1f2c6034073802203bc03980ab024a04641f7860f1ce618442ce80a5147e294c533896b0fce01fc7d98676814b004416a87cb1526029459b4119802225c43e589a281df04940088a5d00e603b63e58b2a81570094243801880e709cc012c125002201cc05580250d5a29dc3e58b3a8157004460581550596138400c80ef05aa02ac3568a77157203b43e9807504320f2c3ac872b0e76051c0f785cf0a1103b622485d904320f2c3ab875d1e7a1c8c3c8809b028e04640c081570ff603b43074119802202f40328001081e2dda077c011181600644d88a5d00222d9454f815501de00442ec8a9f05961f4c03a860f1ce618ec316859d0b5200c43d3815f0e521cb479e872119da0c2404d8b470b4e31ca077c01116ca0ba416584d50d1603e45ac846d0c1e39cc82185110a86023c018860704d2085c0a381ed1cf902ae00887c880e70044610402580222cac5b2826714b900660978011004a046409681250022009400c8073023a004401280ab003201cc07789a3002225c44d882af0e4d03be60d812280e700444cd8afb149a2c1416b80e909c6027c08d870d01de0abc03940ef80222c840778c0b151500660968125015600941368018826b1aa44d8412380220a2a00cc011160a1aa40088a4d13362c1458587070e56084c59083ef181639cc58980191515046614d811d131d02ae012812d015603cc08ac0d912fd03ce008874881b3004408e40c98ec22722061c5210022145a056c12d160902ae00889b1023a2c12025c04b002204744b889d505f2268a025c011163e2bec17c8a4c804b049401286a900950096097812d0049024e33b873904a50096008804b14ba024c0088ad51362027c0128a9f041a02ac1398b2a81570b7407b82b501d2089c32881151e761c1c38587090d7a1cd43a281e10155009600882c715aa027c0618b59011a1f4c648801100ea2d4405683f907fa2d1c2c78ca307260d1c1a28325004a004c31584228187004456a8b0b0e0e1fe404f84e301ee105c25c8479018602345a840c380220eac1d48c910159024e0088c470095014e008812d1361012e09780110126014c0258af715120fbc7398c0b15ca167454180a580fe08640f740938022014c097898e80a704bc029407384260b443f28b0a80a7004402582d100a6275c0398a7880a7004402580530d5a024c53b83ef202a39cc6058a6714d6167451f807f1b0603643988baf14c5024e16880739616016e79e87570f85014e008804b12e203dc35689d51816260413989a301d219440ba404b825a012c008812f07de2d9a025c011025e29745b38b5113622b5440284d50e0e1cac73981670b3a2a7c15881ae808b18440524029858e03e403985d9043e0644174850d0f9e057c01481d50399006e82e896e802f0b1c0128f4c8023005c1e38010802f1abc00b801b008a09dc1fd40118d5e011409184db0022014c09a8761185e046400b801b07f6295c52c8c1918360ffc2348a3b07322772022c011008a005c00d80110d5e2922022c3c700a500662ce82ab0e95005e00b83f902320ffc0228277008a006c008843100321abc57f401987de04ec2dd82e71a6a00643148203132d011600d801109e214e40cd8c2f0095005e088801b09e204d4022860d026a011461787610232006c008804b0962016c3ca801704aa16f40b38c7d012618bc739849708a2030c1d1405b8d5e04d40648e730b3a01146178761032a04640a0801b009601fc26f87530772305482a40458d5e04d40648e730b3a004400d819b00b64054022848701e6046426f8aff160201fc1dc80d915f9016e008801b033604d402d804481e7006c0088176808b004400d819b026a04641d1816101e6067460583f1027a011423486af160103ce00883a302c2046435780f283371abc13e4161826a006c008813b02c205de3578a8682c3046429487070dd604d41f7801b0022126c35789fc826b006c008843109e209dc29c4119803613c44bf827700360044357899481e7006c0088aff0b062a1a064c01b0e3500b627583f70bba0eca00dc27504f2006c00881290ee1006e13a827901e603248428011005a06740ae8167027a006c1d184ad08a20ffc3558b14805b04b408c80f301920afc8428011012a0dec24d807b0df23cf429483a304423e3c10b8df51c1637ac6a28df1026a13dc02f816f02fa38248408dff1c1a00b404e853d0ada164474783871c090466008839681e7004435582791339032613a801104f2095a034c5d91d92026c67640458a523cf43d884df08a215cc257832c803711c4160847b1519) (ReplayFast.packedGroup 6 0xd24100832d05521f8483f40c3873208943fa8120815b1acc1f083eb0be217e40ea82248097426c248812b0a8e1a0c34286550c920f1c13b82730d6604a4092804b03261a5a025c0c3081e02b41cc82fb01aa026c02586a9043a06bc054c2e90aca0aaa025c04b04b1023e19580d9043a3a6c07d808b0ba6095c155855901ba1bf43c98273049e023c21b8253015210ca1cdc5bd18220954314801304061f5219bc0fb0736134419b856287a70f4c6b28e3702de38ca1e9c3d31ab205c46ab43d382fa1fc21aec3cf06ba37521e8c0011d7a3ea46c643cf86c20f341b9835b1b810f361bb83750b990d861b0906706f20d8c78443c9851230121e2c61f0fd50da67d183330f7219021b2c2cf18050d5e01d878c85f7368c17d8edb06f23b7217dc36306ca3bb20d9c2fb13e6154c0d942fb85f61aa44f442fb826206ca0afc1d9028e0832076c22104460da4076859d05f6081c1b6835700ea01fc03d815f18de05521abc36d01b20a6c15883570e623ce409683c502a90d5e096836d01b20a6c158815506ae0f163b78113069242140af435781b20a6c158814703520a142ce86fd0e7a08ec30886990d260d220d6c6ff0dfa1cbc39e853481db04a4111836906da081c1ab83c502be42141a481ad0e0e1bac07641ad86da0da41e2815f210a0d2406c829b028e33b4205901f000202e40d687311e7203b63b780ec878b036414d82b1028e01fc0d687311e72044c076c12d02a9024e0768092877f0af41118bfa877b0cb415682cf175204d21ddc53f0a8a17ea1dcc13d02b20ba2171c2e30cfa07521dbc3eb0bf106160c2829687530cb435481ae874f171c0c2897a802300443a743a380220f720a4c011029101860088060873f00447de4399802232421cbc01117e50e56008881e871300447b34381802225321bdc01113450db6008898e86d300445414357802229121a4c01115ed0d1e0088b9e868b00445c6432d802228da195c01113610c960088b8a864700444e14321802211f218ac01109010c4e00884828613004456343078022281a182c01115f50c060088b3685ef004459842e980222caa16ec01116750b2e0088b3c858f00445b942c580222722160c01116fd0ad60088a6a855f004459c42ab80222d62153c01115d10a8e0088b92852f00445ca429380222ada148c011145d0a3e0088b9885170044531427f8022278213ec01114a509a60088a4c84c3004452e425f802229da12cc01116cd095e0088b5084a700445a3424f80222d92122c011151508be0088b12845b00444cd422b80222c6a10ec011160908360088b1e8403004459041f9802226020f9c011152507b60088aba83d3004451f41e380222ab20f0c011153d077e0088ab483b3004455c41b3802227ba0d7c0111429067e0088a1e833700445134195802228020bcc011145905de0088a3482eb00444b2416b802227520b0c01113ad057e0088ae482ab00444fc414180222bba09ec01115a904e60088af4826b004453c411d80222de208dc01116d504660088b76821f00444dc410d80222b7207cc011154d03be077817b02fa2eda077cbcb02f232ca055c6a516910286346868f006100868148c78803f004409780ef0156043c269808d0032129c07c80a100220494097810d14ba03bc5828017153e043c0468019094e00445b382b9003e2b54139818b00422caa00fc5d905ee007c04d865e821b00440778125025e390409782d501de043c00c84a7002e04341e5812f0eae3cf43548011100a33b41e88af6821f023400c84a701f2043c26780a1974206e4050410f825e03bc0618011021e03bc097801702322a7c5828b59168e2d9c5a8861f00fe168435a880117c50466008810f01de04bc00b8a8f05aa043410c82f30eba1ba43548b8d0b562de2087c08d00321bbc253410d8022332a077c019094e1afc04640ed81da292c30b8a5081db18643bf408d825e00a203cc5df0db500a629c8019094e01e4739808d20020f3401d8028811b183c73985430596135400c84a701f2410c288808c81930da41b680c90f7e0dac77e40c986ee420a047c01116ca2c1430e8b58811b023c0d8821c8113004454f81471609021e0088f6c810b004454f82171361017600886ad16ed005e0968019094e022416380f9002e017406482e3043e184c148810d010e13ac05790611885017600c84a70112017432c801701f20b1c0928ffb05de076404682e31fc6003401486ef06660212056c0110fdd02162c5868307c606cc2a7405d802e049400c84a707ea0b1c362810e802f02241638019094e032432c82e300ba02140c8821f002d0216008805d0192006425380890cb204940b5812f010a02b414b8683192203bc0088a890c923904076804b055e0bcc68b8756809700440258af681df004456a8b0516ce29745958b5902b2027c30f8e3881db004404f8cae80bb022400c84a701920b8c32a82c700ba064410f876d1e7d017600c84a7069a032437a805c81ab0fdc2f38c388193006437084a6802f184c00b81cd010e035410f829303f1030e00880aa815b004409780ab93621aa44eb40858032129c04484d506ae118c1a686d5010902963c28030811304bc04440938c0a29ea044cc0b0a71012e0088b21167a0aa42e840298afe171200cc12d00220064097811d002200a409781348053)))) (q (q (ReplayFast.packedGroup 6 0x143c2ec897c801f0b94111829f02d212240db8027001e05ca041c19105ca0af411185e10106034c14f81690912383c31a81b681a7287407280390a06054c2898777197e0a9406982310e2638f2041c2230bc2064417282bd0c66319c1df8e871c7a199a02fc19105ca0af41118145039a18cc1df80271c7a005404180ef054a1b5c1264007840203dc00b832d056603d429c82cb068e193416d822707020d241cb82111e361d343a18747031206340c786eb0e761c8c0038145077e044c1a240078566089c81082390306060430d857d00be001a07bc2cb068e080432682db044e14e40f682b1028e03f41a4818b035a1d3403d80f7065a049c09a40fd8a720d1c165822101fa04b419640fd840207b40a382170c9a089c03d823d052e03f473e8fe71d0e19ec1868e84835b3c6c104872f0e8d05d60b0811586f606b408a82ff044611ec0ba82c504ea08b4222839b02d5045613a81f9210a0c8c15f837b045a04b41588175028e070c16284cd0d36184408a9020835b25fc1bd832b037a06b40ba41bd9836007a0d6c277045a06b412a83f10c223e1c16241ad844e06b485382e71f420b120d6c1f9059e0854191408584360212040c03d0102078a0d4c1ed00ea01f40e88389068903ce079821c83270364084410381ea0aa403d81028217004c0994109803e04ca03fc361079e0f341ae8dbe80e7004c078404f803e013c10e84f50329013e039801f021213d40a3821900fe330c027832c80ff007c08484f5028e0ac4396872b02161cf43ac817900fe06a411c407f828e0e940ce809500fe064a039c01f021213d40a38219056201cc196804f0e5a1cac39e87590359042e39587590e5a1cf408481470562042c0d6c23b03530a041e5410b8e561d643988f39003e042427a82b1074a067404a807f021605dc13983650361042e0a3819d01fa19ec6fd404f803e042427a814704320ac41d2819d012a01fc02781a90b3a0a0c14287c30eb21cec11c8509032605e4266810a832710b42158dfb0c42384a084c01f035e042483987308213067400f8085011201fc0d784bf0212037415582b1009e06a4661859d050a096426682b1021608ec08ad0730e7d042e308869682130ac40d68108820b036400f4081820a0c8c0408174820b01fc03d819a816b1a945aa40ad89864012055c0ad01562d2a056c6a90d5a2dea053c2d505be04f2047c5850b16028201ec07d00fe06ca014c29b02aa2fa41534013825600f40948013014e00a400880b5014e004c07980b501320b3474d8013078e04a404780ad02720c2407dc445054d02b6156897f0d5a02b2047c129002613b407d808e816b3a6c0948013014e00a427680fb037a023e791834b021500f60948013014e00a401e84ed016a08740d7824f020a06f4155823f03c21a940478258816b004c1e380b5022a1ab409c4115855a029c0948013007a13b4168897f0426041417987590d5a1bac1068be9054504167f88f2307ae110c7ea83e107d6327206bc10509760b0205ac1290026029c0148010815b152c15140a7802604a408a403d825613b40948013014e02d401e8e9b015a0d2c04c8289007603ec06b810b821614e206bc5391a5a419419885490eee1b1434f40b588660ca420f840f04061b6a01ec4ed0252004c01e80ad07d60f941f0819301ae02d20dec21d035e0ba41558445049d06c617d830681af15147c440b589da004c056834b014e00ec0508331016a1b147f083d5083e054205ac013025202d2056cf2308c60ecc3bb856f0e0a0cc201ec0a7007a004c1e3812909da09ac0de80c301ae426c79184630922107c32e80ad20ca0cc42a485390d3e0b241128d7f024102b619786450a7202b434b40d7814e00ec009834b07c20fac81181b101ae107c14c815108710a6683285f08363004c09481938e0614e206bc4ed08c2004c81183eb07c20d2c06b85450be104161568bf9020a052e11780dd0581035e094801301420cc405ac3370a71029e00980b5014e1084246909b0696052c28587df01ad02d6009812909da3a6c04c8289053202d41a1857f19ae3e341d940b583263fc405a87770669064e1b4853881af142c79587770e39030e1cc832b041e0db2056c5c10811012e15586a9052d004e092804b0256175c2768ff1078e06f413b8273025202b41ca8013045a0db40ba80d70589004e139804b02560f1c0948277037a13b47f885d7024a02b41ca8399006602c4009829b02aa115415340b18292067c22a82c680670c1c1828455055d004e032804b1fc2107c25181b10d8a0f1c0de82770d6604a427680fb02b240dc6b58d8f1b320894009852f0b163644019851b1b1502b609e832b043a06bc17482530556056403280dd1ad5012e1e381bd04ee09cc09486490d0a04ac09280c30732012c71780ad027a0ba41298159184902b60de827704e60e540c9829b02aa1154153854d0d520d22025c129078e09cc13b86490256030c09286850caa13b407d804b08b202b41ed8099053202c425541939c5e064c1e4868b0d520b2a1e4c193060e0c1422a8117055e1d6405a86eb05f72fe4180419382b20354612814881ab10d43ad811681870cac116836d06f60aa43e8875b086902c6248909b07be09dc3428433095a1a0c0de86b30816030c171859909ae110c49b83c900ea02c43f5869304b2) (q (ReplayFast.packedGroup 6 0x94a043c0b10132016c02e82531352124c26284fd1682155463c8acd0df23cf4676809b0bb21c52010c05d00b626a40108707100a33b4566809b00b601742d782528043017402d8b430042021c058805b00ba1bac135870e8043105c27280b10132017402d89a90222094c81586510ee603a43d582f915fa1c242e580a30d8e3fcc22b8b4b06760ec4010405d81ca04c40a4810f00ba03b40a382170162026403d82b703e21bfc39787a70412330c2ce810d18aa046a076c13104de001a072c13100ba05240a3810f0162026403d82b702520a2c076820b041102c6096805b025e094a02ec01701f1016e02e86a901ca299407286a901ee0b5402d8ae10426201479e875701de3d1c179405b80ba02c417880e50156016c3548b0f04da021c07b805d055a0d943ab87591e7a1bac6768bf9013604fc5b7405b80ba03943548a6500ba039435484e501f62b8402d8791013616ba02dc0f705aa016a07dc0f70426201479e8757022d03de07286a9137903be097805c81cb032c35680a280bb1aa408e80cb00b90096072867b0cda0092072c0e51e5219d478f40e58ce619fc79240a381ca028c5a440e582620462010cb410042295206ec3310e3a18f40d540d589221262069c4e70b2d03362a88581067d032e34882730aa6001a061cd99089e35d201ec03d144601ec55440b1825e0262051c11905e2154c0554099833e02642a98a208133067c35481311419021e0438b2502620bda043c0870aa60bda043c6a91665007604a80b6801f19ac0074017825a011c0968087013209bc02f827901b2005c13780070252097c106813909ca1f2c14781dd0df215640f8801d06490266137827900be0b72043c26f00be021c13c82dc810f0af4111826f05be04a402f81d7000e005c15d80d9073e084404386cf0382058c2df80150396062413c82290419021e0ac8211057a088c13782df0252017c0eb8007002e0aec06c839f18fe3204043809f1c6a3fec13c820d1f2a08a4147818905ea13ac3af408784f2097a00bc017010704b4023401784de036400b806380be09e40bb405f8d4a001a023c05f008e05ac13786a502e9017e0998047025225fa023c2a1025209cc19586a902e9009e013802d0746011c30f808d14722fa437c8f3d00be201457c405f88222fa437c8f3d0bb233b404d829c808f009c36c86a9172d00b659180270d521b62013c1310745003e3528138800f001c0ba802701b2003c2de8017005a088c23d845b02ba42a40948643038212440c48279008e018c04182b300be0c14117826902b201f404f8dff048638d2041c30702aa05dc0bc827f206e028c0cf84330521018e023839f00c60c1c0ca815502ee056416b82271d6219d43a64063808e017c031830506020abc13e807d01ba027c6f582431c51018e0ac8e59029605641cf807d022637fc37c84a504863a94033809f04d1011e023821100bf0c2409c80fb0535011e1088154805b05d4003802701b2003c00b8045005a081c06181910c850116022821d055a0652022c2a9056606ba016c175000e009c06c800f002e00b41808257033608bc16784550fba0b02016c175004e001c06c800f002e00b4182821d032a2fe437d8364805b05d40038027001e036400b802d043e011c022821f02aa06bc023836501aa1d5c79e88050ca201cc13f404785d206c418486eb0eb2045a022c22702261be43758f3d0e821d641b2813d1e362014328807304c100b60ba8007004e0364007839b04f5003e06c805f005a007c042800f008a02540408047048e389c0a68fe8805b017c3c080d9025a02040168279048a04b40d981f3044e04a40ec81e9047a099c0ef8293099a06e420c830b0696426a016c0d900be04b40408095057e3e3c10b8247060a08bc0ca84bf04f204a413490410df23cf42bc8773100a33b4223822b0536026c016405f840e036401982fd01b201140078081008e013c12b819b05aa07bc22a859d058234a43568324808f07840f181b305aa1bda022c22f009e0912019c12d003d009e0038175210a04140ba8007004e421409940278b76421406c8027008a017c09d8bff1a6a0b9c0428289051a053c16a862900c6074c0cb80310b0a17c41fc8413003e003c179875d0e461ba43ab8741006602c403280cb019a026c04c820501e2055c2bb86510302011c12881a7044e0912031c22503821a1c090405f81b2421413d4045a10a03640224027a10a036400f8027008b429c13d4027a10a08741748227035e0aac175813b0111003e04381af05660872003c175000e003c13c82cb004e04d416c81230402096400f821b077a0cb418184550309009e0918201044e0bb416d812904b2007c10d82a906ca0cb43ab875901ea1154401874100c61bac39d829703122fe41a2839d0606194462c90530b96055c3e7820503da047c0228676801f05d4003834904f2084416582d70246080412c801f05520cb422a836501aa0a5c3ab8f3d001e201409a400f8c923e443288302800f048c0ba853905960d1c10082270c9a03dc0ce8223057a005c196800705ca06440d4823d052e017c041800f039a18cc1df80270b7200540fd8fc70076034c7ea844281a73aa40bf8d86801f05d429c820105960d1c32680f7002e001c0ce832d04460af40c881a9044e08f414b805f01060b94007803902a6) (ReplayFast.packedGroup 6 0x358407280f71aba359406fc03b0a4641c204cc131000b026406f80e3000a085c0038691002e0382071c26f0131038635281ec81bf09e404c40cf835e093c0e382aa803300642534097812e086c10b80cf01be18747c28a8681bf3e1455040cf842e086c7c28a9a813301240c9409784361b62042c4e9010a1fcc74c408589d23f7474b8fb480c3086c0a44049825604a40248398801f003c09c4049825604a46188084805f19441744005808e086c10b824f002e0762001c02f00560124001806107c200142e383df03fe025c6ad8da71b1235dc0f2841102720504342844f1b55025e3eb800b0b8e008404b907102de3ab204bc02107be0f842e381ff0fae002c04b833f081604e42af8e3b1da60794756409780421f5c0058685012e0f7c1f084050986157c3de80ce800b012403083e1000615ac017834d07b60f7c00283df07c20cfc04bc065008d001600280971b36102c6bf40059b4e356c5db8bb509d61df4056800503fe36240f2834902721a1c6314005800a3fc204bcda71fca36a42138097000a339204bcda71ab607fc6c481e515d60a9c3438f6118c62bb2030c0030092021c29f831b013204745da80df012e018206fc099023a2ed4043853f0006037c0244099810e14fc00180491956026406fc7d700161c7419a85f707ce050a04cc00300920264030c08700c2039c2738f831afd018603083eb0bed026665580870a7e0c6c04bc03b012e1c72001c0490ad614ec0018590810f021c08e80e51b35021e6cf80211d9d000e02485e90d0a000c6d585df01bd000e29d831b0b3a000c2b5811d00423bac76784650132038427580871afe0e9c23f40d581ce035427380e320c9038602c80b701fd02662278e68809301b42f48049022e01b40828d9b0da600bc0158da5039e02643428dab0bc6037e3508da68133045c0828d9b0da635140d380de809301b40178d9d00423b3436980490d0a17a40e7809901bf10440ec40499dca178c3508ee0805f0124017406d80da367c08b8ed880db043c08e8d9c80c302dc023402f805e3f942b48061022e19d47724061805e3f942b486751b5500be017853f0dc6018408b8da90ce236aa030cee30ce23b92024c66b0ad6408c7f2802f805e008433d8ed4805f19ec6d4402b9cfa35ec015866b005e03ec08b80211cfe39e48118e76805f00ac73e82351af601240368e7f005601846bd8e7d070639dc0178e850d76109c3b487a3028d00be0368e7f070600bc068852d02ae3a52068c4c320963a52017c06d1cfe15a4301853d006235ec1c18e77005e00ac030866b1cfa057421281470f423d8c09f85331d02016c2d4830c80db00ac2bd8fe6805735ec73e802b01f6008473f8e770a7e1b8c7438d7b1cfa00ac07d8e7f023a00042f1813c8057398472980d11af600ac09a8e791cfa01b41c183851cee00040b184291d0a04ec08d86870f420e941d683af0fc63a046fa87ed01c208cc08080950bbe16f474185f30fb101b609a8e791cc201b406f8e9c80db35ec72981351cf2398473e81450f3e01b4451824b0c6d04f63508e828093012473c4135809235ea08dc13b1eba04f2030c0611d3a3982030ce7d02363f9c6bd844900c1037e06f812080c3012473c83831cee39f472984291d2a3a1435d87690f4619ec09d40499cfa045c73e8161009204d40308159067605a4742813101e2139c0ab8f230a5905a6024816a825b03540fe406182b2018473b80491cfa04d41c38685025a10940b441359cfa39fc7f38557028a3dbc09a412d9cfa0eec0ae8e850cf604b40a2416b9cfa05ac2158e5282d739f40b4c147025b1e7c7d5812c82b339f40ac8e8682c7109c35d8f5d0275018619d830f07161054030876306760c3c1c78e7d1f560e2c02485e31d06157409a8161889a3982030c33b061e0e3c73e86bb1d0a0584335868100c23a1a0b0c33b061e0e3c73e86bb1d0a14f41c5802f0bd23a04299813f084a0564743815d8c06016c32241598cea01820abc415037d0556098804682a7055c0aa815314b1055e0aa8a5901961ab4536415582620ad20a9c6a914dd054615d82b90365053e1208a1c829b13a4023414b8d0a1b120a4cad1042226b20a3c351064105161a88314827f0d4418e413d86a20c6209dc351062504d61a88340825b0d4419e402186de0082093c37100410196032802082470ff4010411f86d6008208ec3750041046e2398020823311ac010411786c6008208ac35f0041043e1ad8020821b0d64010410586aa008207ec353004103ee1bc802081f30ddc01040f786e60082077c6ad0d522e3a076c6ad0d522be2072c3670041033e0789033037502ce2758f2f069a176c0cc80b28193195433e4081817e355201ecd4b0ed602043e68daf025e00f42148d70810303640198080816335b46b880bf1aa502ae06483930041002600489370e320f0439b400f801e0d22051c5d90ae102862db815101423d6204cc1e7013237dc0d18e16813306840d28e92810f1de40a840838106276435689b481071a9435489b280ff0e4403f802080bb0e34067802080b70364023405386220082023c047010625fa023c273022a058402386a900a5008602d805d04a6148c02e805b04a600840958a548043017401080ab00b601742a982528043017402d8021168a021c0658b4a810f021c02d805d0aa2))) (q (q (ReplayFast.packedGroup 6 0x4940088049019609640f080890ede1c940c34005805e00ec00280d90052015c130802b00fe02ac1d38a1d07a2418c07b81231b22095c5ec83b8805f00a402b826100560ba406c821d044e032c12c812500220aec0178004807700a402b826100560ba406c821d044e032c12c812500220aec0028065005f103c2c783b50722095c01d8343022630c40dd86f907721ae4017874104a1015e0888192805300a40158192802709240f8400180b6104402d80010cb2034a000c06700b604c400984eb0d9a13fc06984c704d600040358fd30e32098c02b407181de02d45a9406b800202aa033c05b01ce104402dc01304de019a02bc7eb20c619ec013404f823a043c0728dac804f1b0401380928097012c0278cfb01f62f02027c11d01ee2f22025c0571789011602281550d5a26aa022c9c5008a032c4e3404582aa1aa44d5402b825209cc00fc047003e14e43b084cd01e6059c09280491fda011435680890b2a00aa022c011049e07640af82d5009e01ec1e583250eb20b9c395873b0f8d007e094800580b6007c0088005000e012c02280a8809701c40034045800a00a63548006800b016c00f806704e603cc00280cf00e50016033805b008e001400f804500d609cc07980a700220bcc3ac86eb17f2035c0148be90206012c04581de80e31aa410e406b878e019e02d8108800704840018da080c704bc019c05b006501860308ef71b5e045c778406180c236f40828dca80c300840868f0680bb03e40168d7f1e39015e67b80f91a1901366eb81151e1d00fe22381fc806f00dc77f80fb1e0500de09380211e3900b608f811d1dfd00060168d7f006e0004028826b091e1244046801302661184263830d010601341318097038900de32c86c4805b130c267810a80031794135808d002604cc14e8491091e09ac230865b011a004c09984c70c4e179422f856b1afe17ac24b8495016600c42a08639010601940008095044a00fc0574001833a09740008ddb215a008c6d880eb1ae5000601680e51ba200046b88d4b1b9e10ac11b8036805b35bc6be8db9046e19ec01640538246020a028c0871da23b9c08f8da0809b123c248905f0a8217d422e4011809a004406583a880230044026c26f00c500f61bf9040807707840278256807307540524035840e00d401c8005007600f41f58570807b328c01d4039807a00e4002803b0cc6139c1a18575076500f6002840d007500d6002803b081a00d201cc00500a200ec2eb80f1081a081c01e85d9074215c401c804d1aa2374c0608e20807b0014274803b05861034103806108da014c01e4051800a00ec2069059000a00ec2eb80f1081a081c028804d00a715c460f83eb00690146002803b081a393c78b8039018a3892026c21b03d500e6038804d000a00ec20685d7025e3f1c02b803901e2081c10d847f20d601ac06380c302da361a026c00509d200ec0978049040e06ac051824280870d2c0504035840e0144002803b008600d41d0803c806b00147a88051000a00ec021820700a602fc53f805d04f608cc05880810092111c1c1808f1b5e04dc0ed804d00ce1bb43f18f6b085200d474787170f421da40a3813f013a14040ad864f0a6e054c6e980d11ba1019e02880050076010c53f820700a609ec040837d0161017605f820700a601fc22384768087081c2c784b7040e02fc3ba80b700860c9a028c20700ba0014097805100ee111c03f405180a6081c0408a7f007600146b080b70b0e026403384a51ad219ec0284099888e40446af9099002a11347c280db037501760298d61040e02dc02e85f90b1e29fc2fb80e508ca357202ec21b00a62e94103809900ee35942238f3102f601740fa81f7029e355a04cc0cb1ac2163c2ef86870246313412c86cd16a9023e6ac80bf1b1902060408d7880a7001410383a10132081c05b80bb018e037c04780bb00a5023e2c7895f01560eec7e6827080a729fc063803d0cf619d47258e4d0aea34da028c0c7040e026401e81ff0bbe359c2988a7f007609ec6a98233085604ec3d0879f1ec63efc7d583170c4a357428385fd0bfe408c3688f531c8900f610d821115ad00ee070805300760264002820701fe1dac028808f007a36f40828daf0a7e16442b385691ba6112c07884e704c900f6811856b0a4616447be877b0079023e0608021022e38448118e1480a300ec0298207000a038407f876b016e014404780cd0182008408b8e1101c63852066c0e10b16001401d8053040e03fc3b580b7019a177c1f58dbd020a36bc29180dc819b038404780050076014c10380ff0ed601442fb81011b7a04146d780d50199040610380050bee161407f80b700b2139c06d80e705c600f207fc207016e014406380c51a9a2e8c08780e51a92351c071c05907d603542fb40e180a600ec10380b7076e01fa048cd4d01ee353a042ce191a9603ec70d40538822001201dc0050822014c002812f009201c41218207012a3f1c01d80390156312c04285d90a3d02160028053025e01c427480951f8e00ec05584ff0a76177c82b80cd0ad60b8c2c840718d9a0012029c005013204bc02480e1017e02ec103841117822f0c36680711b5e0e844b6809f0a460184029821b159d01c600a803b04b6024404280710159038600280e1018e104406fce47004203ec72180df1c9103860028d630822) (ReplayFast.packedGroup 5 0x1faa004c02d0026000c02a906500d6096c6bf8017005200240424013802e02ac01680170006012a003c01700c9000e03380cb005a000c03b801300aa055449b8d7f00020cc428783330016404413b803120ca001c03180170f9a0b5410380210d261faa010c9cd12d211544cf4013802e00cc009814b0155000e0168077002e00fc02d849100ce0004001802100fe02ac2f8893704b60fac1e883d3017202f4048402180b600b40008029006a005c24f849300ee00fc03380330b1635fc02880c9004100de35484f2806326b44da83c5132900b60198049081e302450d858d081e019400f8383067202040168060805f25bc3548974805b17640064007800e005c0168115022e3c52003c02d000e005c785811d009900b600380171b86373c087804c8043179401880390449001e00b80070042373c0728dd68043001c010811f1e2900260298070800f011c00480071a3e335429f831a800f005c01b8007005a3bea003c03700120104017800700e635fc78c811d00b9001e0038f19023a3c72017c493005d00de00480411b6a377c5e7853f008e0cc419a802b00161f5c0198079200900260048dd701ee005c6e74009806e03ec2bd80090b8e1fa2004c0fb01f23c540208033001205f475140378af600da03cc3db002501b60338d7e805f00bc0094061a0ae016a027c061009e01840368db101fa36fa036c061022a047c77940318062074c14a404b810615ac2c880010eee01b201fc03f00f238bc01f404387a20f4c05c80bd1a9e35040b88d42807f00fc03280ab009601fc01990651c620f0c021403f8a761b8c0364003807e000a041c12d000502067a8800280f71494001407781b6000a039c0ad000501b6069800280d73d8400140698586000a033c52300050196073800280bf17b4001405b8aa2000a02bc33f000501260d58002808f1b34001403d8392000a01dcfcd000500ce2738002805f13a4001402b8986000a014c1310005007e0958002802f1044001401389fe000a008c6a514c1003e13880038006011a003c7d700161e32001c0030252000c007803304de001a007c2790005001e00386910006004c06c82fd00220e7c02f81510982097c10681d905ba0b8482084e5044e1be479c803d050e3cf4007818900d1004e00b8002800b103c18f400381b2000c00f8108800700ec014805704c2049400880490196096400183f9002601f42058256800700bc01d80d90052015c1308049005600142bd858500b6000c0b28c4b088e087c0368466800701940288a1d0005019606582590bca17ac10f83b91b2a364c34286870d421a4c765405b807600a402b826101b2)) (q (ReplayFast.packedGroup 4 0x114a004c019003e00a4009800700c6297c50b82e100162da415d84c1002e1dbc63c810715422d4c03a8008802f00a400f8a5f0026001c37c8f3d16161e6400b8ad68033000c03d86ad008e004c00380630d5228e400c82d301de01f43e086f91e7a1e64585809b002a03b200cc01f006d004e000802901e1001e0338007001600a44da800100321ab44ec801f12ea0b4c0098993041e09dc01040138016001c0018029136a000400c89690d5a27642c7801f12ea011c022801319da005e04d80158bb2015a009c7070dd612a44c2821f00dd001e3548047000600a40a6800100322574022800b0026007c03489ad04e6105c4b782e109c20aec07a84bd1342001c00d865118ea2fb4383842b0dd61fe423c810707561a52009c6a51365002e03d8003802e000a003c00701d200ba003c9a10d52269a001c02900060004009800701e2016403380470016015c2f285df0bb202dc0288045004604640a4820f1315004e000807f0156002e023805b00561822004c5bf0079001e027804700d9000e0018047009e0d5c03f4003800200640238015069e1f5c287909301550006019804900c600b40098007066201546bf8009000600043bb80248013001c009802d00aa419403583310a1e0ccc0058d7f126e000c00080090882172400f9011004e) (ReplayFast.packedGroup 3 0x18029081e004c0038063003e00242c7800f008e09cc13b8c1f0156111c50e80010bb20fac177800b000a010c24b84951c7a257c0da8ffd00750016001840f0012307c00083eb0b1e02ac0338013000e00143ed80b68017089400e4001800600242c7840f0156011c00780670196007c63b85f10f7615146fc800d0002087c28e4001801209dc13980030196103c00086470cd21452004c01f000600a400c8009001601ec008400b801200643528013000e002c04d809f000600a403d801515b1002e17080130c96138c001840f005233b4384870d0d8e201c2cf85cb00f6017c0308b5d0676))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26451 : (runProg 6 (evenMask 217) (s26451,get4 s26451 0) p26451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [12] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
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
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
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
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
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
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h20 h63 h64 h72 h76 h80 h92 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u92 (R u80 (R u76 Z597 76) 80) 92)
  have u74 := (R u92 (R u80 (R u76 Z603 76) 80) 92)
  have u68 := (R u92 (R u80 (R u76 Z608 76) 80) 92)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26451 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1198,Z5122,Z1198,Z1198⟩,⟨Z2048,Z6086,Z2048,Z2048⟩,⟨(R Z2916 u61 61),Z6963,(R Z2916 u61 61),(R Z2916 u61 61)⟩⟩,⟨⟨Z267,Z4219,Z267,Z267⟩,⟨(R u29 Z1473 29),Z5425,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2267 u12 12),Z6404,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3080,Z7507,Z3080,Z3080⟩⟩,⟨⟨Z671,Z4543,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5601,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2490 49),Z6612,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7752 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R (R u20 Z1010 20) u28 28),(R Z4808 u72 72),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨Z1845,Z5799,Z1845,Z1845⟩,⟨(R u20 Z2648 20),(R (R Z6799 u68 68) u108 108),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4010 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u120 Z1236 120),Z5155,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R u109 Z2122 109),Z6154,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2967,Z7014,Z2967,Z2967⟩⟩,⟨⟨(R Z322 u39 39),Z4334,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 Z1497 93),Z5461,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2322 109),Z6444,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 (R u63 Z3216 63) 64),(R Z7546 u108 108),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R u80 Z760 80),Z4603,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1749,Z5645,Z1749,Z1749⟩,⟨(R u113 Z2518 113),Z6658,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3510,(R Z7821 u108 108),Z3510,Z3510⟩⟩,⟨⟨Z1107,(R Z4838 u72 72),Z1107,Z1107⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5954 u68 68),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2754,(R (R Z6822 u68 68) u108 108),Z2754,Z2754⟩,Z3726⟩⟩,⟨⟨⟨Z88,Z4130,Z88,Z88⟩,⟨(R u92 Z1335 92),Z5219,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R (R Z2185 u74 74) u108 108),(R Z6214 u74 74),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2993,Z7112,Z2993,Z2993⟩⟩,⟨⟨Z365,Z4394,Z365,Z365⟩,⟨(R u93 Z1531 93),Z5516,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2339 45),Z6488,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3326,(R Z7613 u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4675,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5708,Z1789,Z1789⟩,⟨(R u113 Z2552 113),(R Z6717 u68 68),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3572⟩,⟨⟨Z1135,(R Z4870 u72 72),Z1135,Z1135⟩,⟨Z1951,(R Z5998 u68 68),Z1951,Z1951⟩,⟨Z2777,(R Z6850 u68 68),Z2777,Z2777⟩,Z3774⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4167,(R u20 Z151 20),(R u20 Z151 20)⟩,⟨(R u92 Z1393 92),Z5266,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z6282 u75 75),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩,⟨(R Z3047 u127 127),(R Z7308 u75 75),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z481 u12 12),Z4494,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5549,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6564,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3386,Z7656,Z3386,Z3386⟩⟩,⟨⟨Z981,(R Z4759 u72 72),Z981,Z981⟩,⟨Z1826,Z5740,Z1826,Z1826⟩,⟨(R u49 Z2589 49),(R Z6740 u68 68),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3620⟩,⟨⟨Z1161,Z5068,Z1161,Z1161⟩,⟨(R u103 Z2010 103),(R Z6034 u74 74),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 Z2869 120),(R Z6871 u68 68),(R u120 Z2869 120),(R u120 Z2869 120)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3978 u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1202 20),Z5135,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 Z2058 103),Z6114,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u113 Z2933 113),Z6974,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z291,Z4236,Z291,Z291⟩,⟨(R u93 Z1484 93),Z5437,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7522,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨Z696,Z4548,Z696,Z696⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5606,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2498 49),Z6622,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3463,Z7770,Z3463,Z3463⟩⟩,⟨⟨Z1042,(R Z4817 u72 72),Z1042,Z1042⟩,⟨(R Z1865 u108 108),Z5805,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2662,(R Z6806 u68 68),Z2662,Z2662⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4016 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u29 Z1261 29),Z5162,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2151,(R Z6178 u74 74),Z2151,Z2151⟩,⟨Z2973,(R Z7041 u74 74),Z2973,Z2973⟩⟩,⟨⟨(R u103 Z342 103),Z4345,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1501 29),Z5474,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),Z6460,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R u63 Z3268 63) 64),Z7555,(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4614,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z6666,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,Z7840,Z3527,Z3527⟩⟩,⟨⟨Z1116,(R Z4849 u72 72),Z1116,Z1116⟩,⟨Z1927,(R (R Z5962 u68 68) u74 74),Z1927,Z1927⟩,⟨(R u120 Z2762 120),(R Z6826 u68 68),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4135,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1358 u74 74),Z5236,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2189,(R Z6238 u75 75),Z2189,Z2189⟩,⟨Z2999,Z7146,Z2999,Z2999⟩⟩,⟨⟨(R Z377 u16 16),Z4403,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u93 Z1535 93),Z5529,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2359 109),Z6540,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3335,Z7625,Z3335,Z3335⟩⟩,⟨⟨Z908,Z4699,Z908,Z908⟩,⟨Z1799,Z5714,Z1799,Z1799⟩,⟨(R u113 Z2556 113),(R Z6722 u68 68),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3578⟩,⟨⟨Z1140,(R Z4884 u72 72),Z1140,Z1140⟩,⟨Z1966,(R Z6006 u68 68),Z1966,Z1966⟩,⟨Z2785,(R Z6854 u68 68),Z2785,Z2785⟩,Z3810⟩⟩,⟨⟨⟨Z194,Z4180,Z194,Z194⟩,⟨(R Z1412 u75 75),Z5292,(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨Z2243,Z6356,Z2243,Z2243⟩,⟨(R Z3051 u127 127),(R Z7335 u75 75),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨Z531,Z4515,Z531,Z531⟩,⟨(R u93 Z1590 93),Z5567,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6578,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3395,Z7661,Z3395,Z3395⟩⟩,⟨⟨(R Z986 u84 84),(R Z4766 u72 72),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1830,Z5750,Z1830,Z1830⟩,⟨(R u113 Z2603 113),(R Z6745 u68 68),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3637⟩,⟨⟨Z1170,Z5091,Z1170,Z1170⟩,⟨(R u103 Z2021 103),Z6054,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u120 Z2878 120),(R Z6903 u74 74),(R u120 Z2878 120),(R u120 Z2878 120)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3991 u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1207 20),Z5141,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6130,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨Z2946,Z6993,Z2946,Z2946⟩⟩,⟨⟨(R Z295 u72 72),Z4248,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2314 109),Z6426,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3158,(R Z7532 u108 108),Z3158,Z3158⟩⟩,⟨⟨Z724,Z4564,Z724,Z724⟩,⟨Z1723,Z5619,Z1723,Z1723⟩,⟨(R u113 Z2507 113),(R Z6634 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3491,Z7789,Z3491,Z3491⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4823 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R Z1869 u68 68) u108 108),Z5840,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2678 u84 84),(R Z6812 u68 68),(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4031 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,Z5180,Z1304,Z1304⟩,⟨Z2158,(R Z6194 u74 74),Z2158,Z2158⟩,⟨Z2983,Z7087,Z2983,Z2983⟩⟩,⟨⟨(R u103 Z346 103),Z4358,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1505 29),Z5479,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2331 45),Z6470,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3277 64),(R Z7571 u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4652,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1759,Z5667,Z1759,Z1759⟩,⟨(R u49 Z2527 49),Z6678,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3533⟩,⟨⟨Z1121,(R Z4854 u72 72),Z1121,Z1121⟩,⟨Z1940,(R Z5978 u68 68),Z1940,Z1940⟩,⟨Z2769,(R (R Z6841 u68 68) u108 108),Z2769,Z2769⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4147,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1382 u28 28),Z5245,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2209,(R Z6256 u75 75),Z2209,Z2209⟩,⟨(R u63 Z3018 63),Z7165,(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u1 Z408 1),Z4416,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),Z5535,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2363 109),Z6548,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3353,(R Z7645 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z932 u84 84),Z4703,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z5720,Z1818,Z1818⟩,⟨Z2575,(R Z6729 u68 68),Z2575,Z2575⟩,Z3594⟩,⟨⟨Z1145,(R Z4891 u72 72),Z1145,Z1145⟩,⟨Z1972,(R Z6014 u68 68),Z1972,Z1972⟩,⟨(R u120 (R u103 Z2816 103) 120),(R Z6860 u68 68),(R u120 (R u103 Z2816 103) 120),(R u120 (R u103 Z2816 103) 120)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4194,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1446 92),Z5298,(R u92 Z1446 92),(R u92 Z1446 92)⟩,⟨Z2248,Z6370,Z2248,Z2248⟩,⟨Z3055,(R Z7494 u108 108),Z3055,Z3055⟩⟩,⟨⟨(R Z537 u12 12),Z4526,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1606,Z5574,Z1606,Z1606⟩,⟨Z2435,Z6588,Z2435,Z2435⟩,⟨Z3417,Z7733,Z3417,Z3417⟩⟩,⟨⟨(R u20 Z993 20),(R Z4779 u72 72),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1834,Z5768,Z1834,Z1834⟩,⟨(R u113 Z2613 113),(R (R Z6756 u68 68) u74 74),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3644⟩,⟨⟨Z1181,Z5099,Z1181,Z1181⟩,⟨(R u103 Z2026 103),Z6069,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z6920 u75 75),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4002 u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1215,Z5146,Z1215,Z1215⟩,⟨(R u109 Z2110 109),(R Z6142 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2959,(R Z7009 u108 108),Z2959,Z2959⟩⟩,⟨⟨(R Z299 u72 72),Z4322,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1492 93),Z5455,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2318 109),Z6434,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3206 u128 128),Z7541,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R Z748 u16 16),Z4584,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1734,Z5635,Z1734,Z1734⟩,⟨(R u113 Z2512 113),(R Z6644 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3500,Z7803,Z3500,Z3500⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4831 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z1880 45),Z5854,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2720 113),(R Z6816 u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4040 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1328 u28 28),Z5190,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2170,(R (R Z6206 u74 74) u108 108),Z2170,Z2170⟩,⟨Z2988,Z7104,Z2988,Z2988⟩⟩,⟨⟨Z357,Z4364,Z357,Z357⟩,⟨(R u29 Z1509 29),Z5500,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2335 45),Z6478,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3319,(R Z7590 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4663,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1763,Z5688,Z1763,Z1763⟩,⟨(R u49 Z2532 49),Z6692,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3563⟩,⟨⟨Z1131,(R Z4863 u72 72),Z1131,Z1131⟩,⟨Z1947,(R Z5990 u68 68),Z1947,Z1947⟩,⟨(R u120 Z2773 120),(R Z6845 u68 68),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4155,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1386,Z5261,Z1386,Z1386⟩,⟨Z2229,(R Z6270 u75 75),Z2229,Z2229⟩,⟨Z3035,(R Z7215 u74 74),Z3035,Z3035⟩⟩,⟨⟨Z466,Z4451,Z466,Z466⟩,⟨(R u29 Z1565 29),Z5540,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2382,Z6556,Z2382,Z2382⟩,⟨Z3375,Z7652,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z941 20),Z4724,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1822,Z5733,Z1822,Z1822⟩,⟨(R u49 Z2579 49),(R Z6735 u68 68),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3615⟩,⟨⟨Z1152,(R Z4901 u72 72),Z1152,Z1152⟩,⟨Z1976,(R Z6022 u68 68),Z1976,Z1976⟩,⟨(R u120 (R u103 Z2823 103) 120),(R (R Z6865 u68 68) u108 108),(R u120 (R u103 Z2823 103) 120),(R u120 (R u103 Z2823 103) 120)⟩,Z3824⟩⟩,⟨⟨⟨Z255,Z4210,Z255,Z255⟩,⟨(R u92 (R u76 Z1458 76) 92),Z5305,(R u92 (R u76 Z1458 76) 92),(R u92 (R u76 Z1458 76) 92)⟩,⟨Z2256,Z6382,Z2256,Z2256⟩,⟨(R u64 Z3063 64),Z7503,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4535,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u92 (R u80 Z1644 80) 92),Z5584,(R u92 (R u80 Z1644 80) 92),(R u92 (R u80 Z1644 80) 92)⟩,⟨(R Z2457 u16 16),(R Z6604 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3451,Z7742,Z3451,Z3451⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4802 u72 72),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1838,Z5781,Z1838,Z1838⟩,⟨(R u113 Z2617 113),(R (R Z6771 u68 68) u75 75),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3651⟩,⟨⟨Z1193,Z5110,Z1193,Z1193⟩,⟨Z2030,(R Z6074 u108 108),Z2030,Z2030⟩,⟨(R (R u120 Z2891 120) u128 128),Z6951,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3880,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1199,Z5124,Z1199,Z1199⟩,⟨(R (R Z2053 u39 39) u56 56),Z6090,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u113 Z2921 113),Z6965,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z270,Z4227,Z270,Z270⟩,⟨(R u29 Z1474 29),Z5426,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2268 u12 12),Z6410,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R u92 Z3082 92),Z7508,(R u92 Z3082 92),(R u92 Z3082 92)⟩⟩,⟨⟨(R Z692 u16 16),Z4544,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5602,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2492 49),Z6614,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3458,Z7754,Z3458,Z3458⟩⟩,⟨⟨(R (R u20 Z1011 20) u28 28),(R Z4810 u72 72),(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨Z1847,Z5800,Z1847,Z1847⟩,⟨(R Z2649 u56 56),(R Z6801 u68 68),(R Z2649 u56 56),(R Z2649 u56 56)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4012 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1242 120),Z5158,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u109 Z2128 109),Z6156,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2969,(R Z7017 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R Z323 u39 39),Z4336,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1498 93),Z5462,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2323 109),Z6454,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7547 u108 108),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R Z776 u75 75),Z4604,(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1750,Z5650,Z1750,Z1750⟩,⟨(R u113 Z2519 113),Z6660,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,(R Z7825 u108 108),Z3512,Z3512⟩⟩,⟨⟨Z1108,(R Z4844 u72 72),Z1108,Z1108⟩,⟨(R u109 Z1917 109),(R Z5956 u68 68),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2755 u56 56),(R Z6823 u68 68),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4131,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u92 Z1337 92),Z5224,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z6222 u74 74),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2994,Z7129,Z2994,Z2994⟩⟩,⟨⟨Z366,Z4395,Z366,Z366⟩,⟨(R u93 Z1532 93),Z5518,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2356 109),Z6534,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z7616 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4676,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u103 Z1796 103),Z5710,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2553 113),(R Z6718 u68 68),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3574⟩,⟨⟨Z1137,(R Z4871 u72 72),Z1137,Z1137⟩,⟨Z1956,(R Z6000 u68 68),Z1956,Z1956⟩,⟨Z2778,(R Z6851 u68 68),Z2778,Z2778⟩,Z3793⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4171,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u92 Z1395 92),Z5272,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R (R Z2239 u75 75) u108 108),(R Z6286 u75 75),(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩,⟨(R Z3048 u127 127),(R Z7312 u75 75),(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4496,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1580 93),Z5552,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2395 45),Z6572,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3390,Z7657,Z3390,Z3390⟩⟩,⟨⟨(R Z983 u84 84),(R Z4761 u72 72),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R u49 Z2590 49),(R (R Z6741 u68 68) u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3632⟩,⟨⟨Z1164,Z5070,Z1164,Z1164⟩,⟨(R u103 Z2013 103),Z6046,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u120 Z2872 120),(R Z6876 u68 68),(R u120 Z2872 120),(R u120 Z2872 120)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3979 u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1203,Z5136,Z1203,Z1203⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6118,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u113 Z2934 113),(R Z6975 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z292,Z4243,Z292,Z292⟩,⟨(R u93 Z1485 93),Z5438,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2310 45),Z6420,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7523,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z711 80),Z4553,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2502 49),Z6624,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3464,Z7771,Z3464,Z3464⟩⟩,⟨⟨(R u29 Z1044 29),(R Z4819 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1866 u68 68) u108 108),Z5808,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u120 Z2665 120),(R Z6808 u68 68),(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4022 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1281 93),Z5163,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2152,(R Z6182 u74 74),Z2152,Z2152⟩,⟨Z2975,(R Z7066 u75 75),Z2975,Z2975⟩⟩,⟨⟨Z343,Z4350,Z343,Z343⟩,⟨(R u29 Z1502 29),Z5475,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2328 109),Z6462,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u63 Z3270 63) 64),Z7559,(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4615,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7844,Z3528,Z3528⟩⟩,⟨⟨Z1117,(R Z4850 u72 72),Z1117,Z1117⟩,⟨Z1934,(R (R Z5964 u68 68) u74 74),Z1934,Z1934⟩,⟨(R u120 Z2763 120),(R Z6827 u68 68),(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4138,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1360,Z5240,Z1360,Z1360⟩,⟨Z2197,(R Z6242 u75 75),Z2197,Z2197⟩,⟨(R u63 Z3005 63),Z7149,(R u63 Z3005 63),(R u63 Z3005 63)⟩⟩,⟨⟨(R Z378 u16 16),Z4404,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1536 93),Z5530,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2360 109),(R Z6542 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3337,Z7630,Z3337,Z3337⟩⟩,⟨⟨Z926,Z4700,Z926,Z926⟩,⟨(R u103 Z1808 103),Z5715,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2557 113),(R Z6723 u68 68),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3589⟩,⟨⟨Z1142,(R Z4886 u72 72),Z1142,Z1142⟩,⟨Z1967,(R Z6008 u68 68),Z1967,Z1967⟩,⟨Z2787,(R (R Z6856 u68 68) u108 108),Z2787,Z2787⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4182,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u92 (R u76 Z1442 76) 92),Z5293,(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨Z2244,Z6362,Z2244,Z2244⟩,⟨Z3052,(R Z7390 u75 75),Z3052,Z3052⟩⟩,⟨⟨(R Z533 u12 12),Z4516,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1591 93),Z5569,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6580,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3397,Z7665,Z3397,Z3397⟩⟩,⟨⟨Z988,(R Z4769 u72 72),Z988,Z988⟩,⟨Z1831,Z5756,Z1831,Z1831⟩,⟨(R u113 Z2604 113),(R (R Z6751 u68 68) u74 74),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3639⟩,⟨⟨Z1175,Z5093,Z1175,Z1175⟩,⟨(R u103 Z2022 103),Z6056,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u120 Z2879 120),(R Z6905 u74 74),(R u120 Z2879 120),(R u120 Z2879 120)⟩,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3992 u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1209,Z5142,Z1209,Z1209⟩,⟨(R u120 Z2068 120),Z6132,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2947,(R Z6994 u108 108),Z2947,Z2947⟩⟩,⟨⟨(R Z296 u72 72),Z4314,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1489 93),Z5449,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2315 109),Z6428,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3169 64),Z7534,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z741,Z4568,Z741,Z741⟩,⟨Z1729,Z5620,Z1729,Z1729⟩,⟨(R u113 Z2508 113),(R Z6636 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3495,(R Z7797 u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4824 u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R Z1870 u68 68) u108 108),Z5844,(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R Z6813 u68 68),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4032 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1307,Z5181,Z1307,Z1307⟩,⟨Z2159,(R Z6196 u74 74),Z2159,Z2159⟩,⟨Z2984,Z7089,Z2984,Z2984⟩⟩,⟨⟨(R Z347 u72 72),Z4359,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1506 29),Z5488,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2332 45),Z6472,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3283 64),Z7572,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z4655,(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨Z1760,Z5670,Z1760,Z1760⟩,⟨(R u49 Z2528 49),Z6680,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3536⟩,⟨⟨Z1122,(R Z4856 u72 72),Z1122,Z1122⟩,⟨Z1943,(R Z5980 u68 68),Z1943,Z1943⟩,⟨Z2770,(R Z6842 u68 68),Z2770,Z2770⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4151,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1383 u28 28),Z5253,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2210,(R Z6264 u75 75),Z2210,Z2210⟩,⟨Z3023,(R Z7203 u74 74),Z3023,Z3023⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u29 Z1556 29),Z5536,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2364 109),Z6550,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3355,Z7648,Z3355,Z3355⟩⟩,⟨⟨(R Z933 u84 84),Z4704,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,Z5722,Z1819,Z1819⟩,⟨(R u49 Z2576 49),(R (R Z6731 u68 68) u74 74),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3595⟩,⟨⟨Z1146,(R Z4892 u72 72),Z1146,Z1146⟩,⟨Z1973,(R Z6016 u68 68),Z1973,Z1973⟩,⟨(R u120 Z2817 120),(R Z6861 u68 68),(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3818⟩⟩,⟨⟨⟨Z244,Z4198,Z244,Z244⟩,⟨(R u92 (R u76 Z1449 76) 92),Z5300,(R u92 (R u76 Z1449 76) 92),(R u92 (R u76 Z1449 76) 92)⟩,⟨Z2250,Z6372,Z2250,Z2250⟩,⟨(R u64 Z3057 64),Z7496,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z618,Z4527,Z618,Z618⟩,⟨(R (R Z1627 u16 16) u28 28),Z5575,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u64 Z2441 64),Z6592,(R u64 Z2441 64),(R u64 Z2441 64)⟩,⟨Z3422,(R Z7734 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u20 Z995 20),(R Z4781 u72 72),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1835,Z5769,Z1835,Z1835⟩,⟨(R u113 Z2614 113),(R (R (R Z6757 u68 68) u74 74) u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3645⟩,⟨⟨Z1184,Z5100,Z1184,Z1184⟩,⟨(R u103 Z2027 103),Z6070,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R u120 Z2888 120) u128 128),Z6946,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4006 u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z1218 20),Z5148,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2115 109),Z6146,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2961,Z7010,Z2961,Z2961⟩⟩,⟨⟨Z300,Z4326,Z300,Z300⟩,⟨(R u93 Z1493 93),Z5457,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2319 109),Z6436,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3207 u128 128),Z7542,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z750,Z4593,Z750,Z750⟩,⟨Z1735,Z5638,Z1735,Z1735⟩,⟨(R u113 Z2513 113),(R Z6648 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3503,Z7810,Z3503,Z3503⟩⟩,⟨⟨Z1091,(R Z4833 u72 72),Z1091,Z1091⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5855,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2731,(R Z6819 u68 68),Z2731,Z2731⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4042 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1329 u28 28),Z5211,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2179,(R (R Z6208 u74 74) u108 108),Z2179,Z2179⟩,⟨Z2989,Z7108,Z2989,Z2989⟩⟩,⟨⟨Z359,Z4370,Z359,Z359⟩,⟨(R u29 Z1510 29),Z5501,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2336 45),Z6480,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,(R Z7598 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4664,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1765,Z5699,Z1765,Z1765⟩,⟨(R u113 Z2549 113),Z6696,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3564⟩,⟨⟨Z1132,(R Z4865 u72 72),Z1132,Z1132⟩,⟨Z1948,(R Z5992 u68 68),Z1948,Z1948⟩,⟨(R u120 Z2774 120),(R Z6846 u68 68),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4156,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 Z1388 92),Z5262,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2232,(R Z6272 u75 75),Z2232,Z2232⟩,⟨Z3041,(R Z7224 u74 74),Z3041,Z3041⟩⟩,⟨⟨Z476,Z4452,Z476,Z476⟩,⟨(R u63 (R u29 Z1566 29) 63),Z5544,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u45 Z2383 45),Z6558,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3382,(R Z7653 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z962,(R Z4754 u72 72),Z962,Z962⟩,⟨Z1823,Z5735,Z1823,Z1823⟩,⟨(R u49 Z2586 49),(R Z6736 u68 68),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3616⟩,⟨⟨Z1154,Z5058,Z1154,Z1154⟩,⟨(R u103 Z2004 103),(R Z6024 u68 68),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u103 Z2829 103),(R (R Z6866 u68 68) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3830⟩⟩,⟨⟨⟨Z261,Z4211,Z261,Z261⟩,⟨(R u92 (R Z1461 u84 84) 92),Z5310,(R u92 (R Z1461 u84 84) 92),(R u92 (R Z1461 u84 84) 92)⟩,⟨Z2259,Z6386,Z2259,Z2259⟩,⟨(R u64 Z3064 64),Z7504,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4536,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1646 80),Z5593,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u80 Z2470 80),Z6606,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3452,Z7743,Z3452,Z3452⟩⟩,⟨⟨(R u20 Z1002 20),(R Z4803 u72 72),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1840,Z5786,Z1840,Z1840⟩,⟨Z2628,(R Z6794 u68 68),Z2628,Z2628⟩,Z3656⟩,⟨⟨Z1195,Z5112,Z1195,Z1195⟩,⟨Z2041,Z6078,Z2041,Z2041⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6952 u108 108),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1200,Z5127,Z1200,Z1200⟩,⟨(R (R Z2054 u39 39) u56 56),Z6094,(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R u113 Z2927 113),Z6972,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z281,Z4229,Z281,Z281⟩,⟨(R u29 Z1477 29),Z5428,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2298 45),Z6412,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u92 Z3087 92),Z7509,(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R Z694 u16 16),Z4546,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5603,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2493 49),Z6616,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3460,Z7761,Z3460,Z3460⟩⟩,⟨⟨(R (R u20 Z1013 20) u28 28),(R Z4811 u72 72),(R (R u20 Z1013 20) u28 28),(R (R u20 Z1013 20) u28 28)⟩,⟨Z1850,Z5802,Z1850,Z1850⟩,⟨(R u120 Z2659 120),(R Z6803 u68 68),(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4014 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1248 u72 72) u84 84),Z5159,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨Z2136,Z6158,Z2136,Z2136⟩,⟨Z2970,(R Z7020 u108 108),Z2970,Z2970⟩⟩,⟨⟨Z340,Z4342,Z340,Z340⟩,⟨(R u93 Z1499 93),Z5464,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2324 109),Z6456,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u63 Z3265 63) 64),Z7552,(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4611,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1752,Z5653,Z1752,Z1752⟩,⟨(R u113 Z2521 113),Z6662,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3514,(R Z7830 u108 108),Z3514,Z3514⟩⟩,⟨⟨Z1111,(R Z4846 u72 72),Z1111,Z1111⟩,⟨Z1924,(R Z5958 u68 68),Z1924,Z1924⟩,⟨(R Z2756 u56 56),(R Z6824 u68 68),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4132,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u92 Z1344 92),Z5230,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R Z2187 u74 74),(R Z6224 u74 74),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2996,Z7143,Z2996,Z2996⟩⟩,⟨⟨Z369,Z4396,Z369,Z369⟩,⟨(R u93 Z1533 93),Z5521,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2357 109),Z6536,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3328,Z7618,Z3328,Z3328⟩⟩,⟨⟨Z883,Z4684,Z883,Z883⟩,⟨(R u103 Z1797 103),Z5711,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2554 113),(R Z6719 u68 68),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3575⟩,⟨⟨Z1138,(R Z4873 u72 72),Z1138,Z1138⟩,⟨Z1962,(R (R Z6002 u68 68) u108 108),Z1962,Z1962⟩,⟨Z2779,(R Z6852 u68 68),Z2779,Z2779⟩,Z3794⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4172,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1401,Z5275,Z1401,Z1401⟩,⟨(R (R Z2240 u75 75) u108 108),Z6350,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩,⟨Z3049,(R (R Z7313 u75 75) u108 108),Z3049,Z3049⟩⟩,⟨⟨Z524,Z4502,Z524,Z524⟩,⟨(R u93 Z1581 93),Z5554,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z6574 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3392,Z7658,Z3392,Z3392⟩⟩,⟨⟨(R Z984 u84 84),(R Z4763 u72 72),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1828,Z5744,Z1828,Z1828⟩,⟨(R u49 Z2591 49),(R Z6742 u68 68),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3633⟩,⟨⟨Z1167,Z5088,Z1167,Z1167⟩,⟨(R u103 Z2016 103),Z6050,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 Z2873 120),Z6889,(R u120 Z2873 120),(R u120 Z2873 120)⟩,Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3983 u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1204,Z5138,Z1204,Z1204⟩,⟨(R u103 Z2061 103),Z6120,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u113 Z2939 113),Z6976,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z293,Z4246,Z293,Z293⟩,⟨(R u93 Z1486 93),Z5440,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z6422 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7524 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z712 80),Z4555,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5612,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2505 49),(R Z6630 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3465,(R Z7776 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u29 Z1056 29),(R Z4820 u72 72),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1867 u68 68),Z5809,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u120 Z2666 120),(R Z6810 u68 68),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4023 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1292 93),Z5173,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z6184 u74 74),Z2156,Z2156⟩,⟨Z2978,Z7082,Z2978,Z2978⟩⟩,⟨⟨(R u103 Z344 103),Z4351,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1503 29),Z5476,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2329,Z6464,Z2329,Z2329⟩,⟨(R u64 (R u63 Z3271 63) 64),Z7568,(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4616,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1756,Z5660,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6674,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3530,Z7846,Z3530,Z3530⟩⟩,⟨⟨Z1118,(R Z4852 u72 72),Z1118,Z1118⟩,⟨Z1936,(R (R Z5966 u68 68) u75 75),Z1936,Z1936⟩,⟨(R u120 Z2764 120),(R Z6839 u68 68),(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4142,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1380,Z5242,Z1380,Z1380⟩,⟨Z2198,(R Z6246 u75 75),Z2198,Z2198⟩,⟨(R u63 Z3006 63),Z7150,(R u63 Z3006 63),(R u63 Z3006 63)⟩⟩,⟨⟨(R Z379 u16 16),Z4410,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1553,Z5532,Z1553,Z1553⟩,⟨(R u109 Z2361 109),(R Z6544 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3351,Z7643,Z3351,Z3351⟩⟩,⟨⟨(R Z930 u84 84),Z4701,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u103 Z1809 103),Z5718,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2558 113),(R (R Z6724 u68 68) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3591⟩,⟨⟨Z1143,(R Z4887 u72 72),Z1143,Z1143⟩,⟨Z1969,(R Z6010 u68 68),Z1969,Z1969⟩,⟨(R u63 Z2805 63),(R Z6857 u68 68),(R u63 Z2805 63),(R u63 Z2805 63)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4183,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 Z1443 92),Z5295,(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨Z2245,Z6366,Z2245,Z2245⟩,⟨(R u64 Z3053 64),Z7489,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z534 u12 12),Z4518,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1593 93),Z5570,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2421 109),Z6582,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3412,(R Z7667 u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u20 Z990 20),(R Z4770 u72 72),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1832,Z5758,Z1832,Z1832⟩,⟨(R u113 Z2605 113),(R (R Z6752 u68 68) u74 74),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3641⟩,⟨⟨Z1179,Z5096,Z1179,Z1179⟩,⟨(R u103 Z2024 103),Z6062,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u120 Z2882 120),(R Z6909 u74 74),(R u120 Z2882 120),(R u120 Z2882 120)⟩,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3994 u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z1212 20),Z5143,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u120 Z2073 120),Z6138,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2950,Z7001,Z2950,Z2950⟩⟩,⟨⟨(R Z297 u72 72),Z4316,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1490 93),Z5451,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2316 109),Z6430,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u61 61),(R Z7539 u108 108),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨(R Z745 u16 16),Z4572,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1730,Z5622,Z1730,Z1730⟩,⟨(R u113 Z2509 113),(R Z6640 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3496,(R Z7798 u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4827 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5845,Z1871,Z1871⟩,⟨(R u113 Z2708 113),(R Z6814 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4038 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1315,Z5184,Z1315,Z1315⟩,⟨Z2161,(R Z6200 u74 74),Z2161,Z2161⟩,⟨Z2985,Z7095,Z2985,Z2985⟩⟩,⟨⟨Z354,Z4360,Z354,Z354⟩,⟨(R u29 Z1507 29),Z5489,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2333 45),Z6474,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,Z7575,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4656,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,Z5674,Z1761,Z1761⟩,⟨(R u49 Z2529 49),Z6682,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3540⟩,⟨⟨Z1124,(R Z4857 u72 72),Z1124,Z1124⟩,⟨Z1945,(R Z5982 u68 68),Z1945,Z1945⟩,⟨(R u120 Z2771 120),(R Z6843 u68 68),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4152,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1384 u28 28),Z5258,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2212,(R (R Z6266 u75 75) u108 108),Z2212,Z2212⟩,⟨Z3028,(R Z7207 u74 74),Z3028,Z3028⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z4427,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5537,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u109 Z2365 109),Z6552,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3359,Z7649,Z3359,Z3359⟩⟩,⟨⟨Z934,Z4722,Z934,Z934⟩,⟨Z1820,Z5723,Z1820,Z1820⟩,⟨(R u49 Z2577 49),(R (R Z6732 u68 68) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3613⟩,⟨⟨Z1147,(R Z4895 u72 72),Z1147,Z1147⟩,⟨Z1974,(R Z6018 u68 68),Z1974,Z1974⟩,⟨(R u120 (R u103 Z2819 103) 120),(R (R Z6863 u68 68) u108 108),(R u120 (R u103 Z2819 103) 120),(R u120 (R u103 Z2819 103) 120)⟩,Z3820⟩⟩,⟨⟨⟨Z247,Z4202,Z247,Z247⟩,⟨(R u92 (R u76 Z1451 76) 92),Z5301,(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨Z2253,(R Z6374 u108 108),Z2253,Z2253⟩,⟨(R u64 Z3058 64),Z7498,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4531,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u92 (R u80 Z1638 80) 92),Z5578,(R u92 (R u80 Z1638 80) 92),(R u92 (R u80 Z1638 80) 92)⟩,⟨(R u64 Z2447 64),Z6596,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3427,Z7735,Z3427,Z3427⟩⟩,⟨⟨(R u20 Z996 20),(R Z4782 u72 72),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1836,Z5772,Z1836,Z1836⟩,⟨(R u113 Z2615 113),(R (R Z6766 u68 68) u75 75),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3647⟩,⟨⟨Z1187,Z5104,Z1187,Z1187⟩,⟨(R u103 Z2028 103),Z6072,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u120 Z2889 120),Z6947,(R u120 Z2889 120),(R u120 Z2889 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4007 u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1229,Z5151,Z1229,Z1229⟩,⟨(R u109 Z2116 109),Z6148,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2962,Z7011,Z2962,Z2962⟩⟩,⟨⟨Z302,Z4327,Z302,Z302⟩,⟨(R u93 Z1494 93),Z5458,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2320 109),Z6438,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3208 u128 128),Z7543,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),Z4595,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1736,Z5640,Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z6654,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3505,(R Z7818 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z1095,(R Z4835 u72 72),Z1095,Z1095⟩,⟨(R u109 Z1905 109),Z5860,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6820 u68 68),Z2734,Z2734⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4043 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1330 u28 28),Z5213,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2183 u108 108),(R Z6210 u74 74),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2990,Z7110,Z2990,Z2990⟩⟩,⟨⟨Z360,Z4374,Z360,Z360⟩,⟨(R u93 Z1528 93),Z5506,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2337 45),Z6484,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3323,Z7606,Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4667,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1787 u39 39),Z5700,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),Z6704,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3566⟩,⟨⟨Z1133,(R Z4866 u72 72),Z1133,Z1133⟩,⟨Z1949,(R Z5994 u68 68),Z1949,Z1949⟩,⟨(R u120 Z2775 120),(R Z6848 u68 68),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3769⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z4163,(R (R Z139 u68 68) u75 75),(R (R Z139 u68 68) u75 75)⟩,⟨(R u92 Z1390 92),Z5263,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R Z2236 u108 108),(R Z6274 u75 75),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3045,(R Z7235 u74 74),Z3045,Z3045⟩⟩,⟨⟨Z478,Z4462,Z478,Z478⟩,⟨(R u29 Z1567 29),Z5546,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6560,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3384,Z7654,Z3384,Z3384⟩⟩,⟨⟨Z979,(R Z4757 u72 72),Z979,Z979⟩,⟨Z1824,Z5736,Z1824,Z1824⟩,⟨(R u49 Z2587 49),(R Z6738 u68 68),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3617⟩,⟨⟨Z1155,Z5062,Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z6030,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2832 103),(R (R Z6867 u68 68) u108 108),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3833⟩⟩,⟨⟨⟨Z262,Z4215,Z262,Z262⟩,⟨(R u29 Z1469 29),Z5420,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2264 u12 12),Z6394,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3066,(R Z7505 u108 108),Z3066,Z3066⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4541,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u92 (R u80 Z1649 80) 92),Z5598,(R u92 (R u80 Z1649 80) 92),(R u92 (R u80 Z1649 80) 92)⟩,⟨(R u80 Z2476 80),Z6608,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3454,(R Z7748 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u20 Z1005 20),(R Z4804 u72 72),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1841,Z5796,Z1841,Z1841⟩,⟨(R u20 Z2637 20),(R Z6796 u68 68),(R u20 Z2637 20),(R u20 Z2637 20)⟩,Z3660⟩,⟨⟨Z1196,Z5116,Z1196,Z1196⟩,⟨Z2043,Z6080,Z2043,Z2043⟩,⟨Z2893,Z6953,Z2893,Z2893⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3885,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R u103 Z2057 103),(R Z6102 u74 74),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u113 Z2928 113),Z6973,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z290,Z4235,Z290,Z290⟩,⟨(R (R u29 Z1483 29) u61 61),Z5432,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2299 45),Z6416,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u92 Z3093 92),Z7510,(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R Z695 u16 16),Z4547,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5605,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2496 49),Z6620,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,(R Z7769 u108 108),Z3462,Z3462⟩⟩,⟨⟨(R (R u20 Z1015 20) u28 28),(R Z4815 u72 72),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨Z1856,Z5804,Z1856,Z1856⟩,⟨(R u120 Z2660 120),(R Z6804 u68 68),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3689⟩⟩,⟨⟨⟨Z35,(R Z4015 u72 72),Z35,Z35⟩,⟨(R u29 Z1255 29),Z5160,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2150,(R (R Z6170 u74 74) u75 75),Z2150,Z2150⟩,⟨Z2972,Z7029,Z2972,Z2972⟩⟩,⟨⟨(R u103 Z341 103),Z4343,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1500,Z5468,Z1500,Z1500⟩,⟨(R u109 Z2325 109),Z6458,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 (R u63 Z3267 63) 64),Z7554,(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4612,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1753,Z5654,Z1753,Z1753⟩,⟨Z2522,Z6664,Z2522,Z2522⟩,⟨Z3515,Z7835,Z3515,Z3515⟩⟩,⟨⟨Z1114,(R Z4847 u72 72),Z1114,Z1114⟩,⟨Z1925,(R Z5960 u68 68),Z1925,Z1925⟩,⟨(R Z2757 u56 56),(R Z6825 u68 68),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4134,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u92 Z1348 92),Z5232,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2188 u74 74) u108 108),(R Z6226 u74 74),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z2997,(R Z7145 u108 108),Z2997,Z2997⟩⟩,⟨⟨Z372,Z4402,Z372,Z372⟩,⟨(R u93 Z1534 93),Z5527,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2358 109),Z6538,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3333,Z7620,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z894 20),Z4698,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u103 Z1798 103),Z5712,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2555 113),(R Z6721 u68 68),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3577⟩,⟨⟨Z1139,(R Z4874 u72 72),Z1139,Z1139⟩,⟨Z1963,(R (R Z6004 u68 68) u108 108),Z1963,Z1963⟩,⟨Z2780,(R Z6853 u68 68),Z2780,Z2780⟩,Z3799⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4179,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1404,Z5280,Z1404,Z1404⟩,⟨(R Z2241 u75 75),Z6354,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R Z3050 u127 127),(R Z7333 u75 75),(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z525,Z4506,Z525,Z525⟩,⟨(R u93 Z1582 93),Z5556,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2409 109),(R Z6576 u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3393,(R Z7660 u108 108),Z3393,Z3393⟩⟩,⟨⟨(R Z985 u84 84),(R Z4765 u72 72),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,Z5745,Z1829,Z1829⟩,⟨(R u113 Z2602 113),(R Z6743 u68 68),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3635⟩,⟨⟨Z1169,Z5090,Z1169,Z1169⟩,⟨(R u103 Z2020 103),Z6052,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u120 Z2876 120),Z6893,(R u120 Z2876 120),(R u120 Z2876 120)⟩,Z3852⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3990 u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1206 20),Z5139,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u120 (R u103 Z2062 103) 120),Z6122,(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨Z2942,Z6980,Z2942,Z2942⟩⟩,⟨⟨(R Z294 u72 72),Z4247,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u93 Z1487 93),Z5441,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R Z6424 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7531,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z722 u74 74),Z4556,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1712,Z5615,Z1712,Z1712⟩,⟨(R u113 Z2506 113),(R Z6632 u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3467,(R Z7777 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4821 u72 72),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R (R Z1868 u68 68) u108 108),Z5814,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u120 Z2671 120),(R (R Z6811 u68 68) u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4030 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1293 93),Z5178,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2157,(R Z6186 u74 74),Z2157,Z2157⟩,⟨Z2979,Z7083,Z2979,Z2979⟩⟩,⟨⟨(R u103 Z345 103),Z4352,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1504 29),Z5478,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2330 45),(R Z6466 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u63 Z3274 63) 64),Z7570,(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4649,(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨(R u49 Z2526 49),Z6676,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3531⟩,⟨⟨Z1119,(R Z4853 u72 72),Z1119,Z1119⟩,⟨Z1937,(R Z5974 u68 68),Z1937,Z1937⟩,⟨Z2768,(R Z6840 u68 68),Z2768,Z2768⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4146,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1381 u28 28),Z5244,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2199,(R Z6254 u75 75),Z2199,Z2199⟩,⟨Z3009,(R Z7156 u108 108),Z3009,Z3009⟩⟩,⟨⟨Z406,Z4414,Z406,Z406⟩,⟨(R u29 Z1554 29),Z5533,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2362 109),Z6546,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3352,Z7644,Z3352,Z3352⟩⟩,⟨⟨(R Z931 u84 84),Z4702,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,Z5719,Z1815,Z1815⟩,⟨Z2574,(R Z6725 u68 68),Z2574,Z2574⟩,Z3593⟩,⟨⟨Z1144,(R Z4889 u72 72),Z1144,Z1144⟩,⟨Z1971,(R Z6012 u68 68),Z1971,Z1971⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6858 u68 68),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4184,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 (R u76 Z1445 76) 92),Z5296,(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨Z2247,Z6368,Z2247,Z2247⟩,⟨Z3054,Z7493,Z3054,Z3054⟩⟩,⟨⟨(R Z536 u12 12),Z4519,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1604 u127 127),Z5572,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6584,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3413,Z7680,Z3413,Z3413⟩⟩,⟨⟨(R u20 Z992 20),(R Z4773 u72 72),(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1833,Z5759,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R (R Z6754 u68 68) u74 74),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3642⟩,⟨⟨Z1180,Z5097,Z1180,Z1180⟩,⟨(R u103 Z2025 103),Z6068,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u120 Z2885 120),(R Z6914 u74 74),(R u120 Z2885 120),(R u120 Z2885 120)⟩,Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3998 u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z1213 20),Z5145,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u45 Z2084 45),Z6140,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2958,Z7004,Z2958,Z2958⟩⟩,⟨⟨Z298,Z4318,Z298,Z298⟩,⟨(R u93 Z1491 93),Z5454,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6432,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3205 u128 128),Z7540,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4580,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1733,Z5633,Z1733,Z1733⟩,⟨(R u113 Z2510 113),(R Z6642 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3498,(R Z7801 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4828 u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z1879 45),Z5850,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),(R Z6815 u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4039 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1327,Z5185,Z1327,Z1327⟩,⟨Z2162,(R Z6204 u74 74),Z2162,Z2162⟩,⟨Z2986,Z7101,Z2986,Z2986⟩⟩,⟨⟨Z356,Z4362,Z356,Z356⟩,⟨(R u29 Z1508 29),Z5494,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2334 45),Z6476,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,Z7588,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4661,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,Z5675,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z6684,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3542⟩,⟨⟨Z1128,(R Z4859 u72 72),Z1128,Z1128⟩,⟨Z1946,(R Z5984 u68 68),Z1946,Z1946⟩,⟨(R u120 Z2772 120),(R Z6844 u68 68),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4154,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1385 u28 28),Z5259,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2215,(R (R Z6268 u75 75) u108 108),Z2215,Z2215⟩,⟨Z3033,(R Z7212 u74 74),Z3033,Z3033⟩⟩,⟨⟨Z465,Z4450,Z465,Z465⟩,⟨(R u29 Z1564 29),Z5539,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2381,Z6554,Z2381,Z2381⟩,⟨Z3373,Z7650,Z3373,Z3373⟩⟩,⟨⟨Z936,Z4723,Z936,Z936⟩,⟨Z1821,Z5732,Z1821,Z1821⟩,⟨(R u49 Z2578 49),(R Z6734 u68 68),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3614⟩,⟨⟨Z1148,(R Z4896 u72 72),Z1148,Z1148⟩,⟨Z1975,(R Z6020 u68 68),Z1975,Z1975⟩,⟨(R u120 Z2820 120),(R (R Z6864 u68 68) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3823⟩⟩,⟨⟨⟨Z249,Z4206,Z249,Z249⟩,⟨(R u92 (R u76 Z1455 76) 92),Z5304,(R u92 (R u76 Z1455 76) 92),(R u92 (R u76 Z1455 76) 92)⟩,⟨Z2254,Z6378,Z2254,Z2254⟩,⟨Z3060,Z7502,Z3060,Z3060⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4534,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u80 Z1640 80),Z5579,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u64 Z2452 64),(R Z6602 u108 108),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3430,(R Z7741 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u20 Z999 20),(R Z4799 u72 72),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1837,Z5780,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R (R Z6767 u68 68) u75 75),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3649⟩,⟨⟨Z1192,Z5108,Z1192,Z1192⟩,⟨(R u103 Z2029 103),(R Z6073 u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R u120 Z2890 120) u128 128),Z6950,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4009 u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u120 Z1231 120),Z5152,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R u109 Z2121 109),Z6150,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2965,Z7012,Z2965,Z2965⟩⟩,⟨⟨Z308,Z4332,Z308,Z308⟩,⟨(R u93 Z1496 93),Z5459,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),Z6440,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3209,Z7544,Z3209,Z3209⟩⟩,⟨⟨(R u80 Z759 80),Z4599,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1737,Z5644,Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z6656,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3506,(R Z7820 u108 108),Z3506,Z3506⟩⟩,⟨⟨Z1096,(R Z4836 u72 72),Z1096,Z1096⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5866,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2743,(R Z6821 u68 68),Z2743,Z2743⟩,Z3725⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z4123,(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1333 u28 28),Z5217,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R Z2184 u74 74) u108 108),(R Z6212 u74 74),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2991,(R Z7111 u108 108),Z2991,Z2991⟩⟩,⟨⟨Z363,Z4384,Z363,Z363⟩,⟨(R u93 Z1530 93),Z5510,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2338 45),Z6486,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z7612 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4668,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z5705,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),(R Z6713 u68 68),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3569⟩,⟨⟨Z1134,(R Z4869 u72 72),Z1134,Z1134⟩,⟨Z1950,(R Z5996 u68 68),Z1950,Z1950⟩,⟨(R u120 Z2776 120),(R (R Z6849 u68 68) u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3773⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4165,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨(R u92 Z1391 92),Z5265,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R (R Z2237 u75 75) u108 108),(R Z6276 u75 75),(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩,⟨(R Z3046 u127 127),(R Z7285 u74 74),(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4471,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5548,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u45 Z2386 45),Z6562,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3385,Z7655,Z3385,Z3385⟩⟩,⟨⟨Z980,(R Z4758 u72 72),Z980,Z980⟩,⟨Z1825,Z5738,Z1825,Z1825⟩,⟨(R u49 Z2588 49),(R Z6739 u68 68),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3618⟩,⟨⟨Z1158,Z5064,Z1158,Z1158⟩,⟨(R u103 Z2009 103),Z6032,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u120 Z2867 120),(R Z6869 u68 68),(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3843⟩⟩,⟨⟨⟨Z263,Z4216,Z263,Z263⟩,⟨(R u29 Z1470 29),Z5422,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2266 u12 12),Z6402,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u64 Z3069 64),Z7506,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4542,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5599,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6610,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3455,(R Z7749 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u20 Z1008 20),(R Z4807 u72 72),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1843,Z5797,Z1843,Z1843⟩,⟨(R u20 Z2644 20),(R Z6798 u68 68),(R u20 Z2644 20),(R u20 Z2644 20)⟩,Z3671⟩,⟨⟨Z1197,Z5118,Z1197,Z1197⟩,⟨Z2045,Z6082,Z2045,Z2045⟩,⟨(R u49 Z2895 49),Z6959,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3877⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26451 ok26451)
