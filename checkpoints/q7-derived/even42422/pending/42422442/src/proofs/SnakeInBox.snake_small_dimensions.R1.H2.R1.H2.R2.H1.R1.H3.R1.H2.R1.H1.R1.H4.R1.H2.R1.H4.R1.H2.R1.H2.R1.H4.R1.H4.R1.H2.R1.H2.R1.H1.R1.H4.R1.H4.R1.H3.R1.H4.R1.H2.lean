import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1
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
private def s24501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 734173611149213724) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 783713201413275678) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 1130504671472320532) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9224480056519836713138) (lf 9076870070726705397868) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1006739467) (lf 864785697394393132) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864371) (lf 92365419773992) (lf 64325255864371) (lf 64325255864371)) (node (lf 12618104422856248672326) (lf 1153059506604736582) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 115457138711704186634747998)) (node (node (lf 10537312389) (lf 112161125564492) (lf 10537312389) (lf 10537312389)) (node (lf 12416639145) (lf 7527136372163099492404) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 9445624753240890982408) (lf 1876163) (lf 1876163)) (lf 3309863)) (node (node (lf 794689) (lf 783712102706954268) (lf 794689) (lf 794689)) (node (lf 12953575607) (lf 9372081008709192351820) (lf 12953575607) (lf 12953575607)) (node (lf 15906726091) (lf 9002758795676143108132) (lf 15906726091) (lf 15906726091)) (lf 3424597))) (node (node (node (lf 1597579) (lf 85768349704220) (lf 1597579) (lf 1597579)) (node (lf 95119232770189) (lf 819741999237611550) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 747687700647411739) (lf 130306155323589) (lf 130306155323589)) (lf 69826975260759)) (node (node (lf 95118293049477) (lf 878301994975412276) (lf 95118293049477) (lf 95118293049477)) (node (lf 103916265447573) (lf 7084369473998944649260) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810635) (lf 1108015261108060268) (lf 1810635) (lf 1810635)) (lf 17249067261)) (node (node (lf 12282159239) (lf 6443155523) (lf 12282159239) (lf 12282159239)) (node (lf 352283) (lf 864791189785149494) (lf 352283) (lf 352283)) (node (lf 7047258149) (lf 7674584201973245181964) (lf 7047258149) (lf 7047258149)) (lf 3375413)) (node (node (lf 125906229469349) (lf 819740900531290140) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953559225) (lf 747672307484549128) (lf 12953559225) (lf 12953559225)) (node (lf 15906726061) (lf 9076734923155465437220) (lf 15906726061) (lf 15906726061)) (lf 3318163))) (node (node (node (lf 13221568645) (lf 819744752982736926) (lf 13221568645) (lf 13221568645)) (node (lf 11142328850567594819598) (lf 918821191174160414) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7449862215) (lf 1130537658029604902) (lf 7449862215) (lf 7449862215)) (lf 2023609)) (node (node (lf 783713206178758790) (lf 100066497658934) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 65424767508503) (lf 94564443127852) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 7305577260705321746440) (lf 8389369933) (lf 8389369933)) (lf 3514795)) (node (node (lf 221203) (lf 6420178592157042720796) (lf 221203) (lf 221203)) (node (lf 4362575925) (lf 918839882200711232) (lf 4362575925) (lf 4362575925)) (node (lf 7986815079) (lf 8707800028486463782924) (lf 7986815079) (lf 7986815079)) (lf 3440955)) (node (node (lf 100617059360903) (lf 85767679016988) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358017388738) (lf 1130485979237498892) (lf 125358017388738) (lf 125358017388738)) (node (lf 8523735087) (lf 9003056034351061729318) (lf 8523735087) (lf 8523735087)) (lf 3309929))) (node (node (node (lf 4765048839) (lf 810740302842593320) (lf 4765048839) (lf 4765048839)) (node (lf 1417385) (lf 810740298346299432) (lf 1417385) (lf 1417385)) (node (lf 6510223437) (lf 1130531062973005892) (lf 6510223437) (lf 6510223437)) (lf 2072701)) (node (node (lf 1543675923) (lf 105559559266368) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 864786791604420654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778271) (lf 9002758780282980319240) (lf 778271) (lf 778271)) (lf 3440925)) (node (node (lf 1302559) (lf 756690505747988508) (lf 1302559) (lf 1302559)) (node (lf 16980091061) (lf 1144019866924793920) (lf 16980091061) (lf 16980091061)) (node (lf 15503777959) (lf 9002902898769591320590) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 57727112224777) (lf 756691605259616286) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1130538755796418572) (lf 40136939708425) (lf 40136939708425)) (node (lf 17248919785) (lf 8707800059272789360708) (lf 17248919785) (lf 17248919785)) (lf 3187075)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783715955829489692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15772000427) (lf 9371729702649489375262) (lf 15772000427) (lf 15772000427)) (node (lf 44535388872717) (lf 1130533258775068692) (lf 44535388872717) (lf 44535388872717)) (lf 68727329300565)) (node (node (lf 13624254603) (lf 94563771899948) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864357) (lf 918826689403387944) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 1098992666072973339) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 9445881521099734106334)) (node (node (lf 810733704834072708) (lf 1144026463994478659) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12416622761) (lf 9371810779537410097204) (lf 12416622761) (lf 12416622761)) (node (lf 1892547) (lf 9076734907762302648328) (lf 1892547) (lf 1892547)) (lf 3375405)) (node (node (lf 352291) (lf 9371729701549977747484) (lf 352291) (lf 352291)) (node (lf 12819292335) (lf 1144052852273938516) (lf 12819292335) (lf 12819292335)) (node (lf 9224444023324234301610) (lf 8560118002699601379364) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3359063))) (node (node (node (lf 872488965) (lf 1134996726765027356) (lf 872488965) (lf 872488965)) (node (lf 12684992653) (lf 864777994706092062) (lf 12684992653) (lf 12684992653)) (node (lf 130306960629957) (lf 936838892849070116) (lf 130306960629957) (lf 130306960629957)) (lf 13798732086116386390070)) (node (node (lf 918820095354028164) (lf 918833285130903604) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 134702322458773) (lf 9297978762848117375020) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827019) (lf 1130538762373087342) (lf 1827019) (lf 1827019)) (lf 17249067201)) (node (node (lf 10134659209) (lf 139646433148995) (lf 10134659209) (lf 10134659209)) (node (lf 1548467) (lf 100062001168438) (lf 1548467) (lf 1548467)) (node (lf 6778560549) (lf 7674593209172499939340) (lf 6778560549) (lf 6778560549)) (lf 3506485)) (node (node (lf 8412526040113757855906) (lf 7527136358968959959068) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 614467) (lf 1130512367248523272) (lf 614467) (lf 614467)) (node (lf 15906676909) (lf 9076861023945032040484) (lf 15906676909) (lf 15906676909)) (lf 3490145))) (node (node (node (lf 11074183301) (lf 918821190502998046) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 86867861749790) (lf 16040452263) (lf 16040452263)) (node (lf 12322920481182422974478) (lf 1130512370469748792) (lf 12322920481182422974478) (lf 12322920481182422974478)) (lf 2105577)) (node (node (lf 95668115988614) (lf 105564055601216) (lf 95668115988614) (lf 95668115988614)) (node (lf 93696104730989123407855638) (lf 1135001672419639340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 6789140484234552836104) (lf 14832738461) (lf 14832738461)) (lf 3293449)) (node (node (lf 1269907) (lf 711654507863588892) (lf 1269907) (lf 1269907)) (node (lf 4094074925) (lf 1144019866924679232) (lf 4094074925) (lf 4094074925)) (node (lf 7986798663) (lf 7231799294908138962958) (lf 7986798663) (lf 7986798663)) (lf 3375425)) (node (node (lf 8486285992611741450374) (lf 85768350122012) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 1130494775330652172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718439) (lf 8560172056890246201400) (lf 17114718439) (lf 17114718439)) (lf 3162479))) (node (node (node (lf 13355786375) (lf 878307491728326696) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 819747496795750440) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130537660042870852) (lf 7718232147) (lf 7718232147)) (lf 114852675792889672658288700)) (node (node (lf 12013723795) (lf 1135014321366990912) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558581) (lf 9371810776238875213870) (lf 35737953558581) (lf 35737953558581)) (node (lf 8657838175) (lf 7674674271766769500168) (lf 8657838175) (lf 8657838175)) (lf 3408159)) (node (node (lf 855771350710796430) (lf 6641602571436743295004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808193998979228) (lf 112156629106760) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1621353597059760168) (lf 9076861011850404134926) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3391821)) (node (node (lf 92919941079177) (lf 6641602572536254922782) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 1130504671069667342) (lf 57729796874309) (lf 57729796874309)) (node (lf 1941713) (lf 8560226107782356140102) (lf 1941713) (lf 1941713)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 864776894657355804) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 7527082316872943042590) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 1130511268676403222) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13724904574675183108148)) (node (node (lf 1155085) (lf 1135001672419401772) (lf 1155085) (lf 1155085)) (node (lf 93091568025198314593337380) (lf 1144006672785342504) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 778315) (lf 1130533264412213352) (lf 778315) (lf 778315)) (lf 9408965512754617893054)) (node (node (lf 47832447049751) (lf 10939531348) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515689) (lf 918833286473154612) (lf 1515689) (lf 1515689)) (node (lf 1925283) (lf 9445777875628221857800) (lf 1925283) (lf 1925283)) (lf 3506477)) (node (node (lf 1400995) (lf 810733700605444124) (lf 1400995) (lf 1400995)) (node (lf 17114325167) (lf 137997836312584) (lf 17114325167) (lf 17114325167)) (node (lf 59930564993069) (lf 9445561718239270469668) (lf 59930564993069) (lf 59930564993069)) (lf 3490135))) (node (node (node (lf 2483134469) (lf 1144021518205829148) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 864777996316704798) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707800064226900869260) (lf 1130504672680280102) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783975)) (node (node (lf 1171471) (lf 98962489499700) (lf 1171471) (lf 1171471)) (node (lf 9002839869819446395028) (lf 864785692227010604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 7305541231908302716936) (lf 1810525) (lf 1810525)) (lf 2105537)) (node (node (lf 1237129) (lf 138551552344160) (lf 1237129) (lf 1237129)) (node (lf 1564843) (lf 9371864823832450269238) (lf 1564843) (lf 1564843)) (node (lf 16443613413) (lf 9445561705045130936332) (lf 16443613413) (lf 16443613413)) (lf 3424567)) (node (node (lf 1368103) (lf 9298023790048298139676) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 1130534357481406472) (lf 1663171) (lf 1663171)) (node (lf 139104127590573) (lf 8707691956389057855526) (lf 139104127590573) (lf 139104127590573)) (lf 3195235))) (node (node (node (lf 1006706695) (lf 86867861594142) (lf 1006706695) (lf 1006706695)) (node (lf 131403384971407) (lf 1144001175227203614) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1130534360702631992) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 122889) (lf 105564055699520) (lf 122889) (lf 122889)) (node (lf 101717107859607) (lf 810743596881182766) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510338135) (lf 8707601867903835865096) (lf 6510338135) (lf 6510338135)) (lf 3490065)) (node (node (lf 85837127663780156267462668) (lf 711654509474201628) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 9298077853035035983936) (lf 8389107757) (lf 8389107757)) (node (lf 16577798375) (lf 7674584203072756809742) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 31338833174565) (lf 1144000075715575836) (lf 31338833174565) (lf 31338833174565)) (node (lf 98531217821732469624815622) (lf 1130511268005314572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 8560226100085774745656) (lf 140203773452463) (lf 140203773452463)) (lf 3424627))) (node (node (node (lf 11208417415) (lf 918841537642201128) (lf 11208417415) (lf 11208417415)) (node (lf 12282405043) (lf 864783492264230952) (lf 12282405043) (lf 12282405043)) (node (lf 12544200348022960848916) (lf 1130517868967493702) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 9445872513900345131196)) (node (node (lf 46731190509587) (lf 1144021520621748288) (lf 46731190509587) (lf 46731190509587)) (node (lf 1405154423445291048) (lf 9298077843139431333934) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 843877) (lf 9445561702846107680776) (lf 843877) (lf 843877)) (lf 3522847)) (node (node (lf 8191210140077751713934) (lf 774704903452196892) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 139646433230920) (lf 4362592287) (lf 4362592287)) (node (lf 1621353596925313064) (lf 9076861015148939018260) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3539277)) (node (node (lf 12416524453) (lf 7527046288075924013086) (lf 12416524453) (lf 12416524453)) (node (lf 12101424440460528091144) (lf 1130517865209397262) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1153052362330144976) (lf 9445777909713082318918) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 107212853280796) (lf 1335431) (lf 1335431)) (node (lf 11068532865973856059404) (lf 9297969747952281223198) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 100344827939107644646129676) (lf 1130533258909286422) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16980549813)) (node (node (lf 5167751181) (lf 95668451147822) (lf 5167751181) (lf 5167751181)) (node (lf 101716973740181) (lf 7084360466799689891884) (lf 101716973740181) (lf 101716973740181)) (node (lf 614427) (lf 1153059508886437992) (lf 614427) (lf 614427)) (lf 70927023611969)) (node (node (lf 10671546515) (lf 138551552344148) (lf 10671546515) (lf 10671546515)) (node (lf 516139) (lf 1135006070466150452) (lf 516139) (lf 516139)) (node (lf 1876069) (lf 7674512144379207122956) (lf 1876069) (lf 1876069)) (lf 3440943)) (node (node (lf 88255274378863047984037892) (lf 7084369465202851627036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8657575993) (lf 1130480481410842632) (lf 8657575993) (lf 8657575993)) (node (lf 13429788191944845393964) (lf 8560226089090658467876) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3440987))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 4630814725) (lf 4630814725)) (node (lf 11142112669538808283150) (lf 86867056328734) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 7449747527) (lf 1130517866820010022) (lf 7449747527) (lf 7449747527)) (lf 17249001717)) (node (node (lf 385039) (lf 878307492667850806) (lf 385039) (lf 385039)) (node (lf 31339772796967) (lf 94564443029548) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321693) (lf 8707502788712033533960) (lf 6510321693) (lf 6510321693)) (lf 3293443)) (node (node (lf 1515657) (lf 1144052854756982908) (lf 1515657) (lf 1515657)) (node (lf 2056363) (lf 1144014369366655030) (lf 2056363) (lf 2056363)) (node (lf 16443547813) (lf 7674737324360576057356) (lf 16443547813) (lf 16443547813)) (lf 3178809)) (node (node (lf 88859811120685952352403462) (lf 918820091528314908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 55531042086981) (lf 1153059502443986952) (lf 55531042086981) (lf 55531042086981)) (node (lf 8523735147) (lf 7674737338654227218470) (lf 8523735147) (lf 8523735147)) (lf 3178857))) (node (node (node (lf 2617368583) (lf 1144001175226966046) (lf 2617368583) (lf 2617368583)) (node (lf 1433773) (lf 774711501327269928) (lf 1433773) (lf 1433773)) (node (lf 6510223433) (lf 891820483057057819) (lf 6510223433) (lf 6510223433)) (lf 2072827)) (node (node (lf 5435924489) (lf 105558888177728) (lf 5435924489) (lf 5435924489)) (node (lf 135801968320663) (lf 819750796135940142) (lf 135801968320663) (lf 135801968320663)) (node (lf 778327) (lf 7305658325498614562824) (lf 778327) (lf 778327)) (lf 3211543)) (node (node (lf 990878240020267148) (lf 7084306414808068325404) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559197) (lf 1135012667535818816) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 7305739393590442262542) (lf 16040911047) (lf 16040911047)) (lf 3342661)) (node (node (lf 57728185999399) (lf 7084306415907579953182) (lf 57728185999399) (lf 57728185999399)) (node (lf 126457193447558) (lf 1130533258238197772) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958121) (lf 7674737355146901635140) (lf 1958121) (lf 1958121)) (lf 3252619))) (node (node (node (lf 4899282953) (lf 107213658783784) (lf 4899282953) (lf 4899282953)) (node (lf 16308953267) (lf 9371810772940340330536) (lf 16308953267) (lf 16308953267)) (node (lf 12544308438262509764628) (lf 1098987168514752539) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 2089087)) (node (node (lf 46732801122309) (lf 139651063988296) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416639157) (lf 1135002771931267118) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 9445615746041636225032) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 6510092319) (lf 9371720694350722990108) (lf 6510092319) (lf 6510092319)) (node (lf 8523341879) (lf 1144026463994544204) (lf 8523341879) (lf 8523341879)) (node (lf 1908905) (lf 6789149506826970382372) (lf 1908905) (lf 1908905)) (lf 3490127)) (node (node (lf 128104447385737) (lf 9297933719155262193694) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 1130537656418992142) (lf 5167996939) (lf 5167996939)) (node (lf 16443662547) (lf 9445777915210640457808) (lf 16443662547) (lf 16443662547)) (lf 3473791))))) (node (node (node (node (node (lf 155653) (lf 711654507528044572) (lf 155653) (lf 155653)) (node (lf 3154468875) (lf 783713202352799774) (lf 3154468875) (lf 3154468875)) (node (lf 1679437) (lf 1130512368053829652) (lf 1679437) (lf 1679437)) (node (lf 2007157) (lf 9076897092324469669996) (lf 2007157) (lf 2007157))) (node (node (lf 80396297311661228071944203) (lf 864785690951942188) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 29140480991253) (lf 1134999473396187176) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617996332616565440534) (lf 1130531063778312272) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 115457138711704186634616894)) (node (node (lf 12147990677) (lf 112156629106755) (lf 12147990677) (lf 12147990677)) (node (lf 1515703) (lf 864790090273521716) (lf 1515703) (lf 1515703)) (node (lf 1876131) (lf 8560226073697495678984) (lf 1876131) (lf 1876131)) (lf 3326247)) (node (node (lf 1297089473536049180) (lf 783712102841171996) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 12953575599) (lf 6443155540) (lf 12953575599) (lf 12953575599)) (node (lf 15906726059) (lf 9445480653445977653284) (lf 15906726059) (lf 15906726059)) (lf 3473749))) (node (node (node (lf 1597587) (lf 89620667432988) (lf 1597587) (lf 1597587)) (node (lf 130303739125901) (lf 819742000042917918) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724033677) (lf 747687706351681572) (lf 114912724033677) (lf 114912724033677)) (lf 69826975260727)) (node (node (lf 112710479093893) (lf 864790095440904244) (lf 112710479093893) (lf 112710479093893)) (node (lf 101716973625493) (lf 7527091331768779194412) (lf 101716973625493) (lf 101716973625493)) (node (lf 2056413) (lf 1108015258960576620) (lf 2056413) (lf 2056413)) (lf 141304359002305)) (node (node (lf 100615985488019) (lf 13087014998) (lf 100615985488019) (lf 100615985488019)) (node (lf 1007659) (lf 864791190456238134) (lf 1007659) (lf 1007659)) (node (lf 7315693637) (lf 8781388846397831544844) (lf 7315693637) (lf 7315693637)) (lf 3391797)) (node (node (lf 125905424130181) (lf 9297978754052024352796) (lf 125905424130181) (lf 125905424130181)) (node (lf 1153027620231151800) (lf 1130494775062216712) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 139104127639757) (lf 9445669804630327558180) (lf 139104127639757) (lf 139104127639757)) (lf 3375457))) (node (node (node (lf 10000375941) (lf 864780749256523806) (lf 10000375941) (lf 10000375941)) (node (lf 11745452199) (lf 918821191845249054) (lf 11745452199) (lf 11745452199)) (node (lf 7449665551) (lf 1130538757541249062) (lf 7449665551) (lf 7449665551)) (lf 2105589)) (node (node (lf 86871016292486) (lf 100062001127478) (lf 86871016292486) (lf 86871016292486)) (node (lf 65424633159703) (lf 1135001672419541036) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 6124994647185017716744) (lf 6241755165) (lf 6241755165)) (lf 3547567)) (node (node (lf 221195) (lf 6641539521041959993372) (lf 221195) (lf 221195)) (node (lf 4362575917) (lf 105558754000960) (lf 4362575917) (lf 4362575917)) (node (lf 7047274567) (lf 9445669791436188024844) (lf 7047274567) (lf 7047274567)) (lf 3473723)) (node (node (lf 127005875364007) (lf 85768350105628) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163408068740) (lf 738667307118845964) (lf 112163408068740) (lf 112163408068740)) (node (lf 13503584176538450182190) (lf 9445777892120896274470) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3342697))) (node (node (node (lf 9597689991) (lf 819747502097350696) (lf 9597689991) (lf 9597689991)) (node (lf 1581229) (lf 9371756729744811786280) (lf 1581229) (lf 1581229)) (node (lf 6510223433) (lf 1130533261996294212) (lf 6510223433) (lf 6510223433)) (lf 70926889558125)) (node (node (lf 82814444134824463330082835) (lf 107215269396544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 864786791738638382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8523603999) (lf 9445480638052814864392) (lf 8523603999) (lf 8523603999)) (lf 3473693)) (node (node (lf 2080563215) (lf 9297915703657241051164) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 1135012667535917120) (lf 12684992669) (lf 12684992669)) (node (lf 9076870068535266164902) (lf 9076689875064563744782) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 57728185999369) (lf 9297915704756752678942) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874311) (lf 1153059502712422412) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941737) (lf 9445669822222513602628) (lf 1941737) (lf 1941737)) (lf 3219847)))) (node (node (node (node (lf 1106053) (lf 810733699330375708) (lf 1106053) (lf 1106053)) (node (lf 11745452171) (lf 6715425577628246376478) (lf 11745452171) (lf 11745452171)) (node (lf 59928820162573) (lf 1130538756333289492) (lf 59928820162573) (lf 59928820162573)) (lf 68727329300533)) (node (node (lf 11476787339) (lf 94568939520044) (lf 11476787339) (lf 11476787339)) (node (lf 64325255864341) (lf 92365419872296) (lf 64325255864341) (lf 64325255864341)) (node (lf 761939) (lf 1130537660848177232) (lf 761939) (lf 761939)) (lf 9445881521099734106302)) (node (node (lf 1237015) (lf 1144026468625399884) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 98961818452020) (lf 12416622761) (lf 12416622761)) (node (lf 1892515) (lf 9445669789237164769288) (lf 1892515) (lf 1892515)) (lf 3391789)) (node (node (lf 417827) (lf 6715425576528734748700) (lf 417827) (lf 417827)) (node (lf 12819292319) (lf 138546787385430) (lf 12819292319) (lf 12819292319)) (node (lf 1941613) (lf 8707691955289546227748) (lf 1941613) (lf 1941613)) (lf 3408215))) (node (node (node (lf 1409359877) (lf 1134992876326379548) (lf 1409359877) (lf 1409359877)) (node (lf 15906218125) (lf 7527136360068471586846) (lf 15906218125) (lf 15906218125)) (node (lf 130305886822541) (lf 1130517866685792292) (lf 130305886822541) (lf 130305886822541)) (lf 13798700558169410289718)) (node (node (lf 918828891447050372) (lf 98961818411060) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 6936804533563976614036) (lf 9371765739143089799212) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 2056415) (lf 1153059509289091182) (lf 2056415) (lf 2056415)) (lf 2105597)) (node (node (lf 12416376981) (lf 139651063988310) (lf 12416376981) (lf 12416376981)) (node (lf 1548459) (lf 918834385179476022) (lf 1548459) (lf 1548459)) (node (lf 16443580645) (lf 9076545758776975998988) (lf 16443580645) (lf 16443580645)) (lf 3522869)) (node (node (lf 8412490009117514285188) (lf 864776895999770652) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1130517864806744072) (lf 680003) (lf 680003)) (node (lf 16980484301) (lf 9445831934216913190948) (lf 16980484301) (lf 16980484301)) (lf 3514795))) (node (node (node (lf 13221666949) (lf 86867056287774) (lf 13221666949) (lf 13221666949)) (node (lf 12819226767) (lf 1134993975838162974) (lf 12819226767) (lf 12819226767)) (node (lf 12322920488879407054862) (lf 1130517868027969592) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 2105529)) (node (node (lf 1006739465) (lf 107215269199936) (lf 1006739465) (lf 1006739465)) (node (lf 93696104730988573316399126) (lf 1144008871808598060) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16980353181) (lf 7305649318299359805448) (lf 16980353181) (lf 16980353181)) (lf 3326217)) (node (node (lf 1269899) (lf 7526983236581629083676) (lf 1269899) (lf 1269899)) (node (lf 4094074909) (lf 918839882737614912) (lf 4094074909) (lf 4094074909)) (node (lf 7986798631) (lf 9445408583757311688718) (lf 7986798631) (lf 7986798631)) (lf 3408193)) (node (node (lf 8486322021408760414342) (lf 1134992876326535196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5839069255) (lf 828739301008433164) (lf 5839069255) (lf 5839069255)) (node (lf 16040911023) (lf 9002893914660080746552) (lf 16040911023) (lf 16040911023)) (lf 3285391))) (node (node (node (lf 10134610055) (lf 92363809120296) (lf 10134610055) (lf 10134610055)) (node (lf 3691421747) (lf 819747497601056808) (lf 3691421747) (lf 3691421747)) (node (lf 133055068520594) (lf 1130538759554515012) (lf 133055068520594) (lf 133055068520594)) (lf 114852675792889672121417788)) (node (node (lf 14161207443) (lf 1144019866924613667) (lf 14161207443) (lf 14161207443)) (node (lf 31339772813353) (lf 95663954657326) (lf 31339772813353) (lf 31339772813353)) (node (lf 8657838173) (lf 8560117987306438590472) (lf 8657838173) (lf 8657838173)) (lf 3440927)) (node (node (lf 999886538786652302) (lf 6715389547731715719196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1564735) (lf 1135019264605519944) (lf 1564735) (lf 1564735)) (node (lf 13282128667113555558440) (lf 9445804900524521013262) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440973)) (node (node (lf 12416524455) (lf 6715389548831227346974) (lf 12416524455) (lf 12416524455)) (node (lf 44535120437257) (lf 1130511268139532302) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105577) (lf 8707800060372300988486) (lf 2105577) (lf 2105577)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 864780749122306076) (lf 1597573) (lf 1597573)) (node (lf 11068316684945203691532) (lf 810734799982854174) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 100344237589254090412032012) (lf 1130512368188047382) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16980549875)) (node (node (lf 5167489035) (lf 1144021519279570988) (lf 5167489035) (lf 5167489035)) (node (lf 93091568025198314593337364) (lf 9372080988917983051816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 778267) (lf 1130534363923857512) (lf 778267) (lf 778267)) (lf 2105473)) (node (node (lf 47832446984199) (lf 6443139139) (lf 47832446984199) (lf 47832446984199)) (node (lf 499763) (lf 9371864822732938641460) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 9076861008551869251592) (lf 1990851) (lf 1990851)) (lf 3522861)) (node (node (lf 1466531) (lf 810733701276532764) (lf 1466531) (lf 1466531)) (node (lf 17114325151) (lf 137998775836694) (lf 17114325151) (lf 17114325151)) (node (lf 68726792233005) (lf 7674728330355460833316) (lf 68726792233005) (lf 68726792233005)) (lf 3539287))) (node (node (node (lf 4630618117) (lf 756694358199435294) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 9298023791147809767454) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 882796790993436699) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783927)) (node (node (lf 3154239499) (lf 107214464090164) (lf 3154239499) (lf 3154239499)) (node (lf 9002857884217955877012) (lf 864785692898099244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510321749) (lf 7674476113383164837896) (lf 6510321749) (lf 6510321749)) (lf 3187075)) (node (node (lf 1515671) (lf 139648916504672) (lf 1515671) (lf 1515671)) (node (lf 2056383) (lf 100062001266742) (lf 2056383) (lf 2056383)) (node (lf 15906676933) (lf 7674728317161321299980) (lf 15906676933) (lf 15906676933)) (lf 3473719)) (node (node (lf 30239724216359) (lf 9371810766343270563868) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728707) (lf 1098953083653939208) (lf 1728707) (lf 1728707)) (node (lf 139104127393965) (lf 9002839861568947552294) (lf 139104127393965) (lf 139104127393965)) (lf 3228003))) (node (node (node (lf 1543577607) (lf 107212987695134) (lf 1543577607) (lf 1543577607)) (node (lf 131403384938639) (lf 9372080983420424912926) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436448841) (lf 1130537659237564472) (lf 5436448841) (lf 5436448841)) (lf 1024123)) (node (node (lf 5435940873) (lf 105558753960000) (lf 5435940873) (lf 5435940873)) (node (lf 135802102669479) (lf 7084369475098456277038) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 9002749773083725561864) (lf 794719) (lf 794719)) (lf 3522835)) (node (node (lf 103914386137229) (lf 9297870667660967264284) (lf 103914386137229) (lf 103914386137229)) (node (lf 8389107741) (lf 9371864829330008408128) (lf 8389107741) (lf 8389107741)) (node (lf 15638257863) (lf 9445471634152094990350) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 22542605918217) (lf 9372080982320913285148) (lf 22542605918217) (lf 22542605918217)) (node (lf 15436669122) (lf 1130512367516958732) (lf 15436669122) (lf 15436669122)) (node (lf 1144045712696983726) (lf 8707908139066776682552) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 92364748644392) (lf 13355901063) (lf 13355901063)) (node (lf 12148170899) (lf 864783493203755048) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879316) (lf 1130531063107223622) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 9445872513900345000124)) (node (node (lf 46732801122323) (lf 112163272884296) (lf 46732801122323) (lf 46732801122323)) (node (lf 1405158271937331240) (lf 95663954755630) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 876645) (lf 7305793433487435923464) (lf 876645) (lf 876645)) (lf 3326241)) (node (node (lf 253981) (lf 774704903586414620) (lf 253981) (lf 253981)) (node (lf 8523358271) (lf 1144052852273938504) (lf 8523358271) (lf 8523358271)) (node (lf 1908967) (lf 7674584207470803320854) (lf 1908967) (lf 1908967)) (lf 3359055)) (node (node (lf 11342749833) (lf 774706002963824670) (lf 11342749833) (lf 11342749833)) (node (lf 1663051) (lf 1130531059349127182) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 9076861042636729712710) (lf 7986913395) (lf 7986913395)) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 85767544659996) (lf 1597575) (lf 1597575)) (node (lf 11068532865973856010252) (lf 9371756724247253647390) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114897932) (lf 1130534358420930582) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16443547829)) (node (node (lf 42334217805837) (lf 95663954616366) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517816152213) (lf 810742496564248620) (lf 99517816152213) (lf 99517816152213)) (node (lf 104576584825608356753915930) (lf 1130534364192292972) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 70926889394241)) (node (node (lf 12282159251) (lf 139646433132611) (lf 12282159251) (lf 12282159251)) (node (lf 516123) (lf 1144013269855109172) (lf 516123) (lf 516123)) (node (lf 7315726437) (lf 8559955859918876213260) (lf 7315726437) (lf 7315726437)) (lf 3457327)) (node (node (lf 88255274414891845003001860) (lf 7527091322972686172188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11806492703664705601592) (lf 1130481580922486792) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13429788191944442740780) (lf 8707800041680603316260) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 3473755))) (node (node (node (lf 9463472261) (lf 783715955963707422) (lf 9463472261) (lf 9463472261)) (node (lf 11142328850567594852390) (lf 86867861635102) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 5436399631) (lf 1130531060959739942) (lf 5436399631) (lf 5436399631)) (lf 2023669)) (node (node (lf 3154370575) (lf 918834384642531382) (lf 3154370575) (lf 3154370575)) (node (lf 65424767508531) (lf 1135001672419442732) (lf 65424767508531) (lf 65424767508531)) (node (lf 6241820749) (lf 9002650693891923230728) (lf 6241820749) (lf 6241820749)) (lf 3318163)) (node (node (lf 101165137297544) (lf 1144052856904466556) (lf 101165137297544) (lf 101165137297544)) (node (lf 2056347) (lf 1135007169977778230) (lf 2056347) (lf 2056347)) (node (lf 15369543845) (lf 9076689873965052117004) (lf 15369543845) (lf 15369543845)) (lf 3277113)) (node (node (lf 100617059377319) (lf 918820091662532636) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412128261) (lf 1130481581190922252) (lf 46734412128261) (lf 46734412128261)) (node (lf 69826438324271) (lf 8560226090190170095654) (lf 69826438324271) (lf 69826438324271)) (lf 3211625))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 4764852231) (lf 4764852231)) (node (lf 12953444521) (lf 783718700582027304) (lf 12953444521) (lf 12953444521)) (node (lf 663625) (lf 1130512371275055172) (lf 663625) (lf 663625)) (lf 2089211)) (node (node (lf 663565) (lf 107215269314624) (lf 663565) (lf 663565)) (node (lf 7010591510958326464662) (lf 9297978763947629002798) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604055) (lf 7674593206973476683784) (lf 8523604055) (lf 8523604055)) (lf 3277079)) (node (node (lf 990895282651873428) (lf 756690504137375772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 16980123837) (lf 1144019866924777536) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 8781478919489890746382) (lf 16040911015) (lf 16040911015)) (lf 3162439)) (node (node (lf 57727112241161) (lf 756691603649003550) (lf 57727112241161) (lf 57727112241161)) (node (lf 126457193447558) (lf 1130534357749841932) (lf 126457193447558) (lf 126457193447558)) (node (lf 17248936145) (lf 8560181070686570725444) (lf 17248936145) (lf 17248936145)) (lf 3277175))) (node (node (node (lf 9740205152082650513412) (lf 1134999473395925027) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8929043885775664726162) (lf 918826688061177896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426781003847) (lf 1130537660177088582) (lf 65426781003847) (lf 65426781003847)) (lf 70927023792239)) (node (node (lf 10182836931262867980292) (lf 112155823800387) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953526455) (lf 1144009971320225838) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 7674737322161552801800) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 532509) (lf 6641611578635998052380) (lf 532509) (lf 532509)) (node (lf 4228243487) (lf 112156629188684) (lf 4228243487) (lf 4228243487)) (node (lf 7449976939) (lf 7674593222366639472676) (lf 7449976939) (lf 7449976939)) (lf 3539279)) (node (node (lf 12416524425) (lf 9371720695450234617886) (lf 12416524425) (lf 12416524425)) (node (lf 614411) (lf 1130538755930636302) (lf 614411) (lf 614411)) (node (lf 16443662515) (lf 9076861048134287851600) (lf 16443662515) (lf 16443662515)) (lf 3506559))))) (node (node (node (node (node (lf 286725) (lf 878288799225069596) (lf 286725) (lf 286725)) (node (lf 11745468587) (lf 783713203023888414) (lf 11745468587) (lf 11745468587)) (node (lf 59928551710789) (lf 1130517865612050452) (lf 59928551710789) (lf 59928551710789)) (lf 68727329415253)) (node (node (lf 9597722763) (lf 107213927022636) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412517) (lf 1144006672785145896) (lf 64324987412517) (lf 64324987412517)) (node (lf 12618104422856248672278) (lf 1130533262801600592) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 115457138711704186097745982)) (node (node (lf 12147925125) (lf 112163273048140) (lf 12147925125) (lf 12147925125)) (node (lf 12953526453) (lf 864790090944610356) (lf 12953526453) (lf 12953526453)) (node (lf 1925351) (lf 8707800026287440527368) (lf 1925351) (lf 1925351)) (lf 3375401)) (node (node (lf 303139) (lf 783712103512260636) (lf 303139) (lf 303139)) (node (lf 12953575583) (lf 138546787385428) (lf 12953575583) (lf 12953575583)) (node (lf 16040943819) (lf 7305739405685070168100) (lf 16040943819) (lf 16040943819)) (lf 3490133))) (node (node (node (lf 7158066364012550996100) (lf 85768349966364) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611185293) (lf 9297978755151535980574) (lf 11611185293) (lf 11611185293)) (node (lf 130306960662733) (lf 828752495148040219) (lf 130306960662733) (lf 130306960662733)) (lf 69826975162423)) (node (node (lf 112711552966797) (lf 864790088998453300) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702591025317) (lf 819749695819005996) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810587) (lf 1130538762238869612) (lf 1810587) (lf 1810587)) (lf 2105599)) (node (node (lf 100615985488007) (lf 138546787303491) (lf 100615985488007) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 9298023804341949300790) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852564549) (lf 9445471633052583362572) (lf 7852564549) (lf 7852564549)) (lf 3424565)) (node (node (lf 125906229502117) (lf 9371765730346996776988) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 1130504670667014152) (lf 565315) (lf 565315)) (node (lf 16980484325) (lf 9003056033251550101540) (lf 16980484325) (lf 16980484325)) (lf 3408225))) (node (node (node (lf 11074117765) (lf 864777994370547742) (lf 11074117765) (lf 11074117765)) (node (lf 12819226791) (lf 86867190644766) (lf 12819226791) (lf 12819226791)) (node (lf 12322920488879407054918) (lf 882806686598234139) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 2007273)) (node (node (lf 95667109314694) (lf 107214598307894) (lf 95667109314694) (lf 95667109314694)) (node (lf 93694038668630720082395158) (lf 1144008871808499756) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 7305586267904576503816) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 1286299) (lf 6715326497336932417564) (lf 1286299) (lf 1286299)) (node (lf 4362575901) (lf 105559559307328) (lf 4362575901) (lf 4362575901)) (node (lf 7047274535) (lf 9076842996352382992396) (lf 7047274535) (lf 7047274535)) (lf 3506491)) (node (node (lf 6715398561535624495238) (lf 1134992876326518812) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 738667312957390860) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718443) (lf 9076861025044543668262) (lf 17114718443) (lf 17114718443)) (lf 3195245))) (node (node (node (lf 10134560903) (lf 864783491727163427) (lf 10134560903) (lf 10134560903)) (node (lf 1581225) (lf 819747495990444072) (lf 1581225) (lf 1581225)) (node (lf 1712332) (lf 1130534361507938372) (lf 1712332) (lf 1712332)) (lf 68727329366109)) (node (node (lf 10134659219) (lf 1135012670153392192) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 864786792409727022) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587295) (lf 7231952413996934955016) (lf 17114587295) (lf 17114587295)) (lf 3490077)) (node (node (lf 86441664369572064459407374) (lf 9371702679952213475356) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 16980091053) (lf 1144019866924875840) (lf 16980091053) (lf 16980091053)) (node (lf 1908841) (lf 8781587005880947834894) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 10920724715757726105608) (lf 9371702681051725103134) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535120453641) (lf 1130485979371716622) (lf 44535120453641) (lf 44535120453641)) (node (lf 17248919761) (lf 9445777908613570691140) (lf 17248919761) (lf 17248919761)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 819740898585133084) (lf 1138821) (lf 1138821)) (node (lf 15772016811) (lf 7084360459103108497438) (lf 15772016811) (lf 15772016811)) (node (lf 59929625468997) (lf 1130494776001740822) (lf 59929625468997) (lf 59929625468997)) (lf 68727329169461)) (node (node (lf 13624270987) (lf 94564442988588) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 92365419888680) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 1130538760359821392) (lf 761931) (lf 761931)) (lf 9445881521099733975230)) (node (node (lf 47832446984211) (lf 5772050499) (lf 47832446984211) (lf 47832446984211)) (node (lf 1515701) (lf 98962489540660) (lf 1515701) (lf 1515701)) (node (lf 1990891) (lf 8707908112678497615880) (lf 1990891) (lf 1990891)) (lf 3440941)) (node (node (lf 1351843) (lf 7084360458003596869660) (lf 1351843) (lf 1351843)) (node (lf 17114325175) (lf 139646433230934) (lf 17114325175) (lf 17114325175)) (node (lf 68726792478797) (lf 9002839860469435924516) (lf 68726792478797) (lf 68726792478797)) (lf 3424599))) (node (node (node (lf 2483101701) (lf 1144003926019784732) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 864777995511398430) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898132676) (lf 828753594659684379) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 17114783987)) (node (node (lf 918828892453707914) (lf 107214464008244) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 9002857885867424759972) (lf 7527136367765052981292) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056395) (lf 1130538762775740532) (lf 2056395) (lf 2056395)) (lf 17249050817)) (node (node (lf 1237141) (lf 138549404860512) (lf 1237141) (lf 1237141)) (node (lf 2056381) (lf 918834385984782390) (lf 2056381) (lf 2056381)) (node (lf 15638241477) (lf 7674674273965792755724) (lf 15638241477) (lf 15638241477)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 864776896133988380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 1130531058946473992) (lf 1614019) (lf 1614019)) (node (lf 16980484269) (lf 7674674288259443916838) (lf 16980484269) (lf 16980484269)) (lf 3539297))) (node (node (node (lf 13221798021) (lf 107212987596830) (lf 13221798021) (lf 13221798021)) (node (lf 16040452239) (lf 1144001175227121694) (lf 16040452239) (lf 16040452239)) (node (lf 12322920488879407022094) (lf 1130531062167699512) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 1908921)) (node (node (lf 122893) (lf 918839882200670272) (lf 122893) (lf 122893)) (node (lf 101717107957927) (lf 9372080991117006307372) (lf 101717107957927) (lf 101717107957927)) (node (lf 138553297830044) (lf 7674584199774221926408) (lf 138553297830044) (lf 138553297830044)) (lf 3457291)) (node (node (lf 1286173) (lf 711654508668895260) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 918839882871832640) (lf 8389107765) (lf 8389107765)) (node (lf 6912794663) (lf 6125057700878335901710) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 8486322024707295297670) (lf 1144000075715493916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912925767) (lf 828739305504964620) (lf 6912925767) (lf 6912925767)) (node (lf 17114718383) (lf 8560181064089500958776) (lf 17114718383) (lf 17114718383)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 107213658587176) (lf 11208351879) (lf 11208351879)) (node (lf 3557187603) (lf 9297978760649094119464) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 1153059506470518852) (lf 64327135043605) (lf 64327135043605)) (lf 114852565098911132447113276)) (node (node (lf 7748434236364146507923) (lf 1144019869408149568) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953558569) (lf 1135002771931070510) (lf 35737953558569) (lf 35737953558569)) (node (lf 8657838161) (lf 8707691939896383438856) (lf 8657838161) (lf 8657838161)) (lf 3473695)) (node (node (lf 999903581552459926) (lf 7084324429206577840156) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592311) (lf 1144026463994478664) (lf 4362592311) (lf 4362592311)) (node (lf 13282128667113555558440) (lf 7674584206371291693076) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457357)) (node (node (lf 11342766217) (lf 7084324430306089467934) (lf 11342766217) (lf 11342766217)) (node (lf 57729259970569) (lf 891790796242771982) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908945) (lf 9002947965552190685254) (lf 1908945) (lf 1908945)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 864776894858919964) (lf 1138823) (lf 1138823)) (node (lf 11068532865973856059428) (lf 810734800117071902) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 100344827885064449117683724) (lf 1130517865746268182) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16443662517)) (node (node (lf 3020136461) (lf 864786796906020910) (lf 3020136461) (lf 3020136461)) (node (lf 93091568025196665124454420) (lf 7084333445201925619756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 680011) (lf 1130537662458789992) (lf 680011) (lf 680011)) (lf 70927023841377)) (node (node (lf 10256632915856606773254) (lf 13087014996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 499755) (lf 1135006070466052148) (lf 499755) (lf 499755)) (node (lf 1990819) (lf 6051198665889813790732) (lf 1990819) (lf 1990819)) (lf 3359023)) (node (node (lf 1351717) (lf 9297969746852769595420) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 138002668584987) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590572) (lf 7674737337554715590692) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3359067))) (node (node (node (lf 2483200005) (lf 878294296917508126) (lf 2483200005) (lf 2483200005)) (node (lf 61026049810471) (lf 9371810767442782191646) (lf 61026049810471) (lf 61026049810471)) (node (lf 8707854107422429315212) (lf 1130511269750145062) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16577781943)) (node (node (lf 3154370575) (lf 1144021519816441908) (lf 3154370575) (lf 3154370575)) (node (lf 9002857885867424645268) (lf 9298023798844391161900) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510321741) (lf 9076428662987640897544) (lf 6510321741) (lf 6510321741)) (lf 3195139)) (node (node (lf 1220745) (lf 139646433230915) (lf 1220745) (lf 1220745)) (node (lf 1466539) (lf 1135007169977679926) (lf 1466539) (lf 1466539)) (node (lf 15906676901) (lf 8707745985290935238668) (lf 15906676901) (lf 15906676901)) (lf 3506487)) (node (node (lf 88859811084653856798556166) (lf 918820090991411228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 1130537656016338952) (lf 1613893) (lf 1613893)) (node (lf 9298226494919463764140) (lf 9076626837863919976486) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1134993975838007326) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 774711499716657192) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 1130538758749208632) (lf 6510223437) (lf 6510223437)) (lf 1040507)) (node (node (lf 663567) (lf 107215269298240) (lf 663567) (lf 663567)) (node (lf 135802102669463) (lf 819750794525327406) (lf 135802102669463) (lf 135802102669463)) (node (lf 8523620447) (lf 9445471630853560107016) (lf 8523620447) (lf 8523620447)) (lf 3293461)) (node (node (lf 121506572181645) (lf 9371657643955939688476) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559221) (lf 105558888316992) (lf 12953559221) (lf 12953559221)) (node (lf 15638257831) (lf 6789149494732342476814) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 57727112241189) (lf 6346436652957855711262) (lf 57727112241189) (lf 57727112241189)) (node (lf 13356253318) (lf 1130517865075179532) (lf 13356253318) (lf 13356253318)) (node (lf 16040960233) (lf 9445777902016500924472) (lf 16040960233) (lf 16040960233)) (lf 3309941))) (node (node (node (lf 13356032135) (lf 92365419511843) (lf 13356032135) (lf 13356032135)) (node (lf 16308936883) (lf 864783493874843688) (lf 16308936883) (lf 16308936883)) (node (lf 12544308434414017740820) (lf 1130533262130511942) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 9445872513899808129212)) (node (node (lf 46731190509573) (lf 13087014984) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115288719541) (lf 1135002771931168814) (lf 106115288719541) (lf 106115288719541)) (node (lf 942181) (lf 7674728314962298044424) (lf 942181) (lf 942181)) (lf 3178789)) (node (node (lf 532511) (lf 774704904257503260) (lf 532511) (lf 532511)) (node (lf 4228309039) (lf 112156629172300) (lf 4228309039) (lf 4228309039)) (node (lf 15638257833) (lf 7305658333195195957270) (lf 15638257833) (lf 15638257833)) (lf 3408207)) (node (node (lf 15637749925) (lf 774706003098042398) (lf 15637749925) (lf 15637749925)) (node (lf 630859) (lf 1130533258372415502) (lf 630859) (lf 630859)) (node (lf 111830139851395719213236274) (lf 8707908152260916215888) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 85767678877724) (lf 1204363) (lf 1204363)) (node (lf 11611234469) (lf 7084369466302363254814) (lf 11611234469) (lf 11611234469)) (node (lf 130305886871749) (lf 1130538756467507222) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513980596)) (node (node (lf 95118293049483) (lf 107214061436974) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322573461) (lf 810742497369554988) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 1130537662727225452) (lf 1827037) (lf 1827037)) (lf 1729453183732547648)) (node (node (lf 10671546503) (lf 139651063988308) (lf 10671546503) (lf 10671546503)) (node (lf 417835) (lf 9372080995515052818484) (lf 417835) (lf 417835)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (lf 3506479)) (node (node (lf 99517413531813) (lf 819740899725983772) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575609) (lf 1130484879457419272) (lf 12953575609) (lf 12953575609)) (node (lf 16980484331) (lf 8781587017975575740452) (lf 16980484331) (lf 16980484331)) (lf 3490139))) (node (node (node (lf 10000343173) (lf 810734798842003486) (lf 10000343173) (lf 10000343173)) (node (lf 11142328842320922066958) (lf 1134993975838048286) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 7449747471) (lf 1130533259983028262) (lf 7449747471) (lf 7449747471)) (lf 2105591)) (node (node (lf 96217938911371) (lf 107214598209590) (lf 96217938911371) (lf 96217938911371)) (node (lf 31339772698647) (lf 918828888426643500) (lf 31339772698647) (lf 31339772698647)) (node (lf 8389369941) (lf 9076437670186895654920) (lf 8389369941) (lf 8389369941)) (lf 3449251)) (node (node (lf 237595) (lf 6198817663272125448220) (lf 237595) (lf 237595)) (node (lf 9224227824150015983770) (lf 1144014369366736950) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892455) (lf 9445624755439914237964) (lf 1892455) (lf 1892455)) (lf 3359035)) (node (node (lf 100616656707719) (lf 918820092333621276) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 1130484879725854732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449960495) (lf 9445669805729839185958) (lf 7449960495) (lf 7449960495)) (lf 3228009))) (node (node (node (lf 2617434119) (lf 774711497837576227) (lf 2617434119) (lf 2617434119)) (node (lf 1433769) (lf 810740296735686696) (lf 1433769) (lf 1433769)) (node (lf 794705) (lf 1130517868833275972) (lf 794705) (lf 794705)) (lf 2056435)) (node (node (lf 663561) (lf 105559559241763) (lf 663561) (lf 663561)) (node (lf 9076653869361651925158) (lf 9371765740242601426990) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376054815) (lf 8560036922513145774088) (lf 6376054815) (lf 6376054815)) (lf 3375389)) (node (node (lf 990895282651873420) (lf 7527028272577902870556) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12685058221) (lf 105559559422016) (lf 12685058221) (lf 12685058221)) (node (lf 16577781959) (lf 9445561706144642564110) (lf 16577781959) (lf 16577781959)) (lf 3211591)) (node (node (lf 31338833158153) (lf 756691604454309918) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535120453701) (lf 1098955282677194764) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105583) (lf 9445624786226239815748) (lf 2105583) (lf 2105583)) (lf 3309943))) (node (node (node (lf 92368171745412) (lf 1135014319756378152) (lf 92368171745412) (lf 92368171745412)) (node (lf 1482805) (lf 92364614467624) (lf 1482805) (lf 1482805)) (node (lf 65426781003799) (lf 1130538759688732742) (lf 65426781003799) (lf 65426781003799)) (lf 69826975227999)) (node (node (lf 10537312403) (lf 112163272949836) (lf 10537312403) (lf 10537312403)) (node (lf 12953526455) (lf 9372080992216517935150) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 8560181037701221892104) (lf 1925349) (lf 1925349)) (lf 3211559)) (node (node (lf 794653) (lf 6715398554930970476572) (lf 794653) (lf 794653)) (node (lf 8523341871) (lf 1135019264605683788) (lf 8523341871) (lf 8523341871)) (node (lf 7315742795) (lf 8560036937906308562980) (lf 7315742795) (lf 7315742795)) (lf 3375445)) (node (node (lf 15637749897) (lf 6641611579735509680158) (lf 15637749897) (lf 15637749897)) (node (lf 15772262603) (lf 1152999578523361294) (lf 15772262603) (lf 15772262603)) (node (lf 16577880275) (lf 9445795929609149972560) (lf 16577880275) (lf 16577880275)) (lf 3539327))))) (node (node (node (node (node (lf 548883) (lf 774708756574732316) (lf 548883) (lf 548883)) (node (lf 11611234443) (lf 9297942726354516951070) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162629) (lf 1130531059751780372) (lf 59928820162629) (lf 59928820162629)) (lf 64329148440629)) (node (node (lf 11476770955) (lf 94563637682220) (lf 11476770955) (lf 11476770955)) (node (lf 31339638464533) (lf 918826688598081576) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248573974) (lf 1130534362313244752) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 115457101795695841518534718)) (node (node (lf 99516339626117) (lf 1135019264605519939) (lf 99516339626117) (lf 99516339626117)) (node (lf 12953526453) (lf 9298023803242437673012) (lf 12953526453) (lf 12953526453)) (node (lf 1990887) (lf 9002947931467330224136) (lf 1990887) (lf 1990887)) (lf 3424553)) (node (node (lf 319523) (lf 9297942725255005323292) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 139646433230932) (lf 17114341567) (lf 17114341567)) (node (lf 16040943787) (lf 7674674287159932289060) (lf 16040943787) (lf 16040943787)) (lf 3539285))) (node (node (node (lf 1089541) (lf 107212853477404) (lf 1089541) (lf 1089541)) (node (lf 15906218149) (lf 9371765731446508404766) (lf 15906218149) (lf 15906218149)) (node (lf 121510062301325) (lf 828752499644497956) (lf 121510062301325) (lf 121510062301325)) (lf 69826975031351)) (node (node (lf 774704907278172292) (lf 878307492533633076) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 103915996881045) (lf 819749696624312364) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 1153059509154873452) (lf 1827027) (lf 1827027)) (lf 17249067201)) (node (node (lf 819742003734659206) (lf 138551552344150) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564861) (lf 9371810780636921724982) (lf 1564861) (lf 1564861)) (node (lf 7852564517) (lf 6789149493632830849036) (lf 7852564517) (lf 7852564517)) (lf 3473717)) (node (node (lf 6641602578041397330052) (lf 864776895194464284) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 581699) (lf 1130511267736879112) (lf 581699) (lf 581699)) (node (lf 15906676941) (lf 9445777891021384646692) (lf 15906676941) (lf 15906676941)) (lf 3440993))) (node (node (node (lf 13221601413) (lf 878307491057238046) (lf 13221601413) (lf 13221601413)) (node (lf 11745419407) (lf 86867861733406) (lf 11745419407) (lf 11745419407)) (node (lf 12322848423588385046542) (lf 1130511270958104632) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 2007225)) (node (node (lf 95668115988618) (lf 1135014320695902262) (lf 95668115988618) (lf 95668115988618)) (node (lf 93696104730989123407855654) (lf 94564443144236) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353229) (lf 6125057697579801018376) (lf 16980353229) (lf 16980353229)) (lf 3211529)) (node (node (lf 1302683) (lf 7084261378811794538524) (lf 1302683) (lf 1302683)) (node (lf 8389140541) (lf 1135012667535720512) (lf 8389140541) (lf 8389140541)) (node (lf 7449927751) (lf 9076861010750892507148) (lf 7449927751) (lf 7449927751)) (lf 3350935)) (node (node (lf 8486322024707362447522) (lf 1144000075715477532) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125357547602052) (lf 747674506507804684) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943791) (lf 7305793459875714990136) (lf 16040943791) (lf 16040943791)) (lf 3244397))) (node (node (node (lf 11208302727) (lf 864783498371137576) (lf 11208302727) (lf 11208302727)) (node (lf 105564794618024) (lf 7527091329569755938856) (lf 105564794618024) (lf 105564794618024)) (node (lf 5839167571) (lf 1098986069003108379) (lf 5839167571) (lf 5839167571)) (lf 68727329366077)) (node (node (lf 12013707411) (lf 1135012667535679552) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 17047478430) (lf 7305739390291907379208) (lf 17047478430) (lf 17047478430)) (lf 3359007)) (node (node (lf 105014031999119) (lf 6420241642551826022428) (lf 105014031999119) (lf 105014031999119)) (node (lf 16980091037) (lf 9372081002112122585152) (lf 16980091037) (lf 16980091037)) (node (lf 1621353597059760200) (lf 9076734911060837531662) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3375437)) (node (node (lf 11342766245) (lf 6420241643651337650206) (lf 11342766245) (lf 11342766245)) (node (lf 57729259986953) (lf 1130494775464869902) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105581) (lf 9076861041537218084932) (lf 2105581) (lf 2105581)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 878301993364799516) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 810734799177547806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551661581) (lf 1130504671606538262) (lf 59928551661581) (lf 59928551661581)) (lf 64328208916533)) (node (node (lf 7453250302387237781643) (lf 107213927219244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93089501971846011145191444) (lf 1134999473396383784) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1007709) (lf 1153059507275825232) (lf 1007709) (lf 1007709)) (lf 9445881521099197104318)) (node (node (lf 47830836371463) (lf 13086933076) (lf 47830836371463) (lf 47830836371463)) (node (lf 1581241) (lf 918833285667848244) (lf 1581241) (lf 1581241)) (node (lf 1925315) (lf 9003056017858387312648) (lf 1925315) (lf 1925315)) (lf 3457325)) (node (node (lf 1368227) (lf 7527082315773431414812) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 1144052852273938528) (lf 12819226783) (lf 12819226783)) (node (lf 68726792478765) (lf 9076626836764408348708) (lf 68726792478765) (lf 68726792478765)) (lf 3473751))) (node (node (node (lf 4630585349) (lf 1144000075715338268) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 864777995645616158) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117504253868195217548) (lf 828753599156125734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577880247)) (node (node (lf 918828892453707908) (lf 98966986031156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9002857885867424759956) (lf 864785692092792876) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956932425629850) (lf 5460866824533992112136) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 17249050817)) (node (node (lf 12416376969) (lf 138546787385411) (lf 12416376969) (lf 12416376969)) (node (lf 1564851) (lf 9298077847537477845046) (lf 1564851) (lf 1564851)) (node (lf 15638241445) (lf 9002839847275296391180) (lf 15638241445) (lf 15638241445)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 864776896805077020) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 1130533257969762312) (lf 1630403) (lf 1630403)) (node (lf 139104127590605) (lf 8560118003799113007142) (lf 139104127590605) (lf 139104127590605)) (lf 3162467))) (node (node (node (lf 1105927) (lf 89620801650718) (lf 1105927) (lf 1105927)) (node (lf 96218744414351) (lf 1134993975838244894) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879004368910) (lf 1130533261190987832) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 1153056760913526968)) (node (node (lf 5435940877) (lf 918841539252813888) (lf 5435940877) (lf 5435940877)) (node (lf 105015777091751) (lf 7084360467899201519662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (lf 3375377)) (node (node (lf 1946329101) (lf 711654508803112988) (lf 1946329101) (lf 1946329101)) (node (lf 4094009373) (lf 918839883542921280) (lf 4094009373) (lf 4094009373)) (node (lf 16040927463) (lf 7305649321597894688782) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 1384489) (lf 1134992876326617116) (lf 1384489) (lf 1384489)) (node (lf 5839052807) (lf 1130504670935449612) (lf 5839052807) (lf 5839052807)) (node (lf 140203773485231) (lf 9002902921859335503928) (lf 140203773485231) (lf 140203773485231)) (lf 3391859))) (node (node (node (lf 13355835527) (lf 918826688060915747) (lf 13355835527) (lf 13355835527)) (node (lf 7717953587) (lf 9371765736944066543656) (lf 7717953587) (lf 7717953587)) (node (lf 12544308438262509879364) (lf 936857579513495579) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 9445872513900345131228)) (node (node (lf 1220629) (lf 1144019866924638272) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 918829987938271278) (lf 35737953542185) (lf 35737953542185)) (node (lf 12987084341976450695248) (lf 9002839845076273135624) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3490079)) (node (node (lf 999903581552459918) (lf 7527046286976412385308) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592303) (lf 138546787385416) (lf 4362592303) (lf 4362592303)) (node (lf 1621353597059530792) (lf 7674674278363839266836) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3490125)) (node (node (lf 15637749927) (lf 774706002158518302) (lf 15637749927) (lf 15637749927)) (node (lf 57729796874249) (lf 1130512367651176462) (lf 57729796874249) (lf 57729796874249)) (node (lf 2105553) (lf 9445669823322025230406) (lf 2105553) (lf 2105553)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 878307490923020316) (lf 1204359) (lf 1204359)) (node (lf 11068532857727317475340) (lf 810734800788160542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947084) (lf 1130531059885998102) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980549861)) (node (node (lf 5167620109) (lf 95663149309998) (lf 5167620109) (lf 5167620109)) (node (lf 101716973740197) (lf 783720899605282860) (lf 101716973740197) (lf 101716973740197)) (node (lf 679963) (lf 1130538761970434152) (lf 679963) (lf 679963)) (lf 70927023841345)) (node (node (lf 10256777044238822162438) (lf 138546787287107) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499739) (lf 98962489655348) (lf 499739) (lf 499739)) (node (lf 8929278100447367282850) (lf 6789068428839538032652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408175)) (node (node (lf 29140078370853) (lf 9371756723147742019612) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575999) (lf 138005084799003) (lf 8657575999) (lf 8657575999)) (node (lf 13429720636300764741676) (lf 9445624768634053771300) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3391835))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 61026049777679) (lf 918821190503039006) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898083468) (lf 1130512369261789222) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1144050111280365750)) (node (node (lf 253967) (lf 864791194952532022) (lf 253967) (lf 253967)) (node (lf 1499191) (lf 9371810775139363586092) (lf 1499191) (lf 1499191)) (node (lf 8389402717) (lf 6124958618387998687240) (lf 8389402717) (lf 8389402717)) (lf 3219847)) (node (node (lf 1515669) (lf 139651063988320) (lf 1515669) (lf 1515669)) (node (lf 2056371) (lf 100062001283126) (lf 2056371) (lf 2056371)) (node (lf 16443547845) (lf 9076680866765797359628) (lf 16443547845) (lf 16443547845)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 85768350007324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1130538755527983112) (lf 46734412161093) (lf 46734412161093)) (node (lf 1957999) (lf 9445561719338782097446) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 4764803079) (lf 1135014319085289502) (lf 4764803079) (lf 4764803079)) (node (lf 12953444525) (lf 7527046293573482151976) (lf 12953444525) (lf 12953444525)) (node (lf 663629) (lf 1153059505665212472) (lf 663629) (lf 663629)) (lf 1007731)) (node (node (lf 106505) (lf 105564055715904) (lf 106505) (lf 106505)) (node (lf 135801968418967) (lf 819750795464851502) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 6789149491433807593480) (lf 6510338079) (lf 6510338079)) (lf 3162391)) (node (node (lf 846763051944411276) (lf 6641584557038233780252) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953559213) (lf 105559559405632) (lf 12953559213) (lf 12953559213)) (node (lf 16577847527) (lf 7305658328797149446158) (lf 16577847527) (lf 16577847527)) (lf 3293509)) (node (node (lf 31338833174537) (lf 6715371534432717832222) (lf 31338833174537) (lf 31338833174537)) (node (lf 126457193447558) (lf 1130531059214909452) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958125) (lf 9076861034940148318264) (lf 1958125) (lf 1958125)) (lf 3162487))) (node (node (node (lf 1122313) (lf 92369916264488) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9298023796645367906344) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726246480931749908) (lf 1130534361642156102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9335178535360133824700)) (node (node (lf 46732801187861) (lf 138551552344136) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416639157) (lf 95663954772014) (lf 12416639157) (lf 12416639157)) (node (lf 942183) (lf 8560172030501967134728) (lf 942183) (lf 942183)) (lf 3195173)) (node (node (lf 794655) (lf 9297933718055750565916) (lf 794655) (lf 794655)) (node (lf 4228309023) (lf 1135019264605585484) (lf 4228309023) (lf 4228309023)) (node (lf 1908965) (lf 9076861016248450646038) (lf 1908965) (lf 1908965)) (lf 3457359)) (node (node (lf 101716168319113) (lf 774706003769131038) (lf 101716168319113) (lf 101716168319113)) (node (lf 7181279307) (lf 1130534357884059662) (lf 7181279307) (lf 7181279307)) (node (lf 16577896691) (lf 9003056057440805912656) (lf 16577896691) (lf 16577896691)) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 107212853395484) (lf 1335435) (lf 1335435)) (node (lf 11611234445) (lf 819741998432305182) (lf 11611234445) (lf 11611234445)) (node (lf 130305886871693) (lf 1153003976569872406) (lf 130305886871693) (lf 130305886871693)) (lf 2023543)) (node (node (lf 112710479093899) (lf 819754099167117364) (lf 112710479093899) (lf 112710479093899)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1810643) (lf 1108015258624950299) (lf 1810643) (lf 1810643)) (lf 17249067261)) (node (node (lf 12282224791) (lf 10939531350) (lf 12282224791) (lf 12282224791)) (node (lf 417819) (lf 7527136373262611120182) (lf 417819) (lf 417819)) (node (lf 7047258181) (lf 7231862344203410636812) (lf 7047258181) (lf 7047258181)) (lf 3522863)) (node (node (lf 99517145063557) (lf 819740899860201500) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559295) (lf 1130485978969063432) (lf 17248559295) (lf 17248559295)) (node (lf 15906726093) (lf 9002947946860493013028) (lf 15906726093) (lf 15906726093)) (lf 3539291))) (node (node (node (lf 11074084997) (lf 878300893987373086) (lf 11074084997) (lf 11074084997)) (node (lf 11142328850567594852366) (lf 1144001175227007006) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7449698375) (lf 1130534359494672422) (lf 7449698375) (lf 7449698375)) (lf 2023657)) (node (node (lf 96217938911367) (lf 100061330038838) (lf 96217938911367) (lf 96217938911367)) (node (lf 65424767508519) (lf 9298077842039919706156) (lf 65424767508519) (lf 65424767508519)) (node (lf 6241820701) (lf 9445372551661757775880) (lf 6241820701) (lf 6241820701)) (lf 3482023)) (node (node (lf 253979) (lf 6346391615862070296604) (lf 253979) (lf 253979)) (node (lf 1548349) (lf 9372080996614564446262) (lf 1548349) (lf 1548349)) (node (lf 7449944167) (lf 8560226075896518934540) (lf 7449944167) (lf 7449944167)) (lf 3391803)) (node (node (lf 127005875314855) (lf 9298077833243826683932) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 675616911731638284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69826438291503) (lf 8707908129171172032550) (lf 69826438291503) (lf 69826438291503)) (lf 3260777))) (node (node (node (lf 4764917767) (lf 878296496611885096) (lf 4764917767) (lf 4764917767)) (node (lf 1581231) (lf 7527082322370501181480) (lf 1581231) (lf 1581231)) (node (lf 5436448841) (lf 1044942872669356059) (lf 5436448841) (lf 5436448841)) (lf 2056427)) (node (node (lf 1225023080049508360) (lf 105564055797824) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 9076653869361651925142) (lf 7527136368864564609070) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1040479) (lf 8707610875103090622472) (lf 1040479) (lf 1040479)) (lf 3391773)) (node (node (lf 8117414155484147122316) (lf 756690505076899868) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058205) (lf 1135012667535835200) (lf 12685058205) (lf 12685058205)) (node (lf 16577781927) (lf 7674737325460087685134) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 57728185999397) (lf 756691604588527646) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 1130537656284774412) (lf 57729259987013) (lf 57729259987013)) (node (lf 1958097) (lf 8560226106682844512324) (lf 1958097) (lf 1958097)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1144006672784883747) (lf 1138699) (lf 1138699)) (node (lf 31339638579237) (lf 92364748685352) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426780905495) (lf 1153030364848504859) (lf 65426780905495) (lf 65426780905495)) (lf 69826975227967)) (node (node (lf 12147925139) (lf 112155958018115) (lf 12147925139) (lf 12147925139)) (node (lf 12416639145) (lf 819754094670823476) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 9076689871766028861448) (lf 1990885) (lf 1990885)) (lf 3260711)) (node (node (lf 6510092317) (lf 7084333436405832597532) (lf 6510092317) (lf 6510092317)) (node (lf 8523341855) (lf 1144026463994642508) (lf 8523341855) (lf 8523341855)) (node (lf 16040960235) (lf 8707610890496253411364) (lf 16040960235) (lf 16040960235)) (lf 3391829)) (node (node (lf 8560118005452542083208) (lf 7084333437505344225310) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 13758980235) (lf 1130494775867523092) (lf 13758980235) (lf 13758980235)) (node (lf 16577880243) (lf 9076861061328427384936) (lf 16577880243) (lf 16577880243)) (lf 3342721))))))
set_option maxRecDepth 524288 in
private def p24501 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f74315429985420a6419e4ee58c9a3b946c381d71e013c2e324863f0c8a368c6d08d9f0cf617cc3144ee59dca19346c34f098bb23672772cee51cba3652780cf011af53a360c38e8c9dcb015c31f8da11e0235ec15f8ee70df61f843628ee49e0f15ec2cb4f05848e398a781c23301893b8e1d382c31d9a3b9c77187609e03398c77fc24718513b96772807a9dfb18b428b47b18fc61ec427c47dd8f421f7277dc18f03951f563ea87569df31f843eb4ef78732368a77ac18700aa3a362a58e8c9de70b4c0e54ef1874a00bc1df4eed9b2a3bb47314ee9875a3ba2777c20d06793bb66dc82471dd736742218d509dd3012c1e34ee7830e15340db4ee5804e00bc6c983ad1d7f14b41e34db98492398a114c2291b723afc66680671af604e46c381d91daa367c0338d7b00ca35cc75081351ad93afe06883e71aa201bc6ca4db9809e3afc666806900ce018c6bd8db91aa23b940ec81391b0d3b967728e9e9d7f03446a8806d00de01ac6bd8db903b63afc772c7e10f7215aa75fc1871ae61bec75f8ed1057a36843208d869dbf0e4c272816c9d3f061c74f4ecf9d9e1c0a750c2bd051639ac7614e1b8016006c70d4229809e364c7508ccd005e0fb40688d5100da01bc6bd8db91b2a076c7648ede843f08a410f833c9d7b061c15e81d9022a3af40db4ee38f421c02750c04f1b2601a46ca80671b7201946b98d7b00c6354475081d91b0e0f7c1d286411b423b343b0824b8496159a770c4a908593a860c38ea11dbf0f7c2b64edd8016005428d8d9b0a3e08ac6c9842b01553b6e28d856c9db301ac614c0d11aa114362ab86370a1a174a125c7a10f81059e73887b882a7110c6ce40e5805635b4072802f1b260eb46908027185630a40688d51010a00940c9819102a60cf40b3824b1d35054e11481531d4d3a467488d509cf30ebc73c4ed780ea39522fbc5f70a6e145a75dcecd1d76045a76ac5371cf53b4e1d68e1a9da30b0c7614ecf8e8e1f0c2b44d21805a00a46904ebb9d761d7a766c54908fe0f42765cead00ae3b263e08ec780f60b8e3d086c885c30b8419782e29d8b00ec74c4e6d830a39b2761c1871d7d3b060c382bf03b206dc740856e9d7f151402e81b687a70ebc1e94ebd8dfe3aee3e586da856b01bc1eb42b1856a0ca41584e5180ea394275cceb90d361a645494eb9951e1a5c5484eb7894612741c6868c8d7718cc35d4eb58a8214742f985670f721f843eb86289d67063402281a69d63194c26080990836164c10c8eaf8fda1c3e3e6870e8e271d3c3894ead8a8615b2755c201047d3aa629d81ae9d4f02140534ea581323502751c38905b53a863dc87e11d3f1bec05c81b49c3308fc32a8e189b73150c2a28db89d3b02140624e9b810a030274cc08501553a5e2af81cc840f0314103808504613a563fb87318fbe1cc2749c3ad0a6e0f220aec14502b93a4604280c29d1f064410380249d1b0afc0db4e8b8032145a744c3a700c20f42743c27106793a160c7855b0a2d3a0e06486c49d0303243dc4e7f87de0f8c5d44e7d88de1fac3c0c7df0f0139ee1d68e7980820f1a73bc5170cba17f4257495b92b605f45404e7586de0e6a739c3a5077939c63f0875a833306140cc45f98cba17e2737c3a50a3e0fa41de45f98bf212ba736c2870a4200d40cd4e6b85e21bec3f08738815f13941c9868e815b02b400680ae9c3b0e2c70e441b86a2164c335416d828e05b220ac415091a106a734c3870d1d19d626386748a63196433986750bee14c428b41f7831a00fc29c82a503ee06b235bc04b07851ad600486b70d690f6e03983da9ccf196c316868d094e1802732c7f10f450f6e1d7855d07b51be629081988dab063c0f582d103951aee1c68e4681f71be407d86bb0da9398e0c7855503de0722730c53f0add1a4632d86908e771f2c39d47c98fc21f223eac6bb0fa9397e29d804d07891bde3f186f69cbb154c72b408f8296023a121c24504860cf270bc3af07a91dde70b87769cb7196c0e6855b0abe1a4272cc18f0399395e1d783da9cab0ebc725c56107b539260a28e4a8fb31a9c34f8b628f8f051472447738fe61dca395c7d90f8d1b0e361872a9ca7196433a47538fc61d4a728c5610395393e3e387d90ea91e263f987889c7f38fc3c446bf8d7e1dda385c7e90e151e463d587908d7b1af43c64e4d8f221eac39a4e41828a3902725c4c91c930d640ae40a589920292720c4cb1c81391e32d868a9c8b15b4721c7530fc61eea720c36702b938fe3f987209c7b1fc43f24e3b866a095271cc0a302b938de0c881930679387e3298e1e9c430db471046df8fd21b7a368ce2b07351b0636086d082df02fc0b747238fd21c8a71ac3b1076612ba719c46708e538c623384849c5f01cc1eb4e2d840a0d7419e4e2b8fce1d2a714c949141e389e1af8e258206056a711c23f063a0b22710c26b0591387e26286689c3b051c08f816c9c3714dc1e347fd8dea03263f086fa818f031c00a80c88f5f1ff41cd874d8d861d3238fc6c30e3d1ace35987af09f1386670986849c2f1f343fc4e15847e384e3fc871b8f9a1c6a38ac7f30e29384607280249c1f051c0b74e0d833e07fa3f3c7e90fcd1b9e3f986e69c171fec377c7ab0ddd1fc63f987f09c130ca416e4e07891a112a702c7f10fe61d22052c145014a0d8c0ae46e58d821b920adc14502b5) (q (ReplayFast.packedGroup 6 0x1622338c6590ce519be32c867088d71964337427b832609ea1d9c3b308d5069e0c681a682d7051c0b54171828e05c20b4c14702d119de32c86768ebf0d4c70f43c5875a0f121e0c3ad07811d760368f04815f196c0574757875a397a3a2c4230789054e01285090391000e001813102a51b6e08c8024836f15140c383c9036d08a6033818f03da091c0e441538452000c0a980671ae6017c72a8d948453000c0a980671caa08a20a9c6db02a51c0e24d83250e061e7236dc1390005054e6b98d7b1b0e0af40a981d90a8a1b6c7678ec28e73156472b47038f561d1236dc00302a6147428f8d9f1daa364a1dfc7470e0503960ec80e4845308a409a8002877b00cc04c83bc85a30e9c01b846d077e092e12587568453000c09c8d871ada054c6ca800304520f7c6c98ed51b3e04c46b982d11af61b5e0ec8ea085a3000c020806705a201f2114c00304523c321eac1d91d1a0f26740856c85a307b400142299b0e35b46ca800301c20f546d082291af6019c16883c88453054c0ec8228879336542af83c887ab0e9c75d43c9831e3662168cd95000635b46c381cf045207b46bd422982a63b8c7508c2b1b41045e35a875c8007054c6668003039e078c6c3811700ae1f8c6ca4117999a054c00181cf03b635ec08b818f00ea158477f81c8822f054c6668d950006076c6bd818f03c6361c0e782d1022e35ca0e5c18f039607241668242822f33340a9800303c6361c1e4811702a6333400181db1e2235ea08bcccd01c2054c6ca83e7074e000c0ed8d7b031e078c6c381cf04523684766847f0ebe1f2c36d8117056e1b5a114c18f0e71000e0a98ccd00060fb46c983d51c36367c28e822887ab054c666800307ce36541f68d93075a0f5237dc7a50d931fa43bf45f98a8a3b020e6c5f9095e03ac2354167848e3a72001c003199a059c0e680550fc607ac6bd41cd839a35cc099816687b30e941df41cd82ce054c3648d7b0a8a07346d08ed10e061d1c3e1856d0a3a1bea0e6c1cd000615741ec46c9839a000c2b083d8839b059c0a986c90f421c040e68d7b1da219046d041cd9dae000a0b3c003075e333458581531b0e07346d085410006059c2b08c28839b33343b0805500a601446bd8d731aa2091c0e64761800615740b3c16707b3000c1d78ccd02a601ec6908d9b07b1059e00183af199a2c2c00183af0d921e84380816700e60f6c6d08e8d14c51d6e0c381b682cf1b243d0870100060ebc0a98d7301ca35ec03a8e4a81cb061c2a28760800736540b38d7b01ca365400181530d961d1c3e187d30df7191c6cf41679b2a000c0b38d73031e07ac168c2d100e21b5e6d181c482cf059c6d08d950006333402b83a71d9a1d6c3f086c500f600ac1e4c1371ad9059e6ca8641000503960c38ccd00ae054c2a1807b004e00bc6908d9307921ee43f086fb1d3e36740da8d5104663a72001c6d71b0e059c6bd80031ae6333402b80e500f6367469046d782a6150c3ee4003999a015c74182bd1e1e000c69086ff0f961b6c6ce811502c202dc7484167999a059c3eb8d7282cf059c36b8da108fe29fa36bc18f02ce333402b855f0dae1d1c365807b1a4236746cccda30391059e0a9856503fe33340b387d780e21b5c3a386cb01cb015c07246d782a6150c3eb41cd80e2063c16c8e9682cf054c2b281ff199a015c1d38d731b3201ec0138003005e34846c981cd1b423b340b383c8839b33340c780570abe1b5c6ce81cd1b47091c1248eea9b3b054c6cdcedd04511b5e15b81bb07921ee43f086d7022a058405b80c71aa10f261d681530a863ab476d85190792366a6cccccd1ae6054c02b83a70d961d1c3b187c31d9a3684756851d185718ec6cf4c299d8235ea072c0e500f52c2e027805514c7392c6bd47e380aa1f8c0c78d7a8f1b126c3c687df0f311f8e02a80531af635cc1688e508fbb1b2c3a387d78f8615ba3e9c51d1d591ce62af8ef287af00ac03d415382a619346cc42f38e0613e43a387b683df0ebc717415382a636642a983af03de01a41eb41ef83de35ec6c381531b3233343e980731ae60af43eb8da103ae015474686fb0fc21ce417986491ded1f5e31f8d988fa7054c72e8d9883df36640a98553075e01d41eb415383de1f4c6668d9500c635440a98d988fa707bc005801b1b2a1f746cc83e11d7e364a3e2c28b04891a2e3f187c483df366432681ee82a717640a941ef9b0e36546cc863f0c9219140f78ccd026a35b43458d930c8a367c1458d950c7e36842a48eed1af60afc31f8da10c8a367c2f986110fa61f843eb8f0b1e111a2e2968e7a8c231494236861083df367c6d08d870fba366402b83e11b262c2c6b682b1051609140f78d7a848b075c15f8e6b1d1907be6d18da10fba36646158db91cc607bc6ce82450cf61a2c03c8a62961714b4774473d8fe61cf419247dd8fba2c2c0348ccd00de30a2585cd990fba19345854ed986ba0aca585cd951db201945858d729db336546668ed91b0e0e9c0278d730c7e19146d08d9f0a9211fc1608ecd0be60a8275dc47f05823aea741c1d700f63a0c7874f1180da30a2787c2bd1dcd1f766cc8e5d0fba33346cc864d1b2a2c2c786c1311ae53c060c78e509617361c31f8645026a36846cf82b11ada11fc1458b0a878f0eb41e34ee58fc21b5a3eecee51b311d8615e81b6879310ac1e442a18ec2) (ReplayFast.packedGroup 6 0x37ec114c03101ba344a10ec4391c01016670080311a26016410e8dff059a351c0228da903a608a46e242cd8062035c689421d801600340188d1303b607846e28da9008a351c10e8df3088635a412380c4843b00c468982cd09f9016670080591a8e00c4689821d1be60b3c27ec0cb1ad10b3e0188d13059a37fc2f680d91bf50b3603781cf0062344c0ed8dc5048e08b62b081c8843b073c0188d13194a328421c8dfb088635a42f68dff03b6078c0f08dc51bae36a40368247038a072416682cf09f606b40d5829f043a0cf202cc0311a2601646d481d31b8a07841168dfe848710f46fd422d8062344c114c75d01a235a202cc1cf0062344c1168dd700b237140ed8228845b073c0188d1303c608a66ff822501c901660e78ca5194201620e5c4431ad1016602c822503563acc27d84fd052e072c1218015038e0644167833c80b30a7c02c41fb9c8a39ca0f6c47303371e043ca41998a7206b208ac4fb1cad039629781aa80b308b40d340358a7606b2018c0351b8a1f8c70080311ad2016407240fb8a7606aa040c03b00f9016601a8dc500ce3952020c225035500f601f81a6806b00d40d880311ad204e46eb81311aee0b840b182bd143e05a41c780b915a900d601e8da9006a379c29481391bae074409a8d71006e0a1c0cd86f51dca00c46b48059026235dc0b182bd022900f609a8d71006a379c01b83a50272375c0188d6900b2061c01f81f300fa04c40348d771be6038415e816307be04546ff86d90a5e1ad40d58081044a351a01ac03d1bf600c46b480351b521d5c21180cd1a8d00d609a8d71007a37ec09c8dd71daa380c02080350a4e07447348dff0a5a03ec3a28d4681cb110c6f9403d806203546b4403180c600c40e7807d007e36a40728dff0eba37140e8803c81cb077c01ec1391bad00c6031803d03fa37fc0188de71c5e00c46f3803d03e636a40fe8dff1c36351c0f681988063010401e81f31b5207f46ff8e1b1a8e00c429081fb1bae07b46e282291ae23b4c0948e031aee0a2402e819b0ffa0392114c03d03f6375c0fe8dff03e636a429082290ec21bdc3dd8568807b018c01e8de7008201f201ece5b004e00fc01e803b1b5235c46a3852901f704e40988dd71aee0a1c0a780e101f6066a114c53d0a8a08a46e243bd857a33320ccc0310a4237142a287d10f761d4c37b83bd0331386e70d8dfb1c3e397c0f681fb03e637146d485451cda379c1f48e209cdb375c734c131026a3b546bb8d710dae380a72fc03b1cb7018c03e4e1f810a00ec0e78e1f1b52089475980ab014e3946081835f1c7313240ad4e1b810a00ec70d81cf1c3e36a41128eb30156029c081835f084e056a70fc06303aa387a70dc08500c6386c700853f007601f40f98da91c72379c725c423078538e60318e211c5f0f7c70b8df29c4300e4290856b0f761d4c37b8e730332100c1088ec49c3f059c6e24e1b849a031221bc54503b606d2218c431094210da6dcc54d00c2032478181b484a7094c2ad8e588f97094c3e547d78fae1f3a6cec7bb0ea6115c737411581c204526c9c51f1b25160e30985168447088c2c18d9c9b471c3c3664da184e20aaa6cfc55f0391367604381909b37101c7374d99871a0cf26cac51b0acd364e12587ce9b0f01740724d7b8f76159a6b9c383074535b63a987bb09e135461c98d2189ca383a666c51f036d30ae28e856c8f9f00cc3e74c298a4a0f62585c38f02d129fe1ac815a94c70e140b447f384ee03b23f4c4c902b11f8e0f680670f9915c618182e089e315c4278856e8fc31ee42b347df80d2385a3eec4e502e11f6e1ff808e8faf390c3e847d38fa2147c01b87bb0ea60f623e8c51f0ad51f3e2048e6e8f9b09243e5c55b03911f1628f8eac83d705cc4db41cd9c6a07320e5c1eb03951ede2a28ebc8f6b0f9c76543bd874a0ef21eac54507a9091602a82448f670d4475847ab831e396a3a2c3ad0e891ea602a87c48bef0eb42fb47a1874e3b3237cc0611e1d06160c286f88837194c20d479f899238e2336c6530cd9066e0c2819a82a304f40a8474f85d238820b2c13f02c906e60c381b887a30e9c1e841b5830e06d20b7c38f02dd1a1e32a86868d07195434146818caa1a02334c6530cd119ae329866a8d0b195434240e38e9e038a39bc74f0e6d1bc63a786f08e7f1eac39f47858f561ea23bcc7ab0f091dbe3d587788e8f1eac3b746f38e8e1bca365c7470d9500263d0800881071f34041476d8f9a1db22fac7df0be91d963ef87648e4b1f7c39247078fbe1c1a3cdc7e90f351b4e3f486d28d731fa435c47698fd21da23a0c7f30e811cb63f9872c8f3b1f2c3ed45f58fa217d23cdc7cf0be913e63db84f88f331ed427c47978f6613e224dc79f09351e563cc849a8e871e6c24d47418f2a126a39fc79d09351b4e3cb849a864b1d0419246cd8e860c9235cc73f0649038e36980e281071b3404140098d7200223e1c0611dcd0ad61d782b48eff063475446758cb219d23b0c1df1cd91ade1d686b68dab196c734468f80e6385a300c0710da903b60a480ec841f197430041918322083a344c65b0d111a3632d868c8ce7196c34741c9831e07220e3c18f038d10061d8840082af05140ab4159828a05620afc14502bd06be0c681ae835b06340d641a9831a06a20d5c18d035507160c781c487870eb41e145898cbe))) (q (ReplayFast.packedGroup 6 0x344270fcde319f20fbc6f24ca186ce19c224bc4c119423ab20f5c1eb092e05d470f4ea989963aa2779c4cb1de53c6608182b09e2f0d0c7874f1589960d9c35586709e27132c1b386ab1ca53c4629c81ae9def132c77b4ebd86be3af220dc4b50fde106a787c20104313c362d5842c9e17119c3a04f0983760b82782c5cd1e070e443394eff8fee1a0a77bc1031de70d9c0ad4e21817638562e0823e96d31cb43904aeb8b82385434341eb9c42125c0f5835915d605dc55c4aeb84ca2bac0488ef302ad2bae1328ef702b6132c264817715022dbc5b4825f0d620d442c98aeb0f960dec10080b5165208640d987090e2a08e277bc2651de7040408181a702ee0c3c5408b0d04be1ac41a4819715d61f2c1008b2904d606cc613c2eb02c7309c0b14eed8abe071a775c09102ad1ece10087b29dd318341494ee7861e3b9635683a29dc71c543844ebb861e3aea76ec35b1ca53576271837f0c4e357276dc355146d3b3e03681c49d073a0c3f54ecd8e4a0a4275fc3870d460e8a75ec10302ad39b629a81aa9c5308fc38f844a9c1717f41d94d5d82221a1c7058164947f024475f4a3d8e7a1c2410a4a37860e0e8a50fc34904d60bac0cb828f1d3e086a4f7c53503511b360d9816386ee04fc19286cd0e621c6c0b149db8e620c924a4c1b30471125e6ae82e7092e28f47368a2912921a4c4ed83a3070e28fc34a8a3a93b739b451483591d79252651d8d5d1c4227bc24b8a3d1cda28a412f82651402276c0be820112921ecc1ac8a37099238a41758a1f1d971ac43e54d5d9cda28a43588e6d1452125c51e8a3b061e097c1328a0113b605f44a4835907461f2c1c38a1f147e06cc34a8db7038a019c0368cf101a23572764c31d05213b0e1ac8ebf81de055a75dc3590745283e38886e502a1125e71089ef092e0d3c4a48349141e132c7368a291d630d6c3578da8892f39b451486ad092d3a3629c85350ced125e24b8e6d14520d6c51cc5ab0ce9125e51b8a3b092e132c75d44979c4227bc7368a2906b61ab425a8a391d7e28fc32a87cb143e0de418783a3070628041008eb11ca619c42c586030c323a3450787090e1a09ac39e8781027a125c4a4815b01de11ca760c2930e421ca439e8779092e11ca75fce6d14520d6c1c386a3061e0e8a75eca3b1d7705f44a44eb18122026c72089489d1b0e8c1c18e8d04313ab62c984c10cd93aa61b38e529d43130420d4e9f8e4a1c3274bc6a50b9a1aea748c3f5082d3a361008a009d071e042394e8183823a8a2d0c5a90b42145a73dc3730d0539b60c08a3a9cd30bbc73a4e219c4239a451d4d6b817217046b54e69830238841318a289cbf0d34306866886af0d5c356822a9cab1ad41704e4d895210ca725c533078d06f60de82da9c8b0d1c36886689c4305d47104e2f9c9a0b22710c2631c3d10461fa84109c3f05dc5a24e1b8e621baa708c55b038d058e1628163047137ce2708df283d705dc0f5422b9c82132c1158e529c07040c15742c783660b1a700c3f5089537fe38d87329bf716b472947ef8fde1e142774df38176059211dc26b03661b3438d823a8ef715741e9447d8176138432a85c108961dd43bd86bf0da61bc43fc816508fa1a1a6f3c5c10d09375e3428777089537163c487669b5318643384d778e7e1fea6bac78108dd35c626f83cb0c4e119c2404d698c4e1a0a6a3c26b0e79344e1a484bb0136333607b8150998b15540e3471f8e3e1dea661c7910ff532963a387ee994714e40d44ca18fda1db420b4c9f8092069a614c37f02ca1a0c085861f05bd2b5629781a88ffb06a40d384fb001607223e5c38105f60e8a3dac7b50f96018402f8cc28f971ed466c805d19891ed6029805500ae35d23b1c52f007e06aa0aac043021205140aa84ae8ec301ac708475d8a9a06d239cc4670e051bde073827a84a701b412942298d721c5c11f40018452000236cc06f0e711b1e2368c288d8b00bc3da46b580da1f2a2fdc2e30f82161e2a2856c8adf1cf43848218888301140d540019bf6177c00040318a7600c2167c00b03590b362fd827a8487012429c82a9035908763c584808397011c1e141858b0e064202cc02f00f500c602683c6800300041668d4680030b3c6ff80311a2600041f783ed1bf6379c0238e4a8003000402c80311a2606146b4805100f606146b48e01059e37fc29f805905c61f043e8856b1bce146436c8242830b00040c28df3059e37fc02c80311a260214037821d00f61b1406481ca843b00c468980551caa37120e5c06f0062344c0628e57046615840e5402d846e10da000c1851be600c4689802f1bce00b46d4853b0db237ec00082cf1bfe380421e8d69010a01bc0628233043a1ee40648437048e371210ece01059e37fc29f80590add06160188d1300ae38041678dff0a7e01640c28027008e379c28f8ec90ad5072e21b8dc4830b38040e580311a2608746fd875d1c0200c46898057059e37fc29f8761088210fc1e8821d1bf6024402c8c9f194601ec36387530dee1ad46f384231d3208440c28da90a760f1235ac51f0d691d8610e8dfb0062344c02b80590ec61b2c03d80311a261d76016802f1b52379c3a2c53b0db11bd60258ed28db3011c3a246b587b239cc25d84670a5b105c294c76d0e85149e15181ac87fb0ff42c4452184e20b7a167c5ed059d13f60358e9c859f) (q (ReplayFast.packedGroup 6 0x405e1be80b90b82137c22b901587ea38a2757c35104323abc33641bd871606f27b8c2711ee1404e0778ef2a007400c3845011855a14d47c84aeb89be2baa807c0990b26085a806c22b065e3b6a805c2011fe5402610c856f0e2212643a38416a00f1a5c32b500583620b72801c7151c29400604a84958402084a242c44b092a12127ffc3871ffb1aa476d4ffb8b6e3e9a7fcc2011c2b0df405c8e149fef0e147074ff58d26195a7f9c3510f423abc7b44fd99fb20b7a66ec37b06fa294266bccd7198e077c66e4ff18b92391a7f7c12702753fb636484729fd7157c3274dd789be375a3dec72b0f793a060908e808a6319647ae80af09ca155c2984fe9870a0e8a047c4a9013a023a7f3c4a31e853f961ef8cfa9fc709c416d4cbf997232fa7f0c16d00d6383a7efc35d020e02840ab4fdd8fca1fc46b44fdb9d3a05a27e5cfcb19c53f662af806d039132ee1d984ae85370a6c19e4cb99976198c65c4fd586fa3f527ebcdb719c607746c14fd58b82137c3f08e130d0d3f4e138863305b93f461c383a29f9f38447768e46837b04940de4fcd8c663d727e4c7150fc317047e446258e921fc46f346238c46189435987e09f9733540ea8d109f9302e41204fc784720c7416247ab89ca0e4c3d54fb79f6e2cea7bfc6a51efd388e27280af1eba05b470785b70c3e042c0588e229f571c4422f8faa9f8b0d8430c8ead0b4a3e422cdc3610b331aac51c44f38b3613cc2cc4fc3865e3e8a71ac6ab1c693f067b08a4e9c6b16b475641a18c36068415847dd815e17143ee45319c6a14c27dfc19505593ef62d786769f770f2c5b74fb983763d627dbca8f03662be27dac5b70c3e3dd26f3c4df1bcd3e761c984e51f393ece22f83b708293ec62e680ae9c4b0bb4460414986ba0e3c75e8e25013a028424e84a302de05240124faf82160b7a726c49d1c993eb619782aa8413197c104833c834b0d740d2861b05593eae1db874708291b6e08e86da9e33089478c4fa983663552690c393016234827d3c6a50d7538b622d83cb088d05260a482731c590b2e11c831d05953e5605f8f94994b3a846528f729f4b02c42144f9d9f463af27bfc0af072613947ce8f7e9d373a6c0058e989f47383c0428f7a9eff17242e2835d072613940a38e0f1ef63dfc04285a986ba16a40d282309f4301c40e44f9f89ca38727cece0f1c9f022c7bd45979c9e165a7cdc5e708653dce26085931ee53e662338f5a8fa711b43e94f9786de0dc450243ff87fe3dea3d5c7ab00da34827cac0bd00493e4e13a820e8c2318443634f91855a0abc02481aa9f1f222c44785169ccf09d430a8e669f1b186c3274f8b84020d44260859301323da438887471d213e160ad8f8502b93e261b8836d14453e1e02280e49f030dbc7c04f85808602aa7c1c15d02b6010c74c4f8186da2b627bfc65b09ca0e4c7078f7b1c6e008404585171efb09d419e4f7b82da383c03580c49ef3011c1e24f7780ce071214bc29706793dd627283930d2117462e885169ee70264748c4571d213da62c98f689ee30e2c19e4041808a01027b7c5171ed63db60e182dc9ed718bc31a85169ed3026410c4f578e8e1c427a1c35f02b5171e2e385cb0a2d1ede2a28f4280bb01743db421b8a6e086a79ac4d11c613ca629f8d949dcf147479a4ebf86b63b9a701c4551e51195e26f8f1c862b131c18a422b86be380a0a0c365045500b602a802c81c7050407145f58cae17d23cdc6570f35020e0a180829ad30de46b44ead86c23d5a0b3c06d02cd1d76030875c8b4f14e42d34e5f897a397a650c35b1d7d1b1e01b86c68f430d44756479f80be1e8214ec1450f3d05be0a3816e81cf0a7407340fb809a03ea3b1c4cb194107e60fc87628eff01343bf4ec99d92084a7b3c15d1e5602aa7b2c1bb1d4535a626d8d688b3f18bc31a859e84370f04264821a8dab1aa436a4f638c660b7a7b0c5cd1ebf1a940574e5589ca0e4c3488303023e39542144f5d89ca0e4c3464f5b87ea12ec24d4f59823e0e2c16d4f578c3219ba7aac35b070a3b9a7a9ce0f03d516ce2d986749ea30e442e68e4688f711ec3694efd8c623bf23eec39309ca02bc34685c91df910a61c987dc883b107421484ae8b8715ec2e14f2189b2119c790848281cf039c166443780aa10da7a7c1f1055d0f261e481b4836f0af40db4e8b80363a2a7a6c51f1ce510862108756845f01141174f4b809239b23eac04d1cd918463ea8610845f14d411781aa9e9305140a38dde9e8f208c0b9884e9cdb089c7364f45849a031a7a1c51b03b615aa7a0c1d5000508b603a822c9e7f1cf43d14f3d87be1f1279dc69f0ce11f5e2a183e30fad3ce6309820e855301241544f3780ae0f4279ac5410ad93cce299842107892db633d8b6c9e6314142da4f2f881e0fb47394ddf8302377a2d3c2a50351167e2cf85a70a2d3cb635583670996328472986131e4d3cae72080431de50aa61548f109e5312d47484f278b4a167428b4f1d840202e478e4f2589a213545b04e939c82132c1b3815b00860f1474985a50ced3c8e1c5811f02d13c862238f1f8d7e1e3a78ec37d0b823862468c36702b6390402180fd11a223545a5809f00490f1e1c5812502d10c562d58434843714dc37a83c70146057a10bc21b062a085a6efc17d02ee251a409c17d1025340e6ef8d0307c237a278dc3eb07d2) (ReplayFast.packedGroup 6 0x38967eb81d703a23352431c8771c4a237a430c86310ce0ba443050cf83ea3a227c3c22501f53a261128f8689131e342444d6f8a9a3a22146c28d1add433671e8e7aa1970f6c76b82da9b17074466d4d7f832e35fa6c4ccdb03a233a26bfccd50cc6334a040cd89010133466bf8cd119da074466f4d7f9b1607740eb8d7e9b17362c0e98db0a1933fa40f542ad855a3b6a863c35b0cdd43161c784e51aa205b408c8f94a18716ac350846aa1830d6c3578a38a17f0e4472350bd8d5616ca84bc6ab08d5168e2d183fc9d07397c3068e82859f071c0e284fb059d40360d381a9001613ec77d4fd385f23f4a7f3c305201916c61b285b09d930ddc84b4de786b23fa2614c37d1bcd138e2718c2884770dd411d4dcd86923b22468c4cb11a111f61bf847c852f05141518fe7052d359e1bc8ad29a130d443344cbd943a35a451a4153831e054a26bc4d509ae134452640dd81ba035465e40d19a1203446b34d89802a002c0534ce78ac2145a215c42b1b11339667283df19cd37266e483e11b9942ee0e2807102d542e62c98d40855b0cbc19382aca16f007400780aa8cef132c33b49b588c2118c4da4f71828e3dc285ac1e119b542ce25a84b31695246625b84b3123142c629a85b4a047408c74c43c18eae0f0435b8537056142be2658e41010a3d9a295c52b0a5e0ab2856c107078542ae4d9809716a542a625c84b5096626e247ec4b5096623f2853c17d02ee24f2083c35f020e011c0ab50a5899210b2851c097127d3cc627d8f309ef306040be89a69b5f06040be89589b3312dc25c84b3138914ce29983c09b1314cc7bc4d7d80d200fc03e494b813202544a5429f807e396a14bc29f052d335e32d82711b31333e0be89989993333c6be8cc903aa078466b4d7d999e078c0ec8cd6999333240ed8d78999f333c6be81d103ba335a6becdaf03a633aa667cd891afa075c66750a184e603fc076509f80d601b47f1509d830205dc4ec42c786ea0b1a5bbc4b7096a12cc5bb509b89a2120224bc59306a2125a84cc2012011005e00b800b0211425e26e811102c90dc61b9837114a1425607d89ef1d6610c2849ce3d0cd54246135905e838305d450b412182420704170508f94ea05d44f0505b9d66327c0ab4fd186b23f42060d05b0182145a846c517002606ba6afc3cb1abd40c6074833c8a63214c0ba88e2861740c45358a6105d229d20d0c30b03410b5e1c981450cb60d9c71b853085ab0284080815681d30b5c074421f9eba0d647f4839309ca05b416a8d51015e051432d80e9067a061410f812b02ad422e411817b11bd3a2e413817b11c515fe006857e825f04bc0b640c3801a002c06140c19d160084060508984f60cf22d8c5b10c2e19ba843c99302f62c12074c0e90bfd414e4e7817b16c517fe2ff827a891f09ac1a5813d04020dd411f82290e2e1c6424786df0e161cc40a88213050e0b2211cc63304720b7c08581649ddf137c05c90529d2b0de43138eef1d2a0b1a666c34b1999419e77980fd20ce3c8a842c19714e9333625f8ccca10707147bb80710275420609e813f12a13a7e74f82168c4b18941cd42779e4609dc0dd4fad833a3eb2835c4c9020241aa715ce2b02f605d44a84e2b935e05cc51847af8f5e35a213bc19304ed0a761a382e91cbe38ac73a4277865209dc14e8f94847b37fc11e507f9c2608f283eca0502e6261283dc03b027541e60528b10a0ef0de47774fc986fa3f2283acca313de19ba839cf5920e3091c791506f86820a4a836c32902b941ae0518158a0d30d041a18a9ca00b09dc80250679e563e5273bc55d1ced419623383b708dd0ffe25483fea0c7290c4fb90618402405a82fc20106921ae2829c5c120a541761a6866ca00b0c047b244e789ce12ba142c70b0d720a1410a42398dd21bb435c871b04d2401411c45b386ca16ca17fc365067906ee0dd82ff1eb1416e00f80190181416600e80170189124e11f8e290e2e124c35c4d4786ea351a82bc26b0521415630e864e9ddf136c777505387ea115c225505184ee0b7a827c5ab08d541361b6837316793b3676683248b5f131c2d7504b838609522d7c5af2093185c2354583898e19d433885a30b5e160a823c5530a2d411619482dea087119c23842838506084a820c6a70d1940fe38b8e1484a30ba459e418584a2061213fc31d04fe084a7ecc6a91f6139563198e5486333c8c08f8fd91eb1090629781ac847b090418c823ca003065c800503d81ee3ba281dc5d9015d40e608c827aa06f07846ea4035809a00d281ac6e10e4a0a3a819c063018940c68188aff05de2c8a818c2eb05da2c12817c045033136a61b08da8a05b011402182aa9e9f1a847d845d186c20c1c77242b39e9e0aca2e7c5cf0ba13ee61848fb8a057005400580aaa053097453a50279ede00fc15550258206110475e4ce383b2338a3edc20b013e1f6a7f5c5731fd524de4718697126d386e70d82c49edf0aac80d81aa9ddf189c3434ea384e2186c30a8f6e849f197c7774125849e3a8a091c125024600927dcc2711f713df632e8f7ca047010c02282b09e770d8430c8f3aa0430e4c7d1457f801603120c2c08b030914c626581451d5214c42bf80ae9987330c240501f8472042c0d882daa03b240448280249c0b38146b44441a03611041554fbf8c063efa80dc2ab0a720aba80cc20116fa)))) (q (q (ReplayFast.packedGroup 6 0x19640968c070f5206d464a819f034618720dac7a9048a325413e8f1080f701ec1548c6080f718ec0f983b5051606d432f84ad0946196403d8c91044e16d412e85e9190610bc06984fd17e50a2e1ed90d680f7325429281b5065a0cdc03d82b30b1632541da84ad094606bc0248045180e2f5c21a828b08da103c587407b805e01540e7822517ae103c73987590d9601ea0dac05503e6073c32e865b09f614ec63083db18e6435c2a681b50eb60adc31b41b5805e3b1c380419d805207cc2bc8bac8057197c32e83af208d00a60fa802703e600c40148ba3174e00ac3478ba881c7100c035c045044a3a62015c1f3039e3cf428f83df00c20f545db83a50a8a061c5c8810b0ca2196c3dd87b90f821d4c0648e71036a1d6c1e88233056e0ae426c850d1762110c21f85bd17361ec40358e9d1b7211a45cc807f006600241ec8e7309763d6c3ca80e30d8e17d2014c03103ea009c0e7802900560f9c02b8c350bf231ac27880570a86196c3dc80c9036a1d6c11982b70a1a31942218beb00d63a7406b8bd0805300c401380290d1e316a014c1cf004e07d4014819d07da147c1eb82e30f82161c21043d7839e009c0fa8029033a0f5c210cc3707b6310a0cec3ed0a3e15042b687bb0f721d4c0648ef518821b1c0968bfe80530fb428f802f039e197c32e86590a7210842a0856d0f761ee43e0875301920b8c7398ef5080618740cf819d0b6a30f4014807b1792014474c8be6884314e41f6851f0cbe12b432e833b0956128c0c68519075e145c73b853d0ada1f0417184208a3318ec63e442198860f5e02a8058855318ec1968337025a0aa2159c12d055d0aa615982610efd07d601381f50d1e31220fac1f5188e4364154857518990aa60fa8c4721b214f40f98ba51862015401381cf07ce0aa462584f10f7203240da843b04662fa40358e9d01b22f3a154c3e705521edc2f48c4e855301543dc80c9036a08cc2ef8c5108862fa40358e9d01ae2f3a0facc3103e62e940e781f5189215341f085790a3231320fac68f004f07cc0e781f5004e2e946188c4d0a8a0aa462a83d70842311c28cc7d100aa1f041718058884307cc5d2865f095a0cec25584a3031a0eb429d90d91cee155c6248c510872035c6258745179d0f5e1f683e7188e31242ae90d8855307cc0138ba51862015460781f5189a073c768870101920b8c3dc826105520fb40188c4685533b9c62982a907ae3002014c0290a363cba178c40f1ce5009e0fa81f3039e009c37c82f11876015477a870105c61084630802f00f6435c122827d09ea09840d784fb07a513d60058e16884307d461d826117261dfa178c0270a32150437c81cf04c20bc4278856907de0fb427a851b08420afc77a86ff0f3a18a433d803118ba17bc6364421987230d42108c3c85e31ee43df87c101921cec1718ef5181a014c16082f100b209f43bf8c348a33009c2a086f90c3e07d40e782610a32303461f80530bbe17742eb8c39187a0fbc28d856b0c9e1f0415482e307ae2ffa28cc54100aa3bd42fc80c907da0f9c3dc85690a321e345c9c27d04891e3632f865d031a1e343bf908d0ab231923dac05507a91e360188c5a8df307d40f98bad17462e7c0e78ed101921ee42a281f30ad2147c0dbc031174d009e0fa833706660b6c0f981cf0cba196c01381b721b62eda0dbc65d0cb606dc86d8c42836f0154026855d192e30746c3870105c601640188c6a80b30fb402c404d80aa0ebc32f865d0cb6063486c85170a32013437c8637036e307237cc65d0cb61be2026c65d0cb6013437cc637192d013632e865b07da1e32013c1f5066e0ccc16d81f3039e197432d802721b2013431b90de877b0f9c1f68c5a809b1ed45c9804d175a2e8c1de8ba6809b2e4c37c804c9727197432d863718391be65c986f91b0e31ca5c9c65d0cb61c04171807b005e1e3631b8c6a809b30ec61b8c350057147c362402783e61ed40fa81cf0a7a009c61d8ba3186e310c1f38557187e00ac17187c1185618ec620402b87ce035c03d8bc9005e30d421c87451871009e29e81f30f6a07d40e780270aae325c5db8c1d18fa0f9c6c3870101920b8c3dc80d700f630ac5f0802b195a08941548c0a804f07cc3da81f5039e19442b18027057a2e7c5c98c171826306c1f3844317ca43843dd87b90ea639c46b784d9087210fc60a878d1822013406b8bc1010a089421180aa8f1b0f9c28f802f07b239cc23384f39c6212ec3c64027839e14f43ad80c90f721bfc39d86fd0d1607d401384fb03e6073c6398c7705e209f47308ba91cfe0fb46388c5b009a1dfc79983c50c7a18ec1088c750806320463d866309e5009e0e7853d0eb603243dc870105c61bfc39d84fb03ea07cc130802721c62eb479e83e30ad22e9c5d5851b009a3ccc5d750e383e6073c1f382f121ae09f43bf402783e6073c2788bad05e201ec13e8027035d43865cf8c1718360f9c73050df976e31f41f08c6a9c57377c71550dda1ba0f8c1f48c5aa1bb31c41ef8c5ca1b7157431b50d98cbe19740c683ad0a76145a86bcc7318c20f845d650d58a3e147463441e980ce00fc0f4807ca1a71a6473d4d738d620c1c6b950d186b2055a84ec2a31d650f262a283c8a11f05b40f54ffd87263ff2820c387208140be84e908e9faf011411281e7035613ec7d04e6b854a40ba3e1ce6b0f85) (q (ReplayFast.packedGroup 6 0x315462b908f033a04c46188ba503b60b0e75c8a7080f700d4255833305b22ee2039c0570052013c2f68035004e19646268c970c7a32641728bad00e6067461d81d705862a0a02bc04f0bda015c64a863b192d015e02780570a3e01ec86a40578052013c01a865109560ccc1df87bb0f721f043a98e7105c6015c6298b9718d20e641de82d917690ef62a1802f1de2079c79b8e7308ce13641fa84f280af013c01a8027031a14e41de805718d6032432f865d0cb621b454285170abe155c61a8c650b821d7202bc03509560ccc31d805705b22eda1dfc54305690ef6014804f077a18ec62a43bd806a12ac19981e303b20ef416c8ba2877b07a431d8bb68733078c0ec8bb503d23102014c04f0c8e00a43208cac8053191c02785ed006a190464b8c6b0a8643542b387bb0ea600a409b8c0a85e72a0c53e860d14b90b0e33182b98bd23242027c04f026601ca15ac0350acd01ce01a806189560ccc847404f8bda013c030807285530ad453c4241887e1d02039c035004e196c2f785df1932324c33d8a8480c317b42f785df192617b464c8c4d0cf601cc0988bad03ae018461d4073989a187c199865b066e305c16f847f05822ce2030c5ed0bd2326462684ad065a0ccc251865b08862fcc0b38bd7086a057415c404f8482152401a851f00e6013c03085670f761ee43a98e710f921e7c6078131174a00bc0ed85e90bbe3d346188c4f18a2103c2e18bcf04663f5a030c549006a12b419683330946196c03081e30ace1ee473887c90f3e0b945cf8ba3055217a42f785df17722ec42e182331fae10d40ae8b9905730e8c1cc90aa809f0ae40f182e50bde177c0278bb8857317bc62b867b0bbe3142039c549006a1f443dc87c11ce20b8c3cf8073181e04c45d2805780ae0162039c035004e196c54280350a921f443dc8e710f3e147c17282b90cf601cc0678bb880e7152401a87d10f7239c43cf82b90cfa19ec1728451074e009c2f282c300e50b9601a84ab06660b66098908e80e700d43e887bb0a3e009c32886590cb62e445d780730c862ed2161c5490fa21ee473887bb0a3e0e9c79b86210b721ec435888750302219215cc51f05720b0c2ed8c1b0262033c5d842c38bbe32aa15cc035004e0cb419986590d262a0c34b83a314e10ad653a869514ed09062f685ef18da090433d82b38bbe3192120cc61188e0acc01a802704810ace0f181d9174e07a461a42418cb62a12039c57b0be61ec40c4818b10fe21d443d867f00e5018603083d483eb012429341b9989e078c5d740cf83c61b12039c6650cce3cfc277405383ae3bd2027c67b176100d601a80730eae013c02980cf07ca0f8462e40cf97560f745d340538bda014a027c03500e61d5c02780531752316c1f585ed18e101ce018805300ce009c25684a30bd23a2421a4067804e12b4251842f045e10b2029c053006a013c86b8bad18e60f94641874501ae2f5a029c035009e00c41de8ba907be2e9a01ac04f004e00fc0398053048200d4639806700ca304c61b8063056a2fba01ac02700a600d401f8241034e01cc031806500ce089406783df17e603345eb40cf89560ccc19b8c61186a2fac60881390566311a029c07300c6013c0fa80cf0372014c2ec82b907ba2fc42218c8685732fac2218c64837306e43ab4053a1ba014a067c1f5009e033c297853b21ba31ca067c04f00e6018c5f781f518e200fc01381ab044a033c5e941f5809e07d415c82bd8bda31ca15cc07300ca013c6098067186e018c5f78027056b12ac1998337056604e462442b382e20b9c0ec82bd05b602dc4eb41f580e609f4032806703ea0f7c15a82e705860ae4196833705663042161c32d066e30d4159c13505650ae615e81d90f850ad61968337027204d462382b39daa0aba0fac07300c617b42ef8bf30886324a039c03f004e01f2029cc6107ba320a027c027009e35f4029404f809e00ac039803118c106e601384ad09461f547c3843280e7013c1f78073036e076c01881b8836f00c40db81b99dae30d20dbc54500aa15a43dc80c90eb60adc34781f118220b0c6354073809e146c0188c5d0bd2318a029c1b7009f0ebc32f8339095a197419d84ab0666128c32d8337031a0e94029851f07da07d40cf8e770a2e14f42ac8e17009e01cc0378069173e0b9412a8b9b17462edc5d882c3046e061c56b8add037216e431082f2855317a45d74245804e35f20fac05307d20fb429c81991756322c0988135027230546028ed718961b5c61c41998a7214d427d851f074a0ccc19b82b5022a013c039807500d22e7c5d18baf176a2e6c2a285df176215ec11b8199176e190416d81f08333061c2f982c309f20efc0dc4053804e00ac0298d7d175900ae0c6852f0055014e1f583a5004e320c0cc86470c82325464b85250be61a3c60b805303ea3c0461d82c30a96177c122828b80de385a122cbf31876061c19c83330cb6324c12a823703722b7437e85b90f6107d63208333066e3b5c17241998d1e31341998337182e3b5c61d82db057a07c464b84f503ae19640138a6d048a09f453481990c1a32520f8c65d0cb6436a0f3c05300b106d672186c6834700bc6cd419f8cbe19741d78ce6804f079c013419d8cba196c2af82d90c6d01ee31d8c6a804f07c4013402987be1b1a013c02703ea00a40ce8579187601ec1308c970cba) (ReplayFast.packedGroup 6 0x15c2f48c7480af00ac15c85df006a009c19983370bd2326c02b80610002190486581f080c3196c542867b0bde329a02bc5e9004e35f45d780350372076c61e85610c02018201bc1e7183100160338005025e3212002c03718ba00a4638802b1906147c01a8005190e090c7944005806e00a4638802b1906001462582c318ba147c01a824309e100160148c710056320c02b8c8b006e084462e8b95006a009c32881f718723c0403a82b705a6323400287cd190d00162a085f30a3e0e942bd8f291d6a1eec3dc867f0cfa1a2c3a987b11df23c1c2ca8189000a062c3158405081a199c39c83d883ef00a4638803718ba00ac641851f006a07dc121c7bb0ea600cc17841f78a8a159a02bc02918e200ac64183af006a009c32f84ad067612ac251818d0a72067c73b8647191a30e4199833718960b740ec82bf14c900de62e802918e200ac641851f00ce00d4013832d066e063401b8bd5052e321401987530f76015c64585390486169c651819f204e30e43db8baa80af317428f80330ea61eec20783a503ee312c7948c870552015c161c1e303b22eac3f18c38855319645b542978cbe196485841f798ba147c01987530f76190464681b58a82159a01bc02918e200ac6418c5d006a009c0228eb3035609f429c8c8b036a0a8c01b8c04836b019c15440578cc6323c02b863d1919015e77385f30a821ee402b8a5710ba163435940578b1e164c43786b2806f147c36386110ea613dc6bd4029806a009c0148067006e015c0da82c31906150c28f81f7191604bc14b82d917aa3acc15482a305a23012154c027008a06ac759832d066e0aa480d42d98052019c02b81b50586320c0978c850a8600d428f824b00650a5e1088057005206d41618c830a3e00d464282d9190e15ec112829685e308945ea42d9836a00a41618c83006e197c32d82e51872076c0ec8bab0272312a0fbc51f006a009c32f865b0a7204bc0208c8517aa103c01987550e560b641088f07190e0b9461c81db03b207da16cc539004e06ac2d3803f1896078c5d541f7975607dc62542c38052019c097852f036a015c0148035004e197c32e818d190a176464385470af60b0c28b85510aaa323461c82d91d122f5216cc1870a460e9c01987510d6617cc3228c8a858706d40148c850bb2321c2bd80570a4614bc01a8027002603941088041052f2f5420782278b2e00ca0dac1b50bb2015c1138407081200a4033812f17b201ac1614227844e06d401b802900ce197c32d82e505b210ec14b806b1792076c0ec8b9902722f3a14bc02706720ccc5f38bbb03b208945f48eb3052e02b216ccbd7008a089474c843b17e5089e0da8057006e00a403380350cbe196432d843b05b217741728227192232645f98523006609343a88e710ba6155c64b879f182e0bc43238c950cc62daa178cc3b189a075c0988bac844f015c01a822685cb09242ad85d285b300a40fac067025d06d602b802900ce00d4013865f0cb2063421c81b5193608bc29a85b517b610240fa8c93044f150c6c941f58cba23cc2b985a0836b10e402b80350a46101c0da8bb1005e39cc3a987bb03ea14bc013804101b22f6a0facc930a8636520dac439004e10ec14f8bf6819f08940d38e270159015e0148c5d00ae033c2ec8c60825f197c32c81b4819f00a462e8037004e12ac1998439087631945f586b5186a07640ed8c47174e04bc7a2407b8ba6319201bc029006e019c32f865900f606d4631407b805200dc62e8067006a009c32c8a8314f6164c2058a55044a2f4202bc43918c900de0148067006a009c03d8227006e01ec0148035004e19140678c8a806f01ec02b80370052019c01a802703ea14e416c854305ca1f4c64542e59b36390c3e242d999063254203846d150d07d603d8057006e00a40338035004e01040fa8c83044f101c53d41f58a46150c2b587bb0ea6366c0198bd480f700a4033865f0cb201ec64281b58a6a089a03dc0570052019c01a802705b206d403d81f508da29f203dc0ef004e0cb425180910812057c543895d08da03dc64a8a5f061a01ea0dac0570052019c16c80350fae3cf40da81f485b3009c29c864505b21f5c172804117b10b9632f8659044d0b6632f86591922089e11385b483eb009c64e822f17bd033e32c8a830cc619246474057819e015c024802900ce009c0fa8bd5044a069c154c103015907d6067802900ce015c0fa8c85004e00d42078a7a806700cc17841f5804e3d2a067c0570552101c20480cf004e14bc0208bd90baa10e45ed40cf8812101c013803503ea29f41dc83bb05b2033c5eb8d9d1e79033e013822f189e32440678bae85b300d425583330252423a161c43b17e907d60138243006a19640fa82a30a6a0bcc64e42a9805201ce033807280f7314c01388710cbe19741998337031a14bc28b85550aa20b746208cad057e299a02bc02900ce301402b8073804e00d453d4057804e101c2048c09045e2ef2027ceb9055100a60398029009e114401a80270cb2196c02b807b0c7a31540f181d9176e07a4621407b8d262a0c5428a81096e135427787a30fe2434c3588a7080af015c039851d0c0600a402785ed006a009c19683330cb2196c1d182d90c9e0b941618c6d019e01ea172c03509560ccc0f181d9211e06740988ba285b30ccc19683a3006a009c25586590cb6))) (q (ReplayFast.packedGroup 6 0x24540c3813100fa0624462818b04fa03dc17488271de624c430e860d0796373a0c5c013004222cc2988e8b06be3d0c7288ebd093a02ac7d6816c8313004c00d818700fa04c40978189116609c42988e8b1eca0e2c7ed8ebc8313245409780ef0036008407b88270a623c8c70e849d018a056c19481ba830f04bc077813b030e047c2984187922a23d4491812f11c603bc1d783ad118a3a2c779818708b60f2c49881891bb222cc72884648313140428983ad04fa0ba4306861d1b95061e0778ef3122a23d409788e30a020ebc28983b708da241472888b30c3a0ba467783e11b9d05c645988c50a12140400d801304be098c132889d1cb2223c0d78879032e06cc6c0407b860a05cc03d412f81de008c00d8013061e1ac40978265126201f41ad8f550f963fba097c8f50d620c3c28485010036004c12f826304ca223c43c81c900fa06ac03c8cc90c8a178c1568cd11afe22ca071c3951d1503667b080d387263dea067c6b11db503261a686d11cbd01ee7f4885280eb09c417a82ae80e7134c22a841a80d70e1451b4067903223cc04d888480cb177c0574061900a3f4442d4057871a3f4a029c61f09aa434a028ce6509dd01360628d50806f0ec41d68f0c806b0fd422b847c8067242c75088928063099403e402d919e0edc46a402b893a056a014c6b111c5009e1f68fe4800b0d546b94001806200a476b8001005200ac019800508a2019c06980d917e601ac5eb4001800200cc002845100ce00d4013865f0cb6146c01b8c3503b61edc03087b904660324026840b17a2010403584fb17d600b403d404d800a11440394037800a0004019803503461d4c3dd87b7006e078c6188d950a8219046214037806a00cc00080051ada068a000c075000a0004631840917b200cc228806701a601ac5fa4001800a11440338065005200ac002845100ce0144019802f000a39bc3ac87530d961eec03a851f009a00d400085871879000628f804d005200cc01a818d033e14e464e8ee70002067401b404d806600142288067006a078c0978c4f0c8206d40004029800a11440338029009a04bc63a404d8052316c0268c73000a11440198067006a009c32f865b080e068c53d875303b61eec61b82e51e5231da026c0330052316c017800508a2019c01a818d0a5e013463a8523080e39cc3aa872b00a6084478380cf18ed014e0148c5b000a013463a8407006600bc01a85231ce61d44064852f074a009c32f865d031a2b5407280130a2e15442aa805718fa30dc63d8053054a3122067c65f0cba153c4798516809b00a40158c5b0a5e00142288067006a009c32f865d0cb6063411785d517a6178463b8409190223cc28b855116da31f2019c04d005200ac5d481f90422316c297800508a2019c01a8027025e010463a8bd30a46101c01987550e563c1c2ec8c76809b0014014804d1752033c06d8bd2819f00fc002845100ce009c25180ce809b00142288067009a09140978bae80eb001422881f480cb04bc6314051825e3242026c04d00a20014228806701aa036c5fb806b17b5014601a84ab06661b647a9404d800a00d40268bad174e14fc0288b9900ca1f3a028c00508a2019c035843d17350136026805080cb1d4c032405180a200fc01381ab044a00fc01381ab0422146c002803500ea2f442058f290f7a3c1a03ac03f004e06ac108853f0a36001401a84071e0e1a2c032c7bb1b29014601f80050af600d40138c610a46101c02681ab008208441138bd6809b01a408a4005809a001401480510579015e29e854f0aa2155463b8c7d186e15ec2f981870d65014601a84ab06661a3c847404d800a01441598051000a01340148057048a177c5d8404d80a20014026802900af177c63b404d80a2001402b8035004e01342ef802f074a146c32c865b1dae30fc0c3854503b601543db87bb0f721d4c06486411e9a1d6c5418a8519521634311406183b601541e4404d80a2001402b851b0bbe159401a802706660cdc62881e300c207bc76b82db183630fc53282c1009901862b0855d187e1ed46544051800a019402880610a7e015c28d8035004e196432d807501c61d4c0b881e315062a142f781b7005e00cc7a6859314aa08941318be30d2e29c20b8c0570a3600d42558333188e00bc0198f4d179e100c0358f5281c714fc28d80351af501d602b851b006a35ec5d380570a3600d4013875300662e640cc804080cb0144030853f00ae146c01a802700ca1eec3dc87530192191c76b8075174e2ed401986c71732038c5ce40758c8e1d4c02b851b006a009c03a802d186a310401986c717922ffc071c225213901d602b85b70ea6038c323851b006a009c0b88189030e076c03a8436831330d45f3803300de3a745e440e38a3600d419c83330466095421b8c35006600bc5e480e31e9905c628d8c4102e208cc21b417198d22fe4019806f1d3a2f7a03ac2330a7e15ec32087530a3601d42f9886b0f6101d66358bfb006601bc74e8be080cb015c28d82b480a3018429f80570a3600a401a8c5b175201441258035004e00cc5e982251cd63acc63d82a30d8e300a028c02f0a7e146c01a8c4903c61f443dd87c10ea60b8c0198f4d17a6100c0358bef00a20162030c029048a00fc2db8035004e0ce4255833303d2396c03e8c3717de0954032823702e202dc50040578052) (q (ReplayFast.packedGroup 6 0x4e0548023075e006c009802111b604ac26d80290346117470e8f23023e031424e8e27114e2354259815309de187c3d287e7048a397c46582431cb621a447480790d5634020a9c4db0caa119c25984ef0f461fc43c486830d02120418d82408257008c45c88db09b635a43fd87850152008c00d802908ba13bc25b84b50966234447440a98046205c0be802880f71fc461440678b163c4a018c3810061008e131802280671ab4756403185ea1482017c1e303be3352011c2650a12006c0188023039241c477d40238062008c17d8f5906523b2a011c0311eaa0c3c12585090a2618dc1c280230a0200bc3498edb0bda4152017c02900623d5448c802308a2092c017803309dd00de3588de680671e8c3d287f10fce019c019807b1ad2249c0be8e5f103e00dc456407b918e05f472f880f006e2282019c93b03f600cc0be8e511061019e48e890f1ad222f2018c24b0052095403d82b3006e00c434a82a2806300a412a807b0a02144c30e82b30062004c13281ab004605dc41a883f109a065c30685ef1b5500de009802102e100c60bb8838805f1354268892a805b0e1c723402380460eb401b80130042029c218802d003600c40174037805a008c1d883ad09920d6485282a9005f00a423185e303d100b6014802300360ec41d6817d103213241ac842f0d6207ac864815b04be0e140958fda804700a415a83af0036004c1d6802d006e37ac6f0802300fa00ba011c02303fa0eb401680371bc20ebc6f5802f9a0a0f8401740378bc6008e28785010046006c0098021006e16d4132825f031239b4055807d02a6000c0f4886d00ce02a201bc02d075e0eb46f58de11bea0f7c017c8f3110a004c01080ab1d4900b6016858b005e00dc35785f0806f00bc00d801303e6099403e81e8805f162c2f5802f0c8a431a017c0130a0209940d580030036008c010825f02a601f40148061005e0af401b80790c9a362215ec25f0bd6398c68581d31b790ae61be85c10172375a154c13502b507ce47988850b2623da0dbc3e307de33ca016c02d005102a669481d51a7d00be438887d0b26217a016c181005e177c22e81f3036e008400980a9075a233c40b8097005a34ca0dbc1f300c206dc349819183220ae20dbc02f11fa07cc22e81b709aa00bc15484ee805b00b446542b588aa116447941b78bae0184017890b08c20ad434985df0026008415e82b91d523ab441880a9116a06dc48e809701ee346215ec061005e177c15e817d10610af6030890b08c2004c01081891276098c44980ab013242e215ac061030223c4017890b0bbe004c01085dd04c6224c05584610132350a154c6550b6e1e8c3d287f10ee61a14340831b06e6233c46d83f508f611120f9c06103e507ee49d88b51cbe2472017c5df005d00de47b869511f100be0308037005e0ae40f9c50f0a12097c2e9403999f20ad4680402f8bbe1774030845d0bae0eb421884030a1e14041d78de31bfa37bc29185d91bf20aa42a1802f03f6073c17280411e8236f2017c02f0072342c00181f300810ae615c893b0d3623c215cc6990d2a23a215ac3df1a210ace0bb885685530ebc1d68de31bde0f7c6fc42a59e36387a151c17710b5068e0c081a2852f1ab43e5425582fa05dc402424b80c200a2122c3011e11090e12188da844f0e1c11342438796232a0f4c3af075a07a468183df046f0f9c67a42278d4e3aea030c18100c107a61d783ad1bb2009c6f4419186ce08bc0c841e7879611120c8ca3903d103661e583b71bb1018606c81e702ee1aa4287802104c6097c0c8817d070e196c33c80230a262014030814506b20c1417d908883cf03640d1c177108d038e2d58ea881b3008406c407ba182132c1b381e68053038c471807b104e00a40c4c1a31c8100a607188e300f6209c009802104c600a40b8ce5101563af2014c9310052038c471807b104e0d643e589150a02144c459861d0c1a05c2014c0e3005104be1c5811f0a41038e1ca8237072a3a2c49880e31166245425e834703120e54011801b00260084728901d044e19a43f58781025e23d20c4c395031224c411bc0e311663bdc7454189872a089c0c48237120906263018189111e23d42608ea10fd61e04097c12f122a248c1db90428313038c459839503123a2a11bc0e311660e547288e8a83133af40c48f1881c70e540718931025e245425e892308ce3a0c113c531004224dc06cc4e501b1038e0718e410a1e14242808513044e3e3c117c5ad1e25089e0098021042202ac0fcc5ab1e2507be26583671d5228e40f741f786ca16b433741f586ca37ea01bc4c7006d07c678981ef8b5a3d9a0f4c4cb03cf00847b341bb830e372467541b98b1610d20dbc023002604220dac5ad1db901ee0da893104be227403d88b3069604bc1328263218221e44478905200202542618a0e836b098c447809504be227410084c500f622cc1a5812f02a21b8c3878213032e099443c407b8d620d5403d41ad86aa1ac403541a38026008486086af028202aa0cfc36702bd01d61aa8074833b1db420a419986c20aba0c5c271071a3d8a0c3cce507ce0fb46e3412f81de04bc0c3818904fa04e428485010036004c2988e8b1de624c4181864b0c9a190418888f51eba21e40d68efb00f224dc7e54189861a22ca0c3c12f11c603bc28083af0036004c289892311ea) (ReplayFast.packedGroup 6 0xe941d58e4121a22154077869508e21bec277443980d6087a21bc39309ca3e8c8684421815e16dc7ae861f07560e9c1d484d909021e3c35f8d21089d004e76f8e411de6004c6a84023874a0eac1d48022883f042c0588f20881f0eac1d4865509b61d02206c3ab074e0ea426c84451e3e120210ec3ab074e0872011c4bb0826008c238440587560e9c202440b8c2607ca204c3a50756397c3068e7c880f187c240421d860208720cdc19b08e11016180878b09050fbe24087890ef90fa61d383a908ae111a1f0c52908250eb66ba8794873b11d4245847884430884055439b9baa34440eb8dc286cb0d946f283e11be10d961f683e71bb906661388198866f16b43508ea886670dd44a4430187520eac36942f5943a05dc59142f386ce42ba178c58b0d263aa2172c36302b902fe1978e3a805b1a9c0164011802202fa009c01100250aa600882a885470044151425580220952125c011049509160088244848700441214241802209020a4c0110291085e008821683fb00440fe41fb802207ea0f9c01103e507a600881e8839300440e441ab802206aa169c0110bed06260088188804b004401242c387ea0f22152c15702b20c9c0dac49d02d9064e263904e831f0df470c418d8bd640ea091c30d1f89030670f82a51bf20fb4685404d9c4a36dc6c881d319e1007e0e88dc2803337546db81d51b21004609186b10022007c1d640118246007c12f8011107605dc44c40118246007c28a85030a22142c1318011106e05dc7c740118032048c1ac801f04be01343e5884103660b4c0918359028a1454281851104be142c060804d04ca063c0c68d4d17ce004471b839d1aa900660918359003e1454281851104be142c060804d031e06340bb80b50f9600640c98d4c8033048c28a85030a22097c28580c1009a09940cb8011036a0c1c4574011831e004400c81dd03a201f465b41b5831e35540c9c1b311810136132883302ee21da00fc12304c6099412f81b5070a051c288850b0022063400f804d1ef6174c2558e3706aa0d640538193113221dc4458933115e208c2e08197012a348a0c9c17d1052202440382c31059048e0da850b00320b940c982f306ca0604091804d05e2097412c88671102235c72b83ef031a365c1e588c885e323b4288850b0032007c44a85d3018a35aa026c019003e3ec4026412385e2048a168c4b70fde397a0c9c1930602237c1a382e506ca0bd412e8fb112661a5c16842f583260d9444588df0602006400f8899200e0134499419391be0b94180826104b22264179836506c60bd448889330d2e0d9443b88df031e064c460886303660a746db830d06650b9618083e905ca098412c889911be0dbc34982f306ca029448089110982064c4608863053a3914199860302060cda172c3e90d26222c352893305ca195c44c42e587d20c0446f83470d4a24cc349825d05a3237c1b982f306ca0b440c982e511820e6c702891e87d317bc2ee818d0d4a060447682f308ba000c1f4825d04b2219c44083ef85a2065c45143e98032007c44a80c50b8202e46b24301836a23940c0892c85a30d7c08182d11d79048e18088ed0d2a239208bce111dda1a2205fc0bf017a0094091900481c3038408b879e805700ac0b643e38c5e09e416f43d989820fd424d43d786ce19da1eac5c90d75091617c824480d70d54035402787d2009a172c2e510c10afe35082be83170be40c542b3883e0aca1e8c3751c450b2e1ba82ca848b0e24122431386a640f213fc31304fd0f2626c8e2c877f0d447b443bd86fa1f821d8c37d15d5085e352821685ff0d9c3508a3883e3196417f41b5836a07e40da83670996007c0f843af85d209ac83741b5836a0bce8458181102506d600f82f3036a0eb61d68f46836b1abc860835b099606d47c243ad82fa05dc40043998bc617ac75442e585ca228c176889e85e7051c32c82f286cb0d944218181109d0d960bb817511bd0cee34a8d6886731a947ae4193831e064c1818f58866f064c0c68ed88563190431d82b08667060445742f5828e0bd2196c4c721850c0634d869912710bd632d83931c6d067e265819e85e70e141ad8e3685e3354400c801f1ec2031216dc13f09c20b6a172c2eb05de22da171c4bb00690b6e1fa852c85b31d2473a42d3817202dc41d42d18022007c0538e3901550b0e34a8656857f167415f8673093a12a4729832b0b110afe19383311ca612842c442af84e20bdc15742bd8ca612f4369428589b2116c1e5844c81bb08342d140d389ca034a054c0a91cbd00d609f803480f70a1482e405980f61d2202ac671093a12943468e3703f9010e28f805503b617ec02c4013810a010c00940d181ba034215ac46709a2120a150c79f08fe0a82159c58101121002009c0130ec10aa600990c484ef004c13b41238026048a151c0130db5095600985828497004c833424580263a8a121c0130b9d09060098f948293004c0a4421780261f720fec0131df907ee009859e83e7004c2e341e980263daa0e4c0131e5906ae0098f268347004c747419180263a120c4c0130a2d0096009802482e312f4741412b9b3e0b7c0e240a980f61f92030c197042d00a61c5811f05ee1482009c0290302004a011c7810ed5004e01180a900261a4c01480610321004e011824b002623c2010cef301de006e23986031e29))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc7ae85b70c3e041e00384c50ca604f41d583a7075213643a181070d7e042c7d2844e820f001c2628653027a0eac1d383a90911028e00383a5075603dc23b404b86ce012c10d8115033d01d604f80a30049017629b83c5020e1872018c201031d001e003803100ba05040af84d50d2a0c0447f890d096e0e941d4831708aa13bc3d287690d92104c03a8132862f060446c43019ca222ac245890c8097012c37a8e4b07ad057e018800702be0c04349892511b2132c1b38ef31c823bdc76e87cb045e099407780911156162c45f8889143e21ca180c05d028213540188007074a0eac4928ef301de24342598471043b1b240cdc7a502f31174277415f83020506003892082670e941d584bd08e1045621583d680eb0244761405d8062001c02e8075044e236203ac1811241017600389288063001c40e402389a6111a003c3a7000e017440a807510060504011882f1dbe042c09984e520821a9c1ed8c7e80470504003805d102a01d44018023104a195408a831b101a187c7aa811f006220ac405848b1035050600380751006017440a8825028220bc34a8f5510550506003882509da1a4c03a880306023d72099c00700ba2054011882509a21014329882b0d4632840998c1e80eb001c0bb882480cf187c34f8f5c80bb001c0c088248047001c41284b31035001e003805d004605e448183ab074e019c3b9878909b20fa424180b1016e02e408588511616226a033c4cb074a0ea43b3877d00ea057c033841880eb0e941d580ef08e2244a011c00700ba008c77984d100ba0e941d583a701de05e447d84710efa1b243c487a50906042c22e84ef0d2606040bb88cd109205041798a628047001c02e84611de603bc7208091004606040bb847911a50176222805d00ea066c2688423074a0ea40c088cd08c2087409f831709de106c3d288830ed20d8c7758412862f21143498695087623bc180c61f015e16dc206421d89a2194c180821d0f4a187c27781770875066e03a805d088a108c32983a507560ea448188e1033622342c9809908321dc43b68713077e0c8426c874283370d8c0ad849d033624d4149c6a508f9066e34b81151186387423d415f812202640af83631119045626d83ab074e189c6618d6880eb01742228423074a0ea48688091022a240c03a8457082501d648983a507561d9c3b587f10f0211bc301860d044e22c449a8fe700ea1a4c6b488c2822b017486884450846194c08a842303361174149817710910a4e53f849d074e0ea421e8385083e383a0cdc4d121a2024432983a507560e9c1d4846108261d9c3b587690f121d043c087a5056a04fc23784ef0216180c3068693087a3f9c41e411589a202441d283ab074e0ea447d846108261d9c3c48741090604fc085846880bb11142118653074a0eac1d480ef020601741d68091022a13440cd88fb08c2104c3b387690e821e9409f84ef109610e4221419b822a13441ac84230ca60e941d583a708e2066c3be86c9062e0c7c3c487a521360ad4149840909de11844544293874a108c1d584710f0e1b0c34984ed0f96008c45d88a905823ba208ac9131206115c011405d8206017448988b111c2122c3498697126a1084428813f09ba045202ec103052603bc21184d100ba12b40c088d2895b13441d283ab074e11c43be86c90f121e9484d861f08761184277443b8d261a6c34a88451eba23ba149c903119a23ec14988a8875b040c07784450ca60eb448188fb11521344245819b0d261a5409f8909043e21221d6c10301de108c1d283ab075a244c45884710c1a1e043f587a104c622321d6c7c7093a1184256817709a2212c21d83ac895b0e14096816c888b0e941d583a7120e24bc23084d1096a12b4077891708e2008c3be809101321e24448848306c6042c0c0817702ba239c2228854895b24bc25690d109e912b649784b509a211841d283ab074e0ea404884130ece1e24241810b030205dc473843d10a9108e25b84c1120505e60bc89130976240a1d6c22710b10a4e34d848a82f312cc25a88fa822b244c1d688b080bb04fc0bc84ac800f07e414984e10992001c42580a520d6221c0c088d314fe1f1c07e809f05463b7c24d891b0886195c44b40078526134427084f3096e134426483a507560e9c1d48e5120d6060400388a509e220f2003c4b709a20e941d583a709160eb430684ed08de1df43c48483000e322463c8c67084604545ee80d71765001e1d283a71da631640038ed71865001e1d280070c8e191462f805d188913ce42a891709e613d60c088e689e741ac25984c9074a0eac1d383a909e329fc3e380ef013e11c4151845d0efa298c3b980b1088d13860bb8292895b234c1d688a485270a4c49744ab82ea2382149c2931ca222c4245891289370e3c1208168891712f420442938d260a4c26d84dd126a108442842938d26132414988e10d2e24d423ec42108f705d442843ad8ca60e941d583a9097a18341d64293874a0eac1d383591c4e1f2c0ad89131162230c077834d0c1a09ac1ce877d0f0e1e24361848309020b0414944799eaa212a0cdc3a507560ea4259819a88eb0d64765431b89a20eac1d3909b043a1af418d8efe88d310f44254445870a06d2221c9170d2a246a21cc693087110fe1008332822b01a408a8e7883330be40cc443d870a06d453f443b8966) (q (ReplayFast.packedGroup 6 0x30a20cfcab70f662d4a024c1af009201140cf404387da010a211c4230c9d103e2ff840e88d300bc688428d89a63802144c2890519103624e8ee083bf02dc05c8a08803f000c00f8ce903a636b200fc1dd1b15006600c801f03b2077c6c1439b8736103467881db1b6d0746001846903be07446dd44699ba207546d6444f81720ec200fc01f1b4d111e4f2869513c511165048695140d061e0c38dc888872d4434a8b52887b2c2434a8b06887702dc05c89fe8873134c1fa8455088d10de12c897e85431524150442b897212cc4d540658bde0192200c585011a1002206c40d073510a605c8ae88537000414d42379a06009c11b8dd886cb0dcc1be8d6680730d9401c442389f618721d1c09d0745068e1988fe10345108651a86951465103e0d1833c880b134c22a82d087d3170483f8c2881130044265820f0f8e10143b18ef301fa0fa40a28659044e184c1d981ef0112139a202c0110d5a083a016c1fd0b9200b21f4c20f1eaa0042107c011080a2d740ba82cf1492004c5c6820f014a038c0c78ac70d260fa2107c0111dee3bcc07e8367028a3cac7208659041e2bdc1c7808f0496103c055420f96f6004c5c684cb041d0afe35082be841f418418b820f158d101600881771e9206040be8a2f135a004c1b38b61080a28e4052818f0d262ac432b8ae2880b00441b3801316c23bcc07e8ef71c82132c32c8b4d080a2b8c047838f04963e14207c087059b0cf41668f14880b418418b820f15610afe2e682bf1e0a12747a886310c5a10140d59048881316c40fe440583fa42fa1f4c65715ed0a0e141905e8747028401240eb8bfa03ac1d9431f8abe18da180c17702fa253a167c18102f62722047c38f040a0d8c16a802b09360904151808f1c1d00ae08c80fd00550046008827797160b3c13b8011171600dc0bb8a4a84f71ac475d427780220c7c5c5421b83663f520a4c3b708250046008839504be0e8a008c30107d209ec1f48301043610145c6869706e605ec4e48011158e32945bd8e51162e05240648b828293394458b82e905de2cdc13b8a8c80230b540a48b171706032417482ef166e2a340088f22880b3ec4349817b0552272416a906b158e32945bd43e983020c021d2c49b094e03f43f94301874a086e18083e9043609ee0ba8a4884370fa457b8301028e05ec4e4821b0d261a5c5c682171f9a108432d839309ca3b7c6a88fa31ef613fc5bd81191d7a022c13d8f8b067a0d8c563421b82f6272457b821b171a101432b8ac6880b029418b8b7a843705ec4e4814715ee086c56387b308422dea10dc4e51c3a2cdc6a88edf04362e0c14e8b1687d3060418042d586c60b52070c0e11e0d0e965ae817702fa28bc4d6845d074a09645588ca5169a394458183a509a60b445aa43a38ca60c041d18af707d2272409e835302e629241318ac7012a10145c6837d15ee08041c2830f0d6206b47f48b1704ca0ca45468319032e2cdc109826b1b4510161c28f9f09ca3b7c6a88b37021602c435486d51db63d742db8b170c3e123a1f4caf707d229241318ac706a22b1c1008359061e1ac475d87cb065e099459b8a8d204a06cc58b905b04d6065c61343e995ee098c5638385044e3aec7fa8b8c874705f41f4826312e605f40bb894f070a0c3c35881ad07462644132832912be0c640cb8409081e0a4c34a84ed139a13947af81170bbe36b21f4c17704c6089c01b8a0313ea2914526835104021a541f48e491ca2024450a8e5f0fda1c3c1328213032e277a01bc30f006d0ea671e8e5e86032d745718f4902ee05f451789ad080a2ac47c58b4d08420c041d444218992196c10b80d309ca354427f801d011a32ea202cb5d02fa26b40bb8a2f1e9210841b1840488432b8c1308a73014a2d34230831716c20e4c3528f5f1caa3f3c2ef8b21036636f21ebc6a91e09002600483d6813f1324724906b14fe027c07e82a30935107e38b83328833071c28384fb0c3a3faa207c99f13220bac4af4229893208a2206c1e319c510264c1899f0366257a202c69306023d747e6865b072613946a88edf1ef618b408c821b011642221f4ca0314821ecc4fa43db8af2193a070c72b07b5001e00380e087b7001c3cb43d7800e1e62004c00700110f1634b8316875b12f4306905c875708041df43a98cae2d821d3c2410fb50e963498fb106010c7e0c08b5e863709ac16343179dde1ddc61443018d2a1a6c5b042cf82fa272a14cc27106310a4e6db82cf1b2109e676781c500e2298a10fc19705d63642018c5c10061086e7ef8ebd010a0a8a107c69303e9063e77980fd1c823cac24d809f0545057e6a884e50726196c0a386a904c61b546f3821f1f62061414c843682831cb438a836d03663f1a037c55d00dd015634f8054814715cc0d54007800e05f405141338b4a431a037ce5707b601bc214412b84f23ce202ac6591e763ab41b08619093e12742d2859d00aa07f4197820f0d1217240d540a3814623840bd80068147028c4894107870a0bec791811f0f9604ec194825f04ca018c0958f588147001c25f8107126a04f40a088b1026621447aa8921125e103c306877d0145050600381ad02e62142083c14111c20e1c0838ebf125d05061498920822b171415f41078d4a04541c984e50d1a19cc30f85b7020e248208ac85109560454428813382e6001a08ac9210d4e) (ReplayFast.packedGroup 6 0x13fc27d86368ad7289c34a8a248ad300640088ef70601159e35783068acb15cc2ec85e307fa06222b0c17d12a5157e0c0847182ee28aa20bc471082d156e04885468ab339446ef4555883600640bb89fc883700642a882630aa2110420d455182ee15260c089fe88830d54186810304f6434419782650881120e1dc846e883705dc1edc17d1281088681680870441094e2a48482834b38d41ed412f80a235a200cc1810032069409780190302069401b8ace834b06b418681a5013a094a0d2ca9504a6069457484d50aa22b7c2308ef715ce1a5420d4551835a3944129c17d12fd06967bf8550825f05f44bd4019825e0604129801904c615540d2855e8aab098c21e822f0abd094e00c8263025e006412981a5078f06042af41a589ca0e4c32d81a3828e0b541b1802b1c3a40840d18157067a069437b4253803204bc0c082631612157c05283171601006600c812f030215542af855b1aa215fc7cf8d510d2602bc129830f042e15dc13280650ab2069c1e3455b803215540c0812f0abe3d542ad4555806e00640978181153215540098b0701a63e2c580455595322c2421e81f920c22c0200cc12f0aaa15840c0855f1f3e1eac6a8857f0d520c3c10b857704ca15640d380188ac3155409781810026057c5838a990f66034c58045558ac23d541c2812f04f615540be8969132a1ecc4c745558ac20e1418786b11fd20ca4132831904f209ec0978565093a12a41f985590aaa00642f685e3010239322b2c561070a0c3c3588fe90652099418c827b1eaa00440978e0f016205f44b4899712ae262c1008d691c260cca2b0c12f03022c2432b8a988abf05f44c643c789da0742036c06d078d156e0be89970d2a26522acc17d12ad15560268ad5073504be0978f7f025e3ff40978551842e3b7c09681a104cd153e2a7871c825f06040be812e8a9f1e143b78e0709dd04be0d6812e8a970e1476d83051c4e027424e85431fed04be0978693061a152c27e859b1d5a26a44d58e35134e0f044da896d015a0edc04c85e91a65152e1868ef71ca20274221805f0a963e2c5b3454b9dee017c72890610885067e24484ee825f067c4d9854b135a04bc4cc862708ba054c4d5454b8cae25b20cfc30d1dee394404e854b033e2d9a2a5cf251ca20c3477b809d0022040c7a1849d1c3a122472890b302f112263d187a50fe21f9c6b48489163d152634c869b15f9151e1a184948a8b00ec753435d8afe3a62104c2611b5d034e76f81191aa2139432d81470992034c04684af0766069627f8216825f0d741868147071609c409781a5041207a2050c6990d362c7204ec1031d7a3d0c050809d093a0a8c0b590330275150e32185419ca2408c75e453f898e36a20c2c1470cb60e4c0578f5d1aa2061476f453186f637ca1f9ceb30a6107860888e1b1d91046e08d905080f70d3432987e700f506e61f983b50371076e6148a5083a7074c6698da503b63602007c32901d9002e007800b024d06160c2903083ab175c2f380ae83a7074c0ea81e119c1074e6e081d31a1d1466353851883af14fc0eb81d903c6337a0ebcdbf03ae343229fcdd319da076c6d845358a6a27da299c9f70a6a285a118c5330461079e2e081e686330c0c18c41fd9bfe1d3a08ac4c70d5616ac235861314720c9c2d7811503fa3fc40c4453d943e29d2169ce4d08620b4c346453b86fa388229cca6104d629aa019c35b0ba21864019453795f62cf40d98a908a6b065c4f045318efe27bc21a404986ce132c746804883cf41dc3bb81e68a5f344c07b9034864b0f2c5b8423b84d6195411d83250cf61cc41634529832e29aa178c3af04021c9c391870f0e960864178847c87b71aac1ed452787160c62292c65508ce35dc83b42d986e61eba0a0c14105da0b62291c9e105da288a07fc6e91d91009607f8105004909461288b1a8a432acc04d89ae8a3f0fd428d87e48a3b0fd426086530b2602647b9852d0ee20c8438983be87a339d43a487150e5a0f4228dc4d91e15052625d83f508a605221deceef0e3e0ef20f3c4d907ea114c0f342a78de20a9a27cc3f50172115c26c8e28879f12ec74842318eae08c21e6c3cd079e00221ecc09515450c1e756861906c238d418385d104ca0f62278c46709f211ca0c5c6bb00ae13c40c541338c2e04ca28cc3870c661f2c17e904489f313e43c143db86c2186475682f904e216942ce901103d20f6a019c3d90065102608a86a103ea07dc24e85b10812184c34485c90311145e27283931c9e354228ac20b0a09144e18e828e833318640cc451186b60a5a287c455035d14366b48c2912f9017e02f8ab70d362b3202fc6990d2a2ad2003c05f000d142e3b68f728a1313f434d89d28a0b0e247434503813225aa280c7470e5110461db84108843108434c869b14a513f64d88695136513e63b68e0289ef3d5c10c44f586fa195484844f38132428a278c55b1f410f661979010830f01dc0c3414185da050202ece9300b90a9e32983d8851b1154146429b854e0a6a204c69f081100b6282802c825718bc09541338d5e04ca1e8c39307a1139e22a84591681138622a89a8895b2d2434a8b4689572d6c34a8b5887772c9c34a8b2487730eec1dc8008891709a416f4489964a3a84550448395ce1a54574447d868639d223dc201202911e670184718ee21c4c78741af80a2))) (q (ReplayFast.packedGroup 6 0x14404f834d010a029c26984ee8157329455240a78f461e943f887e71ad219ac595859315490146010800b000a00e4044800f08ba2ddc269808500a2159204fca9b161e329458a405397122b146528b788073003c1c781470cb23bcc265824b06ce03f47c2820b05990086005809f014e0404010808908ba006426a84b309de0b443d187f11ad200e470e811f07163c8c181849d06ba3e0c3e383290156014c16f403995b600e45544101814e027c010800b01120e3c2598085030209ec26a845d033d021670e811f0606021424e810120f60562010c00b0112119c04f84d50966087401040a7814e002c04f8181006e003c00c845d0157135425982d1015306bc57340a783f2002a007d06b001e04641d382a2801f0e3c24d816d01fa00ac253800e813f060404f800b011213440538019015612cc22e80a909de0b443d28b67159a2e04385834904020264109819704ca2a4a055c00b01123bcc077846709a212cc22e801b89de006c3d240a788ce1344259845d09de1e8c3d2870b0d92008405382d116ce2b345c0825b069202641fa8a93032e084c19083230a35029e0028a9f162601cc58e409f801600142698181013e07e42698019014e00dc5b3409f813e063c58480a716cd02a60538afc810b387408f83a480371b2400d4067875235a201cc4b300ce1154039803880cf2cc40548b2e807306bc59f400b82fa019c0058039137215ec652810680cf05f40558019010a3b7c0858d51016200e485480671eaa00442688315014e26fa033cedf02163e7c1078469025e019c157412f89a23cd43c986bd0e6e1e9c3a784e109dd02ae0428fd91e9e0aba042c085001605f44e382430af502160be80390302054c00c8085015626ec4e6846109aa05e2055c07112da195c4bf408582a600640c0803921520014268812f05423d540558085080a195c4c342a189a20cb2097c4d1025d054e0a9825f041d054e01c90a90302134c12f812f800a0cb423380ad00e225b422e865501320fd40a984ef025e189c31087a31e46047c3b9874101620f2421c82a1177d0cb64c789a908ba0b447aa89be862b11541fa84ef0f461dcc3c4844b1f6a3cd20e6c2e905b105e61688f55139502164b7850f12cd00e601c84b31b323d542bd403982fa02142728d511f3e02c40bc899d138215ec268897107ae1b544c0845d0b6e080401c4179810a3b7c08581cd055e004435484d11eba187c79a86bd0f4e05e2157c00506d2093e3528184839b0e4c76f84e50cb6051c2638f4f065a0ffc0e64085810a271c2bd89710487195c12f8980820f3d544e24085800a02141218f2304be15fc82c81090d62041a121d0c10022090c12f84d10a1a1fec3c281788487430400884d1000a02ae4cb89d3014f11741684085841e0014121807109aa119c2798e1d1e46047c24e84a90156066c1688e5f0c1a05c422887eb01de1e0423783b5085e0214053803b060604ea055c4f31c3a12a424e8f230b5602ac2bf8ea7062a3b4c84b4243830226320cdc181136102ae2798e1d093a0e2c08f8f230b56093c22881530c3e0c0c1f18f0905c20b7c35a81c3065203740c486171f7900e61ba803880bb0ba423e40398a9e08fa002c005097212dc258827d1c4e05dc01c80191bbe3ac44a94039800a12c47138177096612e44a6838f000a12c471381811b323afc2154005800a05dc13e8f490a2a3bdc72880390abe0abc02e841b0ad213440cd870b030228cc1d589ec80bb394475e902b216e389c24e810306be0c341c880ed1fde00ec055807d041606847be82431e0618f434840399ca23af485b8e27093a0c3413e8019071e06d4707902304823b1430a805d008a190c3478645007200bc20682471c190abe0bb80050a2a39442af827d0b0215a420d839b09aa3af404881031dee0d7c1868489055e3684301819503d6118c27787a50e161b2483289f30a8e28b2244c39b09aa12222c0c51501da05dc002839b09aa394477b820f091307ac23184ef0302122228ac00504fa377c00c8f610a2915ee0be818113551456002827d1bbe006401f8071041e13ce22e812f89a204bc234440d830229c2127c16d049e1032234c181199d0e6e0c08a3480e305f40c089b2800b09f4002803384be0062005c17d12e100162208033060a0d540bb827d1ffe0014358856904ca3b6c3e590a7065e0e6c30180710fd61e0400580ef1c660912005d027001604ea139c17d127d00ce22081ad02ee0c140198560848b05f44a641dd82fa25da019c2650065052e3528f0481db040c1af814504e20e2412282ae81470d8435586190ce2127c337864f1f26028a012c30d06c21964012819880e31d7c684893e809b13cc4a589f08017002c7b7804d04e601c4093402f805e11a4678402f805e40dc6c8402f83ba00bc6d3402584e23a04012814b0a29039675e8e51216e40ac09340bd8c2a039201fc271023e00a417b8e811c3a3c8c25380bd004a04ec076849b007e0ac22b2cb351ad22e22295c5ef0bd219ba19dc7f1067512ae255869b0a5514262bb8564895b12b434d869916e513f6284869909f914ae34c8b8887373e441cd856d1f19039630d80e5048602ba206c16902da3a9c726424f9c9a011c2064245849e09121cdc52b1f21039630d86150c7215ea026c39b01ca01322bdc2431ee90a9e15385308adb) (q (ReplayFast.packedGroup 6 0xeec34c869b167d07c6221869916a61a6c5c041e1852e25141758d1c833706cc1758d2682bf170409c4133974200f46104073930e1a544c4402b828e0d8c7f082d50056103a00ec71f05090036039819b042e04cc0cd86931f623e7c3d582170aee01cc03780af0b8a3d742ab84e502be051c1c3865b04fa13b41318f7b1f4635447f0830f001a0074046826500ca075408481a71c16074400184af05121334169895b00fa37b468383e71bed066e039822702fa05dc039802d070e1a4c187826504be03a485380c707b63f3c4a282eb02a702e47d440e98c660bf41c385190f963e84704407384fa1a4c039818102a6051c7d88f5d015e0e4c16b85b71dbe145c7cf80e9041e07c40be899912da25fc08a8375040213e44d44153830201cc15f8409022a15448598ddf02a6157c7898349040202642c584f71d2105fe78a8603049504e605c8201022f08a424940738d2609f4039825d0022045c7ae80af1dbe354430f85b704c2042c058818506d2014c0f084ed09a2087208bc69304fa01cc12e83110af200440c0813905ea3e9c09b81eb09da177c08b41398aa20dd41358181039a194c349827d03d6031c0088579062210ec1e5820b0c1a09840a981371ab22fb46b0905f0c761e2c6b182c1056904de1e9877b0a0e108a039c69300e604dc74b8fcd1bbe0294133413780e6060427680110d2604dc7d88f5d015e014c76f8d510c3e16dc6d7810b0162066a09bc01104fa1a4c6ef902f05ea1324052813705d6054c0cb81eb04ce3d443bd80790796361409c8cca80e70044349839100e613b46ef8daf1dbe35447d88f5d015e042c058861f0b6e05fc0cdcccf09a205f4139897e82ff1a6c0bf819a86370bac18d439180221a4c74b8fcd07aa11740f5846507a6045e06381810876357a039c27d00e6045c0c082f4822f40bc276827d0d26045c12c8f05093a04dc0a9819706ef119400141379d66327c0ac4117a05e0bac276827d0d26154408b902f036610642328dac822f05dc133902f09da1a4c2a481b30c9a0d8c08b8377044a04dc0ab411786c6045c24e813702b50dde23280031b7604e485a4073828a196c3498fb1042e0e4c76f84ff0a2e01cc19e836304cd0d964fd869513f10cee1db87670efa052451f839c865b09ac100819703660bac6118ecc859b065c16640a78692029a18ace2f1e690b1e0cb82010ca60dd413582eb147a198c766427384d60bac13982c684ab0b7c1708329037e0952180cfaf0a610bc64fd819713c90b3613582eb0a5d0abe4aa869512a50a8e4b1869512c90a864d2869513450a6650d869514310a5e49f819712790286050843c851b119c1e581491b8a426a139c7330e6a1afc3c8848480df01bc7ae425b92da26340cb895884970ba412541e789e2079c5a1424b86823904779809101de0bc2122c34908f1090e28083ae846328344f68a1d143e27620f6c6530c1a07b210ec69b0439087e3188ff0843b0e5c10e83cb090e3c7c226421d96d62bb423d8aba83c3139c26881e10f1e1afc146844d07962d020f0c4d1090e3cd41e58b42833b0fd428d87670821063e23981eb0f060edc0ce405980b2063a0e5c2590015071e1b28ae906ea2c9a0c7c3411cd104be13582eb06ee0782083c1cb046100be1c5802e81570224180402d89f600b204dc55515a10146108800a809709f42b4402f85ee0a6200dc17704e5002e0bb804b001600144f4801b061e1ac4028835904be1f2c13289e713d6416c4ea81b305d636dc7bb81c70ae600ba028c00b04e5012e0bb801b00a20d64187804b0016001450986b104ca1f2c82d89dd043e2882028c04b001605dc122404b80360c3c00580050136089c025827b0d62097c132838109ae02ac0f5817708c60b4402840ab83d6089c259817708c6286450d8a0b09aa13bc044833b0f45012e00d800b0d5a3cac720804b1d5207e413283990bd240ac03e80aa8137026c00884d10136002c00281eb01a6041c097409b80364304056835b0d620c3c005800501a60a5c13290a720ea065c6c88d2505d6063c04d83d8831f140c4cd412f82ee1582069c17702fa250a028ca25031e278c0288a0680370604005812f00160604069801b194a0732105c177145907360bb8a32814f080404f401b814e034c0c0800b041e05dc2688ef301de12d4516846108ce006a080c349032e04020cfc5130425034e069800b0abd063e50c819713c505e6809847282a70604097c17713d9034e0bb80d2820f1164168410185d6415a069c1810016134c22e80d31466002c0c08005141a0b4451640d383f2029a055c0c103d5029e0058dde813f09ac17586cc80e7047c81c405d82fa25e2028c2eb03660a4a010c3410399002e04f800b0042014c02e8f9f014e04040af810701560144039834d01a504060098af515860d240af8100820f06045a5409f80ba002c01080530026001404f407380e62aba080cb5901a62cd202ec0a7001600840298edf021635440588f9f0026057c044801902021344259845d062a0172080c4d1003212cc22e831505a22bc2069c2e90d4a0f4202ec4b309de0b443d68abf16a22cbc3a6805c814f3d840104053801e034a028c18115c10086053800b00a2008401b818100a5029e0058021006e06045ad405395c2195c557405188ba0084005800f0112001401c8b7700a6) (ReplayFast.packedGroup 6 0x7c0c08177141900ce19480828037060400d8007003e00cc0058f9f1aa23d7c1308daf0d4a3d7430f85b71ec202c4667817d12fe0c6c0d9823c80bf134400382d08067006c00f8dde80370604019801f041e1344003800b014a42cc22e820b08ce0b4427781cd0f4a1a7c00d40338726139413e865b000e002c04781a2803f001c006c2630015001e0068181000d003602f8ef70125001e003825900660374349805f012614fc019817d135226ac04c830d0146083c30f828d134d001e02f8093003e001c00c80a10d323bdc0be800c8143024c003801900be05dc0198ef702fa251a049c007003e017c050801904b200e40be8092814305dc019800714361a64506405f8066007c0bb8421000e00641c780a109da05f427e820f1ca2389c0f8849d036a12ac1fa8e0f021602c479083cb0959007e0c0801f02ee00cc0038a0d0d26017c782849d02fa389c4a3405f803e05dc0198007141a012c51680ab00be28ac75e809101a303443b3814903d503463b9843b058628a202fc01f02ee00cc003805f141902ae00f80331bbd024e0198007131a1a644cb4073827e0a9a02bc38d1f4e062c02b8e670b8a15e47c6819080bf1564019c69300660c1c1318177000e00cc8608f551422097c2aa805f143641844f4403384c6001c019825f00321a4c039805f000e097c00c817702fa0aba043c263088101ce182835502063b6c3e580e502760cbc13290268067017c00381770066001c14c405f844e007c0038fff01a5007e00386931f62006200dc7630d92180c0bc40158aea0c440df81e905c204c40ff400d82ee2552003c015003609f4349800701c63aa40f78ef31c82072411782f30b16021c0778091030205dc00680390b9609741188389209500360c0801b000e39040488ef301de1a4c754858b0ec6180c11780e305e6005427684eb001a007c791820f038e017c13580730126079c05540b386924262055c4f115c1024e32a8adf155a0d240af407395d22adc1228b5280bf2b4c58f8aa120c22c9a00fc0ef0c0613b4275820b0abe083c233818e800f005400d800d030205dc2108007010a023c007820f043a017c0f88099003e2d9c31380730955007e00a800d02ee108400d8007011e017c00781f101320fd427684970c1a12aa003c015001a05dc210801b04a6007c052820f03e2024c10e800700471704777877720ed001e0068015030223ac5b3801b02ee108400f8093043a071c05281f10956083c1b182d504a613b427484eb04fa1a4c2148007009e15e418884ad026e11941e180d8800f0fd4306834d0ca609ac23381b305d6001c1908f5b057a1cdc3ba831b058a11fc011400785d606cc1fa826b1d821c0c19980f902861c6438e87150e621dbc19d831b058a001c0114093814a07c4255820f06063c8c70e811f20b212741728091074601b4170861f00e70a34256401f801a0054129818109da017c1a48201003e071c10e826b00e6195405c85c1022d01ce0398010810701d40ae4073801a006c00a825300be007c10e818116ce080427584ed069212ac3068ff303e2132413383110af210a4329827d0d26119c256813700ba1b3c384877d08e611bc07783b502b2024406f8213050e061a02ec7731a8e12641e4401f801a0054129805f04020d240bb8421030213b41818f23023e0e2c058801f16ce19541be83b10cf6187c2458138803f005400681770842387424e801b1e464164107838b023e0c0c02f825309d213ac7c581f10956119c306801f095a0f2c0268329037a0b7c03a861f0fd2426c0778fed0f150136233815b02ba03bc03a847300da1df41708789080d007e133801582ee006c1ac869304be13b4006827d0f9609941878263006e416c02690c11d5207bc79581c91d260e6417985e9002a01f40f580ab046e071400f855d13ca275c31380d0809b09f400d83590d260994131905b006e0c3c3e5817704be00342228419088e15ac0d982eb1af2065c1b2401b89d60034349805d00e6006c6ef80710d3201340be896d1352204412c81f703ea083c4bf8603093a15ec70e899901260824313831b021a1ccc1fc82030166020a049c01b001a01c434c817d1bbe1a4c02e804d12da07d424e8e1d133215ec0fb860304b225fc107881100e626a4275809304120436313826b08ce0df4175831b1d2a0c5439785bb0b7e044c08686c90f36120a026c00d003601c434c865500e6017413e8211015a05f44d48099009a0774038820f02fa2664313857b051a3de20eec17d07ea377c1078099042213b427484eb0d260c0c12e857b04b6119c0ee858b13de2f0c29641dd9c3a1274729832920e50136039800d003601c434c817d135241844bf401b809a01741318f55003501360be817700e60844056805d06b609f434987cb04ca0c3c7aa9075009a0784853407380ba003434990c10b6601c434c807301bb05f44b640738d2601740c9800d2182184c2d785ab0cea0c9c6ef820f00e21a64301832902fa15ec03981f301ba09740c48daf045226647bc81011c7e35c2039c97f040202e41d8861f0c4e266418c8303023e095202ec00d00ba05f427e405d801a098c03981dd0d2a0172039c3490d260034132830f04be05dc0be807305460abc10083851fd20ca418c827905420dd40d982eb185a08ec16389d284530c0c0f48f6c843b)))) (q (q (ReplayFast.packedGroup 6 0x2e3c04990191591024e00084db0caa02945be8b8508ce12ec777901707ea1dd419086d280bf000400381450cb2132c1b38ef31c8203f40fc8f151e2608bc7c1861305663c8c1d984af099e017c03d8b2d02fe2af203dc0010b82418480b83f515822a9c19084bb0a49017e000822f159605fc59e405d862e2cb200ec001000e002c1b7827d0cb6014c7cf801309ca0e4c5be8f5f0d4a16dc34684f900560804564400b8002002c00e803716c500760008f5516ca07e41178019969e4184559400b8002089c0098b62800f000400c8a0500163e5c003834d0ca6291c30684bd00be1a4c34b8a5100f627dc1008ff31486132400e8a2305d20004100801d144609ac05c84671d8228ec077805d08b6056c0ac86cf0efa04e4193809108de16dc10f8e4701be0ed41e9863f0c82061a00ec00101721aec2db823f003a28ea03dc0010032001c52384bd0c1a2814052807b1485020e38a874106420cca03dc00108ce01ec51d877d0ee602e4161407b800211bc1db8a3a80bf00045238a05053a397c51187e50fe21dcc02f81da80e303bc143855b02b1017e0008a051f4e16dc05c8285147500660ba800b8002001c1a6866104fa002c1ac82630d6209ec113830f0f9609941b5905b0032106402f8a05148e27dc51189e10a6a18341758c250659017e000805f0c1a2bcc59980b500e1017e02f800115b22a5c52d811104d6189c175810116d20b2202fc001069a02d40388aa7001a08047f98b2d1c920244028d00309290036000800c801700040038a3115ca04fc26e80b506f6017c5b2800b156608040388b23060601445ab84670c1a3fcc5a784c90fd205740778329064e024c25e860d0d9201ec15e81b908ed014600080071462002c0418b57000213240488ae5016a017c5b2800b156601c4591830304021374233860d097a01440778fed207d0146100837b027e056c194832700a2024e3748717203e0592028c4bd0c1a1b240288472810700045728ab304022d3c7f9807f8c1a2d5a005c00100be2d9457280a516ae002c5a7407186f604fc1a68653022209ac3138ec91aba1ba437686eb0d721c6c39882350595017e0008ae506f602d426e813f069a194c02f8ab3040201c435c826904d62c8c181838d047101c6000837b0dd21c5c764823f1ff62c8a02fc00116ae00041b186a515ca137409f8467097a02945a7805f164618cc75b815b07ea03bc0f6405f89ba024a028c201069a194c3858282801712f401a40078002002c00381751409002e00080070016007e0ba8a4e80170004003800b02ea07e41179062801700040ba8a51066e0bfc35089f714863aa404c858b1e2e1c443a383cf148d001e00080070016007c57c80070016007c0008359149e02d409f826315921ac43e58b3b09ea03fa00fc3591c823bcc357826506ae02440778ea90f96162c00f800114b62a5c50f8ad8803f3bcc1ac86af0f961d8c0738659028a39047548223067a0dac13290c106ae40ac0e280010d5e3aa42c58e4121820d5c815835904fa3cac13281a70f96024432a830f073201f46648a8b151214e452c8a810976117c059400d8a522a9a005c001001607e45b1400b800e0034519800b15cd006e10083b0801b000477980ef1c82024426584db0caa23745188b4f15ca2d5c09f837f016a119c25d86ab0ec63aa40f781f50c06162c03f8ab3069208042b7821904de09b4384870d0dce1c543a0878102ca3aac1fb8477021e16fc1dc400b96a20b8c5ac40078002001c005822721822e3a005c00116c6000400382ff16c9001e000800d000e002c349800d06b21f2c0a286590ec63aa47208ef301ce088c19e838704ca0062006c00116c6002c3498ea90b160034720809100022d3c5728b571566115c1fa84bb0692105a005c01b00160d64063827d028a19647208ef31e5603f4357826506ae1d8c75487cb034e40ac11180e7024e0cf41c381df1aa6352c00f811105e1007e555819714dd006e0008b63018e3904048800114622d3c5b28b57016e115c3ec846709763aa45fe858b05b500660008a5115f614dc5488b3d016a04ba006c001066e2d92005c001000f089c5c74001830205f400040059c3a12743e381670c7a012a000c0070016098c00381cb08ba001c0068001003625fc00289b30cc200442688811096e01447158019010613ba00dc00d0002001c4bf8005062e26ca000c0070cc2002c00884d1096e0014052801b011e082c238817708c2000200dc0070016029433080110036007c00c845d0142017c18b8b4a803f001c330800b0022029400d817714560c5c2a8401b82ee001451a8b5b16a60064230805e8003017c27780010f461fc465e400d800e002c13180070016003400d8437000e003426a845d057212340d7401b8036001c0058263000e002c0528b7709aa07345a8801f08c202a200fc007011e002a006c005001a007c038400d800a001c00d800d16cd0006047820506c6051412b8a0d02060bdc6d080010a09028622e8ae700be2b82041c34d06fa1e8c3d287f10fce1a1434186690cd616fc2dd86210c160382025c11f0ae1006e003822f001500160038083000a09640038083000a006c00f8019009638ac0528ebd012205dc2af818101a2082a049c11100e5015e352863300ad020e003801b003e0f1c041800b0036023c00c40838036) (q (ReplayFast.packedGroup 6 0x2cec3138175149e023c0078ac916fa026422b802b151e065c1bb80338efe06a401e8ad51d6640342b68d37196a34ac0218d4480570974002401f8002021400f4023800200540028023003a00e40fc8f151e26180c2c5825d02ea27dc5118a4313c214d404c8e9f0201008e00283891e2a3c4c0e486170b3a172c0e185730c6a08a405f828b0ac50056000800516c6008c0008b6300260014518801516460074559802b0d263aa4071858b169e026477980ef04ba14f2015c0011646189c08884db1ad21fdc35e8e3116ad007612c8004802b00045b18005060609640248f151e26072430b859d038615cc31a801505c229d40988cc8802700040028013003a2e3c0ba8fc0803b001400e8023811e00e200ec001000a0afc00cc17514a1004e0008b63057e2d92002c001000a004c04d830d1dee39447138af915de12742588019140a38742a5809d1f3a2b645728a9715f6189c7c083470b26136c34b90930d0500660008175010e2b92009c005003a004c01b808700022bfc50b80b51d921bb438d826304ca2a7421f8a60802700740198013061a394475e809d1c4e12742588f9d0056006401186031f8608aa011c34700e21a5c01180359fba19a200cc0011ca200645b2402b8002394477b8b7d159241845c74013800200cc00e8005160a004c58d802b16321a5c01a8657153900d600080a5062e2c42015c001000a007401980131636136c11781f900f62c42009c0010026014c0158b1916223e2c54e40338002001400e8033006a3af4728809100ba039474d90ad03d6017c0ba8a4713ee290c031c201077e164c7d5405f80020bd45188b4f16ae044405a83b71a9101760008005003a00cc0818e51006a0c3402e81751446098484189e10a46031c0a9405d80020bd45188b4f16ae044426e846700e500d677b804c803b11d40008005006a38747cf805f093a187c7138b0506de007201ac001000a00cc0818199009a0174728803502ea290c1e28a50806b0004002803300ba389c2588e5114622d9401a8b4e80bb0d7c081830304e236840a28cd71d7a3944110404d8002293c0ba800a806700040038b04803b000458d84db0172170434387f90e361afc7558eef20f22a72005c00116c63bdc582400780020702002c001001600740028ae500662b64003806315f5001e000801d006609f4005800700562a5c57980010ca6183425e805315de3fcc3d083210a3d00ae1c984e50cb600ac19c4033800200740028ae50016001c7cf8e1d15f6133c34b805f15e6187c8668e5e800b000400e800b000e0e14579822715f6001456c8ebb0d26019a002c359000e00143e5401d8002002c00e8033009a01745c38b3300c71a5c010405d80020174026801d0016018c26d869700423c7455340638002001c005801d0066013402e860d010641ac25e836f006e0d34330865304fa094459e8acb019209ac05c820104ce1a4c1888579026e2dc41e58ec11ab2373c07790591da61fa40dd806300e9020e03886970042008a038c00116fe402c565405d80020134019801d0016001c1b180a500ba1a5c59e8b7f170e1304306808300e2047408c83a3025a055a041c467012501c6000800b0066001c00e804d014a017434b8b870c1a119c5bf83f5098202e426c8b3d04fa09441b1834d0ca6127c24e84a1094605ac82c807106223b3c54880830e421f9482b83ad032a162c10380630c8e19340e9407182d6119c13e80a900e20a92054c3a302aa018c09d409386c6056c038c0ef075e01b6394877908e50176000805d00420a745c3405d8002017459e404d800200cc00e800b0cc2001c08f8f231c3a02c482c849d0952133c04980a900be187c0fd80710d2e2e1c233860d097a013474e82a5086a03bc1da8b7108ee0f2c1f7404d80022e1c70e84cf093a0c0c08f806d1eb20ca4192804c80e300040388b8700622b02038c00106de032472f87e50fda1fc43878e7b159601c4050405f9c3a12741818f23023e0e2c02f40a98002001c0058661003a00cc0498e1d093a0c0c791811f07163e0c1ae8329054a3d6416f80ef0362187c05480a10d2e2dfc7c58aca815300047ea8b868143119c0b840938002387424e8f2320b20c0c1b180a505ca0e8c036806300963d6419a863d0c7e11940838261044a332475c80c1150100ce000801d0016001c13e81450cb6014c7cf8edf1aa213941c98f5f042e1a940858119016216dc20084ff1eba0ecc30f802b095e12c40198b751f162b02019c00106de194c233860d006608047f98eab03fa2cb2019c00106de2a9c55e874f09b213e41fa873506421cfa011c001165a1ecc553401d8002001c01b800b04fa00745b280331646189c0118ab30402113a011c001014a008c5a740338002001c01b827d001600745b2838b023e3c8c70e8303016212740198ab304020ec430f805f80960b7c03683291d3a0572019c00106c602940ad8b4f16ae03bc2608eef08ce18347f68774803b000401b865b00a63e7c27283930d4a2d3c7ae8f8b00562aca002c0051e45002e000800b000e2be47798e4101de2bcc0488f5515ca07e41178f151e262bbc17986030b1612ec7918e9104862b62005c001000e002c00e805f171e024c56482010142132405c83b10c3e189c59d838b023e0c0c02582df023601b401940a18002001c005801d00be) (ReplayFast.packedGroup 6 0x6a60098025010605ec047819701320d24109832306420c7410783f508ae136404e84670a360f84390828f08da3732041c2110026009404c801d017a130c0da8033869200cc0a840258132100c10882e7004a004c05681a9035e007405e8083036a34540a286b702220edc68f40838186327c01e8ad5010606d607b8144835f009400981a28353009400980428347010c1778198804b067c0c781a303320bb40bd8045013a387401784cf059e0094233803908ae14720d1c19f034600fe01f802e8347051409b8467033e063c05e813d0976026402281a30b160754038865509b60fd422b852c8347084413380991ec201c41fa84df08ae19541bc86270da614b43fa85930d06045c3498eac833f004c715418f800e083a0bec099012a02a202fc05f00f60df4038405f86e60dbc02f4097812e026405f4167831e05c20aac34b027a080404a873d0dba3332031c09900c5009e0aa8237004e06da0aac23702aa0fac1ee8cfc82ab33dc1f28dda82870f2c09f412982520682011c25f0045048608e817302c903b604e817302a9037605281730235034e0768173017d006600c8173017e065c052409b8026023a041cd1b1a2e078c657407d811e05cc069406b824205cc054403b8ffa27bc56a803d03ad00ce37186e10e1e1c940cf40238046001c03e402d8f960bec194852680471ac4131817d04ca0374035809b032e00cc016838701d23f3c1878ebf02ee0084041802300ca06346a89095199200ec72d40338d62099403580330f960bf41948527004500ce04d826302fa01fc1a7826501ba059c01990c101060b340a1403382ce026c13280dd05d601f402f862704c605f40cb807f012a05dc019830f1b1e068c31d8d8c834718340a1406b80d6008a094cedf0726051c08281290552145c3d5829b031a07fa0ccc0c302f6023a0c8c07b036605620c7c0bd0d2e02d2018c4df00610006000853883170004290418780020c2a0c1c001210106060008cdc82ff00047db417d80022a5a0bcc001140905de0008af882e300044e7416b80021a720b3c00115b1059600089a082bb0004596415b80022ca20acc0011645055e0008b3a82ab0004523415380022cca0a2c00116ad050e0008af2827f00044e4413780022d72097c0010305049e000895082430004521411d8002288a08dc001142d046600088dc822f00045b1411380022d3a088c0011689043e0008a9c821b0004588410780022c12081c001163103fe0008b1a81fb000455340ef80022b22076c00113ed039e0008abc81cb000455940e380022b02070c00114c103760008a5a81b3000452c40d380022782068c00114d5030e0008a748183000454740bf800225d205ec001135d02d600089d0816700044db40ab80022082054c001137902960008992813b00044e1409380022a2a047c00112c1021e0008a88810b0004540408380022bba03fc001130901f60008af680f7000457240758002293a039c00116dd01c60008b6480cf00045bf405f80022bea02ec0011595014e0008b0c809f000455c404d83d2012a024c00115ca05ec4c24045800226840bd8b2280870004843403b9f6215fa01cc00120a500de00089d102f62d92015c00114a205cc4e84023800241f200fc001154e189c563401d80022acc8428b04803300042994015800241a2009c0070111003e0008ae516462d9410d8a74800f0014003800f0706389c12b83051db6127400a85431c1d003e0008007000a03b4186800f0026007475e8e511c4e12742588015071e383c74c8ec50a82011430180bd0c8a09741238cc914ea29ac0278a91068e00d200ac01d000e3af472890b720560c3400280ed02063fbc01d825d00f9004e000800f000e09f4002804d1ca20e3c7138b7d170a12740da83f508ae383c08580b11f763c82007cef7000f0004002801304be2c14007801516361a5c58c822f0072001a00ac001160a3d84003400f802600140038001011e003c01c8a9d1622329458c4013800a097c00080050026194c1a680150032007c3498697003a05d4011904d14a22cf4565800f04d62dfc260859301323dcc1fa845720121d9c190851b170d008e0008f61029609747a889f7093a12a418585350042290c1f9877b14760f2c3208d8480433dcc7ab900e803f000400c80150026001400f800f1f12008451182e9004500860ba8014803f000412c8175003e00ac596802116fd00ae0008ca5154e0084565401f9ec2007a00cc001002a004c002808500561a5c74b8018805700040028085002a004c74b837104ba05d44f082ef00470324523401f800227dc6528a42802b0004009807f0002007c5918005002600745598015169e003c51880b71d921ba439181012051007e0008005010a28c474b8b65003e008c3f287730f1202dc00084db16ae119c5a283cb050a19ec2404023800200140428a310d2602dc00e8ab3002600545a7825d14ea065c181866116ae0eb42c58023168a01e41e5906b00560f4c2a981368057332c72d8d4e8047000451880b714ea069c01e8ca301862d1403c8cb8803f00040028013003a2acc00a8b4f099202145188e9716ca0dfc26d83030712007c3f286e70fe21a0c30f8121023601d405b906d09c5007e00080131cbe2d5a00ac0010b26142c3f683ad16ad004e0008005002619e400a8023003e))) (q (ReplayFast.packedGroup 6 0x1840268023035a01ac0768063013101de0268091015a02fc06980e700ee05ec22f80e5060a0d547f483c10bde34ca03bc0e7076e038a039c3cb009901a60348e56804f009c026406186c2196403b807305ee0e2c7b88f23023e022c84f8061018901de33080091dee144471540738cc20022037c08f014a065c1a4803d046601dc7bb800b02ca04cc1638d8280a7028c03e404f81fa036418d810e80630e5403f80b5017e059c018404d809a07ac358807500e6194c1c28edb00a6004c059804f069e04f404a830f04ca097c7f48023010a0ca410081970a4e1254037815a80eb19841ad87cb0011013e131804e809b04440bd80130165012e33080090a22004c715804b0b5a0c0c2ce85a50716047c02683e3035606fc0e1826680971aac78980ab0d56029c0258075218216bc51c8329064e0cac1fe818903d20c0c11482dd037e099a03ac04b0d5601d423285f080eb1aac0538f13009615dc2b985790312144403a40a78c2604ac24f846a80eb099c10685890952016a025c6610012144435585d700ea0974330800906063c4c0d280a90c7638ac791804b023e41642bf87e3021204ea03ac66100120c0c2eb8f130d56029c1338075049219bc1948f591c55029e33080090d56175c78980a68157098c053c0a703e902a623580a7893a016a03ac6170815017e1ad8ee480770e3c0b6849b094e428200ec329017614ec1d8871d0c3e1bbc1804015839e34c468e8ca30076198c697400b82ca06cc03f400980ea002c00a800904c60072024c049020e0d14052404986820d2c05e401d802a004c02a807500160054004801303320964022801d00fe06cc20483bd006d0076009817b009206cc20483bd00e1002600e805f01b2021c00480a7029a026a053cf5500f9017e009801d015a024405380550012017c07240a78d5e0d6c01190751eaa028e069818300322f14051812702ca029c05240a3840205cc1a7811d0236027e109806f9a8e1c2200ec5671c6a3bdc0cc80551c5602b404882671e9e007418680a2803b0d84355830d0c32048c756852b04ea178c22b8d3f063e34a40ec8d2c802b002c03a90c10b36004c022804303321aac85e81150326011c00a80370c06083c03780bd097e0072037c17b017e040439087891ae202ca023c09d02f60512005c0750016011c04f4015802a02f41a5810680bf05ec05f4047a1821aac0fc853f217a166408a825d067e017c0238451041e01140218037009201bc135865502f6057c05f40478d56064c2cc83270b56131c1ff842d0866011c76940a1816e02e40bc400b8016027e00982651c55002e005807480ab044c0bd80a880170c44355826504c2027c005817b002602fc054809d008605f422b83f50976015475680a3041e00dc2c584db08ce1dec05984650caa14b40a18c6e80171aac0898107001602f40a2845700aa3ab409e84c3041e00dc2c581110caa067204fc26104ca004c022809f022602f40c580e5028a344c371876d0292044204fc17b06da02fc054809f006e09748308048813f1a847a780af041e01242db820109f101d603a8265015501d603a8277000e097c01c407582ae0304050810305d609ac0bb817f01560e54358830f04c603bc1a4819704020a4c0b587ff0de6030c03a809f02c6403461740c3872a058413c812f1af202547598d2681430284055c18f007102861318441035a02660b8817300e9024604b817d01cd020e00980be80db1f9c38583510cda3efc10a4061866a0492019c107022e05143068013017a13141a6825d04b2007608380f701ca007404a8033199a1b8c370870f0e4a09fc14a402580261274012815900b738747154025804a1a4c7158117017a13340a284b1026e119c02d82e7061a041c13580f70c1a01b4189405b856e04dc24e805b00f602e4030826101ca025403782171ebe3d7476f85b70c3e042c2478129020d01be15b80710c4e00d2030c07b017204dc15b80c3036604441e5807900c201bc76790ba80df33641458cb680c33ddc03d80b9026e04443ef83cb1aae15fc72d405b893a0e3c0b68131093a0e3c707816d04ba030c0b7805b00c209340374061826e01840888e1701ae053c1e5812d198101be09b85f11cba044422d83cb00f233ea030c137084e044470b83cb00f232c202dc49d071e05b425284a3093e107421285e30d1e009c088403580e201ec00780b904c2006c0724025802638ac24e8e1d02b204dc05e8117028a00d404880cd012a03940128261020e030c12c807b03660fa403882170a2e16a201ac49d096204dc2338e1d02b20d4c09e811909b2016c0388d690c4e00d43fa87f70c0a182436f87e7057a1af40a8866b07f615f407a80f1079a120202dc1370d4a052c1c9806f1f4604441e58d3c804b051407b80a08013004c0218013010605ec00481af09760272004c6030026020c0bd808f032e02640048061201e162c0b886ab035212c4235400980260094041817b011e065c1a48403042202b404c870d0e221c4c38387250eca1d1c360809d00120a3c1358165036a38aa004c6070c1e12ec04781970156026407c80f308da02cc03c845f1f660fc40f2841301be16442a6805b07f200220dac3031c3a2f345e5820f099e3e620d7c013004a020c0bd81a9011e065c1a4870d0e4a0a44080826902ca0c0c71590730a4d) (q (ReplayFast.packedGroup 6 0xe0cf80070026002c01b817b00060c24002838b00523ee408f8fe30c3e01ec0d88fd4800b000c12e8013001605ec003820f000a00d2001c013001605ec003819f007e083c002800f0026001c005819f001a00fc0bd8199041e00140728095000604c4096868f00f201cc67f8cb10ada01041584003871e0c340b4803b020a04ec3ef8545053e0ac4001400d833e09840068259005d00360098261001605ec003820f000a09640074007801a198400880170002001c715400d801a012c0008116801b00241ca818f0019005e76f8d510002004c00680090cc2002c2728393028e1a947b08f5d1ef603ac046801702f6009200bc65b09ca12ba006cf9f1c55002e0008e2b0032029400e801b1aa202c47cf8165001a01fc00b80bf0d2602bc7ae82610b6e187c047831b001608f200dc001014a012400e8d5101623b7c0858f9f02ca003403f8017017e02f40a0801a803b003403f8001002e02fc05e80b504c2012c047816700b1006e130808e8033000405e8e2b001a01fc1b78017017e01841308171011e00bc1a3816505da006405a81670c4900660008e2b001a005c7bf80be801b003400bc001017a084400b816500320294030801b1c56016c17b811f1e4600a425380b1214200c4120825d020a04ec14f82b08037005c0b2801b1d2e01fa00dc233002e059400c80a505f2015a00cc001017a006400b81651f3e000405e80190002012c0b38171017a02d41b9827d002e05941088f23016200c412e81a30192027200cc175024d005e15b8009000202f41a182111c56005c04782ed0032006c05a82d9027d006e00080bd1dbe354408580b102823d8403f40198cc200040b38f6104cd005e12e807f000238ac3308211002e0da412780010031005e0008e2b0cc2005c00cc1670071005e76f8217025a068200ac04b0065003612c80be800b01c43138158800701cc69d4001802a098c1328023005a000c13e800d00020c7410080050042020c00f80fd009e0bac39787230626038a002c02300020804002400180d6099412f801700021aa41ea80848003098c00a802d0006005c01082fb07020004011802b0032049c358801d0f95006601580d3069a02540284017801a00b4001827d002a098c12f8265003201ac00b9095007a27bc0d38ca30bde15fc03c80a1197d005e1328263004600b40018001001a09f412f86b1061e005c0698079003601bc04a808100a5006e66381b30241005e0e28017210500660068001000609f4131825f04ca004c13c8019027a002c0998c2101ae3acc5e34019801a00b4001834d0ca6008c131801901fa007c1ba826b13b60c6a00cc013001a00040168003069a194c011825f0032002c0b2837504d60bac6a3905f0e0a1c2438b81e5092a032c21f4019800200b4001834d0ca6008c04a82130e121c446a386e5199a054a006c001005a000c1a6865300460054131826501b2080404480210136034409e8095013d000613282630006000413e80188003008c132826300360364016800304fa194c00a802101360034000837502aa024a00dc003005a008c00a826304be09940cb801b061e008413c800d004e013400fc61f003e0ce402e404d83660bac6d9863b1b69009e131860d01c500861c2801304c6097c13280208037000c0cb80058046098c00280d2800701ac02a8265002a098c001802301ba043c10090c10022009c84a80e104be006c07f86a9030a06347cf87ab0742074200dc0150046000c131810f2182004405c82010035009e228806501fe02e400dc07300ed000e0168263014e194c011825f060a3ffc067836b07020e1409080d30056000c22885df018e02842e0801b02720aec6ad400380460994067838500fa0e0409081b304c6034c197830506aa00b4053801504be013402f800301f602a40138dbb1b5a078c66d8135204d017e10080db01aa084c7718332809b008c13180cf070a034c100826500fa0e04090839f06620cbc1828355005a005412f8195055a0aac301806300be01342c58eaf00da033420f405f8c2a1422026c19500fa17c47088135199100e632b80b4805b00241c0827b04ca097c1318015218200241c0809900433874791802d07fe15fc24e8ea70bde3e6a00ac01504be09943588021005a0022010c26504be098c03580ad00ce025c00a802300721ac4010804b0146164c1d587110e8e10542328d410bc63cc469f804d011632cc0348d38807306b400a402181b2043c187802d04f2066c07e4015804600840c0826504c6019c035808700fa060c04b80ad04be034c01580390402195406e8349092a1c246a3873d02420e0417d805f01321ecc805869305020052010c26300ce01ac04386a901a601d40108098811301ac132807c810f098c132803900330064035c0050045019e0118067000b00140444067804602e413180e7007204341a48265010e065c1008091092a1c2438a83331c2a05740338f9f00d501de70a85c10e3a1dbc03b40a98bc6433c2184027845a33147bb8026814f0d4c1a880be809b0fb4026407980f20132051c4530099022e1ef804c810b1a9c07440058466001203bc44d09221122031c4bd098a027200cc01900f9015622d804c807300e40308007002100e618683c100ee0244056806100c6013402a80470072117c1db85931a6617a469a406380ee) (ReplayFast.packedGroup 2 0x2000c009800b033e001c023803702f600140048015023e3c8c00990590afe04241818e5b0275002600980050332002c0bd8043001201140c3866104d600cc189807b03223f2439040058026002c0bd804304c2039404a8ccd0dba1c54005817b04c2039412e8ff900f5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24501 : (runProg 6 (evenMask 217) (s24501,get4 s24501 0) p24501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H3_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1480 := (m.upC 28 0 [20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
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
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [12] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 10] [12] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [12] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 27] [12] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [12] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6167 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6291 := (m.poolC false [10, 63] [60] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [12] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 27] [12] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [12] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 33] [12] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [12] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [12] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h16 h39 h72 h76 h80 h88 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u76 Z2278 76) 108) 124)
  have u106 := (R u124 (R u108 (R u76 Z2284 76) 108) 124)
  have u112 := (R u124 (R u108 (R u76 Z2287 76) 108) 124)
  have u100 := (R u124 (R u108 (R u76 Z2288 76) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4122,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),(R Z5225 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z6192,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2942,Z7844,Z2942,Z2942⟩⟩,⟨⟨(R u1 Z195 1),Z4326,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1311,(R (R Z5377 u100 100) u112 112),Z1311,Z1311⟩,⟨(R Z2210 u44 44),Z6600,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3232⟩,⟨⟨(R u76 Z496 76),(R Z4602 u112 112),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u124 Z1448 124),Z5599,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u113 Z2509 113),Z6855,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3505⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z5108 u106 106),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u93 Z1580 93),Z5816,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2713 113),Z7498,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4169 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1127,(R Z5251 u106 106),Z1127,Z1127⟩,⟨Z1962,Z6349,Z1962,Z1962⟩,Z3011⟩,⟨⟨Z290,Z4424,Z290,Z290⟩,⟨Z1345,Z5443,Z1345,Z1345⟩,⟨(R u109 Z2315 109),Z6682,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u120 Z3292 120)⟩,⟨⟨(R u76 Z546 76),(R (R Z4675 u107 107) u112 112),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1480 29),(R Z5657 u107 107),(R u29 Z1480 29),(R u29 Z1480 29)⟩,⟨(R u49 Z2526 49),Z6951,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3563⟩,⟨⟨Z924,(R Z5133 u112 112),Z924,Z924⟩,⟨(R u88 Z1643 88),Z5977,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u120 Z2764 120),Z7544,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4206,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1173 u24 24),(R Z5279 u107 107),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z1994 39),Z6440,(R u39 Z1994 39),(R u39 Z1994 39)⟩,(R u124 (R u108 Z3088 108) 124)⟩,⟨⟨(R Z347 u72 72),(R Z4494 u112 112),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1370,(R (R Z5489 u106 106) u112 112),Z1370,Z1370⟩,⟨(R u45 Z2337 45),Z6755,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3337⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z5059,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1501 29),(R Z5708 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2577 49),Z7011,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3593⟩,⟨⟨Z979,(R (R Z5172 u106 106) u107 107),Z979,Z979⟩,⟨(R (R Z1759 u100 100) u106 106),Z6040,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u39 Z2807 39),Z7620,(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4262,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R Z5347 u112 112),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨(R u8 Z2045 8),Z6548,(R u8 Z2045 8),(R u8 Z2045 8)⟩,Z3158⟩,⟨⟨(R u1 Z408 1),(R Z4535 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1410,(R Z5535 u106 106),Z1410,Z1410⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6815,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3454⟩,⟨⟨Z724,(R Z5083 u112 112),Z724,Z724⟩,⟨(R u93 Z1533 93),(R Z5742 u107 107),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2617 113),Z7142,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨Z1005,(R Z5203 u112 112),Z1005,Z1005⟩,⟨Z1822,Z6096,Z1822,Z1822⟩,⟨(R u120 Z2877 120),Z7743,(R u120 Z2877 120),(R u120 Z2877 120)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4134,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1077 93),Z5234,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1937,Z6216,Z1937,Z1937⟩,Z2963⟩,⟨⟨(R u65 Z227 65),(R Z4347 u107 107),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1322,(R Z5385 u112 112),Z1322,Z1322⟩,⟨Z2215,Z6617,Z2215,Z2215⟩,Z3258⟩,⟨⟨(R Z510 u106 106),Z4619,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u76 Z1453 76),Z5607,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u113 Z2513 113),Z6861,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3527⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5114,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1590 93),(R Z5852 u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2731,Z7516,Z2731,Z2731⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4182,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1135 88),(R Z5258 u100 100),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,Z6370,Z1967,Z1967⟩,(R Z3021 u60 60)⟩,⟨⟨(R Z295 u72 72),Z4435,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1353,Z5452,Z1353,Z1353⟩,⟨(R u109 Z2319 109),Z6696,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u120 Z3299 120)⟩,⟨⟨(R u76 Z593 76),(R Z4691 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1485 93),(R (R Z5667 u100 100) u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2532 49),Z6963,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3569⟩,⟨⟨Z931,Z5139,Z931,Z931⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u120 Z2773 120),Z7559,(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4219,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1181 88),(R (R Z5298 u107 107) u112 112),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u39 Z2000 39),Z6500,(R u39 Z2000 39),(R u39 Z2000 39)⟩,(R u124 (R u108 Z3095 108) 124)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4514 u100 100),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1383,(R Z5501 u112 112),Z1383,Z1383⟩,⟨(R u109 Z2364 109),Z6795,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5063 u100 100),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1505 29),(R Z5716 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2589 49),Z7058,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3614⟩,⟨⟨Z985,(R (R Z5178 u107 107) u112 112),Z985,Z985⟩,⟨(R Z1763 u106 106),Z6052,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2818 120),Z7691,(R u120 Z2818 120),(R u120 Z2818 120)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4272,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1254,(R Z5356 u106 106),Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6560,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3181⟩,⟨⟨(R u65 Z446 65),Z4548,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,Z5541,Z1414,Z1414⟩,⟨(R u16 Z2445 16),Z6831,(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3462⟩,⟨⟨(R Z771 u80 80),Z5089,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1552,(R (R Z5756 u100 100) u112 112),Z1552,Z1552⟩,⟨(R (R Z2650 u56 56) u60 60),Z7165,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3672⟩,⟨⟨Z1018,Z5209,Z1018,Z1018⟩,⟨Z1830,Z6128,Z1830,Z1830⟩,⟨(R u120 (R u88 Z2882 88) 120),Z7770,(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4145,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1095,Z5238,Z1095,Z1095⟩,⟨Z1945,Z6256,Z1945,Z1945⟩,(R Z2970 u60 60)⟩,⟨⟨Z247,Z4363,Z247,Z247⟩,⟨Z1329,(R Z5411 u112 112),Z1329,Z1329⟩,⟨(R u45 Z2303 45),Z6656,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3263⟩,⟨⟨Z531,(R (R Z4654 u106 106) u112 112),Z531,Z531⟩,⟨(R u124 (R u76 Z1459 76) 124),(R Z5620 u112 112),(R u124 (R u76 Z1459 76) 124),(R u124 (R u76 Z1459 76) 124)⟩,⟨(R u113 Z2517 113),Z6873,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3533⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5121 u107 107),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1594 93),Z5874,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2744,Z7521,Z2744,Z2744⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4188,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z5263 u112 112),Z1146,Z1146⟩,⟨Z1973,Z6408,Z1973,Z1973⟩,(R u124 Z3030 124)⟩,⟨⟨Z300,(R Z4451 u112 112),Z300,Z300⟩,⟨Z1357,(R Z5458 u107 107),Z1357,Z1357⟩,⟨Z2329,Z6722,Z2329,Z2329⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4704 u112 112),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨(R u93 Z1490 93),Z5679,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2553 113),Z6991,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3575⟩,⟨⟨Z936,Z5146,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6016,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2778,Z7583,Z2778,Z2778⟩,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4235 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1190,(R Z5306 u112 112),Z1190,Z1190⟩,⟨Z2030,Z6520,Z2030,Z2030⟩,Z3105⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R Z4526 u106 106),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1394,(R Z5516 u112 112),Z1394,Z1394⟩,⟨(R u45 Z2383 45),Z6801,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3397⟩,⟨⟨Z696,(R Z5068 u112 112),Z696,Z696⟩,⟨(R u29 Z1509 29),Z5723,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2603 113),Z7087,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3632⟩,⟨⟨Z991,(R Z5186 u112 112),Z991,Z991⟩,⟨Z1789,Z6064,Z1789,Z1789⟩,⟨Z2831,Z7706,Z2831,Z2831⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4280,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1281 93),(R Z5363 u100 100),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2158 u44 44),Z6572,(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3206⟩,⟨⟨Z466,Z4552,Z466,Z466⟩,⟨(R (R Z1437 u12 12) u60 60),Z5557,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u49 Z2490 49),Z6838,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3467⟩,⟨⟨Z776,(R Z5095 u106 106),Z776,Z776⟩,⟨(R u29 Z1556 29),(R (R Z5782 u100 100) u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2654 u56 56) u60 60),Z7285,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3679⟩,⟨⟨(R u88 Z1026 88),Z5213,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R Z1840 u44 44),Z6140,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2887 120),Z7786,(R u120 Z2887 120),(R u120 Z2887 120)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4152 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1119 u24 24),Z5245,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1949,Z6276,Z1949,Z1949⟩,(R u124 Z2985 124)⟩,⟨⟨(R u8 Z263 8),(R Z4402 u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1336,Z5432,Z1336,Z1336⟩,⟨(R u45 Z2310 45),Z6672,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3274⟩,⟨⟨(R u76 Z539 76),(R Z4668 u106 106),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1474 29),(R Z5645 u112 112),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2522,Z6909,Z2522,Z2522⟩,Z3539⟩,⟨⟨Z906,Z5127,Z906,Z906⟩,⟨(R u16 Z1625 16),Z5956,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R Z2758 u56 56),Z7540,(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1169 u24 24),(R (R Z5270 u100 100) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z1983 39),Z6420,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3079 124)⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z4472,(R u39 (R u8 Z310 8) 39),(R u39 (R u8 Z310 8) 39)⟩,⟨Z1362,(R (R Z5468 u100 100) u112 112),Z1362,Z1362⟩,⟨(R u45 Z2333 45),Z6743,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3325⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4730,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u93 Z1497 93),(R Z5697 u107 107),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2557 113),Z7001,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3581⟩,⟨⟨Z962,(R Z5158 u106 106),Z962,Z962⟩,⟨Z1729,Z6028,Z1729,Z1729⟩,⟨(R u39 Z2801 39),Z7597,(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4251,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),(R Z5322 u112 112),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨(R u39 Z2035 39),Z6533,(R u39 Z2035 39),(R u39 Z2035 39)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u8 Z366 8),(R Z4531 u107 107),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1406,(R Z5527 u112 112),Z1406,Z1406⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6809,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3424⟩,⟨⟨(R Z719 u80 80),Z5077,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1529 93),(R Z5736 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2613 113),Z7119,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3641⟩,⟨⟨Z998,Z5197,Z998,Z998⟩,⟨(R (R Z1815 u100 100) u107 107),Z6084,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u120 (R u88 Z2873 88) 120),Z7733,(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,Z3854⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4296 u112 112),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1293 93),Z5372,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2162 u44 44),Z6589,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3211⟩,⟨⟨Z479,(R Z4588 u100 100),Z479,Z479⟩,⟨(R u124 Z1443 124),(R Z5579 u112 112),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2505 49),Z6847,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨(R u16 Z787 16),Z5101,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1566 29),(R Z5801 u106 106),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 (R u120 Z2672 120) 124),Z7490,(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩,Z3686⟩,⟨⟨Z1031,Z5220,Z1031,Z1031⟩,⟨(R u45 Z1880 45),Z6160,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2927 113),Z7807,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4123,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u29 Z1056 29),(R Z5229 u107 107),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1924,Z6200,Z1924,Z1924⟩,⟨Z2946,Z7846,Z2946,Z2946⟩⟩,⟨⟨Z218,Z4327,Z218,Z218⟩,⟨Z1315,(R Z5380 u100 100),Z1315,Z1315⟩,⟨(R Z2211 u44 44),Z6608,(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3234⟩,⟨⟨(R u76 Z497 76),(R Z4603 u112 112),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u124 (R u76 Z1449 76) 124),(R Z5602 u107 107),(R u124 (R u76 Z1449 76) 124),(R u124 (R u76 Z1449 76) 124)⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3506⟩,⟨⟨(R u16 (R Z800 u12 12) 16),(R Z5109 u107 107),(R u16 (R Z800 u12 12) 16),(R u16 (R Z800 u12 12) 16)⟩,⟨(R u93 Z1581 93),(R (R (R Z5838 u106 106) u107 107) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2714 113),Z7500,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4170 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1131,(R Z5253 u112 112),Z1131,Z1131⟩,⟨Z1963,Z6351,Z1963,Z1963⟩,Z3012⟩,⟨⟨Z291,Z4426,Z291,Z291⟩,⟨Z1347,Z5445,Z1347,Z1347⟩,⟨(R u109 Z2316 109),Z6683,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3294⟩,⟨⟨Z550,(R (R Z4676 u107 107) u112 112),Z550,Z550⟩,⟨(R u29 Z1481 29),(R Z5658 u112 112),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u49 Z2528 49),Z6955,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3564⟩,⟨⟨Z925,Z5136,Z925,Z925⟩,⟨(R Z1655 u80 80),Z5980,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2768,Z7545,Z2768,Z2768⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4210,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1175 88),(R Z5280 u112 112),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R u39 Z1996 39),Z6444,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u124 (R u108 Z3090 108) 124)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4495 u112 112),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1380,(R Z5492 u106 106),Z1380,Z1380⟩,⟨(R u45 Z2338 45),Z6766,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3339⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z5060,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1502 29),(R (R Z5710 u100 100) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2578 49),Z7015,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3594⟩,⟨⟨Z980,(R (R Z5173 u106 106) u112 112),Z980,Z980⟩,⟨(R (R Z1760 u100 100) u106 106),Z6045,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R Z2809 u56 56),Z7622,(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4266,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5351,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨(R u8 Z2048 8),Z6552,(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3169⟩,⟨⟨Z429,(R Z4536 u112 112),Z429,Z429⟩,⟨Z1411,(R Z5536 u107 107),Z1411,Z1411⟩,⟨(R u45 Z2398 45),Z6817,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3455⟩,⟨⟨(R u16 Z729 16),Z5086,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1534 93),(R Z5745 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2626,Z7143,Z2626,Z2626⟩,Z3651⟩,⟨⟨Z1009,Z5206,Z1009,Z1009⟩,⟨Z1824,Z6100,Z1824,Z1824⟩,⟨(R u120 (R u88 Z2879 88) 120),Z7747,(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1082 93),Z5235,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1940,Z6228,Z1940,Z1940⟩,Z2964⟩,⟨⟨(R u65 Z232 65),(R Z4350 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1323,(R (R Z5398 u106 106) u112 112),Z1323,Z1323⟩,⟨(R u45 Z2298 45),Z6620,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3259⟩,⟨⟨Z512,Z4620,Z512,Z512⟩,⟨(R u124 Z1454 124),(R (R Z5611 u100 100) u107 107),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u113 Z2514 113),Z6862,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5115,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1591 93),(R (R Z5855 u107 107) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2734,Z7517,Z2734,Z2734⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4183,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 Z1137 88),Z5259,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1969,Z6372,Z1969,Z1969⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z296 u72 72),(R Z4447 u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1354,Z5453,Z1354,Z1354⟩,⟨(R u109 Z2320 109),Z6700,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨(R u76 Z594 76),(R Z4692 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1486 93),(R Z5673 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2550 113),Z6969,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3570⟩,⟨⟨Z932,(R Z5141 u106 106),Z932,Z932⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6000,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2774 120),Z7565,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4227 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1182 88),(R Z5301 u107 107),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u39 Z2001 39),Z6504,(R u39 Z2001 39),(R u39 Z2001 39)⟩,(R u124 (R u108 Z3097 108) 124)⟩,⟨⟨(R u8 Z354 8),(R Z4516 u100 100),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1386,(R Z5502 u112 112),Z1386,Z1386⟩,⟨(R u109 Z2365 109),Z6797,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3359⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5064,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1506 29),(R Z5718 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2590 49),Z7067,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3615⟩,⟨⟨Z986,(R Z5181 u107 107),Z986,Z986⟩,⟨(R u39 Z1770 39),Z6057,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u120 Z2820 120),Z7694,(R u120 Z2820 120),(R u120 Z2820 120)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4275 u100 100),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1255 29),(R Z5358 u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2133 u106 106) u107 107),Z6564,(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,Z3182⟩,⟨⟨(R u65 Z447 65),Z4549,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1415,(R (R Z5546 u100 100) u112 112),Z1415,Z1415⟩,⟨(R u16 Z2451 16),Z6833,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3463⟩,⟨⟨(R Z772 u80 80),Z5090,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1553,(R Z5759 u100 100),Z1553,Z1553⟩,⟨(R Z2651 u56 56),Z7169,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3674⟩,⟨⟨(R u88 Z1020 88),Z5210,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1831,Z6132,Z1831,Z1831⟩,⟨(R u120 (R u88 Z2884 88) 120),Z7771,(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4146,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1116 u24 24),(R Z5240 u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1946,Z6260,Z1946,Z1946⟩,(R u124 Z2973 124)⟩,⟨⟨(R u8 Z251 8),Z4368,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1330,Z5417,Z1330,Z1330⟩,⟨(R u45 Z2305 45),Z6660,(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3264⟩,⟨⟨Z532,(R (R Z4655 u106 106) u112 112),Z532,Z532⟩,⟨(R u29 Z1469 29),Z5624,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),Z6876,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3534⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5122 u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1595 93),Z5890,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2754,Z7523,Z2754,Z2754⟩,Z3724⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4190,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1148,Z5266,Z1148,Z1148⟩,⟨Z1974,Z6409,Z1974,Z1974⟩,(R u124 Z3032 124)⟩,⟨⟨(R u8 Z303 8),(R Z4452 u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1358,(R Z5459 u112 112),Z1358,Z1358⟩,⟨(R u45 Z2330 45),Z6723,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3318⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4706 u112 112),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨(R u93 Z1492 93),(R (R Z5688 u106 106) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2554 113),Z6993,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3577⟩,⟨⟨Z941,Z5147,Z941,Z941⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6017,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2780,Z7585,Z2780,Z2780⟩,Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4236 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1193,Z5312,Z1193,Z1193⟩,⟨(R u39 Z2031 39),Z6524,(R u39 Z2031 39),(R u39 Z2031 39)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u8 Z360 8),(R Z4527 u106 106),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1395,Z5521,Z1395,Z1395⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6803,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3410⟩,⟨⟨Z714,Z5071,Z714,Z714⟩,⟨(R u29 Z1510 29),Z5724,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2604 113),Z7094,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3633⟩,⟨⟨Z992,Z5192,Z992,Z992⟩,⟨(R (R (R Z1812 u100 100) u103 103) u107 107),Z6068,(R (R (R Z1812 u100 100) u103 103) u107 107),(R (R (R Z1812 u100 100) u103 103) u107 107)⟩,⟨(R Z2839 u103 103),Z7718,(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4291 u107 107),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1286 93),(R Z5367 u107 107),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2159 u44 44),Z6580,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3207⟩,⟨⟨Z469,(R Z4556 u100 100),Z469,Z469⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5567 u106 106) u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u49 Z2491 49),Z6839,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3475⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R Z5096 u107 107),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u29 Z1557 29),(R Z5788 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 (R u120 Z2659 120) 124),Z7312,(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩,Z3680⟩,⟨⟨(R u88 Z1027 88),(R Z5215 u106 106),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1871,Z6148,Z1871,Z1871⟩,⟨(R u49 Z2895 49),Z7789,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4163 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1121 u24 24),Z5246,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1950,Z6280,Z1950,Z1950⟩,(R u124 Z2987 124)⟩,⟨⟨Z267,(R Z4403 u112 112),Z267,Z267⟩,⟨Z1341,(R Z5436 u106 106),Z1341,Z1341⟩,⟨(R u45 Z2312 45),Z6676,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3280⟩,⟨⟨(R u76 Z541 76),(R Z4671 u106 106),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1475 29),(R Z5646 u112 112),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2523 49),Z6911,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3540⟩,⟨⟨Z907,Z5129,Z907,Z907⟩,⟨(R Z1628 u24 24),Z5960,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2760 u56 56),Z7541,(R Z2760 u56 56),(R Z2760 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1170 u24 24),(R (R Z5272 u100 100) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u39 Z1984 39),Z6428,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 (R u108 Z3081 108) 124)⟩,⟨⟨(R u39 Z320 39),Z4479,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1364,(R Z5471 u100 100),Z1364,Z1364⟩,⟨(R u45 Z2334 45),Z6745,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3326⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4732,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1498 93),(R Z5700 u112 112),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2558 113),Z7007,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3585⟩,⟨⟨Z967,(R Z5159 u107 107),Z967,Z967⟩,⟨Z1730,Z6032,Z1730,Z1730⟩,⟨Z2802,Z7606,Z2802,Z2802⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1232 88),(R Z5335 u112 112),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u39 (R u8 Z2037 8) 39),Z6536,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u16 (R u8 Z368 8) 16),(R Z4532 u107 107),(R u16 (R u8 Z368 8) 16),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1407,Z5530,Z1407,Z1407⟩,⟨(R u45 Z2394 45),Z6810,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3427⟩,⟨⟨(R Z720 u80 80),(R Z5078 u100 100),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1530 93),(R Z5737 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2614 113),Z7124,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3642⟩,⟨⟨Z999,(R Z5198 u100 100),Z999,Z999⟩,⟨(R (R Z1817 u103 103) u107 107),Z6088,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2874 120),Z7735,(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z3855⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4305,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1304,(R Z5373 u100 100),Z1304,Z1304⟩,⟨Z2203,Z6592,Z2203,Z2203⟩,Z3216⟩,⟨⟨(R Z480 u12 12),(R Z4595 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1445 76),(R Z5580 u112 112),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u113 Z2506 113),Z6848,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨(R u16 (R u8 Z791 8) 16),Z5102,(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u29 Z1567 29),(R (R Z5802 u107 107) u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2682 49),Z7493,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3688⟩,⟨⟨(R u88 Z1032 88),Z5221,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),Z6164,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2928 113),Z7810,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4124,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u93 Z1070 93),(R Z5230 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1930,Z6204,Z1930,Z1930⟩,Z2952⟩,⟨⟨(R u65 Z221 65),(R Z4332 u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1316,(R Z5381 u100 100),Z1316,Z1316⟩,⟨(R Z2212 u44 44),Z6612,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3235⟩,⟨⟨(R u76 Z499 76),(R Z4604 u112 112),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u76 Z1451 76),(R Z5603 u112 112),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3508⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5110 u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1582 93),(R (R Z5845 u106 106) u112 112),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2719 113),Z7513,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4171 u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1133 88),Z5256,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1964,Z6357,Z1964,Z1964⟩,Z3017⟩,⟨⟨Z293,Z4427,Z293,Z293⟩,⟨Z1348,(R Z5447 u106 106),Z1348,Z1348⟩,⟨(R u109 Z2317 109),Z6684,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z555,(R Z4687 u107 107),Z555,Z555⟩,⟨(R u29 Z1483 29),Z5661,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2530 49),Z6958,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3566⟩,⟨⟨Z927,Z5137,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5988,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u120 Z2771 120),Z7554,(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4211,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1179 88),(R (R Z5292 u106 106) u107 107),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R u39 Z1998 39),Z6493,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u124 (R u108 Z3092 108) 124)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4496 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1381,(R Z5493 u106 106),Z1381,Z1381⟩,⟨(R u45 Z2339 45),Z6770,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5061,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z5712 u100 100) u112 112),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2579 49),Z7025,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3595⟩,⟨⟨Z983,(R Z5176 u106 106),Z983,Z983⟩,⟨(R Z1761 u100 100),Z6047,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u120 Z2815 120),Z7625,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4269,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R Z5353 u100 100),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),Z6556,(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u103 103) u112 112)⟩,Z3175⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,(R Z5537 u112 112),Z1412,Z1412⟩,⟨(R u109 Z2424 109),Z6829,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3456⟩,⟨⟨Z750,Z5087,Z750,Z750⟩,⟨(R u93 Z1535 93),(R Z5746 u112 112),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2628,Z7148,Z2628,Z2628⟩,Z3654⟩,⟨⟨(R Z1010 u24 24),Z5207,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1825,Z6108,Z1825,Z1825⟩,⟨(R u120 Z2880 120),Z7758,(R u120 Z2880 120),(R u120 Z2880 120)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4143,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1083 93),Z5236,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1941,Z6244,Z1941,Z1941⟩,Z2965⟩,⟨⟨(R u65 Z233 65),(R Z4351 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R (R Z5403 u107 107) u112 112),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z6624,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3260⟩,⟨⟨Z528,(R (R Z4651 u106 106) u107 107),Z528,Z528⟩,⟨(R u124 (R u76 Z1455 76) 124),(R (R Z5612 u100 100) u112 112),(R u124 (R u76 Z1455 76) 124),(R u124 (R u76 Z1455 76) 124)⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3530⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5116,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1592 93),(R (R Z5856 u107 107) u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2742,Z7519,Z2742,Z2742⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4186,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1138,(R Z5261 u106 106),Z1138,Z1138⟩,⟨Z1971,Z6405,Z1971,Z1971⟩,(R u124 Z3026 124)⟩,⟨⟨(R Z297 u72 72),(R Z4448 u107 107),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1355,Z5455,Z1355,Z1355⟩,⟨(R u109 Z2325 109),Z6704,(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u124 Z3303 124)⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4702 u112 112),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨(R u93 Z1488 93),(R Z5675 u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2551 113),Z6984,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3572⟩,⟨⟨Z933,(R Z5142 u107 107),Z933,Z933⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6008,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2775 120),Z7580,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4228 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1184 88),(R Z5302 u107 107),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u39 Z2002 39),Z6512,(R u39 Z2002 39),(R u39 Z2002 39)⟩,(R u124 (R u108 Z3098 108) 124)⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4519,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1388,Z5508,Z1388,Z1388⟩,⟨(R (R Z2381 u106 106) u112 112),Z6798,(R (R Z2381 u106 106) u112 112),(R (R Z2381 u106 106) u112 112)⟩,Z3366⟩,⟨⟨Z671,(R Z5066 u106 106),Z671,Z671⟩,⟨(R u29 Z1507 29),(R Z5719 u107 107),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2591 49),Z7082,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3619⟩,⟨⟨Z988,(R Z5182 u107 107),Z988,Z988⟩,⟨(R u39 Z1782 39),Z6059,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u120 Z2822 120),Z7699,(R u120 Z2822 120),(R u120 Z2822 120)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4276 u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1260 29),Z5361,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,Z6568,Z2156,Z2156⟩,Z3183⟩,⟨⟨Z455,Z4550,Z455,Z455⟩,⟨Z1418,(R Z5549 u100 100),Z1418,Z1418⟩,⟨(R u16 Z2455 16),Z6834,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3464⟩,⟨⟨(R Z773 u80 80),Z5091,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5760 u100 100),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2652 u60 60),Z7207,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3675⟩,⟨⟨(R u88 Z1021 88),Z5211,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1834,Z6133,Z1834,Z1834⟩,⟨(R u120 (R u88 Z2885 88) 120),Z7773,(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4147,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1117 u24 24),(R Z5241 u107 107),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1947,Z6264,Z1947,Z1947⟩,(R u124 Z2976 124)⟩,⟨⟨(R u8 Z261 8),Z4378,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1332,Z5420,Z1332,Z1332⟩,⟨(R u45 Z2306 45),Z6664,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3267⟩,⟨⟨(R Z533 u12 12),(R (R Z4656 u106 106) u112 112),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1470 29),(R Z5636 u106 106),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2519 113),Z6903,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3536⟩,⟨⟨Z883,Z5125,Z883,Z883⟩,⟨Z1606,Z5922,Z1606,Z1606⟩,⟨(R Z2756 u56 56),Z7531,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4192,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1161,Z5267,Z1161,Z1161⟩,⟨Z1975,Z6412,Z1975,Z1975⟩,(R u124 Z3034 124)⟩,⟨⟨(R u8 Z308 8),Z4468,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1359,Z5462,Z1359,Z1359⟩,⟨(R u45 Z2331 45),Z6729,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3319⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4707 u112 112),(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u93 Z1493 93),(R Z5691 u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2555 113),Z6996,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3578⟩,⟨⟨Z959,(R Z5148 u100 100),Z959,Z959⟩,⟨Z1712,Z6020,Z1712,Z1712⟩,⟨Z2785,Z7586,Z2785,Z2785⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4247,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,(R Z5317 u100 100),Z1200,Z1200⟩,⟨(R u39 Z2032 39),Z6528,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4528 u106 106),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1396,(R Z5522 u100 100),Z1396,Z1396⟩,⟨(R u45 Z2385 45),Z6805,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3418⟩,⟨⟨Z715,Z5072,Z715,Z715⟩,⟨(R u93 Z1527 93),(R (R Z5732 u106 106) u107 107),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2605 113),Z7096,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3635⟩,⟨⟨Z993,Z5193,Z993,Z993⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6072,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2867 120),Z7722,(R u120 Z2867 120),(R u120 Z2867 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4293 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1287 93),(R Z5368 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2160 u44 44),Z6584,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3208⟩,⟨⟨Z477,(R (R Z4572 u100 100) u112 112),Z477,Z477⟩,⟨Z1440,(R Z5570 u106 106),Z1440,Z1440⟩,⟨(R u49 Z2492 49),Z6840,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3488⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5097 u112 112),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u29 Z1564 29),(R (R Z5797 u106 106) u112 112),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2663 124),Z7323,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3682⟩,⟨⟨(R u88 Z1028 88),(R Z5216 u107 107),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z6152,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2916,Z7803,Z2916,Z2916⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4167 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1122 88),Z5247,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1956,Z6288,Z1956,Z1956⟩,(R Z2997 u106 106)⟩,⟨⟨Z281,(R Z4404 u112 112),Z281,Z281⟩,⟨Z1343,(R Z5438 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2313 109),Z6680,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R (R Z3290 u56 56) u60 60)⟩,⟨⟨(R u76 Z543 76),(R Z4672 u106 106),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1477 29),Z5652,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2524 49),Z6948,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨Z920,(R Z5131 u106 106),Z920,Z920⟩,⟨(R u88 Z1637 88),Z5964,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u120 Z2762 120),Z7542,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4203,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1171 u24 24),(R Z5275 u100 100),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z1987 39),Z6432,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 (R u108 Z3084 108) 124)⟩,⟨⟨Z340,(R Z4488 u106 106),Z340,Z340⟩,⟨Z1368,(R Z5476 u112 112),Z1368,Z1368⟩,⟨(R u45 Z2335 45),Z6746,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3333⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5057,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1499 93),(R Z5701 u112 112),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2575,Z7008,Z2575,Z2575⟩,Z3589⟩,⟨⟨Z970,(R Z5160 u112 112),Z970,Z970⟩,⟨Z1735,Z6036,Z1735,Z1735⟩,⟨(R u39 Z2803 39),Z7611,(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4253,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R Z5342 u100 100),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨(R u39 (R u8 Z2039 8) 39),Z6540,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4533 u112 112),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1408,Z5531,Z1408,Z1408⟩,⟨(R u45 Z2395 45),Z6812,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3451⟩,⟨⟨(R Z721 u80 80),Z5079,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z5738 u107 107) u112 112),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2615 113),Z7127,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3644⟩,⟨⟨Z1003,(R Z5201 u106 106),Z1003,Z1003⟩,⟨Z1819,Z6089,Z1819,Z1819⟩,⟨(R u120 (R u88 Z2875 88) 120),Z7740,(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩,Z3856⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z4308,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1307,(R (R Z5375 u100 100) u106 106),Z1307,Z1307⟩,⟨Z2205,Z6596,Z2205,Z2205⟩,Z3228⟩,⟨⟨(R u76 Z486 76),(R Z4596 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u124 Z1446 124),Z5586,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3500⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5103,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u29 Z1568 29),(R Z5809 u112 112),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2687 49),Z7495,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3707⟩,⟨⟨(R u88 Z1034 88),Z5222,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u109 Z1905 109),Z6167,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2933 113),Z7811,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4130,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u93 Z1076 93),Z5233,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1936,Z6212,Z1936,Z1936⟩,Z2956⟩,⟨⟨(R u65 Z226 65),(R Z4343 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1321,(R Z5383 u106 106),Z1321,Z1321⟩,⟨(R Z2214 u44 44),Z6616,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3237⟩,⟨⟨Z502,Z4615,Z502,Z502⟩,⟨(R u124 Z1452 124),Z5606,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2512 113),Z6860,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3510⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5113,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1583 93),(R (R Z5846 u106 106) u112 112),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2720 113),Z7514,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3715⟩⟩,⟨⟨⟨Z35,(R Z4172 u112 112),Z35,Z35⟩,⟨(R u88 Z1134 88),Z5257,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1965,Z6359,Z1965,Z1965⟩,Z3018⟩,⟨⟨(R Z294 u72 72),Z4428,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1350,(R Z5449 u112 112),Z1350,Z1350⟩,⟨(R u109 Z2318 109),Z6688,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u124 Z3297 124)⟩,⟨⟨(R Z564 u107 107),(R Z4688 u107 107),(R Z564 u107 107),(R Z564 u107 107)⟩,⟨(R u93 Z1484 93),Z5662,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2531 49),Z6960,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3568⟩,⟨⟨Z930,(R Z5138 u100 100),Z930,Z930⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5992,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u120 Z2772 120),Z7556,(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4212,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1180 88),(R (R Z5293 u106 106) u112 112),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u39 Z1999 39),Z6496,(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u124 (R u108 Z3094 108) 124)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4508,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1382,(R (R Z5494 u107 107) u112 112),Z1382,Z1382⟩,⟨(R u109 Z2363 109),Z6793,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5062,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1504 29),(R Z5715 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2587 49),Z7029,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3613⟩,⟨⟨Z984,(R Z5177 u106 106),Z984,Z984⟩,⟨(R (R Z1762 u100 100) u106 106),Z6049,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u120 Z2817 120),Z7688,(R u120 Z2817 120),(R u120 Z2817 120)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4270,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z5354,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,⟨(R u45 Z2084 45),Z6557,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3176⟩,⟨⟨(R u65 Z440 65),Z4547,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1413,Z5540,Z1413,Z1413⟩,⟨(R (R (R Z2433 u103 103) u107 107) u112 112),Z6830,(R (R (R Z2433 u103 103) u107 107) u112 112),(R (R (R Z2433 u103 103) u107 107) u112 112)⟩,Z3460⟩,⟨⟨Z767,Z5088,Z767,Z767⟩,⟨(R u93 Z1536 93),Z5752,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2649 u56 56) u60 60),Z7150,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3671⟩,⟨⟨(R u88 Z1016 88),Z5208,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1828,Z6120,Z1828,Z1828⟩,⟨(R u120 (R u88 Z2881 88) 120),Z7761,(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4144,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1091,(R Z5237 u100 100),Z1091,Z1091⟩,⟨Z1943,Z6252,Z1943,Z1943⟩,Z2966⟩,⟨⟨Z244,(R Z4352 u112 112),Z244,Z244⟩,⟨Z1328,(R Z5410 u112 112),Z1328,Z1328⟩,⟨(R u45 Z2300 45),Z6628,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3261⟩,⟨⟨Z530,(R (R Z4652 u106 106) u107 107),Z530,Z530⟩,⟨(R u124 (R u76 Z1458 76) 124),(R Z5618 u106 106),(R u124 (R u76 Z1458 76) 124),(R u124 (R u76 Z1458 76) 124)⟩,⟨(R u113 Z2516 113),Z6871,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3531⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1593 93),(R Z5868 u112 112),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2743,Z7520,Z2743,Z2743⟩,Z3721⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4187,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1140,(R Z5262 u107 107),Z1140,Z1140⟩,⟨Z1972,Z6407,Z1972,Z1972⟩,(R u124 Z3029 124)⟩,⟨⟨(R Z299 u72 72),(R Z4450 u112 112),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1356,(R Z5457 u106 106),Z1356,Z1356⟩,⟨(R u109 Z2328 109),Z6714,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u76 Z599 76),(R Z4703 u112 112),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1489 93),Z5678,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2552 113),Z6989,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3574⟩,⟨⟨Z934,(R Z5143 u112 112),Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6012,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2777,Z7582,Z2777,Z2777⟩,Z3765⟩⟩,⟨⟨⟨Z88,(R Z4234 u112 112),Z88,Z88⟩,⟨Z1186,(R Z5305 u112 112),Z1186,Z1186⟩,⟨(R u39 Z2003 39),Z6516,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u8 Z357 8),Z4520,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1391,Z5510,Z1391,Z1391⟩,⟨Z2382,Z6800,Z2382,Z2382⟩,Z3392⟩,⟨⟨(R u16 Z682 16),(R Z5067 u107 107),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1508 29),(R Z5720 u112 112),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2602 113),Z7086,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3620⟩,⟨⟨Z989,(R Z5185 u112 112),Z989,Z989⟩,⟨(R u39 Z1783 39),Z6060,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨Z2828,Z7702,Z2828,Z2828⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4277,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1261 29),Z5362,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2157 u44 44),Z6569,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3205⟩,⟨⟨Z459,Z4551,Z459,Z459⟩,⟨Z1424,(R Z5554 u112 112),Z1424,Z1424⟩,⟨(R Z2456 u44 44),Z6836,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3465⟩,⟨⟨(R Z774 u80 80),Z5093,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5781 u100 100) u112 112),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2653 u56 56) u60 60),Z7240,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3677⟩,⟨⟨(R u88 Z1022 88),(R Z5212 u100 100),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1837,Z6136,Z1837,Z1837⟩,⟨(R u120 (R u88 Z2886 88) 120),Z7775,(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4148,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1118 u24 24),(R Z5242 u112 112),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1948,Z6272,Z1948,Z1948⟩,(R u124 Z2983 124)⟩,⟨⟨(R u8 Z262 8),(R Z4395 u106 106),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1335,(R Z5426 u112 112),Z1335,Z1335⟩,⟨(R u45 Z2308 45),Z6668,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3268⟩,⟨⟨(R Z536 u12 12),(R Z4667 u106 106),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1471 29),(R (R Z5638 u107 107) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2521 113),Z6906,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3538⟩,⟨⟨Z894,Z5126,Z894,Z894⟩,⟨(R u16 Z1616 16),Z5942,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R Z2757 u56 56),Z7538,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1167,(R Z5268 u100 100),Z1167,Z1167⟩,⟨Z1976,Z6416,Z1976,Z1976⟩,(R Z3051 u107 107)⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z4470,(R u39 (R u8 Z309 8) 39),(R u39 (R u8 Z309 8) 39)⟩,⟨Z1360,Z5463,Z1360,Z1360⟩,⟨(R u45 Z2332 45),Z6735,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3320⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4708 u112 112),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u93 Z1495 93),(R (R Z5693 u107 107) u112 112),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2556 113),Z6999,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3579⟩,⟨⟨Z960,(R (R Z5152 u100 100) u112 112),Z960,Z960⟩,⟨Z1723,Z6024,Z1723,Z1723⟩,⟨Z2787,Z7587,Z2787,Z2787⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4248,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1229 88),Z5318,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u39 (R u8 Z2034 8) 39),Z6532,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4530 u107 107),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1402,(R Z5526 u107 107),Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z6807,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3422⟩,⟨⟨(R Z718 u80 80),Z5075,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5733 u106 106) u112 112),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2612 113),Z7098,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3639⟩,⟨⟨Z997,Z5196,Z997,Z997⟩,⟨(R (R Z1814 u100 100) u103 103),Z6080,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 (R u88 Z2870 88) 120),Z7725,(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,Z3850⟩⟩,⟨⟨⟨Z141,(R Z4294 u112 112),Z141,Z141⟩,⟨(R u93 Z1292 93),Z5371,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2161,Z6588,Z2161,Z2161⟩,Z3209⟩,⟨⟨Z478,(R Z4584 u100 100),Z478,Z478⟩,⟨(R u76 Z1442 76),(R (R Z5572 u107 107) u112 112),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u49 Z2496 49),Z6842,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3489⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5100,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u29 Z1565 29),(R Z5800 u106 106),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 (R u120 Z2665 120) 124),Z7390,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩,Z3684⟩,⟨⟨Z1029,(R Z5217 u112 112),Z1029,Z1029⟩,⟨(R u45 Z1879 45),Z6156,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2921 113),Z7805,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4168 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1124 88),(R Z5248 u100 100),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1960,Z6291,Z1960,Z1960⟩,Z2999⟩,⟨⟨Z282,Z4422,Z282,Z282⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨(R u109 Z2314 109),Z6681,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u124 Z3291 124)⟩,⟨⟨(R u76 Z544 76),(R (R Z4674 u107 107) u112 112),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1478 29),Z5654,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2525 49),Z6949,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3543⟩,⟨⟨Z923,(R Z5132 u107 107),Z923,Z923⟩,⟨(R u88 Z1641 88),Z5968,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u120 Z2763 120),Z7543,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4204,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1172 u24 24),(R Z5276 u100 100),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z1989 39),Z6436,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 (R u108 Z3086 108) 124)⟩,⟨⟨Z343,(R Z4491 u107 107),Z343,Z343⟩,⟨Z1369,Z5479,Z1369,Z1369⟩,⟨(R u45 Z2336 45),Z6747,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5058,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1500,Z5707,Z1500,Z1500⟩,⟨(R u49 Z2576 49),Z7010,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3591⟩,⟨⟨Z971,Z5163,Z971,Z971⟩,⟨Z1736,Z6037,Z1736,Z1736⟩,⟨Z2805,Z7618,Z2805,Z2805⟩,Z3797⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4256,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5343,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨(R u8 Z2043 8),Z6545,(R u8 Z2043 8),(R u8 Z2043 8)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4534 u112 112),(R (R u8 Z376 8) u24 24),(R (R u8 Z376 8) u24 24)⟩,⟨Z1409,Z5533,Z1409,Z1409⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6813,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3452⟩,⟨⟨Z722,(R Z5082 u107 107),Z722,Z722⟩,⟨(R u93 Z1532 93),(R Z5741 u107 107),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2616 113),Z7137,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩,⟨⟨Z1004,(R Z5202 u107 107),Z1004,Z1004⟩,⟨Z1821,Z6092,Z1821,Z1821⟩,⟨(R u120 (R u88 Z2876 88) 120),Z7742,(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,Z3861⟩⟩,⟨⟨⟨Z194,Z4309,Z194,Z194⟩,⟨Z1309,(R (R Z5376 u100 100) u107 107),Z1309,Z1309⟩,⟨Z2209,Z6597,Z2209,Z2209⟩,Z3229⟩,⟨⟨(R u76 Z488 76),(R Z4599 u107 107),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u76 Z1447 76),(R Z5593 u112 112),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u113 Z2508 113),Z6854,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3503⟩,⟨⟨(R u16 Z793 16),Z5104,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1569 29),(R Z5810 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2708 113),Z7496,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3708⟩,⟨⟨Z1039,Z5224,Z1039,Z1039⟩,⟨(R u109 Z1906 109),Z6184,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2934 113),Z7835,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z3892⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24501 ok24501)
