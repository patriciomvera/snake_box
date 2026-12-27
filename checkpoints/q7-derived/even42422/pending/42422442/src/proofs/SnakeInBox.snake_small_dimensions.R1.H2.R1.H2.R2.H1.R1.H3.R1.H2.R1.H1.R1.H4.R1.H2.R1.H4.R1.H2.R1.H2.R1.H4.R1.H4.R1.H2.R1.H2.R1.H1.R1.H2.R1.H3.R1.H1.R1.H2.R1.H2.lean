import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s32505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440973) (lf 135253218344992) (lf 57349)) (node (lf 1400995) (lf 10469621788) (lf 1400995) (lf 1400995)) (node (lf 869299194305118384) (lf 117653516173352) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 134154378502224) (lf 1892547) (lf 1892547))) (node (node (lf 1122313) (lf 13087506460) (lf 1107999870696423492) (lf 1122313)) (node (lf 130304007577741) (lf 12214403126) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947084) (lf 954868679756595264) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091565) (lf 118759604944904) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 12013707411) (lf 85766739353628) (lf 12013707411) (lf 12013707411)) (node (lf 131954281685164) (lf 6420241640352802766872) (lf 131954281685164) (lf 131954281685164)) (node (lf 1531274456545656852) (lf 1062934733606715404) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 1112522164304265398) (lf 7305703363693911605260) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 18143619751945) (lf 1135006070465912884) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565532881048) (lf 963856087936204828) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810587) (lf 16509788192) (lf 1810587) (lf 1810587)) (node (lf 3359007) (lf 7674584206371291693076) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335435) (lf 3359063) (lf 1098969579549671460) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 117658348077086) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 1080958476085690412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676901) (lf 6493884492663606050824) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 13087719478) (lf 1071986468182671468) (lf 1006739467)) (node (lf 25841409253391) (lf 639048) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707854109071898083468) (lf 1135024762163740744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194287) (lf 1062968268442927112) (lf 16175194287) (lf 16175194287))) (node (node (lf 99516339658901) (lf 918821190502998046) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 864774696573861912) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 882783600545136654) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 15973728446) (lf 8707800028486463782924) (lf 15973728446) (lf 15973728446))) (node (node (lf 972878684850667656) (lf 117653516124227) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564843) (lf 6641602572536254922782) (lf 1564843) (lf 1564843)) (node (lf 8389369933) (lf 891803996086911014) (lf 8389369933) (lf 8389369933)) (node (lf 3326247) (lf 747680004065984534) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 1107999868548939812) (lf 9463472261)) (node (lf 3288670245) (lf 98967589650476) (lf 3288670245) (lf 3288670245)) (node (lf 117661100425350) (lf 864786791201767470) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577781927) (lf 828744803935240200) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049483) (lf 15033172035) (lf 95118293049483) (lf 95118293049483)) (node (lf 131404458746023) (lf 16912449614) (lf 131404458746023) (lf 131404458746023)) (node (lf 44535523156041) (lf 16510050427) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107217) (lf 675616912067182604) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47830836387863) (lf 123156241842216) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 7084261378811794538524) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441649815) (lf 118757658886164) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 1071934784021987342) (lf 3293443) (lf 3293443))) (node (node (lf 990878240020267148) (lf 1080980466318344259) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 7527136360068471586846) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 135251742646320) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 1062968269382451222) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3449251) (lf 1071975470382039088) (lf 1543626759)) (node (lf 59926672416805) (lf 11677581358) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 9298023803242437673012) (lf 5302231115) (lf 5302231115)) (node (lf 62129722466349) (lf 7674584199774221926408) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9961448981879698046982) (lf 89620398800920) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 62125695672361) (lf 8855139800492854706200) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728595) (lf 134150821576712) (lf 1728595) (lf 1728595)) (node (lf 139104664576213) (lf 7231862344203410636812) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488019) (lf 1135014320024813612) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968418983) (lf 8855220867485170778140) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311374647448) (lf 96767425511456) (lf 119311374647448) (lf 119311374647448)) (node (lf 3162383) (lf 972886380693209102) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459918) (lf 112160387203096) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228243487) (lf 918828887084204072) (lf 4228243487) (lf 4228243487)) (node (lf 1013431976714764496) (lf 118760410406980) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375425) (lf 107764488110112) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3359055) (lf 134154377887776) (lf 155659)) (node (lf 88255274378863047984037892) (lf 131951865233436) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624272048) (lf 6641611587432091074604) (lf 106115624272048) (lf 106115624272048)) (node (lf 1990851) (lf 16510550171) (lf 1990851) (lf 1990851))) (node (node (lf 9740061028098481635332) (lf 1335336) (lf 1108015263859441732) (lf 9740061028098481635332)) (node (lf 6936768500368374268044) (lf 123157516910646) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 112713566560397) (lf 8855392024062220468288) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127393965) (lf 7674728314962298044424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 85767142006812) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7717953587) (lf 8855211858086892765208) (lf 7717953587) (lf 7717953587)) (node (lf 134704470319301) (lf 135250333237260) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 882806691430170636) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 918839882200670272) (lf 84122774184073) (lf 84122774184073)) (node (lf 1007677) (lf 8855355975473992138780) (lf 1007677) (lf 1007677)) (node (lf 1728715) (lf 101166076878884) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 118759605043220) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 1098975077107892260) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 11543085096) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1026937276964839618) (lf 8855401020266358947884) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1099008066820014244) (lf 8707493781512778776584) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 13624254603) (lf 1335368) (lf 135256306712684) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 16107044936) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 61028197556295) (lf 8855392030659290234956) (lf 61028197556295) (lf 61028197556295)) (node (lf 1974385) (lf 1108015259832909832) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 963857187447791646) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 9298023787849274884120) (lf 134702322573461) (lf 134702322573461)) (node (lf 47834326425623) (lf 1062934733740933134) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024065) (lf 1108015260101345292) (lf 1024065) (lf 1024065))) (node (node (lf 1286299) (lf 963882476215304259) (lf 1286299) (lf 1286299)) (node (lf 1400987) (lf 7084333437505344225310) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 1071947981182058534) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 118757322391574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000375941) (lf 3342691) (lf 1098975077242109990) (lf 10000375941)) (node (lf 3154485291) (lf 112161729380396) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 9298023799943902789678) (lf 44535120453701) (lf 44535120453701)) (node (lf 598057) (lf 738665108095631368) (lf 598057) (lf 598057))) (node (node (lf 112711552835717) (lf 16107724912) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781442908838841073806) (lf 138552693194836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434569) (lf 698140414741495816) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507124990160) (lf 101164465258508) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 47832447049751) (lf 783720896249823267) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437260579116744491030) (lf 9297870667660967264284) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804653068487) (lf 82471626735638) (lf 135804653068487) (lf 135804653068487)) (node (lf 3482023) (lf 7674584203072756809742) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 1135030259721961539) (lf 1302559) (lf 1302559)) (node (lf 12685058221) (lf 9298023791147809767454) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 114361558589520) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 1108015260772433942) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3391869) (lf 118760410644548) (lf 4765048839)) (node (lf 90673421238059478307651620) (lf 131953073193006) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13758980235) (lf 8855355988668131672116) (lf 13758980235) (lf 13758980235)) (node (lf 110016824881924623630434348) (lf 6494001586253917896712) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 96217938911367) (lf 954846689523949592) (lf 96217938911367) (lf 96217938911367)) (node (lf 11216124826914795126824) (lf 7084261376612771282968) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 14295916691) (lf 698140415009931276) (lf 14295916691) (lf 14295916691)) (node (lf 139104664330421) (lf 8781388846397831544844) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171532423) (lf 918841538044854318) (lf 118208171532423) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 810733700068573212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761939) (lf 107762541953056) (lf 761939) (lf 761939)) (node (lf 3211543) (lf 1071975468100337678) (lf 3211543) (lf 3211543))) (node (node (lf 35736342749209) (lf 123155503644696) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581247) (lf 100060793061416) (lf 1581247) (lf 1581247)) (node (lf 123709958062288) (lf 134153573195844) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227973) (lf 129754720993312) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 16510550048) (lf 1204357)) (node (lf 810742502000967812) (lf 95668115193886) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 6715425585324827770924) (lf 614467) (lf 614467)) (node (lf 893029) (lf 135255769178220) (lf 893029) (lf 893029))) (node (node (lf 9740205152083657170950) (lf 13087637548) (lf 1107999870830641222) (lf 9740205152083657170950)) (node (lf 8707709974640019669132) (lf 112163071557696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 8855446067257749012544) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298240007368015970476) (lf 7674737322161552801800) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 46731190542357) (lf 1080949679992627228) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388627) (lf 7822203197156533583896) (lf 12282388627) (lf 12282388627)) (node (lf 121510599237781) (lf 78073580224526) (lf 121510599237781) (lf 121510599237781)) (node (lf 139104597409980) (lf 135252279394316) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 119307280507017) (lf 963875879145463872) (lf 119307280507017) (lf 119307280507017)) (node (lf 417835) (lf 8855401011470265925660) (lf 417835) (lf 417835)) (node (lf 1810525) (lf 118758262923300) (lf 1810525) (lf 1810525)) (node (lf 3195173) (lf 972886381095862292) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 1062950678135930916) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 13690830888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 7527082325669036064814) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843815) (lf 6124958618387998687240) (lf 843815) (lf 843815))) (node (node (lf 1155085) (lf 13691543628) (lf 1155085) (lf 1155085)) (node (lf 97318524510375) (lf 117661435084876) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 1135039055815114830) (lf 61028197523471) (lf 61028197523471)) (node (lf 7584211025) (lf 6124958620587021942796) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309074) (lf 94568939094056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025317) (lf 1134990677303164952) (lf 134702591025317) (lf 134702591025317)) (node (lf 1540278906820018198) (lf 698140415546802196) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 925793) (lf 1098960781980123150) (lf 925793) (lf 925793))) (node (node (lf 1286173) (lf 1135019269370642508) (lf 1286173) (lf 1286173)) (node (lf 4362575917) (lf 810734799580200990) (lf 4362575917) (lf 4362575917)) (node (lf 16980353237) (lf 101166881923120) (lf 16980353237) (lf 16980353237)) (node (lf 3440943) (lf 135249996808214) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 134154915463206) (lf 13221666949)) (node (lf 11745452171) (lf 123156845821996) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 8855355985369596788782) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726091) (lf 882780298318970888) (lf 15906726091) (lf 15906726091))) (node (node (lf 918828891447050372) (lf 878287699444989976) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540220488) (lf 792718755695558664) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132506990543024) (lf 118756651302924) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 84023517546408279781031942) (lf 918828892922937388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1396149973036613654) (lf 918820090991149084) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 9076798002144061571222) (lf 101165472858134) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178761) (lf 972868788506902542) (lf 3178761) (lf 3178761))) (node (node (lf 86441664234464075638292494) (lf 86871619387416) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 16980091053) (lf 963857187447881758) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 130854233006190) (lf 14967038111) (lf 14967038111)) (node (lf 3506487) (lf 936838887815544864) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3506557) (lf 135255769415788) (lf 13355786375)) (node (lf 97318390292621) (lf 112162266251316) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057873069) (lf 828759097586614280) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95668115988618) (lf 711654507528044572) (lf 95668115988618) (lf 95668115988618)) (node (lf 132503030849709) (lf 7822131139562495524888) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 792718755963994124) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 7231871351402665394188) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7895918115861830975622) (lf 1135014320159031342) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651826838) (lf 864776895194464284) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1007711) (lf 108859906113568) (lf 1007711) (lf 1007711)) (node (lf 3424537) (lf 828744804740546580) (lf 3424537) (lf 3424537))) (node (node (lf 53328528777241) (lf 10469310492) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819226783) (lf 112155286896680) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1062958374113345606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3211591) (lf 936856480001851424) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 6494001601647080685604) (lf 1204359)) (node (lf 8412526040113556504708) (lf 10603790366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 7084369473998944649260) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 16510779547) (lf 7315693605) (lf 7315693605))) (node (node (lf 9195012228) (lf 12080930868) (lf 1108015263993659462) (lf 9195012228)) (node (lf 26941189349391) (lf 123158187999296) (lf 26941189349391) (lf 26941189349391)) (node (lf 8117504253868195217548) (lf 138546787237960) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856700463) (lf 972891877848776712) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 86321931657363) (lf 878296495940796446) (lf 86321931657363) (lf 86321931657363)) (node (lf 11363464594523139899412) (lf 810731500642664472) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 134705007206597) (lf 747675611723776014) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577847519) (lf 1098986070613721100) (lf 16577847519) (lf 16577847519))) (node (node (lf 119309428007061) (lf 1135012667535679552) (lf 119309428007061) (lf 119309428007061)) (node (lf 1548467) (lf 86866250760222) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 135250937339940) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 1062968269248233492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 972886382169604132) (lf 4630618117)) (node (lf 26940786663433) (lf 15033172008) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834057990151) (lf 7084369475098456277038) (lf 47834057990151) (lf 47834057990151)) (node (lf 16577847527) (lf 828743704423596040) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217805837) (lf 1597518) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 14227767374) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465358) (lf 90170356359204) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584194609) (lf 8707502790911056789516) (lf 7584194609) (lf 7584194609))) (node (node (lf 1237015) (lf 4832387112) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 8855446045267516456984) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748119) (lf 882790749048438804) (lf 119311441748119) (lf 119311441748119)) (node (lf 3162371) (lf 891790796242812942) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 131948912164931) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8389107765) (lf 7527091324072197799966) (lf 8389107765) (lf 8389107765)) (node (lf 16980353181) (lf 118759068229680) (lf 16980353181) (lf 16980353181)) (node (lf 3211569) (lf 7305703369191469744150) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1006706695) (lf 3244399) (lf 1062950678941237296) (lf 1006706695)) (node (lf 26941055131685) (lf 100067235512366) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899512329) (lf 7527136372163099492404) (lf 4899512329) (lf 4899512329)) (node (lf 1071986469458493610) (lf 1062924286098145288) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1171471) (lf 89620398538776) (lf 1171471) (lf 1171471)) (node (lf 35737416622121) (lf 6346382606463792283672) (lf 35737416622121) (lf 35737416622121)) (node (lf 16107839692) (lf 936833943771676680) (lf 16107839692) (lf 16107839692)) (node (lf 16443662515) (lf 135249325719564) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171548823) (lf 107213927071788) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091751) (lf 774704903049543708) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441764505) (lf 118757658902550) (lf 119311441764505) (lf 119311441764505)) (node (lf 3326217) (lf 134152767782926) (lf 3326217) (lf 3326217))) (node (node (lf 105014031999119) (lf 98966247473176) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362592303) (lf 9298239963929923944478) (lf 4362592303) (lf 4362592303)) (node (lf 6510223393) (lf 891820486613844036) (lf 6510223393) (lf 6510223393)) (node (lf 3440955) (lf 135251070599200) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 10201096216) (lf 1098987173883461700) (lf 11208417415)) (node (lf 103915728511141) (lf 123157382692916) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458639373) (lf 7822338327135587500096) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 1098975075228844040) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1543675923) (lf 774708756574732316) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880044) (lf 774702701744554008) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544200348022960848916) (lf 891797947766325260) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577880247) (lf 8707610877302113878028) (lf 16577880247) (lf 16577880247))) (node (node (lf 1253401) (lf 954862082686738484) (lf 1253401) (lf 1253401)) (node (lf 106115288703129) (lf 7896071240443822080028) (lf 106115288703129) (lf 106115288703129)) (node (lf 104576584825608356753915930) (lf 130852286480416) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440925) (lf 118757188173844) (lf 3440925) (lf 3440925))) (node (node (lf 303139) (lf 100066027552796) (lf 303139) (lf 303139)) (node (lf 4362477601) (lf 123151745351720) (lf 4362477601) (lf 4362477601)) (node (lf 1876163) (lf 135253218779206) (lf 1876163) (lf 1876163)) (node (lf 3342663) (lf 936857579513495584) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3457357) (lf 118761215098912) (lf 90117)) (node (lf 1466531) (lf 116558702215196) (lf 1466531) (lf 1466531)) (node (lf 869299194305118384) (lf 1080980466318344232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 135253890130000) (lf 1892515) (lf 1892515))) (node (node (lf 40133852209159) (lf 10940039198) (lf 1062968272469459012) (lf 40133852209159)) (node (lf 103915460010125) (lf 112162400469046) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 963875879145553984) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057627309) (lf 1062950676256882696) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 14161191059) (lf 107212853280796) (lf 14161191059) (lf 14161191059)) (node (lf 1466419) (lf 6715389545532692463640) (lf 1466419) (lf 1466419)) (node (lf 119311307530437) (lf 1071941932861472780) (lf 119311307530437) (lf 119311307530437)) (node (lf 1024123) (lf 972874285930905612) (lf 1024123) (lf 1024123))) (node (node (lf 1261025489527685140) (lf 864791188510081078) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516157) (lf 1008892084880998428) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 747687708499165220) (lf 1827027) (lf 1827027)) (node (lf 3408159) (lf 972867689397911572) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3408215) (lf 828759099465662500) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 123155906297886) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 1135001672419442732) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443547845) (lf 7231754255613330292744) (lf 16443547845) (lf 16443547845))) (node (node (lf 80396297311661228071944203) (lf 12886237248) (lf 135255769677932) (lf 80396297311661228071944203)) (node (lf 34637770711055) (lf 14227767368) (lf 34637770711055) (lf 34637770711055)) (node (lf 61028331806791) (lf 1080987063388209224) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943791) (lf 1071975467697684488) (lf 16040943791) (lf 16040943791))) (node (node (lf 117108525703317) (lf 918841536971112478) (lf 117108525703317) (lf 117108525703317)) (node (lf 101716973740181) (lf 7822284261949826400280) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 891797947900542990) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135255903944894) (lf 1062968268711362572) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 1269787) (lf 138546787188803) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 7084324430306089467934) (lf 1564827) (lf 1564827)) (node (lf 6241755165) (lf 936839992360697894) (lf 6241755165) (lf 6241755165)) (node (lf 3375405) (lf 101165136347158) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 1108015261711958052) (lf 10000343173)) (node (lf 2751766537) (lf 100067101294636) (lf 2751766537) (lf 2751766537)) (node (lf 126457193447558) (lf 7822284274044454305838) (lf 126457193447558) (lf 126457193447558)) (node (lf 15503777959) (lf 972859992011096072) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093899) (lf 15033983072) (lf 112710479093899) (lf 112710479093899)) (node (lf 131403384938639) (lf 117661971955796) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 698134917183275016) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192107185) (lf 738667307118886924) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447000599) (lf 131952334995496) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 711654507863588892) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 1062934734143586324) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326211) (lf 135249459937294) (lf 3326211) (lf 3326211))) (node (node (lf 990895282651873428) (lf 1135023662652096579) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 864777995108745246) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 107764488822852) (lf 6376054863) (lf 6376054863)) (node (lf 3473717) (lf 1071975468637208598) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2617368583) (lf 3187075) (lf 1108015262517264432) (lf 2617368583)) (node (lf 59926672416781) (lf 116559910174766) (lf 59926672416781) (lf 59926672416781)) (node (lf 7181295691) (lf 98961281581108) (lf 7181295691) (lf 7181295691)) (node (lf 68726792429613) (lf 972867688592605192) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9961593105863866925062) (lf 107212584845336) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 62126769446957) (lf 711652306692849688) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839167571) (lf 135250333204488) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576181) (lf 7305649320498383061004) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 864786790463569966) (lf 118208171532435) (lf 118208171532435)) (node (lf 135801968418967) (lf 9297942725255005323292) (lf 135801968418967) (lf 135801968418967)) (node (lf 123159866687640) (lf 12349300768) (lf 123159866687640) (lf 123159866687640)) (node (lf 3211535) (lf 1098987170259582990) (lf 3211535) (lf 3211535))) (node (node (lf 18144022470681) (lf 10201186328) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953575607) (lf 94563234840616) (lf 12953575607) (lf 12953575607)) (node (lf 1013431976714764496) (lf 118760410144836) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408193) (lf 108863999754272) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 135253889515552) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 138548935098396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 106115490054320) (lf 6715398563727063498796) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990819) (lf 1071986464089030764) (lf 1990819) (lf 1990819))) (node (node (lf 9740205143286557491204) (lf 1597480) (lf 972891882009526342) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 131953610063926) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871693) (lf 9298113881832055013440) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298240007368016167116) (lf 972885280778911752) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 954848888547205148) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 6641611576436974796824) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 698139315632504846) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050138345532) (lf 891813890684928012) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 101715094462613) (lf 918841539252813888) (lf 101715094462613) (lf 101715094462613)) (node (lf 516147) (lf 1080949679992717340) (lf 516147) (lf 516147)) (node (lf 1728667) (lf 882795697320525860) (lf 1728667) (lf 1728667)) (node (lf 3522847) (lf 1062950677062189076) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3539287) (lf 891813892295540772) (lf 1089541)) (node (lf 1035927981531652258) (lf 11677319208) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 954875284410613892) (lf 9298239971626505338924) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1892455) (lf 1098955284019249160) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 589891) (lf 11476787339) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 16912449608) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 43435743043599) (lf 8855401037858544992332) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584211053) (lf 135256305893384) (lf 7584211053) (lf 7584211053))) (node (node (lf 117110136348821) (lf 1008893184392585246) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 954846689523990552) (lf 103916265447589) (lf 103916265447589)) (node (lf 1540282755446358086) (lf 1071941932995690510) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 8389533793) (lf 675618011578810382) (lf 8389533793) (lf 8389533793))) (node (node (lf 1302683) (lf 1080976068271767619) (lf 1302683) (lf 1302683)) (node (lf 855787295240175770) (lf 783713201815928862) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 16980386013) (lf 134151559929894) (lf 16980386013) (lf 16980386013)) (node (lf 3506477) (lf 1062931982679539734) (lf 3506477) (lf 3506477)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 118759605190694) (lf 11074117765)) (node (lf 11745468587) (lf 11543363628) (lf 11745468587) (lf 11745468587)) (node (lf 4899528773) (lf 954858784151896110) (lf 4899528773) (lf 4899528773)) (node (lf 13282160192310947151912) (lf 747672307484590088) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 112711552966797) (lf 16912769148) (lf 112711552966797) (lf 112711552966797)) (node (lf 8781505959783715651726) (lf 123159664394326) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 85221278220296) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990128) (lf 882782497342226444) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 84022336846697872777953286) (lf 783720904101576748) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1396149973036711974) (lf 774704900767809564) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 135804116066455) (lf 738675561106538518) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 972867688995258382) (lf 3514795) (lf 3514795))) (node (node (lf 18144022421519) (lf 1135039055815114819) (lf 18144022421519) (lf 18144022421519)) (node (lf 12685058205) (lf 1080950779504295966) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 114361558327376) (lf 1843423) (lf 1843423)) (node (lf 3408183) (lf 747687700647411744) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9597689991) (lf 3416479) (lf 936857586492899398) (lf 9597689991)) (node (lf 90673421238059478307651596) (lf 138550143057966) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1053954476615417994) (lf 1080962874132250676) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 110016824881924623227781164) (lf 828753600028393480) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 783713206178758790) (lf 963853888912908312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11216124835161333678120) (lf 711652308840333336) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16309215443) (lf 85221546655756) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 1098968478427414540) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118209782210711) (lf 107214061289518) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 7084369465202851627036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007709) (lf 107760394469408) (lf 1007709) (lf 1007709)) (node (lf 3277079) (lf 134154915266574) (lf 3277079) (lf 3277079))) (node (node (lf 53328528793625) (lf 131951596797976) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292335) (lf 1080963973643681832) (lf 12819292335) (lf 12819292335)) (node (lf 123709823844560) (lf 135253084823620) (lf 123709823844560) (lf 123709823844560)) (node (lf 3293509) (lf 16376070176) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 135255768793120) (lf 1335429)) (node (lf 1026919682631049378) (lf 98966650126366) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 7084360466799689891884) (lf 680003) (lf 680003)) (node (lf 827461) (lf 135255768916076) (lf 827461) (lf 827461))) (node (node (lf 9740205152083657170948) (lf 11678277678) (lf 1062968272603676742) (lf 9740205152083657170948)) (node (lf 8707709976289488437388) (lf 12885540928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323533) (lf 9298167925027583557696) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298226494919463764140) (lf 972886380290555912) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 1134992876326379548) (lf 46732801155093) (lf 46732801155093)) (node (lf 16308953267) (lf 7895990173451506008088) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771141) (lf 738675560569667598) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104597278908) (lf 7305793435686459179020) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 119309428007063) (lf 1008911876090257472) (lf 119309428007063) (lf 119309428007063)) (node (lf 1007667) (lf 9298239962830412316700) (lf 1007667) (lf 1007667)) (node (lf 6510321749) (lf 1062939682415673380) (lf 6510321749) (lf 6510321749)) (node (lf 3227941) (lf 8707754996888236507156) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 134152767963172) (lf 4630585349)) (node (lf 26940786663461) (lf 639016) (lf 26940786663461) (lf 26940786663461)) (node (lf 1630279) (lf 810743595673223214) (lf 1630279) (lf 1630279)) (node (lf 7449927751) (lf 6493893499862860808200) (lf 7449927751) (lf 7449927751))) (node (node (lf 24740957888523) (lf 13690830915) (lf 24740957888523) (lf 24740957888523)) (node (lf 97318524510351) (lf 123158993305676) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465414) (lf 9298239994716249522262) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584210993) (lf 7231763265011608305676) (lf 7584210993) (lf 7584210993))) (node (node (lf 7822230218758660702340) (lf 98966985670696) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025301) (lf 918817892102406168) (lf 134702591025301) (lf 134702591025301)) (node (lf 1540282755446259734) (lf 85222083526676) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 925761) (lf 747675606019473422) (lf 925761) (lf 925761))) (node (node (lf 18143888187405) (lf 116553870327875) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362575901) (lf 8855247890182446678046) (lf 4362575901) (lf 4362575901)) (node (lf 14832803997) (lf 882802294390292528) (lf 14832803997) (lf 14832803997)) (node (lf 3457327) (lf 7674584207470803320854) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 1108015261846175782) (lf 13221798021)) (node (lf 15772016811) (lf 131952938975276) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 9298077843139431333934) (lf 4899528713) (lf 4899528713)) (node (lf 15906726059) (lf 891787497707929608) (lf 15906726059) (lf 15906726059))) (node (node (lf 918828892453707914) (lf 711652308504789016) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 26941189365801) (lf 138553498501216) (lf 26941189365801) (lf 26941189365801)) (node (lf 12396716473473078755400) (lf 101165472743432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1990771) (lf 1062926485121400844) (lf 1990771) (lf 1990771))) (node (node (lf 87421443301523) (lf 918841537910636588) (lf 87421443301523) (lf 87421443301523)) (node (lf 101717107957927) (lf 85767141785628) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076770979996205891734) (lf 882790749182656534) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 972874286065123342) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614550798358) (lf 10200875032) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 16980091037) (lf 1080950779504345118) (lf 16980091037) (lf 16980091037)) (node (lf 1826975) (lf 16510288027) (lf 1826975) (lf 1826975)) (node (lf 3522871) (lf 135250936365088) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10134610055) (lf 3539325) (lf 7674737355146901635140) (lf 10134610055)) (node (lf 130304007577771) (lf 12080234548) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 864791189248278582) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127639757) (lf 7231916385199915925512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95668115988614) (lf 878288799225069596) (lf 95668115988614) (lf 95668115988614)) (node (lf 132504104607919) (lf 7895918115857467949080) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734814781461) (lf 792710508485935116) (lf 46734814781461) (lf 46734814781461)) (node (lf 1103514964915290292) (lf 7305658327697637818380) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551489900690) (lf 864790088998453300) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 106115288719541) (lf 7527136358968959959068) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 114359611818016) (lf 680011) (lf 680011)) (node (lf 3522841) (lf 972859992816402452) (lf 3522841) (lf 3522841))) (node (node (lf 53330676293661) (lf 94568469331996) (lf 53330676293661) (lf 53330676293661)) (node (lf 1564847) (lf 5235081256) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1071965573368102982) (lf 1892581) (lf 1892581)) (node (lf 3227975) (lf 118760409694240) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 828753601907441700) (lf 1335431)) (node (lf 1368103) (lf 112160789856286) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 7527136367765052981292) (lf 1728707) (lf 1728707)) (node (lf 6778560549) (lf 5239505895649074839560) (lf 6778560549) (lf 6778560549))) (node (node (lf 83572078723204) (lf 13087703092) (lf 1062968273274765392) (lf 83572078723204)) (node (lf 26941189316623) (lf 131954281152576) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707800064226900869260) (lf 1080980466318344264) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110620845065368920025317422) (lf 8707800026287440527368) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516339626131) (lf 783713201077731358) (lf 99516339626131) (lf 99516339626131)) (node (lf 1387141674136125476) (lf 7084369463003828371480) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 121510330671253) (lf 792718756098211854) (lf 121510330671253) (lf 121510330671253)) (node (lf 16510730462) (lf 972886380558991372) (lf 16510730462) (lf 16510730462))) (node (node (lf 119309428007049) (lf 10939383880) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548459) (lf 918821190502776862) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 792724804284579878) (lf 6241820749) (lf 6241820749)) (node (lf 3211559) (lf 134154915315732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 972891879727824932) (lf 2483200005)) (node (lf 3288670247) (lf 16107044904) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 7527091332868290822190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 972858892499451912) (lf 16040911047) (lf 16040911047))) (node (node (lf 9887652997285959254020) (lf 14227767363) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403519221927) (lf 14362001486) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364644900102929432590) (lf 96767426125872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 925777) (lf 1098956383799328780) (lf 925777) (lf 925777))) (node (node (lf 17044108140563) (lf 112163272884264) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 9298239960631389061144) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881991) (lf 882786899080019988) (lf 122610110881991) (lf 122610110881991)) (node (lf 3187075) (lf 936826793187606542) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 138546787237955) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4094009373) (lf 8855256897381701435422) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1062946279485440048) (lf 1826911) (lf 1826911)) (node (lf 3244337) (lf 972885281718435862) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1543577607) (lf 3285391) (lf 7305793455477668479024) (lf 1543577607)) (node (lf 24741897609229) (lf 105564793733166) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416009) (lf 864790089736650804) (lf 5436416009) (lf 5436416009)) (node (lf 1941613) (lf 135249057284104) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 83567380332568) (lf 43432789794827) (lf 43432789794827)) (node (lf 62125695688745) (lf 7084252369413516525592) (lf 62125695688745) (lf 62125695688745)) (node (lf 131956429430988) (lf 118757658787848) (lf 131956429430988) (lf 131956429430988)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615582834823) (lf 963864884029186092) (lf 100615582834823) (lf 100615582834823)) (node (lf 101717107859607) (lf 6715398554930970476572) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509721) (lf 1062934734277804054) (lf 123709622509721) (lf 123709622509721)) (node (lf 3457291) (lf 7305793436785970806798) (lf 3457291) (lf 3457291))) (node (node (lf 855771350710796430) (lf 100065759117336) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592287) (lf 783720896249823272) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600452128) (lf 936856480001851419) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3473723) (lf 118759067353120) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355901063) (lf 13087473688) (lf 1107994373138202692) (lf 13355901063)) (node (lf 97318390243469) (lf 131953475846196) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928551661581) (lf 7896125303430559924288) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 882806691161735176) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 864776894858919964) (lf 3422724115) (lf 3422724115)) (node (lf 131953275027628) (lf 783709901133512728) (lf 131953275027628) (lf 131953275027628)) (node (lf 1531274456545771540) (lf 936833944040112140) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 16577781975) (lf 8781397853597086302220) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143619768341) (lf 963869282075697204) (lf 18143619768341) (lf 18143619768341)) (node (lf 864792845495992472) (lf 8855301932278463594524) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1827037) (lf 16375832608) (lf 1827037) (lf 1827037)) (node (lf 3473693) (lf 1062930883167911956) (lf 3473693) (lf 3473693))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 11806208975238779502624) (lf 138546787188776) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876131) (lf 118761215713360) (lf 1876131) (lf 1876131)) (node (lf 3424585) (lf 118760543928352) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 1062963868517138464) (lf 155653)) (node (lf 29140078370853) (lf 117658213859356) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115624304824) (lf 1080987063388209192) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 129756868862060) (lf 1990891) (lf 1990891))) (node (node (lf 40133852209157) (lf 10603749406) (lf 134154915708996) (lf 40133852209157)) (node (lf 130304812884133) (lf 12214452278) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323595) (lf 1080969471202017344) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127590605) (lf 134152767733768) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12013723795) (lf 918820090991370268) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 7084324427007554584600) (lf 3691421747) (lf 3691421747)) (node (lf 134704738771155) (lf 134150821609484) (lf 134704738771155) (lf 134704738771155)) (node (lf 1007731) (lf 8707655913298387664908) (lf 1007731) (lf 1007731))) (node (node (lf 1261025489527685128) (lf 954863182198366262) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 499763) (lf 1134992876326420508) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 747687706351681572) (lf 1827019) (lf 1827019)) (node (lf 3440927) (lf 1098968478964285460) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3424599) (lf 7674638258362913259556) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 131951999451166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 918828887218683948) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443547813) (lf 7305541231908302716936) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 12885450816) (lf 16510779608) (lf 9597722763)) (node (lf 61026049777679) (lf 14362001480) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 1135030259721961544) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040911023) (lf 135254426845192) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136316053) (lf 86866653634590) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025331) (lf 7896071238244798824472) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 936833944174329870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1024113) (lf 134154915250188) (lf 1024113) (lf 1024113))) (node (node (lf 237595) (lf 112155421147203) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 7527046288075924013086) (lf 1466539) (lf 1466539)) (node (lf 8389369885) (lf 118758397141030) (lf 8389369885) (lf 8389369885)) (node (lf 3391789) (lf 882787994900365334) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 828759099599880230) (lf 11074084997)) (node (lf 3288670217) (lf 105564659515436) (lf 3288670217) (lf 3288670217)) (node (lf 1035945575395639430) (lf 7896071250339426730030) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 925769) (lf 8707538817509052563464) (lf 925769) (lf 925769))) (node (node (lf 95118293049477) (lf 16107462768) (lf 95118293049477) (lf 95118293049477)) (node (lf 7010555477762724118670) (lf 123159530176596) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 698136016694919176) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507191877809) (lf 747674506507845644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 47830836371475) (lf 131954482479144) (lf 47830836371475) (lf 47830836371475)) (node (lf 30239992635415) (lf 711654508266242076) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164807) (lf 1071941933398343700) (lf 135804116164807) (lf 135804116164807)) (node (lf 3350935) (lf 6125057700878335901710) (lf 3350935) (lf 3350935))) (node (node (lf 990895282651873420) (lf 1080981565829988419) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 7896071241543333707806) (lf 12953559197) (lf 12953559197)) (node (lf 6376054815) (lf 108864000450630) (lf 6376054815) (lf 6376054815)) (node (lf 3506485) (lf 134154915332118) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4764852231) (lf 3219847) (lf 891820490707484740) (lf 4764852231)) (node (lf 59926403915789) (lf 117659421818926) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 954862082686779444) (lf 5302214667) (lf 5302214667)) (node (lf 68726792233005) (lf 1098968478158979080) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9961593105864873598982) (lf 918841536568459288) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 62126769446953) (lf 6346391613663047041048) (lf 62126769446953) (lf 62126769446953)) (node (lf 14430150867) (lf 698136016963354636) (lf 14430150867) (lf 14430150867)) (node (lf 139104664461525) (lf 7674584201973245181964) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782145171) (lf 918829986595848227) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322663) (lf 7084360458003596869660) (lf 135802505322663) (lf 135802505322663)) (node (lf 123159866671256) (lf 12349038624) (lf 123159866671256) (lf 123159866671256)) (node (lf 3244303) (lf 8707800029585975410702) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749213) (lf 116558433779736) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575599) (lf 1135001672419213352) (lf 12953575599) (lf 12953575599)) (node (lf 123709958095064) (lf 1062957274601717828) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 114361557975072) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 129756868476960) (lf 1106053)) (node (lf 99517413499013) (lf 10603528222) (lf 99517413499013) (lf 99517413499013)) (node (lf 565315) (lf 7527055302971760164908) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 134156257550444) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9740205152082650513412) (lf 11544059948) (lf 8707800060372300988486) (lf 9740205152082650513412)) (node (lf 8707655931444491223180) (lf 138550679928886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301381) (lf 8855401031261475225664) (lf 121510062301381) (lf 121510062301381)) (node (lf 9298240007368016167084) (lf 8707745983091911983112) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 29139004465171) (lf 963856087936163868) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 6715398552731947221016) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237829) (lf 698140415144149006) (lf 121510599237829) (lf 121510599237829)) (node (lf 139104664527037) (lf 118759604977676) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 119307280507029) (lf 105558351306816) (lf 119307280507029) (lf 119307280507029)) (node (lf 516139) (lf 1134992876326469660) (lf 516139) (lf 516139)) (node (lf 1663131) (lf 891802896575283236) (lf 1663131) (lf 1663131)) (node (lf 3244321) (lf 134152767832084) (lf 3244321) (lf 3244321)))) (node (node (node (lf 872488965) (lf 3359067) (lf 936849888569327652) (lf 872488965)) (node (lf 1035923583015338118) (lf 12885426216) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878448541828) (lf 7084360467899201519662) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 909415) (lf 1107962483273990152) (lf 909415) (lf 909415))) (node (node (lf 13624270987) (lf 1597512) (lf 13624270987) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 13690847308) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 61029271330887) (lf 9298239989218691383372) (lf 61029271330887) (lf 61029271330887)) (node (lf 62129856946225) (lf 639588115048153100) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6641530511650192507012) (lf 1080950779504255006) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447573) (lf 1008889885857742872) (lf 103916265447573) (lf 103916265447573)) (node (lf 12617996332616565440534) (lf 134150821625870) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8389533761) (lf 6124994650483552600078) (lf 8389533761) (lf 8389533761))) (node (node (lf 1269907) (lf 1080976073842098252) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 9297942726354516951070) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 135251071557670) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 1071939182068498454) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221601413) (lf 3211625) (lf 1062968270456193062) (lf 13221601413)) (node (lf 11611234443) (lf 116559775957036) (lf 11611234443) (lf 11611234443)) (node (lf 40136939708425) (lf 1135002771931070510) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976939) (lf 792708304429383688) (lf 7449976939) (lf 7449976939))) (node (node (lf 774704907278172292) (lf 16912449603) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 131955757547606) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192781) (lf 738675560167014408) (lf 62128917192781) (lf 62128917192781)) (node (lf 1085498367919390896) (lf 891789696731185164) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517438318590189256710) (lf 783720897659125804) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1396149973036711958) (lf 783712100156768284) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 9076798002144061571270) (lf 747682760361295894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3547567) (lf 6494001589552452780046) (lf 3547567) (lf 3547567))) (node (node (lf 34636696838159) (lf 1135039060579942512) (lf 34636696838159) (lf 34636696838159)) (node (lf 16980091061) (lf 1134993975838048286) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 14497022107) (lf 15101321375) (lf 15101321375)) (node (lf 3424567) (lf 792723697592205344) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3441021) (lf 118760544862278) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 105565196386356) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1679437) (lf 1135006070466002996) (lf 1679437) (lf 1679437)) (node (lf 139104396091627) (lf 972868788104249352) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86871016292486) (lf 1080947480969371672) (lf 86871016292486) (lf 86871016292486)) (node (lf 11216124835161333661736) (lf 7526983234382605828120) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 1135041812513980628) (lf 6494001588452941152268) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 118209782145159) (lf 1080959575597277230) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653869361651925142) (lf 819740898920677404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778323) (lf 108856349032475) (lf 778323) (lf 778323)) (node (lf 3375385) (lf 1099008060980822030) (lf 3375385) (lf 3375385))) (node (node (lf 53330676293663) (lf 138548666662936) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819292319) (lf 1080969471201902632) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 936857584546742342) (lf 843877) (lf 843877)) (node (lf 3342661) (lf 16510287904) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 135255903027232) (lf 1597573)) (node (lf 1026915284114751620) (lf 100066161770526) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 810742496161595436) (lf 1614019) (lf 1614019)) (node (lf 827429) (lf 134156391768174) (lf 827429) (lf 827429))) (node (node (lf 83572078723204) (lf 11677491246) (lf 134154915725382) (lf 83572078723204)) (node (lf 1433647) (lf 116561118134336) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9298239982621621616704) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007367613317292) (lf 8707754990291166740488) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 29139004465157) (lf 89620801191966) (lf 29139004465157) (lf 29139004465157)) (node (lf 8929043885775664726162) (lf 8855220865286147522584) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 119311307415701) (lf 738668412469018638) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104060407996) (lf 972885281047347212) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 101715094446217) (lf 1080969471201927232) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558540946620442) (lf 774706000279437342) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 1071946881670430756) (lf 6510321741) (lf 6510321741)) (node (lf 3309861) (lf 1107994369916977172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 7674728330355460833316) (lf 1409392645)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834058006599) (lf 8855247898978539700270) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449927719) (lf 972855593964519432) (lf 7449927719) (lf 7449927719))) (node (node (lf 42333143932939) (lf 13691805772) (lf 42333143932939) (lf 42333143932939)) (node (lf 131403519221931) (lf 131955086458956) (lf 131403519221931) (lf 131403519221931)) (node (lf 100948774286038799349235726) (lf 9298240000213807661152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856716849) (lf 7305550241306580729868) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 100059182333987) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 134702322458773) (lf 8855355973274968883224) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748167) (lf 738675560972320788) (lf 119311441748167) (lf 119311441748167)) (node (lf 794689) (lf 792711602964267022) (lf 794689) (lf 794689))) (node (node (lf 85835946946058649289785356) (lf 117653516173379) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 4094074925) (lf 9297969747952281223198) (lf 4094074925) (lf 4094074925)) (node (lf 16980353229) (lf 891809493645049904) (lf 16980353229) (lf 16980353229)) (node (lf 3506479) (lf 1098968479098503190) (lf 3506479) (lf 3506479)))) (node (node (node (lf 7231862348606289805445) (lf 3244397) (lf 891813893100847152) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 138550008840236) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416069) (lf 8855392014166615818286) (lf 5436416069) (lf 5436416069)) (node (lf 16040943819) (lf 936823494652723208) (lf 16040943819) (lf 16040943819))) (node (node (lf 7527046286980775231620) (lf 878288798956634136) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 138554572243056) (lf 35737416622125) (lf 35737416622125)) (node (lf 132506252353741) (lf 882790748243132424) (lf 132506252353741) (lf 132506252353741)) (node (lf 16577896691) (lf 1071933684510359564) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301511) (lf 94568939372588) (lf 87421443301511) (lf 87421443301511)) (node (lf 101717107957911) (lf 774704902646890524) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061472918) (lf 891797948437413910) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227913) (lf 1098975075631497230) (lf 3227913) (lf 3227913))) (node (node (lf 86441664369572614550798350) (lf 94568200896536) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1564735) (lf 8855392005370522796062) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 891820483057057819) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 792724797103849504) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3383707) (lf 972886384317087812) (lf 11208351879)) (node (lf 130303739125925) (lf 116560312827956) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 1080963973643878454) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127639725) (lf 7305703361494888349704) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 783713206178758790) (lf 89620666974236) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 132504104607917) (lf 8855148807692109463576) (lf 132504104607917) (lf 132504104607917)) (node (lf 51132995510293) (lf 101165472776204) (lf 51132995510293) (lf 51132995510293)) (node (lf 1135041811574325428) (lf 7674593209172499939340) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 7896026202252887867526) (lf 918833285130903604) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101717107974297) (lf 864776895597117468) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007699) (lf 14496784416) (lf 1007699) (lf 1007699)) (node (lf 3375389) (lf 8707538824106122330132) (lf 3375389) (lf 3375389))) (node (node (lf 53330676293657) (lf 95667980976156) (lf 53330676293657) (lf 53330676293657)) (node (lf 1564831) (lf 116553870278696) (lf 1564831) (lf 1564831)) (node (lf 1925349) (lf 134153707413574) (lf 1925349) (lf 1925349)) (node (lf 3260743) (lf 1062957271447273504) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 7674593222366639472676) (lf 1597575)) (node (lf 30239724216359) (lf 10603839518) (lf 30239724216359) (lf 30239724216359)) (node (lf 1613893) (lf 918828887084433452) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 630578716770140168) (lf 16443613413) (lf 16443613413))) (node (node (lf 10201669766) (lf 12215148598) (lf 1099008065410007120) (lf 10201669766)) (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (node (lf 8707854109071898132620) (lf 1135023662652096584) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194347) (lf 1098992667415150600) (lf 16175194347) (lf 16175194347))) (node (node (lf 117108525670547) (lf 864777994370547742) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387141674136125460) (lf 864774696171208728) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 134704470204565) (lf 101165472792590) (lf 134704470204565) (lf 134704470204565)) (node (lf 16510730430) (lf 8707754992490189996044) (lf 16510730430) (lf 16510730430))) (node (node (lf 828746454143238280) (lf 5235081283) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 86866653413406) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 101166211096614) (lf 8389369941) (lf 8389369941)) (node (lf 3227943) (lf 1099008061383475220) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8781587017975575740452) (lf 4630683653)) (node (lf 2751782921) (lf 16912449576) (lf 2751782921) (lf 2751782921)) (node (lf 98531217821732469624815622) (lf 7822239238048180518958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 8707529810309797806088) (lf 16040911015) (lf 16040911015))) (node (node (lf 9887797112474035109892) (lf 14362001475) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 131403519221903) (lf 15033172046) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644899552838074382) (lf 129752774959212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 925745) (lf 6124985642184786214924) (lf 925745) (lf 925745))) (node (node (lf 30238247673875) (lf 116559171977256) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002839869819446395028) (lf 711654505716105244) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610110881943) (lf 891797948303196180) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 118756785520654) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663780156267462668) (lf 963886874261880899) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8389107757) (lf 9297978755151535980574) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 1071953478740197424) (lf 6510338135) (lf 6510338135)) (node (lf 3375413) (lf 972886381230080022) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 972885283463266352) (lf 2617319431)) (node (lf 33538393350181) (lf 11677532206) (lf 33538393350181) (lf 33538393350181)) (node (lf 12101424440460528091144) (lf 7896071253637961613364) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 68727060930637) (lf 6493992579054663139336) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 43433863536651) (lf 864774695835664408) (lf 43433863536651) (lf 43433863536651)) (node (lf 62126769446959) (lf 702645109585575960) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107962577) (lf 1062934733338279944) (lf 16107962577) (lf 16107962577)) (node (lf 16577880243) (lf 6493992581253686394892) (lf 16577880243) (lf 16577880243))) (node (node (lf 118207768879239) (lf 1080958476085649452) (lf 118207768879239) (lf 118207768879239)) (node (lf 135802102669479) (lf 7084333436405832597532) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493337) (lf 90170355646496) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195149) (lf 972885281181564942) (lf 3195149) (lf 3195149))) (node (node (lf 999886538786652302) (lf 105563317338136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4228309039) (lf 864785690750451752) (lf 4228309039) (lf 4228309039)) (node (lf 123710025179345) (lf 936856485035114564) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506491) (lf 1071953475719790624) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 972891881875308612) (lf 13356032135)) (node (lf 130304007577765) (lf 138550545711156) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 8855355995265201438784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132507057823917) (lf 891813890416492552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5570207763) (lf 878307490923020316) (lf 5570207763) (lf 5570207763)) (node (lf 1080969475564880044) (lf 83567715876888) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531270608053633044) (lf 118757658820620) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16577781943) (lf 828759097855049740) (lf 16577781943) (lf 16577781943))) (node (node (lf 13745439023113) (lf 1008905283517022260) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717040857240) (lf 9298023790048298139676) (lf 101717040857240) (lf 101717040857240)) (node (lf 1810643) (lf 16509042715) (lf 1810643) (lf 1810643)) (node (lf 3490077) (lf 134150350962708) (lf 3490077) (lf 3490077))) (node (node (lf 1351843) (lf 10469572636) (lf 1351843) (lf 1351843)) (node (lf 106115691389105) (lf 1080976068271767592) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 1062963871671484496) (lf 1925351) (lf 1925351)) (node (lf 3375437) (lf 1062958370958917664) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3539277) (lf 1071971067906097184) (lf 90119)) (node (lf 88255274414894044227608610) (lf 123155772080156) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 106115624304816) (lf 1135039055815114792) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 130856380489838) (lf 1925315) (lf 1925315))) (node (node (lf 40134926082057) (lf 13087522846) (lf 135254427336772) (lf 40134926082057)) (node (lf 130303739076749) (lf 117659958689846) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 1135012667535769664) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104127590573) (lf 7305793433487435923464) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 14161207443) (lf 918841536836894748) (lf 14161207443) (lf 14161207443)) (node (lf 3557187603) (lf 7527046284777389129752) (lf 3557187603) (lf 3557187603)) (node (lf 119311307530389) (lf 134149814837260) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007723) (lf 1098975075497279500) (lf 1007723) (lf 1007723))) (node (node (lf 1261025489527668744) (lf 1080963973643788342) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 499755) (lf 7822338307344378200092) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 792723704772952100) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 1098975076034150420) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3473751) (lf 972874287541518372) (lf 1597587)) (node (lf 100617059360903) (lf 138549069316126) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377247941) (lf 8855392013067104190508) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369543845) (lf 972854494452875272) (lf 15369543845) (lf 15369543845))) (node (node (lf 11476770955) (lf 13087801408) (lf 1108016366055440492) (lf 11476770955)) (node (lf 91276186993368266130636814) (lf 15033172040) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 61028331806735) (lf 1135039055815114824) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 1099008060578168840) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 99516339626117) (lf 954849988058832926) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573477) (lf 8855301930079440338968) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 118757658837006) (lf 1761367) (lf 1761367)) (node (lf 1024097) (lf 1099008060846604300) (lf 1024097) (lf 1024097))) (node (node (lf 253979) (lf 954875276826345539) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 6641611579735509680158) (lf 1466523) (lf 1466523)) (node (lf 15101305045) (lf 1062940781927301158) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 936831191234117654) (lf 3440941) (lf 3440941)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 972874287675736102) (lf 13221568645)) (node (lf 1400875) (lf 11543314476) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 8855301942174068244526) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 925737) (lf 1107967980832210952) (lf 925737) (lf 925737))) (node (node (lf 112710479093893) (lf 16107044931) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 131955623329876) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 698139315229851656) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507057660081) (lf 792710503452639244) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 47832446984211) (lf 138549404860456) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 8855148809891132719132) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804116164759) (lf 85222217744406) (lf 135804116164759) (lf 135804116164759)) (node (lf 3449251) (lf 828752500919402510) (lf 3449251) (lf 3449251))) (node (node (lf 8117414155484147122316) (lf 1135024762163740739) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 8855301933377975222302) (lf 16980123837) (lf 16980123837)) (node (lf 6375989279) (lf 114361557975067) (lf 6375989279) (lf 6375989279)) (node (lf 3522869) (lf 135254426959894) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2617434119) (lf 3375485) (lf 936856486981271620) (lf 2617434119)) (node (lf 90671650296583557193433100) (lf 123156980039726) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15772262603) (lf 7822338320538517733428) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 1107975677413720072) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96217938911371) (lf 83568118751256) (lf 96217938911371) (lf 96217938911371)) (node (lf 11215908654132681343016) (lf 6420178589958019465240) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309199059) (lf 698139315498287116) (lf 16309199059) (lf 16309199059)) (node (lf 139104664461493) (lf 8707601870102859120652) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 100615985488007) (lf 918829986596020270) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968320663) (lf 810733699665920028) (lf 135801968320663) (lf 135801968320663)) (node (lf 778333) (lf 107756703186971) (lf 778333) (lf 778333)) (node (lf 3162391) (lf 1062968268845580302) (lf 3162391) (lf 3162391))) (node (node (lf 53328528793629) (lf 117657945423896) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575583) (lf 95662343831592) (lf 12953575583) (lf 12953575583)) (node (lf 123709958095056) (lf 1071964473856475204) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195205) (lf 14497021984) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 16376332320) (lf 1138821)) (node (lf 125905692565637) (lf 94568603549726) (lf 125905692565637) (lf 125905692565637)) (node (lf 581699) (lf 783720898397323308) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 135255768793115) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869319544422404) (lf 11543273516) (lf 1098992671575900230) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 12885491776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323589) (lf 9298122889031309770816) (lf 130306155323589) (lf 130306155323589)) (node (lf 8855504637150434525356) (lf 1107993269600026632) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 29139004497941) (lf 1008892084880957468) (lf 29139004497941) (lf 29139004497941)) (node (lf 16308936883) (lf 7084333434206809341976) (lf 16308936883) (lf 16308936883)) (node (lf 134705007239381) (lf 85221680873486) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104597410012) (lf 1062950676525318156) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 101715094462601) (lf 954868679756505152) (lf 101715094462601) (lf 101715094462601)) (node (lf 1007679) (lf 8855392004271011168284) (lf 1007679) (lf 1007679)) (node (lf 999920077649821850) (lf 936838892849070116) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3178789) (lf 972885281584218132) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 118759605174308) (lf 1409359877)) (node (lf 1035927981061849222) (lf 589864) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1026937276495052932) (lf 810743595270570030) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 843847) (lf 639585916024897544) (lf 843847) (lf 843847))) (node (node (lf 7453250302387237781643) (lf 13690830883) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122137102) (lf 116561923440716) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 1080981565829988430) (lf 52232104501263) (lf 52232104501263)) (node (lf 925807) (lf 6051171644292049518604) (lf 925807) (lf 925807))) (node (node (lf 7822122132367603810436) (lf 1134993975838007326) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 101716973625493) (lf 1080947480969412632) (lf 101716973625493) (lf 101716973625493)) (node (lf 1540282755446358038) (lf 135250333253646) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389402689) (lf 972859992413749262) (lf 8389402689) (lf 8389402689))) (node (node (lf 1269899) (lf 1135019264605519939) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 7084360459103108497438) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 101166882185264) (lf 14832804045) (lf 14832804045)) (node (lf 3359023) (lf 134150485180438) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11074183301) (lf 3228009) (lf 1071975469710950438) (lf 11074183301)) (node (lf 15772000427) (lf 117659287601196) (lf 15772000427) (lf 15772000427)) (node (lf 5436416071) (lf 7822338317239982850094) (lf 5436416071) (lf 5436416071)) (node (lf 16040960235) (lf 101164196823048) (lf 16040960235) (lf 16040960235))) (node (node (lf 918820095354028164) (lf 16913031292) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959233624260750) (lf 138552827412566) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 747682759421771784) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507124760752) (lf 936825693675978764) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 84023517546404981246148614) (lf 878297596391964716) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1396146124410372118) (lf 85766739132444) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 8191327264458147414166) (lf 792718756635082774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3383707) (lf 828753600431046670) (lf 3383707) (lf 3383707))) (node (node (lf 86440483642843358226989070) (lf 85772107743256) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12684992669) (lf 8855355976573503766558) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 129754721378412) (lf 1827031) (lf 1827031)) (node (lf 3473719) (lf 101166075904032) (lf 3473719) (lf 3473719)))) (node (node (node (lf 11208302727) (lf 3473789) (lf 134153707651142) (lf 11208302727)) (node (lf 97318390292645) (lf 12080185396) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 9298239976024551850036) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507057873101) (lf 1098969577670623240) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 95667109314694) (lf 1134990677303123992) (lf 95667109314694) (lf 95667109314694)) (node (lf 106114751783085) (lf 711652309242986520) (lf 106114751783085) (lf 106114751783085)) (node (lf 8929188018558074372242) (lf 747682759690207244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1135041812513980596) (lf 828753600296828940) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 6715326495144419672198) (lf 1135002771931029550) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 9297978754052024352796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778315) (lf 108862053597216) (lf 778315) (lf 778315)) (node (lf 3408153) (lf 1108015260235563022) (lf 3408153) (lf 3408153))) (node (node (lf 35736342732825) (lf 86871887822876) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564855) (lf 1135012667535654952) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 118760544624710) (lf 876645) (lf 876645)) (node (lf 3162439) (lf 891820483057057824) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 16510779424) (lf 1138823)) (node (lf 1026919682161262724) (lf 105563719991326) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 8855247897879028072492) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 135255903395950) (lf 7315693637) (lf 7315693637))) (node (node (lf 83572078723204) (lf 13087653934) (lf 135254427353158) (lf 83572078723204)) (node (lf 26941189349415) (lf 117660629778496) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132676) (lf 954875276826345544) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1107994369111670792) (lf 1957999) (lf 1957999))) (node (node (lf 46732801187861) (lf 774708756708950046) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 9297942723055982067736) (lf 1482805) (lf 1482805)) (node (lf 134704738771093) (lf 747682759824424974) (lf 134704738771093) (lf 134704738771093)) (node (lf 1139544861982818492) (lf 8707745985290935238668) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 119307280490633) (lf 1080971125838446656) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564861) (lf 864777994169024542) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 134151425712164) (lf 8389402717) (lf 8389402717)) (node (lf 3326245) (lf 8707800032884510294036) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 7674737337554715590692) (lf 2483134469)) (node (lf 2751782949) (lf 14362001448) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 9297969756748374245422) (lf 56630687948871) (lf 56630687948871)) (node (lf 6912794663) (lf 1098956383530893320) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888517) (lf 639043) (lf 24740957888517) (lf 24740957888517)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364581849158054887438) (lf 85221547401228) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 925805) (lf 972855594232954892) (lf 925805) (lf 925805))) (node (node (lf 7822230220957885309060) (lf 100066497314856) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 6936804533563976614036) (lf 1080947480969461784) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415315) (lf 792718756500865044) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584096321) (lf 882783596853854222) (lf 7584096321) (lf 7584096321))) (node (node (lf 85837127537679366701088780) (lf 123151745400899) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 4094074909) (lf 7084369466302363254814) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 936845489918836784) (lf 14832738461) (lf 14832738461)) (node (lf 3178801) (lf 972868789043773462) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1105927) (lf 3162479) (lf 118759605272624) (lf 1105927)) (node (lf 1417261) (lf 98967723868206) (lf 1417261) (lf 1417261)) (node (lf 44535120437257) (lf 9298239972726016966702) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 118756382867464) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828892453707908) (lf 83565568352280) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 62125695688749) (lf 5829873772398985314328) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034097868) (lf 891797947497889800) (lf 15034097868) (lf 15034097868)) (node (lf 16443662547) (lf 134149814091788) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 94563235029036) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669491) (lf 7527046286976412385308) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709622509781) (lf 936833944711200790) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293449) (lf 891813890819145742) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572064459407374) (lf 95667712540696) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 8855401012569777553438) (lf 4362592311) (lf 4362592311)) (node (lf 6510338081) (lf 891820488761327684) (lf 6510338081) (lf 6510338081)) (node (lf 3391803) (lf 1071947978161569824) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 10939990040) (lf 8707755023276515573828) (lf 13355835527)) (node (lf 130303739125901) (lf 117659824472116) (lf 130303739125901) (lf 130303739125901)) (node (lf 59928820162573) (lf 918839882334961728) (lf 59928820162573) (lf 59928820162573)) (node (lf 130307900154029) (lf 972874285662470152) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 85766403588124) (lf 1204243) (lf 1204243)) (node (lf 105564995961004) (lf 9297870665461944008728) (lf 105564995961004) (lf 105564995961004)) (node (lf 1531274456545771588) (lf 882790748511567884) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 16577880279) (lf 972868788372684812) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026205551489900678) (lf 98961281540148) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 7822284264148849655836) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 129752774836256) (lf 679963) (lf 679963)) (node (lf 3391773) (lf 101165002129428) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516225560) (lf 98966515908636) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1581121) (lf 117653516124200) (lf 1581121) (lf 1581121)) (node (lf 1990885) (lf 135253219041350) (lf 1990885) (lf 1990885)) (node (lf 3293511) (lf 135253084110880) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 972868789983297572) (lf 1204363)) (node (lf 25841275035655) (lf 116558836432926) (lf 25841275035655) (lf 25841275035655)) (node (lf 46734412161093) (lf 94563235069996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906676933) (lf 6124949611188743929864) (lf 15906676933) (lf 15906676933))) (node (node (lf 10201669764) (lf 12214362166) (lf 1108015264664748112) (lf 10201669764)) (node (lf 61026184060943) (lf 13690830920) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854107422429315212) (lf 1080981565829988424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194343) (lf 1107999866669891592) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321931657349) (lf 878307491057238046) (lf 86321931657349) (lf 86321931657349)) (node (lf 1387141674136010772) (lf 7527136356769936703512) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 9003002018649834406084) (lf 882790748645785614) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16510599358) (lf 1098987170125365260) (lf 16510599358) (lf 16510599358))) (node (node (lf 972861642219094152) (lf 13086867528) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564851) (lf 1134993975837786142) (lf 1564851) (lf 1564851)) (node (lf 6241820701) (lf 882796796832153638) (lf 6241820701) (lf 6241820701)) (node (lf 3309863) (lf 1108015260638216212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1098992669294198820) (lf 4630814725)) (node (lf 26940786647049) (lf 95669054717996) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200121538) (lf 7527136368864564609070) (lf 126458200121538) (lf 126458200121538)) (node (lf 16577781959) (lf 1107966881320566792) (lf 16577781959) (lf 16577781959))) (node (node (lf 9887797121270128132100) (lf 15033720928) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 131403384971407) (lf 16107044942) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 130852286586990) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 972858892767887372) (lf 7583965233) (lf 7583965233))) (node (node (lf 30238650343447) (lf 117658683621416) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857884217955877012) (lf 6420178592157042720796) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415303) (lf 936833944576983060) (lf 135804250415303) (lf 135804250415303)) (node (lf 3219847) (lf 1062927584633028622) (lf 3219847) (lf 3219847))) (node (node (lf 846763051944411276) (lf 1008922871206674499) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389107741) (lf 864777994706092062) (lf 8389107741) (lf 8389107741)) (node (lf 6510338127) (lf 134152231018544) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 8707800033984021921814) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 972886382974910512) (lf 4764803079)) (node (lf 26941055082509) (lf 112161863598126) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663051) (lf 8855301945472603127860) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 828752500516749320) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 43433863667727) (lf 878307490654584856) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737416605737) (lf 7526974227183351070744) (lf 35737416605737) (lf 35737416605737)) (node (lf 131956429430988) (lf 1071941932593037320) (lf 131956429430988) (lf 131956429430988)) (node (lf 1108019665060905138) (lf 828752500785184780) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118209782161559) (lf 1080971124496269356) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669463) (lf 7527055294175667142684) (lf 135802102669463) (lf 135802102669463)) (node (lf 1008925627905638552) (lf 91269867290656) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3244301) (lf 1098986070747938830) (lf 3244301) (lf 3244301))) (node (node (lf 999903581552459926) (lf 10201137176) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309023) (lf 94562832187432) (lf 4228309023) (lf 4228309023)) (node (lf 123709890961617) (lf 936856482887630916) (lf 123709890961617) (lf 123709890961617)) (node (lf 3350935) (lf 135251741769760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 8707800059272789360708) (lf 7305658333200028598407)) (node (lf 103915728511117) (lf 105565330604086) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344237589254090412032012) (lf 9298077853035035983936) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104396091597) (lf 936849886690279432) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 89620667236380) (lf 10134659219) (lf 10134659219)) (node (lf 131954281685166) (lf 83568118530072) (lf 131954281685166) (lf 131954281685166)) (node (lf 12544200348022960848916) (lf 1062926485121359884) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577650871) (lf 7231916387398939181068) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143619768329) (lf 1080962874132160564) (lf 18143619768329) (lf 18143619768329)) (node (lf 105565532897432) (lf 954848888547246108) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810635) (lf 16510050336) (lf 1810635) (lf 1810635)) (node (lf 3522845) (lf 135249862590484) (lf 3522845) (lf 3522845))) (node (node (lf 1368227) (lf 112160655638556) (lf 1368227) (lf 1368227)) (node (lf 106115557171377) (lf 1135019264605519912) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 1071971070926241872) (lf 1990887) (lf 1990887)) (node (lf 3391821) (lf 1071965570347876384) (lf 3391821) (lf 3391821)))))))
set_option maxRecDepth 524288 in
private def p32505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa54078921d87ea174c0ef51d787da475a90dc00d003a188c289842e84ff09fc13883aaa433003400c92178a2e0ccc09952158e0218e48b05213906e1e7a29ec585092d14e629e85390b1d48467e6884a8aab0a7411045538aa6160c2aa520f80fa446a906c4e50aa1482e36a86230c1948263118513232142ee20a90baa40f05fc7e85205806200b47724371906e1d5a1b7c36f073e0dc2901c041239d480603081cb029947d60fd91f4a3ff07ec14d822123fb03843ce91fb90be1d928fcc011001a05ba8fbc00d02e147d63188067044510fe20b843e868301dc221433d86820e6419e51f38b4e17242f1510580fa44128f8c1590ba215428f7c1230b66148a8f6c53f087d47ae2bd817787de1c7a0b9c177003205ca8f4ce4f04863f3a8f3c1fd0096084237ac0ff02591bc637a85f70de11a5600f80c321811a4634a85f50d2147961cb8720a3c721bc3d4c85d0f511eb63f287aca3c3092415651df8c4e08628eec50b0b1d476e05280cca3b31b5437741e1873a0e5c2e681e0a3af0cfc1bd423187da0fc411851d587d60da28e9c7ff10d6202a8e8c3e70809214e3ef8852841307e401b82650411473e05280d0a39b1b5437951cb87ce101a86cc1ab21b2163a2f5c0ef049a029414845e98bd615ec2f447cd90c21f328e4c28b0526093406741c5835207128e3c0a5019d47160d781a9019d470e27386dea383029407651bf8402093401451bd93a2273c0f389e8a337017c8cd51bb87ca10028dcc637236f103c21d51b5882a10b4007846aa367103c034843ca3630c2c1d551578322455a8d7c39d07520a228d6c051025d46ae0ff863d0c1946a60798750a34f041c29c84eea34b0e742c751a38c7a01bc11651a1853629823c8c08d0f2221943a947bb90be1eea8cfc64b04424676079884a8f6f218c3db519b881e10ec04691998fde218c3a8519793e2079c506519584960b128c9c4a51541206e430881aa3231054023842ea31f2a6c50481e5144946360f28a0ca31710342104fcd90c61fba7e5cfcd048208ec7e54fcd9f9a08dc7ea4b7183f208225a1cb71168607a456e518980da025a8c3c1b313e13dc60c0817f1ee146164e881e513b9460e0e58a0ca3030b14353517f93ce276c0a489d0a2fb45f4664817b198d45f60c0817f1a6145ee206861308aa10828bcc75f0f2545de353824b075545d613983aaa2e71b5c2c751718dd21c4a8b7c0ff025d035e2e983f50e41034e069800f01ad42f61f690bca2db173c37f871ea2d71c741ae82cca2d3069c1ef813f03a5459e0d383e101be07528b2c6e50dc218320efc1ab03bd458e1f485cb0e3e18e41e385ab0e2a193c20551618b96457e1f48720a2bb14bc8adc7470f0945662da871488171c4c38a86d50c3a183209bc2f30d9504c60988011026d10260fe80450c4a0cc410b409f88160e5c204409d813e003404e515780da02728aac05108551cfe2768027003215442a7863f08851cf6005873f0e79454e32a846aa1d302a424380d0888f01ec223477185de43a22a5c8610ee1111e20b854b0c7e111a8a8c3f30e45453e30a8208a29b07fc8a64745882e1d128a6c35b045d452e1f7871c8a33145c2af45098a1214642c751498daa0d7c380514786260eaa8a2c30b06d5450e0288132a28303fc0ba4441882e110289fc41503fa014c014513d89ca163a42bc86310ad44ee695858ea273189c029842c8fd720dc3f5513790ca1e423cbc6d50e0111062a084408e8b150422242b78e8a1e5a057c1af015d0ac615b82b1075544d620b8440a267105c22151318c76449632182c6a237105c8924781a2361e02897c4b5225b1d243c3512b8c421a3a894c2310c7a449e3208722a24b190c22151238c8208ba890c1ff0461447e07f816e8efb16b43be511d879e070a404c809223721d441c411d8252047401441c38b66070a88cc5af0a41445e20b8446a22b105c889c643088d43fe0d490fea22307fc3218230a21f0f14203510d878610123afc85f0ebd442e1e38406a1fb06a487e510990ea202242ac85f10a91f1e36a86ec8e9b1d343e3510790ca1f9a882c643045d440e41c882190ea2082407c77710751d263a4880e8f4b21ac3d24829908220a23a3c7471049440641488410fa143ce0d490f2a1ff16dc87ec3c5038943ee3f588370f2942b62db90aca1f31f044308778a1e716e487950f78fce219442650f5835606bc07650f387a60712878c64f0d1943be3e0886110d943b63a387cd069943ae12582c690e31d2c43850e987861002873c379215d439606381c4a1c7080410183aaa1c3092c14750df80d6026400780eca1bb0f5c85f50db8fc61dde4358776a1b3041c0ef47bf90d61efa86bc4190836163a454c8ad115200a286ac3050639434e27184faa1a3138c29740c98192083414850cf8642432a866c30b2197092c1e483aaa19306942d281b8a18f0f2c09090aaa18b2a8406f8a188e9f1d3c410852ea187277c0f789fca18307140e083cb026542fe182834ca17b06ac0ab81dea177188c21748438f1e03ce431879881e303c400b80f28e771cec42185f08f6721743d947af90ea1eba85cc0ff005142de0d581e0a16b1394291486990d621a2859c7e1216321d43c0478990821e22857c3c1080142b60d480cb0efb0f3c0e2474b8e961df20e1c1a90246070a855c1a90385) (ReplayFast.packedGroup 6 0x3d2425880e4800b398490390370c5e103c7308453207e149c21e87f510b61dac3f788630ea240d411e901d045e01d47a4808b000a3f42117d0370c5e103c7308453207e149c21e87f510b61dac3f9885f0eca40d411e901d03fe15248129041000600140a78343045e08a431e8295057240f47a484b101c5024e730802f0126410681b862f081e3984229903f0a4e48d421e4fd1a4023f4281fce61206e114c81a823d203a07fc8168549204a40fc1ad8079228208bc1148f810c7a0ae4936802f207a3d243f787f30962218c42f87510eca41040bc808aa08315248128e61206a08f480e807903fe40b41ad822905723d2414a81730392039281fd03b1f6641047c0902d2472066490c903ea4df07fc1ae86410455499e0ff822f045a0d4c15846958b6e1a52820ce61206e00bc0be90411cc2114c81a823d203a07fc8168549204a0d74320822b246a49b291cce61206a08f480e902d2446410291ac7ef10c61d44045522383fe48d281ace61088a40ec229903708b240d4820841523db18fc8f651f5907620664358818a3bb436c1fd4445888a40ea772c64106ba1e5a5f4c07b22292e768b9858f020e13ba28dc51b23b911162229273173911165ce8e61205a44145ce84451f66111c8204757881a108a222ce61088a481c7724445973a105c3ab88370f3e488c80e81fb0c6208848fa9041068618fc5f4903d054a3d2403b8444a4472e74889c41700fa444a8bac6af0c953b960008e60844707ec1114b9d973a3b947d98e61206e2e74293920722e946663299198a2eb18bc2078e6100be45d421e4d8f879a0eaa5ced041205a2e741af8be9205a035c9254c0183f6496c1529222973b15248129037205a2e7480e8fb31cc2481c7d98c01205a398402f808f006600bc91c9034980307ec730805f0c5e1d5c41b879f23ea08841a18be9052a40f41528f4901ae03c25f4c63924cd2e767d990371b1e07fc1ae8641045e08ac1f9807505763d2481e84b118022fa40a481db173949b615c82bb1e92496c81e4afd83fe49ba2aac1fb0aa915262a4903b24e640b47308afd08b240d481d926d1f02024c730903b15fa116481a902d24da3e040178549220a105c12280890eae20dc3cf9271088a18fc820527180fa01dc80e926b1e9149b628a81990ac12bf62a4903b24e639849368f81205a00bc0498afca20b017493881ff20392bf62a48e61048a441446c92712082091457e808ea20b152481d8e61048a064c7d9805b0002410457ec63f15fa40740ff835d220920964128861106149b62a4903b24da49ce29f9040a4db40ec81681990a92398493692071f6601ec07f817506be410257ec6310eae20dc3cf923715f949c602e805b203a3ecc937c35b220949b6730903b205a066412289d2a4d718c4913523780ee445a90fc6130c5a1acc32545498a9240ea57ed2271e911526730903700be114c317840f15fa149c21e8549240e3ecc772c54320812bf68168ee5203a40dc90f8e6115fa3ecc936923715fa3ecc8168ee5203a40dc90f8e6100be114c12285610a2a49ac81a8033011949b62298245000249ae02f862f048a0b443ab88370f3e48ac913904106863d24925837d06fe0764926c3c1080d48e67c0903f0daa188c91c52358c8248d2772d02d206e398457e8ee51f652bf67309207206e487c7308453048a2bf290fce6100be114c317824502f2152492687570ea220dc431879f24d640749138f49205a064c90f526b8c5e103c21e8527205a4104320835d24cd49360bc8453048a00020fbc3f903ed3b9602f84530c5e103c1ad819300f207fc1228d8f1dca4934293843d0fde218c3a880931f0203fc046802b006640d420a8515085600a42b2916f0b521a52926c19302ea03fc91b4ee580be114c317840f06b6064c03c8d8f0a92238c21e8527249a158c2b0817502e641042d38011020e173432087010f2e163c29285f71dca122421648538eb2214c325526990a61d62933c797207d49360cc924d0ac11526229824522e915162a485448a0f141c2c74443882e01c42215265882e01f42215263808e02623b0c8630ec1216642f8858a48b098c30b847b24891ede3db82e8a497064c92542eb83f60baa3ccc79910c61d44044414b8b96179a004c00902951f5643a87d5072949861f48406a4bf0ad41d5522783f608e4913525d896247ec92dc633096246da92cc6050d4d06260ff91048137062404d525782f2027292ac5cd0bcd3b967c08ee51b1e3f440d98add038216cc2d68564885f10542175253a36e47ee07191fb0fe549462d981c0a49f010404c42eb84420bac3dbc7b70f311d9e4318766a477105491d524d8a2e40fa925c54306be05ca924c32505660eaa923c35f06fd0cb61968323075549163268666a4871b741d5524181f2053a91fc6010c0600a291ec29501dd484e90987f6a477013424a842c8a8b15142c75199856609cc05582548317062c1be5175a33200021b2c6d907550d861b083650755211643288450be11c36345868f0e1a45d291cc51d06661bca91bcf81012706047e840918c9e1a3a000c0910002024a91ac35d045d48ce2068033084548c632786a6a283062c8a0522f8eee1e0a916c253075548ae0fd8637044548a60ff822ea44f0a6c1105225852a03d2911c7f724260882910c19b0139487e0fd87990442)) (q (ReplayFast.packedGroup 6 0x9e41958210a58f190c11652c5a56e3aa470892c11ede08f4122824320a641c4831904300ea0ae4114822d06a60d642f98217042a0cac961c26f07554b060169234a57b4adc75492bd0486410a91ac05924694afe0bf9012a57b4adc7549071257a08f482952bda56e3aa47088283048a418a141c28304f608548f385f30bea0c8493382b1002e08ac12a8359075548d691a916c85070cac14152bb9096024a95cc6bf089e192a95bd0a3244241c295ac449229d4ace022809881cb03948db52b180d6029491e52af806e097c5b852ad8a824862955c4fb2553206c41652a78c4a085a952c57b0aa14a8e2f99132a5430f24870529f84760a6c5f34061a26e2134325400980c21d843b3800901c14a760d989f285d7018c14d863105d50a0e1418210a4034804809529b8986278a94cd229045a085c7308214a52f04ec00552958416410a949c07124c54a460378094a51f01ac04c528d82420f2c2db90aaa51700fc30a864b109a441c89b918b16e211b412b9202a5131abc853519d8c624672250c631047a088224dc49b0afe128291ec63700d203cc91e8220a1ef0b0c31e912098030b0c6004511a1ee45aa283c5110a0d4a1e1bb8400a50b0eac409c2770ca649ea408c46d0d1517b601c847509a2204c40891071f9a17b28fdc06522da0a7c8fd528386160cda940c313238549fe14f869aa4fb195c93dc0a704a948ee91d916a8fdf11cc8bd403d807a028423a87eea4f30fbc1d552778b561c3a93ac35502e949ce2d38520a29f018c8a7519da3e61afc8ce527187ea484e2e990b6a2d700e48b550c1828610f2815c29b04412eae1528baa9e9702747a592131e964864860819b20560012936c1e703da27f4547926b878a42aa81cc3e703b53d2e7a59219218240e4002525b95020524552525180de02628dcca8b02922b32860d0c1000a48648dc50c1a432430400252458b6e070291dc8150fd140ae8c9902aa47317340ee522b81f200d4050873ca073464c81c52278a3a42ea90cc0712269485e56087291525484e0cd8f46a42311a4057520b9b1a163a8dcc19b237117b68c585ed236d43de87b91dea33b46748ef5207a3be184c01e884d220e1d5a8ffc62f236d47ce031829b0c6208828efc6130c95475e31d9116a373113c81551a3a426454a8b5c47522f51e863d0911ea2c7187c216514fa34618dc14d87a0a253173485b50e58b5a0702860c44f20711e863fc87a1044140b615d8c018c7a08b2386c61d0e192e7686b8b9c90eb018c8ff486b87de45aa432c1a921811dae318876a845f06ac11748638c663002430c1ff2251217e20a902c90bb010404a484980d60252423c199242d210602c926a907f1ab4922483780ba489a41ac415241520ce0fc914e9063458c8b041b9834a06e20e7c1a7039d07560d381d48fcb16dc872470b8e061c2a103c1f9040d082e0fc820a837706940dd41bd834a06f20dac1a5036906de0d281b6884b103421241d7834e075a0e9c1a703a507460d381d0844b07ec112443d881e10f2110c1fb04411f4e3f287d28f171f943c5477f8fca1dfa3b9c7e50ee52076420883e900b210440e47df908220123a1c7df0e851d663ef87588e8320dc3a047f7906e1fda051c85d0145200e42e88028ff721843fd47c190c21f023ecc86b0fb11ce643587388fff21ac3ff47db90ea1f6a3e4c8750f91205642f88148f1b217c3c6475d90ca1d72005c863001517c642485f0905f211c2f84579906a15e2416c8310af11f7641985788fb720b42bc47d9905e15e21cac7dd07291f5e3ec83948eb71f6c1ca47398fae0e52051c75b0145002e39c800a8e831d0400547438e86002a8d3c6050d19468e31b8069094a46da8cfc1a924a1466631d843ea2db019492d5167833248628aac55723e5454e034922a8683105c1a0514d83fa477a89cc1ff2345082630c8208a247106c8d3511f80d246e2888c5cb23c9441620c9152a19b171c8b35041882a45523b8c3e50ee1110603d8440a07f01e48a6474580f61d123bec1a90ef904260d6810884ab080412a422d83fe08b2115c1ff045511ae20c846a837f06a40df41c1835207020e3c1a9038d08660fe8218842f07f410b421383fa084a10ac1fd042908a60ff8228885710542154431882a10c218ac203062913be20d84ee842307f410841dd835607720edc1ab03b510b620a842c88531054214423180f208c281ec201233140ee1f7916ca06f01f48885035882a44e27a2c06500d23d12816c491085940961be83c106fd4076272854c8527054c014428d851a0e6c1494005a05a40ec91080048ed708ec3b54fd180e23ece31d91329f030e7c1cb91d69e93187c91d4e6187d6433242dc1cb15c51e863ef87a0904b11a424e47f586a60eaa3f7c1b301791f9e03587648ed707ec14e86b3233d13d68ce864a89e72144049443b82ea007c07744238c72193c3064421807a103c426884b10ca218c3f387ef0842108c21e843b09ea13cc2e184610af220942974765812a152600780ee846307fc1b39122845f07fc11881da81cb484432540938d7a192a002ce61205a001402f9105206d00167309035047a4074907903b01263e0481b862f081e3984229903f0a4e10f43f9885f0eca40d411e901d03fe40b42a49025033200147d9835b00f2453488f82290c7a072414a82b9207a) (ReplayFast.packedGroup 6 0x647e492b71d520534831824501ee18f47b79013045e05fc42d4b37966e130c59c52d3904614aa366c04d085513ce279860f0c2a1b3482144f3a56e3aa4229862f1ede01640a69063048a02341b884f2a58b1af48ef52bf8c2a4aba944c0a92209499e3dd82e8a4cb18bc229803122eb1854218414d81ee18f495b8ea91c220aec0a6822d0456005c006824320e2410c707c35906a64b241d5826f0507195c12a414d81ee18f47b792b71d52053414184ad88a6499484c4283a56e3aa402c8e131e520a0c821803101190a0e708804b050509e6019808e829b03dc15d863d256e3aa47b780591c221d447e6814d208608b4115800d00fa4264229862f236e129484f86c50d4e0fbc2fa8657042a085c13c91b0829b053483844218c0a17d4379414d8ea644dc95b8ea9006220cc12b861506e2214407b82bb0c7a3844116822b00fa0d641a9909908a618bc32586a90d4e0be432b83ff075503de25684211f92053407b8f2924ce4adc754885106e2384c7b780731c1e4adc754926701ee3ca40a6885106e249fa853c6150c5a1acc03092ae895b429c933814d095a410c30a862d22e949fe016808ca36b0ae417d4e13805a1fce02c808c895b429c35790a3095a0dc442887f2895b10847e492b71d5212b402b8e0f80ba017c829909921462fa62a09114895b053495b8ea901ee3ca40169267011910860a692b71d5203dc794802d24ce016c21084ac90af144c21744218842428a429c04f066a4a9a423c331042d10861b888510842410c94487f3829a429c31692670c96477c30790890d9b42a4289851d80a610ba256d2bf011d12a6016862d0d6210c6429808c8843185495b8ea900b6053407b8f29005a429c3169267084202320a6c431029a3f22218d2b71d52114c84c84412145053607b8f29256e3aa4016926700b6053495f8088829b4adc75484592112428c229909908b6427c708875101e610c4254814d04f6120c89985f30bfa46d20a6c48d0a1a05342144431a14e4adc754807d00ee10c2254d2b71d52114c89a90988863414c2188f6e84f714ec29a858e81ef4adc75480f708b6116484f908925c6053631190a881ef03dc8218615214e18b4933827b029a10861b8885122e909ee2109099256e3aa402d805d1f92414c85181518a822fa20a6c27b24ce4adc0468ea881ef09ec93392b71d5203dc7b78059011a03dc7b790a70c5a499c3a88371095a215c42890630d66477c32590890bde183c93f92e3094e427a07bc1511f3e012c0fe827b0842426420b9267256e3aa40528077005203dc8e081c90a3a1b34047875101e61d9c254852702c605347e446cda56e3aa402d805d1f92414c0b191148a3b4adc9628ea882a34adc754804b0842426420b81fd0a3a3dbc03b80a5005203fc7e4805b04f6499c04687510ece03cc07b91c101de12a40e482950a4e12840a8905306860622254c077256e3aa40779117052a190c254451d809609ec366851d20c51b3695b8ea900b2429c31692670d660a7c046875506e21eec42882e923be095c844914d066a42a228ed2b71d52016413d9267011a12b695b8ea900b2012c853875101e612b48298431854a128213dd2b71d5200c401990432112189c971843104f64b4a218d0a7213e1ac493386cd1475108695b8ea900be429c31692671c1e384c218802b009a01248448f9f0c264a24325885106e210840be808e895312848294431886212a2256ce1105070a0c83844a9a14e3dbc2589267146510c695b8ea90a3a427c3f990a7256e3aa402f862d2026211c8db84ad095210f428e909f0162499c7078e1325d23e7c0c0808f0ea6441c89b92e7211212448e391cf04ae0f3c41990ab208616cc3138430a5d3429c31692b71d52017c8098847087a46dc25684a90a3a02c49338e0f1c2642a4913908925ce441c42686af23bd4b9e30992e0a597145482048478a3a427c95b8ea900be499c3fc87592596023c0bf818120e23f247cf90a301fe211c85452cba56e3aa43f9c0310066410c844862725c5147695b8ea900be429c31692670d62128c07292cb236e183c309802f0fe642248548f9f102a1474268846d0861039631686b109460392972c051244d4b8e026885ea5c31d5c8c592df8b36138c24088030fb94b7612f82e88aab18d42aa52db865e085a96cc61b23154b3e31a802d259d119e2338658a5af0c2c1b647a1852a1e8296ac5ab0e294b4e95b8ea9005600c410a9042a5a31e7c1b8808ca59f0a9404692cda3520882965d267214e4adc75492bd8c66128c8cd5267a14e499c95e52c58302404a933c00d001e4adc754823d048a090c829907120c6410c029804f009642247cf8f2908b2499c84c805f258a3f241ad8229052a0ae47b780a124b94b1695b8ea902fa4b047b782b901dd499e95b8ea90486410c122906320e208f48298e110c86499c13c832b0426189485452bda14e4adc7548e11257a3ca496292cd208608f4122845320a641c483192cb21314b3695b82431d514b1695b8ea9258a05e40168e11047a0914121905320e2418c82182b1003201f403c807521323f247b7817d014245b47cf87f1065e1d74108812d04ae06c405d42b1a592499c2f98217042a0c8413782b107560d6411452c5a56e3aa470892c5213208f4122824320a641c48319043259701f432192672593))) (q (q (ReplayFast.packedGroup 6 0x23843988b2c84b3096418c48ff94322e0c97f88e103c6240c47f88311709238e1e0840491c3238447188310e4a2cc297fca1925fe28649ae8aa90b5a0f148b092610d8a052a9aecaa703d6277a9adc7b505594d6632d865f0e2a2aaa9abc3b5060a081418c933f04d94d56310821297072e0c56e81e716592e0e0f181eb17054bfe4ef81e313f91d6e10e83df034e1f5c3ad87cd0f664bfa9a9c7390f960d223dac7890f694d4610e82a6a1df43bc18d4871a68a21c40de534f89aa16a40a550af8b4e42ba9a6c30506354d2e29f9116a6931eac3a581bc900b0f9417984068aef0c743de87c50faa20142bb84faa68f092416b826aa68b19942d0870aa6870f4c38a534187a6070a99fc7c10f4d4cf62308480a677187404851d5844e4752338c67d0ce21832943c3e3250d09c61388a18a6730bd4930533785ea027a1abc3d106ad4cd63a484b8a667161424e4853860a214a998c61f085d4cbe3998aa8a65b1d3440f4b8183da2a9a429c3df0ab615745c08b7f0b8a05242718852a657118423e53298b5a1df4855804901820464014532783321792992c3df0b8a05240eb834d26471f343c253218ab617a298fc62308594c7631e822aa637172c87b531980ea0b2a138c271151e07940f689fd154e0f3c2d6873315520c8c98bc72915554c562e585e2a62717242f25311903e1d3418f530f8b961792980c77f103d4bfe1a481cb054d1cae2e380df03ad09c613883c30e564c042d587150e26119434092ff261b156c8b083e90b961c7c31c8796a6030f0c9309301194b1c945554b858e4a2e12395d30907d24c2c1e1840705ea1cac651872519491cae980872b15554c2e1f483c3260e101a984caa703ce27f2983d0f30b720a0438a530587860bbc975530389ca153a1a5c21d06954c0617a8aa8a5ff16ac38a868915d54bf62e4855b0bc9422623084b8977f17dc8444aeb89b217a23e7c7b30f9d09c613889de86af16ac191c6810e2909c60bc8aeb03d6078c0f489fd154e2a3c0d485ad0efa172c8558bbf04e20fa438f83ab080a0d5c191837c977f05e457581e924c22a3a5a1d12d09712c7650c81e913bd2bae1e183cf16862c740f781e515d52c7658e81e3177d4bee2e690bca5f30c1410e875b0f660aa297bc63f087d4bd638a865b09014bce08781b8a5e348bc0dc52ef88020e84145412b825642aa976c81b09ed4bae1f28406a5d314142c752b7886a14ca957c5ad24d54a6629092958b06179292cc143069942be2e490aea44f0ed42cd80b92403045c0de50f78b4e179285cd0a9037942be2ab85e4a153200c3bd50a38c7e110a84fc62504254266235858e90df21bc4018480a1131814345507187c60dcc8575063817219947874211809e0842829c5ad21f9410e2d681c4a02701ec89a446587c60ddc20243478c364aba1a2c9e313ae037c4e8425d80b20222051c1f9081e1d4c3a8913701e63f345b89153236e10f412e8259068e0d140a3875b0e7a11940514afb80ea2bea7e4c07321713e7e31b82209b1f1bcc376830b1b1d3dbe3c892ae9e53040418a4ea985060eaa600c07521ed2ce630a80310ea61d4489b80f31066082c25083b504922b8a57fc0310f224afa57dc2c301dd2b8e318805d0942088c18283dd055a1ecc3ad48db8c62185435f864a91af0124068485f87ea174c38f422f876a0c141ee824921da1f5a07bc5cb0e3d037611780dd01ee4adc75487dd08a642623eec0771f6508be1178a2e8f47441c02e81fb0066184c39e8757231611942cd84b9095b1d243ee422f81ba03dc11780fd80ea300206ec4ad01ba41c407e8199214503f683887a3256e3aa47b7805901fa4224019808d0ea203cc004905310be088c1a1861306fa41c43d192b71d523dbc02c80fd211200cc0468753226e037418b832f2529217e004863120a5216e30286f28f474adc75480fd08b24222151c615006218c402c87530ea244dc0798833041621042508223060a0ed415082a30a3b1f543d1826a895b0024117d053256e08f475440fd81ba014491390a881f717fc92c40dd9f3e428c00490530c624adc754823d005e07ec7b78059045e02343a880f30ece128411182a301ba12b484c40f98c4e147206ec02f00b202343a88fcd0ea6103c8cd843d095e037439e80f901fa03ec429c34d09e7440429744ad81ee4adc754863b0e8a10fc7e4852701f205f4900422fa56e3aa4017805901ee114c84c863b0e8a10fc7e4852701f205f404487510ece48020a6c5d1216d036e36c831480134adc7548f6f029a418c07b863d048a12b406d817900021d44809822f045a48a414a83430012214c7e4400983960022160c62700a64a62117c4ad256e3aa40a69063048a3dbc06d817900021d447e68059001a01f484c862f236e129484f822f006200cc016904321123ca4313885e845f01f484c862f095a4adc754814d20c6091406d81790002428c1b8885109e64b1484440db81ee18f442984ad256e3aa47b78059029a418c122822f1f3e00bc046875301ee3f240be80f911ae236c39e8aff01b603745718afb0582076a117c0f70c7a08bc429c07924520d6c838422f845e42a2256c0f70c7a4adc2568ea8845f08bc1999070845f3dbc0a6906310a6410c42d822f0266145c851485ba56e3aa4122804900a23ca484492bf08b21e541b88e12845f) (ReplayFast.packedGroup 6 0x6ac9d78959122e01440d781ab01ea0e741d4828f0352342c4f981b31a1d25c6606839d07520a3c48b93a71a8a25646768cc3047e25c2893c5270686016c0be924092e30e741d4828f035e06ac4b88bda981b0e741d4828f122e4e9c6a28959181a33b412086190d5a00ac5b887930f7624649d68ce4981b16042c68917008e127c1ce83a9051e4e9c6a286ad12b206bc0d59127181a08243c988550f7620fc9d693af81d6347a9d6c29f05d1303602381af0356362c23d8c0d27570a7c0758d12a24f011c1208d8b08f6303414e91271b0535164ac858d0b02340c6ca8d4519be011c24f8de708f609045f04d459a0616340d48581047e2d2c9d58d4500a2127c6f3847b17c14eae68181b31af14e9e2c0858d035e06b489f849f122e01141ce83a9051e4e9c0d781ab04c64eac23d8c0d224e03d44aa51278b0e0e8c893822ca757098c66a824514510db629f836c92e30a7c07a8ce492b325649d58d0092b3097c1318d9292ab255414f829b1b5125562c685870b02162c68b829d227524660d781ab01e9245e1ce83a9051e16340d68581035e245c6dd8cf112aa361c1328919093e105401481ff1b3608dc49849199b0e09940d681af123211ec6d98415005217ec216495599e236ec2c681ad0b0206bc0fe913f0052127c6d9847b116925466cf829b1a3d253e0d681af129d245e9d7839d07520a3c9d681ad035e245c130826319da07f40148263035e06b41308ced227e16042c6849f19de0ea41d190f5058a33944a8829b0cca25a24a8ccef07520e741d18581058a339414d871512e1253e10a81fd0bf200a248bc39d07520a3c9d693af276a16042c6849f21ea245a48cc1ad035e25444a98028922f0ea40d683a3035e06ac162894f123200a44aa8917276e254248cc1ab12b2254c48c93b781be347c23d8ce4a76b0e741d4828f035a06bc20a888d00514ece120823b1b054ebe0d681af1a024ebc01481fd1b26097c1ce83a9051e22329d7c39d07520a3c9d68da71a0206bc0d58415082e37946f880390c6e01a49d98d9304be186c1198b71275e1e3a9d9c5f904294ebe079902b0442489469453ad835a06bc0ff80290bf24eb468093af042a364a9d7c25f11214eb69d793aca76309040308832a75f098444853ad8bf24eb41318890a75b0854676494f835a06bc4a7894b00514eae1308ceca75343d467253a79a0a18949d18cf4a74b05040e851718b620f348b842c18c8601f416053a38662084a33dc0b9037519be337867b0c194e862618595017206ec8549390a73f187c30e851ea73b19542c7539b8b6602b42c753998b324bca9cbd0f300923d629cac1f303ea273a9bfc16302d200a219ac33526fd4e4e20a8419092d4e462ca933ca71f19e4336860ca71b1b8c373860c82d70fb42e8816b03bd4e2e2ff85f30de54e261f6815703b54e1e2e8815903b94e1625a93838e92209a9bdc5d102b2077a58ec55926f5214e4fd81e7142d0246360809084db214c1368b1ca68b19442354b818a6e163a437d2890b1d09c62d0886f268909b61368a1904e22e045474f598b723d62997c3b105aa4cba9c0c5b907a61c4a9a1c5b926854dfe3128218a61316e498442cd8b9e1c7a164c2cd07420b229bec123233d4de6169932f849209aa138c26d04e22a3a6d8c4e30fb52a96350937691c316b42f34271943209b413888e10b5a052a470ca191542171c25f85ad11c2069c2e5932f09aa2a7c2f284610ab62a941fc872915560f4c9bc87150d8e36c29bdc1230a414de61e990f303861c540588aa30cb64b7a9bbc3f30e414dce2d690c6a61304847ac48e184da286498488e0a6df16ac0a553098b5609c47ac8199261d3d661e990aa96db0f4c879849322b1238698b885384da2a3a2f1c5c90ab6178a138c9fd03ca2a3a136ca1904e22384136930916da0eb41e283c707822aa47ac8377155628bc53788530bd213545238a81153e081418290ef2689214e5378aab0aba214c523934f26dd3d6650c827111c24c2498d8b6d078e0f043788a1904da2aa404f937305e62a8407880df1eb12db64708b6d24b70fa49b24f318f921ef25b6c26d1e622aa2429c85316d93cc6470827114324c24232880507d249848b085cb261a10149b986c50bce2a8407885e90b4e037c2ad81930de2496c798537587ca0b1a9b9c2f314b94c26523937326122a9c1688a2f26ea1c9c5555375878a16e487990ab016211949b4810b02422a0432d935714dd4dce93083c526114d66320822aa4db0f1c9304ca587d21002136c8e1143209c4652826c8f4f196c9b4426d8e4a4c241e28a47155616e49ac9309154e16e4936812114de042c87980b1145e09b43d387c1170909b61da8a2f05c20814136537189962a82652c8e1261a32929b7caa314de23fc54f530d878e16ac389930f261a4db61e38464a6d70f142325369878e1c529b3c64717f54c9e2d683c521560fa42e5932708094d961e0837908094d8e03a8228a6c302e4135531b8aba4c6a9afc55d0bd10c6e3e0831aa6bb0fa420252ff8b9e457a5c2c3b5040a0c7a596c621042923fe1dd92270efe21cc9a2485b8e261c5430e885b0d1d238647f827114324bfc47081eb16592e0e19986ee8a3b092428e4b2d878a06a455385ad20a642ac02483e90b96052c2f2871f21d2163c28385370206240e36d84ee91c3)) (q (ReplayFast.packedGroup 6 0x34fa05dcc2112b2001c1d4839d279a0a249f3845908a602ec67e8cf70c3e123c21485131a0902ee9f580bb1c0e379c30f848f0852144c70a40bba24a09143598949017636443dc8d2692931acc6c587b91a3d02ee3599125048a0e741d3861f253a123c02884290a260cfc05d8d351a161ee612f92bf1a8a4eb205dc3a907464494165802d048a06a405d825f1a26028402c829f169a02e461887b9021e4f923dcc0b9021a25944b3873c81771acc01682450f721d7489b90a71a26028402c829f017625244a68c09021a1cf23dcc02d0ea61ee460693ad05d234345f48954a7d7375c6f7861f091e10a42898df4a7cf4f346108959000e330c66f8ccd0d66097c12092bf0f261eec9d68cc5224a335c2258cdb19aa187c24784290a2633829e6cc21035a06bc89f93e719aa112c66b93cd19b54fa605c8a3ea7cf06bc0d6913f08b2114c6f08dd7082e47b46f5512587520e8c0d781ab01ea44941a053e58ea602229f1d21f22da347a9f0ce07243e37829efcfb31bad4f7667b93c58c3e4f129edc48f27b3144c21453d7a782354a9eacdd724ca362a9e9cdeb0daa37a29e8cced19f2499602f92649843256461093cf848a28ba610ccdb18424f3620b91ed19c54f2e1368cca984325646108cdf1986335c9e390f519894f26034876aa78f02848fdc4b123f54d2e03292529843001c3278cc31842335401c861319b625641ce85810d7a4d2c66c8fb30d82335c31793c723be213488391372316429c2368ccd03fa188434593c90c72251420553c98b0e0e8c38f534b8d7a45ac883884d2696477c9e3c23b199e334c9118ce2a69718ac3178ce32696335a853c241257d308666d8cc312b2001c1d481ad073a06bc89f8289199a097c30a8241257e429c89b8cdf109a193c61086a90c9618bc3188ce319ae333c6708cd31dcb14fc7724c218c3e1a3c2478cd90d7e30829e2c48f01214f0e9e1863d0c7236b29e1ce170c8236a26dfc05f087936e632791aa96af08dc6c3495992b22d5c6dc8db51b7e334402393bda77a36ca6dfc23d1b5e366c9118dc09b732d5c6dc8dbf19a136e65ab8959008a361c11b8db89b7f08f46dcd11b1b352d5e4ac8dbf1b7233c400380552786334422c845b1b6636dc2478b5708514f0e0d480431a6e461c6b053c1835a06ac2a08170a77f184c30a8db300a6361a6dfc0070c3a36fa96dc05f00ba016c6da8d9b15fa353a583c2431b5e4b6c6c3495992b2001c94e8db3035e06b45838029082e36d49dec44b00a94a7630f923f891e10b25abc5131b7d25660d781ad12b200a4583c1fd1b0e07fc6cd8237111125666db8cf10b1a06a42c081ab082a36cc24c8475120e248c35d916b0fd2205423a84551ac2134e0f384d2922f126423a88b48d5b1d440464093835a06bc91f4055835609b46b04007922e024c0038db300a6011c6c38cd104860e741d4828f122e024c6dd8cf1000e36cc6dc805300a234dc023802b1b0e08243ca837119a21ab402a8db500be114c04640558e8a0152356ccd10d5a114c6da863f1b811ab66c3826517bd01566068d4e800f024c6788dbb122e185c23d805504ca361c0228cd108b2013c69b804519a200ac8c587e90fda1d7c3ac89590116001c35680bc92b3013c69b804519a206046b0405581260e741d4828f00aa36bc6df84258c4a4e8a02ac5810b1a107424f809319e236ec23d891700560e741d4828f1b0e256466880551b5e10941998dbe884b10940cc8db8884b11ec30b81a9160e04c427884250fda0adc1048087183925660d48b57008634dc356c1b31ac1024e48b839d07520a3c3568d0101263374022895925394eee23a8a48a53b010c6a181a9253a35da9dcc1ab17494ebe87a8d28974b09b46bb4093a1ea1ab448b8ba51bca340422c82450c2634a4709875106e23814079885123e6369c049862f1c2237c429f9114974b00ac029804700a225646c98cdd1a8608fc5d28e05181a356c419878f01e64ebc000808908a601746f88be91b4d4ebe0d681ab02f247e40b88dcf068615041ad8df122a6369a606c05b02fa02225d2cd01047e1d4c89b92be9233028405f46ad92320e741d4828f122e1ab460693af04c616342c093b9083a11ec24f81ab174a06a45ab839d0746332c0f2840718354ee61ce83a9051e245c3568919181a4ebc13181a919aa0144663929d199530369d782630352011c0218c0d1a724a746b44c0d8b021634023849f04c630329dac44b1add4ebe0158cc3008e011467b895919da185c35c8241106644dc4268fb319f2112c317864a92331ab448c93af1f6633e29d7c9170056448248cc6ad122e00ac1ce83a9051e2464890c05f0d72184412284530c5e10c248cc02b1f66098c35c8245275e1d4c3cd87b905d20a549da80511a7a246469191f304ba36840be863d224235549dbc35b1b894ed62c68581093e30346eb53af8c2216340d685870b02162c0d79107226e0824905913f1bae11ec22c918aa74f348c9d38da0a75706bc0d593a7858603d2920c0ed0595351689b87b8981b11ec52446ad87520e8c35690f5059525c61ad91f8907f06b40d5817902fa36246a5835b02dd1ab69d38c0d0d5a20fc1ce83a9051e245c6a28959035e06ac9d58bda907f091466646ad848225c41ce83a9051e245c9d38d4512b21ab4104879310aa1eec9d6883f035e) (q (ReplayFast.packedGroup 6 0x221c0f288a691cb00fc30d88e5068d303e87a8d0e9697214c54c495999ee112c67c494b9bc2112c6f749238c3e011c91f491792b2245c0fe81ff2766222248bc0bb0352245c02280431246252c5a58ced230e34d25a5c0bb122e0e741d480450512248c514804312b22d2c12f8ce69697252c491839d075202ec48b8045051225640d481ab169633dc04e826d089633e467e8fb3224a0644672918319d12d2e12f8b4a9297248c1ce83a90176245c022828912b2252c6758d6904be429c3c987bb17be4ed47d991251af2343c35993ac929701146ae49238176245c021804512b209046768d351aba0e741d480bb008a0a240d98959073a06a41d189f305be101c4fd4917817625640d681af0052222c120823b012a17e448b81ab110e06a444085f903ca229c049839d0746439c943821724524eca48bc0931aba357c6b1821706ea48a2200d3b51ad100f6200803d1b92488c70148e5a1f6462a268d0a70c2a018201ec0bb080207fc4b5803d09a2180e22784551bad134601e84010c0618f4116829512461a5c05d81ff12d6086c2688dd7244a18bc03280a1094a494a268c1af035a10040ff84d10052248c2c68581017625ac48b44d1807a256435f84010b1a160405d81ff12d6126430180fd12460ea41ce80450512239423a916b0fd21fb440a82b709a2429c68984a51b1900f64ac84010b1a160405d81ff12d6126430180fd12460ea40d6839d035e105c014804500860a24472916b0fd21fb43af82b7214e344c69a803d1ab9239602281a9181e2392491c40119ea488c6844603817610040ff8959035a06bc301892319f637fc359894b082e4b1c0148295008a0014120898ba14e254693387929297248c6ff80bb080207fc4b58ddd19f625640d781ab1bda112c9e380ed1a49248e05d840107520e8c0d781ab1296011404989229297256405d84010c0616342c081ff12d6126400383a9073a0a244a5802b0086262c963829512a24eec6c58de7181e381c6a290a692a333dc22a8950931716342c08499131630945f18c0f08ea09046764c0f8482362a4c5d297277625a66eb84a31bcd252e0d681af005217e430386cf0d1d180e12b894f0c0607fc4b585ed08aa07fc4a5911b0a2125460d48ced1a06339c30d82410d7e18b4903921f109a44dc1058117169d252e4b585ed129633b4681861b0482039403293a89297097c23a8d9524764812491d2410459180e67d825f000917b62f68cf6880343d420045118b1a161c2c0858b19f2097c9054401873a0ea420082891bf602ec4ac89230a22180c12f90a70f2a1fac4a5916b12a1252e446896a8c07360c14d8d128a23256449183a307520b14288839d08020a244b486031296097c8998d8c92d302ec4b4896b835a06bc20a8047005125a64ac892307520e7420082890b1a06a42c0849927662392491c3a307520b14200895919de33946768233053628aa288cdfb12b20ea41d190f5058a14446778ce5094a4682288c3a3075243d4162858d0a220e7420082891bf602ec4ac8581089e25a424c892312d6097c9dd496b9b063d146898637094a028414d925292d30e8c1d482c5035a06bc023802911260e7444682d524c2228a491cd8b1a3e367c12f84a50536303a483ca9f13fa02e452348e593e228c405c8a288a2343d428845ed84be362a288c607073a0ea42008289000e17e42c68581082a126434786a91bf625641d182c511ca241c9d989231b3e18bc2278510880337ec05d8959000e16341d481ad074616040d781fd227e011424c80930052100487a82c511ca241c4aa92310d52248c68b8d9f089e129403285ec924718dc14d8d1f089208ec288490792d225ac23a84a51a3d23966778ce5094a0a6c4b54401882e02ec1ce81a9074606ac67c8dd708ea241c4918d6f0366078c0f28d3d11ca262c0ca8400a57f07f40228028969706cc5a5494f808a253a6fdd0f51b4633ec05d8959075206b41ce83a3035e0b14692829b112e224c0148045051237ec002529799f2128c68152259bce347c07e8d9ea40b1ad425184d0a3af43d489d517984da35a2703cddd1b161ad496e479980ba1e642aa4dfb84be28fa693c1ad0352013c1978199025933666778da91b424f1c68b4cd5805a00cc67b42e385c6308452282d71535308616a82dd14a50b8e51f82e314d130263988a6885c70b8c52d4be9a2f202fa421c8430441259e018802d19d9259687a82c48f7306ac9e540bb800e0ea40d6839d035e308405d87b9129a44fc14493c4929b3ecc48c845908a64f7a48cccd7089633523dcc0070176193c6108959075206b41ce83a70b1606bc4a484150c3e44fc14487b91986333466c825f006e090495f844f0f26335c66d875f0c761f748eb8cc50a7e2464446846d0c1a10a434986e10dbd1ee61ce83a9035e06b46108949227e0a2405d89590356091422d84531bf633ec90280051bda07e412f92bf0fba475c3c787951a4a15041b8888f141e028402c8d57252e097205dcc21035a06bc05d87b9227e25264a4845908b637724a4ccd908aa33523dcc0bb184225640d781ab0f72330c66f8ccd0d66097c12092bf0f261eec9d682e9244a33123dcc1ad035e091422c845b08a637746fd8cfb240a37fc0028ded082a1acc12f92bf0f261e543dd837105d20a746d181ff17d200a46ab8051181a) (ReplayFast.packedGroup 6 0x2740cd806b00de01c400681950b02162c902894b08ae4cc4204852292770a1c4a74449808a1122454d185139d211e0d581a923791e461ce85810d221a3c30e871288af211c0d587910f4222a469384571b4122a611b8d16908f161c2c685810b1606ac002920b1a26349c6ae4843846e36923d0c2371abd1e4611b8da28ebf4ecc5ab8d9a8c6718e43534457846e3632224c27d165902f631288468013017c019808d23361d4c3a884af0956441c7e692e11b7d001e05e93b9000e34a403b806b08ad001e9dc80bd000e356c036807b08ad001e0048cdd089237940038dfd035206ac07a809d1a0235dc0e589ef0366350c0ca8dce801318cc92081ab00122832319d3b9017a01f403784579be2114c66e40bd817a3794224d3b908b2337470292211b9d02f62248cdd017a0262224d3af035e06b420a80bd005207fc6d383a90746036445484531be23ecc70582cf054a224a05ec4491a0206bc0d6913f1b2600dc023805119ba350c121845708da43d469480a100b235dc0c081b3011202f43af875488af381422b86231c1912764fb8a41017229c222bd3d91c19114631193d88893001c6fe81ab01ea3794224804119ba11645d24449800e37f42248df11f66382c316841701ea379430981ad035206bc04980cd095200a41a082571b4e07f46948d9300c60a9401f8237108511260d58449174903d602680f48893001c6fe8453089633746f2804101eb12448e240b58a261bca003c0071a0203d40268449013211240378da7093a34a42288df1094a02d46c9844f046e2fca228c0f5000e3404026844900e24a5a224ccdd08b603d420a80071a02013422484a91b4e337422b849d1a52016405a8d93006232f40d182a301191126224849d1a52337405a8d93006237c425284511b9e18cc121919a8c6718cc31b8e0b1b4e384415d926e889302d40038d01097e0ea41ce8448895306b40d781ff00fa00a222bc0b50486364a07ac4bf0b02163424b8de5093a34a405a8d93000e340407a91c504ae010466e845700b2090c30d803f0f222dc224ec0b51b26001c68084bf0b1a16040d781ab093a36ec07a82570f4201dc25480eb1bca125c14a82bd057200fc30d91c51c16369c020863519ba08d402e884390862dc23d0c0b51b2643d40358cdd00ea369c11a849d1b7606ac3d082bd01e11e866f8863700d243d40358cdd08a206ac70584a30f4203c2254c0071a02013420a84bf093a36ec07a80b51b2606b40d781ab00ee03ac01482bd05720bc47058da7046e1ac44a1449d816a001c68084bf07520e741688449851603d62c681a90b0206bc06980cd009a125a05ad3b9016a116c66e40b5816a01c42278df0816b001c680804b03fa06b40d7913f0052105c6f284491be100260e58d76800f02c40048d2901ea02d40038da681eb03d491d8cdd097e16342c080b1093a115c9d440b5a476337410d924101ea07f491d8cdd001234a425f858d0b0202c424e81ad035206bc05a913f1bca11d449d8b510052013c8b58d76816b00b402e808d0ea23f34079875303f616342c080b1093a06a40d5807700e637c46ad840f0c6e454c21e8149028e2e6c59e80b50e7903d691d8cdd005a002465e81a31b26116c121861501ea369c02e84a9011a2bfc59c40f5801234a4058800780ea001c15c80f4a477002491d8d289b9306b40d792be8013002466e8dc9094e12947058fd11be1372625f858d0b0202c424e83a9073a06a49298de51b9240d4148525388ea2ab28b5c1b31a85002625f858d0b0202c424e83a9073a06a48b58009007a0a3c03e92531be100266e780a122d64eb4705920f00b203646f8845124ba0a5400453b586b608a29d6c0d9057600269378008a2d749048b553a9a06a37928b5c45b00b2369c7098753220e00b425f858d0b0202c424e916b1bca40d46c986bb258d4b762ad843ea58f08d422d863122e94a5e0499132a4a712946e45241847a369a67ac611047a192a07ac1af035601d407a4b4b835206ac67a81a903562d2a91fca2303c6281a91dc06b21e948961d483a3007a01d41638916a40f114c6da5205924601c404e819b1295468649180711a3e112c691518388b23782873c0df14013d1669e8e07894e12946f94dfb80fa4b1a6e4ca01149602e45564d3d8b1a161c2c0858b1a4a44ec2518d229a4f072c2528a1c99eb33d44f781ed140d33d60f981e51445339e6b0823b1abd335e11e82451b35333e1ce83a3199e28e420387351459333e2c385810bcd33260d58a0d0b1a0ea42c383a30b02162c1658a331456037c68d8d2522762554251807d1a452f8e06f8a4a972b2e5406f8be29987098c51440bb853a1edc2aa407f807a01fc6628cc301760a5448bc1ab01e102ee66280bb19a10b9e35e82e8817701d4667823b00ae01dc66b863704421e743dd8ce719ba00340d481ab01760b9c50689f103ca332a03fc03d00fe335c03d8cc919a201f4667829b074603641d482c5122d339e13186b905d1331e23887da80ff00f403f80791992336c6618cd1035206ac66581cb230627bc12081b3199a331c6938cd28177095c05d49178356332c0e58a1080ff336c21980d919a200f41d483a3199e0b1403f829b198606a40d58ccb13ea28440d981e3198e06344eb40bb84be2cb4666403d800e02ec01e8923122d30960d481ab1102))))) (q (q (q (ReplayFast.packedGroup 6 0x37aa0a2c08b000e366c94e92c51b3d038e04584490012002c0a282e7000e193c91886331bee00f402b80e31b821afc70142e7807a01cc03a8295007a015c17383a70942366c35f8a3a874f00f402b879f06e20234000802d08ad0b9e67d8da3005a4b44250414588b6114c6f6400b800e193c01e844900ae0514173800b08a6022c51742e78d5200f4224801b003a022c00381a90cde1834310867d172a4f445a78bdf01722fc20a2c6a90c7237dc071c08b1a1200b4315845324ca02341b8885123be36647048deb1c32144c6e983312715002e6fb86d51be90026224803d00ae022c0038009001636d46918cf901420e9c709875101e61d848f98da1028a038c14a829f1be618f42f641459a4636d40458cf9000e0e9c709875101e647cc6d087550f76188401e800d028a193c31e82e7160d0e9e22d83a71bd9051667c8d23000e37cc7038ded028a0e9e22c88111bad0516359829f000e18840458e130eaa1eec0a282e88017001c0048621089200f402b800d0116114c3178b9b00f2253c016808d23361d4c3a88371220e3f34428800b1a360e9c69e8d2b253a4f8a1d3cd2f000e188400e864f12d646aa005c03d094a12c400542e78d821a9c14a821504ae0b9a005c0070c42006c00583a704364f0c0038ddd1bfe380c32788351c010e9e006801d000e4a746f3864f27a646aa005c21b278618bc0038621001a007404583a70b16184c8ef918b0d5211b45d282170662002c36f8db91c2d002e00d801d073a160449d864f00152e9635e8dae929f18bc229808b000e068c65b8ce5129e1d4c3a891071f9a46dc21e84ab095e129467d929d19aa4b9c67b4b9b88a600f4006808b000e2e6c66a802d19e23394677914f253a33ea5cdc03d08a6015c00d801d0116001c2c685870b02162c046875101e62e6c68d8d170aaa44ec3278d2f0c7225ac3064b9b88a618bc01e8057011602343a88fcd01e6466c1d183a9058a001c8b684a5173636f46db864f0d8218cc6e04b9b8c5e022c229919b094a001c2c383a323e633646d1864f0d82259e319871e926b184c8c548378c6e20da2f6d2310d822c1a0a2c2570429002e205868a8013112401e80570116001c1d483a312ce2e540468753226e2e6c2f68295058a089c1658079081e00f402b808b12ce02343a887611f9a46bc317843d0012344c6768d4b014203840a28149126a002a004c03d00ae022c04687511f9a18bc21e840f0ec21d4c0fc80091a3633c46a780a10e7a051407040098c2a022c932862f000e068c57f86bf196e339400493dd19f52e6e6da8511106636325cac45308b611649f58dec8bdb259c8d78449011606ac2f68b511736114c2888d23172a2f6a5cdc08b0892259c2f6858d0b0e00f402b85810b1602343a88fcd14562e945cd920a974b00f402b8967011a1d4c89b8b51174a0b5c4194ba5807a015c57f93d09737344c8b68d9496a3481c6da8d1b1b7a18b4258919a8bdb11245838967235e00f402b808b000e193c36093c50bda481c6d9808d0c261d4c883918b0d4e11b42f980908bdb2c1c00386c1011628ac8d785ec960f022c66744498116112466745ed94520b5c51d4449807a01f422483a300ee0ea41628057001a022c0038b2d253a17b46c18d9b19de2c1c6cf45ed807a015c2f68dbd1b2a340c6f38b0788b22bfa2f6c967235e00f402b8b510f3e0dc40468b07054a2f6c5ab84590bd92d5e22c8db296a318d42aa8221167b0a9468d4b399b52487c6cf4b2d8c9e18ec36086a6960f116468f496b8daa34b24a7c0011c26115a224c03d00ee022c4a7896b089233224b5ccf1007a01dc68d807d1b36015c045800712d64b3c2248dbc92d711644088db2929f00f41d18077075201f4162808b089225545154811891e40d2224c3a3007a01dc1d4807d058a022c003864f0c761a9c3608cce86db368c14d8d248117001c224836d19ae2c1c4a1803d00fa0db4122836d19ae2c1c4a1803d00ea1884006821504ae253c10b8331065e01e402b839d0b02481c6da8d1b12d634dc6788d4f014212c4252802f02fa36f46db808b0c9e1b043a9875d0e26204405f4b07848a090c6c3436d86da01fc6688943048233324b5c94f240e353c6da92db048618bc6c391b70c42250c3fc803d19e21d64006802d01162c1c0be8d36929f09146d749438096250a49dc3a9074649bc98c92228893112400347a18d861e823afc75f19a51e8631e82bb2461115e675817f19d111261b684491996112422b862104fa358c9d18d7a88af112422b475f9b3a08d46c4445784863572224c1ab0c9209b21b6c7a108ae06ac224826d00de07fc4b583a3074e2cb40c491151b9a15041b6444988ae1d7c224894e8ebf1e8422b83a9074606ac3af893b00d601bc1628d511b5e34746ce81cb05362842596cdc50896370a4a1c621050e085249dd24f00791d7e3d081ad035e01b401e804112761d7c0ff8029082e46240c88942929f362411b8d9c8f43358c22bc5870b1606ac04e819b031e115c3d081ff244625ac2a89115129609b46bf4843892647123d0c4570f42105c6e4809d0336210c6c8494383560264136804712951e8622b90f5013a1e840c785870b16066c2a78457035a06bc0d5826d1296248c89f88431e95115e04e818f033606ac03787a104da115c6ac47a199ce1e842248d5c88af) (ReplayFast.packedGroup 6 0x1d446cf91370ece190c88a903704161d142938343021a053c6a9400b82f205f49eb4001801202040458007035206bc000800b005600cc01880e2801700040058009000e00b402a80bb0546015420b8433095201349ef40bb8012002c0168417011602ec254804d0092012c6d98de70d66068a05dc009000200b402a808b000e06b40d78145227e0adc0028dff1b6e368c30a80ba828b367c87a805d028a023215bc61f25c505166d98955028901560038335001a4712016c00100160024045800700aa00b4006805700ee210c6db83671b4500b602a80010016001c01682a38546368c02e82b701160b9c87a83679a4a4b4442042e7800e0a8e1d483a305450ade00383a9074636dc151c965165900b602a8613083a002c04583a907460b1c0168d9b1b7a449459e8be6828f210c003402da1ea25540168059011a05163a8837101e621442508b38805b345c01680bb80ba1daa02ac00b00fa3ecc03e83a9074643d41658dfa805b16342c385810b16475a000c00b0012022c01680bb001a0134024804b028a015435f81472756068c3098001243e385c6e8921f1c2a3b949f04001801a21344289107226e0dc43ab808d0002016c0bc82a31a624f046a042a3854620fa0d1c1ab1b1634e430a8de70c5a192c4288371000230346e1817912e2354a0a3c6bf009a012c20b808b000e068c6c58d1f0c2a0164046837110a2192c3168de91bd6051c6f341a38096012420b808b000e06a415b917b08da034c12b82e70ea60dc489b88511066487c0d142e7811a000402c8d0b0302343a15bc1ab0fda1d64046800100b2016c0bc8d0d1a5e0d9c8fc42a38226082a0d1cd951b32365c0a3c64f0daa18748d5414581760034016800b01160514046800100ba016c0bc8d4d278236920a2c0090176012c0268013005a002c058808b06e221440a281a300ba051a0d1c37110a2105c04580071b362ce4327863b1b5618746d686d50c19051e30a808b0ea644dc1058833076a0dc4428875101e6068c46d92c7094232ec358824905462b8a0a2cd8b1b0e360c30986bf0c62192a05dc02d0016105c004808b000e06b40d784a9017611b424a82b705ce02343a98751220e03cc0a3917b1b16367c0fe8841005201dc0a242e7835a06bc02b805d005207f46c142b7801200b405d8007092a11b400584170952022c17382b701190b9e003849508da022c3a98371220e21440a3917b11b6367a15bc1ad035206bc0d5805700ba00a46cd8d9f11ea245435f917b0fd2357c40a84d281774714004402d8012001c01980311e92250c6c5400b8012001c0d5800b0c9e02ec016802b006600c415b849522f10ade0d481af01aa0a1c7a48d8a81c70cd406a8287088a4a746c5402d8102022c00381a9035e0adc07180cf108603341738257050e1fb4016844485cf11b449a833481c70adc04580e30ea6023402f805d00b2016c6918da11aaa4edc60040e38162022c003858d0352161c2c0858b035e441c89b83a705ce45ec23680d504ae0a1c41980e324150e9e7a4800685cf06ac8bc42b7800e022c006804d00960e9c15b846d05ce441c49a8dd7066a362c35f9264874f012c026800d0162022c2c685870b02162c12b82e7220e44dc419920b01c6362a173c2e70ea60232173c1af0356017c02e8059274d0ade0d480d281c7184c206808b0346017c317808d23361d441b88fcd10a210f422487050e0e32e40fc873a8177022c00381a9035e36d402f862f017602343a98371220e44dc42880e3028e03549df864b0d521e420a3c46d092612546db917b1b65038e045800704ae0a1c4198d86817706a40d780e2805b0adc419400b8012022c0d681ab001607fc01682e7028e37cc31686b30176487c4288371011a000402b805b02f235549db816e8177022c00381ad035e375c20a804d005202ec02b9174828f02c40458007034606a40d7805f0c5e466c04687530ea20dc488391371f9a214421e83a7197e115c2248de7028e1254419825701a911262e1862f0c264ae4224918a88af32fc2e1862f0162022c0d1804d0096379c6ca861325b24ae4224c46125c10e9e04580070d66128c90f83a7009a012c9ea43a7a38a0cd624984951bb90b9e0ff808b000e06b40d7802b000600cc018802f028e1acc05d91fb028a01d4014841527aa34e414383351bd102ee2c681a90b0e16042c581af241602ec6eb4147835206bc6f380bb1b2905160d481af1a3e02ec689402d801600240458007035206bc0168b5101c700ac071402d80ea43d2005c08b07520e8c163800b00ba00b46da8dbd10c6245c68d40e3806600c46d98d870177125414380d4805b002c004802d035609b46bc402d8c6201740458007035206bc14e86b30aaa1dac05d879d0f3e17bc309825710b20dc434d808d00560354249849512d23772005c0090116001c6cd8da11b521acc93289431b05002600492250892001c5ca80090016001c327803d00ea112402b808b01c633e46d0802d011a1d4407984a1052a18cc6fb40e3807a015c004807500e6002c071800d073a06a41d181ab028a33c435e8ceb080e463a0a2c62f000e193c06c808b0b0e0e8c016808d23361d4c3a8837101e63f3442881451a9a128414a8966828b18bc21e85c3081e12fc003864f0d2e022c0d18529028a12848a98295028e18cc66087a3253a)) (q (ReplayFast.packedGroup 6 0x173c9bb4cf988963a421b4c30b06d133d634f80d690e721cc3854ceb83be01cc85b4ce98792049c06281be812b025442e8043037d339e7ea8f35054a3f72186c30d075533963e4877499bf01d403c8f2a99bb4c749ac871c8edf20643b74cd9802e033a5f3c3f317cd335e09f834c90c304e40ef4553a6b240dc11480790aa519ae2e983f510c119a612583cd0d020bc438b8331051517be33585ef0cd12f9e35286a317cd32d63948cb499ab435c2054cb58e6632d2669c3a10521334633f9158999f064c0ef4bf184062fc25cac2f104960fcc3508367172a19048754bdb8af64cca149c24f075505560aa82928197032c5ed4ccd87ea036490943918f921ebc10e839097e706b418690ca81d303a45f94cc9a65e33063d4877a997f03641a7439186960e441534cbda16e029459e4cbb8ba642f265cc0ab167932de376833a8237046c093802899234dfc0ef4c0f88d22cf2430c86100ea484a606c3a507360ce25f9c0e700511b7e0ef90d902e90c3e18786de97e30c340144be78792432c871830f0c192f7e86683e126b52f6e2db81c6974b02c40e349598dfa25625cdc11b00512e561638b950595235e85588d703892e5603a922896af07148558049239d2d4635080d6969f08747994b4d861e0eaa5a5c5f70be61c024a4c949067d2cf60ef90b700e603ba59cd0b307f50c861e4832125852c7600f8174960f1b6c3064aff8926136a571c7251921267e12583c90002433c144499b815609524b8c85f0c66035a4b5c321075525a62e983f50e45259e352860c92cb0c8414849598df218324aac6a308cd253e1f683aa82570f2c095494b829217140e94949874a0a423efc6651da51eae3ef87aa927704841e581c692330f2c8554917847e3dba301c58d0c0517b62da85ec91b718c467a487583524e6a431c3bb274121661208afe9087019492e40e5889e0392175c23b05d5210631792b8907f11548ce4695801e1a5240ac5bd21a11fb62728b1c8fcb130c9c847bb83e24e623dcc5c527491e8e0178c0c8f3b0f449834799876e4bca3b3c24324c91d8608292748eab018c815473b877614a21d3c3bf074d1c1e2ea8b4a8e0b00fc96c46b180d23e7a34dc3c726b904ae2d9812a8d1316ac987467d847647ca33dc41723d919de1f39128866b06a43f241c3878a070a194c6210669040619481008cdf0f1c96a464380a64532211c3e922be108c38f46038ba6035c42f90bd0c721c022f6c48f0906469438a458d87ce4dea294c5a30cf514462d191dd0cf513d62e684d38aba1792254c1c5272e0342250c59d02220efc0dc41778b9605da22bc5a909aa1782224c3cf265111168ae81d2886717140a081d2874f16940dd436d8d1245621b3c3f30d421c721a8c5c70e3e1c6c1ea8697168607521a7c3f503b50d0e1eb83fa866b012c143821885d30d441c5834e83a3171c89781d0856f1c14383873a8547170c27193850a59040608080da83470174250414f807e186c3ab4147828e091411e8f4c828f38c411d8e3281c7078c0f58a068177187c9ed4093801a44ca02bc4f504410006000809300ae336a049c08b00ae024c01e83a300de0ea403582c5145601c40038a2f1296248c19a844f1bdd024e1b38057000e161c2c58843028e3d240a7809300e201bc035806d0a9e3d2c4a581af0352033412b91c508da001c0a3808b01c602ec1a1414f800e0d9c7a4814f013102ee30d80ba829f0d9c8e28007035e06a40668677028e0adc421805700e201bc035894b029e0a8c07140578346015c0388367252d068e174800100fe001c7a48cd100ae022c0d489490926210c069800d0056012c12b8fb3224a33344198cdf198a1e4c35981a285d300043dc40578002001c0d5805700fe3d2448c93ca80af001c0d5836706da015c01e8f4905d209b46b78d73074e129460743a7835a06bc4cd899f00510ba63018ded0896377202bc36d06ce022c00383a9074606ac037806b058a0e9c02b8da11bda348c8f9829b0d7e1e7422287bb0c060ba430f8f4904ae0854288405786da01ac0d580571a4a113c219405786da0e9c1d1806f075201ac162806d00ae06ac222840f0116001c225844f1bba368c6ab861f23223d240fd91f30a2a33ec3cd922b1a7d11168628a5c874f01ac6da8db71a36113c8c9436d86ce022c00383a90746248c421803d00de01ac162844506da4ef46da436d80da01bc1d38da119f235bc6aa863106d9111603581ab234210ce1368d0e874f01b403783a708024a7c6af43a78c5e06ac136844b12b2367c6a9836d8142072c43a4367801a010401e43439bae37746cf914f1a3d02ee01f80ba81c7361c6d9803f01c50cd61b68db68547022c151858d0b0e16042c58da91bce37fc6f992b522750a8e4aa83a907460b1c15142e7807e186c5b842b7835206bc0668683019d0a8e0d580f114c23d1469e84b11bd9068e14f9266829f0ea41d19180828f06a40d782870199051603a91c081c7022c00381a9035e033c066846d04ae0a1c6c3861b0177462c87d8b70811307cc0f68ad680ab079c56d402d8b0e002e1d18720801300244ec811113ed002608b8113139d0006040808b000e0ea40d483a3001200047a48b5708a611644a491831bae051c006802b0092012c4a68d391b16379c89282cb0c2a347c02c829f169a002c04487990ea6) (ReplayFast.packedGroup 6 0x8c42a64e7b9cf6112c73e4e819d02415a4a4c9490855460683a913fa27e3a2a73ac07b03b939ce739844b1ce91c5e1e68716a2f711ec7675179820604ba145c1fd051545d62dc8716a2d70f048dd40ab81560eaa8aec5970b32282a071c5d501c5454e2cc859513fd3f560f888809c9b393411e8fd49f3f116483e494f8356253a735ce6b1f3d45361d981ba85170804145513f88963a4a83ac45308b241d289dc5950b2631e2892c5950b262aba19ed03508524104311833c9d03091474050dba1b610aa68fc3cd1a3d44560888182970f16642ca8593170d2526029894881c7038c4e881f113dd038e07181e7139d43ee1dd82df0a2143d61e6938d0e2d43ae4e981eb1419436e1e58127009a06fa735c245047639aa868c5b7092d433e50789ef0e76286a864ca5912962992862c39f2385427e2cb8595156d143e28792e8a11725a41fa844703bd022684584531d310156044805501122ba40f88b40811307d4044405583d60152830c61f0851413e1cf8397067d0dae1f786f906d540de03892b2a0571e040e9496b808a4a3a195c32b12d5406618592789cdb2d2c3e34e639cc608dc1218e6c9cc7398c11e901e9fbb4e544fd81f113b925261e4804d00a22522799cf33142d3f5e1d2839b067d3e7e822823d1ce13dbe2ff84ee86d301cc03a836890a7214c0f981ed13dd3a4652f82d514912f767488bdc9dcb42c48b44e5d853e0a6c7eb4bdd94b639747728bdc9e9b0a7c14d904e9e970a948304f458bfe17cc3764f33941e0b5450846b184761ac21a5c3dd06953b961698a2c9d933b240f581f5142d3b264e881ed13b932de19d86d5192632da748ce91147e0b7c5154ea98b7a14aa58ec017163909c633283bd04e13a4616a82d9145139a630486010e0139761698a449c670064006813485430f840d382a09c6317140a481d69c3318242fc86f29a970fd46a54529817219842944dc9821e05041f08dc885530b4c1544e17a7024cec9a142a984920aa270ac5810f4e022a708c5b122ca1c4a706c1411b93350c219418b83163722150d0b10f921f540e782a10691382e8f38211037d0c6699f83189c1308148194cd583523352703c3c524c133562dc8cd49b9f0f7c6e747ed8b661fb2702c3c526b905be08283aa81d703ac0b7401f803e0c447544d4d87ea06a41e990e31a990d8e062811f037d04161b181048317217c1e291d107ea174c0ef835f24e2035c0d4810507560a0c13f818b037d380e10e82ab85561f3c1744e01a54e085c31087109aa3003c6a84dff801e00340764dfd8b9e1c82075c01f003203aa583d0d7160e163a6fdd1cd0e3d37de1e1935c9beb084c7e54d4b8356438c6a54105820a1b7418a4df3860a36961ef8da49be30edc6f84dd79eb204646eb93889be3167c9004ddd8b6e047c6ee4c918ba23242065c3cf019537be3ce8dc88b13427c9aa91e70c8608442c44deda13e4d543884de9816243ca6f3cec923ce3f3a6dac3051b6937961d7831c84b7096c18c4ddd818e07026ebd39701d10a5e14b8348981f16146074dd38226434a6e8cdcd0f05373e3c287cd19ad373612483b50e7137261e291ca99af0c1466b4dc587721c2a6e1c00f003e04ca6e0c3d1075536d61db8db51b591a1e33a868712b136ee1fa81ab21c636ec38a4dbd803e00640774dbb8cea344a6d9c3e91b65367687c8798997f1a046ce871086d70c4c1b546d98db232fa1b6c3d106d936de86d8dac9b6b045c6cf4db38786101a6a0c67f0e1d33060a0818286370c6c3eb42bd81ae0af49384529a68e33042944cbf8b621bca3a1c3c708090e3610d80d905890e2e6a0877885070afc1414115871604e465f82ac821b043408a8742855f089c16242ab855e0e341554daf822e0c726d6c3b70b3e045c0dc494b87be252a6d5c5f30ddd36a69ac931d0e45369e3bc87c1063136960a485c5069a4c8c0e94da385e646ea6d0c01704a9367e87c831c90e716941df8873074d3676147828b0097012c9534d9b8096012419b4d23879a348c2024d998a723f6a6cad22f0e75364e1f282f3221536461e68cd092cf1a8c4b34145859605141634d8d802e00340684d8b804600540664d89879a1ba42d887169b0749c41f88d83080d361e1e088048b1316bc24f85890a49360e15e80d69af70fac6bcc3c11aef0dcc2024d6387ca4d926adc1ab24be035a6acc251018648426abc6050bfa1c026aac6410e0132d682c902304ca3bf20b3d323069105860b3816100512b8e65a8ae29aa716bc89e4d51801a03ba6a7c3e924990a0e05582829a9b16e40d493431a26193c06b4d4b8b6a45643398d129a871e146a0c54b03052e6e09583cb035216dc94683350d2a2e6c48c4c93866e189419d4ae395c6324a69fc3bd04d634f68f1870a929f0c2c4a743958f120e520b7c07302dd34e612482669a6f170c8848821097215cc2974d318d322f7a697c4e3029214ba696ccc104cd21ce3bf88729a5718743644d298272060a693c5d321ad349627184458b8a111268bc59f1a2d348e7ac83332701336642e804119b1347e2dc8f5906661c5a685cd0b047a090c80c4d1d8a96061a68dc59f0766345e08881b882b7056c8ea4d1390be035c2e9863919a9343634092ee9a17397411b8e689a130054013812e9a070f2437386870e2102be2c280c1015d34061df90c899f7))) (q (q (ReplayFast.packedGroup 6 0x13e25fcc4771fe92d562e590d692d718e436192308feb0d643fa48db8be617f4347484f80b2116c046422381e63f3486082229087185432548078142210a3dbc3c510091e362e685e48ecb3d4c73946b188ea239201cc6170071148e290931f0a45199e3338c050c8a2fe2333c6470c92328a257c5ab00ad0ade11e86310d7e0ada0fbc29d0472017496691ba80cb019425291fe807300e40fb443da206176a212c0e3247e27a2204cec913d22a640f48a2285db3f744f48a9903de281a175c64d0d56199a161c61308b248ca15bc64b24d246ea13cd1a32365081e07f818d02e907de23d918a80ff116413c406190a6288c54c81e5140d015e1e387128057109426a80d30d8a00ac03f805700c238942258e231c4e114471540618c763ecc21f8017220a33f47134057884a135406986c1005638a430888070d52015c71287dd241e386c1768e1e80af109426a80d30056015c030826d1c39018621284d501a6201c33b8a8f23ea291a02bc42509aa034c360802b1c52184440386a900c2015c70f82c314b9015e11d806900ad018621284d501a61b040158e29100e291c54f82d51df900ae26a80d3084a201c36086a91fa20adc103806b24c600ac0308f1d1df23c5c11d861305d5018630880d3005617540308ef7047618c4325884b109e1e34079823b00d6034c78d923d0d62003c14a809701e205e40e481f71da1018630880d3005612fc030823b08120bae035862f0c96212c91e800f251d0186069806112d63b6a015c06b24c60bac0158ef308963bc2015c43d005610269108f0a805708ec308806b089612bc3cd91371e323c240cd8409012e3b84015875784c22dc2257c06b0d620a54077800f012e066c784443d9e36112c78a42eb9e3a112c78b88db1e45081e15b8fd109aa034c21288070d821aa4103843d05d6011c21686231e4e3f441758047085a188c81a84af1dd50bae3ab844b1de20bac76547579de63b34175c3f905d512be7e8824104c21d5c779867d0f3644dc17384af1e251d5e22584af1de219f414d87b6895f011c21686231e4a011c21585a7085a188c2ee88db0a06005c8828d050b1d10f675a844b1d663adc2288eba840f135406984bf0d5210f4120861500c218c4176864b1d7221341309137040d018630a82411df23bcc130862f00c2081a21ec4d50d5210f477c8eb91dce0bb481a86131e2d10f63548611087a3bcc75a82ed80c60bb221ec4d5087a33dc756443d8c221354354806505da33dc76242ed84760a6c02b42b79fa213540698425100e1b04354876500de300417682b71dce33dc76142b78c5e103c06984bf03f2090430a864b109a212c88391371f9a0adc103826119fe3ae403291ff087a12ac2578b55007e1d5c96f870496ab33c47914207983a2d5460f820716e20b9c23085a3076e00ec85c847e98030bb42258cf11e2a011c21686231e490bb60378f1d1dc618446008ecd07f20bb2037c06f25650bb6120826105da0b9a678c06f11b63c5c3088c01a4a200ac02280471dc23b2c120826107f22dc4176cd4505d9201e36288071c41236e02380970aba10aa403c6c509aa201a3b2c06f18020b0c07892fb0ec9201e4038f030bba3b1c13688db07ea470246dd1571e05201e7e88f0119e2112c77f8f03008e17742ef80990856005c28191050b1d109626a80d30d821b143548425100e3bb478288db08a611647808eff1e0618ec7d9843f0aae003421548db99e2236c780863b1f6610fc00b910519fa3c0a46dc23d00ba236c42883710ece023476e8033206a3bfa403c80708a64f3a67bc3f923e5201e26a80d30d82201c78f863b1f6610fc00b800d220a33da67ec5df04f533de22c8cfd0bbe155c2158cf704f533f62e48f1519fa10ac216851b23f3188c85a4807884a135406986c1097e1aa45238aa1153e27f423088070cca2aac3378a8f23eb0b7c51748078b463c7477c84810fba201c75c877f05d60fe439d442589aa034c36086c5241e10947808f1f9e363c7426a8ecd07f247cc22c8f1308a23c7a212c4d50d8a034c2128453145d47ce5238a9f1dfb2a3c332866f1555109612182451dfa3b742128f06a3db2c7459e4135825e4d9409a51e3a3c62b543328ab4a3c7198432f8ab6a3af0f140df40578c62015a150c3db075e0c141fd82a10fc14756088838b1a2d472e1e182f5080d47060ef826ca37b17341f381de80970cc402550cb8792432c14986a6813701b4021809aa377017411c808ca36718dc8d951b7a3a2027c1e182faa35f172498151ab966a2c2405c8ae0a34b16941df92f097cb19845f251a1836e467640785daa3270f1c38851918b2616f486991f50bb532461f38c90a16b169c2ab90b492cb0f241d28964a313340491781d2a30b0f1c668515d87e61c7282dc59920b6454e3988a08a0b716648ae91530cfe16449b4873513f5119e33984669ed3037c5a14d3181be34c20dcc3b703713d4e22c845320b534be2e28d2e907f08ec41f469583521a527a8c1e9230938c61ef8e309e9b0f148e8495584a6255227ac5a709e91eee1db87ba87530ea4000865b073a0a3a051c06901452fc61ee92f890b716ac42d45118776144208dc3cb02362fc419f4e8b88aa3a2a7a5cf4b1ea23da414e8f529e973d347a5904698331cec60c518587b610ca864d0c91421460e026842ca0af) (ReplayFast.packedGroup 6 0x1e42005c41510f61054005801d135a1cb200ec01501ad002e67c8015003a008c2e5800b0bbe22e420b80d701d9105e00a8416801700540058b549117172c38d4887882a21ea440d1710abd21ee461888b11f91e46390871b07de39a2376c3ef0e411a361df81bc8bf303642fc468b999e4742304c5d322bd181e1f48ef28c033f6480a82a51e8517e672e8ce68acb0f9c8e54415882a230c44584151e0514961b9869a894f0f1c67f871489470eec68b44998ec20eaa20dc3e90e39105e20d8417200e12c479d441b802a105c25184a51e811066227845b1d0d105e00a84171ff23ce42538ffe882b458400ac41b118626b400a402787da077a00ac41b1186005401384d519e21a0c20a84190b52362c24c40158a4a005445a4525804e106c4618cf90bbe17743628e2b21ad005601385251a8a106c46188810c02169c2b286070bf2005401180d50d2617e430486ed119e224405c86651e4d180620d814b11851596013841b1186149433783c70d864982292c525114d08e680d90230472397a292c0270d2e007401185650a4a1a840779271116a225c45c8eb3110e11843c380df0b8e4cd22b2c027003a008c71286a111bd149645a88b9098222b224bcb391ea1106e4458026842f11d42398ed2804f009c76e8027097e106c678936f042d106e01388c91c5222e210bc6070bf2196c34585a9092e00045aa402799f2085c013841b0a4a15947858417082a26b42e5868d04da1e442d485df0c024234225907e8f23005401180cd10f5159620d821719f200540118565135a1a3406688d08d1b16ac4cf839d0e2915960138f0a8a4b009c78585251a4e085c67c8015004626b44af8ca311a1149669385d30836009c10b8cf9002a008c78589ad0b4e257c75b85a90bbe033c68487908837085c30385f90d1a009c7858417082a267c61284011159009e20d8565042e33e430385f9004e3c0c2e5866f261a149434740279b16009c47988d18c0e17e434685cb10f616a42ef8601200921ee30385f90d1a106420a8944804f181c2fc868d1b160fa401380150832105409a887b1186172c4688945a1ae127c300800691a3181c2fc868d1b1616a42ef87918c023c847cb81b3110118064a989cd12c219844d8441b91a2085c67c8601083638543c8894511851e4667c841b0b624da430387910aba149600e8015012e14944564601842e181c2fc868d0c02230c2d38b5519ee001a43dc6091dd23f54301887a91e7180446148d18b963c0a2b2c21719f2181c2fc8419082a26b4479856521a23c6434685cf270223442af928d1c3115964d683c507d2085c67c801500463bec2b280d1037e06642024efb935a06a42d981c321ae173c2b148f3935a230c26d90ff09264d0c300c7310e4e273210bc21711e60fa430386010d4e0bbc88748f3842e26b478548d5a702234628b8f588e5b234446a88f2842f1cb430386010d4e008c00a80cf042e3bea4cfc5ab16a9085e12583f30c0e17e400a83c305de0a3c144865b0d163bcc4cf82169e1723f44614efb914e1ccc464472d91920db430386010d4e4c14396494d9fe245ec8024525803a10542da894d21ad106e20c84150836141c28785249deb0eec13181ba8a530eec2944ef3878e100a1f2c2ef07c93ba644081e7110d3b7676e88c291fb1cd447e4ee38b32203a76ec88b1192132c45c4ecd813e0af48db4e8988a63a22758c3f31db9222e39a888a9a4f06ac693480f83e2203a3c0c78121993abe1cd8ca4914319fc9a1489b8ba60fd45528b3c91173c2c4538727119e3b340118015230a033c45a8881078e0fa44458e151136442a407c5db101e1eea44dc88b1172181c30085f9082e007400a802305ea0bcc10a889101de225c116825501720eac758821d11420c2c44d8205000a3b8c75786c509623ba2758cef31d623bd425886c51df51e063c085da9e173c4c7854f19835216dc86b4f1786be027a789c8a7230a1c9c4674f0b916a130c45c4f09821e060a782d0cd08c2037c2618b429e07230c39888c8928b1cc44a24ecd9d9a43ca75bd0bd1d6e217a780c59f21a512a62dc83d3268633442544eff87a21a04388432387a20c8a254c68109513bf66d68ef9a60213ea77bc2d51de309245efc0df17bd3bb6262933c9dcf16c4770c68126d13b7635082ca9db7042c9354ecd802a008c8c280d11d771a049a14eb987a6071a19dc3c106753ade30086090e0239ee1fa937a9ccb39ec229845920c914962d88524923f40a481082391cc90cee185837306752356468891f03de235275ac6c501ad3ace44388b9219a225a24bc6070bf2106420a849709320a04346499783e204448d048fd8e62265a46fc0ef24e1234646888df03c623f2468c1e903ca23424afc5ab0832106c4af4e738f1a09b2715c01d002a471401e4e29898a22d2710c5ab262926b60d485ad16a91cb6453872d119d257e0d58e2092a7254c4d6866512bd254e32e865f12a5389e2e4854e99f333e4456414d87ce05321f2c3e52329389644081e5110d388e2e687578b5a179230cc6190ead38862e6858e9c3f15ec8554cf9802a007404c8cf89a8b0f0c99c4cf9882a105c83a8cf89a0b173c2c74cff8af6457a67cc417082a44fa67bc8c9119e197c4484cf18b524e4a651c5a9019d307e22c8cf8983b0bc49504c0587e2077a600c7791036)) (q (ReplayFast.packedGroup 6 0x3cc3aa40a39db2023c229844b1cb63fdc8088041092202640678d8d0d9a16cc1e785152155023e76c86150c6e01a41198d7d1b02210472d80310d5a03cc41b81a31e860a5405280ef00e63ec411180a3011d1ab601886ac9083185431b8233257603cc958867d1e851afe31b8233229e3d0c30a88410d7e212c9588ed88d7f1afc26845798b4211842bc4e79801a44d2737c0a9090e441272ecf592702145c3444e2b85e243826adc3d322e9346e216842f091b12342418d138a06163a60fc011001a05d2268c24109a12fb63928bec875b0eb4689439187ba0e4247cc3df11f106de2cf81b68f23168c3c84611822e3c02175c61105d52d5622a8c1e922f0bd448b49679c562d52267c3f3099d216e0f78d1a86d3169c1b44065889e0192245c48b12cd028e11980a28dbf33ac36f4385870a0d0a0d6c3c710b5007e0d6801e9a2706ac689439185b20e424a4d061129134361fa8d5a922f0f446864037806e245a727c5d32115393609590da99af0f7c66b4dbb87a236ea129c5cf22a2094c6a14e418b9e350c38f4d8b8b9e357e1e383e917d3362c8af4b718256062a4bec933114524f61e8897c91070804101887787d20eaa200c03717d22dc2033c0670aaa405213cc8c504f21ccc4514279918a09e439888be84f324f444183c71c8221f40ff801b0b5619bc257865b261a45840a5869b1a121a241f488771f66492c05d90e303c610046a38d5f011635bc09f814104f1390671583e911461ccc4624de58cb64d0a6a0c3051bc925f6340828a928f46141e385b91dc2235a24dc5ab0bf6182c33f84d51c82126c05a870e9283172c390493f89de426249ec1ab1c9924de14886c705111f7e05c87de92671ca4465493183ca220a48fc4e317e5245616a83fa875b06ac1d648f98292349247ac5b51a81236616a851090cf04fc8ea43ad87ea438a06ac5b91d7100961f480130402006c1018021004a0f1c71583ab000200f432d915901a900962fd860b004a22341d683c1078a1bbc00981fd0042033411a43ad8402080c72783aa847f3c1c0d98f86846b08d41328263205108d677582611e0d009600090e31cd239741e283c1075a009444c85fb0c161bbc46c85fb0c161bbc0ff81fd10ce24c448f823f209208d473c48678bf6182c377809f06ee25f44a389370b4a0c14385886710da1f243e08daf127a23d448a81e71bae2504857893e91eb182c30148d991f225f447a4025878a21f444481ff03fa00941208d0a804b0f042fd860b0dde00941e28013025a07f4737893311b2043c7c24e6f878217ec30586ef03fe07f448f497d83fe07f4737494183fe07f44be89411cdf081448f423b8476407a734c0130036026272fd03120b2097c7874e5d9cba222211cc2391ce208d48224e5d83fe07f47e54e4f8026006c01081a9019a00f2726c3e7078e438a11fc23f046639ba721ce4302fe06047b94e439c7605ec7214cf78b8a050467b4e4b802600841ab8cd101a139062d5845709aa19fc9994e398b561e32715c1a907a6438a714c5cb154919663368e290e4215ec2c2871507361962714c39707421c542bf8658882b23448a543118df633fa165c3eb04960b2c0d483cf07560c441898415018203140144e25898a4222267c6a10e45131e26393711551131e26784c7157d38668f18a4914a6197452a4b3793d6132c4f14b338baa2ccc59b8b349667132c2668b32903b20743e84e15943a130c50d40cf802e00340674e1187ce173467591bd0cee06ac1e3866f2216101481e84989baf05241ef90be8ae71c0c2ce87d888cf11fc2b984f884a7094c2334db987e2002a6cdc1cb1eb9362e59c871e9a4f0f142d690431a4e42aa6a1c6fb0dee1832693d1bd009219da3f2c7830ffe37a43f2441584960b148708415051134262e583e90e3d33fe2e7871a80171734894800b03bd33e62d585e499ef07a41ed8cf19a86074a673c3cd0e25328e2e585ab0e3e2ce43904c919ed24332612c5ad261d2fce2cf81171df90a160a08d2484eb09d414283aa817f098c05f4049814a01240054be7a16e2e6e1cb81c496ab16ac2e683d32156410c9cb912903be02940054b398c721c54327840a910f05f444349cd80ee44d24d8c67d235209724d6c4e30b7a14b24cfc5c12056176a3fac63d05761fd4115498ba0321c024b3c65112c302a4235400b80163f224afc00b1921046e005811a92b3002c87a495380163842343c00b0d0d0586005816082ab002c0aa49458016375a47ec00b12cd23ce0058b9a81d3002c07448df80162f9a468c00b12b1233e0058db88893002c2244671801619c2211c00b08452326005937e9187002c9c748b980164e3208ec00b023922d600591be915b002c8b24831801620c2205c00b08151836005860c8053002c01448a7a26617f42354897a1862a3a448c0470855221e018805b011d21ee15c93b490e318bc42146178d72185c01f82612761200608190d907530e5c855436989ca155c28f41b7822206da157ce15075506be00583eb04960c2c7308bf3035e0ea46cd802906d20aba3c8c3bf017221c2396c24104be262a20bc4171f46393c0be8f76882f3dc471c817b1c81105600586211b71000e9a5800323350dae00891f6803b002c1b58966802b3934122823b1c95002e4438cf90016156c00a801c8047206c400401d8b96) (q (ReplayFast.packedGroup 6 0xdcc0d64039897e000c7fb803f1cb600cc0179107126a11b489b80dd08de00e476c901700963f4c12182e704ae09c4069934317f500d601f8e5b00be000c7fb8033005e441c49a846d1afe18f407e902d057608ac7a18017001a0d4c1ac803523fe1fe43ac806320161b1403380dd00723b6413f80d080cf35fc327870d202d018e0018ff7006611d43f7884f00b33b6406e80538486250c7e9403580063fdc01f8e5b006624d423684a520161b1426c402f807e396c6bf879b0fe2014c7ef8035047a090c7f68fd91fa6483c8008063202a00bc02c8017001a383c98e40639afe45b47a182b900ea1524158405d80ba016c7ec8afd1f6100d60298fdf109a1e6c3a980031fee00fc72d8033006a477c35b86bb0d5e0374805901500b22cb4800805f0119016614a82bb03463f62029c84d0ea6000c7fb803f1cb600cc122921f0fe640547a187dd200218bc962403fa02248847f6403780e600dc075403b80a210b2017c245205a3f7a001c00325ca405a001cfed00063f7c01780358c5e00d4800402fa022000c7ef8f7f1afe00fc7ec80631cb600ec0178fd300a6189c96482c105620854800807500f209bc2298f431f621fd40be80668077404401f8fd900c6396c12180591db200ec80880631cb6116c805849108a2405a01dc0031fbe00fc7ec901100c6396c034902d202a090c02c8ed91e92037432686ab0c2a3dfc01d81f91272210c4269137108a082c3699017062e188c05a4069a022486c80b4063808e066c948405980063f7c01f8fd920223dfc80b92091cb6016404788871c263ec47a18cdf10f501667bf805908b61da4805913700c50166229900115fa062488991271f6100fe034804d1db200fc7e9823700b2019472d805d24fe023e30a875306e244dc42880630c9601f635d900a80d3405c808862310ad0196910901080b300fc7e9901100b2488472d4059846e086c02e845308b640048058059001e00340268fb31db2018c3c780f304420a54077860080c7404410490170176037202cd0111afe4a7406e805904ae099476c92e3092217cc3668d8d21d2143413d911680b34a7406e82371efe00ec10d901100063f7c6bf88330f1e1e4c079885504420a5402c90150c020bac1a0846d0be610b202cc6c50c761a9c21f85f50a76346a01fc053017a405a01ac6310c5a3f6480a807d205900c69078fd8800700c47e98035000600fc7a1403781de0764055403580623f4c0018f431efe35fc72d802f006a0164800803708b603e481a900b20221434241827b139900de7ec8e5b068200dc31d901480b3396c01a8fd900ba09147bf802f00063d0c229808d0ea203cc0d1829510be03c201bc63103ed00d67bf802f006e037401a9121200100d600180351e8500de0018f43006e09147bf802f00623f4c6bf88112016116c95e808e8063000c7a18f7f00760904031806501ba00c44269137214e20cc76c8257009a12548e740319cb600c47ec824100d24004229805f00b221643598ed9202a029457d4069806200d47ec40659cb600c47ec824100761ae430c9137109a016401a900080b3114c438403580ea446a001c0031fa600c47ec8f7f007600d414a829f202a016406e91391cb6000c7e982411efe00ec30c879506e21ae40188fd90f461d9c7d8900102a2404202cc0031fa600c47ec8f7f007600d414f90150c7a0a5412086150c3e3d2476c80a104be1004236842d001a08b201ac0351cb6016403480dd1e923b64396885900ca1acc229800d202a3ecc800406984821ae430c826112a10196120861501421cb412f84010d7211b48b180dc806b011c01892511fb1000e7bf8627000600d40178ed91cb601bc7ec867d0f3e1fdc81b900100ca4b8c80540038006396c03780031cb6189c7ec867d0f361e7c3ae87f7206e4004032900b124640d497180dd08da3b6405080be8007189c0298f7f1afe0914034817d1fda3ec480880031fb219f43cf8371109e46ec80584531a36400429d901280070d6c57e8079045248a480082950c5618f4229800309624052047c2c1200101a6122825d0ea23f344d88fd9206a483c800912100ca0374247900a80cf48d480a403f80a64a3a01bc0fd202900c601f8ff70062396c01b92932001018e023928e807f018c01f900a80c7018c7a180372002019c3ee901480cf018c7a180311cb608cc31a86b508aa1ac49458ed8807f018c7a1803f0062396c01b900104663f4403488330f1e03cc0338fb1255a4042034c25704c2097c06e8ed90926480a031c03f00c620fc80540638062396c0348ed900c60a6c06c841d006e4004038823305a2086c7e8885d202a0b242aa8a5d0f3644dc30c82e701ba095c2498a5f01a6107c53187ed243101a603180311cb600dc8008233068e1e3c07985551fa24052018c08f1fee186c018805d006e400431884590c2e01a43b582b701ba0a5480a8b2d2015023e02e8037200208cc04785550cfa40543ee8f42811f00c43cd9137214e186476c8f4901b901a602e823308b2068c07986ac806f01a430a82230146396c01b808e8147185411193c90c6e08cc6be8d810d7e402c05190a709a21e3c3ca86b901e63f343f580dd0cfa447c8d989230b863fdc472814f08f211c471284e30959088e31b823308a6113c2258e5b20163fdc05180470132429c035878f1e86) (ReplayFast.packedGroup 6 0x10b41b442f98b962a9417c42cb887e4bdc16542f991560ffc44288b7112a0be4260827a87fb153c1a0c63f068107661e7877d018242ac06281d886e3173415d85e50b560dc21eac42b0852003495142f983ca21fa15dc2f906e20d5c2d585cb154a0aec1ea8895111e02e41fe81e50296221401580d687ff0f641ed891a87fb0f6446c43d5857621fa111c22325a50b2e34f888a85770aec23683d5059616b40d485cb07fa0ffc34f843f08021454281886f233d1006206840f20f10ffe2d681a90b96222c390839707de42ac0e28d5712c2141a1fec1a90a2e143c8cf90ab25124792165c3d50aba0aec39988ed138a0ca4165892c87ab0aec399856126e6231c1d1837085f31ccc161c46d05f20b0a1d1c5ad029606a42e59381268643cc9c5861d0cda1b04245814f11150aee2ab855b0576155c236855b06a60d641b8c72911990d962fa846a86b316b40d485c927024d0c30e866d03f2222c34f80a3012245cc245846b1b8603521a9c733118d0d1e21490610c461c3a15dc2bb10fd0cc695484f886531714120915b1ea10be626c936e85d739e4215427b81be09ea173c3a3073a06ba16fc3f3035d0b2e1fa896705871ca44e542c18b5a0f3c3be804921550aee2068413117621e42cf81111802216a15cc5a50b3e270a15bc223104614b2158c81709ed0abe40c84f8851716ac2f3428180fa229213fc3d3035d09ee20784110b8e44bc0ea42798b8a069c20984110ae6208c12042458b3a091212fc5c5048220ac3c58f511032069c206841304461c0c1c789c3133210cc27c81e302164abc489425d8b3a13da129c3ef035d0916206841308221c0c976882c8483104c20781410a5908f61e091b0847713f42b485008467090411d422d8f32339485f42238822104c3ec40598ad2159c295404b80960162075c5cd01d6077a110c5ab04361c543878397079a188c8e680f68437123c8304217835220042c7401387d20f1c2da8012842b085410b8add022e2caa10bc10f02262dfa10acb6716320444632408d808201ac8e3808d10b9082e0c9835f06f9004e0098be88413004c6af42038026362a100c0131c8107fe00982528093004c02441fd802610520fcc0131a8507de0098b3883b3004c6dc400b8026002a0d7c013194506b600982ca8347004c6934161802606ba00ec01300390556009895e8237004c08d4151802625620a7c013160d04d60098952823b004c66a40f380261a1a075c01302c103a6009815481cb004c4a240d1802623f2066c01311e502fe00980e8817b004c46840bb802619c205ac013084502ae00988c88147004c4614091802622e2047c0130239023600984488117004c41a407f802622b203ec013106101d6009840a80d3004c3064029802600a2033c3650e25009654889ff03ca286a009c01304f2019a009ce69002622240ff81fd1a16019c009893d0026009444488a305be2232033c889002625f401283c30516196c045888280cb141c2b040638b9a238202fc5ad0bc501762d3856080b707a48b44059842e3b2a029c0b919921cea025c94d042e2fe201fc3c9203100e62e68e29167900d626a85e6804313542f4401b87e62502009c013118a006c39288ca8027006c01a82f5111222340098021113208142fd860b03fa1bbc8194021806a0f049ae8013806a0bd400980210072033443e888d11120bcc449801b03fe0ff41ff803f040a22641b9889d043a220c045826519dd00fe2fd860b03fa438c6ae8ced0366365c5c18d34807300d41e281a9110500d64518933003700e4444801303fa008413c803f1146006c1e883cd07a62234066889910fa08147e78edf03e602e445f849b1161006e00d803521c5006e01c888903fe004c00d81fd01321d7a01ac04b007e00d2025c3d5007e228c13c82d106ae392c66882f7111a410c45883f110fa24c4288403f84f200e444481ff002607f401082f3122e0f1c8c28947112622340668405116221f41f180b9113a08747774039911208041018039078e0ff4157403984f200d41ab8e2905ed00d645f8735114500ce0c49056805f4c749ac871a80073fb40018ff7005e11640328e5a8063387c0ef402f806200bc01c8fec806300d4800802f0062012c0018ff7007e396c01986131fda014c3638fdf048a0174218405380962aa2017c04b006a40040018ff7007e396c019802f220e24d416184f1226e184c80584750fde3b6406e805320223fb480b80591fa6082c18b938b0e8a3ec402d8431006318c4018405986620ca2025c07d007e396c017913700063fdc0199107126a11b435e86b70d5e405c0318fde806b000c7fb803f1cb600cc0179107126a11b416184f1226e18bc02c8fdf006a3f6411e90110096477c02f900b0d6e1abc80b806381ba405430e80630121017e01984c52335016631780031fee00fc72d802f220e0b0c278824520224b14025c62f00be212c4288fcd06e236fc03f852702f2158201acfed007e396c02f80031fee00cc0179107126a184c01a90150096402c07284750fde0162025c035202a000c7fb803f1cb600cc0179107126a11b416184f1226e00e4363804b1db2018c46d91b50d2240fc7a190f31f62201c960829502fa08b417c8f7f003200341fe813480c7000c7fb825704fa3f4c12182e680971b1c14084df11b60c043488d8d2452)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166429d81d312e6130c1e68cd11311167e2cb825d0046079c0f8891d11ba217c2e98e7b217a2d2a2cbc73504b915562d8807f0e1d129612e8735072e0974247872713320fd41f9891d12c609746688989094a008c12e81e704f6263221ec02304ba1664209840f087a3aa22a7d117088e01dc1a7454984ba16f415144bda19a037c25e453b8046104c5f945178b621c4c38783990d0a19cc05e81fd23860342286c1e51b491406275830e89fb079486644f18d3a1962268c10f21a912f689684bc8993030c0638028898b2e9423f44a58986263224ac76f0305008e011825c88e3130c0e94023848a23340118735094a16e410188a488034d0c9c0866d00fe0c4634f8310847717440a683e721e63d6402481de8047008c45e40599372103c20880358b7e12ca011c87f006a230402c823b056e22cc2008f590216048c45d8de90045108e39388cc8803130c45b42b7919a091601a8727118108ee02c8423047609140e188cd0e5e2292122c23b048a2334442928d0e5e062c45242458476091446642a38826103c2004245834e16f42db87030b2e0adc0a487030e5e09141e2846524d626140858330848b09144c7423b806a08ec4e4427987e202fc0ed423b806a08ec2e282a3125508ee01a85b704f200d42068413081e0f140e190ab137e042c238823a8847016401a88c1114216f4211848f8e6a1cc44ca442391424d0c20681c31eb243cc5b6810b092a108c24783310e622702247cd6b0bb2377a211cd670bb2376a198c40d082610442c9833083eb3344496405980b221e20e9c40f082212cc40485da80b3016409c8141243a221202cc25d00b2074c24781f5110a353424781d3110a2dc439389c283eb016412e848f03a607d42114385870a0d32211c4c5081e104c2de852d10561dcc2118f58898b1cd42de840f123a26643818597056e10c46b641f583ea2292247c1d31216123c39a88fa891f23c42e984750e4e244a23ac5b104110ca62e9801283a7103c20985bd0a5a20ac3b9878b034e0ca40f581d3071e0adc2c885950b2e11d447d890512264614398891088eb07ac452926b0847042c0c1440b811e467a12ec0351181016602c825d11090ae601a892b0986249212ed21d0272103c209853110462064206825d0b2613da12ec035121e353412e89c8855f0fd42e98cbd23ad0a8e06b8697006a104c2078411136e170c29588270e92333425e42798e52264a12fc1392439090610e82e880b300d42098411034e17140a0824104f2208c415874710321e2c02c81d3071e20b42c988c080b300d420681eb121e27247ac810b047500d623a82b909e200d412f8059121a0abc1514023881a104c208802280b301642628474855f4c9c2b042a384be00d4612890c84bf097c20582b90b3e103420982af0545102e23a82b9006a044408b88eb24b625ea151c2a304be00d423a91610d2e016440589b5081e104425b85c701b249c449442a384be00d423a807d138e458434b81a500b20ae4209840f082215cc40584b31369097e15185c50572167c0d2847509e21034209840f00fa14ac11188230e06206412f88ef09f2496c08b89808547016423a840b08ea19dc06c82b9081e016420891bd02720a8c2cf840d082614c4411881909f2044408b88e724b625da205d1610d2e11e449242bb937646144d2405985720aec2ce88cd05760ae42cf859b08ea0164480848f230a241202cc475078e0aec2c882b90b3600d4206840f24d6042c11d88171042102c02c89a888173344455840b116d0aee01a82bb134212fc23a807d0296268c2d68703120206942118222857712fc15d814a88e3205c410852a857716b42d482bb0b5611c445b85c3098226bc381822288e300d44d484c113690aee0d28905098211c215cc2bb114a0ae42d385cb0bce00d445e84bf098b458434b88b708f3104c20784110b8612cc9c1852a8447104c2078222857301f4262890b05720fa40d2847924b6270c3818035137a104c20786f10992249c2e282228993172c2078431212a333c837447980fa270c26285cb006a15842f285a90e4a11e2262c035095b12b49938561184912b661285ad029617742d6926b20a606a48b08e6f0a0d1296480864911ed126e0f1843288930f8c6bc428187c635da01ac035094a168c224855b0aae0aec2068413117621e424d8111110a13e40f1881f0efe128414088cc894b00d4224855b0aae103420988b3117621e42cf811109f2207c3bf849b110a078c25084a3119a0db4447449b8892155c45d80350ab621e408881b108ea103420791bd0a82150c0b1907b235a3e52247c9110992242201ac035091e12fc2e488e1091e24042608908891f00d443f84750892155c2068413082216b4829926b0162042c45d80238b3611fc01184f8806b21fc45985ad0b9222ac3228035118d0976206841304b909ee1f0827a889317243ab85c908920aec23c848f0d121c944cc448f8b92112423c807d0e4a19144d1447988ea17a445988c710fe35148af888f017200aa23ac2bb114911c60d289088893172420a42b78826103c15b43538c464b8a15dc353057622ca218d2710fba393a1a9d34f06a5108e2e1899c882b16a42f2440b8992231a200c14912960dc68ad852c85f3013485d42c3887e44d42f9800d08590aee39982c306e20aec61282f887ff) (ReplayFast.packedGroup 6 0x8d454b825d13ce07a40f78a21140a1734095856119f110f6567823508471ca454b40eb87da03ac0529128846b104493091611a1201f46d983c10c722b3c527809f14ee08d41bb8a3716961e5c392820504262b348148e2905a6299211ac25d082249841e08a77013e36cc5278e07140a01f456791611a1218e41f485cb13ce078c0878a210cee46f4675879122920d7c5588b4b183e450415c90f10432476c11a8f9c882309745658411152e07b40f98a21140a4874938872f159e104e7ac804921e51046936840f86622b3a13dc5b91dc1097613d8413159a38a4532825d08462a5c3948acf081e28149a186c726dd103e2118a97081e293c1d88729159e09ec2098acd1c5229941ec825d05a2172c2088397079a444438f8a7712d61a7c34e855507f636dc561442384f6104c5668e2914ca097416885cb07d24584684807d05ea1a5c4b58acf1576293c7788a21055e0ae45028cbd0fbe2ac2209c27b0e4a1ccc56782a380fa2a5a12ec25d149e103c1518a96881f09ec3948733159e0d5c56642a384ba36cc527425d84ba28147038a970e520f641d882d5159e353451083fb05461f8212ec27b0776103c54b87290e660f6416a8acf159a10441e6911114ee1a7c34e851107f62ac43f1867f0eee155412e441184f61ca456785ab0e662b3466887151562196c029440f852a09ec2e583e922c2342403e86970c722b3c3928acd1576353c53b840f144246f415c809f197a452455880b91dad103e2d28249219a2f7c3c1877710d23bd46e242978f061e1439c87cd052d10362e3840e87271994029427b95960e4c1988acf081a0db45588acb04f6416c50283e90e622b3477082f51dfe2aec2bd86070b7e130c38f87210c721a74048879714ee0ddc40789e6881f1a6406f90cd225a3892206cacb149e0e4c565827b20b628141988acf0e622b348c28ab115761cec26185bf233909ee565827b07271cd454b427b95960cc45678d4d14424d0c32d8abb0e622b348c28ab10fca09ea198c72715950ca66e79168857717341f383c71c221a2c67c42b98b52135492a42af878a49c42e983f5035635148af8f4d0316360c141832d055d0ade68188df0c7218cc865830b1aad0a8e85890cd157509ee8668d9314c909766d68ac2848b088c3948ace8447174c85e83f519d649c40d5807d0b5606bc54b911110be088c31c8d57169603bc056814e84472d440fac7331599074e31f854e816b173c05a40f38b9e13942d8870f0e2a1b9405ac397073a08049ce872080b3188c214403584922fc2011c25d0e62231c21e82b7078e008c1f4840701e600d434f869d04f61b0c034885f0daa464a011c25d0e6203cc01a843d0826103c1f4805910be18e405a81d3040201a436a89b51d52208c3bb89b9056e1c2421e80231dfe255c39d82ba83a71a744dc40b581e61a5c011825d0b3216fc0e982b7087a0ca412e84c31165016602c843d04ba1cc40798697056e0f1c011859903ea248449282b90b7e074a02cc43d07d2097439880f30d2e00d405a82010d3a1a8c4dc805912d902d612e85c10e6203cc34b82b7087a008c2cc80b5138a46144d48471136902d612e85c1054610f41f480f3056e0f1c01a80230b320694111889f048a1c6405e86f903ee11d405a86570b02363c8c94245881e46646fc40f3806a10f412e802301e609141f48609040207f4398892d138a261c0f38548848b10f4304824504f7097401181e71109091621e841b01e60adc1e3915f0af601d431f93690cb63b842dd803507d208048c2802304ba16640d2840f048a35c4111424584ba008c4ad89a910c626d2079c02304ba03cc0f881e7056e10f48af860908361a6c2e788d306ee355a079c2b7087a0974122915f083615ec2e78d5726d203cc32d86730e62097401189ab1372218c4ae42458cb20ada02cc25d0046079c12e85bf081e104425e4057878e04d201ac5f70846015c01a825d048a16fc01185990826103c3938059125e079c13d85db12de20e455288210b9e3aa44e3405984ba1c9c2df843d0046166430180d711de1a5c0f881d2806b015c21185f50be617dc21e802304ba16641e3867908f204d49b480910af600d44bc915f13661a5c2df81d3101e079c4748603124d00d612e843d004616642068413081e104427b8817221201648af89770d2e00d202cc02304ba1664209840d09ee207c3a681a5076e14ec08b85d706620e4c18e4057894a10f4211802304ba166420684110e62123c2cb8057232615ec32d915f08fa1a5c3fe910900b1165e2fa84a50be610f41e3813504ba1cc44e08023034a1034048862312fe14ec08b81f10bae0cc469d869b11da06646f144a584ba1c9c39889ca8847108c45b4245848a26ea211c25d0bb2132c261848f084617d42f9843d0046104c1e3918508f204d404889a717e625d2247c43d04ba26ac39389cb078e16d4342871488f319e48c9443d84ba008c24784a50b2e1c9c4cc898d0b7e11e439080d70e3a19642e7891d1322079c21e8549097e130c4c18989017a34ac47a44798b2e129412e848f131a1c9c4cc86970d3e1a742cf807f0aaa23d433c89890402130c23c89908b3f097424785970d3a1a5c252898d0b7e1c9c4cc8023081e10444c785e303ce17642cf891d096608042e981df101a264409c87471359178e12e85bf0046)) (q (ReplayFast.packedGroup 6 0xb342fa860b08ea1bcc388429395722a145008db514e5013e30586ab0786013c2ea836d09b6186c6b985cf07d240ec6d9871f0e421a6c166896b06fa0a4c192871086430f0c1f48db306421012369d38b00e91afe3988ab48d731a7435c4629892218a2193d31d0d950c563938cb084fb1c7c18a872084df16c42c7420f9aa2471a106c3c304fa09bc19393690e220eac107820d0db10c9e13e826f064e380235ec5bf211104361f381ab0786101465e810c864f0c9c38846bb8e621c9c59d46b987d2080235ac3e3228d1ace393873118ad0b3631982cc8d631c5438885b127150f965f58db51805089e1ee822c835b0bbc1f2822703591abe2cc89968a7b15ec29e46ad815a4d1204bc4e50d5e1ab404b46af808e010c29046ad80da01c498142338466409c11b9046864f0c9c1d541559aa20f9c2e881ab03be055405685388d57013c32a903b0d4e1a0475d80f30c5e1cd44fd8a7f152a36d453646a78e6a180a34cc72718fd1a2e3938bc880d313c40fc80690d3e33fa343c727190d19f63938c488ce31c9c6304659a1de371232ac7350c971cc454d435188c2037c1a8463d8e6a1cc43938c948c6f173c55240c987920322317ceff09e20c44048454d8852188c4a4407b89ca153403d920c8c5b17441fa871f01ae340c34e81f882a316d40a8462b81a207fa313c0f905190ff60ac85d107fa47c230bc6170a864872004c009140627940878a748c37186c26584c31569186e55f84cd155918662e085bf1439185652d90cd15250c5637b8615062a0a4c0fc461786f63f9a30ac5f30bee17d418a91768c2719540b6c0ad08d505960b681650051183655784c31571137e94d89e0899f15f4952443d8e52289a155cb551d1241ca08fc00f02660352027c5d5009e047c0308d450457181c0f39152837f0c1410e8348828b1cc45a3411f823e0f3c02785cf07e605149bb871f0d461a9408e860a828b0bc412585cf07e61a8426786f70df6051208fc04f037e047c6a287310555047e2ec81bf215a0f3c02785d50386047c2328d450c1616e47ac93090e261e749a18e012716027c32d822b03320654731826d09be28c451a841f0879182e393873115a9181e3988a2488271c9c3988bd8855728940f589ea852328440f589d6851327840f58a1a837f1cd43938731153a3aec54d40ab89862a4a027c1ab0ba205ac15583cf215a181c1f8824b216e077c07384130156031467481bf009e0a2414883ab05e22efc794460785560f3c30383e7080a062c2e883e703be058c67581ab19d222d465e832d23ad181e15587350c0b3534301c727153918063938b2885b701dc01442ab85560fc49bd85d5260a0bb2155c2ab1cf63f72155c16b0ba216340a683e701b2077c09c8d4522a607c44ed89d313ae27ac10e82db01ae1a5c15545fb817a0d9a2f8c73117ad00760fe87a10039178e1ab85ab00561b1c888871486c32db42f440db8756036c9c042cf86c20b3a083c6db020e13ba1b1c6f51eed0d861b086dd1aa902be1f8824b079e0d8c0188279017e03a405790b68063054c08c80308b3f17dc8d3459789b2018a0a2c0bb028a38aa1b1c3cf06c508a62e082288a7712f429d454f8d420fcc178824b028a30722a4c5ff0c0a1a9c4b4411f823e03148eb438587b604fc0e7878521621f343f0838483b316b40ec410d92ca432a011c023021914ee011882e89ef008c2f844bd80461d02252c0230e79012e025894c891f16746e2447d85ea3292238d0cd190510f684d906120f9108e366904121c910462d28798881f04e4198c3dd217d0a8e05f8d5884bb0c141a542458de2403a11acb4d131508a62df8bd08447157c7ed41f5827e267a01ac25d006a07d490e92710826281411a89e704462b2c11481f3152d08d612e81f5006a48749388413140a07c40f782a3159508a6114823505ea1cc45664229848a279c12e803524e207d41608a9703e608a2160c3f503560f1c30486030506490c42f424583ea00d412e81f10453353450241f5806a09740fa8229152e0cc45658245243a49c44f382c103de2812198c229152e1cbc567422983ea08d41778a65146e0f0c01a83e705a2101490e927101ae217c09c80d90d2e0d7c7018a8683eb2b3c2118acf08222b3c01a8a4f046a0b441798a650492103c0d182b9140a2ac42d28665017234fa03cd363045201e481c403586622a5c0fa803504ba10f45108331152e07945029341261207b41d18aca866300d4510823504ba0cc42388acb03ce1e745024471806a4c3421e4331806a10f4198930d15950cc601a83c7087a288412e81e70e62281456681a926124d0487985b927024d0c1f48d930cf219b493d80670de500d65678729152e0fa401a91cb082100d6527843d08e22a1c01a8a05264e0cc201ac43d04ba0fa49b28a77077a1c0c51081a7046a0b440f38acb22c21a5c3928acd05e6299401a8a3688e310f412e8a4f144208d41bb8e05140a079c56591610e4a2b349a786c31562034c831443d944209744f381e903c607ac54b8a05095a2b2a208c725159908d611a8a97082210f40fa441188fa104411a8245152d10f621e8411046a2a5c12e847d08e228840f28a0526820e8a23ec9e7046a2a5c12e81e9144210f420881ef140a0fd44b34471846a2a5c208825d08e24dcc50281e5048a2882238c43d0822) (ReplayFast.packedGroup 6 0x15ec34f915e9047050c3dd90bf07ba2d721c4cc6f0f762e4a0dbc1a509c6345c0db8111071119a631c823482c339840b085810cd1207e2308a9289f3291439d89fa871313e41c48cc6902307ac66047f58986320a181c83b0fea0c0a404c79918b10ba639a82e88d7f20240fa86be8f4f1cc45e7440f83e227fa0fac1f51012186a0fac8090baa136c20787a70d1617440fa83f110be35340ef82ed0a86400a407c5b1273e03ca3d3c80903ea103c30583c71b051d4e3d3886289af135c36746a38e6a2ba2207c6a3081e07d431b876a8d47103c35181ed10121d4c3988b268ea7175435d876f08491a8e20781f50baa173c1f98809009e1d4c67d871f0d761a8c35284db023a034c76787312355188e3988735164d187e30f86232325202631b81f48fd72c2439d8ae0881f07d420781eb1d92038c3db8606881f07d42ea85cf07e618dc67d871f0d461a943f5868b023a103a3f5c1f50c6e175426d861b009e1fac305876f01a63b3c05c91528fd707d431b8cfb0d4a173c027879b0ede11d43f5480793de02e4507428989860a22400c5b92686236c30247f9883e4caa207c731081e1fde39a8bc6881f015481d840f0b82165439a80550996176a207c5c10e62103a3fac839107642c43bb91690f321cec60843038eee0c0a207c839216245a454543038f321cec5d042ef86e60bba144c4cd17a507d60fa840f06060a2402787b109bf1c9c55b4303881e07d4181876f09be0abc30544df83ea103c181876f078a013c2e786af13aa27b433286bb22be498407884df0d861b141a28f648d5f07ac1924303809e175421287b10d5e175421283030fe71c9c4f647b187d2173c0ef814d03560f1c936915f0e3e0a0c37d83ab020a0c3c17d4303829a03641f485cf03be04e40b581ab009e07c44fc89f307ba1f941e3926d22be0b4434b828323c20eac3d8830321d91dae3988af485530f7415446b983d607c43938b488553087415446af93ae07c44fa440f83ea103c2e783e920761c7c8af86fb0d5e30ec398872718a2314c34e830f08ea04746188c4f1b6a2d7a357c5cf03ea103c2ca876b040611d42dc86b90fde013c3aa87f30fea1abc3988c548feb1cc45b047f3899a29a23f7c73116291ae63b581f5040616e42e783e90e3e1bec37b915f0d3a1ae40518479009e034c045926d0d8a012a3b5c6db081f103c3b581f4881f07d420787ee8fe31cc463447ef8b9e0fa438f86fb22be40ec54187310e4e2ad455b869d061e11d408e8a710fdb2abc6da89fe881f103c0fa47458e62309a357c1110d5e06dc2b68ef889f71c9c5c6440f8b9e457c34b83e90e3e1bec81d804f0d56080c23a85b90fd6103c8a9861b0a521cec56389eb0ef21d14088881b0ada13ea207c5cf08ea080c2dc804f061e0a4c2df84c30efe176c41c883b22121f243bb86bd219e1cec06c89f913ee103c1a747eba076013c5218a4d13e61cc46da8a53061e2902355c60b0fc61bd43bf8325055e1f9426186aa8fcb1c9c50546ab81721cec3bd8777100620ec2ed856f0b7e12043558ac08fc71c9c52a47df8e622e223ecc13f19e11e8e26184cd17151e86393873119591e7633280b910e51e6e393873118551e563938af68f27130c8ce478f8e4e2ef23c5c4c31dc51dfe2e08f048ee71c9c5b7476f8b72080a3b5c5910406427a196d27d06591da661a87bb16c11d7e5d88b450f762bba3aeca090e76294a387c70f13e91d66500873b14951d569f489f48ea713344f547199072442466686bc8d0f1cd4343408d811a480a2bcc7030af100e61fa80388d7b130c35e44d1876e134211ec3e304791a2e31e8ae28c5f013c01a42ef85de45aa0b0c3c902c104761e9811c861f13c41e68605012215f43888679014607e418741f58e6a07d2302c3cd01221c4a0fac0ab03e9132e2658c7d09863212265c4cb099a31da0fac7350c5e181438c8c3f161e2ea42ca903b18720f7c0fa462f8e6a18bc302868b0d321c643a9462fa07618bc1f087190c0a1d743aa82e918e204fc3ac899e8eab18bc38c86050ea71d742ca903b07c217044cf85db027e20e485887548c5f18145e087190eba40ec5db83dd0b2a1cc45e384f10c5e4e049a18ebb0c3a2e8c03481f904921d4c3718cff0bb62ebc1bd86c110720c141da8dc71b961f52317c59516821d4c2ed880f10762ebc3bb862f0e762e8a3aecb1f0eba2ba2206c40d16411d762e085950f022c823acc599227610045b94755976e433463947538b7e17045e1475185aa2c223a2c5950e891d3639d8799182518b660c8b6a8c0b1cd430286028c2f1c9c64546058c0a277438c861716e631dc3a685bf0b32176c407883b18b21ddc3168c1b22e2128c63c474d8c2e0ba23a2c0b9132d1cf63988c468c2f1c641fa873d09e240ec42f82010cf2185c3a0c3cd0dce1c4239ec9dd0e32217c06b86fb246203cc39e873119091cf606b86970b2a16fc2ed8839107a44242a586bd01b20d3c09c873116f6445464447198e6a1c62397c72716f91cb63988bc68e333b243028fdc85d31cc463e429d853a0ba2387c73b147d1aae5568665149502ae0558a90826704cc05380d4809f1aac982804e8e1b037c37ac72715811bbe3938a8c8db71c9c535404f8d56351402746d98e4e28f2192c727144d013e355804f0786173c1f48db30e3e1c849b286f712d6))) (q (q (ReplayFast.packedGroup 6 0x16f42ca879b06061cec3bb883b04aa176a113ccb3172230a43328863195d06b6025861b0d7e00d42de85950bb620ec35f81450786035c42f863907ce06ac0258227046a0e9486541458e62012c0a2838b153606b40f58606835b181c35f80350b2a16e410485bb0c36176c41c90b10282267c1f083df0f721cc406c83e926864e0430e83d303522a2c53481ad0d1e194c327922d059e106a12ac4c3062906de3c287cd04810516025838b028a0154396804b0d7e1cc45bd8c8d099605042e081a70b2a176c771899f1072317c1c791710fb505160db81f103d605120dbc6bf036e1cc435f828908e60e2426185c10f4609bc8b8852504aa1e0c3bb8a8b0e7623e43a24389828217042ca899f070628242ca85db10761ddc1c48d170e7645c43a244738d7e0a2439885c10b2a2e44614873b0eee20ec41785da851311cc0dbc5f10e620a245a385bd0b2a176c771883910762ecc3bb881922e206da239c7310b2a175434d862f08e605043d1826f22e20dcc2af884284df130c13787790a9620440878c6a88e705042e085db133e20ec1f083df0eee2a2c1b993050ed10e2e025860a871316542ed883b0eee3b8c39d8c1686071c9c5c9426f899a130c2ca87a30f3231aa12ad16918e9089e3bb87270711022e087838a80971afc18181ab0ba6035c34b847309ae353402581f10bae49c490e8b7916ea036430981390d7a20343a388150a5e2ddc270826e8097135c18180d70d3e1a745a8885f0ba60fd411386811dfe0f4441885550daa022c3798837197a189449b804a844f1afc181847309ae353442f80d70d3e1a745a885950c2e1c0412a83cd0b7e16f411384c30bb620e441d87c90eee1d34316882316c9089e6208b7518b6089c63946178b2a1be405e80a30aaa1d042df85bd0c2e130c2ed883b0eee20643a68b651ba62dda30bcb7518b6247c64045bf990616fc3c544d7860611cc06b86970ba606ac35f84d703e2175c938921d01b2184c09c8687109a1af44068747102a14bc270858f0e5e16cc30b44d7860611cc06b86970b2a1a1c2df84c30e32176a239c6bf055e11cc0f88d4509321f92239c0d70d3e217c35f847309ae0f1c27dc70104ab035c34e8b5110be0fd40d586d50dba3bfc12a83aa89af11cc23b85bd0b2a21642ed883922121f2426b425584aa266c41f44d781ae1a5c5a886f50db61af406c86d9069e04e412086ee89631c9c53e447388ee16f415786bf10be074c06b869f0d3a174c35485d50df202f42588475014611e430f855f0e821894239447d855e0bd423e91c906be35441a74473826200242398f911f0620f43b38d1c8963035c42f86f90d3e2d440d586bf09620f0441b898a896311dc2ca85bd10b2176c41c9109055e035c34b8b5110be13ec35e80d9069e0d7c99b85950d561b6a23bc6bf00690c0e2ca86bf0baa0c0c01a8ec90b7a11dc05584b10bb6135c552857b064620ec3bb85fb07a613e226bc173109e3ea4440885089631afc18180350b7a3b242ca80ab0bb620e48588615142d11de35383038baa0fa418184250f6e0f1420286af1a46015c1be43038baa11dc18186a105e6135a181c3030b7213c475d85d50d7e00d407886b50d722204419860502e6285434f814308363f0c797863f0c823ef47db84b117551ae635a83030d7e00d42ca8057142a16f45098a111c2a0c141ee85db103a496235ac3031d761afc01a859502821ad48b888330e1e130c30688f915091ad60a0859500ae1c3c2618a73026737cc5424057a68619e42788ebb078a06a41f481fd0d3e007c02b80a30d6a0954007813288ef0c0c3db832508ee1ae2387c5bd0bb6267c41c83e12162432235cc59510b2267c1f086da88ef1afc01a814106490c0e2ea86bf006a3514181869b1b2611dc440837302e620d47d444778b7a1ae438784c308ee2982387c1410b7a16542ed899f10760f843bb870e8d7316f42ca86b91c2a176a35cc83b0eee433a181cd4501a61afc01a83e906060f049308805080a2164078837302e6337435c8ec11f4e3cac7d087550d8a0a947d646b9828605043c743038d7e00d46a285bd0b2a0c940a088590bb61d7c4cf82f307be1ae4181877290b3130c37a411f83fa1a7c00f81350146451c93e811f04a9215e0a1821d1f6d21461bd8fa2909f050c0a08bb6844f050c113478189861e02426c727191d1e2e5bc8c5d0f16320a23bc14107c210cc67887830eee1e944268b5916a62da410282d304920ed4134847704cd2136087873b1829212e1698d38908b0f1c552857b0bf51ae635c85bd0ebe176c3508839107642c43bb88450f720364758886b1d5d13ee27d8ee310950b1e402809f07360d74163484b8e4e31b23afc5bd0bb620e441d90b10eee1d7c42290cd0e4e2d8c7718c36908b1c9c5da879916911d7e2de84fb0ebe3b8c24d83e118651fd63fa85da88e716547cc8f8f08e6176a421c1731f5117ee27885fb0cf21c52420cd5722b906de5a381b717a920fe58e834e906f174c1fa8cb924e10cc601f8b3c849b050c198403f849a00fc58e482f898620ba3edc5bd0b2a322427187db08c2321241ac14302822852419d3810dce4d0c0d483c1203241c432988010d8607f224cc5d307ea33ac90e927103560f1c304869b05061262418ceff09e2217c06b8639012120be2668cae905b3bfc77084f10122) (ReplayFast.packedGroup 6 0xb543e187a91bca09aa034c4f100d109f6187831080d30e3c034820103f21b84862407f89e2155403f867904fa028a12ac25521990c460d5927107ea217c06b899b0cd10c3e188830e86ab13c41c591eb0dfa0d5227ec1491a5e440412044e1876e36ba26fc4df21f237c226fc1171a810ef60f28d9509f90e3e2ac838989ca203a16ec559203909f605e928084e30e3c4f482dd13c209c413e83bd034646f42b28389059b4584684802b09c1055633b85c91b2616ac0aa427d89be0ef2086c3e7059a193c0b581ab0786043413e44df89be0daa270c5430bd109c64f08339064201f46a289ed071209b44f189d508c209c226fc5c90997136414543bd93c20ce41de85a7064245846a284cb02950ef64f0833909be0c8401a83bd0aca46f433b81ab13ca273c4ea9161007223fc1418b1d047a27621dec9e51a8a38a44e781a5077a0e2427189d113c6275c4ea85c50af219943d6937913a5137e03e89ec867327ac03e833889730c1408b857684e3130413843bd877e0ef456c44998972474c99542dd93ba0b744f4838f13c21ca424c40659c52019224cc4991c52035c03289ed06ae4dbc265c3890055126624c88a91cba137a24cc8a9184a15841ac84de881f170c6d8440d8e4a2ca216ec9eb0e66277216bc2d70ea22c9a16bc2dd05ae2c1207dc7210e3e03ec31c86330e0214dc9ce41af879a06ba1fdc7b109310b1e1f186a1058e0d9a1cac4351f710e3e20684cb1a8a132c4f4840d1c520e3c4f0415582aa33e21c7c395064201f41c480d322c20fa44f683fb0d8633742078ec50cca0e3c58043fb813e4094930439586420e248b085cb207600ac02ec5e900ba179a1c8c39521990b661c887e107b20b641fd44cb93ba27a420684e1099513ee34b86ec89c30d5c26fc72913d9132e4f4840d1c52132a26bc39b04a2235a21cc439087d133683086d0899727a420689e113ba1ca44ee89d7099601944ea82d507b214444e7406581ae217c1fa81ab0b9616b47118cbd243a49c40e085430c260192265c9d505aa132c06983891d8e27b42f1936e89972744265803513da0d662008358899709544a589db023e27b2256c0b91a5a1cea206c40d13d111f6185833e881b0dac03e840c886f37cc01a440d86d610dc4f5847d0e662c7c5878b050a522b6c6a6840c88fb1ccc58f8b050cc211f456d85a30e7602e43bd88031dda2c8223ec3d305bd10de4f584370e662c7a222c0091eed10e64e6863b241e0b2221bc36b07a20b7c2d584371b761ccc206c40d15d110de3998b0e881f034c1c48ed2871f2c0c10e8af88713273c05c89d486d727ac19cc72513d90c8668485cb22c206a42d69053095a1d5c0a58e6f170109d63988c5084df082402587a0841304b402586bf0baa015c1048d4d023e05cc119838f04de09ce4408fa884df012c0968209023e353435f805704660e3c0b98850823f4d0c33c8ebb0b7213c41e981a907de0e2c2fd811e8413015c10441d3a66a209a02bc12d00961afc1f482af006a10dc6a280571a46286c5418df314e1015e4198056825b012c207804b03a60ba40e9804b0d7e0dac096826f07ea174c5a891ed243909be10486bf006a012c2ea8173071e3ea44408338825b1afc0e9804b06d6175410484f104de035c42f8b5124e20e2434f86f91b7a3544051812d0aaa157c190426f83a61afc025836b0baa082427880350b3209cc0a0843904de0f348b8888107160c2c13a8fa8887316f43ba8777216220ec7a880ab0bb50dae39a8b728673166411983390286022c39a8c5886731cd4638432186423de213ad1eb06d60d7c05e916f192509be39a826e84e71cd45e042338e6a31ea104c04b0e6a1a620e9c04b03a61f7c35f804b086e074c22282090ba6217c304863908ea06ac1e383e90baa157c5a58d570e021b5436e919307561a3c125827304ea3374119873117f908262e982090b2211d419c84390fe21e643bc881b0e62374c65444738282022a0e9c6bf0096111442f81d3086e182434f85d308ea0f1c2ea855f08f211cc4ff447989f6217a239c6090d3e174c23a8b5110be13c435483c70e120ce437c80bd02620c84051861f08f23e447cc8f8f0c4a11f47c1844b01a61c1475f87e904ca21542f74445886e012c35f85d5006a1a6c4ff844511020dcc0b9838f1f5111162cc8a1b0282022c53844398e6232aa154c7cf055110de02584de8117022c3cc43a58ad21d3a1c7c14302822ee21c5c4f10c0a0c562f9831480af16e41e985fb00ad0e2627880d710be1a7c1aac6f9017a028c3a04339879a253c304837310be195c37e80bd01221d043108c0c8643043c0888c66862b1a7c0fe4303886e10e429d42cf86be487215bcd890dd2194c19c827522550a261ef844484df20245b9404b8e6a012a12ad0b3044f0ec41ec8914835b1a5c3bf404b8e6206b40258a9a835b05140d5804b07ce06b41e382271e9a37bc9a193811eb243cc9cb861d239e1a3c0ed865307560d5408042278096089c0f89152844f1afc0d681450096126439891530ba611d431780d710be0f9c0d58ac709c62fcc15b8a7a835b051435f81ad0237046c1e283e70356035c42f9271031618e4141823482373d341f381ab0ba6035c42f921d031633ac31c835f007e307c8a48321023506b602581ad03e21cc418141ad8e62012c35f81ad044e)) (q (ReplayFast.packedGroup 6 0x3320a6c60b062e007c8b885d502a2157c0a642238b7a08a20fec3f301a20ad45a6414d8baa13740a641f78b32165456f40bd862e007c5a881fd017a149c18b801f04460f041f881ab01ae217c15a81f684471754311868b06760a6a0fec0bd0a4e0c5c00f83f1035617540fe80d710be1a9493882bf046a0f3434541fd862e007c1f8924c83ef1a9411a414d898e400a05ec317003e02f41e0880508ee00d430580bd07820c5c00f85b5029a1c4c1e083f103561014924840683eb47f411240bd817a0c5c5a8801e817b00d42ea868b06761afa02ac01303e600fc00f80bd00aa0f041f4840506e6038c691852702e61754071917f0256157c7e38b4b0f8e3f1202ac1f503da02f402a812b1646188c3938b2906aa2c6c59080df0a5d07d605e86a307d2038c6918794817b3b241e081eb0a4e17541f4840506e6038c50a8a0d02e633740958143043a157c7db401f802600fc00f80bd07d20f0429380f1080a0dcc0b9834522fe3caa05ec01f07820a0400981f3007e007c0fa860b017a35141f48cdd0a4e05cc0a080f11f423cac15282e283eb00fc009852702e607cc00f80bd0282175413940bd8892149c2ea8173017a0fa466e85630e4e2ef442b8b9e817b07d48b880bc83eb082402587a6817b149c2ea855f02e646147d481430e622eea00fc735017a007c009803f15d205163938b2922e20d5459188f9163502f600f87350582082200fc63d0c46007c1b68232803f18f401f81f5002607cc0a282fd22e2175411181f705ae04b42da83ef079a149c2af81fd1aea406438a80bd0ce6007c38e4223a2e2149c0b985d50abe3ea40a081490e6a2c6a0fec5270baa157c1118fa902820b5a0a2c03f028907de1f7830b079a149c2ea82231ac216c46c490190ca6266c79a800303ee02f42fc835d056d07d61e68013007e06a42dc814527024d0c37386e303ea0fbc80c88130ca603540fe83330ab107d629385d522e2157c0b98fa9028207d2119c04b05d107d60a48a8b0e6e2c6a0a2c7310fed004e01a8013028a11b492d81f48027051492d82330d7e05141e0803f0baa013c009832d03d6109487f88470b6e0a44855432d83e61afc8c2804f0b9e457c34b82e38db21c9c5608a5505a63bc2009c6bf0b9e004c3054233828a00fc50d82330f4e173c009841285230f041f485cf22be0cb42024233a30a0c920a2c73504661654171829103e600fc5e285c1028a1c9c647930916f2079c23890b110721fd20a2c145164908ce171829104650b8e32a830f0d4d0a46148865485833644301429984920b4c9a842919b221a9a13ac0df158108f686687830eee3bd477841f394ae1c9c11e925b047a00fc14881f303da079c624930916b907ce5d48bad03e609d2148c2c1007e0b8c148829922e21cd46228c4311f20d5461c42e385820c3c14c42918e6a2ea2144c149051109d69848b3e847b09d411e8b0b007e2e9c0f587270e6230dc61a827da30a015a13ac23d0e6a30b211ec03f04fa0a4411e827515ce1c9c58b917106aa0c3c5888b0d11f22c4a13ac23d0522015c8c286da847b1fbc1fb823d028a09d211ec6b306da0fa411e427d84fa0b0639a873c84fb09f46c882998e6a19f213ec735161e012c61f418b8bfe36aa01fc03f0e6a062c5368d45049f1cc453d418b831600fc39a8a6d058212c20c5c5d3007e1cd40c589d914da04b400984b0831700fc39a818b1a9a19c201fc03f07ea4d9413e803f053239ec1e4824e85331cd413e88310c0509f601f83f526ca1cd4325873504fa180a11ec3c102eb0bec203403f807e174c1fa81ab02ea013c14c41758ba649c41fa8b3d243a06ac41b823d163a19ac1e08d5107f6217c20285430bde0cac73186d8819b1fac59a403f8ba60fd40d5803f1fba49c490e8ceb106e0f2c0668dbd20321afc0ba403f8be2174c1fa81ab0baa49c490e8ceb106e2cf46de803f015a0bf4171868b079a40640ba86bf0b6a3662127c3f50356035c42f86330c72093c11a45f188f21a9a01fc04f007d17be424927086770f346a5433186761b7a13ec3cd09e209f214dcd4d02590a66198921c852f1e4c39d41cf834e04fc14b81cf05360a649a9449787b6125a0b7c1ab07ea035c42f927102de48722f1c3e10e55175e8ec861d0d9516fe9aa86ca8b7734f41344569a3ce15a22c3d2310be643c20b3c305043a252c0a48166892f07a424b410987320422141ce831fd206047c5416f850605ba2c0c6c301ad15e67458e988aef399413645378b02161c29b802c8ad70a341478625074237ea23cc355079a035c187869f08f10d2e39c87cb06951556278885f01ae18e42aa4259876a1efc12c873880ff13c418a807e84b7043c0c1825b0115145e08b93110c210ec62728d0485830b0493843a5a43a0d7c42f425b874a1db20b8c1171b5a43e45c2401f803e36840b841b5834a0f5c1d88305021e42fc11687cb0f9a15ac3bb87bf0fae096c0da446988d2145c33986850dc203440fe45698c864d5424f4559879a07dc38a88cf22891406308932d09c111a64aa85170aaa1b9435281fc83ff11a4014415182a219cc342862b03f21b8c28041518b6a1c5c4aa81510dce1a940ff453b8f6a478205ec6730d0a02f229bc1f70e3d14be697915b1c610ff61fe93868a53489c08b8da68a4b13c41b38aa50af601d21c5cd410492) (q (ReplayFast.packedGroup 6 0x46141e380d710be18e45a882af009e0bd499b8eff0d0245242b5820f069d015e01180d70d2e2d4405582af00ae351490e87e50db61f8c0f887f302ae032a02bc0230156015c2b287e280af008c5a886db01ae1a5c02b80cb8dde1b64154825c80af008c5a886db01560abc3f2905b01ae1a5c65d87f30f761dd43d786d9021e09241db82d3040a022c08a838a804702ac0118d450bb20fa418b805701960f1c8858ded01d200145078205141903a636386c5094d032e19280578156008c6a283e9062e015c1e3910b0d36364c1688ded019604cc08f837c819703c40f380e3232e0a4450089f508ca08141da80df049227e468a822880af008c0f381eb015635141f487e30fe61f9470287b706ee1b6c07880e919ba1b64377821d1a3209e2011c0570156008c13e91850196276c4e886bf086d032e055861900ae008c8c283170266032c50e8a15143627bc6da8a1f1dce16c43a98a0e81970c5c0558133019606ec01a8d9302cd06ee31b806914b227d46da8a6282cf37cc52c413389e20f1c1f485b927024d0c0e1910f27161b0c03a841a819702ac8c28133019600d2099c0ab230a0c5c97f80690d2e0a4c3bf87ed1505032e09990cd0f0a1f346eb846c80af02ac81d82230046211413e918500ae07b44e84057815640ec01a822300460f1c422807f230a0ddc7029287266e0b440658057143a283c50d829713dd032e531891f13e9015e02b8a01067627fa02bc0570196247c52640cb84921cec1718775040a42c48668a3280af247c55740238156059c1638325034e02ac0b3903b006a186436d80f101d20f840ea87830f0a1ddc3d2854b00461fcc02b87bb0fca0f142db86d91022042c0e380cb01621f8c1da81cc80471e1c3d9878301560ddc70280ab266e1f8c3f283b70eee416c0dd80b304921cec0dc87a50db20b4c10282ad054e09a434b863503f6087c326915f004615ec2c282330e06198c6e6830909ed08ce18b8ab70ad23d1a0f6c9e113ae0cec4f141678dde0c940b38637086d059e19286ef0c321b6c1ee80e903aa1e1c3d981670fc60a6436c4167864a18bc0b386d881d31c3436d40ab862e1a9c39a80ab03562d4442f83f51a9a07b47ee921d106e32ec9bd8139020a00d46e08a5b13f629fc0748a4483db1a9c0558d4d0e6a2a4c4fd81ed152a16c4084855506462a4432d8863148907b648f8db5006a039681d8a7e81571a9c278831701ca0fbc15f82c10156214c0f690f307a64d0c75d829524f6451c05140ab81ca40ec39a86a700fe00d415f8a17152a164c48f89fb07a6228429280ab0825039639a86a7062e285c53f84771d921c1c42981ed21e612a49a085b927024d0c75d80a92716028c11a86d701ca08ca23bc735142e29fc1ef83051be600d43178637148a296c50b81a71526185407880df0f0634446e641ed89e23b240f6885326820d9c2dc83d30da64e02238ca1508db0cec54144679dfe1a0436a86b10e01104e2de85db107242c430a4343875e0d0a108c00504863a620e0d1e7042207020f6ca1103da296a1f2c73107c90fee309858e8747003c215438b9b4e06e21c2c3050492081410e8d850635076e1da820503b509e61da8278828b0efc3818141034a138c0888d1723121dd48588821081e05143dc42978b320a5a1aec20504921c0c1ee83050635076e182852882cf0f840b34077a26a404c03b81da86b32e1c2de85db133e20e441d814921621ddc8668c3b03e62d6c61e9227181507de41c883b21621ddc4a581f6869b0ebc8798f590162042c1c543458e064aaa0dfc3e1037d0cee2ca8780865b118420787fd0ff105660ac819e862b390c7bc42fd876e145a178c5c3256d0ba65a8868a85c70eec25642d78b8e3242164c8a106b109f60bc827c85330f7414c42c785e60b1a02bc17900ad0b061ce8536857f17f418a4055862e0152009c3170025012e236804a825b05e409642b787a232fa151c1e907090a6e72e83a28523283c0f389f28503284c0f389f684f30924169822884e70ed4102934c84df1ffc40c8466846b29140f68a0e8467341401a4229860a1d6a072c1a702920392104c305264907de3168c70821319fc2aa40e9834a03961ee83050b7a08bc1a6857509e5036e01883f103563d642dc80e507a6046446b825101b500c66ee803102a60a8c074403187e209e40ef81190062160c08441cd840a212a0c8c3050a0105861f4869b06f2348c071414d82922a1209bc3cd026d05160e684ab0a5904de1bc8da281ab1b1c9a140cd8322487205ec4f91521007e05e80cd062e007c06a82ef0c460bc40b0822881ab0c5c00f80cd017a4c145ca8622817b04dc0668317003e02f406a8209046503562ea836d01aa1a2a09bc0cd062e4c1400f40d58d06153a066c317003e03341b386a1029a082435f80d5045207dc6ab8b4b0d2604da06ac317003e0334552857b06ce053410480bd079a45c429287150c82196c06a84771b261cd40a240d58d42082435f8aed15ca2bc45798aef0e6a218c2618ae915ae4644179810b059203546ff91ce84531cd430041f785e641c20a6c0cd1b221a9c06683171b0e007a066c14d019a09bc35d40cd829a0c5c00f83cd019a0c2c6bd83f30a6e48b43118801025903360a686bf017a0c5c00f80cd1002385c42040cd825a07dc3b585c11666176c41d87770e62) (ReplayFast.packedGroup 6 0x16e49c583d3084201d487980a3040233fc1f9923082a7124436641198af2116c7cf40a38b9e100405140e3800a2a6452882d514cd02be00d8035007e00a46a281328053006c01a8029007f156c2e48756805300c400285b90646038c025401b803600fc6b1802900364dcc018c14d019500a6984801b815e0c8401480af0b5a00fc29381a9009e172c1f98e29184a03dc00d85e70062355c5a592f70d4a13640a790ad1bba121c241821921ca065c0cc81190247054c3948bec823315dc8f44029815e16b401481230aba4df42f485e50b0614841a991ee805300fc05780290de216b429381a90b9638a461281770036179c37c84d901a242b46ee81c102ae4394821811903320e64481815b03fe163a0abc4930c51054e603873317dd00a61f585ad03520f4c9a08f59272e4e049a181190c3a1bcc18991470496094426b802906c2459c0ad40318062165a057c00514f200fc05787b70267001433340db9c620e341a440af80961ca405740a38b7206a49c093432716122c05140af807e04cc05780db05d104ce0028a2315a62a640998a891bae1f4441493411a5e2b12099c00507a616e401f85fb01c500fe099832102664dcc027803f14fa1ca4536414d8e52012a099c03f00ce04cc394925b009504ce002803f00ce4c245694101800a288c47c8a8880cf001453c403f820200fc2938066825b48e40ef811d872e2d5a033c039023900fe0338729007d019e002806702020abc54c4039a43a00e493840a3a2e6028a01ccc250072063405290e4823b48740a983f524e216b42e681a9197a2cf49be80ad0b1e240c2a484ee820300fc394811d0642285c08e8101007e04b45228133152a15746124133834e16b4381859d269e052c54884bf152619941968a8e825b04742d6803f079e42b488e90ab021617140d38a951522138c2ce881f0689047608e804a80af001402b8a66823b001451181c3078a00145338ac5157a119406f852f151104562ce881910d215cc27f846f091d04060338321007e1c9454d4067807e0156002872515a100fe002803f00aa0c5c533829b14d500fe033803f00aa0c5c293934f184a2adc2ae8ac105962aac56484230de210d420f907880cf00fc02a8317053500fe0028ad300aa00fc75d84f1000a4e049a1861d14a20f4c2dc831703524d04879834d0de649ec54483ef00cd015601f80550e662b5202ac055020104161e98252820300fc074c00501c71ccc56840cb800a2b4a055c00514cd015e0028a51151228e41da8384807f015c01f8057078a11940d49381268643cc7ac8101102621da02bca9d0096015618b804fa1e64d049c093430c3a16e40d485cb26de4e2c21086f3023a45cc737888a8097001454c403f800a0c84569401f80ae0de499b401386fa027a002c0130e6a03a4002801f142d00160028013803e1952002c005007e004c191857b154a07cc1f085910392007c75d8853009e00d43408eff09e2012c1aa809101961a7c0a4899f097e1b22009c0130c6e00d401f804b1b2245c41aa80cb07be052402a85d91a4a183202ac0cb02920f7c0259171224a072400f80ab1d92267a009c03f003e012c6c8917106aa004c02a80cb0156176439a88f9152902ae0259171224a4c2405540cb803e1cd453f40ab8b82072400f88530bb61cd40fb404b803e001439a8a6c807f1a9c00fc04b015600fc0b0925b003d00fe05583c1000a00fa025c04b0c1500fe6c1803e8157012c002824e8097032c07180ab230a04cc00289d9009629c2071c0cb24b61edc02a40cb81d200140659185025a0414071801f13b1038e06580e901c6041600281610501038e06580e9000a041401a80e3022a05341aa882d1486283c47c8a4c829b00146a28a40822b3b9c8b88a40820b46140748005061e18dc97f8a73142629c40d681f281c7032c8c2810504ae03a430c800501c60d5409b81f3022a27bc50e8297143504561f08619022a1834271814d05122a120a6c8f908e1045682d899f06b20532071c00501c504160748619000a45c4071c9f714e60a5c53840cb81d2032c071801f015503a60028b51007d032e92d80ab800a12c202bd1cb05ea0e8415b402384ea29aa002c0230caa008c18b83e9000a06ac42f80d70c72487493881050c160f1c34d926d02de0eac81e804f2292464a002c02300ae0014055930b045502ae00293050046181c00280570e6218bc2de836d004629a455a833b157d00161f4805705820f1c0118317000a1a6c93680ab045616e49c09343215643cc30e81010756194c93d82b508360df436a81c30de502ae2ec83c70baa40ec232842521d637b42dc9381268642ac879851915fe0274108400580ae008c303800522a61dbc01a80ab01d21dbc01a936b00461cc44f5804b02822ad42348ac70b26374c089849481570f1c1f4802302e90016011860700ae0c5c2cc80050d360df481d803508e62cdc065401d958e36d45454005878e008c18b85d51bda007401a903b040616c42da861b09b6001439883e5040a294a00ec3c70156008c065861b22b21a1433980e906ee007494340cb8156170401180cb01d31cc46f98a8a819716648ce81b1004636b4398875d158e11a455a40ab804630242cc85c1004602ac8588839098e176a055d0cd0e622afa02bc60b0047008c055831700ae0f1c0b785d308ea))))) (q (q (q (ReplayFast.packedGroup 6 0x16ac6dd917114a606d453d40b5839a034453d80b513d60074512811b1412043c1df85a5042246f433b807302721c242e68115151613443de87c50f821f243a5886d22be342420881bd0e1618e405890bf07ba29a415e930514a6386413185a90bca150c1038797047d04560688a7b016a27ac00e8a250236282408783e7042246f43848d0906be027c20282bd0786294c3c881a3156903ce857803481a300741278a24816b007451283e7016a4d9453d40b58422007451292fb1516163401a811b1412064427a8ac6803b084400e81c701e627ac108801d01a2069c05a80350b8a059c56a81830b52169c55a8ac7022e138c47f811514a61f2c1e1930508ca28ec5348a8b237206fa0b3c1670039060e05a80350b8a03cc4f5821101a2172c2f2855d158e2aa42718611102e20842958435157d02d607989eb042217242ad85e501a20c5c10885a7003a03cc4f5810d0de22b5456385a9156a23fc52983c30ab64c142328a3b0aa629a4545821d20a100760c18035153603cc4f580d1062e0724108803f1412463c3948ad5207602d400e41838422172c54d80f313d603440e4801b1412463c394891f15aa2b1c2d584d281e703cc56a81cd030600d40a085c501a208441908a0903c6096a0c1c21103062a6c0ce81c7864228220ced03b151604fc1ef80f315aa03440f185a50459060e079826082eb073c11540f382f2034418b821102ce2a6c0f4819d038e060c1bd855701e605d20e3c19d151604fc0688305038e059c54d81e907b60ebc0bc81a7039200d40b98f51092e07e46a4878307a20964529419d81a2071c0b38a9b03d20f6c81d8e0d0069060e10885ab262503ce1e980d102ce2a6c0f483db075e08440798ac702260b7c129819d14d22a2c678822b060a15c40e740f387a607e401a82110aae059c54d81e901a20b7c129838901e638845348a8b097e08ac0c18c2083f3059c54d80d104223d443c287cd1bae094c54541c78216043c7ac8a0882cf01f4108410d8b92156c67c40d194f60724108825101a204340b38a9b1a12112436a921482cf08441fb816681a329ec06889eb24b62a6c130821114f603444f5925b153609442e585ab079a0b7c38a86e90dce094c5348ac7151623e401a855b0bc212fc0c18a5304aa2afa0c1c2110b960db433a8ab503f20d4455f40d194f608440bc80d1141216b419083cb153606743948ad5035e0b7c9a18253073e29a4545823b0f0a42c42a587e10306089c0858a53038e0a1c1bf8336833b084409f8a8b04a60982068c19d01a204fc81d8a8a81a3067412882110b9629ec1258a8b04ce2a6c03e915f1a1207f456a86d514d20efc06888670dd62b1a133c211046642bc563419d84a229ec01a824b151623e40ce8ac715361ba4130424b849629ea128ca7b04a22a6c108925b13d60c8450481e3033909461088a7b04a209863948ad482cf059c8c7937313d509462d58ce6849708441f781af15aa06740e641fd849e289492d89eb027e092c3c287cd048228ea0cec24f144a084403e8ad5064228241df8d0924b627ac2e5915f078249842248a8b147604fc12591d50f061e1456387770f9a42bc680824102e62d2c04e810b14d206740fe424f8422172c8af8697078246f433b8d830272498422480d914d20b445458e031475043610885c9049e2a6c1e0832124b6457c6849261141227ac31c81e3144a46f46c18163021a0bea127c21107ee059c4f593731cf6463a0b3c21103de07a45048a2500930f2c821816724e2012490e423b84962a6c108937313d608ec02d424ba4b627ac8b4823b8b8e2afa11bce7708a6417a009d24d002508d68308626846707bc1d991d4845704fc0f4834305421f842b88ee4826704cc055422987764d2413542238b4a196205fc1ab05660c3405f41a387ce303c8b089710b0e17d42d485cb07d206ac33b8cbd1aa2052c2f28d1b093d06768be8d33199605f46a3413385e604ca0afc04b03d207aa02bc0570196019c7ac90f3021602c40af80ab1b2608440f8819d03ee02bc1be8770833b08641708de526ad057e0f88057019643cc0588f5902160864033830502424c2c0fb4121876a092416982050632099a02bc055024207ac1e280af023607fc10c83df034e019c1f4880519ba382c02b412180ce086408d81ff078a048410085b31db60ee4182831d0f7a1f2466b412187721c0c1828113063a1ef402a83df034e1f5440280ab049235140fb411b855e068c08d823b00aa032a08dc0350036046a037c30b003604841e5812b261200d49418cb702be0dbc037819c843f356c1e9928521e504d62428538816b13942d585c905ce03cc1c7858f0ca202d40fc8135111618ec16e4005800a09c210cc005151108460028ad0841f00145594201800a2b120ffc005144507de0028a5083e7001450341f1800a28e20f6c005157907ae00289e883cf001455341d5846e412a0e6c7291535072e3948a0a80bb172c02e41c3819e493a0ddc5ad218e00fa0d6c5cd225221d400541998766477442d419796a235420c6c071222d05de1688e5f04c2098c76f4175826211120b3c5ad1231036e0a490b10f92036a0b0c2d50a39056e33f88f50a7a0be45ed411d803600d49c3811d26f5055e7e281cb1ed5028e2d6801b25fa00d201fc01b006a00fc018801b006a4d049c093430c3a) (ReplayFast.packedGroup 6 0x720b7c1f70432019c6da8201060a07fc1ef81a502c2032c3818725003a18dc0f680ab1ba243320b0c5b10405042681d8079806a01e4033801f0782018403481ff03e2042410c894b02921e143e6824101b50426224801e80f300d400f806100d207fc0f9807901961694392801d1a8a042423981ea821307dc0ff80351be6086415f831706ee0424055813306ce1a842df81f10bae3822084c1ed006a07fc14a80df01e2079c21f84351ead01e603081f300d207fc00f83c71be6086423280db1b9207aa00fc06103e6012c00f80350e661ca4018801d00f20d5403f8067123e080200fc04b207600c43848733003d0186084806102c1036e055813325d5018603481ff021208641ef842500c207cc38183bf03e205bc1bc806707d206e40558133260a07dc3928205003a036c31b803483731c0c13c81f71a8a01520b7c21903e205bc92d806682df027c099870304f237dc0fb410980d21094030837704ce01a403083e3084a0ddc0ff81f3015604240fb83bb04921d0c06585a502de0f04033809f05a207c410285bb0cca40ec107803503da03c417e80df040216247a3416f80d201842328424821301a403083e3084a0ddc886406980d205bc08481b905da05ac2b18fe6837332ec03441978e52032a034c109009601a407481eb032e00c2034c10900961ccc034803082df04241d2804b0e5204de3998078821307cc084813710be0b3c0b78725003a0efc0d2821900ce2d4405581f106ba15940fb416f8e4a007406b869d10be2d441f381ab07820de41b9866b03e2351490e9271106e0c442a187e70656398a09bc109026e0dcc0b0c07902bf191c0f84137819649b406b885f0ba60f1c1f381ab057a05bc85b809112d608342f5410987ce04243a180ca82130f9c47181f30e4a007499b81f716a202ac2e98703034a019c08490bd243a086409c822e8213019c0f98725003a4cdc0fb85d316a21c241f381eb021e1e440fe820f0b5e027c59e8cbd0b023ad441241018ab6067a071c5c703d9024690e807324e101e6065801f80f200740f58091003e46140f581f701c604dc984837901a6092c10c80ab03e2087477793591e21038e0fb9185041e08640338057076a07cc12581f1040a076c10085b126d2196c9a687c30f524de46c980aa812301e40f5806983f2007403483230b6208040f98219012201840808db500cd02461e8885f106239ec233406984320074048820122e2019c18281f7009607cc1d981a507ae01a401a850d03fe2d4408485550156038c069824b0cb616046798160812307cc10c801d037213c40af8db500ce024467a810082bf13c40f980611cf6174c01a815f0322019a0dcc1f7009607cc10c83d711ea083c12584df00ce0f3438887130cda15ec0f890fb00c2057e1e6830f154a0c4203cc01d02be01e406581ff032f35340f9817905da11e4938921d032e019c1bd81ce80f3032c0af8179003a01e423c81fe824336742684079803a057c03c91850432083c02b806703e60c1408783b70b46367c0dc4079a30a0f1c0bc8805045201e410c80ab03ee015c033824b03e60c14087812103e108a613d8565084901e68b883c7100a461410c820f015607fc100811b07ce15942cd81f301a6493420281f7022202e4168807903e20924114821d0cb63af4199919282bf00740af80cb1b2609ca13ac1c902f210947ac938100ae0ccc34d427384e607240bc83e901e2337410c80ab03e207b410e80df1e9e3cb41be830f02e509ce09f821882bf0864065815f0039073e0bc81b1021e0d8a0afc13f07be09cc025817907be07240af80ab0202019c1bd8305075e08ac6b281ce820345c41878201020200d2139c1790392057c31b803502e621441429171040109c60a190dc81b7069c182831b04e6091c06d87bc84d702b4283416582ca4b5a134d0cd021e4692133c2950266027a037c37500dd0226044845b089e3a4a131d131226509860bf8e3c84b304c428390f684a719149b3425183c611ca0bbc1771969093e00e824f17ca2ffa127c65f0cba2f82125c20f017207ca11fc257120d08c611883fe8477296c0f789f484630da402890b4816b29ec08780b4845b1ca454842119f2a060474b42078bbe14e20fec6f1026200247c641f9a61200fa0e6c23101fa1c8a0e3c733081900be376802e837f19ec44541bd879211f20dac33f06160dfa0d1c39719a506761558b550831060e7d58e5902fa3dea0b3ce43062a395c0be8fa8826b1c9400e41178cf64664445411581be2d0c2f14113881e0ac2068c5cd099502d653d8113171d007605a8ad5003a28941088d4d14120fd40d78a7b01a2149c15d8a9b004e2b1c48f819103de045a068c035042202d456a85ab003a28942e681ab01a22a6c8de9369051633e409a84d881a300d405a8ad5003a289406889eb022a0ecc0138ac7003a28940f7825f23a90346108855b01a1045e54592fb13d5009e01380d1842202d456a85ab003a1e3451240278422007451285cd0aba155c4f58035022e034409c8143004e2a2a08bc211003a289405a8ad50aae0aec54d855d13d607bc46a8a0881a308442ae89eb003a289405a8ad50aae00d40688a8b07da259c50481af14f6022e12d85670115034605a8ad5003a289406881159a9a2822068c2110aba27ac00e8a25016a2b542ab82bb1536)) (q (ReplayFast.packedGroup 6 0xd40f8801f00aa0f2c09580db09fa0802068c01f0b72086402a80d10236431c8b8876f03fe07ac100803504ea23e2068c055003e16e406890c703d5034600f82190b7203446a681fe81a3012c1eb8055003e07a448c810b01c61f6202ac05500960344384813700aa012c07480d100aa007c01f811e81a301540184067860a0f6c1d7817480cb02b416d405582be00746a2806700ca007c0af801d00aa047c0f5811b03fe40ec01a8141078a07c41f181f7040a034409881330156100c350835f0b7e175c7da413180aa007c03281eb023607fc81d8035028207b42f187850e8e0446178802681a307b400f811b03fe106c1b3869701560f842f180df05a614ea03cd0fd007d019600f936b00a9009e0328a8f03ce009c136806900f205c40dc8aab22c20174392801d057215940f940bf87820f9c2e68ceb0cee46f44028449087501e60f3802704da0f9c2e891c100f202fc20a4079804e09b41f385d1238201e405fc5431a1101e601381b904da0f9c2e880d12381009e0f38131215e079c09885a7022219dc8de85cd07ce01e40b881b913fa009c20a81671a02042c0b783c1030e303c05f924c830f0f9c0d5850f066105be53781b913fa01e40b38d0103ce044401382b902e2043c0b7416783ce04440348aaa804f079c0888069155604c40888079037227f41d389070aca1c940134131826201e40dc89fd03b6079c08891bd0b9a05c40028187082904c60f3811100d201e40b881b913fa2cc464e84a3184615941298ca68223079c03e816700f206e44fe811108222aaa088ca6f03ce01f40988a1902e2277c0dc89fd00f204440edc4a11545044603c8171037227f45988c9d1a2e044425183870706308c0ed8a810fb2171c64c41db85de313483882d105ea329c6988c98826311240f38d0922c218e45408a1902e242bc3cb803502e605247d7407983ce01f403c8a1915562a840f381311c5204d2098c1670eea42c42e39169150243340988449185d01e60f38775026201e20c3c5610a86000a06ccf45214901e68de81b91a1201e406c854301a317a426c856501a103668b0817100ba19dc25f869701b246f409c80351a6e2a8203cd1610d2e342433b80d9237a04e42e685a9082a052c2a184bf006a34dc63183c1089201e20b7c725165d059e0b889de8263059c3bc854b03ce04c403e816e8263059c09887790a96079c0b881b913fa16943928b2f193e3c242398139237a2f2a0b7c1e702e206e44fe8b3119423c2409c8141237a2f320b3c1e70b9204c40dc89fd076e1de43e0817120762a041828db502ce134418e8b2f1656042c392855722aa139488c85ed1661059e54081710372076c4fe413183ce04c48578171006a277c0dc89fd021e05bc2d283b70ef21f042a581e708e60c7c7848187027246f41218b988263079c18b8171037204c40b3816f0e121bc47be416f83ce01f40f381b913fa1de42a58775216205c4598810f02de34a48de416f83ce2f34714816e83b713440024171a4b605c42c6826d03b6079a0b8c1e702e24bec136837726da07e418b931b0de23faa0b8c1f902e2079c540931b00fa06e44fe80350322326c3928c9c83b742bc086855b048905c60b88d45148d05c60f381b913fa069412b81db05e607e418b817104da163415d82b925f646f427a8035047e034c54081390de20644683822f189505c651781f904ae079c0dc89fd02e207f44838aa309aa4d7a0fec1f9040a079c0fe831704ae06e46f383771a124d3c5a580d304263b0a0fec257037217242ad8457047e034c76841f9a4b629ba0edc09f06f229bc0f3809f06ee2a041bc81b913fa0eec12b830503b608140fc826d1b6a07f42e490af021a156c22b8c9d192e199411141fd8b9634241f48e291b522d2c6fa41f983ce027c1bc825703720f9c2c682bb0572173427a86f1199e17a411f80d3005616fc77541db86ee2a040f381b913fa076c5fa8db5032209b42c68bf683b7169c2ae84f5215e39cc5cc8df317ed06e60328a8f0642079a032c733155201949a781e680cb0fdc0f381f913fa06ec00281db003a29740328a1903fa06e453783af0456125c5408203a07600d20dcc3f703ce07e44fe81bb003a019450c81b90e522aac09582c9023e2a8c01a88f9150107f60ed8a5d03ce007416a8a4706ae4c5a0fcd31703b629741ec81e7003a2a7c0dc835711b2291a0f9c9070055076e0f38e29039d076617f81d9060106e613681e707ee06e444b81cf269e01920e7c733003906e60f3826d1cf60fdc0dd803513fa4c5c97d8a8107ea06bc27a8a6f03222a8a0b7cc4d219a326201cc03900c9059e08592af042905860a191d482ab201c50d410982ce001207dc5850bc902fe05f82b3129e307a068c907059902ee23082d680f30f9c15c85cd035616a46c180fa80d317340d585ab237a0aec71c866f02aa179c103848501a101860f481ef13dd015e21691f90855015602b801f8212086403c801f00c201a40ff83e90b9e015405581ed01e207c46d480df169d015600f805507820a5406d40558212086403c801f00c207cc0338db5040201540b080ca80ab07cc0348061003e01e408481ff0432019c0b78305076e0f7c0d2870307d2173c38f81f10df61bdc0dc83a7016201541e1863705ea02ec055828f048e0d2a0dcc7750f92097439280ab0c6e) (q (ReplayFast.packedGroup 6 0x34843fe8783081e075c01a813f01c901ae00f832109aa2a44549846114b6037c0518005039203c425f829b14da01ac54a842300621bc47af406b81be172c85780350412050453f84fb0229018e23081d08093170c07480d108c2074a01cd34f007100fe1f48195249900a6190801e8017007c014811b00164a3401f400b805216dc00583352086030c145400b805201ac2e685b7072e0e6c0f08ceb03be002c26480c71b7a058c10b848900920294048404982620152005c5cd072e077c1e581e1005242b408d81a9248a03fc04a806309aa0244024800f0d2a039c056800b17ba354c03b40498796046c1c081a9005216dc2e690ad00d60f4c1cb81df0796491407f809500c61354675840b0736078407782630156046c0e0808f00920072055c4850b3e163c891804a811f01ac1cb839b03c2173467580ef04c602aa024c177148a0b9451440298236012400f80290b5a0472024c01f0092023a048c11b03b1023e060801f0b5a07042e68005023601ac07580391a9a49c41fa83010d220e040e68129011e2f74062408f8b5a49c404885cd0352039c047804682531a4470c828281d716b42e6812c818f16b42e680c70992121c07580ff02c60ea436f40aba0aa079c738400ba0860e5c2e685ad17ce43940d5800b04d6219203bc077015502568a1850b025101ae035806d01362174872406b8b9a48e40ef806b072e0252062c239049e4162060c01f079e1df406080c50b5a0a2e85583f500150a2684181b721250a1e2d3801e85033efc802817f1d35016e2e3805a807700ec28d82618be6098400b9132836b06d41c0427d83d6394212dc1e30282171412d427ba126079c75040338b9206240198e2684f33a5c0f8907a84ef3a8413ac1f1210509862fa842708d5060e0c18261030205ec722426184c23dd2115c22b1ca909ce0bc800884df1c9483881950039091612281eb03b63fba06cc0d9226509b67f181b71fc1099e2d6801e84af03a425a4253834e0e42125d067036e41aa123c195013d055e2d1873b2152055a122cff9036e3fc2076c005003e4d3c19c801e815741740db905e814b029405580ec84873d740db8f60847f08fc0f88f5c847f4b8c2f9913303ce3d8211bcf15036e3c6a10fc01b006902a6054821e845707c47f84223844608aa11ac1e71e7108ae72881b71ca508a68cc805480cb169c272930300ca163a111c1e703e23fba10fc48708d508760af8a1c8433135400f407381e203bc03991bc842b0034217421387ee27fc0dd800503d2286a106c01f0e6600741ab81c2840f13d402341fd8b8e138c0a480e906e238c20fcd0af155d065617981f9032a07f20fcc01f00fa06b451e419583f2007c17a82d106424d3c0d68a2913e228c412481ed08c206520fec1ad145507e60d68a32832b19942d081950f56055a0a2ca6313ea28444eb8a6114d616742e28144832b0eec9b041578172199424041078b96007a023d21d01ae217c938810707f5008600f819b0042066c00f8aeb003e066c987819b031e011c00f81f7243206542f484d50afa081c2d581fd06f2169c37891bd21be4abc8b08d450056055c0aa40478336007c2f4801f0b96011c00f819b082a1362023c047003e066c0fc92190bd2135498785a7112207f67fd81b71fe507e600f818f033607de97e857d099e428c71341c38e522ada023c1fd03ee07e40c7819b032a070c02388910426280c012820d13dd084e012816700623e3c0d98f14841f0094018816782ce287a106c0311f76437c6cd420583ca28b2023c01f033606542d39299003e169c0fe819b032a011c94a8204840f011c21582058b4e148a100c5e9003d07fe00f84cf25f903ee2bf80fa83fb066c00f8021804205360a6801c83f306ec00f41f7831e48720f9c72914d5009e22e8026810b021401341f188b2009a0f6c4c1004d07ae22a80268107020c01341e788a6009a0edc44f004d06e62268026836f112c01341af88b6009a0d6c649004d04c6898813080cf07a4033419983de06620b0c1ef02c104562e38114833f078c4334129825206b203cc93b00f106763668234805f4ddc01741978592013e9b9804e820f151c0834187835e007a0bac237004d05c60118a2682df12ec2b784b68243078c09085670651059e50181e51529059653f81e513f1057e54981e5140105462cd826e80c3018450b81e313f504260cf8108829b191401341198232009a09bc5ab003d04ce3b280268263444c91b82c4824f0e5401340e9886a009a071cf8d1fd6060474240db88ae007a065c5cd003d02ae15c801e814f19dc06d408987e2484a043c087004d01be044802680ab0674013404ba302009a018c41f004d007e055805500de07ac06d804b00aa02ac185801f079606a480c83ef014e038c0858333006207fc20483db1c1a1ca401a80cb0b7243cc68f821f04ee054426b4031803e353406d803081c7036c02580e3003d029e06d804b003e029c071cf59032d029e00f80e30196353407180cb003e0154093810b01560fbc0d483cb203207ac06d804b03fe10241ed8e0d21e600d405386ff02c9038e06d814c80df01bc00f40db81560f8c02a8373003e0f2c20240d18a6615b429840ab81a2032c10c8055003e00c4392811b003a07fc92d81ed03d607c409f80db0c6e02ac0db85e281b7086400f811b03fe) (ReplayFast.packedGroup 6 0x9440878a1701ae2a4c34b84610b8607b407484b3101620343bb88690ff61d1c34684111b8a034423d817f004d014e9a7801e8037014c522806300a6291400d803500ea27cc02d8a4d011627540f782332076290c09f8db5141e01ac520408b821a007a03ac053148a007c00d8067806a065c0e74053803e014c00d803507d2007c0338a4d0e4a0074190903b032a38a44f98a43147e4934520830509c21ef43e4825d1451019e00f801b01e5016e857801e807f0654203401b80b6291400f801b003a01f43928a548037016c522801b007e290202dc06300b6019c520406b87ea061a033c3cd003e16ac399801d09e20eb4507800126dd016e1fb801f00ce27540dd89f300b6290c0c88305149a143427a8a0e80cf1ca452a801f00ce01ac1388105148501ae033801f0fa21e247a88a0f0072073a033c9f300b607bc52181430115006e00f801b00a701f452a401b80a6275400d89f3003e1c9400e931b048e29341bb81911485014e00f806714aa1c9400e83211c5227cc51f805314861344798824c80cf01f400f4053803e01f46848a550b4a09440298a0e80b727cc02d89d5021e07bc67b8a0f04be022a02dc01f25f6283c0f28729123e2954526807f039d00964f9801f1492168c2e583ef00b6009403e8187148a12740f78251011621840aa405b80b6290422487291489016e4f98a490b46007c3948251148a05546848053a37a0d7c024c2470269009655b8a0b01722952000c001004738a400f4001803e13542e58025000216b419080a3000a008c6128a9314c2014c08f804880a72ab400281c9150a04fc0298d4900ce29cc0958e4d157200c47d24053835205cc2a185390e361c7c9448b9a8047009401183db00a6016c86684330155014e0118001003e1e143a38053011e00d40cb81f280a71e143a380230002007c26a805300d6023c01a406b832e070a029c0df0f0a1f343c387490046007c00080250b9612fc05d80a50d2e00d437681970e522a3409f829d0545008e2e3801f00020c842d680250b96135425f861514b62a443c187870f0a0f8406f846101761ffc3a4854b0d2e029425a87210dda00d41cb8a7f032e04fc54e87d90b42061408581b909890006012801f09aa12fc0008023000a01ac029861514b62a444fd80750f061e1c1ab87770e922a7405284a1006a42bc54a40ab806a40ec52c408f82820442035c0010046007c26a8005004a2ab45498a0107b60ecc03587830eee1d641ab804880d7126c01a903b215e2a140cf8ab88047000401281c9003e03c42e584d5097e008c34b86ed00d6023c029861515261e1c06f8749014a00d42ad8f3c80a7023c00f85cb00461a5c38d86ed0e420e5c26a8025000201ac029835703921ca45058171151a0ecc16c8a3c814b171406f846104ad023e00f85cb00461a5c38d86ed0e420e5c26a8025000201ac02983570129014e0008025003e135425f807500a627d45308755147e168c230914d02ae1dec53588030b564bd203ac615245e02f2029c02500a6280412a89f280a70094029807514960e4c5604075877a018e3948a5480a7009400f84bf0b5613c438a80750cb61bec02980351496290c0a480e901be018a035ca9114be27fc0528a8307660b6451840498e522b02011c4bf003e135401280490002008c04780d300d600ac76a408f803e0d5c047809583e6296a047c01f06ae12fc26a8025004602ec90b4023955a2a4452f8ef7002b08345244001804a007c26a84bf22c2065434b86c10002091c6a2837700560c9c0108015009201ac51840018002007c8b0869700fa009426a81c9097e00140118035028a0f84142808e804712fc00f84d5004a458434b800500020fa40ca807d20764934011408f955e02ec55c40238092023c14980bb14c6295c6da8a5880030fa40ca924d097e007c26a802522c21a5c024807d0002008c052809508c202ec0ab8d45147d02563ce8d45149500066a28000811f2ab45388a5f04d22ada000c4bf003e135401291610d2e01242d3869d0d3e0654684807d0b9600ac24e83b700d62ab452f88af156e292486682d707c2092438185a5047a02cc05b878708be118c12980010e920ec40a78309060e05bc01a860f060501ae3aa80b90176292a024c9ff13ea02ec5004025803e135425f806b004a458403e819507d2351434b802b0d82493404790af263600d400281e3028227fc4fa8a0121ce0122047c4d5048e06540e480f1097e023c0f1800506ee0c9c01086f1012a02943aa80b917c5029655680df14bd02560a38f5519863db2047c9ff13ea28048738a0b13e6280c018859b0b8e1184332849880ef138c089402580d6072400f84d501224c6c0b380f1004a057c0478077006202543788f5f1ed622442ad8e370596079c7b14095a63616ac11092fd059600d40748f5a81230184002408f82be037c4fa81e514b501de03581c902ce01dc0f2808f061e072a047c1e500d6057c01a81fd02ca0d540e54077803e13540e4806b004a059c018815f01e227ec0f189dd00ee0b2c01a81fd01d229fc7ad8375067901de03589fb03c6277400f84d5039200940b3803101e2156c7b580591eb901ae0e4801f01e213540d384bf0b5a0c84051800503d22a445498a5b0b8e037c23083e100d60f2c0958e4d1232071454a810b016200c42cd847f02a2)))) (q (q (ReplayFast.packedGroup 6 0x34c033858f012e001c0318e491c3a099401240638122024c1af806280fb017404180b70a2602ac04e8219091a01f467040a18a2a144c055809d01c60012041c0b70a06144c14385ed02621c4c94e839d001e4d142c7407d8246021c1b54067810e019c516405d815602cc02e40678e5228f202bce7f03b639f2008c24b03d6076c8324007800e015c0088e9503b63a6a008c1af03ce4232003c057000e019c13d80b500fa0374008800480fb028403f80b7000e05e40c0808325961454248848300fa163a050c1e71ff9021610c801180fe02dc05280ab085210ac2fb85f5001e004449f408383ce3e4a01ec219014a02ac0a9803c80cf015c13d8057016a019c0a6407d80a2040c432917880cf08642288ea680af019c20e80c904ed00ee16180b90076015c007800d2266229c2f984290a12045a033c0671d1a3a840a3813d0a263a9a033c1af01f201f403380830586001c090813d0a2a3e5c0be84411f7d020e03e81af000e150404181210501020e965818280cf03e403e8083010a06bc84d80a10172001c0708067007700ec82040e1835e426c06ec21902990286889904d0c62404c16189cd23323f042488f6721423c8c15280a101c1019e0338f9880fb01f497b80dc80fb06bc09d909b000e02e403e828709ca163c2418261085a003c00688a680fb0f54003807d0906151406e413b835e04ec0a3c53f01b904ee003813b024204f4289909c827b44d409e843e827f029405580d1226a04f62f982148277001405580a505d5048603f80b7090605142c78535003344d421f80191edd03e613a80c98cf6037205ac0b51d1a079c83b40b583e206dc74a4069a4ae01c403480b504f206dc0f38e8e80d301a474b81af212102d600180b50a26145410881e71d55025e04b929c816b000c10d80dd016a3a5c0c086b7003a3e5410c92ca816b086c06e80f902a6000c0f38ce31c5a399c35b82650276014471f80bd02f606cc72389f3016a153413940b580a202dc03f84830432163c29c80b502423f5c064413b83ce42ec75540e181c204ec09e81f481c307ec25e84a50f3e1d8c112813f01c1051614380b71a25050e0db8f388267088c1fc8132828338d414f8ea2807b10a421585f70bea0044277803c827302e4143913c807b02dc03f800f001a11ac01e858e826b395c0f88ff28243162c2828b9c813313a42b04097801e4d12013ca9d004e29b2049cf8103bd01c675281e7212d010e4f8918d008501be2148891085617cc049806e80db07b400a406181720a1c04b404580c222a2021c205172d01060db90688043008405280b900da01c4090857d0115008601080a501320104022804320763e2481780bd20da06247f38f0d03aa461a08ec4e5023900ce052832f06ea0084087857d0066398a00fd31b003d04c693b801e8203040400f40338066007a051c0a3003d04b60fb801e825346bc00f41219c4e007a08ed273003d0196032801e82374c3c00f407380e6007a05fc0bf003d03ee07d801e80af015c00f405f80be007a08bc231003d045612c801e822706fc00f4111822e007a087d2fd003d0436211801e811b023400f410b8596007a082ccf9003d03fe0cb801e81ef397400f40f39a12007a015c02b003d03be957801e81d746f400f40e7895e007a072ccfd003d034696e801e818f4dbc00f40c58296007a061c357003d0306344801e817b439400f40bba2c2007a05cc5c9003d02de2ee801e8167155c00f40ab8aba007a052c55b003d023e2f3801e8117179400f407f8bbe007a03ec5a9003d01d682e81f11ced01ae03581f103d63a7a035ce8f035e4202034c1db03ce3a7a033d00d03023a8202ec05d003d018e07b801e809f4c8400f4049803e172c2f380398362007c8b08d45005602e400d4015803e00e4548807d156e0054538872504de00740358a8280730054538803907de061c0e14039950601ac0e740158072286c00f8049152200540f28212802b012454880391436013c00a89fe809f013c557891f1b6a00d481d8a82809f01245488729156e013c00e806b00fe2a0a027c0490e662a42024c049000a00a44ff803914360484541825b0405012600f804926362aba024c04f15064db41bb8049156d013e0278ab700c604d2027c01f021a028c01a819113fd00e600f804f152201a455b80390269013e01c81ce802b070c00f827f009e0fcc0028a5f00ce3d4485887e1044e0052035c0391436000400f806b26de2ada035c22d00c70fa403191cb1491018e00f832113fe065403e83e91c52297c01c8a1b07c200042e58249156e16941df8703003e179c92685a714e212e45574039803e38a452f83f5007227fc0d280751506018c5488069032a15948de8ab7249a292409c8703045e29c2031c01f1c52297c03a8a8307ba00e44ff8063000a01ac01a808b03f101ae00f803913fe0ecc03a8a8300c600140358161155d01d600f803913fe018c002885f1c52297c81d8075006a2a4403583d9155e022e0cc820d1d2101ae00f885f00d62a0c03f8ab7045a01d60ca8f17237901ae00f8e2914be050c035882b0fa60904518406b82222ab2031c06b1522007c03181c280d7007c1fa937b043e27fc97d8a83006a496c27a8a7103222aba031c5ab0b9a06ac103402780a62a44083801f004e27ec2d68039142e00042f340278b42) (ReplayFast.packedGroup 6 0x1cfc1a087e71aa201942a89179021100a600780010356086400c80cb020a05a422391330bfa00a40b6813901b100a600780010112009c0d5821900760064010800d000a027403a8135028208ea013c00101961f7473a8fb2801f000400c8219004e00a4215800f113500a6143811a804f003404e804a8033000406581ab001a01fc013858f005200640ee80032245006603f8001019606ac013858f0042005e0068029003200040658219000a005c0018561224605ac602837f1aa204bc20b402989d6139c2b040278002086401392708043000410c80a70042007e00f8027815a184c9a286ca80430f9c92680cb0356003404580fb050e0454004809d1c75007e00080eb0356003403f85390039006627680988003008c0004017801a0272000c017000200640148a16803300041fb843d143a005c0068219000a030c06a811f01fe3ccc01a810b02e620d409340178002006410c8015142227bc00f8a1707b2005c061801b1e66144200bc01f00be005a00fc2190042005200cc219002a003401340178432003400a8027003203c410c800d1a1e00ec79b801f1d5a033c66c81f1002d007e687821900763cdc00a847b1e7e1b040898f3c803308640068019206a007c0168045005500b60588219032a00040aa828d0d8202ea015c01901e2003410c8f39005600d40748001143900ae01582351c5d00ae44880b300c1007e00c80f10432007c01580cf02a603d48c185f50152051411f8e34805700340028ead1c36021c035401f8432003466c88911d5a0a1c0248090803300640788219001a005400f802781220004010c03913dd007e7568f391e6e33640dc8e2e803303c4006801f008a006200fc219032a00040aa8219001a00646d980908033050c79b4017998a44cc89a85fd0152039471a4011810e2832006c011001a005c00c92f704320b0c90c908703e23a9200cc019002e086400f80170042008c07882430002003410f89ef043203040b880150e5200e450b401f803e2242010c01704320054065810519760064006885f01ae49c400f86c1011a22447368289046e11ec8424019802e086402580191136007c1d1401980e2005c10c804b206a006408380231cc649bc01786c51d01006600b80011419005e0088200801b02e405280db002e00340d4826700ae01e4057810d006e43a409c400d802e029405c805b1122410401380230032003402780010056457a006c42b001a41844488bdd05ee00840ba4027814a056200cd0610d9a40d40ce81a31bfa1b140374017814a02e40828019014a012c00b8135004e057422380d8804f0294087857d07fa028c0ff8101034218fc8998e3306f200cc02140219f661b2a00cc0a5004204b40c78040802f029405c8019020a005a00cc11d0252026c0254017814a0474092828709ca147c0c580b9088644cc0138119002e01ec10c91d906ca1512008c0530156004401f8051003200c4215800f00b2029410f889b007a0874016806d009900c60528035043e02ac02a80b700fe00c410e801502ce083c07484610b3637646ea8076806306ac0234019814a087c055844101a204fc89a92f7139a00642fe8017069e11ac00a816700ba00c405b807f1bd6163a028c011014a0654033805104521b3a028c247032603ac052821f00fe01260008015009227ba026c011211e079c74e403f802202ac052803f01a204fc89a801900a217f400b804d016e01fc10c9098807f018c00880ab007a014c02c803f201200b604286c5005900f6055803c80cf02ac0ca803d807a014c266406384460046052821f0156066c12380350022086444892190002033450f826d002a087401880e920c900ae10c81550055017e0b88729142d0046008819b048e029410f80ab00a60334448806d022208741224011802202940cd8035043e02ac02980cd1122018c0888053048e017c074821d2011018e0298247006a3d140c6805f01d208747f2405f9ff2083c8394011826e02ac047815b068e029490c819b00210176052813f00cd014609f805080af017c10f403f835e00fa028c22b00ba09f2026cd69036e07c46b79219199500de02680510179009e66d81f11bc1009602b81e7035e41aa00ec56100070094055809d00d2015401b800324e2487406b885f01fa009c923801c804f035c36282bd05fd007673581331459000e01b8025015602740348055000602cc01a801d008a03dc095814d000210f4013403780e602ac076803700c63b32039c029015603b400181ad00d728340f189f080d302cc088401d800602ac076804501560014029801d01da03dc0e3403787d2029c0838ceb03be06ac07980ab0166082c1af876107824934686803680cf4bdc035406381d602ac0598247017e1104105806880bb06bc1154003804a02ac04e80030cf6088a012c02500b900fe0ed8e52804b03740598513004a1454055809d206a019c03183c1007e1362031c0ab013a0094059851301ce1454077903500ce01f405b8503050e018c26c81950002472c01f839b073a163c04b808301d6029c1ad8613015a4dd4039408382aa00ac365407d848e10141e186911c32001a033c0ed07c60f9c827837d02e6105a031c37d048e1362012c5150a06144c055809d01660a1c01a805d016e020c03e8005206a02841c0837f036a04ac82781bd073a)) (q (ReplayFast.packedGroup 3 0x4a001c003000d002690b8001018d001e100800180023ad400083f5000e01fc00080cb03560864006921303be002435685390ac2000c0034009800e00040659213001201fc005821903561b2c30980170b1d002600380010432065400f80a6800f0864000800f0012032c040808b000e10c40254007850e032c082800d000a005404380810a9a418400d80070cca28f2004c00101960414005800d0356022c07d8115050e1bc40048f9a8017002c000400f8002002c0078eb50001003e00c8021001a08640028029001e483c90c82c3087227340138f4b047604d2014c019001e00a400080cb03560864006834f180a) (q (ReplayFast.packedGroup 2 0xc002800d10be027400380090a7e40ec0054005800200141004003800e000c002c195013e003493080f300121bfc812400380020034001804504ce0312001c0f1000600040068053018e0274002806d1e76395400880df0129002e1bf802480130074006814c8007000c0048195000e00341f485612076) (ReplayFast.packedGroup 0 0xa680230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32505 : (runProg 6 (evenMask 217) (s32505,get4 s32505 0) p32505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 53] [12] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6503 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h52 h60 h64 h72 h80 h84 h100 h103 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u59 := (R u64 (R u60 (R u52 Z3057 52) 60) 64)
  have u58 := (R u64 (R u60 (R u52 Z3063 52) 60) 64)
  have u44 := (R u64 (R u60 (R u52 Z3069 52) 60) 64)
  have u28 := (R u64 (R u60 (R u52 Z3070 52) 60) 64)
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3674,(R (R Z7459 u59 59) u80 80),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4760 u8 8) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1653 u80 80),(R (R Z5391 u84 84) u103 103),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),(R Z6618 u58 58),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z141,(R (R Z3980 u8 8) u72 72),(R Z7746 u59 59),Z141⟩,⟨Z1137,(R (R (R Z4839 u8 8) u72 72) u100 100),Z1137,Z1137⟩,⟨Z1948,(R Z5725 u103 103),Z1948,Z1948⟩,⟨Z2775,(R (R Z6832 u28 28) u44 44),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z440 65),(R Z4151 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1253 u72 72) u84 84),Z4952,(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R (R Z2162 u44 44) u58 58),Z6082,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R Z3049 u124 124),Z6973,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z576,Z4463,Z576,Z576⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5151 u100 100),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R Z6343 u59 59) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3460,Z7207,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7498 u58 58),(R u65 Z29 65)⟩,⟨Z959,(R (R Z4778 u8 8) u72 72),Z959,Z959⟩,⟨Z1735,(R Z5469 u100 100),Z1735,Z1735⟩,⟨(R u113 Z2555 113),Z6719,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4004 u8 8) u72 72),(R Z7823 u44 44),(R u1 Z195 1)⟩,⟨Z1160,(R (R (R (R Z4860 u8 8) u72 72) u100 100) u103 103),Z1160,Z1160⟩,⟨Z1976,(R Z5777 u100 100),Z1976,Z1976⟩,⟨(R u127 Z2822 127),(R Z6864 u44 44),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z497,Z4219,Z497,Z497⟩,⟨Z1335,(R Z5004 u103 103),Z1335,Z1335⟩,⟨Z2184,Z6131,Z2184,Z2184⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7011,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z616 u80 80),(R Z4567 u100 100),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1490 93),Z5209,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2337 45),Z6414,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3506,(R Z7294 u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,(R Z7544 u59 59),(R u65 Z62 65)⟩,⟨(R u52 Z1002 52),(R (R Z4800 u8 8) u72 72),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5534 u103 103),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2616 113),(R Z6768 u28 28),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z281,(R (R Z4031 u8 8) u72 72),Z281,Z281⟩,⟨Z1192,(R (R (R Z4881 u8 8) u72 72) u103 103),Z1192,Z1192⟩,⟨Z2031,(R Z5947 u59 59),Z2031,Z2031⟩,⟨Z2869,(R Z6917 u80 80),Z2869,Z2869⟩⟩,⟨⟨Z519,(R Z4294 u84 84),Z519,Z519⟩,⟨Z1359,Z5062,Z1359,Z1359⟩,⟨Z2224,(R Z6206 u44 44),Z2224,Z2224⟩,⟨Z3325,(R Z7078 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z719 u80 80),Z4659,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),Z5259,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z6486 u59 59),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3566,(R Z7378 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3861,(R Z7669 u44 44),(R u1 Z99 1)⟩,⟨Z1108,(R (R (R Z4818 u8 8) u72 72) u103 103),Z1108,Z1108⟩,⟨(R u45 Z1873 45),Z5606,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2750,Z6798,Z2750,Z2750⟩⟩,⟨⟨(R Z321 u8 8),(R Z4082 u100 100),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1214,Z4917,Z1214,Z1214⟩,⟨Z2083,(R Z6018 u58 58),Z2083,Z2083⟩,⟨Z2978,Z6949,Z2978,Z2978⟩⟩,⟨⟨Z550,Z4364,Z550,Z550⟩,⟨Z1401,Z5111,Z1401,Z1401⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z6302 u80 80),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,⟨Z3382,(R Z7138 u44 44),Z3382,Z3382⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4742 u8 8) u72 72),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1567 29),(R Z5318 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2482 u128 128),(R Z6542 u44 44),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3614,(R (R Z7434 u28 28) u80 80),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3680,(R (R Z7465 u58 58) u80 80),(R u1 Z12 1)⟩,⟨Z906,(R (R Z4764 u8 8) u72 72),Z906,Z906⟩,⟨(R (R Z1657 u80 80) u128 128),Z5418,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R (R Z6646 u44 44) u59 59),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z162 u8 8),(R (R (R Z3986 u8 8) u72 72) u84 84),(R Z7761 u59 59),(R Z162 u8 8)⟩,⟨Z1142,(R (R Z4844 u8 8) u72 72),Z1142,Z1142⟩,⟨Z1957,Z5734,Z1957,Z1957⟩,⟨Z2780,Z6840,Z2780,Z2780⟩⟩,⟨⟨Z455,(R Z4159 u103 103),Z455,Z455⟩,⟨(R u29 Z1261 29),Z4962,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2170,(R Z6094 u59 59),Z2170,Z2170⟩,⟨Z3158,(R Z6982 u28 28),Z3158,Z3158⟩⟩,⟨⟨Z593,Z4519,Z593,Z593⟩,⟨(R u29 Z1472 29),Z5161,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2322 109),(R Z6358 u28 28),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R Z7241 u28 28) u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R Z7509 u58 58),(R u65 Z34 65)⟩,⟨(R Z983 u84 84),(R (R (R Z4784 u8 8) u72 72) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1759 u100 100),Z5495,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2574 u116 116),Z6726,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4010 u8 8) u72 72) u100 100),(R (R Z7846 u58 58) u59 59),(R u65 Z227 65)⟩,⟨Z1170,(R (R (R Z4864 u8 8) u72 72) u100 100),Z1170,Z1170⟩,⟨Z1989,Z5798,Z1989,Z1989⟩,⟨Z2840,(R Z6876 u59 59),Z2840,Z2840⟩⟩,⟨⟨Z503,Z4231,Z503,Z503⟩,⟨Z1343,Z5010,Z1343,Z1343⟩,⟨Z2204,Z6150,Z2204,Z2204⟩,⟨(R u64 (R u60 Z3277 60) 64),(R Z7029 u59 59),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4599,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1496 93),Z5224,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z6434,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3531,(R (R Z7300 u44 44) u80 80),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3774,(R Z7575 u58 58),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),(R (R Z4804 u8 8) u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,Z5540,Z1819,Z1819⟩,⟨(R u60 (R u52 Z2648 52) 60),(R Z6779 u80 80),(R u60 (R u52 Z2648 52) 60),(R u60 (R u52 Z2648 52) 60)⟩⟩,⟨⟨Z292,(R (R Z4036 u8 8) u72 72),Z292,Z292⟩,⟨Z1197,(R (R Z4887 u8 8) u72 72),Z1197,Z1197⟩,⟨Z2036,Z5966,Z2036,Z2036⟩,⟨(R (R Z2887 u116 116) u128 128),(R (R Z6935 u28 28) u80 80),(R (R Z2887 u116 116) u128 128),(R (R Z2887 u116 116) u128 128)⟩⟩,⟨⟨Z531,Z4313,Z531,Z531⟩,⟨(R Z1381 u28 28),Z5071,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2232,(R Z6235 u80 80),Z2232,Z2232⟩,⟨Z3335,Z7087,Z3335,Z3335⟩⟩,⟨⟨Z724,Z4703,Z724,Z724⟩,⟨(R u93 Z1531 93),Z5266,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),(R Z6502 u28 28),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3572,(R Z7390 u59 59),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3874,(R (R Z7690 u28 28) u44 44),(R u1 Z104 1)⟩,⟨Z1117,(R (R Z4822 u8 8) u72 72),Z1117,Z1117⟩,⟨(R u109 Z1906 109),Z5621,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2758,Z6806,Z2758,Z2758⟩⟩,⟨⟨Z343,Z4095,Z343,Z343⟩,⟨(R Z1224 u8 8),Z4926,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2116 109),Z6038,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2991,Z6955,Z2991,Z2991⟩⟩,⟨⟨Z556,Z4388,Z556,Z556⟩,⟨Z1407,(R Z5119 u103 103),Z1407,Z1407⟩,⟨(R u45 Z2298 45),(R Z6310 u80 80),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3424,(R Z7154 u44 44),Z3424,Z3424⟩⟩,⟨⟨Z783,(R (R Z4746 u8 8) u72 72),Z783,Z783⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5355 u84 84) u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6558 u58 58),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3635,(R (R Z7439 u28 28) u80 80),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R (R (R Z7472 u44 44) u59 59) u80 80),(R u65 Z21 65)⟩,⟨(R Z930 u84 84),(R (R Z4770 u8 8) u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5431,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u52 (R u49 Z2523 49) 52),(R Z6682 u59 59),(R u52 (R u49 Z2523 49) 52),(R u52 (R u49 Z2523 49) 52)⟩⟩,⟨⟨(R Z166 u8 8),(R (R Z3992 u8 8) u72 72),(R Z7774 u59 59),(R Z166 u8 8)⟩,⟨Z1146,(R (R Z4850 u8 8) u72 72),Z1146,Z1146⟩,⟨Z1963,Z5743,Z1963,Z1963⟩,⟨Z2784,Z6848,Z2784,Z2784⟩⟩,⟨⟨Z472,Z4175,Z472,Z472⟩,⟨(R u93 Z1292 93),Z4972,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2175,(R Z6111 u80 80),Z2175,Z2175⟩,⟨(R (R Z3206 u125 125) u128 128),(R (R Z6990 u28 28) u59 59),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨Z600,Z4531,Z600,Z600⟩,⟨(R u29 Z1477 29),Z5179,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2329,(R Z6374 u44 44),Z2329,Z2329⟩,⟨Z3489,(R Z7258 u44 44),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7517 u28 28),(R u1 Z38 1)⟩,⟨Z988,(R (R (R Z4790 u8 8) u72 72) u84 84),Z988,Z988⟩,⟨Z1763,Z5512,Z1763,Z1763⟩,⟨(R u52 (R u49 Z2579 49) 52),Z6735,(R u52 (R u49 Z2579 49) 52),(R u52 (R u49 Z2579 49) 52)⟩⟩,⟨⟨Z247,(R (R Z4014 u8 8) u72 72),Z247,Z247⟩,⟨Z1175,(R (R Z4870 u8 8) u72 72),Z1175,Z1175⟩,⟨Z1996,(R Z5833 u103 103),Z1996,Z1996⟩,⟨(R u52 Z2846 52),Z6888,(R u52 Z2846 52),(R u52 Z2846 52)⟩⟩,⟨⟨Z508,(R Z4254 u84 84),Z508,Z508⟩,⟨Z1348,(R Z5019 u100 100),Z1348,Z1348⟩,⟨(R (R Z2213 u44 44) u59 59),Z6170,(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨(R u64 (R u60 Z3281 60) 64),(R Z7065 u58 58),(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z671,Z4616,Z671,Z671⟩,⟨(R u29 Z1502 29),(R Z5239 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2361 109),(R Z6451 u28 28),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3539,(R (R Z7305 u59 59) u80 80),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R (R Z7615 u44 44) u58 58),(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R (R Z4808 u8 8) u72 72),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5555,Z1825,Z1825⟩,⟨(R u113 Z2713 113),(R Z6783 u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z296 u72 72),Z4052,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1201,(R (R Z4894 u8 8) u72 72),Z1201,Z1201⟩,⟨(R Z2053 u8 8),Z5982,(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2892 u116 116) u128 128),(R (R Z6939 u44 44) u80 80),(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩⟩,⟨⟨Z538,Z4334,Z538,Z538⟩,⟨(R (R Z1385 u28 28) u59 59),(R Z5079 u84 84),(R (R Z1385 u28 28) u59 59),(R (R Z1385 u28 28) u59 59)⟩,⟨Z2238,(R Z6250 u28 28),Z2238,Z2238⟩,⟨Z3351,(R Z7100 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z746,(R (R Z4734 u8 8) u72 72),Z746,Z746⟩,⟨(R u93 Z1535 93),(R Z5286 u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2421 109),(R Z6518 u28 28),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3578,(R Z7403 u80 80),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3878,(R (R Z7725 u28 28) u59 59),(R u65 Z118 65)⟩,⟨Z1124,(R (R Z4829 u8 8) u72 72),Z1124,Z1124⟩,⟨Z1931,Z5654,Z1931,Z1931⟩,⟨Z2764,(R Z6818 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4123,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1231,Z4930,Z1231,Z1231⟩,⟨Z2136,Z6054,Z2136,Z2136⟩,⟨(R Z2995 u124 124),Z6961,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z560,Z4416,Z560,Z560⟩,⟨Z1411,(R Z5138 u100 100),Z1411,Z1411⟩,⟨(R u45 Z2304 45),(R Z6315 u80 80),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3434,(R Z7177 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z790,(R (R (R Z4752 u8 8) u72 72) u84 84),Z790,Z790⟩,⟨(R u93 Z1593 93),(R (R Z5373 u84 84) u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6582,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3644,(R Z7445 u80 80),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7489,(R u65 Z25 65)⟩,⟨Z934,(R (R (R Z4774 u8 8) u72 72) u100 100),Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5443,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2529 49),(R (R Z6702 u58 58) u59 59),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z3998 u8 8) u72 72),(R Z7789 u59 59),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1151,(R (R Z4854 u8 8) u72 72),Z1151,Z1151⟩,⟨Z1972,(R (R Z5766 u100 100) u103 103),Z1972,Z1972⟩,⟨Z2797,(R Z6856 u44 44),Z2797,Z2797⟩⟩,⟨⟨Z486,Z4196,Z486,Z486⟩,⟨(R Z1328 u28 28),(R Z4981 u100 100),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2179,Z6119,Z2179,Z2179⟩,⟨(R u127 Z3254 127),(R Z6998 u58 58),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z607,Z4547,Z607,Z607⟩,⟨(R u93 Z1485 93),(R (R Z5198 u84 84) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z6394 u59 59),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3498,(R Z7273 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,(R Z7532 u44 44),(R u1 Z42 1)⟩,⟨Z995,(R (R (R Z4794 u8 8) u72 72) u84 84),Z995,Z995⟩,⟨Z1783,Z5521,Z1783,Z1783⟩,⟨(R u113 Z2612 113),(R Z6753 u28 28),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z267,(R (R (R Z4020 u8 8) u72 72) u103 103),Z267,Z267⟩,⟨Z1180,(R (R (R Z4876 u8 8) u72 72) u103 103),Z1180,Z1180⟩,⟨Z2001,Z5899,Z2001,Z2001⟩,⟨(R u52 Z2853 52),Z6896,(R u52 Z2853 52),(R u52 Z2853 52)⟩⟩,⟨⟨Z512,(R (R Z4275 u84 84) u100 100),Z512,Z512⟩,⟨Z1355,Z5047,Z1355,Z1355⟩,⟨Z2219,Z6194,Z2219,Z2219⟩,⟨Z3317,(R Z7073 u80 80),Z3317,Z3317⟩⟩,⟨⟨Z694,(R Z4635 u103 103),Z694,Z694⟩,⟨(R u29 Z1507 29),Z5249,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2365 109),(R Z6466 u44 44),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3546,Z7334,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3821,(R Z7638 u28 28),(R u1 Z89 1)⟩,⟨Z1096,(R (R Z4814 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u52 Z1834 52),Z5599,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2731 u125 125),(R Z6788 u80 80),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z300,(R Z4058 u84 84),Z300,Z300⟩,⟨Z1206,Z4906,Z1206,Z1206⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5998,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2928 113),(R (R Z6944 u59 59) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z545,(R Z4340 u103 103),Z545,Z545⟩,⟨Z1391,(R Z5094 u103 103),Z1391,Z1391⟩,⟨Z2272,(R Z6266 u44 44),Z2272,Z2272⟩,⟨Z3359,(R (R Z7125 u28 28) u58 58),Z3359,Z3359⟩⟩,⟨⟨Z767,(R (R Z4738 u8 8) u72 72),Z767,Z767⟩,⟨(R u29 Z1555 29),Z5308,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2455 64),Z6535,(R u64 Z2455 64),(R u64 Z2455 64)⟩,⟨Z3593,(R (R Z7421 u59 59) u80 80),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3975 u8 8) u72 72),(R Z7738 u58 58),(R u65 Z128 65)⟩,⟨Z1132,(R (R Z4833 u8 8) u72 72),Z1132,Z1132⟩,⟨Z1942,Z5718,Z1942,Z1942⟩,⟨Z2771,(R Z6826 u58 58),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z408 1),Z4130,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1249 u84 84),(R Z4937 u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R Z2158 u44 44),Z6066,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u127 Z3038 127),Z6966,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z565,Z4443,Z565,Z565⟩,⟨Z1451,Z5142,Z1451,Z1451⟩,⟨(R u45 Z2312 45),(R Z6334 u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3454,(R (R Z7195 u44 44) u80 80),Z3454,Z3454⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4756 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1626 64),(R (R Z5377 u84 84) u100 100),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2509 113),(R Z6595 u59 59),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3651,(R Z7453 u80 80),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,(R (R Z7461 u44 44) u80 80),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4761 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1654 u128 128),(R Z5399 u84 84),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),(R Z6622 u59 59),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z150,(R (R Z3982 u8 8) u72 72),(R Z7749 u44 44),Z150⟩,⟨Z1138,(R (R Z4840 u8 8) u72 72),Z1138,Z1138⟩,⟨Z1951,(R Z5726 u103 103),Z1951,Z1951⟩,⟨Z2776,(R Z6834 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z441 65),(R Z4152 u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1254,Z4954,Z1254,Z1254⟩,⟨Z2164,Z6086,Z2164,Z2164⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6975 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4471,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u29 Z1468 29),(R Z5152 u100 100),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),Z6350,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3462,(R Z7208 u44 44),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R Z7501 u28 28),(R u65 Z30 65)⟩,⟨Z960,(R (R Z4779 u8 8) u72 72),Z960,Z960⟩,⟨Z1736,(R Z5471 u100 100),Z1736,Z1736⟩,⟨(R u113 Z2556 113),Z6721,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z218,(R (R Z4006 u8 8) u72 72),(R (R Z7825 u44 44) u59 59),Z218⟩,⟨Z1165,(R (R (R Z4861 u8 8) u72 72) u100 100),Z1165,Z1165⟩,⟨Z1983,(R Z5779 u100 100),Z1983,Z1983⟩,⟨(R u127 Z2828 127),(R Z6865 u44 44),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z498,Z4220,Z498,Z498⟩,⟨Z1336,Z5005,Z1336,Z1336⟩,⟨Z2185,Z6134,Z2185,Z2185⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7017 u44 44),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z618,(R Z4583 u100 100),Z618,Z618⟩,⟨(R u93 Z1491 93),Z5211,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2338 45),Z6418,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3527,(R (R Z7296 u28 28) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,(R Z7559 u59 59),(R u65 Z63 65)⟩,⟨(R u52 Z1005 52),(R (R Z4801 u8 8) u72 72),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5535,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2617 113),(R Z6772 u44 44),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z282,(R (R Z4032 u8 8) u72 72),Z282,Z282⟩,⟨Z1193,(R (R Z4883 u8 8) u72 72),Z1193,Z1193⟩,⟨Z2032,Z5954,Z2032,Z2032⟩,⟨Z2870,(R Z6932 u80 80),Z2870,Z2870⟩⟩,⟨⟨Z522,(R Z4298 u84 84),Z522,Z522⟩,⟨Z1360,(R Z5063 u100 100),Z1360,Z1360⟩,⟨Z2225,Z6214,Z2225,Z2225⟩,⟨Z3327,(R (R Z7080 u59 59) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z720 u80 80),Z4667,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R Z5260 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),(R Z6494 u28 28),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3568,(R Z7379 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R Z7680 u59 59),(R u1 Z100 1)⟩,⟨Z1111,(R (R Z4819 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u45 Z1885 45),(R (R Z5609 u100 100) u103 103),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2752,(R Z6799 u44 44),Z2752,Z2752⟩⟩,⟨⟨(R Z323 u8 8),(R Z4084 u100 100),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1216,(R Z4921 u84 84),Z1216,Z1216⟩,⟨(R u45 Z2084 45),(R Z6022 u59 59),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2979,Z6950,Z2979,Z2979⟩⟩,⟨⟨Z551,Z4379,Z551,Z551⟩,⟨Z1402,Z5113,Z1402,Z1402⟩,⟨(R (R Z2293 u100 100) u124 124),(R (R Z6306 u28 28) u80 80),(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,⟨Z3384,(R Z7142 u58 58),Z3384,Z3384⟩⟩,⟨⟨Z778,(R (R (R Z4743 u8 8) u72 72) u103 103),Z778,Z778⟩,⟨(R u93 Z1580 93),(R (R Z5319 u84 84) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2483 u80 80),(R Z6543 u44 44),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3615,(R (R Z7435 u28 28) u80 80),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7466 u59 59) u80 80),(R u1 Z18 1)⟩,⟨Z907,(R (R Z4766 u8 8) u72 72),Z907,Z907⟩,⟨(R (R Z1658 u80 80) u128 128),Z5419,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2519 113),Z6674,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z163 u8 8),(R (R (R Z3988 u8 8) u72 72) u84 84),(R Z7769 u44 44),(R Z163 u8 8)⟩,⟨Z1143,(R (R Z4845 u8 8) u72 72),Z1143,Z1143⟩,⟨Z1960,Z5736,Z1960,Z1960⟩,⟨Z2781,(R Z6841 u44 44),Z2781,Z2781⟩⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,⟨(R u93 Z1281 93),Z4966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6102,Z2171,Z2171⟩,⟨(R Z3183 u58 58),(R Z6983 u28 28),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨Z594,Z4520,Z594,Z594⟩,⟨(R u29 Z1473 29),(R Z5168 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2324 109),Z6362,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3467,(R Z7243 u28 28),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3724,(R Z7513 u28 28),Z35⟩,⟨(R Z984 u84 84),(R (R (R Z4785 u8 8) u72 72) u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1760 u100 100),Z5504,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2575,(R Z6728 u58 58),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4011 u8 8) u72 72) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R (R (R Z4866 u8 8) u72 72) u100 100),Z1171,Z1171⟩,⟨Z1990,Z5803,Z1990,Z1990⟩,⟨(R u52 Z2841 52),(R (R Z6881 u58 58) u59 59),(R u52 Z2841 52),(R u52 Z2841 52)⟩⟩,⟨⟨Z504,Z4235,Z504,Z504⟩,⟨Z1344,(R Z5014 u100 100),Z1344,Z1344⟩,⟨(R (R Z2210 u44 44) u59 59),Z6154,(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨(R u64 Z3278 64),(R Z7053 u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4607,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5227 u103 103),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2358 109),(R Z6438 u58 58),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3533,(R Z7302 u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R (R Z7581 u28 28) u44 44),(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R (R Z4805 u8 8) u72 72) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u52 Z1821 52),(R Z5544 u100 100),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2651 52),(R Z6780 u80 80),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z293,(R (R Z4042 u8 8) u72 72),Z293,Z293⟩,⟨Z1198,(R (R Z4889 u8 8) u72 72),Z1198,Z1198⟩,⟨Z2038,(R Z5970 u80 80),Z2038,Z2038⟩,⟨(R (R Z2888 u116 116) u128 128),(R Z6936 u80 80),(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨Z533,Z4314,Z533,Z533⟩,⟨(R (R Z1382 u28 28) u59 59),(R Z5073 u84 84),(R (R Z1382 u28 28) u59 59),(R (R Z1382 u28 28) u59 59)⟩,⟨Z2235,Z6238,Z2235,Z2235⟩,⟨Z3337,(R Z7088 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z729,Z4715,Z729,Z729⟩,⟨(R u93 Z1532 93),(R Z5273 u100 100),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6503 u28 28),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3574,(R Z7398 u80 80),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3875,(R Z7697 u28 28),(R u65 Z115 65)⟩,⟨Z1119,(R (R Z4824 u8 8) u72 72),Z1119,Z1119⟩,⟨(R Z1920 u103 103),(R Z5628 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2760,(R Z6807 u28 28),Z2760,Z2760⟩⟩,⟨⟨(R Z347 u72 72),Z4099,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1226 u8 8),(R Z4927 u100 100),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u109 Z2121 109),(R Z6042 u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z6956 u58 58),Z2992,Z2992⟩⟩,⟨⟨Z557,(R Z4392 u103 103),Z557,Z557⟩,⟨Z1408,Z5127,Z1408,Z1408⟩,⟨(R u45 Z2300 45),(R Z6311 u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3427,(R (R Z7155 u44 44) u58 58),Z3427,Z3427⟩⟩,⟨⟨Z784,(R (R Z4747 u8 8) u72 72),Z784,Z784⟩,⟨(R u93 Z1590 93),(R Z5359 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6562 u59 59),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3639,(R (R (R Z7441 u28 28) u58 58) u80 80),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R (R Z7481 u59 59) u80 80),(R u65 Z22 65)⟩,⟨(R Z931 u84 84),(R (R Z4771 u8 8) u72 72),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5432,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u52 (R u49 Z2525 49) 52),(R Z6683 u59 59),(R u52 (R u49 Z2525 49) 52),(R u52 (R u49 Z2525 49) 52)⟩⟩,⟨⟨(R Z167 u8 8),(R (R Z3994 u8 8) u72 72),(R Z7777 u44 44),(R Z167 u8 8)⟩,⟨Z1147,(R (R (R Z4851 u8 8) u72 72) u103 103),Z1147,Z1147⟩,⟨Z1966,Z5745,Z1966,Z1966⟩,⟨Z2785,(R Z6849 u44 44),Z2785,Z2785⟩⟩,⟨⟨Z475,Z4183,Z475,Z475⟩,⟨(R u93 Z1293 93),Z4973,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2176,Z6114,Z2176,Z2176⟩,⟨(R (R Z3207 u125 125) u128 128),Z6992,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨Z601,Z4535,Z601,Z601⟩,⟨(R u29 Z1479 29),Z5188,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2330 45),Z6382,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3491,Z7260,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7519 u28 28) u58 58),(R u1 Z39 1)⟩,⟨Z990,(R (R (R (R Z4791 u8 8) u72 72) u84 84) u103 103),Z990,Z990⟩,⟨Z1765,(R Z5513 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2587 49),Z6736,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z255,(R (R Z4015 u8 8) u72 72),Z255,Z255⟩,⟨Z1177,(R (R Z4871 u8 8) u72 72),Z1177,Z1177⟩,⟨Z1998,Z5858,Z1998,Z1998⟩,⟨(R u52 Z2847 52),Z6891,(R u52 Z2847 52),(R u52 Z2847 52)⟩⟩,⟨⟨Z509,(R Z4262 u84 84),Z509,Z509⟩,⟨Z1349,(R Z5021 u103 103),Z1349,Z1349⟩,⟨(R (R Z2214 u44 44) u59 59),(R Z6174 u80 80),(R (R Z2214 u44 44) u59 59),(R (R Z2214 u44 44) u59 59)⟩,⟨(R u64 (R u60 Z3282 60) 64),(R Z7069 u80 80),(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z682,(R Z4623 u103 103),Z682,Z682⟩,⟨(R u29 Z1503 29),Z5243,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2362 109),Z6454,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3540,Z7312,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R Z7625 u59 59),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R (R Z4809 u8 8) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u52 Z1828 52),Z5557,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u113 Z2714 113),(R Z6784 u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z297 u72 72),Z4055,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1202,(R (R Z4896 u8 8) u72 72),Z1202,Z1202⟩,⟨(R Z2056 u8 8),(R Z5986 u28 28),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2893,(R Z6941 u80 80),Z2893,Z2893⟩⟩,⟨⟨Z539,Z4336,Z539,Z539⟩,⟨Z1388,(R (R Z5080 u84 84) u103 103),Z1388,Z1388⟩,⟨Z2239,Z6254,Z2239,Z2239⟩,⟨Z3352,(R Z7111 u44 44),Z3352,Z3352⟩⟩,⟨⟨Z747,(R (R (R Z4735 u8 8) u72 72) u84 84),Z747,Z747⟩,⟨(R u93 Z1536 93),(R Z5288 u103 103),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u127 (R u109 Z2424 109) 127),(R (R Z6526 u28 28) u59 59),(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3579,(R (R Z7409 u59 59) u80 80),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3879,Z7733,(R u65 Z125 65)⟩,⟨Z1125,(R (R (R Z4830 u8 8) u72 72) u103 103),Z1125,Z1125⟩,⟨Z1936,(R Z5655 u103 103),Z1936,Z1936⟩,⟨Z2768,Z6819,Z2768,Z2768⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4124,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1236,Z4931,Z1236,Z1236⟩,⟨Z2145,Z6055,Z2145,Z2145⟩,⟨(R Z2996 u124 124),Z6962,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z561,Z4427,Z561,Z561⟩,⟨Z1440,Z5139,Z1440,Z1440⟩,⟨(R u45 Z2306 45),(R Z6318 u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3439,(R Z7181 u44 44),Z3439,Z3439⟩⟩,⟨⟨Z793,(R (R Z4753 u8 8) u72 72),Z793,Z793⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2506 113),Z6586,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3645,(R (R Z7446 u44 44) u80 80),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,(R Z7490 u28 28),(R u65 Z26 65)⟩,⟨Z936,(R (R Z4775 u8 8) u72 72),Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5455,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2532 49),Z6713,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4000 u8 8) u72 72),(R Z7798 u44 44),(R (R Z191 u84 84) u100 100)⟩,⟨Z1154,(R (R Z4855 u8 8) u72 72),Z1154,Z1154⟩,⟨Z1973,(R Z5770 u100 100),Z1973,Z1973⟩,⟨Z2810,Z6858,Z2810,Z2810⟩⟩,⟨⟨Z491,Z4199,Z491,Z491⟩,⟨(R (R Z1329 u28 28) u58 58),Z4991,(R (R Z1329 u28 28) u58 58),(R (R Z1329 u28 28) u58 58)⟩,⟨Z2180,Z6122,Z2180,Z2180⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7002 u44 44),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z611,(R (R Z4558 u100 100) u103 103),Z611,Z611⟩,⟨(R u93 Z1486 93),(R Z5199 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6402,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3500,(R (R Z7275 u44 44) u58 58),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7539 u44 44),(R u1 Z43 1)⟩,⟨(R u52 Z996 52),(R (R (R Z4795 u8 8) u72 72) u84 84),(R u52 Z996 52),(R u52 Z996 52)⟩,⟨Z1788,Z5523,Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R Z6757 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4023 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1181,(R (R (R Z4877 u8 8) u72 72) u103 103),Z1181,Z1181⟩,⟨Z2002,Z5907,Z2002,Z2002⟩,⟨(R u64 (R u52 Z2857 52) 64),(R Z6898 u58 58),(R u64 (R u52 Z2857 52) 64),(R u64 (R u52 Z2857 52) 64)⟩⟩,⟨⟨Z513,(R Z4280 u84 84),Z513,Z513⟩,⟨Z1356,Z5052,Z1356,Z1356⟩,⟨Z2220,Z6195,Z2220,Z2220⟩,⟨Z3318,(R Z7074 u80 80),Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4643 u103 103),Z695,Z695⟩,⟨(R u29 Z1508 29),Z5254,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,Z6474,Z2382,Z2382⟩,⟨Z3547,(R Z7355 u44 44),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,Z7643,(R u1 Z90 1)⟩,⟨Z1101,(R (R Z4815 u8 8) u72 72),Z1101,Z1101⟩,⟨(R u52 Z1837 52),(R Z5600 u103 103),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2734,(R (R Z6791 u59 59) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z315,(R Z4059 u84 84),Z315,Z315⟩,⟨Z1208,Z4910,Z1208,Z1208⟩,⟨(R (R Z2080 u72 72) u103 103),(R Z6002 u44 44),(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R u113 Z2933 113),Z6946,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z546,Z4347,Z546,Z546⟩,⟨Z1394,Z5103,Z1394,Z1394⟩,⟨Z2275,Z6274,Z2275,Z2275⟩,⟨Z3366,Z7128,Z3366,Z3366⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4739 u8 8) u72 72),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1556 29),(R Z5313 u84 84),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u44 44),Z6537,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3594,(R (R Z7427 u44 44) u80 80),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3976 u8 8) u72 72),(R Z7739 u59 59),(R u65 Z129 65)⟩,⟨Z1133,(R (R Z4834 u8 8) u72 72),Z1133,Z1133⟩,⟨Z1943,Z5719,Z1943,Z1943⟩,⟨Z2772,(R Z6829 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z4147,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1250 u72 72) u84 84),(R Z4938 u84 84),(R (R Z1250 u72 72) u84 84),(R (R Z1250 u72 72) u84 84)⟩,⟨(R (R Z2159 u44 44) u58 58),Z6070,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u127 Z3042 127),Z6967,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z566,Z4447,Z566,Z566⟩,⟨(R Z1462 u124 124),Z5144,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2313 109),(R (R Z6338 u58 58) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3455,(R Z7197 u80 80),Z3455,Z3455⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4757 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1627 u28 28),(R (R Z5380 u84 84) u100 100),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2510 113),(R Z6602 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3654,(R (R Z7454 u44 44) u80 80),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7463 u80 80),(R u1 Z5 1)⟩,⟨Z894,(R (R Z4762 u8 8) u72 72),Z894,Z894⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5408 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6634 u44 44),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z156,(R (R Z3983 u8 8) u72 72),(R (R Z7751 u44 44) u58 58),Z156⟩,⟨Z1139,(R (R (R Z4841 u8 8) u72 72) u103 103),Z1139,Z1139⟩,⟨Z1953,(R Z5728 u103 103),Z1953,Z1953⟩,⟨Z2777,(R (R Z6836 u28 28) u58 58),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z446 65),Z4155,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1255 29),Z4955,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2165,(R Z6090 u58 58),Z2165,Z2165⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6977,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4487,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u29 Z1469 29),(R Z5155 u100 100),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),Z6351,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3463,(R Z7212 u58 58),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,Z7504,(R u65 Z31 65)⟩,⟨Z962,(R (R Z4780 u8 8) u72 72),Z962,Z962⟩,⟨Z1737,(R Z5473 u103 103),Z1737,Z1737⟩,⟨(R u113 Z2557 113),Z6722,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4007 u8 8) u72 72),(R (R (R Z7830 u44 44) u58 58) u59 59),(R u65 Z221 65)⟩,⟨Z1167,(R (R (R Z4862 u8 8) u72 72) u100 100),Z1167,Z1167⟩,⟨Z1984,(R Z5781 u100 100),Z1984,Z1984⟩,⟨(R u127 Z2831 127),(R (R Z6867 u44 44) u59 59),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z501,(R Z4223 u103 103),Z501,Z501⟩,⟨Z1337,Z5006,Z1337,Z1337⟩,⟨Z2187,Z6138,Z2187,Z2187⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7019 u44 44) u58 58),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4591 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),Z5213,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2339 45),(R Z6422 u44 44),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3528,(R Z7297 u80 80),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,(R Z7567 u28 28),(R u65 Z64 65)⟩,⟨(R u52 Z1008 52),(R (R Z4802 u8 8) u72 72),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R Z1815 u100 100),Z5536,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u60 (R u52 Z2645 52) 60),Z6774,(R u60 (R u52 Z2645 52) 60),(R u60 (R u52 Z2645 52) 60)⟩⟩,⟨⟨Z290,(R (R Z4034 u8 8) u72 72),Z290,Z290⟩,⟨Z1195,(R (R Z4884 u8 8) u72 72),Z1195,Z1195⟩,⟨Z2033,Z5958,Z2033,Z2033⟩,⟨Z2876,(R Z6933 u80 80),Z2876,Z2876⟩⟩,⟨⟨Z525,(R Z4300 u84 84),Z525,Z525⟩,⟨Z1374,(R Z5065 u103 103),Z1374,Z1374⟩,⟨Z2229,Z6218,Z2229,Z2229⟩,⟨Z3328,Z7082,Z3328,Z3328⟩⟩,⟨⟨(R Z721 u80 80),Z4679,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),Z5262,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2395 45),(R Z6498 u28 28),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3569,(R (R Z7380 u44 44) u58 58),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R Z7688 u28 28),(R u1 Z101 1)⟩,⟨Z1114,(R (R Z4820 u8 8) u72 72),Z1114,Z1114⟩,⟨(R u45 Z1886 45),(R Z5610 u100 100),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2754,(R Z6803 u58 58),Z2754,Z2754⟩⟩,⟨⟨(R Z325 u8 8),Z4088,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1219,Z4922,Z1219,Z1219⟩,⟨(R u109 Z2110 109),Z6030,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2989,Z6951,Z2989,Z2989⟩⟩,⟨⟨Z554,Z4385,Z554,Z554⟩,⟨Z1404,Z5116,Z1404,Z1404⟩,⟨(R (R Z2294 u100 100) u124 124),(R (R Z6307 u28 28) u80 80),(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,⟨Z3385,Z7147,Z3385,Z3385⟩⟩,⟨⟨Z780,(R (R Z4744 u8 8) u72 72),Z780,Z780⟩,⟨(R u93 Z1581 93),(R Z5325 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6550,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3620,(R (R Z7436 u28 28) u80 80),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R (R Z7469 u44 44) u80 80),(R u65 Z19 65)⟩,⟨Z926,(R (R (R Z4768 u8 8) u72 72) u84 84),Z926,Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R Z6678 u58 58),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z164 u8 8),(R (R Z3990 u8 8) u72 72),Z7771,(R Z164 u8 8)⟩,⟨Z1144,(R (R Z4847 u8 8) u72 72),Z1144,Z1144⟩,⟨Z1961,Z5739,Z1961,Z1961⟩,⟨Z2782,Z6843,Z2782,Z2782⟩⟩,⟨⟨Z465,Z4167,Z465,Z465⟩,⟨(R u93 Z1286 93),Z4967,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2173,Z6106,Z2173,Z2173⟩,⟨Z3202,(R (R Z6985 u28 28) u44 44),Z3202,Z3202⟩⟩,⟨⟨Z595,(R Z4523 u103 103),Z595,Z595⟩,⟨(R u29 Z1474 29),(R Z5170 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2326 109),Z6366,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3471,(R (R Z7245 u28 28) u58 58),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R Z7514 u28 28),(R u1 Z36 1)⟩,⟨(R Z985 u84 84),(R (R (R Z4788 u8 8) u72 72) u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1761 u100 100),Z5510,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 (R u49 Z2576 49) 52),(R Z6729 u59 59),(R u52 (R u49 Z2576 49) 52),(R u52 (R u49 Z2576 49) 52)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4012 u8 8) u72 72) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1172,(R (R (R Z4868 u8 8) u72 72) u103 103),Z1172,Z1172⟩,⟨Z1994,Z5812,Z1994,Z1994⟩,⟨Z2844,(R Z6886 u80 80),Z2844,Z2844⟩⟩,⟨⟨Z506,Z4239,Z506,Z506⟩,⟨Z1345,(R Z5016 u100 100),Z1345,Z1345⟩,⟨(R Z2211 u44 44),(R Z6158 u58 58),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3279 64),Z7055,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4608,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,Z5233,Z1500,Z1500⟩,⟨(R u109 Z2359 109),(R Z6442 u59 59),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3534,(R Z7303 u80 80),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3794,(R Z7613 u44 44),(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R (R Z4806 u8 8) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1822,(R Z5549 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2682 49),(R Z6781 u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4043 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1199,(R (R Z4890 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2044,Z5974,Z2044,Z2044⟩,⟨(R Z2889 u116 116),(R Z6937 u80 80),(R Z2889 u116 116),(R Z2889 u116 116)⟩⟩,⟨⟨Z534,Z4315,Z534,Z534⟩,⟨(R (R Z1383 u28 28) u59 59),(R Z5074 u84 84),(R (R Z1383 u28 28) u59 59),(R (R Z1383 u28 28) u59 59)⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨Z3339,Z7095,Z3339,Z3339⟩⟩,⟨⟨Z741,Z4716,Z741,Z741⟩,⟨(R u93 Z1533 93),(R Z5275 u100 100),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R (R Z6506 u28 28) u44 44),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3575,(R Z7399 u80 80),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3876,(R (R Z7698 u28 28) u44 44),(R u65 Z116 65)⟩,⟨Z1121,(R (R Z4827 u8 8) u72 72),Z1121,Z1121⟩,⟨Z1924,(R Z5630 u103 103),Z1924,Z1924⟩,⟨Z2762,(R Z6811 u44 44),Z2762,Z2762⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4107,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1227 u8 8),Z4928,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2993 u124 124),Z6959,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z558,Z4407,Z558,Z558⟩,⟨Z1409,(R Z5128 u100 100),Z1409,Z1409⟩,⟨(R u45 Z2302 45),(R Z6313 u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3432,(R Z7164 u58 58),Z3432,Z3432⟩⟩,⟨⟨Z787,(R (R Z4749 u8 8) u72 72),Z787,Z787⟩,⟨(R u93 Z1591 93),(R Z5369 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2490 49),Z6570,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3641,(R (R (R Z7442 u28 28) u59 59) u80 80),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,(R (R Z7484 u59 59) u80 80),(R u65 Z23 65)⟩,⟨(R Z932 u84 84),(R (R Z4772 u8 8) u72 72),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5435 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u52 (R u49 Z2526 49) 52),(R Z6690 u58 58),(R u52 (R u49 Z2526 49) 52),(R u52 (R u49 Z2526 49) 52)⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z3995 u8 8) u72 72),(R (R Z7779 u44 44) u58 58),(R (R Z188 u72 72) u84 84)⟩,⟨Z1148,(R (R Z4852 u8 8) u72 72),Z1148,Z1148⟩,⟨Z1969,Z5748,Z1969,Z1969⟩,⟨Z2786,Z6851,Z2786,Z2786⟩⟩,⟨⟨Z476,(R Z4190 u84 84),Z476,Z476⟩,⟨Z1304,Z4975,Z1304,Z1304⟩,⟨Z2177,Z6115,Z2177,Z2177⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z6994 u44 44),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨Z605,Z4539,Z605,Z605⟩,⟨(R u29 Z1483 29),(R Z5193 u84 84),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6386,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3495,(R Z7263 u59 59),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,Z7523,(R u1 Z40 1)⟩,⟨Z992,(R (R (R Z4792 u8 8) u72 72) u84 84),Z992,Z992⟩,⟨Z1770,Z5517,Z1770,Z1770⟩,⟨(R u49 Z2588 49),(R Z6741 u44 44),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z256,(R (R Z4016 u8 8) u72 72),Z256,Z256⟩,⟨Z1178,(R (R Z4872 u8 8) u72 72),Z1178,Z1178⟩,⟨Z1999,Z5864,Z1999,Z1999⟩,⟨Z2850,Z6892,Z2850,Z2850⟩⟩,⟨⟨Z510,(R Z4265 u84 84),Z510,Z510⟩,⟨Z1353,Z5025,Z1353,Z1353⟩,⟨Z2217,Z6178,Z2217,Z2217⟩,⟨(R u64 (R u60 Z3283 60) 64),(R Z7070 u80 80),(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z692,(R Z4627 u103 103),Z692,Z692⟩,⟨(R u29 Z1505 29),Z5245,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2363 109),Z6458,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3542,(R Z7317 u58 58),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z87,Z3813,(R Z7634 u28 28),Z87⟩,⟨Z1091,(R (R Z4811 u8 8) u72 72),Z1091,Z1091⟩,⟨(R u52 Z1830 52),Z5568,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u113 Z2719 113),(R Z6785 u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z298,Z4056,Z298,Z298⟩,⟨Z1203,(R (R Z4899 u8 8) u72 72),Z1203,Z1203⟩,⟨Z2070,Z5990,Z2070,Z2070⟩,⟨(R u113 Z2921 113),(R Z6942 u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z543,(R Z4338 u103 103),Z543,Z543⟩,⟨Z1389,(R Z5092 u100 100),Z1389,Z1389⟩,⟨Z2240,Z6258,Z2240,Z2240⟩,⟨Z3353,(R Z7115 u58 58),Z3353,Z3353⟩⟩,⟨⟨Z748,(R (R Z4736 u8 8) u72 72),Z748,Z748⟩,⟨Z1553,Z5294,Z1553,Z1553⟩,⟨Z2435,Z6533,Z2435,Z2435⟩,⟨Z3589,(R Z7411 u80 80),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3881,(R Z7734 u44 44),(R u65 Z126 65)⟩,⟨Z1128,(R (R Z4831 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1937,(R Z5683 u103 103),Z1937,Z1937⟩,⟨Z2769,Z6820,Z2769,Z2769⟩⟩,⟨⟨(R Z352 u103 103),(R Z4126 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1242,Z4933,Z1242,Z1242⟩,⟨Z2154,(R Z6058 u28 28),Z2154,Z2154⟩,⟨(R Z2998 u124 124),Z6963,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z562,Z4435,Z562,Z562⟩,⟨Z1442,(R Z5140 u103 103),Z1442,Z1442⟩,⟨(R u45 Z2307 45),(R (R Z6322 u44 44) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3451,Z7183,Z3451,Z3451⟩⟩,⟨⟨Z796,(R (R Z4754 u8 8) u72 72),Z796,Z796⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z5375 u84 84) u100 100),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u113 Z2507 113),(R Z6590 u58 58),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3647,(R Z7448 u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,Z7493,(R u65 Z27 65)⟩,⟨Z941,(R (R (R Z4776 u8 8) u72 72) u103 103),Z941,Z941⟩,⟨Z1712,(R Z5464 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2553 113),(R Z6716 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u84 84) u100 100),(R (R Z4002 u8 8) u72 72),(R Z7809 u58 58),(R (R (R Z192 u72 72) u84 84) u100 100)⟩,⟨Z1155,(R (R Z4857 u8 8) u72 72),Z1155,Z1155⟩,⟨Z1974,(R Z5772 u100 100),Z1974,Z1974⟩,⟨(R u127 Z2815 127),(R Z6860 u58 58),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z492,Z4211,Z492,Z492⟩,⟨(R (R Z1330 u28 28) u58 58),(R Z5002 u100 100),(R (R Z1330 u28 28) u58 58),(R (R Z1330 u28 28) u58 58)⟩,⟨Z2182,(R Z6126 u28 28),Z2182,Z2182⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7004,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4559 u100 100) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R Z6406 u28 28),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3501,(R Z7284 u58 58),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z7542,(R u1 Z44 1)⟩,⟨(R u52 Z999 52),(R (R (R Z4797 u8 8) u72 72) u84 84),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1789,Z5525,Z1789,Z1789⟩,⟨(R u113 Z2614 113),Z6759,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4027 u8 8) u72 72),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1184,(R (R (R Z4878 u8 8) u72 72) u103 103),Z1184,Z1184⟩,⟨Z2003,Z5935,Z2003,Z2003⟩,⟨(R u64 (R u52 Z2858 52) 64),Z6904,(R u64 (R u52 Z2858 52) 64),(R u64 (R u52 Z2858 52) 64)⟩⟩,⟨⟨Z515,(R Z4286 u84 84),Z515,Z515⟩,⟨Z1357,(R Z5057 u84 84),Z1357,Z1357⟩,⟨Z2222,Z6198,Z2222,Z2222⟩,⟨Z3319,(R (R Z7075 u44 44) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z696,Z4651,Z696,Z696⟩,⟨(R u29 Z1509 29),Z5256,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),Z6478,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3563,(R Z7363 u44 44),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R Z7645 u44 44),(R u1 Z91 1)⟩,⟨Z1106,(R (R (R Z4816 u8 8) u72 72) u100 100),Z1106,Z1106⟩,⟨(R Z1840 u44 44),Z5602,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2748,Z6794,Z2748,Z2748⟩⟩,⟨⟨Z316,Z4079,Z316,Z316⟩,⟨Z1210,(R Z4911 u100 100),Z1210,Z1210⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6010,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2934 113),Z6947,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z547,Z4355,Z547,Z547⟩,⟨Z1395,Z5104,Z1395,Z1395⟩,⟨Z2281,(R Z6294 u80 80),Z2281,Z2281⟩,⟨Z3373,(R Z7130 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4740 u8 8) u72 72),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),(R Z5316 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2466,Z6538,Z2466,Z2466⟩,⟨Z3595,(R Z7430 u80 80),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3978 u8 8) u72 72),(R Z7741 u44 44),(R u65 Z130 65)⟩,⟨Z1134,(R (R Z4836 u8 8) u72 72),Z1134,Z1134⟩,⟨Z1945,Z5721,Z1945,Z1945⟩,⟨Z2773,(R Z6830 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z415 1),Z4148,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1251 u72 72),(R (R Z4942 u84 84) u100 100),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6074 u44 44),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u127 Z3043 127),(R Z6971 u28 28),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z567,Z4450,Z567,Z567⟩,⟨(R (R Z1463 u84 84) u124 124),Z5146,(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨(R u109 Z2314 109),(R (R Z6341 u59 59) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3456,(R (R Z7199 u58 58) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4758 u8 8) u72 72) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1637,(R Z5386 u84 84),Z1637,Z1637⟩,⟨(R u113 Z2511 113),Z6610,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3671,(R Z7456 u80 80),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3679,(R Z7464 u80 80),(R u1 Z8 1)⟩,⟨Z905,(R (R Z4763 u8 8) u72 72),Z905,Z905⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5413 u84 84),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R Z6638 u44 44),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z161,(R (R Z3984 u8 8) u72 72),(R (R Z7752 u44 44) u59 59),Z161⟩,⟨Z1140,(R (R Z4843 u8 8) u72 72),Z1140,Z1140⟩,⟨Z1954,(R Z5730 u103 103),Z1954,Z1954⟩,⟨Z2778,Z6839,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1260 29),Z4957,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2166,(R Z6091 u58 58),Z2166,Z2166⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6979 u58 58),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4499,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u29 Z1470 29),Z5158,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),Z6354,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R Z7235 u58 58),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3721,(R Z7505 u44 44),(R u65 Z32 65)⟩,⟨Z979,(R (R Z4782 u8 8) u72 72),Z979,Z979⟩,⟨Z1755,Z5490,Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z6724 u44 44),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4008 u8 8) u72 72),(R Z7844 u59 59),(R u65 Z226 65)⟩,⟨Z1169,(R (R (R Z4863 u8 8) u72 72) u100 100),Z1169,Z1169⟩,⟨Z1987,(R Z5784 u100 100),Z1987,Z1987⟩,⟨(R Z2836 u103 103),(R Z6875 u58 58),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z502,Z4227,Z502,Z502⟩,⟨Z1342,Z5008,Z1342,Z1342⟩,⟨Z2189,(R Z6142 u44 44),Z2189,Z2189⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7028 u58 58),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4595,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),Z5222,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2356 109),Z6430,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3530,(R Z7299 u80 80),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R Z7571 u44 44),(R u65 Z65 65)⟩,⟨Z1042,(R (R (R Z4803 u8 8) u72 72) u100 100),Z1042,Z1042⟩,⟨(R Z1817 u103 103),Z5538,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u60 (R u52 Z2646 52) 60),(R Z6777 u59 59),(R u60 (R u52 Z2646 52) 60),(R u60 (R u52 Z2646 52) 60)⟩⟩,⟨⟨Z291,(R (R Z4035 u8 8) u72 72),Z291,Z291⟩,⟨Z1196,(R (R Z4885 u8 8) u72 72),Z1196,Z1196⟩,⟨Z2035,Z5962,Z2035,Z2035⟩,⟨Z2882,(R Z6934 u80 80),Z2882,Z2882⟩⟩,⟨⟨Z528,(R Z4306 u84 84),Z528,Z528⟩,⟨Z1377,Z5069,Z1377,Z1377⟩,⟨Z2231,(R Z6234 u80 80),Z2231,Z2231⟩,⟨Z3333,(R Z7084 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z722,Z4687,Z722,Z722⟩,⟨(R u93 Z1530 93),Z5264,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2397 45),(R Z6501 u28 28),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3570,(R (R Z7381 u44 44) u59 59),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3873,(R Z7689 u28 28),(R u1 Z102 1)⟩,⟨Z1116,(R (R Z4821 u8 8) u72 72),Z1116,Z1116⟩,⟨(R u109 Z1905 109),Z5618,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R Z6804 u59 59),Z2757,Z2757⟩⟩,⟨⟨Z340,(R Z4091 u103 103),Z340,Z340⟩,⟨(R Z1222 u8 8),Z4923,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2115 109),Z6034,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2990,Z6954,Z2990,Z2990⟩⟩,⟨⟨Z555,Z4387,Z555,Z555⟩,⟨Z1406,(R Z5117 u100 100),Z1406,Z1406⟩,⟨(R u45 Z2297 45),(R Z6309 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3422,(R Z7153 u44 44),Z3422,Z3422⟩⟩,⟨⟨Z781,(R (R Z4745 u8 8) u72 72),Z781,Z781⟩,⟨(R u93 Z1582 93),(R (R Z5330 u84 84) u100 100),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6554,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3633,(R (R (R Z7437 u28 28) u44 44) u80 80),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R (R (R Z7471 u44 44) u58 58) u80 80),(R u65 Z20 65)⟩,⟨Z928,(R (R Z4769 u8 8) u72 72),Z928,Z928⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5423 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R Z6681 u59 59),Z2522,Z2522⟩⟩,⟨⟨Z165,(R (R Z3991 u8 8) u72 72),(R Z7773 u58 58),Z165⟩,⟨Z1145,(R (R (R Z4849 u8 8) u72 72) u100 100),Z1145,Z1145⟩,⟨Z1962,Z5741,Z1962,Z1962⟩,⟨Z2783,(R Z6846 u59 59),Z2783,Z2783⟩⟩,⟨⟨Z471,Z4171,Z471,Z471⟩,⟨(R u93 Z1287 93),Z4968,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2174,(R Z6110 u80 80),Z2174,Z2174⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z6987 u28 28),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z4527,Z599,Z599⟩,⟨(R u29 Z1476 29),Z5174,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6370,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3488,(R Z7250 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R (R Z7515 u28 28) u44 44),(R u1 Z37 1)⟩,⟨(R Z986 u84 84),(R (R (R (R Z4789 u8 8) u72 72) u84 84) u100 100),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1762 u100 100),(R Z5511 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 (R u49 Z2578 49) 52),(R Z6733 u80 80),(R u52 (R u49 Z2578 49) 52),(R u52 (R u49 Z2578 49) 52)⟩⟩,⟨⟨Z244,(R (R Z4013 u8 8) u72 72),Z244,Z244⟩,⟨Z1173,(R (R Z4869 u8 8) u72 72),Z1173,Z1173⟩,⟨Z1995,(R Z5824 u103 103),Z1995,Z1995⟩,⟨(R u64 (R u52 Z2845 52) 64),Z6887,(R u64 (R u52 Z2845 52) 64),(R u64 (R u52 Z2845 52) 64)⟩⟩,⟨⟨Z507,Z4247,Z507,Z507⟩,⟨Z1347,(R Z5017 u100 100),Z1347,Z1347⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z6162 u59 59),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨(R u64 Z3280 64),(R Z7061 u44 44),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4615,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5236,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),(R Z6450 u28 28),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3536,(R (R Z7304 u58 58) u80 80),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3795,(R Z7614 u44 44),(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R Z4807 u8 8) u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u52 Z1824 52),Z5552,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u113 Z2708 113),(R (R Z6782 u28 28) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4044 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1200,(R (R Z4892 u8 8) u72 72),Z1200,Z1200⟩,⟨Z2047,Z5978,Z2047,Z2047⟩,⟨(R (R Z2891 u116 116) u128 128),(R Z6938 u80 80),(R (R Z2891 u116 116) u128 128),(R (R Z2891 u116 116) u128 128)⟩⟩,⟨⟨Z536,Z4316,Z536,Z536⟩,⟨(R (R Z1384 u28 28) u59 59),(R (R Z5078 u84 84) u100 100),(R (R Z1384 u28 28) u59 59),(R (R Z1384 u28 28) u59 59)⟩,⟨Z2237,Z6246,Z2237,Z2237⟩,⟨Z3341,(R Z7096 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z745,(R (R Z4733 u8 8) u72 72),Z745,Z745⟩,⟨(R u93 Z1534 93),Z5281,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z6514 u28 28),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3577,(R (R Z7400 u28 28) u80 80),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3877,(R (R Z7702 u28 28) u58 58),(R u65 Z117 65)⟩,⟨Z1122,(R (R (R Z4828 u8 8) u72 72) u100 100),Z1122,Z1122⟩,⟨Z1930,Z5648,Z1930,Z1930⟩,⟨Z2763,(R Z6815 u58 58),Z2763,Z2763⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4115,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1229,(R Z4929 u103 103),Z1229,Z1229⟩,⟨Z2133,Z6050,Z2133,Z2133⟩,⟨(R Z2994 u124 124),(R Z6960 u28 28),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z559,Z4415,Z559,Z559⟩,⟨Z1410,Z5136,Z1410,Z1410⟩,⟨(R u45 Z2303 45),(R Z6314 u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3433,(R Z7165 u59 59),Z3433,Z3433⟩⟩,⟨⟨Z789,(R (R Z4751 u8 8) u72 72),Z789,Z789⟩,⟨(R u127 (R u93 Z1592 93) 127),(R Z5371 u84 84),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u49 Z2491 49),(R Z6574 u44 44),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3642,(R Z7444 u80 80),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R (R (R Z7486 u58 58) u59 59) u80 80),(R u65 Z24 65)⟩,⟨(R Z933 u84 84),(R (R Z4773 u8 8) u72 72),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5439,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2528 49),(R Z6694 u59 59),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z3996 u8 8) u72 72),(R (R Z7780 u44 44) u59 59),(R (R Z189 u72 72) u100 100)⟩,⟨Z1149,(R (R Z4853 u8 8) u72 72),Z1149,Z1149⟩,⟨Z1971,(R Z5754 u100 100),Z1971,Z1971⟩,⟨Z2787,(R Z6854 u59 59),Z2787,Z2787⟩⟩,⟨⟨Z478,Z4194,Z478,Z478⟩,⟨Z1307,Z4977,Z1307,Z1307⟩,⟨Z2178,Z6118,Z2178,Z2178⟩,⟨(R Z3209 u125 125),Z6996,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z606,Z4540,Z606,Z606⟩,⟨(R u93 Z1484 93),(R Z5197 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z6390 u58 58),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3496,Z7267,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z7531,(R u1 Z41 1)⟩,⟨(R u52 Z993 52),(R (R (R Z4793 u8 8) u72 72) u84 84),(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1782,Z5519,Z1782,Z1782⟩,⟨(R u49 Z2591 49),(R Z6745 u58 58),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z264,(R (R (R Z4019 u8 8) u72 72) u103 103),Z264,Z264⟩,⟨Z1179,(R (R Z4874 u8 8) u72 72),Z1179,Z1179⟩,⟨Z2000,Z5879,Z2000,Z2000⟩,⟨(R u64 (R u52 Z2851 52) 64),(R Z6894 u44 44),(R u64 (R u52 Z2851 52) 64),(R u64 (R u52 Z2851 52) 64)⟩⟩,⟨⟨Z511,(R Z4266 u84 84),Z511,Z511⟩,⟨Z1354,(R Z5032 u103 103),Z1354,Z1354⟩,⟨Z2218,Z6186,Z2218,Z2218⟩,⟨(R u64 Z3284 64),(R Z7072 u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z693,(R Z4631 u103 103),Z693,Z693⟩,⟨(R u29 Z1506 29),Z5247,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6462,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3545,(R Z7325 u44 44),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R (R Z7636 u28 28) u44 44),Z88⟩,⟨Z1095,(R (R Z4813 u8 8) u72 72),Z1095,Z1095⟩,⟨Z1831,Z5582,Z1831,Z1831⟩,⟨(R u113 Z2720 113),(R (R Z6786 u44 44) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4057 u84 84),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1205,Z4904,Z1205,Z1205⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5994,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨(R u113 Z2927 113),(R (R Z6943 u58 58) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,(R Z4339 u103 103),Z544,Z544⟩,⟨Z1390,Z5093,Z1390,Z1390⟩,⟨Z2269,Z6262,Z2269,Z2269⟩,⟨Z3357,(R Z7119 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z750,(R (R Z4737 u8 8) u72 72),Z750,Z750⟩,⟨(R u29 Z1554 29),Z5299,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2445 64),Z6534,(R u64 Z2445 64),(R u64 Z2445 64)⟩,⟨Z3591,(R Z7419 u80 80),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3974 u8 8) u72 72),Z7736,(R u65 Z127 65)⟩,⟨Z1131,(R (R Z4832 u8 8) u72 72),Z1131,Z1131⟩,⟨Z1940,(R Z5717 u103 103),Z1940,Z1940⟩,⟨Z2770,(R Z6822 u44 44),Z2770,Z2770⟩⟩,⟨⟨Z406,(R Z4127 u84 84),Z406,Z406⟩,⟨(R (R Z1248 u72 72) u84 84),Z4935,(R (R Z1248 u72 72) u84 84),(R (R Z1248 u72 72) u84 84)⟩,⟨(R (R Z2157 u44 44) u58 58),Z6062,(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,⟨(R u127 Z3037 127),(R Z6964 u44 44),(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z563,(R Z4439 u103 103),Z563,Z563⟩,⟨Z1445,Z5141,Z1445,Z1445⟩,⟨(R u45 Z2308 45),(R Z6330 u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3452,(R (R Z7191 u28 28) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z802 u8 8),(R (R Z4755 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1606,(R (R Z5376 u84 84) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2508 113),(R Z6594 u59 59),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3649,(R (R Z7451 u59 59) u80 80),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R Z7494 u44 44),(R u65 Z28 65)⟩,⟨Z942,(R (R Z4777 u8 8) u72 72),Z942,Z942⟩,⟨Z1723,(R (R Z5465 u100 100) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2554 113),Z6718,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u84 84) u100 100),(R (R Z4003 u8 8) u72 72),(R Z7810 u59 59),(R (R (R Z193 u72 72) u84 84) u100 100)⟩,⟨Z1158,(R (R (R Z4859 u8 8) u72 72) u100 100),Z1158,Z1158⟩,⟨Z1975,(R Z5775 u100 100),Z1975,Z1975⟩,⟨(R u127 Z2818 127),(R Z6861 u59 59),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z496,Z4212,Z496,Z496⟩,⟨(R (R Z1333 u28 28) u58 58),Z5003,(R (R Z1333 u28 28) u58 58),(R (R Z1333 u28 28) u58 58)⟩,⟨Z2183,Z6130,Z2183,Z2183⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z7006 u58 58),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4560 u100 100) u103 103),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1489 93),(R Z5206 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2336 45),Z6410,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3505,(R Z7285 u59 59),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7543 u58 58),(R u1 Z45 1)⟩,⟨Z1001,(R (R Z4799 u8 8) u72 72),Z1001,Z1001⟩,⟨(R (R Z1812 u100 100) u103 103),Z5533,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2615 113),(R Z6762 u59 59),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4030 u8 8) u72 72),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1190,(R (R (R Z4879 u8 8) u72 72) u103 103),Z1190,Z1190⟩,⟨Z2030,Z5939,Z2030,Z2030⟩,⟨(R u52 Z2859 52),(R Z6910 u44 44),(R u52 Z2859 52),(R u52 Z2859 52)⟩⟩,⟨⟨Z518,(R Z4290 u84 84),Z518,Z518⟩,⟨Z1358,Z5059,Z1358,Z1358⟩,⟨Z2223,Z6202,Z2223,Z2223⟩,⟨Z3320,(R Z7077 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z718 u80 80),Z4655,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1510 29),(R Z5258 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2384 45),(R Z6482 u58 58),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3564,Z7372,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7653 u44 44),(R u1 Z92 1)⟩,⟨Z1107,(R (R Z4817 u8 8) u72 72),Z1107,Z1107⟩,⟨Z1871,Z5604,Z1871,Z1871⟩,⟨Z2749,(R Z6795 u28 28),Z2749,Z2749⟩⟩,⟨⟨Z320,Z4080,Z320,Z320⟩,⟨Z1212,Z4912,Z1212,Z1212⟩,⟨(R (R Z2082 u72 72) u100 100),Z6014,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R Z2942 u125 125),(R Z6948 u28 28),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z548,Z4356,Z548,Z548⟩,⟨Z1396,Z5106,Z1396,Z1396⟩,⟨(R Z2291 u124 124),(R Z6298 u80 80),(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3375,(R Z7134 u58 58),Z3375,Z3375⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4741 u8 8) u72 72) u100 100),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),(R (R Z5317 u84 84) u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2472,Z6539,Z2472,Z2472⟩,⟨Z3613,(R (R Z7432 u59 59) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z139,(R (R Z3979 u8 8) u72 72),Z7743,Z139⟩,⟨Z1135,(R (R Z4838 u8 8) u72 72),Z1135,Z1135⟩,⟨Z1946,Z5723,Z1946,Z1946⟩,⟨Z2774,(R Z6831 u28 28),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),(R Z4150 u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1252 u72 72) u84 84),(R (R Z4944 u84 84) u103 103),(R (R Z1252 u72 72) u84 84),(R (R Z1252 u72 72) u84 84)⟩,⟨(R Z2161 u58 58),Z6081,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u127 Z3044 127),Z6972,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z570,Z4455,Z570,Z570⟩,⟨(R (R Z1464 u84 84) u124 124),(R Z5150 u100 100),(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z6342 u59 59) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3458,(R (R Z7200 u59 59) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4759 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1643,(R Z5388 u84 84),Z1643,Z1643⟩,⟨(R u113 Z2512 113),Z6614,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3672,(R Z7457 u80 80),Z3672,Z3672⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32505 ok32505)
