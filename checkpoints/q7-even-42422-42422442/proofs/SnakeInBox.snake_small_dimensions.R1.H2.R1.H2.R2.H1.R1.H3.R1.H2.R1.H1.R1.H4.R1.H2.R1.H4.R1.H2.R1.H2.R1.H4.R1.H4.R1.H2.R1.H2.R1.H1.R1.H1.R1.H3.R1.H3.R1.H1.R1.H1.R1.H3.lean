import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s22697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94568200896536) (lf 57349) (lf 57349)) (node (lf 1351817) (lf 1130534358286712852) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 7674737355146901635140) (lf 1679437) (lf 1679437)) (lf 9298226494919463764140)) (node (node (lf 13490135177) (lf 1277980) (lf 13490135177) (lf 13490135177)) (node (lf 64324987412517) (lf 1130538759554515012) (lf 64324987412517) (lf 64324987412517)) (lf 1098999269653250196) (lf 7986896983)) (node (node (lf 86321931657363) (lf 100067235512366) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 101164465455116) (lf 1548467) (lf 1548467)) (lf 15101305045) (lf 3359007)) (node (node (lf 3825410057) (lf 9298167931624653324364) (lf 3825410057) (lf 3825410057)) (node (lf 11953940565910847266820) (lf 101166076067876) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7986815079) (lf 3195235))) (node (node (node (lf 1409392645) (lf 7896125281440327368728) (lf 1409392645) (lf 1409392645)) (node (lf 15771984011) (lf 16845832248) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323533) (lf 8781587036667273412678) (lf 130306155323533) (lf 130306155323533)) (lf 62129856913489)) (node (node (lf 5167751181) (lf 100066161770526) (lf 5167751181) (lf 5167751181)) (node (lf 134702322458773) (lf 1130538762775740532) (lf 134702322458773) (lf 134702322458773)) (lf 999917328870719638) (lf 2056427)) (node (node (lf 6641530511650192507012) (lf 109963242962996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 8389140541) (lf 101164599672846) (lf 8389140541) (lf 8389140541)) (lf 778271) (lf 3375405)) (node (node (lf 10478020865789331144716) (lf 138552693194836) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 127008023060679) (lf 114361557975096) (lf 127008023060679) (lf 127008023060679)) (lf 16577781959) (lf 3457393))) (node (node (node (lf 1105927) (lf 6715326497336932417564) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 1130494776941264932) (lf 1433647) (lf 1433647)) (lf 7583965257) (lf 16175145169)) (node (node (lf 2080497671) (lf 9298167906335885885470) (lf 2080497671) (lf 2080497671)) (node (lf 135802102669463) (lf 129751499767816) (lf 135802102669463) (lf 135802102669463)) (lf 1549291054145536024) (lf 141303419248833)) (node (node (lf 87421443301523) (lf 9298077847537477845046) (lf 87421443301523) (lf 87421443301523)) (node (lf 16980091037) (lf 8781532962685419290638) (lf 16980091037) (lf 16980091037)) (lf 1594336947366314084) (lf 3522875)) (node (node (lf 855771350710796430) (lf 1044920334828765192) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259986953) (lf 129755660517446) (lf 57729259986953) (lf 57729259986953)) (lf 7449976939) (lf 3391869))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 16174817455) (lf 1130537658029604902) (lf 16174817455) (lf 16174817455)) (lf 1744981) (lf 64328208916533)) (node (node (lf 149538950184968) (lf 112161729380396) (lf 149538950184968) (lf 149538950184968)) (node (lf 1405158271937314840) (lf 8781541966586139164680) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 2056403) (lf 3514795)) (node (node (lf 6715326495144419672198) (lf 131954281152576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819292319) (lf 134150351650836) (lf 12819292319) (lf 12819292319)) (lf 7852564549) (lf 3457357)) (node (node (lf 1368103) (lf 1130484879860072462) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 135255903092846) (lf 128106595147913) (lf 128106595147913)) (lf 110016382146554406048989228) (lf 85772107743256)))) (node (node (node (node (lf 1106053) (lf 98966247473176) (lf 1106053) (lf 1106053)) (node (lf 1908921) (lf 16845553686) (lf 1908921) (lf 1908921)) (node (lf 59928820162573) (lf 1153030369411907652) (lf 59928820162573) (lf 59928820162573)) (lf 7449960495)) (node (node (lf 9597722763) (lf 131951865233436) (lf 9597722763) (lf 9597722763)) (node (lf 64325255864341) (lf 1130533262130511942) (lf 64325255864341) (lf 64325255864341)) (lf 5839052823) (lf 7986667575)) (node (node (lf 117108525670547) (lf 117659421818926) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564851) (lf 129751768203276) (lf 1564851) (lf 1564851)) (lf 14832804045) (lf 3522847)) (node (node (lf 828746454143238280) (lf 131955623329876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125908377215173) (lf 135250937036836) (lf 125908377215173) (lf 125908377215173)) (lf 7449927751) (lf 3178857))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 59927477723173) (lf 16845946950) (lf 59927477723173) (lf 59927477723173)) (node (lf 8707854109071898132676) (lf 1153051260267364422) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657386792527921232)) (node (node (lf 112711552835723) (lf 9298023791147809767454) (lf 112711552835723) (lf 112711552835723)) (node (lf 9002839869819446395028) (lf 8781289765007005958152) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 9076798001593970114710) (lf 1711436585126035516)) (node (node (lf 7822230220957683957892) (lf 1474612) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094009373) (lf 127552879132686) (lf 4094009373) (lf 4094009373)) (lf 1843297) (lf 3408175)) (node (node (lf 121506572181645) (lf 138554572243056) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457260597382) (lf 135252279214136) (lf 126457260597382) (lf 126457260597382)) (lf 1908841) (lf 3178869))) (node (node (node (lf 4764803079) (lf 9297870667660967264284) (lf 4764803079) (lf 4764803079)) (node (lf 11745452175) (lf 1130512369127571492) (lf 11745452175) (lf 11745452175)) (lf 132506252353741) (lf 7986896947)) (node (node (lf 783713206178758790) (lf 95669054717996) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 1153011673687425032) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 614427) (lf 1157563658807279808)) (node (node (lf 100615985504407) (lf 131953610063926) (lf 100615985504407) (lf 100615985504407)) (node (lf 4362592287) (lf 8781587005880947834894) (lf 4362592287) (lf 4362592287)) (lf 1925351) (lf 3473729)) (node (node (lf 8191210140077751713934) (lf 1130537656016338952) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7047028805) (lf 127557308317776) (lf 7047028805) (lf 7047028805)) (lf 15906726059) (lf 3506557))) (node (node (node (lf 1122313) (lf 8855301932278463594524) (lf 1122313) (lf 1122313)) (node (lf 1974465) (lf 1130512370469748792) (lf 1974465) (lf 1974465)) (lf 64327135043605) (lf 134706483601589)) (node (node (lf 14161191059) (lf 1409068) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 8560226073697495678984) (lf 12953526455) (lf 12953526455)) (lf 9224371956932425629850) (lf 3293449)) (node (node (lf 7896026205551489900678) (lf 1638472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1441187619047702584) (lf 8560226080294565445652) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443580645) (lf 3178841)) (node (node (lf 12282355879) (lf 1130504671069667342) (lf 12282355879) (lf 12282355879)) (node (lf 128107132035209) (lf 17181884534) (lf 128107132035209) (lf 128107132035209)) (lf 130307900154029) (lf 6346391613663047041048)))) (node (node (node (node (lf 1204359) (lf 9297978751853001097240) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 1130512368188047382) (lf 1400875) (lf 1400875)) (node (lf 130306155323595) (lf 9076734940747651481668) (lf 130306155323595) (lf 130306155323595)) (lf 132507192058031)) (node (node (lf 13624270987) (lf 94568603549726) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 1044949473161969744) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 103367511432038389123694614) (lf 135805928259798)) (node (node (lf 117108525703317) (lf 116559910174766) (lf 117108525703317) (lf 117108525703317)) (node (lf 1466523) (lf 9076689873965052117004) (lf 1466523) (lf 1466523)) (lf 14832738461) (lf 3260709)) (node (node (lf 101165338640520) (lf 1753174) (lf 101165338640520) (lf 101165338640520)) (node (lf 1026937276964864197) (lf 114360350015526) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 6912794663) (lf 3342697))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 11068532865973856059404) (lf 16846225512) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 8781695128555888640080) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17248952559)) (node (node (lf 112711552966797) (lf 9298077834343338311710) (lf 112711552966797) (lf 112711552966797)) (node (lf 31339772698647) (lf 6124994647185017716744) (lf 31339772698647) (lf 31339772698647)) (lf 6510272585) (lf 9445872513900345000124)) (node (node (lf 47830836387863) (lf 105565330604086) (lf 47830836387863) (lf 47830836387863)) (node (lf 12953559213) (lf 17181032462) (lf 12953559213) (lf 12953559213)) (lf 123709958095056) (lf 3408183)) (node (node (lf 990895282651873420) (lf 10402988040) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 44535120453701) (lf 127556503011396) (lf 44535120453701) (lf 44535120453701)) (lf 1621353597059760200) (lf 3211639))) (node (node (node (lf 2617434119) (lf 94568469331996) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 1130538757407031332) (lf 96218744414351) (lf 96218744414351)) (lf 131956429430984) (lf 16443662515)) (node (node (lf 95668115988614) (lf 100067101294636) (lf 95668115988614) (lf 95668115988614)) (node (lf 9076653868811560468630) (lf 1153022668803866632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1810635) (lf 3219847)) (node (node (lf 118209782161559) (lf 8855355995265201438784) (lf 118209782161559) (lf 118209782161559)) (node (lf 516151) (lf 9076870019049658892302) (lf 516151) (lf 516151)) (lf 1876069) (lf 3195205)) (node (node (lf 1315106069726666756) (lf 10403020812) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 5436416009) (lf 135253889826896) (lf 5436416009) (lf 5436416009)) (lf 59930564993069) (lf 3408255))) (node (node (node (lf 4899151881) (lf 112160655638556) (lf 4899151881) (lf 4899151881)) (node (lf 12148170899) (lf 1130534360702631992) (lf 12148170899) (lf 12148170899)) (lf 134705007206597) (lf 134705544077493)) (node (node (lf 7748434236364146507923) (lf 8855446056262632734764) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288703129) (lf 1153051256106614792) (lf 106115288703129) (lf 106115288703129)) (lf 8389402717) (lf 3457297)) (node (node (lf 31337759301653) (lf 9298239987019668127816) (lf 31337759301653) (lf 31337759301653)) (node (lf 175926223011896) (lf 114359276273686) (lf 175926223011896) (lf 175926223011896)) (lf 15906676933) (lf 3318163)) (node (node (lf 1035927981531652230) (lf 16845537300) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747592) (lf 7674728331454972461094) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 139104396091565) (lf 86871619387416)))) (node (node (node (node (lf 872488965) (lf 9298023787849274884120) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 1130538756467507222) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871693) (lf 1153052359644790852) (lf 130305886871693) (lf 130305886871693)) (lf 131957436235950)) (node (node (lf 1946263563) (lf 95668115193886) (lf 1946263563) (lf 1946263563)) (node (lf 134702322573461) (lf 1130534364192292972) (lf 134702322573461) (lf 134702322573461)) (lf 135804653068487) (lf 135805122822326)) (node (node (lf 99516339626117) (lf 138550143057966) (lf 99516339626117) (lf 99516339626117)) (node (lf 9224227824150015983770) (lf 7674521152677973508110) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 794719) (lf 3211559)) (node (node (lf 1286299) (lf 2064508) (lf 1286299) (lf 1286299)) (node (lf 1026937276964839556) (lf 135251071254566) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 15638257831) (lf 3211631))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 15906218149) (lf 16510050422) (lf 15906218149) (lf 15906218149)) (lf 62128917192781) (lf 17248952557)) (node (node (lf 918828892453707914) (lf 138549069316126) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 65424633159703) (lf 107761266884616) (lf 65424633159703) (lf 65424633159703)) (lf 6510256153) (lf 210014103650366)) (node (node (lf 47832447049751) (lf 109963377180726) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 8781478919489890746382) (lf 12685058205) (lf 12685058205)) (lf 140752589652176) (lf 3277113)) (node (node (lf 10551960982613777399830) (lf 1130504670667014152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5436416071) (lf 135253084520516) (lf 5436416071) (lf 5436416071)) (lf 15638257865) (lf 3449251))) (node (node (node (lf 10134560903) (lf 98966515908636) (lf 10134560903) (lf 10134560903)) (node (lf 12953444525) (lf 1130517866820010022) (lf 12953444525) (lf 12953444525)) (lf 14295916691) (lf 9224480056519836713138)) (node (node (lf 5435924489) (lf 112161729380396) (lf 5435924489) (lf 5435924489)) (node (lf 35737953558553) (lf 9002893888271801679880) (lf 35737953558553) (lf 35737953558553)) (lf 1827019) (lf 3326211)) (node (node (lf 100615985488007) (lf 1572928) (lf 100615985488007) (lf 100615985488007)) (node (lf 12953575607) (lf 107762072190996) (lf 12953575607) (lf 12953575607)) (lf 7047258149) (lf 3260743)) (node (node (lf 15369347237) (lf 1130531059214909452) (lf 15369347237) (lf 15369347237)) (node (lf 128106595147973) (lf 135255500439656) (lf 128106595147973) (lf 128106595147973)) (lf 68726792429645) (lf 3539327))) (node (node (node (lf 13490004103) (lf 112160655638556) (lf 13490004103) (lf 13490004103)) (node (lf 16308920467) (lf 1130517868833275972) (lf 16308920467) (lf 16308920467)) (lf 990909030104334484) (lf 1103514964915290292)) (node (node (lf 46732801155093) (lf 138550008840236) (lf 46732801155093) (lf 46732801155093)) (node (lf 516157) (lf 78074720927756) (lf 516157) (lf 516157)) (lf 6241820701) (lf 3375389)) (node (node (lf 3825410071) (lf 116561923440716) (lf 3825410071) (lf 3825410071)) (node (lf 17248559289) (lf 17181098006) (lf 17248559289) (lf 17248559289)) (lf 15369543845) (lf 3490145)) (node (node (lf 1515687) (lf 1130512368053829652) (lf 1515687) (lf 1515687)) (node (lf 15772262603) (lf 7674737348549831868472) (lf 15772262603) (lf 15772262603)) (lf 9298240007368016167116) (lf 7527046284777389129752))))) (node (node (node (node (node (lf 155653) (lf 9297933715856727310360) (lf 155653) (lf 155653)) (node (lf 1908901) (lf 1130537656821645332) (lf 1908901) (lf 1908901)) (node (lf 59928551710789) (lf 8560181070686570725444) (lf 59928551710789) (lf 59928551710789)) (lf 9298240007367613317292)) (node (node (lf 900803497552822404) (lf 116558702215196) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 33538930286629) (lf 140754334285892) (lf 33538930286629) (lf 33538930286629)) (lf 1761367) (lf 7986896951)) (node (node (lf 99516071190675) (lf 105564793733166) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 107761535320076) (lf 1548459) (lf 1548459)) (lf 15101305037) (lf 3408159)) (node (node (lf 84122774184073) (lf 131955086458956) (lf 84122774184073) (lf 84122774184073)) (node (lf 11953940565911115702276) (lf 108862657576996) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7047274567) (lf 3228003))) (node (node (node (lf 2483134469) (lf 8855355973274968883224) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981860438154) (lf 13154607172) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 130306960629957) (lf 8781695123058330501190) (lf 130306960629957) (lf 130306960629957)) (lf 62129722695761)) (node (node (lf 42334217805837) (lf 9297978755151535980574) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936804533563976614036) (lf 140754334695542) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1108007568553951382) (lf 2072701)) (node (node (lf 7822122132367603810436) (lf 112162266251316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094074925) (lf 107761669537806) (lf 4094074925) (lf 4094074925)) (lf 15101321431) (lf 3391789)) (node (node (lf 10478164980977407000588) (lf 131955757547606) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 118210990497927) (lf 127555697705016) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3482023))) (node (node (node (lf 1006706695) (lf 7084261378811794538524) (lf 1006706695) (lf 1006706695)) (node (lf 34637770711055) (lf 1130504672546062372) (lf 34637770711055) (lf 34637770711055)) (lf 7584096337) (lf 17248952529)) (node (node (lf 3154370575) (lf 131951999451166) (lf 3154370575) (lf 3154370575)) (node (lf 100617327796375) (lf 130851011411976) (lf 100617327796375) (lf 100617327796375)) (lf 778333) (lf 141304157569248)) (node (node (lf 100615582834835) (lf 131953610063926) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 1153029266276384782) (lf 1564735) (lf 1564735)) (lf 1892581) (lf 3350935)) (node (node (lf 999886538786652302) (lf 1130531058946473992) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5436416069) (lf 130855172161606) (lf 5436416069) (lf 5436416069)) (lf 7315742795) (lf 3416479))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (node (lf 1581229) (lf 1130538757541249062) (lf 1581229) (lf 1581229)) (lf 7852433477) (lf 13724904574675183108148)) (node (node (lf 1543675923) (lf 9298077842039919706156) (lf 1543675923) (lf 1543675923)) (node (lf 106115288719541) (lf 9002902895471056437256) (lf 106115288719541) (lf 106115288719541)) (lf 1728667) (lf 3547567)) (node (node (lf 7895918115861830975622) (lf 9298239982621621616704) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819226783) (lf 135249863294996) (lf 12819226783) (lf 12819226783)) (lf 7852564517) (lf 3490125)) (node (node (lf 1324114369164197927) (lf 10403037198) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 128107132035269) (lf 17181818990) (lf 128107132035269) (lf 128107132035269)) (lf 132507057873101) (lf 7822122132363240767512)))) (node (node (node (node (lf 1138821) (lf 7379517368183718068248) (lf 1138821) (lf 1138821)) (node (lf 1908873) (lf 1130493676490096662) (lf 1908873) (lf 1908873)) (node (lf 59928551661581) (lf 8560226106682844512324) (lf 59928551661581) (lf 59928551661581)) (lf 7449927727)) (node (node (lf 11476770955) (lf 9298239962830412316700) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299813) (lf 1130534361642156102) (lf 64325524299813) (lf 64325524299813)) (lf 7986667543) (lf 13798700558169410289718)) (node (node (lf 117110136283283) (lf 131953073193006) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564843) (lf 130851279847436) (lf 1564843) (lf 1564843)) (lf 16980353237) (lf 3178789)) (node (node (lf 84122707067016) (lf 1736788) (lf 84122707067016) (lf 84122707067016)) (node (lf 117111478853765) (lf 17181212708) (lf 117111478853765) (lf 117111478853765)) (lf 7449927719) (lf 3211625))) (node (node (node (lf 4630814725) (lf 131951596797976) (lf 4630814725) (lf 4630814725)) (node (lf 59926403915789) (lf 13959913552) (lf 59926403915789) (lf 59926403915789)) (node (lf 8117504253868195217548) (lf 1153052359779008582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107217)) (node (node (lf 95118293049477) (lf 109961766567966) (lf 95118293049477) (lf 95118293049477)) (node (lf 9002857884217955877012) (lf 1152999579059339272) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510272597) (lf 141304224719085)) (node (node (lf 7822230220957885309060) (lf 116560312827956) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107757) (lf 129751902421006) (lf 8389107757) (lf 8389107757)) (lf 1585320401457348688) (lf 3457327)) (node (node (lf 846763051944411276) (lf 1130481580922486792) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1035945575462789254) (lf 17181376568) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 13282160193960349040712) (lf 3228021))) (node (node (node (lf 1543626759) (lf 7527046286976412385308) (lf 1543626759) (lf 1543626759)) (node (lf 11745419407) (lf 1130533259848810532) (lf 11745419407) (lf 11745419407)) (lf 132506252353737) (lf 13651122103080490516530)) (node (node (lf 86871016292486) (lf 95669054717996) (lf 86871016292486) (lf 86871016292486)) (node (lf 9076653869361651925142) (lf 7305658325498614562824) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 12765570287955020955674) (lf 141303352131776)) (node (node (lf 118208171548823) (lf 138550679928886) (lf 118208171548823) (lf 118208171548823)) (node (lf 532543) (lf 1153035863346249742) (lf 532543) (lf 532543)) (lf 1990887) (lf 3506497)) (node (node (lf 1351717) (lf 1130538755527983112) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 129756331606096) (lf 4899512329) (lf 4899512329)) (lf 15772246187) (lf 3539325))) (node (node (node (lf 1677795335) (lf 105563585773596) (lf 1677795335) (lf 1677795335)) (node (lf 131954281660588) (lf 1130517868027969592) (lf 131954281660588) (lf 131954281660588)) (lf 102762974726246480931749908) (lf 139104664461525)) (node (node (lf 12013723795) (lf 138550008840236) (lf 12013723795) (lf 12013723795)) (node (lf 106115288719513) (lf 8781587002582412951560) (lf 106115288719513) (lf 106115288719513)) (lf 1810525) (lf 3326217)) (node (node (lf 7896026205551422750854) (lf 138551887888456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1441187619047702584) (lf 91269531746326) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15638241477) (lf 3277145)) (node (node (lf 15503646887) (lf 1130512367651176462) (lf 15503646887) (lf 15503646887)) (node (lf 1044949476249747652) (lf 1153029267752779812) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 139104396091621) (lf 7526983234382605828120)))) (node (node (node (node (lf 1204363) (lf 105563317338136) (lf 1204363) (lf 1204363)) (node (lf 3154485291) (lf 1130531059885998102) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082829) (lf 9003056050843736145988) (lf 114912724082829) (lf 114912724082829)) (lf 131957436268774)) (node (node (lf 13624500363) (lf 8855211861385427648542) (lf 13624500363) (lf 13624500363)) (node (lf 93091568025198314593337364) (lf 1130533262801600592) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 135804116164807) (lf 135805928259766)) (node (node (lf 99516071190661) (lf 117659421818926) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056371) (lf 8707800028486463782924) (lf 2056371) (lf 2056371)) (lf 16980353181) (lf 3309861)) (node (node (lf 101165338624136) (lf 1835104) (lf 101165338624136) (lf 101165338624136)) (node (lf 954875284611965060) (lf 127554489745446) (lf 954875284611965060) (lf 954875284611965060)) (lf 16040927463) (lf 3178861))) (node (node (node (lf 13221568645) (lf 8855401009271242670104) (lf 13221568645) (lf 13221568645)) (node (lf 11611234445) (lf 16846258284) (lf 11611234445) (lf 11611234445)) (node (lf 8707854109071898083468) (lf 9003056057440805912656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16175194321)) (node (node (lf 774704907278172292) (lf 116558836432926) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 65424767508519) (lf 7305586267904576503816) (lf 65424767508519) (lf 65424767508519)) (lf 6510272537) (lf 9445872513899808129212)) (node (node (lf 47832447000599) (lf 105565330604086) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559197) (lf 8781388847497343172622) (lf 12953559197) (lf 12953559197)) (lf 140752589668572) (lf 3424567)) (node (node (lf 8117414155484147122316) (lf 16845438984) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4899528773) (lf 129755526299716) (lf 4899528773) (lf 4899528773)) (lf 1621357445551800392) (lf 3252619))) (node (node (node (lf 4764917767) (lf 9297933718055750565916) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 1130504672680280102) (lf 131403384971431) (lf 131403384971431)) (lf 5839167571) (lf 16577880275)) (node (node (lf 1006739465) (lf 105564659515436) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 7305793433487435923464) (lf 1515577) (lf 1515577)) (lf 2056413) (lf 3260675)) (node (node (lf 100615985488019) (lf 112163071557696) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228243487) (lf 1153052356020912142) (lf 4228243487) (lf 4228243487)) (lf 7315726437) (lf 3293509)) (node (node (lf 1315106070263537668) (lf 1130494775330652172) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 57729796874249) (lf 17181573200) (lf 57729796874249) (lf 57729796874249)) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 9740205143286557491204) (lf 7822338307344378200092) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308936883) (lf 1130537659237564472) (lf 16308936883) (lf 16308936883)) (lf 121510330671253) (lf 1135041812513980628)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 12416622745) (lf 1153052355618258952) (lf 12416622745) (lf 12416622745)) (lf 6510321693) (lf 3490065)) (node (node (lf 1677910037) (lf 116561923440716) (lf 1677910037) (lf 1677910037)) (node (lf 17248559295) (lf 127553416003606) (lf 17248559295) (lf 17248559295)) (lf 15906676901) (lf 3375457)) (node (node (lf 1368229) (lf 1130493676355878932) (lf 1368229) (lf 1368229)) (node (lf 1044949476249731208) (lf 7305793459875714990136) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507057627309) (lf 9297870665461944008728)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 16845668388) (lf 15772000427) (lf 15772000427)) (node (lf 121510062301381) (lf 1153055658179723332) (lf 121510062301381) (lf 121510062301381)) (lf 1974385)) (node (node (lf 1946263557) (lf 95668115193886) (lf 1946263557) (lf 1946263557)) (node (lf 101716973625493) (lf 1130537662727225452) (lf 101716973625493) (lf 101716973625493)) (lf 122609976533143) (lf 1112522164304265398)) (node (node (lf 117108525670533) (lf 100067638165556) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362575925) (lf 8781325797102559870990) (lf 4362575925) (lf 4362575925)) (lf 6510338079) (lf 3260711)) (node (node (lf 1302683) (lf 117661971955796) (lf 1302683) (lf 1302683)) (node (lf 1630279) (lf 17181229094) (lf 1630279) (lf 1630279)) (lf 16577847527) (lf 3285391))) (node (node (node (lf 11074183301) (lf 9298239960631389061144) (lf 11074183301) (lf 11074183301)) (node (lf 12684992653) (lf 16846340214) (lf 12684992653) (lf 12684992653)) (lf 6510223437) (lf 16175177937)) (node (node (lf 918828892453707908) (lf 116558836432926) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 93696104730989123407855638) (lf 108860778528776) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 5704851481) (lf 141304224686305)) (node (node (lf 84023517546408279848181778) (lf 112162400469046) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 16980091061) (lf 7305793436785970806798) (lf 16980091061) (lf 16980091061)) (lf 843877) (lf 3359035)) (node (node (lf 10551960982613777399822) (lf 1130511267736879112) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874311) (lf 17181474884) (lf 57729796874311) (lf 57729796874311)) (lf 16175145189) (lf 3187075))) (node (node (node (lf 13355786375) (lf 98966515908636) (lf 13355786375) (lf 13355786375)) (node (lf 16174669997) (lf 1130531060959739942) (lf 16174669997) (lf 16174669997)) (lf 16309215443) (lf 2007157)) (node (node (lf 149534520999944) (lf 7896125292435443646508) (lf 149534520999944) (lf 149534520999944)) (node (lf 35737953542169) (lf 1153029265873731592) (lf 35737953542169) (lf 35737953542169)) (lf 2056415) (lf 3350935)) (node (node (lf 118208171532423) (lf 138551351017536) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953575599) (lf 114359142055956) (lf 12953575599) (lf 12953575599)) (lf 7852630117) (lf 3293511)) (node (node (lf 12148056197) (lf 1130533258238197772) (lf 12148056197) (lf 12148056197)) (node (lf 110514274869385) (lf 17181769832) (lf 110514274869385) (lf 110514274869385)) (lf 68726792429613) (lf 6641530511643681980440))) (node (node (node (lf 10268778629) (lf 9298077833243826683932) (lf 10268778629) (lf 10268778629)) (node (lf 1089971177462849682) (lf 1130531062973005892) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1098999269653364884) (lf 9298262528114529304756)) (node (node (lf 46732801187861) (lf 98967723868206) (lf 46732801187861) (lf 46732801187861)) (node (lf 516139) (lf 8781289767206029213708) (lf 516139) (lf 516139)) (lf 8389369933) (lf 3391773)) (node (node (lf 31337759285257) (lf 117661435084876) (lf 31337759285257) (lf 31337759285257)) (node (lf 1153027620231151800) (lf 7305658333195195957270) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 9003074085041038983332) (lf 3514795)) (node (node (lf 1368201) (lf 1130517865612050452) (lf 1368201) (lf 1368201)) (node (lf 13758980235) (lf 1153030368606601272) (lf 13758980235) (lf 13758980235)) (lf 9298240007368016167084) (lf 94568200896536))))) (node (node (node (node (node (lf 155655) (lf 95667712540696) (lf 155655) (lf 155655)) (node (lf 15637717129) (lf 1130538756333289492) (lf 15637717129) (lf 15637717129)) (node (lf 59928820162629) (lf 9002902928456405270596) (lf 59928820162629) (lf 59928820162629)) (lf 1957999)) (node (node (lf 1138699) (lf 9298113862040845713436) (lf 1138699) (lf 1138699)) (node (lf 31339638464533) (lf 1130517868967493702) (lf 31339638464533) (lf 31339638464533)) (lf 7986667603) (lf 7986798679)) (node (node (lf 117108257235091) (lf 109962840309806) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 108861046964236) (lf 1548443) (lf 1548443)) (lf 16980386013) (lf 3473695)) (node (node (lf 101715094462613) (lf 138552156323916) (lf 101715094462613) (lf 101715094462613)) (node (lf 117111747322053) (lf 114360215797796) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535) (lf 3309923))) (node (node (node (lf 4630618117) (lf 112160387203096) (lf 4630618117) (lf 4630618117)) (node (lf 1417261) (lf 16845930564) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 9076843028238220197958) (lf 121509793800333) (lf 121509793800333)) (lf 1657386792662171728)) (node (node (lf 95118293049483) (lf 7527136360068471586846) (lf 95118293049483) (lf 95118293049483)) (node (lf 9002857885867424759972) (lf 76974940848136) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1108003719927611542) (lf 1711436585663037500)) (node (node (lf 7822230220957885309074) (lf 112162266251316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4094074909) (lf 108861181181966) (lf 4094074909) (lf 4094074909)) (lf 15101321375) (lf 3457325)) (node (node (lf 10478164998020038606868) (lf 131956428636256) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 126458200129735) (lf 129754720993336) (lf 126458200129735) (lf 126458200129735)) (lf 15503777959) (lf 3539313))) (node (node (node (lf 1543577607) (lf 7526983236581629083676) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 1130511269615927332) (lf 61026049777679) (lf 61026049777679)) (lf 123709085556937) (lf 7986913395)) (node (node (lf 96217938911371) (lf 9298239963929923944478) (lf 96217938911371) (lf 96217938911371)) (node (lf 135801968320663) (lf 135249057988616) (lf 135801968320663) (lf 135801968320663)) (lf 761883) (lf 141304157569216)) (node (node (lf 118207768879251) (lf 1490998) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362592311) (lf 8560181040999756775438) (lf 4362592311) (lf 4362592311)) (lf 1925349) (lf 3375425)) (node (node (lf 999903581552459926) (lf 1130533257969762312) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 135253218738246) (lf 57729796874309) (lf 57729796874309)) (lf 16040960235) (lf 3441021))) (node (node (node (lf 13355901063) (lf 9297978754052024352796) (lf 13355901063) (lf 13355901063)) (node (lf 1974445) (lf 140754334040102) (lf 1974445) (lf 1974445)) (lf 5704818709) (lf 139104664576213)) (node (node (lf 10134659219) (lf 116559775957036) (lf 10134659219) (lf 10134659219)) (node (lf 12416639157) (lf 9076689871766028861448) (lf 12416639157) (lf 12416639157)) (lf 2056395) (lf 3178761)) (node (node (lf 7896026205551489900690) (lf 138551351017536) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1581121) (lf 17181081620) (lf 1581121) (lf 1581121)) (lf 6778560549) (lf 3391829)) (node (node (lf 1324114368627269638) (lf 16845488142) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912455598217) (lf 135256305746036) (lf 114912455598217) (lf 114912455598217)) (lf 139104127639757) (lf 7895909108658213191704)))) (node (node (node (node (lf 1204357) (lf 7527091320773662916632) (lf 1204357) (lf 1204357)) (node (lf 15637880969) (lf 1130494776001740822) (lf 15637880969) (lf 15637880969)) (node (lf 100344827939109294114947084) (lf 8781587035567761784900) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 13503521126143666995246)) (node (node (lf 13624254603) (lf 138548935098396) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 1130537660177088582) (lf 64324987297813) (lf 64324987297813)) (lf 65426781003799) (lf 135805995245751)) (node (node (lf 86321931657349) (lf 1425454) (lf 86321931657349) (lf 86321931657349)) (node (lf 2056383) (lf 135249326424076) (lf 2056383) (lf 2056383)) (lf 14832803997) (lf 3195173)) (node (node (lf 101165338640532) (lf 138552693194836) (lf 101165338640532) (lf 101165338640532)) (node (lf 125908377247941) (lf 107763280150566) (lf 125908377247941) (lf 125908377247941)) (lf 7986798663) (lf 3260777))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (node (lf 11068316684945203691532) (lf 16846028880) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707800064226900869260) (lf 9076897071433748742214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 16175194349)) (node (node (lf 112710479093893) (lf 8855355976573503766558) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424645268) (lf 81372987424776) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5839167561) (lf 141304224719037)) (node (node (lf 1237015) (lf 131953475846196) (lf 1237015) (lf 1237015)) (node (lf 8389107741) (lf 130851414065166) (lf 8389107741) (lf 8389107741)) (lf 141302345490641) (lf 3391797)) (node (node (lf 990878240020267148) (lf 1130484879457419272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 126458200121478) (lf 108864805060676) (lf 126458200121478) (lf 126458200121478)) (lf 1621357445551800420) (lf 3277173))) (node (node (node (lf 2617368583) (lf 7895981168451274506268) (lf 2617368583) (lf 2617368583)) (node (lf 16040452263) (lf 1130534359360454692) (lf 16040452263) (lf 16040452263)) (lf 131955422757064) (lf 16577896691)) (node (node (lf 95667109314694) (lf 98967589650476) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076626847213796245654) (lf 7674593206973476683784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827037) (lf 1157563658807279808)) (node (node (lf 100615582834823) (lf 109964048269376) (lf 100615582834823) (lf 100615582834823)) (node (lf 4228309039) (lf 8781695092272004923406) (lf 4228309039) (lf 4228309039)) (lf 1990891) (lf 3522881)) (node (node (lf 29140078338053) (lf 140754333794312) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259970569) (lf 130855843250256) (lf 57729259970569) (lf 57729259970569)) (lf 9224444023324234301610) (lf 3359103))) (node (node (node (lf 4899020807) (lf 9298023790048298139676) (lf 4899020807) (lf 4899020807)) (node (lf 3691421747) (lf 1130531062167699512) (lf 3691421747) (lf 3691421747)) (lf 134704470319301) (lf 139104664461493)) (node (node (lf 14161207443) (lf 116559775957036) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 9076842994153359736840) (lf 12416639129) (lf 12416639129)) (lf 6510321749) (lf 3375377)) (node (node (lf 1253401) (lf 117661166649416) (lf 1253401) (lf 1253401)) (node (lf 175926223028284) (lf 101165136543766) (lf 175926223028284) (lf 175926223028284)) (lf 15638241445) (lf 3391835)) (node (node (lf 100617059360903) (lf 1130531059349127182) (lf 100617059360903) (lf 100617059360903)) (node (lf 936859236700815496) (lf 1153030367264423972) (lf 936859236700815496) (lf 936859236700815496)) (lf 132507057823949) (lf 86871619387416)))) (node (node (node (node (lf 80273610948740) (lf 8855301930079440338968) (lf 80273610948740) (lf 80273610948740)) (node (lf 7181017131) (lf 1130533258909286422) (lf 7181017131) (lf 7181017131)) (node (lf 130305886871749) (lf 9076843027138708570180) (lf 130305886871749) (lf 130305886871749)) (lf 1080995317913796782)) (node (node (lf 7453250302387237781643) (lf 94568603549726) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973740181) (lf 1130537662458789992) (lf 101716973740181) (lf 101716973740181)) (lf 118211661586583) (lf 135805928128694)) (node (node (lf 117108257235077) (lf 123156980039726) (lf 117108257235077) (lf 117108257235077)) (node (lf 1400987) (lf 8781316789903305113614) (lf 1400987) (lf 1400987)) (lf 1826911) (lf 3326245)) (node (node (lf 237595) (lf 1966192) (lf 237595) (lf 237595)) (node (lf 1026932878649892996) (lf 129753513033766) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16577798375) (lf 3244397))) (node (node (node (lf 10000375941) (lf 117657945423896) (lf 10000375941) (lf 10000375941)) (node (lf 15906218155) (lf 16846274670) (lf 15906218155) (lf 15906218155)) (node (lf 1712209) (lf 9076843033735778336848) (lf 1712209) (lf 1712209)) (lf 141303419347177)) (node (node (lf 918820095354028164) (lf 131951999451166) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508503) (lf 91268592222216) (lf 65424767508503) (lf 65424767508503)) (lf 5839069209) (lf 9335178535360133824700)) (node (node (lf 30238650327059) (lf 9298023804341949300790) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980123837) (lf 8781397854696597929998) (lf 16980123837) (lf 16980123837)) (lf 1153045214564942032) (lf 3178809)) (node (node (lf 1302559) (lf 1130493675550572552) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 130855037943876) (lf 57729259987013) (lf 57729259987013)) (lf 1621357445551784008) (lf 3277175))) (node (node (node (lf 4765048839) (lf 95667980976156) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 1130511269750145062) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 14430150867) (lf 16577880243)) (node (node (lf 5435940877) (lf 109962706092076) (lf 5435940877) (lf 5435940877)) (node (lf 35737953558581) (lf 7674728314962298044424) (lf 35737953558581) (lf 35737953558581)) (lf 1810587) (lf 3285391)) (node (node (lf 118208171532435) (lf 116561118134336) (lf 118208171532435) (lf 118208171532435)) (node (lf 516143) (lf 82473304375316) (lf 516143) (lf 516143)) (lf 7852597349) (lf 3342661)) (node (node (lf 10773348927599370608644) (lf 1130504670935449612) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 7047028745) (lf 130857453863016) (lf 7047028745) (lf 7047028745)) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 10268778631) (lf 7896125283639350624284) (lf 10268778631) (lf 10268778631)) (node (lf 12282388627) (lf 1130538758749208632) (lf 12282388627) (lf 12282388627)) (lf 134704470204565) (lf 1135041812513980596)) (node (node (lf 29139004497941) (lf 9298167914032467279916) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953526425) (lf 1153055654153191432) (lf 12953526425) (lf 12953526425)) (lf 6241820749) (lf 3277077)) (node (node (lf 31337759301641) (lf 1671244) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953559225) (lf 130851950936086) (lf 12953559225) (lf 12953559225)) (lf 16443547845) (lf 3408225)) (node (node (lf 12416508069) (lf 1130494775867523092) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 7674728341350577111096) (lf 1663051) (lf 1663051)) (lf 139104127590605) (lf 6715389545532692463640)))) (node (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (node (lf 11745452171) (lf 11141341222) (lf 11745452171) (lf 11745452171)) (node (lf 130306155323589) (lf 1153056757691367492) (lf 130306155323589) (lf 130306155323589)) (lf 62129856946281)) (node (node (lf 3020136461) (lf 98966650126366) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025301) (lf 1130537662861443182) (lf 134702591025301) (lf 134702591025301)) (lf 135804116066455) (lf 2072827)) (node (node (lf 117110136348821) (lf 105565196386356) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362575917) (lf 90169483231246) (lf 4362575917) (lf 4362575917)) (lf 778327) (lf 3309863)) (node (node (lf 1269907) (lf 123159530176596) (lf 1269907) (lf 1269907)) (node (lf 1468229558448218118) (lf 107764488110136) (lf 1468229558448218118) (lf 1468229558448218118)) (lf 16040911047) (lf 3375473))) (node (node (node (lf 13221666949) (lf 138548666662936) (lf 13221666949) (lf 13221666949)) (node (lf 15906218125) (lf 2097307) (lf 15906218125) (lf 15906218125)) (lf 7583965261) (lf 141303419314385)) (node (node (lf 1171471) (lf 117658348077086) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 114358336749576) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 6510157849) (lf 141304224686273)) (node (node (lf 84023517546404981246148614) (lf 7822338321638029361206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12684992669) (lf 7674728318260832927758) (lf 12684992669) (lf 12684992669)) (lf 942181) (lf 3391803)) (node (node (lf 86441664369572064459407374) (lf 1130512367248523272) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 7047028807) (lf 114362497499206) (lf 7047028807) (lf 7047028807)) (lf 15638241481) (lf 3219847))) (node (node (node (lf 10134610055) (lf 7084369465202851627036) (lf 10134610055) (lf 10134610055)) (node (lf 1581231) (lf 1130533259983028262) (lf 1581231) (lf 1581231)) (lf 14430134419) (lf 68727329415253)) (node (node (lf 149538950201356) (lf 8265060173910305767468) (lf 149538950201356) (lf 149538950201356)) (node (lf 1405154423445291032) (lf 7674737322161552801800) (lf 1405154423445291032) (lf 1405154423445291032)) (lf 1826971) (lf 3449251)) (node (node (lf 118209782210711) (lf 116561118134336) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575583) (lf 127553281785876) (lf 12953575583) (lf 12953575583)) (lf 7315693637) (lf 3293515)) (node (node (lf 99517413499013) (lf 1130537656284774412) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035271) (lf 135255768875116) (lf 128107132035271) (lf 128107132035271)) (lf 68726792233005) (lf 7379400274593406222360))) (node (node (node (lf 110511187370117) (lf 116558702215196) (lf 110511187370117) (lf 110511187370117)) (node (lf 1482805) (lf 1130533261996294212) (lf 1482805) (lf 1482805)) (lf 1098995421161226388) (lf 1135041811574325428)) (node (node (lf 46732801122309) (lf 98967723868206) (lf 46732801122309) (lf 46732801122309)) (node (lf 11584834534455200006170) (lf 7305586270103599759372) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 6241755165) (lf 3473693)) (node (node (lf 1677893641) (lf 8855446073854818779212) (lf 1677893641) (lf 1677893641)) (node (lf 1613893) (lf 9076897045045469675542) (lf 1613893) (lf 1613893)) (lf 1892455) (lf 3539297)) (node (node (lf 1908903) (lf 1130531059751780372) (lf 1908903) (lf 1908903)) (node (lf 15772246155) (lf 1153035866164822072) (lf 15772246155) (lf 15772246155)) (lf 8855504637150434525356) (lf 7895981166252251250712))))) (node (node (node (node (node (lf 1161938600137375748) (lf 98966247473176) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1515657) (lf 10403102742) (lf 1515657) (lf 1515657)) (node (lf 44535388872717) (lf 9076689904751377694788) (lf 44535388872717) (lf 44535388872717)) (lf 7584210991)) (node (node (lf 1006739467) (lf 117658213859356) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1130531063107223622) (lf 64325255864357) (lf 64325255864357)) (lf 7986667591) (lf 7986798647)) (node (node (lf 99516339626131) (lf 112161863598126) (lf 99516339626131) (lf 99516339626131)) (node (lf 2056381) (lf 114358605185036) (lf 2056381) (lf 2056381)) (lf 15101304989) (lf 3490079)) (node (node (lf 101715094446217) (lf 117661971955796) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342661) (lf 130852890460196) (lf 112713432342661) (lf 112713432342661)) (lf 7986864231) (lf 3342691))) (node (node (node (lf 2483200005) (lf 9298077831044803428376) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 13288824902) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 8781713137456840015942) (lf 130305886822541) (lf 130305886822541)) (lf 1657386792662138960)) (node (node (lf 112710479093899) (lf 105563719991326) (lf 112710479093899) (lf 112710479093899)) (node (lf 9002857885867424759956) (lf 78074452492296) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1108007568553853078) (lf 1711436585662906428)) (node (node (lf 7822230218758660702340) (lf 9298077846437966217268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8389107765) (lf 114358739402766) (lf 8389107765) (lf 8389107765)) (lf 14967038111) (lf 3506477)) (node (node (lf 10478164998020038606860) (lf 9298240000213807661152) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 117661167575174) (lf 130854232637496) (lf 117661167575174) (lf 117661167575174)) (lf 9076870068535266164902) (lf 3539315))) (node (node (node (lf 2617319431) (lf 86871887822876) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567594852366) (lf 891802896575283236) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 132505178579145) (lf 7852679219)) (node (node (lf 96217938911367) (lf 138549069316126) (lf 96217938911367) (lf 96217938911367)) (node (lf 7010591510958326464662) (lf 17180983304) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 778315) (lf 141304157438144)) (node (node (lf 87421443301511) (lf 116560447045686) (lf 87421443301511) (lf 87421443301511)) (node (lf 4362592303) (lf 8781541969884674048014) (lf 4362592303) (lf 4362592303)) (lf 1990885) (lf 3408193)) (node (node (lf 999903581552459918) (lf 1130534357481406472) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 44535120437257) (lf 17181491270) (lf 44535120437257) (lf 44535120437257)) (lf 15906726091) (lf 3473789))) (node (node (node (lf 13356032135) (lf 7527136358968959959068) (lf 13356032135) (lf 13356032135)) (node (lf 16174817453) (lf 1130511270958104632) (lf 16174817453) (lf 16174817453)) (lf 7852433429) (lf 139104664576181)) (node (node (lf 12013707411) (lf 131952938975276) (lf 12013707411) (lf 12013707411)) (node (lf 101717107974297) (lf 1153030365385375752) (lf 101717107974297) (lf 101717107974297)) (lf 1663131) (lf 3211529)) (node (node (lf 7896026202252887867526) (lf 131954818023496) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1441187619047702584) (lf 7674728321559367811092) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906709733) (lf 3424599)) (node (node (lf 1324114369164140550) (lf 1130494775464869902) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 128106595131529) (lf 17181868148) (lf 128106595131529) (lf 128106595131529)) (lf 139104127639725) (lf 85772107743256)))) (node (node (node (node (lf 1138823) (lf 100065759117336) (lf 1138823) (lf 1138823)) (node (lf 1044936279761125512) (lf 1130504671606538262) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 114912724082885) (lf 9002947964452679057476) (lf 114912724082885) (lf 114912724082885)) (lf 132507192090799)) (node (node (lf 11476787339) (lf 7527046288075924013086) (lf 11476787339) (lf 11476787339)) (node (lf 93089501971846011145191444) (lf 1130538759688732742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 65426780905495) (lf 135805189939383)) (node (node (lf 99516339658901) (lf 138550143057966) (lf 99516339658901) (lf 99516339658901)) (node (lf 1466539) (lf 17181016076) (lf 1466539) (lf 1466539)) (lf 16980353229) (lf 3227941)) (node (node (lf 828746454143238280) (lf 131955757547606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 117111747289221) (lf 108862791794726) (lf 117111747289221) (lf 117111747289221)) (lf 7986798631) (lf 3309929))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (node (lf 11068532865973856059428) (lf 15570526312) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8707854109071898132620) (lf 1153055658313941062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 141303419363561)) (node (node (lf 112711552835717) (lf 112160789856286) (lf 112711552835717) (lf 112711552835717)) (node (lf 1499191) (lf 82472499068936) (lf 1499191) (lf 1499191)) (lf 5839167513) (lf 9445872513900345131228)) (node (node (lf 30238650343447) (lf 138550545711156) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953559221) (lf 135249460641806) (lf 12953559221) (lf 12953559221)) (lf 141302345474257) (lf 3424565)) (node (node (lf 990895282651873428) (lf 1130485978969063432) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1646665) (lf 114362363281476) (lf 1646665) (lf 1646665)) (lf 13282160193960349040712) (lf 3162487))) (node (node (node (lf 4764852231) (lf 8855211860285916020764) (lf 4764852231) (lf 4764852231)) (node (lf 16040452239) (lf 1130537657895387172) (lf 16040452239) (lf 16040452239)) (lf 131956429430988) (lf 16443662547)) (node (node (lf 95668115988618) (lf 100067101294636) (lf 95668115988618) (lf 95668115988618)) (node (lf 9076653869361651826838) (lf 7674674271766769500168) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1810643) (lf 3187075)) (node (node (lf 118207768879239) (lf 112163071557696) (lf 118207768879239) (lf 118207768879239)) (node (lf 4228309023) (lf 9003083042754686468110) (lf 4228309023) (lf 4228309023)) (lf 133056612319460) (lf 3547567)) (node (node (lf 55528894341157) (lf 1130484879725854732) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047094345) (lf 134154378182736) (lf 7047094345) (lf 7047094345)) (lf 1941613) (lf 3383707))) (node (node (node (lf 4899020805) (lf 109961632350236) (lf 4899020805) (lf 4899020805)) (node (lf 12282405043) (lf 1130533261190987832) (lf 12282405043) (lf 12282405043)) (lf 117112149942421) (lf 139104664330421)) (node (node (lf 14161436819) (lf 117659287601196) (lf 14161436819) (lf 14161436819)) (node (lf 12953526453) (lf 8781713103371979554824) (lf 12953526453) (lf 12953526453)) (lf 6510321741) (lf 3408145)) (node (node (lf 13745439023113) (lf 131954818023496) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926223028280) (lf 108861718052886) (lf 175926223028280) (lf 175926223028280)) (lf 16443613413) (lf 3539291)) (node (node (lf 127005875364007) (lf 1130538755930636302) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 8781713118765142343716) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 139104396091597) (lf 7895918115857467949080)))) (node (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 11745468587) (lf 1130534358420930582) (lf 11745468587) (lf 11745468587)) (node (lf 112713566560397) (lf 1153051260133146692) (lf 112713566560397) (lf 112713566560397)) (lf 131957436268718)) (node (node (lf 1155085) (lf 9297933719155262193694) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 1130538761970434152) (lf 99517816152213) (lf 99517816152213)) (lf 135804116164759) (lf 1112522164304265398)) (node (node (lf 117110136316053) (lf 9298167915131978907694) (lf 117110136316053) (lf 117110136316053)) (node (lf 2056347) (lf 82472901722126) (lf 2056347) (lf 2056347)) (lf 6510338135) (lf 3162407)) (node (node (lf 253979) (lf 138554572243056) (lf 253979) (lf 253979)) (node (lf 1026937276696404100) (lf 130853024677926) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 15638257863) (lf 3309933))) (node (node (node (lf 11074117765) (lf 9298122867041077215256) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 16509747227) (lf 11611185293) (lf 11611185293)) (node (lf 5436448841) (lf 9003083094431732973676) (lf 5436448841) (lf 5436448841)) (lf 141303419347153)) (node (node (lf 918828891447050372) (lf 1294366) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65424633258007) (lf 101164197019656) (lf 65424633258007) (lf 65424633258007)) (lf 6510256201) (lf 210014640521278)) (node (node (lf 47830836371475) (lf 7896107283534492270646) (lf 47830836371475) (lf 47830836371475)) (node (lf 12685058221) (lf 7674674275065304383502) (lf 12685058221) (lf 12685058221)) (lf 140752589668560) (lf 3211577)) (node (node (lf 10551816850382935736334) (lf 1130494775062216712) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 40136939708425) (lf 134153572876356) (lf 40136939708425) (lf 40136939708425)) (lf 132506789404873) (lf 3342711))) (node (node (node (lf 9597689991) (lf 95667980976156) (lf 9597689991) (lf 9597689991)) (node (lf 1433773) (lf 1130512369261789222) (lf 1433773) (lf 1433773)) (lf 16309199059) (lf 16309182643)) (node (node (lf 5435940873) (lf 109962706092076) (lf 5435940873) (lf 5435940873)) (node (lf 31339772813337) (lf 8560172030501967134728) (lf 31339772813337) (lf 31339772813337)) (lf 1827027) (lf 3293443)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (node (lf 516127) (lf 101165002326036) (lf 516127) (lf 516127)) (lf 7047258181) (lf 3162439)) (node (node (lf 12148121765) (lf 1130512367516958732) (lf 12148121765) (lf 12148121765)) (node (lf 114912455614661) (lf 134155988795496) (lf 114912455614661) (lf 114912455614661)) (lf 62129722466349) (lf 3506559))) (node (node (node (lf 110511187370119) (lf 8855355975473992138780) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308953267) (lf 1130512371275055172) (lf 16308953267) (lf 16308953267)) (lf 1098999269653364932) (lf 1135041812513849524)) (node (node (lf 46731190542357) (lf 9298239971626505338924) (lf 46731190542357) (lf 46731190542357)) (node (lf 864792845495992472) (lf 1153056753664835592) (lf 864792845495992472) (lf 864792845495992472)) (lf 8389369941) (lf 3277079)) (node (node (lf 1677910025) (lf 7896161338824648720460) (lf 1677910025) (lf 1677910025)) (node (lf 17248559293) (lf 135249997512726) (lf 17248559293) (lf 17248559293)) (lf 16443547813) (lf 3473761)) (node (node (lf 11208532105) (lf 1130504671472320532) (lf 11208532105) (lf 11208532105)) (node (lf 1486246156249423882) (lf 1153029269094957112) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 139104127393965) (lf 7084324427007554584600)))) (node (node (node (node (lf 4630585349) (lf 112160387203096) (lf 4630585349) (lf 4630585349)) (node (lf 15772016811) (lf 16845684774) (lf 15772016811) (lf 15772016811)) (node (lf 114912724033677) (lf 8560226107782356140102) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946257)) (node (node (lf 5167620109) (lf 7084369466302363254814) (lf 5167620109) (lf 5167620109)) (node (lf 134702859460757) (lf 1130538762373087342) (lf 134702859460757) (lf 134702859460757)) (lf 1108007568553951430) (lf 2056435)) (node (node (lf 117110136283269) (lf 105565196386356) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575901) (lf 91268994875406) (lf 4362575901) (lf 4362575901)) (lf 6376054815) (lf 3326247)) (node (node (lf 1269899) (lf 131955623329876) (lf 1269899) (lf 1269899)) (node (lf 12027736550504451858438) (lf 108863999754296) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 16040911015) (lf 3408241))) (node (node (node (lf 13221798021) (lf 6346391615862070296604) (lf 13221798021) (lf 13221798021)) (node (lf 8707709974640019669132) (lf 2097403) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510223433) (lf 17248952553)) (node (node (lf 2080497675) (lf 123155906297886) (lf 2080497675) (lf 2080497675)) (node (lf 101717107859607) (lf 127552476479496) (lf 101717107859607) (lf 101717107859607)) (lf 1549285556453179416) (lf 141304224555201)) (node (node (lf 84023517546408279848181766) (lf 112162400469046) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16980091053) (lf 8560172033800502018062) (lf 16980091053) (lf 16980091053)) (lf 942183) (lf 3506491)) (node (node (lf 122606218043535) (lf 936833943771676680) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528713) (lf 127556637229126) (lf 4899528713) (lf 4899528713)) (lf 1080992019110461640) (lf 3375485))) (node (node (node (lf 11208351879) (lf 7527091322972686172188) (lf 11208351879) (lf 11208351879)) (node (lf 1974447) (lf 1130534359494672422) (lf 1974447) (lf 1974447)) (lf 1089988771796639890) (lf 68727329169461)) (node (node (lf 149538950201352) (lf 8855355984270085161004) (lf 149538950201352) (lf 149538950201352)) (node (lf 1405158271937331224) (lf 8560181037701221892104) (lf 1405158271937331224) (lf 1405158271937331224)) (lf 1728715) (lf 3482023)) (node (node (lf 118209782145159) (lf 117660629778496) (lf 118209782145159) (lf 118209782145159)) (node (lf 12819292335) (lf 130851816718356) (lf 12819292335) (lf 12819292335)) (lf 7315693605) (lf 3391821)) (node (node (lf 1026919682631049348) (lf 1130538755796418572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455614601) (lf 134156391448686) (lf 114912455614601) (lf 114912455614601)) (lf 110016824881924623630630988) (lf 7526974227183351070744))) (node (node (node (lf 13490004101) (lf 131951865233436) (lf 13490004101) (lf 13490004101)) (node (lf 31339638579237) (lf 1130537660042870852) (lf 31339638579237) (lf 31339638579237)) (lf 9003002017000365523092) (lf 2023543)) (node (node (lf 83418980840614172431630340) (lf 7084369475098456277038) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1564861) (lf 9076473701182937939980) (lf 1564861) (lf 1564861)) (lf 8389369885) (lf 3490077)) (node (node (lf 3825410069) (lf 123158993305676) (lf 3825410069) (lf 3825410069)) (node (lf 11953940561512800755716) (lf 91270471270436) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 7449944167) (lf 3162467)) (node (node (lf 1515685) (lf 1130533258775068692) (lf 1515685) (lf 1515685)) (node (lf 128656552321162) (lf 8781713129760258621496) (lf 128656552321162) (lf 128656552321162)) (lf 9298240007368015970476) (lf 8855211858086892765208))))))
set_option maxRecDepth 524288 in
private def p22697 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x340954715807a0e4a368c0130022149c0654413811a104c05b406d80ca01b2367c52b0d72034662c877280db127466d406b8ad60e42020c045008e0124021806d00d6036436780d1177a2c945b78b8f049601042be86d08dab15640e846d183fa2efc00081f303f22e0c5cf85590da1010602081fd177e00040fc81f1173e07cc1628b83178a15642c086d18b621e2c3c686d10daa1c3439c81d105be08941158365178218ec13540d1808a011c02180410e2a281c58b8b6b0496169406883ad19aa149c1b081c48e2b0364023804300821c543b38b2717221dac5cd47678e2a01ac0368047008601043b58767172e16745bf83a907ae2e323b3c0410b4a07f466a8b9b058a2ca45968b2f0c6616041d4861507ae1714591876716551dae3b58b1f049e2e5a3b5c24d04962cb238ac0d900da025c0238043008200043b58b27172228ac12581fd19aa2f2415f81f30afe2e845c285590e2a16c45d7878b0da21c340e981d104fa0a14143822b16b62f3c5e580e5007a11d409485751a0232cc33e476b808e010c020876b163a202c0fe8b9b16512c7667a8b929017092c0fe8b288ed71b3c035806d008e010c020876b163a2c7c5bf80d1171a0f5c1d3815d0296202a58ec0410b4a2c745cdccd50b4a03440ae83ac8ed701ac03680470086010468a8b7f19de0f5c67f83a7172a120c30e85530b6a1e3436a876b098214a46898b9a9a2b092c2d28041163b0ea41eb8b230e2a07cc58e4d138c861142238c6330c2d11b6236847109d1344613b83189a1f14242174d0d8b2e0eaa685c26f05913426190836c8e6f33e439b4d058f761e2267bc37110f233c6050885099d703940b34a1d8f361ce2367c045008e010c02082af143a1b3c58b8b6b0496335250ec2af01b201b40238049008601040008bbd164a2e3c12581f10a8615242be859f0b3207cc5e18bbf1706156438a85b119d61e2c368870d03a208941158d0517811b3e06c806b00da011c02180411a122e4450e8b1f143e1b3c06880cd037e002c0488b7f171a0f5c1d483a70a8612541ca841b09d12dfe0208cf517262dfc5cb859d075a127467b858117311b3e6848047008203645c88043163e33d45c9806b00da093c5cb8b7f19de0f5c1d48cff0b422e543678b9896ff010467a8b930afe33dc1d685430a9216845cc8cf10802102c38a8b9516fe18ec11c85fc99ef010467a8b930aae120c24e8b9919e2100420585b119ee2e52684c2af01b2010c0208cd51a12092c5934d0980820abc66a85a5008e010c6848cef07ae0ea2684c2af008233540368043049a092c0fe81f3165a2ca438a8b1c9a0f11542744d05883a18ec2fe4d0387b233ca680c57108460e6267fc41d0c76113267ec5b119f733e43c5477f8af200fc1ca46cf8b0e154c2e085b10f121b3c3bf86830a811d4e3b8875299f31ef43864cf78f1a18ec36a844f0ed614a42604cf587ba33ce2cb83a89987039c18c4cbb80760a8409347158afe155c0008cc30b6202843c881d10db71b6c38a4095833e02523b3c40b19751c263cd876a8e031d9c38046e38e1214ac371877c99e3160465d4cef9646092c5c64ced8b4a0ea2675cbad19aa2e32674c0e502c1339e222853098a3141c6284ce5867a06ba671c11b02120052670c105022a005266fc54d0ce906be28681ae99bb142423c4cdb8b420eb266cccc70a55335e2d283ac998b06646624cd58b4a07c2661c57f19751ece0cc8cc28deb1e6c37a47958f661e52669c64d0ce53346282833b199f1a743594ccd8f7a1d42665c6fb0ee933263e18722998f1f043ba47678f9e1efa36ec6dd0ecd32f60cc8cbc998b1444661c333036133063a987710e25314e2888c52997f052c0c84cbd8a2632ca65dc0010aae0dfc65cc5b1196f1d443de878a996b066c0cf80ca99670d040d84cb18b8a17ea3e2c79d0c491cbe39787b90f8932be2ca85be995b15a433a854b0b7d32ae2a186929953152c2a68612994f150c2a286128f9b31243e447a18b361a4a3cec7cd0f9e1e7236fcc8d0baa1f1c31286df0f4132361948c8c994b31643df4ca385a232861878254993f02b40d84c9d8606095264dc3fb09d1326634e833f0bee1ad264bc6df0de2037264ac7470df71f0c37d46f3990a0da2370c74b01ba1b843794c93818e071a076c0ed038932463a3872d8f861cb2647c0f30cb611ea646c4ff0baa1aa2645c26f1913085c19b8318990f065427f81a4990b1f043a34c838672043c1b74c81836206b419c812698ff0bb40c84c7d89fe1a9a63dc117032531e60cd8149038931de2b485be98eb15d41cb4c738e1618663dd87168c2f185c2a48618819f033c00780d098e31f64637c3690e9b1b8c3a64c6d8d9e1dfc2a0472b8e561ae2635c2ed18d301d43eac14d03211cae3ea87a30e55319e072801498cb066c0e34c6388aa11ea3e0c7c30f8131860cb834906da06ec62fc74518bb1f3c3804c5b8fae1c1e3bd870698b31f3c3e64c5786da31563e687cf0e89314e0cc80b118a30cf40d84c4f8a3622da626c34718970c7c0ca836d013a1d2c0d38c498dc21bfa623c0dd188b1bec3e186ee86e3027404f88e0835f066408881ae86df06640d742f986e20be41b74c43832a13cc18f81a49883065c28d8349037130fe0408192987b0fe42144c399872265261dc2d9068a0dba61cc43912e9) (q (ReplayFast.packedGroup 6 0xa523bcc69d173506960ca81a4836f065c0db41bb832e06ea3b8c511193d069e0ca81a6834306540d041a3832a068a0dec197037906e60cb81b88edf0d8c64947638ef61de23a1c77b0ec51b663a186d887ef1dc41fb46d78ee21b5a3b0c7a30ec11bc63d186f08da71f0c36942fd8f860bf23afc7c30ebd1db63cd87b48c971e9c32545418f0e15023aec7850a811cf63c1854089971dbc26546d38eda132a1fbc75d07ed0bf639e82fc800f1b4c00346d78dae001a36cc6d9000d37962a685fa9b5b06646d64de38b3a0e926d7c04f1b5d361e02a8d869b370efc6cd4d3f8abe34fa696c0551a5902ee0cd80ba8d671a743594c5183323142078c19d01e1196634f8658835706640d541ad833206b20d9c1990365173635085cc8d631a7435846af8d3a1aba0e1c19b038507260cd81c88383066c0e046b58d3a1ad263ec32d18f91e062d0878099ab019c66a4c998a1e32626f0c5851b95377e20f83949bbb0c3c18582c89bb7115424f4dd9828200526e5c3c91b95375e2c28dc703cd36060728d809b8b0f246e24dd589060e9a6e9c0130165368e02d8d058b3a0ea238bc5830e2e34146a94c8b8ae2368a39fc35f19151bfe37f82fd0ef61cfa6e8c27d024d1c7e3a1871e8eaf133c24f47178e2e1d5c0f3839f055e120c0b34dcf8b361a42690cd210b5d373604880cc9b9700a46598cb71b891b3e28c86ce9b9334bc6e3cd210b6135de6bb85ae8ecb1f0c3b24dc58aae04f2375c0470b621bac6dd4dc3992a0d9a6e0c24b1a75335e0338cd69a9f03a4274447388e6353a6dfc24503c936f62aa85b08b9316146d542358b9208d23a7cdaf048a3612162c063058a1d3a6c6c56f1b1936ee00d817d00e536e6244839e9b6f02342744d9f80c20eb23dcc5551aa51bae3dc86ea8f7b1d4403947998932367a3c0c065093a0eaa306c60d0a821e643de878082e301440b84db58a1211ea6d9c5970f9f016c1d44481808e163c24047b18b0e17043458d970f611cd615987351a5d1cee3e7873b05f936462cb8d909b6319343484d99891236626d7c589073936662c88daf0f770ac46c34769805e020a25fc7570f761da425f43e18b2e0f841d444819a5e19143458d990e3d11f623e84cf090136a602a8da89b5f1d6c1cf4dad8a1a06b26d5c2b103cd368e01c8da29b5316343ad8d2e9b4f17042f04da589061a526bfc24101990ae615c8d6f1b0e1d6e6bf875a9b47109c1ca4da1884a105c2744d918ad636426cfc49309d108d61248235011e088a6cec1510321366e024858c9b331d0c3db4d978f7a1e042a047af8f761eba6cac0471a5f163c6974d938b8a17f26c8c3d90b7d363e00f83808c2b171430a4ceb830a33aa6bacd750bf1363632686ab0ce5362e24d84e89a471bec381421f843e0c623a8cd230ea1362600f84a69b0f16440f346978b22079c1cf82af09061a5a6c2c75b1afe07922c6c58d090e0e7a6c1c78f0b611e463c8871e9acf1cd46b3423b8b0a0ac46b38d211af508ce11d82330631360614e81269aff1dc438e4d7d847a109c05b4d7b8aa616c26bcc5b11aef34543c44d758a9a19ca253c56108c60e02252c4a509ae129a676c06719d935ce22a84a2827b11941c04003808a04f400180729ae30ae46b347918e861e442d64d6f8b1a123c1cf4d6d9aa601243c786e980e60b3e3b886e8859b0b3418482ce9ad70acc0f38d210b6535a600481629acf161402881e682e3038c0b882b103ce04f438d86f78f361bda156c06107510aa61568301055135962808d638a4614c26b0c14b0a4e128a6afc1110a1a11ea5abc4450ced05a60c0817d16ad05960b4801102c935766ae8b5702f22d526aec17f02e62db26adc0e5024119f632f88828cef140429846038cfa151c33b45ff8c0615142ff4d598d7614d26abc4fb0142281c2ee82310f8e1c963d187249aab1b1429b4d538b0616c26a8c57903bd353e23784e89a9b02240594d4b8c9a19d26a4c64d1a8f15d433a41c7860a0bfc29281c69a8b15e40ef8107023a005405383989a870d7c1634d4181ca058a395c72b048d1ee63a187908e471ee43914cb18ae232c269fc0230456074269ec0e5024d34ee04480cc9a7302240644d37811202da69ac69d0d8d1a6632a827a8d2b1a542a586988f731f0c3e840ed833603b42744109821234d23a7c5a303e114e62808503073114de29c84cd0a6d1d0617e874f0e811cce3e987b90e6534d6286836e9a670b0425041b1833206c2698c5250a610a5614a81208433086400a4d2f8566079a696c591073934ae02a839e9a531c443d6c79b0f59349e13783189a4b1864372470d8e1a348e3de86e69a4318643c44d1f8eae1eec3724d1d8022004c0654a0394e60a145014d1b80660e5a68cc54f0d3e194c27441d59982075268bc34706d134563dd87569a13016404146a5864e1a9267fc5930b7d33be34f864f09d1336e1428559004e074a659c557079216c263cc0510562079439ac2dd0e2e1eec39a4b9b8cde1ac25c8c0e5024502ee0a58527039102e605c800b01752e3e21d80dc96ff0d8463c4b6b8a120e14215412f832e0d3c09781b896b70d1c6844b1d8cd619942a74a0786561774354480b864213c428b876b8a561d9e1b687790ef61d2a0e2c19b03891ce60ca846703491ace28786b282571a7435886b30c9a15bc2a74125824a) (ReplayFast.packedGroup 6 0x3c0e02b8cb49e0313fc19686a89dff317c1b540ff8e4a1d22003c00701fd347e0bb84891a3d3bce2b8803307ca3bca77ec19d033e00cc00a4cdf99be17ea769c03b1da53bee2418efa9bdb0b3c3c78dec9df701241cf4ef9854204a277bc5711de53bd62c085b09de710741ca4ef180923bbe0c080729ddb06740cf80149dd715243004ee98c3a16b2772cee51a7d3b9e20583cd06fd3b9638982cf00813b8e1a4836a8ef3142c19d87788bdb028c0d345e38bc617b42a7436989e20da2770c50d01220224274830703613b7e2798e5e9dbb32f401a8eaa9db705540ad80149db3111c2f7850f08aa0e142db8477187a2c7276bc519032a13cc3694ed588aa11e2769c2a11d7119b6333866d0a9d3b461b0852702ba0712767c54b0a8619e2766c3f307da165c1d64ecb89e6364a764c36102920702763c5270296070a762c52702960712761c4f31b26332c29545b78b6e0e841f54ec1815a06ca75fc4df09b2128a6c9c329013a069a315c62b1b253af61a086b0837b0d5c0de4e638a26398a755c5131d553aee18e8e909d7315dc0ef4ead8a263ab275bc1111b593a6619c8e989d6b07a41664eb3822211e2758c14f03213abe2838c829d5b043c755c34106dd3aa662a86b69d4f084c3c24ea5866a1afc5bd4ea3866a333a750c32f05e20dea74fc6071d3b0d5c29086b89d37044c00a4e99821e06aa71ec56f1c7a17f274bc4fb0d5103a6074865308bd06f662d81bc9d2b140472b4e938aee15cc35a4e91842608c2731c341199d281e27d8a068bd717ac2098e629d1f0d040d7472f8cbe1cba746c5230a693a2e2b78d929d1307b46a1479f86961ada3afc3270cbe1a9a312c7c50c4a131c3af879e9cdb0cfc7364e878c0e1ae2742c571072d3a0e33f812d05990da61b48e81990a1aa2399c7330d6d39fe2838c5106de00d4052810100291cbe193872f0d4d39b62828e6c9cfb15d41ca4e7b88b203c2736c6bb1cd939e617a8075032139de65e8513047a333a73ac455094139ce2da842e854f045c1534e718c0e1f12737c44d0a6d39b62f88cce8f8b1f1435c475f8ebe1032735c52516fd39a61ab86b71ccf316c0dd4e658b420e92731ccef0cf1398634489a29cbf03d40d2472f8e5e0a4a4cfc11d06dd25be4b784bb133d39762ee888a9cb7141c3844e598d121ada72bc5230a651f1e2d087ce8ec31f1c3b0840c9cab11ec23b8e53807a324a2fcc54d0bf13946096867f0595393e28387b29c9b141c0d84b8f80ca0e9a5bdc35905d60dea565c0a1018606ec5c78ab38de21c12558cb7b156601540298ab095672dec565805115652dee022804700922dea68fc047077e16440398d1f073d392e0c18d409c93386c1438736998300ac70d8cc1094d06a601a8129033206a42744c6780ba319a723c59103c91ca6073827a8083010403942478b0a011c39881e704da0d3417e8729048d39160308d049b8b007c0c087bd8f7a129a3a8c01b1b761d446e24e438b0a16c2720c585196538fe24183a49c7b153433c473b84c6077a390c73b0e4208c2212c039084a0e52714c5791c5138ee38681d29ba315946e84e398a4e3192328c65104f538de01a8475002a0e6405381289c6b287416e4e3380720e4a24dc49b075938c62bc803f073138be00f80729c5b186c29d4e2b8a9a151433c437586ea0c6214dc0e50536049a714c03f072d389e20784e89b070b3c6c14e25848a1cc26a2cd450165388e1eb8dde82df05bc039439d8afe18841ce4e218ad60f8c6ef4d99807a36626efc0391bbd35de2b58d769a07019c6814e1b850e386a70fc06519e538762b2837e9c27165c7094e1b8ac6074a70cc3f90b99385e13782ca8e6f1cdc16e4e158b160792709c3dd055935de1ec8394873b35dc1ce45ab8b560dfa708c057011235fa014c029050a074a6d5c0511b55382601583b51c12074a702ce050f15383e26684a29c1b045c6314e0b828a03c2704ccf90f16354a3aac4d70a6104f60158565027a0a1436dc7550db6074a6c5c4951b150b861428cdb0e6e0b82317c5930c5d12fe6dc8489097d381e2c28cfd99b6156467e4e0599f2074a1f0c05b07c1380e08783390a220dba6e8c02b0702074c2308dd08e6316140f242bb85fa1cc415d4433808e36ea216c42d09a210ca6bfc59100aa18646bf81e49c03160c3c48d15073936e60298db89bff09bc1514dfd89161a2a6fdc475073137e62a485f89bef022c11145ab996e16aa6fac8390966268a6f9c5110e1113062c68487098137c628286ae8b9301442e44def8a0211e26bcc583073a155c6bc4ded8aae16c26f5c2af1bad37a62ab8dd68217042c078475985fe0b42384c33306dd13063ac87090981379e13880f08c5f18bc2df4dc988f2137c21545b589b214c22d9c395072615d423d453b8b6a14ec2d94d9988ea31d26c2c05b074d35b64b68139127135ae1fd8094948f291c52484e899470d7c6514d5798ba06e267fc583073932a62ab85ae8eb71d6c6c34c9f9b0a34b2649c571072932066538cfe973732a46e747c386c21eee2928c648deb141c0d640078dea001a1d5c5a507551a5e02a86968e7313cc39c47b98b0a35aa3dac3c11ad91e9e0cc8c808f4716146e4474f8b121d3a3cdc0470e691e1e02a8d988f0b0cac6ab4783877a1ee2240c2b309010ae602a82b88ef701543dd429581ce))) (q (ReplayFast.packedGroup 6 0x3a7405e9018a03b02040c746e18dc20be280dcba1179e0a1c5c250198c0a095280bc64d0d2540562cb854e9fb30d847ec501383d2328a806c32d2019404613a8f2899bf15bc66f442d888e10b2807cfe909be2daa806c6fb0f82321c1448c7ca0170a3463e5009864a13e407d81a49f9713fc07d872e9e8b00bc0904e979f961f3474b434f869e3d12803c5430ce940160a0827a81d703ac13d429186ce324414850038ad219d2800c3df09413ffe7f186ca9ffb107c5ce4ffb863a08ba7fcc00902453fde0078009016d3fd6290835703713fce19d866f0a161ad2792c3571e493c1e1ab8f069fe30e3c08f8cdc88ff142421884df08fd3ec61b58c5f1f6125f62ee897c9fdf08740538d6a9fdb0d141b34205840a0aa27f5c4551fd30e1466e4fe798e21ae2733ce9d06ae148473345fb8ae617ea10fc6a1043d3f9622a8509070a11da0acc15902a6005215bc3510a423c7c15b81b89ebf1a7c7af4fa5806a00dc1544d078a12341a7a3c009019939467d287428233144419c8118956711742744743863a0db2393c52106ae317462c8e508e4309bc7a340db9566036a264c02f0245103611887210e4e13243a1840c9fc7143c2f786b49f033e041184fe186960db20b0c05d02c13f7e29381c89fbb101470e4fdb86ba31927ecc52702ba07227ebc5a10d253e167c28f2a8c4b10f41aa86070c49311662280e081ef13e407b4fd58a2632f411e86b49fa713e418f80f781ee06927e8c14d1d113f3e4e889b09f9b0c241bd4f958cfe04b47ca4fcb865a108a7e4c32d190d3e4e1ab85211f263a727e3c26f058d3ede04b8fb69f8b071402e8c649f87316472c4fc1805a020a7dfc0c3154d3ef62ca86929f77117c2744fb98a3e0d5c72c81391f25316e1a98c5a9f6f31247254fb580b2059a7a4c02f0551316e3038f5d18b63a723e5cf490f953ece28e8e869e5f14347974fb18a4204ba694cd290cc53ebe19086a69f5b34d451f41a19b8606827d5c6cb17553e8618f8fa09f53045c1544fa785ce3c427d2c0ff1d753e8e7bd84229f43370c2114f9f8cde3d2a623c09f188d31860618c60847f0c2c11f46b38bde1aca7cec31f08453e6e26784a09f33015c02e818a9f2f053c1d184a49f2b3c7c7c9cc5b0371394678f8e5103713e4626784df08613e3e51e8a3f0e7d3dbe3e68e4a9ebb14847ae4dd9828e376264bc0b11edd1c1664b87049f1b050473d4f8b86a606ea644c19d04e232227c4c4ff065a3e140d24f73818e3dca08cc1191d813e1e06183530f093e163e68c7c9f073aec7c0c7250df93dfe74c8f7d98ca02247ac4f7b992a0db27bccc5f06d910b61c2842c9eef317c0dd4f7587f63d62187c30f06060a927b9c0c5002903b60e280ed02cd23762ea88dc9ee309c400a4f418a120e147a084769edf14440d94f6d812202242154f6b822e3d2a7b4c3f907f6088a7b3c36f03623d9601a80b69ec706c41b780351a6d3d8664a82f89ebf09cc18c4f5d818606ea7adceff025d3d660e28c6500ba03327abc03907313d5600981669ea714445e9842103613d46329854e9e9f113c5e94f4d870a10a27a5c38508f93cbe08e81b29c331434797421b84363862379c3450de51e1628f81ba85f70c8450387850f960bec7a4c74d06d93d1e1b08318933f0ce44cf4f4582723d0e28f81b89e83137c2144e978ba63a5a795c4ff1b25323664684ff0f9a364a78bc30f047d184608783390365183e30786110a9d2b2e1a98aca9ce30d547384e378aea38da6a2c03f1a893c161dd8f169de316147824ee183323b821b4c32106d13bbe0238eee9dcb0efc778402380463b923a8c3c90ea10e761dd839c9c1315947044de9879237a26bcc3b51af13a1e1aa8e869deb155477a4eb388aa3aca734c5211cd139de19f8e769cbf0c9472f404180320102219c3d5086538960238e249afb00e46be45ed865217b278fc5211e5539661a88e589c970cb478f4dc180be370270ec02b1c39391e02a8e468ebf13dc3af4d898796362224dc59d093535be02c8e4a933f14344cf405380a635ba79fc35d0f751a9637986a48ee306643b8476f83361dba79ec333035d039e14c80e69bf715d46fd4ebd8a263af21d5c0670755354601f8d509e730d5c62e8c591e713cee1ae8ec49e73148479581b90cfe04b42514f3789de10e429545ed89fa17b279ac5250a653cce27e836b192a17b2798c1b11dba02da797c36f036202246714f2d823606ca795c3570d6d3ca60f48d429cb3147472c4f27863a0d9a792c52118ba31640dc82b50d6d108e27e84229cff0cf473f408783762acc06f4021867206ba003c0870042001a791c51f026206e2790c0d10d6d3c7e27f81a69e3b17dc3594423813e069a20ac415084613a278dc01d0ab21ed2073c0e70ca11cc602387309ba3333467c8dd09bf700f46fd4db387ce36ca78cc02b0aca0e02099c131026622826bac59d0c25278e2b78d7493a3274406989e29e2f01541ce4f1580120ea2690cd2103c93bde1588dd6993f015464f474f80aa1d3a0e8c02b0aca0742374c3e31ded00a6014817b0dd21c4a64fc591193d00a62b280289e27155c1bf462d87ae18b266cccd90d5118b620e877e8c2b0de4362459f8c5a167c12686149e2305440c64f0f88ea3be2786c64108993c2e63981d09e13093c0674f078a4206ea782c5530b5d) (q (ReplayFast.packedGroup 6 0xae61018201138626dc4d785730a7a1dec4e3859d137a0ef415c453d9ae218643c4871b0eda0acc2c285ad0a7a37f23bdc6a10d3a186c30e89c50bf708e42fd45739ae218643c4858504021a8434f90bb1376155c2d6861b0a9e15cc4e2861d0c26271a001c20306260c3416382010d3e000c3bd8fd713951dee35084e5062e136c269877b14b62834531804502ea168468c90bb0aee29545308a8715611dee023877b0afa168454b8a190b9205d438e8619059e1e241ea90ce95630f34717477b808e1a8434f90bb0a9e15442bb877b15624334860869aa19b3bdc50c50c18d3e136c270869309452ac63bd8a1314f62a540ba801f0f792a1e3738ccd1b111dee1ea83cb14f5000e1018313061a0b1c10090cd21764324558869f00061a4c4e540038ef6000c860477b8d3e1a4c50c4003856205d4001877b0b922a1a001c69f0e361c7437b82cf000601cc241801f0d362a02860c69f218143361008ab104060c4c18682c70afa433452d89b7141a295c53183c121a61b9468a8da5073d434e0ba83c1008201cc4e9801b046e27d47698a6121a336f43c48d151b7143362be82011562080c866859b152e272c50c8a8f078217240ba871d0c320b3c3c490cf808201cc6de89df00362a8411b8ed3140943361018313061a0b1c2d384db09c24312774c5531dd1432e5298a0f14d20ae453a50c9a19226ec1df8a76a1930ecc1e589bca18f1a7c7de50c589421a52516c3cf1459430e1de8a28a1831a4c53150bf8b42127434d4d358a6234d285ec5430d2142ee350869f0af2153a535ca6f1de629aa85cca8714f60edc4e1509b866a426a85bc57518c542d62ab83b51aa50a5e14b87289a43161469046cf8c0e1b3a859c3490a361daa66cc32b0baa336239cc6fb0f821ce463e50b18a4a0d740e241d58aca0752857c4991cc914fe29f8662a14342843cb50ad80ae020a695c5911a5516262c48c6ca1570a1c60750a99ef6310a754c34b0a3a3aa4836504ba0961e7a853c51b0a56034478f50a589be134423b50a38a4639d2850c75307053c8628c8f20a13f142423b41d583aa0e0a7fcc0111ff14276197907d06f51a9618d85d50d49426e35f86b098c7140463150999f92348c0dc42a784de0b9c1535097864217547408742a12b0cd435e86b2a127165c1d25091864a0692847c74d05f13f5619f8fd49f3f045c7cf4ee5803a3b92808c2ed20213e360828f8ca11b140479a4edf864a3b7a24dc0650935422e00e8b848e2f015438b4cd989e2336247fc35111fd23be40084b311dd42261528d990545421e19586a6913f396444f4e0b8206382a3e6c7cd140d42161a48f22a107018c6a04f8b81863e2a059c00f001202ca57cc42715f1088611085cca1030c7c3b5507f86761ad2825d04b0fad3c86790852aa0fb0c2417f82a4a0f714641a5876aa0f3004c00680b6a0ef102c58350758a261ad2839c34b0d9d3cbe19c8f2e82171164085472183361c82838c5f11fe541be18f81a6a0db0c847f04fa59f4a34da705c45d1c1541ae3bf83910e2a15d41544f318a2632f40448f30a0d315a42b682a4a0cf15ac1cb42bd86a20af2399c68912bd0af639982bca0cb0c7c18e8850a0c73354107506189e613bc2768872a0bf22ec25588bc9e670ca47994fbb867619b435a44298a1e10a2138c271062609cc7dd505d88f211ec3388394a0b70bcc08b8c3e907f027c41f4d6d896235b2085c2710215382e1388e0a9dd7150c775505986920db281fc4f109e613bc43d496da07e12cc25e896c910b13c427984ed1109415e4a988d30bda21aa82ac31f06422232829c6fb0bd941466fd82a49eaf15c41c84af98ae23d5a429c31f063a0c844294aa595f22a9458380d315792a9606a80d715492be65938af901b22a9a827c0a1013a2112826c0511ded266e0c181c49063266c41a84ab10614106820895e9d4f3a9c457504b8ec614aa824c54b0a8619ca3e5c3210f963eba823c7f1097222ea822c81709722572821ceff03754106255895ca07f20d4258881c933712cc25c899aa07b12cc4af4f55801e3d5281dc011001204a2748c5ed192a1d0a391ce910e463a1a745cebd1d16398a0a6c14d03da0b3281cc5770ce93ace2868eb28053007c01450378a1a06c20d5c05d02c505862b981de819303240b040ab815604340d54f4780163d1a065c00b0012032a064c013002203227a8cf5109d13e5675581011f2a3b22128c25105a106b6288810d035940460a19010a06b0c8416a875f190a345a819c14f00ae064264bc33d192d3cb6286833d01563cb2622c09f188a108a818c0c3010d3d761aa8f5ca05f149c6b9429386360a4a0d6c0ad03593e5676e8f729eeb0c843544d198b423462794c4d91ee925f60058013024d23d630b85a691e30d7c0f483570a423ca47ca82c885fb0d64174837a845f332417e8281045d237646e898111ea175c4d348dd91e2174c46e48f192fa23c278ec33f1e39402e19f8318990f402c64350298a1210c4814842ea05b15d433c502b802600440665029870a114274bc32d1d2d409e32b845d04f53ec61ab8fb0a04b09dc1644fe786963f9a811c3df01053e8e7628694827f004c00680b482770c7c7d14005827e001409d429184da0b541484e5fa0121f343af4dc385b6370c72f5021a01a31ba80fc2750595406662e8c591e0e) (ReplayFast.packedGroup 6 0x64c2308ef882df080402a89bd0b0a1a7c72087890c3234bc0f389cb055e42fa02ad0b5076a01547004053807e014c0248d791449014e01f8a210006014c52a804702de365430c878907aa16143dc8d7b0c3617ec53e416f94ee1a7c54082b5093a16843c085510d360ebc6f5405380062884029837f079a155c0ec82cf0f1e390c0b741d9803e000c510805306fe07640b7c69f14ae05bc531437f879a155c2c085b10f161e2466686191b2a36245304053879a155c00f86a10d3e1a742bb839d0b0216c43c587890f1e333430c82cf1b1e0dfc6ca8461080219ec0ed81d7054218044fa8a5d02f6014c03989d3008634dc4f3439d8aee0f342ab86a109ca1a7c18b84db09a61a741cf854f1a3215f42d8878b0f1e33341678d8f073a0f0623082a10cf50e7e1e685570d3e1a7452b8e430f1633346c784610ce50e765318a05008e05ec55842b58d42139418b84db09a62a0468c8a76807f288415a839f0b3600fc1e0839d0ae6006438e85530aaa2a6c37b8eee8e3b00640c087b48b3700fc23a87908ae715cc85d869d0aa615544ee8a9b046e109c775457394420ad41cf803f073a0f042b98e42873b0f0402490bb0e3a00644e982371aa23b4c53085550f061e2468a8d9b14c6166c52f8daf073a279c52c841f1f491c760c0878d0f6a08e42aa8ed314c100fe1e08049007e27d400d8dbb0f1a1bde16785fb0f1e38b201fc181078201241cd90bb0b52080401f83f10e3a0f0400d86f713f6322c6d489ff140a154c2cd8f05140100fe0c083c1217600fc3b6801b0dee08dc20f8da91a6e28144f0859b0e9e28023c8c5790d3e1a74339478d94ba06042a987b48edb0f04024871d80e614f437246f78032006c4e745738f1214f668a8d2c873f0ad41008a21136e015410090bb0afa0ef46d489cb0b36271c3bd853b0f12186468a8d87073e0abc6d24481807e3c3a15ad0bb0afa15e41008a210d42139418b84db061a134c18982b5136e26f468c859d0592272c4e382b30ef627341be8943217615f410082650c72354476989c504fa26b4774817f1c6a1e321bec9cb1392155432289490b5a097c3c589010c12365a15ad0bb0d3a120415a8a89047217ec775863b084e2a1406c89d6856b120451082b5217615e41be86a109ca0c5c26d84d30d3a346429e82390bf63544775863904fa109c37b857315451bde4d780d913a515ce023879b00e21ee229eca5d0eda2f72240ca21056a000c29e90bb0b3a136c2bc84d30d42139418b8d1900ca154c2be85730902287a2b9c553217615f45318a9f008e0f540c08d7b1a421e3c12282cf13de10cc0208a050ae6277a29ec55314420ad485d857d0006295c2408a8f0b362a2c29e87890f1e18641678e2513d601741ea8181086601044fc89d70ae708dc0448d448a7b42ec2be855309022a3c2cd8ee9151512063c88d94856b42ec30d85fb056a295c54480470aa61874545859b09022a3a15ad0bb0af21a84272831709b6134c68c859d056a2a7c30e8bdc856b42ec2ce82b51532297c2a9804709030f543d142b58af20df430e8621135e2a4c6ca8e230e3a276c167801903b30f54777417184ba185a0b7c49d0b421a42001c201061a0c4c1638203000626e45298a6d141e011c2c2816f14ea076415a8a6702e21e3c1678177156105c634f8ca90c3617ec3d0817114dd0ad610089b9040629b40ec80470d42139418b84db09a615e468c8a691c020ad215ccd1519fd0ad626d84d30d42139418b85791a3229a410089b9040629b434f869d0f0629cc15a81d720710ad626d84d30d42139418b85791a3229a476989f70036347a0ecc3cd0782299c53485a1217505be10080031372294c0238a0f040629b46b8871d0c320b3c3c481d907aa3bd45398ed313ee006c0b741d98406000c5368a53141e35c430c87890b0a08044dc8265047229bc0ec83c114d214f47748a7083b3154c5298a0f1ae218643c4867f0b0a432c2d7853d02e3187453840538032154c773400588160dfa001c20304021a8434f80030cfe0ae40298a5b1426011c159858f1b2a05d438d871d0dee0b3c15a8a7b003e01cc1d790b90f3609f40b8848103b200142a744819d72077c54a85431c7e12020b8c009007627f46ea8170856b080c52d8d950e3a0b3c38d86f702ea0acc33f90bb000a354413e879a800b080c132823704ae276402083af01a627b447a80cf00c206d41d384830009014e0018313061a0b1c02985730bf628445068a5d056a18744a44a118ae6160415c8d950c321e2477485fb146515ce2c082b90c3609942b9853b0b5a0f4c1e683c10aa626bc5088a790c862a0a508cd5104fa270e0c0879a935f296452a8a570c5a29722b9c7890f1a1e3c30c8a1d059e36545068045056a05d416e8ab104fa354452a405380060ae4189830d058e15cc0298a5f0c622992029c0530edb011c1ea87b88ae7014c2fd876d0aa628542b98a5c8edb16042d687890c321db46ca89c314bd1db63b680470f451db650682b51291014e2c0861b0bf61db452e8a0d14be154c4e185b10f12345402989ae93870f044d7c53d14ad1db630d85fb0b02011c69786190f1215cc50b8a151af60f0429e8a108bf71a8434e85fa8ae7011c69786190f121c74167858102ea1e6c13e83d50f4601cc0208d7b0aa2005c0ef8239046e276a29ec6a11ae9)))) (q (q (ReplayFast.packedGroup 6 0x8ee0198392807f00fc4b4405181ca060c0178dd0807f00fc11d8050856315fc67d8ee884770f541de8ced03f626f2028c03f0b5215cc001820f09a6139451f80510c8618e413282df0ae600fc16e823b060e10bc2bb85b3056115de01982b0860f0c1c269802d06de353211dca6904750b7e51f803f00a20b74318861b0006286c50f8a3513ca156453742dd8c8628b2158ca1f13e23784512423b9412287c510823b14650a2616a8fec837b1f1c250405389b613840de90c480a300fc2b98a3f00a628841588a6900a20a244f842b58c06352423c42b1943e28841588a0885131a740bf828905c10ac634e81790562172438d8a1d05be0a261b286c480a3000c18383131486290402882a31b3229a45228a0b0aae0f248264051800629042c28a430d3e1a740288a0b14d227cc6e5828880a3000c34f869d056201446f482899a8e2912029c03f0ae6000c27284db09a613844c78053148629042c282dd051229a450582b100a217246f48ef70c3229141e783bd0f122e1452385ad056a3bcc526861d14950b760018a4314820b7450581790562359a16ec003149e0c4c18382a509a61384534847b13e6119c495405380060c4c1838573054a014c5348289124215cc189869d09a628fc0298a69051200fc0018307054a0f3c362892f125a0974131836f11fa233442d86070dbd014e2b9803f147e014c51082dd131e287c8268a0885bb016c26d830d0aee10d415a81c507920b745298a7114ce283c535858500a23ba43c5878919f2186469f81e513aa09041228d3913d10b7650f8a090b0a05e41588dab0e36186450e878905ba27dc1438ef3153a3ba454d457789b6134c34e85310d85014e2b9803f218628a45108a1f0f0e282201fca31041628c451f8573007e26e431f80030d3e0c1c186869d062607f402989c9200631dc15185950b2e366416490c90b35014e4db8003136a26e4350869f060e0c34189865b050e0a9402989cb0b2a1e04490854f0ad64322029c67f05660b2448d403f946215cc0fe80030e1a014c2bb803f149d014e00183cb077e291453b8a48807f000c52080471486139426d84d309c23714522856b007e291c6d4805314a11c36518857303fa0074501857714ae1e04530879b14ea1c34531479b803a295c3c08a611442060452a82870f3529865398a6115423bbc6928d948f030c341898781058e431a52aca611982295453bc56b007d295e510801d14ee2a3452b870d9c361c347774a77803a012477286e70dca33e468a8e1b0b1a29840298aa08aef28c451f863f0ae61a7c34e900318ee1b1413e857704ba0e02501ca03077e28a2501ca31147e18fc6c883cb144927de533828714fd160616c8fb08513000c2c08a43149e0a244f9458194060a1c14689f6898301241df84c08ae728fc2b9858094df09140268d208b0328fc1bc8580931f000c2ac8555149d16ce26984e10b6524264848607131d0e061c0890494db16543484a69805e299602c8a5f8306020a52ec349063e13cc7bd81a693bf0b6c4ef4a5b88aa11da52ccb5b18be3d7250cc4430ed5285e57c902d0d6928560068d6894270d840a482e71c2d0dae18d82db06d5284618f867a93f70d644fd4a0d85c6342a502c5191d0d28061aa86ce93ff2e645f08245165d27f628c89aa93f70b8c70b49f986ae3c8a4fac5191ce1101e1b081c4880b101c2028b0893df0d243a149ed9e362e2a4f5c34706d9279e5d79077179527861a4831f06d9277e8428c5f1dc52776279831f2165276e829877493b317bc73149d785c60dea4e9c3532061273e28585f18d7a17c475149cd8d7a1de24e3c3410365271664a81a4938709bc17189bb86b20b1a4d7c1d7055126b621d876a935710ec29549378a321e7a47ac4dd0a651f3665a8fce8f73148c24f47a98a4612823d1c35d1c711e8629285070a651e461b18ec48f1b13341b7477b8b1636aa3b6c3bf07aa0f2c601475b87660ef456b41d5805607523a7c3c915bd1c766398e1a8def1f342f6469b86c6071233dc34b06d510262048bb28ce7196c0798f888c27025c7b78f00808b011430946158ab216ba309c01d02ea01ca300c66f054d17ee7358fa2800b1574002446588ca2dbc2458bc488cb12242438b7688c711945ac846316c111962338465176d16c623c8e7d08f5168e282909a8b37136c270849f136e272c4de82b3090e24da2c0c4db09a634d22bbc5930b2a166454f8a711386297a2b9c69d0c861852253c0471a41127612087308783129c65b8cb2873f174c2ea88e0809f013c67f4005804a0012029c59500a505ee0bc84be8037012400d817b00e50e76350869f0a9d0e06303896686ff198c63687a886fb170430e85e0856b1a842ce86330c25000e0f9800285371a7c0f1c5a30d21000e0ff800283b300ec14d41bd8d3e3f5a0b7c557079a363a029c69f0d221a4c24182af00a5000e00182031461015629081bc80a71d6c695403f8d421a7c80a40039442000c100830d062600fc02989b7137616142ab8055137a05bc000804d135601b416489cb0566076472185ad075e1dec72289c683b308044e585570b0a1a7c34e878b0f12333430c87af03c609040ec84830d1619141e48dcb13920e044d6857707810766032855704020c1c26983ad0b3a271c3bd8b8f1a7606c406683af06fa002c0098f550702) (q (ReplayFast.packedGroup 6 0x2e2430a878f059e035c59781f917520604022804116ee18c4586428b88660a041eb8bd1075e006c0c081f3049a2e2466a8559003a0abc7248be50b3e2f7431180230a762c343c5878f19f20b3c0e9804504fa2ddc0728e368503006c01e8d9917ca1554140828b05762b141a68b89003a386c67c878b05ba3a145ee8a6117c20f546a98bc500ce341216ec34d17120a0400d8d9917ca0aec562801d1c3633e43c587110f5a0a1c23083d505b90d3615d8ac50516006c6cc8be50502155401e8e290efe11846768bc507aa06042c184bf0f6a20745bb8019020a045c0318b0d002a02a46a842bb83f60a2e5cc801b050200f414583d5077a0f3c5628bc517a2016c7798a5717ba2f8453087890c32172452f8b7685170a042d4801b1b322e642c28be50aaa00f46de904d0f1e2ddc167828b14ca2b12145c2d3003601a40c0820f008220747148b0d022e08dc6a8428197521eac5d48285175218b400d8d9917ca155451b8585040e2b1400e80471c86375c3c587890f1e33e430c82cf0daa074c0f2807305020a2c1a6821302ee0aea316c20707aa2b1220bcbd1027a16aa158cbd1027a16ba00dc01b17521eac20b8bd900362ea415c82b1158a0f545b185590c5a1bac5cc462d803610ce0fc8ba885731614142c1f91731006e00d8bc5082e2f641588ac507aa2d8c15c8b89060e33f41428b990afe0abc5f0824d19a90ae620b8bd905622b1400d8bc507aa2d8c0f98b990b0a10cc167878f1b7a35ec29d8be517ba186c11c862d17a218845f48be10d5632c200dcb6305622b1420b8bd907aa01243c38ba900360ae43724787882e2f645b182b1158a1e1c3d5c1ff17111e1e0be8f1a856308045c482b1082e2f645b181fb040e2e647038ba88563105c5ec8b63077a0f3c5e28bd11de6295c5ee8be1040e2ea41588cda8da31e543d545af81ae2cba20bc4170a7b082c56244a780d216aa20bc417165e116603480d3161a38842d54417882e017c5cc82470849105e20b842584062e2220bcb63082e07f45cc4417882e2f14709803917a1105e1058ac5004e00e45e88e21161a05f41df804700e6008c3728bdd1afe002c374424784162b1400e805d00c22ddc68f8bc4845334b45e24039827a2f641058ac5003a0f4402380390dca03640398a6f161900e609e8bd904162b1401c83d9178a0f4429e4039827a2f641058ac507a20074023856b147228ec06c8b0d007202242128397072a005420b845909d21b446868bc51afe1b945378072827b1e1c58680891afa2f743118229158a0f3c02b80390b0a15642d7878b0f1233e430c8e11178a0f6c04182071752336c6d5813c84531e1c58680891afa2f743118559017a28dc00e83d31de2129c3c58789048233e430c86d503a608a411382471e0a2f140308d3a8f0f1e1c06c8ac48f0f16142ac805714e22f141dd8a730102081c5d4878719fa2ddc5b180e50e2d29ce0198083040e2ea42c2878719fa04f2538c03300ae16142ac83db0106081c5d483cf19fa413409ecb6303062dda028c557040e08040fd8ba917122e64826813d1c822ddc5b180510f1529be0be817716c618c45bb4a6b80120e9a533c34120e9298e17586948f7b007c1e587bc82cf0034004816694170d243a18a0b212d289618f87450e8e317437d8c4102e60692148c31b0521277e2848a2488571444215475b8636277a2a9c3bf0eb50df62a9837c94c315fc7744a5b8a362b2a506c359141918062808a5a8bd30cec30041d9830a0762027c3bb009d15ce20c8572843717a410d4a5787be368a117c323045d03b67e280ec94ab120c6b64291868a0a42188c3471ca109c618882708cb309dc32c4a5386823d4c7314a518222325a527c69d20152776629826a85270b54136829281ab0c7c1a4851b13ba0db406a8f76949b146c51484430dc5292e2798c4a94930c7c8544423864a108a523c29d05ed29166238f9c94670d7c16846cf88861b3a47ac65b1465135626a88f49487112c6984a4189e23eba519c0f318c528c628c86b8945b13c43e549c78a26271a514c51b1f1528962238f4c8c3f1ae430f852a943f140c7394a1d890e2f1a50dc6fb0f8240346438b80942309b47e54a0f86961d7c642836a8e6f0c946e14285850a336c0bf873694171d142618d5694131b2c6674a03a0321d124fbc179155d27ce3378e0c93e3110c47349e9888620aa4eac82b0872207a4e5c443116927263ad8ad2937b003c00480b493733bfc0dc49b7868e3a424dac3630f7526be2b48cd2925f0ccc2838e4d125e0dba4c7cc651f8a3862497d0b10c623cfa495c09d1f023b2a490c3211d020db247ec117135d046e1a0851302363b023d7c31f138a28423cdcc5d18811e0629287bb18ce071238dc6fb0f823f2464786a68e1b00740238f0b03cd19562ca86550a9d1b7e70d86450e161ebc34546a180fa01dc00a4631811200d463345c798ca0bfc0d845c59ec2364a2d9c5050a4a0d041b78e4d1dba1eec0e2808918cd16b603083a68b3b17142ce854e8b572f4459780d71589001e7e480071c9510ae1c380ad0855166e2918dda8817155c2bf861d081616aa2bbc03915f20e642ba86b48ae7171c04683fe8a7f0f1c7ee43078b0a011c2ac801d060e079c29f807305ae3814721453f8ab2360a183c5850ab2371a16fc23d1a6d0b762aa853f1b79) (ReplayFast.packedGroup 6 0x338c20d45c98112062c7cc802d0029171e29384550a1a06640e18c650b8e3b6c1868db6837f084c0df45af8a4e1e8c1ae8cbd1d5616ae31881c48b3f11740aa81071bcd16467cc81c08b0b0d8c7b981c0804707a4011458399c636b22bfc3410a2615dc4e3803d1bf60e642b88a668acb140c22485308ab3141435f85328aaf1f0437d8fc911ea31f22aac5231ae514fe6708015071e11e229ec66f193114ee2458f1e8a6b00fc27444bf874a0e9c2a180090729129e25085a10559127628286bb0a6512062a283fe88130abc20444598d2a0012219ca6b072510966b1853708471414362441b87163b5220bc209040e0fca204c6950d120012142c385050a196c7a090a50b9e184c5b544058cb61aa42e78f4087b714942838534878330f42a7434d8896358a183c3211dc50b7e2458ea885bb140c67342cf87f6338215fc65b1fc90aee1978d268573242c06188b48563196c843428d84860a2e6658422850b14247c48c7d01e61f247db8dc8850717942a742818c4e1e7474e427f86421bcc7d7424d849a0b5c16c891e849b202416a8816827b141435a4123824604f20acc52502b207120f3c02b03cd091e627852a848713bc4fe422986823cc2113c31d20f5048600a8121024e029481b41ff84da1cba0fcc309194107de2438bc283eb1d2c3b1874518b20d2c28c84f10c3e01020f9c28d1a52074a0f3cf190aca1b6a0ecc9df09be3fa20e8c44b0a6d06fe1aa872a82f7141c6b1416fa0fa266c154412f825e317c61d413d880a2c0a051c0a31f0617b2091c9e7080a102206cc3550d9d032628d8c608047316462e8521004606e202fc44319b101462838d310c861e82027c5231ac6190c29940438d8a2f8a020c4f11241008e7418f1e803b143c35a401980ca0eb2002c00517b200645dc83c9003a2b140118bc5009200645dc80051af22f62011c01917720074562801f000a2f64011857d0b0a15fc15c8b9917c22ea412680670b3e060466a83ad03e62f747688b891e122cbc0218ab10dce0b3c6668cf90f1e3c4c0e885d70a75008e00c8bb9000a2f642ab8dc7000a2f6400c8bb9003a2b1400f83c117ca013c597806100a2017c586804102da06040bb817d17522ddc5b18023053a07e40728b990e62079c12082af019a033c675800b037e12540938ee11ab5017e00e8ac5000a2f646e08d3b093a2e62028c019177200146f68bd8809f00145ec801917720074562801f07822f942ab804f02de11846c1801d158a00145ec80191772010c3a88b6301a62ac4586816d030205dc01a8ba91b022dda027c00517b200645dc8557197100e63c681c480531aac4f14023808e0a1200ec019177200140288bd8803715342fe40058a7a00141048ba8800b10940fe8b99008e00645dc801f0aca006c0148b63003a1b9c3728ccd19f234540e881d31c3609fc141802317a200147098228800b2f942b4822500322ee470e84011e32345430c81fd1732159451b8b2f007218ac5ee8005044e17445868ff719ea2f142c88e471a5631b412184530e82192a01ccb9917c227fc70a402380322ee470e840101b214fc5868bdd006a0b7c2d7401d83fa2e6400c8bb90036007c777401b80320f2c5dc401980362f6400c853c8037006c5c48019158a0a041f28bd1003a2f1401187891a2a013c597813d03f62e62011c01b1712156414083af003a354c5e2401b85020064562801b00462f9423a8dfb1da60a8462980810249008e14083af003a2f142c1802321a22dda011c019158a008c0fb8b98804700645628281003603940c1802317ca155402c83af003a1c5c5e2402388ea32ea00ec019158a36cc1ed828117b1006600e8b890032080c5ec401d80322f6400e8bc507b2340c5cc8023048e33ca011cb2f003211645ec401d803a017c5cc401d803600645ec83bf024600742b5803d147228ec68f859116ee00e45e88e2107c61ba42078b0d072e2f74239855f1a7e08ac011870b0e1a05b430c82af01a6391c5978241037e032201cc01d0071048e00e801b00322f642b5803d1aee0e545e283e317a2017c5cc80399a3e2ddc06b8b2f00ba00e202fc01903fa2f62022c563003a3b941438e3a8033006c14083af00322e640228bc50b06017c6fd8be502462e2478d8783030205dc3c48ba916ee345403182bf1df633aa091c05f050200645cc8045178a160c1d7828b03ea38c40318ba908c205ec5bb405f80322e6403481230516017c2d5412385020ebc00d841f083a2c345ee81231712008c0b6817705762dda091c41b083e0a041c28019173201a400d803d051607d4008806303221e9c091401985020ebc00d8585003207fc37386e519f2345416e838505620f5c20f841d178a2c345ee8db91a7e2ddc0ec8b888563006415887aa85bb07fc167878f05020ebc00d8dfb17ca155472141ff808e0a041d78069003607fc5c4801d00e605b420b83d7178a05dc5bb82bb1bf62f9470087828577039401e8385083e106c3d38b9083ff07fc00cc281075e006c5d4830717120aec00c8b0d046e35447698be50aaa41345bb8631094e107c718899f01710aee2c28281075e006c37282cf0c321e3c2e48dbd16ee2f940728dfb1da6314c240401980320ebc777404580ce0112145c045178a10cc0c08f1b03e62e22022c281075e006c1eb8bd105162f842bf862103e6))) (q (ReplayFast.packedGroup 6 0x28de18d8a36954329e44c84a1b865a286a4dcc349137124ae194892a821304244ba4a9f812a0052084c43b02112a5616c8a94953b174c7ba47618556173c78b44c78e2e281c2ee84c70ec12a6e25c8882821325d44ac8a9b09de089c08488ca953713bc08489590a3214ac3be874d11d21d0e1a38742952f28044734a95863e3fb2549c7750df6415a547cedb03852a362778f2084430ff41104a8b94f209aa01bc1df007600dc4e34a898b2e127a4ebc35913ad2a1e0198398950b030c5934a838186243253aca7509491b5e51c890c817f030405f86d6950333840c94a7f899e133425041a39a46068a53ec547195529ee48685b3116d29e6131810894ef181c4864a7588b61a4a538c45514e629c40414a73806600bc23c4a7180b2016c73a4a6f89e213cc4464a6d858a1282491c43b124529ae67687c705990ad615a847a9483110c4ca46998632290434c84a294cb064c6fd83ee94c3387c24f4a5f82d22ab40bf8ab694bb150c6fc4a5789c6290239cc7390e05294e0ce8cc2949f26f47e04a4b89e213bc41347ed81861fb2520c4e1204e0c6251dc99f208928e606188b6946f0c9c192886c94670f541e48ad494230d2477f8a288543427c1508cdc93ff14a47a74109821225624f9c50b13e5255e221895693fb14a43654671822e3faa2e3c6710b8d27d622a849f00ca35ca4f3c85701aa226a084c26502120c7c2798995088641ea3c5c4430f15278e2cb84a493b7110c4fa49b5888610ec43b499b8a1e3eea438c43b10e1263e4c58e5f1331042608488808ce73f943398fea92a313cc276887c929f10fc4b4491f8a32412a253c14b0a4e129c6b0491b887e110c4b3490b89e613bc43c440b8066324a012c0250792102a47fc19d156523ee019803d031523d616a8a1084330864054801491e30cf41b74561986a30cc5b48c0b08d2158432281f28bcf179c7158a66913b02441ff424d913a093449948db8e5614aa44ec24d1139057e0af81570029202661c8808913b203c16d891a90eb0b644a2484d923e259432f895c903b110c21d895090131b347a747b586961dcc3be8f2518dd1eb62678e0e8f57150c2ca839907dd086610c80148f470d2c1b5470d86960d5447f45c7871a427a10cc2191ad5167e18d8288861b053c3864121829e128402d818a821304240908959061a14364cf879c861b0d5c629830d0efa1d34286454984ea293a286c92906d620b2090c10918a6048464184cf099a0c3479c877282430cf40d78c53024212a627684ef12f10486090810912b20d5c6298529061a1dcc3be8c5d0e9a28a473b836d0d96096c18d88fa861b090c4ba412182122564629872b090604844cc430780b6408a090c51b20e614ac3b987750efa1f043a68c591e3e29047ba83070c8a156c79287b0821322dc2cf87a31da2149c629833d03321154286899f02123cb42e3898f1dc20dbc0908c67061a018427484a907fe15342a486928f47167c3cec82d0f1f12e44c54787864213c483d41558a4e0d8c63281c502aa3dca396c43b129d167e62985290b3e186c22187868b3f314c2cf88a7118622bc21d84ef13fa1df43a6872d04b6226a396cb5b20f6231c18d8ead1139167e19e81af18a63b141a1859f0e56262c27689590e5a24a475689988e5b146418d876a8e5710ec4ba459f8a521a8c3638ec702960cf40d7872b0b3e043c2e48e988e57262c351860317ce197c4944729829e39e2386c14500291b8e0a2810103191b6600a86a11d61171e79685c68d07018400a46618f8e35ca2d9c51b0dc628a22a0c27714d9006e073872914ce151c00d446b8a9a1524348442d83d20bb481242cf83de28ca0d0c2db01ea068215bc445070a0fb2148c46b14cd0a3e1b185b2839f33bc81641cd885a277c0ec80b3059d04d605c870d161d03f618d834b06da1d1462c8f1f18ba3fd43a3872d01fa19840e7829081fb316474e85870d0604d40e6854101fa1b620e6c32318b23a742c38c5d0d063c9415b8135051e07340e7872a8f1b0d2c525478b863e13cc83d47898d96294a3c3c44f0f071b2c5e940398282040401c41a7864a069a3aec5471bc91d46281852d088a14d23a0c5cf1f211cf617f8f7c88d7196c23540ab867a02aa382c7051b4d1cc60568cc48e5f32943af43f787ee1d72395c6d70eb91c5e278852b198e281a388cd231d951c3638680a1013e2132386c8db013a21d22ecc5c10b0e19142ec860c8d3f1a7c68847058f2a1cf2006c00d072d1bce19e81588dd7374c0b141238246279a374c3e308ed1a960bb8b78898b1c14783436786720562058c5f3016210b2117c321068e0d9c3a390970baa084c35284c5045d1b9e7b98fee8db70a144b646d185b23d6a331cda70da2198a202c4050d4d032619080c881ab035452e46d593f6420c50646cf86c626d40e281411ee505662838e4d06de00d41b0815901121eea2f8c5130be10036006845e8d6b0d2c62b8e868d5314942ac464b84de0b94478462d8ee63cda0fac1f520d918ae4ed8f36870f0e1c7664627868e04ea2d5c35d0a4e16ac3d14591835a029c0568dd90b2107262938edb03910a4e648829280471d0c01187448c47107c2bf46218a261a740cc842f09d21174056461f99de153a30ac14f197a02b605380ad0029184e2b4856714cd17f60d782ff1d891746286815b1db6) (q (ReplayFast.packedGroup 6 0x146c7c587030df60ac4278882f097a1c144b5811d1fd50ac628d8f8b0e061f0437d81090a12115484a8a790b6610fc158811d0e0a1c6c44042b188aa3fac6da896b056223523c9c7930a52033c36180c316611e4e0848529019e1e74504891b08a22a121e0c109208e0f043f847418c0e22d239ccab310411c9627787088e2f33545364709887616ca37fc32d0e71012e4ac86fd121a2a8428d804b11d11bf610988b68cd32acc419465795661fba324c4390e2d178e44a8847136e22ba0d2ca8b1321012e18e8c60800f012c00381a48b8f0b9c0a8868f059a169425245b7a12a2aca1e0c509070a11547f285b70b8e19a42f183c08427084c486454b8a96401a0dfc607037d09ee32b827a8427084c49445ab9e8e42b211cc2f30471157e7258f01012e1d02234c839100232343f342ab92be12c44a6421384260aac234895909e60364134899488d3157c23442398cde3fcc11c8fa88abf22041ae8c83099a3dfa234c86b067206bc2348a79208111a67018339035e3a642348ec720810da634488628427084c155895906d220b21bfc22d02110da61978ab3110208b45514329940a2222116c5110e1216ac0d8421386d20aac3ee8213212a2562109c40110fa2a844c887e304260ca41aa85190c3613cc765809d0dfe1be437e892b18b21c9435b8a31045a161c32486090abe31b43c985df1f0a0dfc41647e38ff623ac25c84bd0fc6239243ec4b3096212ac41788291036214e22382848fbb13cc3ee8853097212cc25e887d0cde26447f2896890a713cc3ee84b9096612f44c8885310fb03644c4485389e603644cb867312cd1f8e33988d48fbb27a4500882a8ed710fc76145ed92261024480450f8bda1ff21a3c4ab10f90c4627884ab09621f8c20287dc85572434494831115420aac1a38ead0ed6143c3314783888621fa287c66f1932143a3b5d0710cc712ac4c5450f8cde2a8428b8c39121614ac3be874d05f20b4c47e434786220d1c1554369956620b21a3ca7906ca14a41a382d1089e1e0a168c50f0bee0b421a3d07110610c4615583111d5a214c1a390650e56242c331876b13e60da2429c2ab06223ab419d834720ca198c4f9866f1f3e26447f1891b0a2e1dac25884f310dd1a1e47684b711ad0c4615586870f3a3fcc79785cf012e0c44474468790a604244c88517068e1a1a429c3650a52202c331c9510cc62202405c33b0cde3ffc3bc468795662004412831d09de26b2234cf471a6d0aae343880b1906133419c81af1d32043c701834706ca14a44cc8a2d0cb63df418482ab0d8e262c7188b6508d22eea405c687068e214c5508999145a202c32d843f087612ac4b489751ed6262a429c34710a60db43a386fb0e0a23a479588808e0b23e4765888c8d0f14344408687154229e428b831f09e60d1c313876b086a12cc418896d104a0a1441e468789e6198e62688e88c8f1a24790460d89e60c7c50c460b869613c43c384ab08760c8428b836d0f9601043a28c590ab63aa435c86810cc50da628b8990868b1704382427f8a320d1419084f106d23fb413f8fe70ab61d142e08c59126e1914343860c86ff191c28c86b90972182c1bf42bd8a4204e434482bc8a7f142429f4b2f8286407a574c34909fe425a3acc3010eb12b5e18080f094672b5c5198b2e95af0f0c1e783d115ad2ab65aa817715592b7657483bd15b92e6601e8394971301940b1429d83220a740c5410584ea041473d4a8f8a4e2a3a5c0c30f04a928263378fe485a30cec50442538632094c168499b8bea266a07fc2130e8603fc7fd40378682144c749803696ef129c763441b802a338420d4b6f85e630fa081c1031d352dae2898c831d1e398c71e8ebc96d31c041a742818c0e0a023f6c7ed1009203e344880e8fb70c9c19687da83bb077400a4625887a18925b1cd231f152d6e280847a8e370cb438d4b5989fe312a391c303043a3d9a261c0a10bae130c39146259ce2130e2618624965f302c1e58ae8906b20d4593c409101d152610b835f0a9127263b689c8961f181c40240e386922482003c0e3000d158e1a5813a83e7158c0f94b0d9a46415a515c44f14552c0e1718dfe959708744654ac584b62522529ca53024d2ace0848aa389662642399c73312651e0e61c8782952f110c76148df9b26237a084c10912e9296e4ea852a944b10ec38b49ff99c6271a449c8930bba23123cdc1e9041d04263cd85290876042436589fe8213097408448cb86be349a3cdc25f021105fe18f817f144a3b8c37c81790f3505fe621831f144a05fc77147778bae397237fc1950dfe364a2d7ca5b11d104260848974898f30e42d94109887616bc08487770142246427784c68eef042453c88ca821304242d78ab30eed225e40084b911d91dde53c84ef0a32280429587750f8216cc44b8527152e13bc29587770de20284551483f814220fa559c2690211225e4628a0711251fc645584bd0fe1172e2e583fe90771ffc503883a8ba7174c2eb889694db29b424f4aa381ba02f47ed45af887616ba53dc7e10bda1fea2d7c10909de2a8c2d78a7a954729e4084826915452ac604f8cf0954713bc28c852b0eea2ac437d8aa295631dd437d84ef140221fc2f688e6954721542f688c88b97172c18c441b8a16106a512c4f3144910b61af842c8c2b051430a42bb86b20aea204c4830811) (ReplayFast.packedGroup 6 0x2b401c82130636018481984a505a619fc6388936807306b401c81410dce376201cc3630b0a0714080803909ae2b5a00dcebd14ce18e400d41898cbe2f9a087c007119903fe0c48f3b021e03fc2868954831303fc3318986821f220c07fc0ff0956264479d895881ff220407f821301f60d2c52440ff9102043c0a480ff20121be462c89370cfe012a087c4ed01fe03ec3d782d5128903fe1a584ed000e312c466404b85da3ad2010ce5918aa167a003c68703120084003868704fa043c025821301fe211c46386f70bbe22ba010c687023a0084343866f000e09f408e8117021e012c28b8213121a03fc258847d108e22ac1c285e3115e229c31589cd118503fe13e8657000f03fc0e58a6f000d072e343818980420472003c27d021e012c0e580ff121a001c4cc832b0a2e1b34630886a800f09f4087804b096203fc4868353023a1a1c08b84610a2e05b40c48006839703fc343827d023a3cf4087804b14de0cbc4868353022e118428b816d03960a9c32d80070d9a223484387011f0d001e47c8851065a001c63e41cb9e7a072c3668880839729bc25886d10313235c32d87091e96238207fc27d021e24341a98687009604743378ff30bd2173c0c4802109620ca4254874301fe1d140e58c5d1f520d3c169886312723ccc7cf893e895304742f48483055624cc7cf8b0d069d0ca613e810f0096047434385e91f7223420d9d06518c1062613e811d05e21a1c4e68f3d0bd2043c4868353022e012c28b84a903721c0c62e87070df61dcc3eb818909e60ca20c4c687139a09f408e8f3d021e012c28b8189036614aa366c7111f0d1a1e13e810f0cc6012a32bc10f042622522efc5df0962231c42988aa8bbf145c3b640078f7e1f2462e8c490372317400381ba83cf079c0dc44a9825a407452a410f84be043a0d9cecb0f0506264f8852a821f04743f2810f0a520974366905b10290466258886e821f062408c905f03121ce408c81b306ca1f9408e82f3021e195a0d9c11903121f7a08cc25f0951043e705810f0672046428881b3014e02b418687ea895312a40c489910c96177a254c687023a1ce408783390312382c179864b0fd20c742548511036602b40a787ea895312a41ab851b0f6a28644a447b58f6a30e412347eb80ea063a3f4c7390d0e146c3f4825d12c2017c4b24687823a1ce40878b6f0d0d1fa6756811c8fcb0474756873991d2062439c88b68fbf0974453476d952e230a39cc25f1102035439c825d10d51ce637f825d12c11bfe28d8a968da3214447c88d116d231f2334c83f209e223a32bc8af118e229c17d88948c9304e44dc45dfa0be12ac7dc89468a1f09bc7e8810308d3067c56542a981722a920f7c72b044d06261b1811d08d209bc0a48a1305ce3f446a181ef1d8a2dfc76484d7018a040c0c480f10b0a00c46d882a888d30d8c08e8ec508d114361a584f3189623b2234c991078310244a2411d82fe09f42d7811d0a5211a41e082591f5a1cfc12d89d5145511a608e8a7904fa16bc29484691f5a0f0439f8a3d04b6047429486cd0a7a20c21e0c11d02fe2c9c550417f823a12cc550411d82fe04241e08ab311de0474412883d0dee267c3f3411d87820474263c7790c723fca1e0c17f021220c213fd06d04fe3c943a2417f905a1434263811d20ca177c259827d0b5e0f0428d817f06921b4428743c1878222f2263c4c71476131c25984b9097a14a4435895d12be2534405867312c9143e325886287831fc422383c0898f1f7c08e41e798be27ba08ec5df03ce04745598a4b0c92145c28787750efa1f043a686570cd2131c37f89ef10062a743fc466983ce04745598a4b0bbe192428787750f821dcc62e8657069e19a4137827d0b5e0d7c17187268cd320343fa8a071021195e3f587f3140e1fa2324cab30212195c41086690ffa20dc28d86488a1f145c52d411d83ce042408e846984fa09742d743af82121ce428787e48543150c2a2899a83cf1e744cf846104fa1db43bc84691322115440a83af070a2eec15081e7171506ae68e81aa8edb1e7413e85af0a5209743fb474f89662c9a2a9c9c90eda154c3a748158a52114448d8bd283b7076c7a447f790161b1a2efc5df0fdf12cc4164469896611a23f1c5b90b7a153a3efc27d04c216ba3eeca9b0fcd1e4e53a84a08e0b08746b545df905a09f42d789910212055425c8705131515762ae85c12142177a382c4551fe11bfe41d88228db71bfc21a8483107a1b6c3f3446988d220f237fc5170a5613c441e46fd865e275a338cb7906f22db22d7c82d0966012a188c3110fbd131e40a87f700be206208ec5290d960472025c04b132104763bc88308097012c486821314f216bc45b404b898e047448686fd009625d453c8e03212a19c422a8509110213cc37f871b0e0628a237fc51b16c61c12338ce03212a22044cc87dd1315131e08e86fd121a131c33886ff207e27cc83046ff94f2146c7c585b3149a1c0c4da86fb11bd19c6109890d0dfa047426385290fc61bfc33886c3019e246c22880c316951bfe53c88850f261fbc1a9851b149a0ae40dd87030dfe1bec76588f68fc71bf408e890d098e27cc4a887e28fdf29344c447e3949a26523eec6ff14511e4e3c185b2898f320c70184eb098d047608e86fc856319cc4b4411d809624341098793121a1e74084909514f2))))) (q (q (q (ReplayFast.packedGroup 6 0x70a0f7cab3104a07bc53d42df86361ad2165cab310490a9e192877520421df2145c14b0315015e02b853e85130b9c287427b89061cca13cc33306fd08b6199822c833b06742a4417f82da05fa10ec27d0b5d03be077827a83e716843d54027804e07ca0ffc9fd1e3906c61c29091034e03cc04b82a71e9615bc0d840418df61f0413c403991d200e40ff828b0a361cac761403983fe00e410e804105124254223828513310a9e7a58fe908ae19d2144c99503fe1bfc14542798abe1c6a10ec969051607fc28d876a83ff010401c8f3d110107ae21a8284835b1a843ea8014807300e4474405f8886262201cc98b007209a4020403983d613b40208007043a0ccc01c851b04f2017c5128983125a14440d68cc509560dbc053899101e6040436c82d305d607fc4a4427984f2266201cc0390082087415381eb20be0bd412e86e311360a2475342a784f20a9a149c74111310a260d68cc5014e1b6213cc04104d2265413c804109da29340874279800e00e402081eb043a24a4191905f05ea020412e81911136185426188ae843b2654145851b152e22020f5c4b712d1043e12e890c80832564020821d0a3613bc08789ab06360d243b3410f83d6043a020c1eb0082238210ec21d03d709e427781ea84ff054463f4279808225d2123c2930511089e255897283d710ec1134041808225620a1c2ed0f35010602088e881e324a43af898a80830a2c07889ef0e8a31746208143090601020a1c2df132103c614581430a2214a40f580f113320d041658ccf0d960c7428d8c610377097c48640f1851627bc3a28c5d188204b40f58c59126e19fc75f828b0a360d244f7874518ba06ec05e8c41025a1d2c3b1831d18c2050c2888039000e262c4cc890d09da12dc12383411fde28644b48435132a3e5c21585ef0c4232f400a842909ae04040788279142d07ae4c889ef03d61d12020c3490082176c18e89ef0e8a28b428d805f18b2318449b8a3104fe19143d8432989e2231a165c1111d66109c4e3424789da091a153c039118d050e1538958820b050c08241e38876078a153c88101aa0a2e01c88b680af067c02b423589e613bc422421d807222520f7c6f903d7317462c853b1fe9077e16a8648839b04a40ce8d4e838333dc58941b19f22337205dc1492009015e28484e907f614fa01cc039039a015c01c89910a4e052c6b985fd017606c40e0843b0e5a21c43c688d8838340fc33f85190a56247c54941b180ae00e44c881c10177015c01c80070a52264476380bb03be1154293814b0942129c03080cd03623f941fd808919be40a20d8c0bb08aa149c0a584a10a12129c03080cd070a111c7b640bb88aa149c0a584a106c602ec2538061018a06c20efc4550a4e052c2508d730b42066c34e8d0707f22c747f2909f094e10547ef82ff0039073679d89908383149c0a58d7308aa12840cd869d0a161e640e08fd9020a129c030809108350706293814b1ae6066c22a84a10a161a743cc85a10d2615341ff80911d8d00e601c80571d6e06bc1808f8d05fe04440e0803900ae3cf40ef81cd021d077e02b80391e7a3a3c0ef8eb7035e0c047c682ff02221cac0f581c1829207020f5c00703d6256411380210f0e13bc4a041eb92462474113878709de249a0e0c5c90381077e02b8039035e0c047c68eb705fe04442c841cd91a600844684039839a00e439541cd83be073401c8007119a0a3447041e3851614aa0efc851039b145c7618880807300e402b81df03c607ac21a843f03de23ac2f781cd11ad07be14288d483d7078c27981df0072145c02b80070a561dcc3ba8c590df61f040f581ef064a42440d380f3012e396410e8f010d4e173c468865b05d611fc6a88a1a843b425447c41ef807207ac130821283d7078c27981df000e2334192907b11a5078e42881df8072145c02b81df212a22047618435087e2664142896883bf00e402b81df086a10fc440878d129a073414285ef12c9077e28b8ec303be13c4113886a83bf00e428b8ec300ae22342f781cd02310586010886281ff111c202403980ae14a401c80ff1d1e3cf440440ff807202e4294844f187222041b88b068073015c07f8f3d007209aa07fc1ef06ba120c02b819b000e14a41e0814916fe3b2417584d909b6077c1098f471a9a40a40b080ff046a0cd42fa85e516f60c6434f854f0d5607ac1668655041e0204228891b203503fe17586c30eba03fc18082cb03c60b1a0f7c1ef0812145c2418529043a052476486cb16f212242458bc7000a16846cf421d92862a5c46741ef83de102402b852910c205245bf810509ae1b2c40a8fe9022a161413541ef86ba102402b852903de3ca44308ec91e8e353481485cf1112276c42b41ef8812015c43181df82922dfc764810509ae031c062853e836333847f440ff85ea0dea02bc0571315006e01c836303361a7475585131f2a0d040808f67043a0c64328801a80af015c0d8821301fe12ac4c88f3b0a521b1c0038603031213b44b281ef11f103fe07f805704523b1c15341cb9cb225120d8c791054d015e07f816d000e14a428881ad0072072c15385271e763b1c0a58ec51da240ac17f81b1015a015c03086c70f2612942a1859503be2f6c56389ed178d0a9e2558990839712ac4c88f3b12b203fc25589911d8a0d0c76381ad197a029c6ec8eab0202) (q (ReplayFast.packedGroup 6 0x1bec806874d036219ec15540f181b2145c279805f03c60d2c1468985054e236a06ac0d501e24114418878d14f2225a078c66301b1035602f87dd068e0362064c0c90132098406a80f11542046c279851902123b7c37d8775148214aa084c51902121ffc4f48ec28213146454b87fa81e3146406a80c900be026424184b31bea1f9c54b82591001035606380c982120464064831b0a321a8c04c824d05ee19ec7f3812b0e8e186c37d874f132203c42f78ba50f3a3b640ad815501aa046a0adc4610802005c1c7855d1739032601c80d90042017c04c816109e60324562413586a21a242218f208233042408c824d208a056c09541198072036453c827b08b1042609a811b09e6146404c895906961cdc0ae811913220424768817f1db2035606a87f082ff13cc4f49080823313cc1a5873709060a343c68825023223ba0aec83101aa3b44823415b8656205a09ac0390236026409a811904b60d2c27985191872420209ac03900be026408c81e2825714a417b8faa8237017c440411984b607fa078cab300be036455083ae818f10a404c405f80be03c40bf892880bf03c45598099026a143406381b30a321e8c3a2874718b21f043cf867f00be13c47d784b30cb62644817845502b6338c6da405f80be2662063c15d116d017e04c80f1156604d428c87a30e8a31643cf867f0a1a046c08c899100be06cc76d902e80bf017c0788ab30a1a04644c88ed902ba05b43f8405f80be057409a80f1156602640d385190f461d143a58c590ec61e7c33f80c7025606cc0e484bd03b2246c3c3897083b3149c2e88d72839302640788ab3036604d428c87a30e8a31643cf867f097a0324278902f0ba225aa0d9c0c51fdd04ae28c89cb065214aa063c1a700be04d41b280f11566066404c85290d3a046c063813501e22acc0ae83650a52272c3c440c786c6149c68386cb07f6398c0e48419018d046625980f080bf04d407884b900be26240fa898c80bf03c409a84b9034e05740bf8ab302da02641b288b30a4e046402f812a834f2a8c078415d82ba069612f809882bb03c428d813505b60c6c771874518b20d2482180bd137204b41b2817f013214a43658fe70f3e181433f816d1756404c17b413592b2097404c412b8a22066429486cb05ee093475e8e6317fa3b3c2b78e2b0822187a08ccfd902ba0d041af8511033214a43658ebd1cc638ac76785f5025619e413b82510d3d03c6078882c81ff102445040d1914a227c068824281e300e412b809881b32a8401c409981322432064c519069611fa04cc0c901e203642db809901f712cc4c884bd156605b43ce88810562266206cc0d90133032404c80f1156608b455140f181e203245598099042603ec25984bd132204644ac831b0f461d1c3e0899912d213c407f41199db225a207dc78f019103c606484b30349032641680c90072099c07880d9910213cc06c8994819303c41aa85190132084c13e811910261f8406484f3051a312c8408a49103e1fec21f80f301f617cc0ec881a8233256401c8aa10132084c261874b0ec612c4121851906aa1d1462c86b70d721d1c37d84ed12ea220427990811492069c242843501e6025c76b900f07ea0e042f98d0e81e306cc09a882d013209e44c8821304fa00e479e81190ee61dd462c87c1140a03c44ca85f1133104d609a81b3888e20b209ac82d0212264404c8213089e04643be874d0986256208cc243044d032641582df100d02c642288410876191a04cc8b70a36143409a80b1019202644878119154226440848855119219cc3b58904823312cc4024099836602c40648a290e0e1f5c28d83530d7218240618e690b0e1c0c3e08725043a065c340811909e216cc2598485086a1f6c3698099062104662868135016203245148c5d0ee61c9408c84b30db5046655988268193243401c8aa1016204d4286851b032e12dc1a98a290e4a030c38187070fae39a435c86850d0218244cc84f1090a1b4c1fa8099019217cc4ef811881331f0437d80988193032401c8267085502c648680b103672a844c88a290e061f040848039026a143441684bd133213c44749087057e25a2058c0b100721fba058c50d03663cf425b872509620b2c0588968836704d4629872512a629644c241358a1a12dc19681b303de2a8409a89e7120507be25389cf212a00e40f744a790ae035448141b3865a12dc253850f036604d635e9095021204d2287c4a700720cb425b850f212a07ba287c32d094e06ce28d81b312b1129e196850d0a3612dc4e7907112b2318406a831b10b50cb648684b70a1a129c392832d0b6e4254412432d896e1434253821d105a25641968928894f1c9428d8039094e3cf4838842b124a0fde18d8c608133392c63e8f010132156c1fb450d89da00e43ce44ed8cc62a8225bc4b7116d130e18d89ea896f2434254cc5b1329129e528803888ff0c6c50c41dd866e0b9c234828904de37fc7e881dc88fb212430688c480831dd41c28040889f339401c444798a600e2063c0c713fd078e08489910a2e242c43581e312a507ae28b84f1096214ac0f589688857254c39288a68853096401c4427921e030c45c441b8b320b32195cab3065640f2202c369110d0dfe02c8162869f0d3c4a24371888610ec456432d86360b6c50840fb81ea03ec414432b9db212f44a643259bb2) (ReplayFast.packedGroup 6 0x1dc01089911ac6034409e84211ece021429185cf1d5603240c282d303321a7476e80971d1e10d417680b1068625644a28975131624a445b88e909ea0c8c136840d0dc2085406080fc81ab18a484787a481a301dc32d8eab019203cc1768959125223a44a28323048d032601c8507004226442918d63093a064406486150899032665e8edd1d56040436c808d1d1e144c34e81990322362c1f8862307dd031e20f8e32816341e405b808b0d3101de03b8021132200e43948e7e8157148c299834d0d8901de01c850700422644027803900ee141c01089910a460266362853280ef00844c880391cfe0cf428380ab18a606bc6288d630a4639b42bb85e70d3a003c0108991033211341ff8f97074601dc0f983ef0c263d42010c02100973abc01c4021804224a2020c4f7212d00de29286ce8047060c16340218042097402040218082097c01c802300961a8c36289590f42008419380368097008c01c804b018e01041478099004300844504099863600de28f80368097008c01c8041048209ec4b28933051e3a3c136851d1cb2229c4ae82bd0fa604e422986dd092212b464f403783be2512011c039008200dc01186a30d8a180c0c4898a806f141c74781110d8a14cc26b84791abe15d46a4842d0ce9008e01c8e6b116e256401c809912b20c6c020835f0072008c726830303d2012a011c959008200dc47c82ed004500de01b803881330c6c020835f042e39fc0f6804b8692280c1b64037806e0104241901105da012c05680751fa205342a08142809701040f490111d560d0434e835f1cd6141c24181991ec61c8c7b3857f16d6095434f808d1b9e117c274804b093614b46b78ca707da18bc0a140238696008a020c0391d5e24a404c80b1007201040648111122102660588039008239ac04c875f0f7e3f0c48040b1808200e4058892f00a209aa064c5070a4a1bd439e836e8163010404c8039125e39ac29286a304fa39fc67280ab001e051c1928061016203240108946819340d44a240b189061a54301884d04f62df42448c2c8133010401c8e6b01620264063c02112950266020892f04fa031c04c40b180720104497827d0162256c063c5070a4a06647478cbd1dba1aec73683db1d7a17ac73140b1808200e4497896501332774020892f04d63aac0808cbd1d1e141c34e84830a4a09f40cc85e7014a0ffc274845f0c9e3f52020c8b70132010452c890c81332564134890d095202c44618f3d0082147404c88ba816312a445340998e5e3a1a020c90d133202c42838099008209f40cc86bb1d1e32f475e8e630ae615bc33c8cef0a2a0fdc45b4099921a0104058809906360d9401088c311423ecc3ec874d1a2e0b4c1358c691cfd02c60038041117e026618d851f18c101064ac826912b20264058891912b2026405888c70132256402080b118a6147406189a9037e23e2058cea5078102660208007122a001c62988bf000e147406189a5037e23ca02fc607132d01064ac804113321afc73b8b6a8083001c4ac851d008226044d388c1122e181c21e83570f8a098c46e4041800e3cf448a8007117e001c4bf8007032e3aac0798cbd012e147402f845309ea269474f86250fa2173c3b280410da5017e003899c8083100c14840399326001e04c8039000e096c01c8007023a036428b822504fa031c1a5804109e20c8450c860a8083031c1a58039023a036402f831f0192017c063878b0072001c08e8099042e29e4020836301622522064cc571cb1017e01c811d01b2017c0648e590fae1d8c2558243111a00e4003811d0132096402f852905a208e443940c98072001c08e8099042e29e402083630162017c43040c78072001c08e80d90132096406384f101920d4434489571e41032601c8007023a026412c821714f201041b180b11261031e01c8007023a026410b8a7900820d8c05880d904b2031c27980c912c604d449a40c9818e13cc01c8007023a026410b8a7900820d8c05880d90a2e096429482d1103a14ac3b98c591cb224c2063c039000e047404c821714f201041b180b101b2096402f852910da217443482d106a21a242218a8d10cd02c619b872102920b9c509829b1f8d010601c80070132096c01c811d01b2010407f80b10072001c08e809904b2010406c8fb9129207d449940b18072001c04c825b016200e4003811d0132096402f852901b2145c02080c701920b4445188a906a211f2064c039023a010427980d90a2e03241a5860d06e22524344891e819300e408e80d9000e026412c80d0818f00e408e80d91f7201044a480b10f1600e408e80d91f72001c04c82591266010604c8039000e085c08e8259066e14a402086c9147a28fc46540b1834a00e408e80d9000e026412c805f0a52031c424884300820b441a582350161031e01c8007023a026412c805f0a5203647dc80c705a21b247c78864818f017c01c811d01b23ee4063885f129213bc21c8369214d031e01c811d01b2145c003805f01320d7c13782e700821c9c445862d10f5010634e819d03b900e649480c90072046c279851901aa01044c8879d0a1211544cc86730e361dd44a7852a808313cc02f8483096620c44b6883d0a12010436d4039818e032402f803901f620b206acab3051a209201cc11b09e60354064805f146e00e406c8a7901e226640f587750efa))) (q (ReplayFast.packedGroup 6 0x16f41a3443b973211cc2a18111001e0ea221cc999110222dc4748ae912b10cf655c833d157d10de5d18207157d0d0e1a18bb0885f01b466b82c8869f0d3c4c8442d9cca378c5c78ca28857288c1aa820488532ffc5f78aef184e011461b44238d5639521cfc39f080510665608bb306222f02208caf118520c4460b439f873e2662201c983132e177447341e383c613a21f4c26d0e2a096a1d7d07d17010d4e5c2908b00562b52172c63f02b504462a2838d07fd03ee07d88510bae04420edc3531579055e1938aba819300e4281850101920b9483540c980720edc416850104aa03240ab83b300e2081418387cf05ca41240ed420587d22afa0abc039019214bc0ab83af1775032612a803901920d9410285368193032401c83b7105a14041df40c98072140428182e320d6032437e43b985c60cbc137906904d232bc0fe8a0c81930b8c197850104aa09bc36083b50192080c15243af86aa2b1a102c3b50c7e1b120abc3b7007214042068255099a133c1d783e102ae127c16f84c9135e08121dbc03902a20b9c1d78190876b0ed429783b9076d0c9617389c303f6064216fc4cd099e100a168c2df064a2ec41688bbe864b0cf41928bac881b141c01c44039a66127a16fcbbd175e0b7c5e443fb82ca3d541ae85251eb10fde2818f34842f085c1af873f14a50fd6587899487e7103c23943f1889600e21f4c35115710f9e1f38b3b06a22d121f3c2d5064e2cfa1eacabb05aa2ae21e9c32905962d121e8cd1d02510086010899086a72f241a98bae879f0c9c16a8c148457140422a8e75045613a21e6c6c515ce121c57b43cb98e603e21e4c5430f9d033606780cd00ba42c21dbc3b7176105d65d38ac302ea2dd21e3cab702ee2db21e2ca1501661baa1e1cf691bee10ba1e0c5070042395c4c841dd86be07721dfc29112b90ef63d68e56821302e408443bb9b0a0ece1d98bbf05aa2ec21dcc351057a2eba1dbc2a717910ed65dd835117b50ece193835117590ec672b83af899e1eb43e387a8875b2c9416a8b22870f148c29b853307be3e6a1c0c48b15f90df6019839306e314042d8436f854e304a0dec52302fe06f40a341ff89a207fa1b4c0ab007103460688b7286ab0f2c4b44353879a25a21a8c3c912d101be0378968869b10dc4b44347888225a21a1c3c712d10cf61e28968866f0f444b4432d896a25a2195c4ad12d10ca61df8968864f0ef44b44325877625a2191c3b912d10c461db896885bf0ed44b442d5876625a2168c3b112d10b2e1ea8968857f0f4c4b442bd879e25a2159c2170e45089e308822683670cbc0d940c18a16030207cc04d01f108d611a803881ab15ac06a425384aa41fa039c35f04a501260048386803f007c56183bf07962f0c5da86411b21007e561896907ba0f8c2dc818917862ed402487bd003e2f7c03986e50c3234542c680050c9a1a5c0fe8b9685633614849825a855715ac5cc42a7878625a214dcd7308aa2982148c4bb12d10a3622a89f51ae6051402b405580aa3a72141c5cb09d106c629181b080e301c44b441098bfe19a458480fd821203f213dc5391ac5019e2d280670a460eb213cc0591f6a1f0c0b1426d8326297c416415d83160572133ca771329098614981311211096e51983f312d10956282803884a334c401c42478aca00e2121c525007108fe1b182398f7600e211ac33b0d761aca0adc3f102b625a2013c645004d08b62a989688457024434142278f66006a0eecc8903b90876234897c84270d2c1b5874518b20b6c290875b1e3e084c4dc421589f2312a109c12d0cfe15544c8415d82ba20b20ffc4d90a6507d6714908883df0e5485b839283db34fc115870f0f2a0df20f5c32f160507a636081d0825f1484097402596022e8c5d38ba5004a2e720f1c0930631077e099880e83b339844a441c98cfa22320dfc547217903e62c58dbe81eb03d407c888283670bbc15140018b1e00020d8c7570a6506be2fa8282834f1c541c98033031d069618f89c513d5068607983370f96248432d876082b7056c1e883cf07722b7a0adcadd07aa0efc60f41238246056c4c1419d97aa2b0c1f08bc2832f2b0c0bb8b7483132e9c0c08ac2830b2dd40bc8ba682ff133c3aa417385fe08fa0b0c9770d1224f20aecaad02fa05cc557415b8c0e241a0a6ce85072631d400e414989a216d20a3c7ad1ac504e618f81a0824f115422e8126826b148c2ac412b87be1f3a08ec537084614c208dc3491ef21e12077c0ef0631046621e8c4481a72b0458480d31655044642585d510f504262e9888f0baa22c207ec893115903ee427877710ed03c6497803881b30fa478640d587ce346a000c2b30c8a1b7c34580010f6e1c7c69740d189122efa003c007098103268248c768183045c337847a81631a9456340ab8a0e320c00d40998a460b72042c09108e5006e01089910072148c04285650036141c04c4085807200844c88507009e00e404280390a0e006c01080ab1321021601089910a0e021200dceab003632f408080b100ea02b2058c021132200e4291849d0036141c0408085889a358a00dc0211322066401c85230a0e1a746b18077197a3b7420984e908b612747478341086a006c04285a90c2619e409e85cf04fe25644ca80d5128a0b54494401b8042264401c8523093a01dc00d826a810b00e465e85070682) (q (ReplayFast.packedGroup 6 0x35c06189e481af185c2ff80fd05262a62045c0391cb6393c01a850704d208a4199819900ee0f047578f3d0042358c080837306f2148c20980d701321b64045815f0102094a0afc021006a000c52b81832001035e291837906e6110c00d80c714ae022c18680150322016c10583b2814f0974067408d8072023441683c106f2029a001c603082606647b385ff089a022c00140a7811a20b403480210a0e358c1e082530a5a1b047278e5b006a01dc79e8eaf04520ccc0cc8191061a029c04585ff0c0600d42098069089a0dcc001ca5709d20c4c001815f093e0f741d083d70af60e72046c5071cb6393c078816d00e2023406b8523013214cc1bc827f19d2098c7fb415f94fa07cc1ce86930ca6074a06bc0d702be0de429b415f80e2035c046806904ba05b41f882d301e20594238819704c219c206bc08d02da03c40b2827e811b0ba413f81751cb6393c318807102da03c40c08b2101ae2e84222808d1a823fdc12c86d6811b393c72d803502be0234093417583022882093c5231c9e396c01a8507033213a40ba812684ff01a40c083c684a700841758d9c8453089c01c8e63197a08a421085368453089c19982fd044e09a47558cbd04a6144c1998f6701163a2c11486b10d3a03c40cc80e706320d6c08789950c0e1b5c5a942539cee089e35f8038814f33146f98771014e039469e8015029e00820fec5051ab104462b88a868193036c783408780e2021a027c6d715f500b6016804f003605440408190809f0bac362402d8072006c0a8838704fd007e6198351181d006e0fe801b1a26013a00dc1fd007e013c01681510a4614bc13f82ed14d63c4473a87a9005e032426f81cd0036089c13480c707660bb400f811083fb07f4122ce95007107f60a881fd00720f0472b83bd0316064416f83b70d1e40ec1d441fd82a207ae1d88038809f013c0dec53700710446055841b0b7d013e0a8804f0222064416f81af9ac600e20d3c33706460a9c569411182a204160de8038809f054402782ed14d5013e0a88ced009e0bb4166404f807e0544347849909260ea40078009020a096c027818b022210546d0812b943e00e2088c715072a044423941058c7e02ae00f8cae809f013c54882cb137d013e19b82bd138100b601c802d1d4a04ac027402d8072148c0d3802d009e19dc32186c4809f00e401f8151009e180a016c0390156148c0d381510a0a1aec35586ad0a621134082827f029a06bc0168ecf0f9e1ea20a6c033029900b622e81af1f2200b409482ed1e21041601c81a70d76148c2828531089a00fc0a8810508aa155473a86650cd6015c34787c70a9e16fc09083f908ea10ac68341af807200fc0a8804f853a013c7d341a780723a540d382e703d6180a0d3cd9d02a20ec2064c0c91cae05441738a6b0192358c252868d0b8e069c22681af064a1b120d7c1af04a5069e06482e702a229ac2918d630aca18f40d383b2809f054429182e714d6128426f84a501920ec42e3829f1b1a0a2402782e70c2e07ec7e389c306161b142e6866c83cf0d240f341eb8a0a395a095cd650a46054417590a31ae606442d0812a818b03142c140f980b203e203bceaf00ed079628e834b18ae1e7a0f0c26f05c60cbc82881ea83a7078c141417583320cbc1ac826f057608cc0458f6682c726f409f816281f314040418a7102cd022600f85be80df0d1c1a6898280bf0d2409d401f83fa16ec653856d087e007c5c282090ad615a42de85430aa201bc3e782ad1c3e0d4c02f808902ea03e459b8b490ef62c620bac355159903e607c835515d502265f88c0d01f22cf202fc71919f2074c02f871919f2074c0448355159d02261438bce80df10fc2b585bd0416110202fd0ab17e9007e00f85bd0ad6082c0fe8ab506aa2e3200fc5bd003e082c2a182ad0ad600ae1ea835506522eb200fc5bd0ad6007c1058b2306aa2a9a00fc20b0b7615a42b385bd08a200ac22586d700be08242b6856b0a86007c1d48e1f032201bc55b8355173901be0f08ca703f23a241d7824c803f16ec2de845100be15a42b3802b08961b5c10481e1041615ac2a8844f0832329c00f858b01f2170438c8d970c8a00143628a7d027a0d7c64e405f8b7616f4228802b089a15ac2b3856904ba01bc22585670ad616f42dd820904ba01bc64085690b4615b42a1820b04c6043c02f808921260ea470f872903ca09140ba87ec83cb07941fa8071154d017e213805f03c9022603780890759079655483551681022615c82450186114c214406f8a060334023c091011210c2015c5430b7a0f2c15685bb190211442b385691be2113420082090ada15ac2a8804700de082c2088ad115e62b6c5648ae70b8200ac70d870b0e2618642c487530706391a037c20b15e9011e034806f0822011c60d8311185d011e023855103ca2fdc5f58c091c361c2c30c8d2f1b0e30741578a7c83cb011c1888c2b17f62fb42c585c11c361c2c389861918da1d4c0f283838706197402f43cb8b7a16ec64082090ad6082c1e58aab06aa2d0a1e5c56d0ad615a422f806f17ce15b42b5835517ee2fac60c83cb1c35117e5688af315ea2b6c56480f900561c72229c5d51121113e2278ad905aa2b8a227c32906aa3012225cf3f038e04f4362444188822b541948c00888f1e6473244438a5e14d2220cabd06222ef221fc5bb132a) (ReplayFast.packedGroup 6 0x6c53e4155855e0c3424b8186818f00cc63a80d500020e6c252818313160c9c5ae846717ad022e06782670dae2c5459c8b3305c22d32000c2af00f601d404080011dfa022c0aa8247018e05341cb8ca70a861f3c12e80cf04ce1b5c5a341558002020403d839507260f240fe40c7811601d40008efd010201ec157814d01aa08ec74283971c5210041298543007e06bc3e780c7081e23fc0aa8f09177e2f0c5c18bc103da2c120aac01504321c14135414d85be091422a844d081e0fd2045c00101020abc79d814b1d8a2ddc0f582ff08aa053411d82470d89013604083b28003082c1da808100020eca023c08b06d1000610081fb040e020403a82af09063414228804707aa09a479d825d019e1b5c3e387cf04ce412459c8b4f166a2d440008b32808f02043e382070896060c228808100ea341421a83bd0c86113403d82af0306128c27083690f5a3afc0e6827d00ea117400a83bd040207ec103808100d205b43e7857d02aa41243558047043209ac002824103f22654187804d086e0d445ce430f972a2e4c30e8b9683f32c8458b8c79163d05560c182af0946138c27083bd06d201a40aa907d061e1b1419d8c99063209ac0fc80bd01be1bb462e8f07116d112e040807b055e06341868495089600fc0c3444b855e1144040844d07de1f3c824844a88a302041578455084e060c330404d809a1cd2227c25308990ed604082af0506082c1da444b88c6262a08cc975132a220418f8118888b24fc4a9887912f2261447a8924882f0abc08e83cb8c7e06f213dc56b04f50dbe4ba83239332265474b8880857b41947f04215931623a4440821512b1061e129819f193505be157808901562a22088c455084d007e00f82bd06dd038e107825f19a9017e04480ab13c500b60d781bd04aa094c088802d0c6a29740448323037a06bc12a8253005a111431a85ff197e08f412b80cf154900b60d782df02220f2c0de85cf02f6096c0c181471b1a00b402f820102a900b60bf82af0222060c25081470b4206bc129825504d200b453e85f90d25017e0d7825304aa13ac0bd805f12a6261407188ae80bf2564440805f116d05560c18187055e00bc0aa81c302de40ac0944111882e06bc12981bd04aa1114088444984c617fa222c63514ba02040444111835e0b7c20b8253022202041da44178316052c20b82df035e340406582df15f22a9220bc193037a06bc129825504b618d42b38a5d082e16fa191c1af05be02041e5832304b50f2e01e8d00864718d417a83ca845b1114191822c888b2fd416a8bf886e3099c1b882bd064e30821b8cc23064630c20fec43108aa060c1b8403983fa00e203bc0770071110e2218038887f334401c40f981f200e21dac3b500710f061e080388863428c01c43bd877a00e20f4c1e9007110a63d4803886e30dc401c437d86fa00e2213cdef007108ae115803887f70fec01c43f787ee00e2066c0cd00711096379803880cf019c01c4099813200e2109c213007110865ad803883ff07fc01c441b89aa00e20d8c1b1007107be0f7803882f705ec01c44198d5200e20a3c147007110567468038826b04d401c436786ce00e213dc27b007105fe0bf80388293052401c411d823a00e2208ce5700710fe6521803883a3074401c4037806e00e2147c28f00710fd63a8803882b3056401c43db87b600e21f7c49d00710f562ac80388797109401c43b78aae00e209ec13d00710ec62aa803885bb0b7401c405180a200e21d7cf3500710eb62cd8038873b1e0401c43878c0200e21c1c5fb00710d6e858803886a73cfc01c434da11a00e219bcea500710c967368038862f393401c43139c9e00e2188ce6f00710bf66aa803885d739ac01c42e78dea00e216fcd6500710aee5ab8038857314e401c41c7838e00e215bc67700710abe2918038855b140401c42a78d7600e214fc6c100710a4e22480388513111401c42878a6600e2141c531007109e6297803884c314b401c42538a0600e2116c2a717e507ce0f98bbd05aa2eba0f9c323054e2eb20e4cbbd057a2efa0cbc323064e2f220c2c7b900710606344894a82bf057c01c4179a0061ba20afc4db062e139427084d30a66110c1f880390d3a134c26d85330d8a097430b8267146904ce0e48928824f2db42448b9e82030fbc11640e184fe057a06dc2b70071035e038834701c1030e045882d01ae030c064c32d1321030e01c8e4f012e023408780db0186032206dc0db040e022c416810104ba09a430b80f10526061206dc0f10072035c045882d0a0e396c7278199024e00fc1318523006a104c06d84e8824f035c134808d157a03c409341018072035c045882d1cb6393c01a8507011a03c40cc863114d2043c7df8100824f0d1c45a410184c6148c29985310826110c06dc455052222ea06bc2630072393c04b808d01ae264408080db021d040601c810101ae022c4168e5b011a03c4134825d05d2185c0678293030a039413c8ac28203035c4c880391c9e025c046810f0202036e06180db1f0d040606b808b01e22644416813301e200e406b810f04ba022c0b28e4f04d2023455780791a76185c1498a391635035e01c808b105a396c72780350a0e08a40788d630a46026420985331a6e3fdc1bc80d7024e33a4080415f955e05e41e3410184d2097430b82670309035e134825d021e)))) (q (q (ReplayFast.packedGroup 6 0xb547fe405b878e0cb40b6805b0556264202dc3c7047601f41e3816d045a016c3b48d5c80fb1134012c3f1001220b4038807d00a20fc400486410c6618ec13486430136081c100825f0b5600241f88293149e01f41218287038608e40e382ad14d20c241b0823b05460934012409b8c862b1a043c0871562027443d40879562238a03ec25f116e14841ab8009105a0fc421a86d7010d01ae22a816f068500e630b824f047d009e431809d11a1006e00d84870701006e57f84891621002600d800903d2256200dc009004e00240f4836920aa00240f48369110201ac00d81e506920db43a28c5d1e86123409b811b0a3e186c01c401b803600240f4806b06d2186c28e834b108e231c03e84ff20da3aa411289210f961d1409d86850d02156c62c83450d7101f642388c716b2225201cc999063e0db43a387c10df61d3409d819509fe1f2c7958e4b1e02132c2ad809b017e170c3cb85e0803700240f4806b06d20fc400d824305d60fe401c8247056e1a5427580d500fa00dc38680050bda10140c087330c4e06943e5846702c1035606a800905d60fc412182b7048e074431f825b01c6056a06ac00903a20fe4275801b05d61a541f88243056e091c01c806b03d20da416980810c7e096c7188005080a060439985c505f21d1c37d8f9d1c963f2447084450696025c0d0406b80362642013c2a703a100260048641003600240138293097e36140184027803626441d980090526006c013803304760ab403584d70c860a1a029c3cf180e0d4461240278036014c4c882eb0d2a009c165405380362644004829302021dfc00d802112ea22dc440826909fa027c4ac906f0df231747c3834f02862432004c009037a014c172820d0165014e00d90931b0a006c0de805304b6035431c812a81ab03542194009827e048400d83ab074e0e948498d85171e00242a18265041e063c1cb81171aa104fe00d82b103e5014e029812183fa02ce0cb81c880d70e541be81bf14d21192029c01b0042099405983a680370abc123813f00a6006c090864300d5048632182de8037091409f80530722150c1c98009075204fc00d8053072229f40d8405380a604fc0188053027e07aa029c64100a604fc0a38149034e33cc70f817b055e05fc090819105e640ea0a4c13f028e0f840f9414784b6051c1684053855a115423b813f00360abc029829b0c9a3ef2029c13f055e05241f78052829304442188a690201014e0888117055a115423b854b027e006c15787cf075210ac12d800f029e27d414980531a9612043cc413f87e20b7c04c813f0292064c0c8815103f209b412d80e39c62038a136c3f1079507e60ad83ed007a09ea0a4c3f102fe06f403e8001073610a40a8863f03f1051e1cd8000827f02641f882df01020aa40a3813f05d609b453e825b11f60e6209fc3f105be0204154818b05e605fc15781af09a602640a4817b05f604fc0d442fb954a032c1e842a9810202641f8817b0296097c13280cf055109b61f881e9082d084610883b5046309a44ac421184220d2c09d897484232204108843502f508461da826912b2264428e8435067a20b40cc83b50c360d2c17d8131210a1c0c62e870719921f043a287d712ea0f244cc869d054e0c941a08e6311d2173c050831d1e4e3aec118836b04da243410888cb12510bee4c882fb13320a9c1ed88b685f722dc4ba82fb081223a42128944879313ec52c8f751f5e3e4c2ec879e877b089c0de41d983b200121dac975087a265219ec17b00410afe22b864d0841076e0ed82bf06790eb647880b705cd0d561218406838b070c0e283631e8d00a620780288687096c1448030857f076c15f834285ff0d1c4ca41efa15e0d542d08e6505fe0ea400481ee86ab094c207844685ff10ec38a42cb85962b941938aec85970ca41658c2484db21d44ac4205864e289a03dc96f065a0eb44d14031840a0b2c018406f8b2e0222014c443050d005e03d8639002e0224226859703e5005e31c835500520bfc136806f00f60ed412d805b0f8e005a1dac63908990d5617f8639089a035219dc02f060d0bfe31c807b089a0b42136c63900f61134168802d056101ee205826d00f60de4226840b00f63d5c15682fd02fe108a03dc6370c6a01ea136ce53081609b20abca151a1100c6018820481070b2c517407b82b6096c06a8f5680630d545d84027803e121c5df401f8596055a00bc083003e005c018802f00f62e1441682910ac20d44608802716cd0116022808880d701ac1c8823b0726150c78a815a85570abc1568a70834f069c22040d585be12fc158404583fa165417082ab0416082410182ff008a26441d680d50055011636283cd17562e2c5f38045178d0c3e5e78ba1157a2ef40228b8481ab419c06a803d03250aae1708255061e0a0c12885150412082c0c88193025a00ac6cc88b712b2079c1558c9911d10c3e0fe844d041608240c9802b083a103c12a869d1b3200f4357801d20ce0984182847285c30b84105802a85ff32b463d904885c3082410581930b2a00f483383ad1322164c12e821903fa099c0fb424184ce121c57042198b2a00120fec63f0c8206f2063c00107360abc12982dd018e11545398431075a00fc0aa41f9855e0a0c0bf83eb057229f424f41ed8dae0f9a063c20b018e07ae000839b0765031e01980c7072e) (q (ReplayFast.packedGroup 6 0xc2c181831506f61a4432983f48093098c00180071b0a006402483b3081e07ec013c0070066025c001800700420bd4232840900b2009c1ac8b2f1bba2a7a024c0071e0600ec05382eb06b6090c00381830032000c6c2825302be0084143837306ee0c64013868900a600cc1cb840f002e11b423d845701d50066105800680170024226400785ea00640018021001600240c9819101ca2e3c0ad8101089a103c6cc803d04a601140038129065e07d484e826104e1001e0058003003206445c78101032611bc004815b089a00f4022899102be03940b6825d041e185c03182c500ae0b2c121809b0482033c36b8007168d01162bc8e29002e1cea00cc0030042002c00c815b0202057c144804506f20dcc1bb826104f229940c98191007a039402481290712013439d804a809b00f40cd8353010a0e72025c00b0032040402283790326000c010819101ca00f40ad828906ee098413c8a65009204a4237837302be012c0d6819f03a60b0c107404b82d6018c10740498006005c7188399054a07842a28271113a0ffc1a9800f02d50116005801902b60a240808045002e0bc47508e3114ca41f2022c41b008a0bac1ad835306ba0d340a0803b009209747a34049801600640ad828902be04040018021073204a42a3819301d60dd2022c00b0032056c144800300420024131825d017233dc1338617019e013a00cc2f5003100ee04782490199006600c800319ae0084005819303220394032806d008a05ac1ae834d1d4204a401d820e808b0d64164830116f500660018cd70042002c1bc819303220394032806d0032094c144825104b601240b58385141a04a200cc2270012000c010836e8017002c00c402d8012011200cc01904ba00240b6861704ce0014561800717850066016833705d6000c00c8021001202ac144825d019e098c05c85ff073e034a016c0030d2900662ca8003001206f41de80ab0d2a06fc6d8869114c60fb41ac854d032631ac131803d0eba3bb415c83770406097434f83c3076a0c3a005c59700060bd400c819080070024001800b02de017c044849505c1002e001813500160ab400b82df08aa0f741f18179030a19341c3400b85ea002404c81350892098c0018009013202040c983b5032204d479d800b08b61f8c025802d0196034c07e85a9021e0a04201402d801200b4186404b801200d405b802d82e20882005c02d010206440a281930132028c157800b017200d4209804b0351002e09a8003005a0f740c285b9001202040c98191028a05440a7812d01e602640518f3b055e0c4c349804d0a9a139c0ff83ff0016024c094832f06e63d7a026c313009a03ec07e87cd06ae14842749099037213ac04381a2809b097406780d2805b002404c80030102064c1da8191025a04d479d817b005a07e41ec82630172070407e8f9304ba048a001c003026a0134000839b055e0ab400b84551bb610c40c182b4809b000c000839b009a031c040823a80070bd405182af032606440a78003002e0cbc081807704a602640c38411092a02fc080830903e901de0018009009604d41b74003812203040c88151032604d4157800901aa10341898333067a0f0403b810d06e6000a06ac0e5025200f401d8101092a0352048c191029e028c79d82af00120ab422a8a81033e13a4048810f04ba28e430b826716590356157820f04ba1c5a060c191029e064c07280a3055e1cc404c80c1022a0352060c129007a00c205fc191029e064c0518f3b0012040c060825d017d03060c98191029e044c0a880c1020238c41cc854304ba07c410740c18012028c0c88193029e040c060813502a20abc24a83a101c638c412e906281c7067c197825b04f213a40f183fd04e6039c14b854f089215ea060c44d07d102fe1578099030e185c06782670dae12541e98aa88147134c0af81ae813b1a2449f409b8012099a00bd05b0182028c01f80170136045c05f82f3031a016477e809d04c2103c23682011f51027606080bf002e00240638d85013a0bf412e861706e1030604d80171fe6030420e817e817f045c0c982f10316028c01f809d002e026c1c7800905fa098405f80d582aa0a3205fcb8f003f007c55f8329177d028e17982ad0822027463d8d8517b60c9c5e3409d85e60272050ca1d000902761058c7a8137026c105809b022e04441dd409b822e0bcc0c940178012113400482ad0622005c7f9811705fa05fc178905d084e00cc63d40518462026c4cc832511d20d2c004882d00a2009405088b707b6220404e8139125210fc11a85cf12ea028c0dd40a18136266419288e904aa0d2c004882d00a200940508881013a105409c8991125212bc263898a814306d404d8999064a23a402889d912ea084405084c504be1b5a04dc009105a01440128321013622041ed88b7017e24a45078213131502fe1908009105a0144012809b11020f6c45b8581128a2964325890c80a30a7c4ac82a713320144440809b89fe0d2c625826511d101461538999053e25641908009105a014445b80bf0136262a05fc29f12b2014445b82a7133229644868321001220b42c08945141e192c494409b933e084c494405b878e00445b6805b07be049c218899080b70ab416f8251132204c445b401180b6094c19683c702da26441578283055635740178769060e00447fc8b9f0f4e) (ReplayFast.packedGroup 6 0x54111831906ee06f200ac2af08d5003e00b800f0012000c55780c3002a09d47a28009006a0ba46ae401580120d6400e81fb058d003e004803504de1bf40078021002a006a007c2af001200d4007801a804300241578243040235bc0d9401780120d6415780030486137426d8069011a00840d58017154a09bc11983c48043002401a82e904fd005e004808d055e00d40018243142a356c00e81688013008c01080170012090c36b82671ccd00861ab8017048614544ac802100aa2782010c959055e26447dc8357002e0084121851510c2009c02ac74518ba06e4096800a804f0abc01084db20b20af418d81dd10b1005e028801700460abc4c88fb91289005e01182af1322005c78f87d70e0e27e441640178046005c15782430cfe009c03382cd025a2e2413a82c906be0152013c027025a016415789910046145426e84db12b220b40f3875b11d21cfc49440598046090c02ac2670dae0152013c2af132219fc013801704863ad430b82670dae01642478b4680b3090c30b82670dae2c6a013c243019e092c0138017055e090c0d582cd055e02f401189911e0e1c1c3eb81ca804f19fc05e8e690047090c45b4017802e0abc4c8882d003712bc4c54017840e006c013820900460abc121815b04b6019c00b838507160e240ae800508ea01743ac8059019e01846cf82cf1c320a5202cc005055e264412180590dae122c58b405d85a60abc17b80530e66267c1a58fa10809016603384dd09b6135c3ac8ca30cb201cc307859d052a299c17e4017855e2644196805102b60abc2d68067002e10b441a40278412008c157801b02b6096c732838500a220b41da8b7102ee2af200dc2610046006a012c02507ba01ba011c209055e016401383850045016612182af03562854266805904c2056c0328b891a82004c1d68163154901660138243055e0594160899109ae01642108d4100ca0282013c2af0486133426b8479004e040202cc243055e0594160899101420abc1218a150aea0e541eb81bc80930abc12184d7084e297c1f28156802f20e412180cf0c2e2c3c3f68b2c801f0054156899f002e00d4024805905c6297c0ba80e5023e01b46a086d51712003c02e807500f2036c05a89d100ed01e61dc801e80ef09bc1ac832f016a074c1308aa480eb115c23786910b2a0402036c32f06a600ec3904059806a05940b38f5506ba0e741778168809300d44c88015065e0ab400b89b113660cb4024816502ce3d541fd824306a60d743b780ed1ee2087c16e889c809300d44c8832d002a0a7c02c899f05c60d64137842f01b60dba00ac017009200544c8803500c60b8c0704063806a0d6c22c81df155e0bbc13f401580920a7c1d8843105be057c00a805f006207bc04189b0802b0b7c0af83b10862168422a82af02160cbc15683a301320f5c0ae8387023e405c14c801506b2067c0e94049802e0ab4024843105560f7c0d74049853e01644cf8991006a018c4fd800508ca01240c084051d2e0cb402983df0509018e34a81fb138501661138778809b0abc34e819b02961e44763804d038a40ac1154057883224c41a5813b1275014e04e897a809f01fc03c8014809b0abc12a869d0296020465f828b1d8e071434d82f3039a40ec6e6404b80a22652024c69503b1011609881e6806b000c4164029806a087410b8f64804f01946a04023819220b200ec3790379006e058882c801b0034014400b8016264400e809900060da400d834b12ea04ec440401d801626441578009003a0a1c22781bc803b0004001800b132206440c580a3055e00240118279089a0da402f86c505e600c447d841d081e366400e81cd060a341a011c2af0006002408e400b8002064424182d305da006c00582f90e8a31741a7401b80062562000c08100360e6c0008d848037008c01f80090036098413c844d018e264402280d108ca0ecc1028027040e0632022c00900361134063899101561192013c40f09d20fcc074401b820a009c00480ab0035009e08284651321008e0de802300d20a2400183c1001204644ac4023804626446c28bc709122de2011c00108220e6c53f400b81fe22f2003c1a700de076a001c0070416001c00580030102006e6c280b28017001c040800a80330c047e6400b800e000c0af80190016094c6c280230a8e006c0cd824306b60d4c1ae83f700760ddc18c80bb002e09c420783b28037006400580230006001c6c28991014e09740f68007014e09740048ca70006361400c838d083e38a420781fb04c606fc00382f506ca00240b6801b0306022a011c003000e00646c2802305d6029c12e86d7164a0c9c59440238046006412e80448037009c00d4045800e07ec0018d850012185c34a85a68047000c0038019001636144c8815f05ea0d94004816d0092008c025804d00660e5c6ef840f008a005c00d805903063bf412e86170116094c121835306ba0fdc274803b06ee03ba026c00700060eea025c00705ea006401180490006002c6c2899106b20bac59780a7076600cc6ef840f03f6006c6ee8059153d008e00380031b0a006417a86950d220d641d9827700660e5c0fd8023057d012600580031322012402580a705d61a52025c0190016025c0038003132201246c282f500120ecc0198397081e107402580951736001c2e6854f057e01d4670404b8006))) (q (q (ReplayFast.packedGroup 5 0x9540cd8c990436008417f8bcd001a005c00d8bb500d20d4416a819c802f0144004814d081e073a006c05104ce185c4c8832b13162c740068bc303ee0c9c10c8bd4801b002400b400180a20024001861704ce09ac112800704aa066c13e81d7170e00044c8802308020a8464c80210a7a199c17f8bcd001a0cac0ea8bb480470004001882d008e0bac009c69511020014399856300a500060038001105a011c026400180a2099c30b800304d6001c17f8bcd00fa0a8429e8c990002052c4164001801201440e281c30002017c1cb90ad0061001e01180038012000c078835b083200d400980250056001c01782bb004d00be01a80251da20322003c0091ab60494017803d0576006c003402b80120d4c197803b0e420b7401f40278c0624a407a8b61131e04ca012c00906ba0d6c20c8013000609747ac8f550132000c1ad819b1da2106401a8013002a0d4c078802500a201c4055806f1902009c561807b0522220413382591342323447640278006009a012c003004a009e12e85aa804b00241298283007e007c01884951c4d008e0088958803b00444ac80c3003a26644408c8d11d10076008895900a2096425b4013803a25d2008c01d12ea002401380110096008c023819906ca314c4cc88e9002622dc012836706c20d544948fc502a60b6c1178a0f015a2434062898a80270024028834914160104098898b13220aec00940278046011c41640118046011c416801d12ea002416e804b00462514023836505b230ec3a486f101ae025c18b82e706720bdc008402580a208fc30b82670085008e028801d12ea094c01183650d8a0eba011c99920aa0d940258881116e10e41a489e10e8a1d1c62e86fb0046046c0db8991025a0edc005898b01ee20b2011c8b704ae2a0a010c00905b900760288009003a103406186c5050d00760288322802301c455b8a690021006e01580250061006618d8212802f16b45c781c2802b002402880f9029a01aa009c14d055601aa003c051000d003e02880388003000414e4009855e264400482690812251400782e90011003e0078261055e002401a80030186004c00a8d5d024a1bf434a80630676119200ac00904c2030c21a82af006a000c1218515142a05945c8835914be05a41bd815706620cd4144810f13a60422009c261055e002401a80030486004c50a816500921bf46ad401384c2002400c82af006a000c26684d704fe016c4fb8a7303f60c1c23289bb0d29003e004800f006a04c4011400f881225140048003055e090c00781ab00262a9406182630789004e0048003055e090c1ac84dd09b60dfc13182e9002609d40fd825d0592) (ReplayFast.packedGroup 4 0x25c0258c5311d227bc022874913221bc404c80d6800b014400280c312c100164ac800104520072001c01d000301440018007000205b40078005067e00347558cbd051e05646298fd5148e029413383b5174e2f34126807d020e013c0c4400d8012001c12a8881001a10d4141400d80a2001c00280030002003419f8013002a08f409e8237001e2f345c382570012003c0b68f7d06c2015c00b8ac3031205f45238b5e802f01f406c83df07ca081c5ea8bc3176a2e9c16b8e08802b0144007816d015e095c0548267179a0a2420f832d003626442d58a8e80270144004800f02da004c04f89750bee095c1338bcd051201c456185ab040205cc632401380a2003c585800d84ae099a002c0510006001c025826b051e08fc00280bd001a33dc06e88810dde1bec82b8a4512e90036004800704aa0a0c0048051000609ac11f80bd0d36012c003828f000a0004144807101be1bc43a4816d0006066c196829113223b4400a8947077e2a54441400580a200241da8347057625641a582148003001c0018001051e00144168791001208fc16e80370b5a00b41d98033003d0016028823f017a0d8c1da882d05d61e441c180050e66101452280528003014400380030c2e099c000800d076a20b45e6804705d601f40268012801b014430b826704d6)) (q (ReplayFast.packedGroup 2 0x12a000c009000a001c000888113c21d143a38c5d0df642147e989911316115479c4001800222da003c001116e00140008881105a27840058745025a31747fa4005808e20b400088b7000a004465e804b06823aac34e8047033210342908c5b025e24344a28007056600a446580191251001e0028011197a) (ReplayFast.packedGroup 0 0x4800300020f544ac40038006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22697 : (runProg 6 (evenMask 217) (s22697,get4 s22697 0) p22697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h64 h72 h80 h84 h88 h103 h108 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4637 u39 39) u60 60) u103 103) u124 124)
  have u81 := (R (R (R (R Z4638 u39 39) u60 60) u103 103) u124 124)
  have u33 := (R (R (R (R Z4639 u39 39) u60 60) u103 103) u124 124)
  have u97 := (R (R (R (R Z4640 u39 39) u60 60) u103 103) u124 124)
  have u63 := (R (R (R (R (R Z5836 u39 39) u60 60) u103 103) u124 124) u127 127)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s22697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4963 u60 60) u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1027 84) 88),Z6220,(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1924,Z7733,Z1924,Z1924⟩,Z2785⟩,⟨⟨(R u84 Z187 84),(R (R (R (R Z5169 u39 39) u60 60) u103 103) u124 124),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1316,Z6564,Z1316,Z1316⟩,(R Z2188 u108 108),(R u63 Z3011 63)⟩,⟨⟨Z486,(R (R Z5529 u60 60) u124 124),Z486,Z486⟩,⟨(R u93 Z1485 93),(R (R Z6935 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2356 109),Z3460⟩,⟨⟨(R u44 Z585 44),Z5809,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1736 u33 33),(R (R Z7400 u16 16) u80 80),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R u49 Z2577 49),Z3767⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5023,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1088 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1966,Z7772,Z1966,Z1966⟩,Z2846⟩,⟨⟨(R u8 Z263 8),(R (R Z5255 u60 60) u124 124),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1353,Z6704,Z1353,Z1353⟩,(R Z2237 u108 108),(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z506,(R (R Z5614 u60 60) u124 124),Z506,Z506⟩,⟨(R u29 Z1504 29),(R (R Z7071 u16 16) u80 80),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u63 (R u45 Z2398 45) 63),Z3527⟩,⟨⟨(R Z692 u16 16),(R (R Z5850 u60 60) u124 124),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1799,(R (R Z7436 u16 16) u80 80),Z1799,Z1799⟩,(R u113 Z2615 113),Z3829⟩⟩,⟨⟨⟨Z88,Z5061,Z88,Z88⟩,⟨Z1148,Z6352,Z1148,Z1148⟩,(R u8 Z2049 8),(R u88 Z2885 88)⟩,⟨⟨(R u8 Z305 8),Z5305,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1396,(R (R Z6788 u16 16) u80 80),Z1396,Z1396⟩,(R (R u44 Z2267 44) u60 60),Z3310⟩,⟨⟨Z539,Z5678,Z539,Z539⟩,⟨(R u93 Z1536 93),Z7133,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3596⟩,⟨⟨(R Z771 u80 80),Z6006,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1828,(R (R Z7456 u16 16) u80 80),Z1828,Z1828⟩,(R u49 Z2682 49),Z3874⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5130 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1236 88),Z6440,(R u88 Z1236 88),(R u88 Z1236 88)⟩,Z2136,Z2966⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5478 u60 60) u124 124),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R (R Z1439 u20 20) u60 60),Z6852,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,(R u109 Z2323 109),Z3337⟩,⟨⟨Z559,(R (R Z5747 u60 60) u124 124),Z559,Z559⟩,⟨(R u93 Z1591 93),(R (R Z7199 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2530 49),Z3675⟩,⟨⟨Z936,Z6104,Z936,Z936⟩,⟨Z1854,(R (R Z7484 u16 16) u80 80),Z1854,Z1854⟩,Z2757,(R (R Z4913 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4988 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R u84 Z1033 84) 88),(R (R Z6236 u16 16) u80 80),(R u88 (R u84 Z1033 84) 88),(R u88 (R u84 Z1033 84) 88)⟩,⟨Z1940,(R Z7740 u64 64),Z1940,Z1940⟩,(R u63 Z2802 63)⟩,⟨⟨(R u65 Z221 65),(R (R Z5187 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1323,Z6584,Z1323,Z1323⟩,(R u44 Z2198 44),(R u63 Z3018 63)⟩,⟨⟨Z492,(R (R Z5560 u39 39) u103 103),Z492,Z492⟩,⟨(R u93 Z1489 93),(R (R Z6941 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2360 109),Z3467⟩,⟨⟨(R Z612 u80 80),(R (R Z5819 u39 39) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1752,(R (R Z7409 u16 16) u80 80),Z1752,Z1752⟩,(R u49 Z2587 49),Z3793⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5029 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1113,(R (R Z6316 u16 16) u80 80),Z1113,Z1113⟩,⟨Z1971,(R Z7790 u64 64),Z1971,Z1971⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨Z283,Z5266,Z283,Z283⟩,⟨Z1357,Z6744,Z1357,Z1357⟩,Z2241,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z510,(R (R (R (R Z5629 u39 39) u60 60) u103 103) u124 124),Z510,Z510⟩,⟨(R u29 Z1508 29),(R (R Z7076 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,Z2435,Z3538⟩,⟨⟨Z715,(R (R Z5869 u60 60) u124 124),Z715,Z715⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z7442 u16 16) u80 80),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2628,Z3842⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5071,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1177 88),Z6368,(R u88 Z1177 88),(R u88 Z1177 88)⟩,Z2070,(R u49 Z2908 49)⟩,⟨⟨(R Z347 u72 72),(R (R Z5423 u39 39) u103 103),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1408,(R Z6805 u64 64),Z1408,Z1408⟩,(R u45 Z2310 45),(R Z3314 u127 127)⟩,⟨⟨Z544,(R (R Z5702 u60 60) u124 124),Z544,Z544⟩,⟨(R u29 Z1556 29),Z7148,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2511 113),Z3617⟩,⟨⟨Z776,Z6020,Z776,Z776⟩,⟨(R u44 Z1832 44),(R (R Z7462 u16 16) u80 80),(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u113 Z2714 113),Z3878⟩⟩,⟨⟨⟨Z141,Z5144,Z141,Z141⟩,⟨(R u88 (R u84 Z1245 84) 88),Z6500,(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,Z2156,Z2982⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5485 u39 39) u60 60) u103 103) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1444 84),Z6857,(R u84 Z1444 84),(R u84 Z1444 84)⟩,(R u109 Z2328 109),Z3357⟩,⟨⟨Z563,(R (R (R (R Z5765 u39 39) u60 60) u103 103) u124 124),Z563,Z563⟩,⟨(R (R Z1628 u24 24) u64 64),Z7266,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,(R u113 Z2550 113),Z3725⟩,⟨⟨(R u84 Z967 84),Z6128,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1863,(R (R (R Z7488 u16 16) u64 64) u80 80),Z1863,Z1863⟩,Z2770,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5000,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,Z6260,Z1042,Z1042⟩,⟨Z1953,Z7746,Z1953,Z1953⟩,Z2820⟩,⟨⟨(R u65 Z233 65),(R (R Z5214 u39 39) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1329,Z6606,Z1329,Z1329⟩,Z2215,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z498,(R (R Z5569 u60 60) u124 124),Z498,Z498⟩,⟨(R u93 Z1494 93),Z7007,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u109 Z2364 109),Z3493⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R (R (R Z5825 u39 39) u60 60) u103 103) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1759 u97 97),(R (R Z7415 u16 16) u80 80),(R Z1759 u97 97),(R Z1759 u97 97)⟩,(R u49 Z2591 49),Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5039 u60 60) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1119 u24 24),(R (R Z6328 u16 16) u80 80),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1975,Z7804,Z1975,Z1975⟩,(R u88 Z2875 88)⟩,⟨⟨Z293,Z5283,Z293,Z293⟩,⟨Z1368,Z6766,Z1368,Z1368⟩,(R u44 Z2247 44),Z3207⟩,⟨⟨Z519,(R (R Z5655 u39 39) u103 103),Z519,Z519⟩,⟨(R u93 Z1528 93),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2483 u80 80) u108 108),Z3574⟩,⟨⟨(R Z721 u80 80),(R (R Z5970 u16 16) u80 80),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1819,(R (R Z7447 u16 16) u80 80),Z1819,Z1819⟩,(R (R Z2652 u20 20) u60 60),Z3852⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5099 u60 60) u124 124),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z6396,Z1186,Z1186⟩,(R (R Z2081 u72 72) u103 103),(R u113 Z2928 113)⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z5451 u60 60) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1412,(R Z6838 u64 64),Z1412,Z1412⟩,(R u109 Z2315 109),Z3320⟩,⟨⟨Z548,Z5721,Z548,Z548⟩,⟨(R u63 (R u29 Z1566 29) 63),Z7168,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,Z2522,Z3633⟩,⟨⟨(R (R Z906 u17 17) u20 20),(R (R Z6042 u16 16) u80 80),(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R u44 Z1836 44),(R (R Z7466 u16 16) u80 80),(R u44 Z1836 44),(R u44 Z1836 44)⟩,Z2744,Z3882⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5157 u39 39) u103 103),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u93 Z1286 93),Z6520,(R u93 Z1286 93),(R u93 Z1286 93)⟩,Z2179,Z2992⟩,⟨⟨Z455,Z5499,Z455,Z455⟩,⟨Z1451,(R Z6877 u64 64),Z1451,Z1451⟩,(R u45 Z2332 45),Z3395⟩,⟨⟨Z568,Z5784,Z568,Z568⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z7299 u16 16) u80 80),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,(R u113 Z2554 113),Z3756⟩,⟨⟨(R Z988 u81 81),(R (R Z6176 u16 16) u80 80),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1869 u108 108),Z7589,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2775,(R (R Z4934 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5010,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z6288,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1960,(R Z7765 u64 64),Z1960,Z1960⟩,(R (R Z2838 u103 103) u127 127)⟩,⟨⟨(R u8 Z249 8),(R (R Z5227 u39 39) u103 103),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1343,Z6676,Z1343,Z1343⟩,Z2232,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z502,(R (R Z5584 u60 60) u124 124),Z502,Z502⟩,⟨(R u93 Z1499 93),Z7060,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u63 (R u45 Z2385 45) 63),Z3500⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R (R Z5835 u39 39) u60 60) u103 103) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1763 u97 97),(R (R Z7421 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R u113 Z2605 113),Z3820⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5051 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1134 88),(R (R Z6342 u16 16) u80 80),(R u88 Z1134 88),(R u88 Z1134 88)⟩,Z2044,(R u88 Z2881 88)⟩,⟨⟨(R Z297 u72 72),(R (R Z5290 u39 39) u103 103),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1380,(R (R Z6783 u16 16) u80 80),Z1380,Z1380⟩,(R u44 Z2255 44),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z531,(R (R Z5669 u60 60) u124 124),Z531,Z531⟩,⟨(R u93 Z1532 93),Z7124,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R (R Z2487 u80 80) u108 108),Z3585⟩,⟨⟨(R Z747 u16 16),Z5988,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u44 Z1823 44),(R (R Z7451 u16 16) u80 80),(R u44 Z1823 44),(R u44 Z1823 44)⟩,(R u84 Z2664 84),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5119 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 Z1229 88),Z6420,(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R u109 Z2116 109),Z2942⟩,⟨⟨(R u8 Z366 8),(R (R Z5473 u39 39) u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1419,Z6845,Z1419,Z1419⟩,(R u109 Z2319 109),Z3327⟩,⟨⟨Z555,(R (R (R (R Z5729 u39 39) u60 60) u103 103) u124 124),Z555,Z555⟩,⟨(R u93 Z1580 93),(R (R Z7192 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2526 49),Z3647⟩,⟨⟨(R u84 Z922 84),Z6080,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1847,(R (R Z7477 u16 16) u80 80),Z1847,Z1847⟩,Z2751,Z3886⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5162 u60 60) u124 124),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u93 Z1299 93),Z6540,(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R Z2184 u108 108),(R Z2996 u124 124)⟩,⟨⟨Z475,(R (R Z5506 u60 60) u124 124),Z475,Z475⟩,⟨(R u29 Z1468 29),(R (R Z6886 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2336 45),Z3451⟩,⟨⟨(R u44 Z575 44),(R (R Z5799 u60 60) u124 124),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u88 Z1650 88),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u113 Z2558 113),Z3762⟩,⟨⟨(R u88 (R u84 Z1020 84) 88),Z6200,(R u88 (R u84 Z1020 84) 88),(R u88 (R u84 Z1020 84) 88)⟩,⟨(R u109 Z1905 109),Z7697,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2781,Z4957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4964,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 (R u84 Z1028 84) 88),Z6224,(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1930,Z7735,Z1930,Z1930⟩,Z2786⟩,⟨⟨(R Z189 u72 72),(R (R Z5175 u60 60) u124 124),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1318,(R Z6568 u64 64),Z1318,Z1318⟩,Z2189,(R u63 Z3012 63)⟩,⟨⟨Z488,(R (R Z5539 u60 60) u124 124),Z488,Z488⟩,⟨(R u93 Z1486 93),(R (R Z6936 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2357 109),Z3462⟩,⟨⟨Z593,(R (R Z5811 u60 60) u124 124),Z593,Z593⟩,⟨(R Z1737 u33 33),(R (R Z7402 u16 16) u80 80),(R Z1737 u33 33),(R Z1737 u33 33)⟩,(R u49 Z2578 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5025,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1091 u81 81),(R (R Z6310 u16 16) u80 80),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1967,Z7783,Z1967,Z1967⟩,Z2852⟩,⟨⟨Z267,Z5256,Z267,Z267⟩,⟨Z1354,(R Z6712 u64 64),Z1354,Z1354⟩,(R Z2238 u108 108),Z3158⟩,⟨⟨Z507,(R (R Z5617 u39 39) u103 103),Z507,Z507⟩,⟨(R u29 Z1505 29),(R (R Z7072 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u109 Z2409 109),Z3528⟩,⟨⟨(R Z693 u16 16),(R (R Z5857 u60 60) u124 124),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1800,(R (R Z7438 u16 16) u80 80),Z1800,Z1800⟩,(R u113 Z2616 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5062,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1165,Z6360,Z1165,Z1165⟩,(R u8 Z2050 8),(R u88 Z2886 88)⟩,⟨⟨(R u8 Z308 8),(R (R Z5307 u60 60) u124 124),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1400,(R (R Z6789 u16 16) u80 80),Z1400,Z1400⟩,(R u45 Z2297 45),(R (R Z3311 u124 124) u127 127)⟩,⟨⟨Z541,(R (R Z5683 u39 39) u103 103),Z541,Z541⟩,⟨Z1553,(R Z7136 u64 64),Z1553,Z1553⟩,(R u113 Z2506 113),Z3613⟩,⟨⟨(R Z772 u80 80),Z6008,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u44 Z1829 44),(R (R Z7457 u16 16) u80 80),(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u49 Z2687 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5135 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1238 84) 88),Z6444,(R u88 (R u84 Z1238 84) 88),(R u88 (R u84 Z1238 84) 88)⟩,(R u44 Z2150 44),(R Z2970 u60 60)⟩,⟨⟨(R u1 Z408 1),Z5479,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1440,Z6853,Z1440,Z1440⟩,(R u109 Z2324 109),Z3339⟩,⟨⟨Z560,Z5748,Z560,Z560⟩,⟨(R u93 Z1593 93),(R (R Z7200 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2531 49),Z3677⟩,⟨⟨(R (R Z958 u17 17) u20 20),(R (R Z6110 u16 16) u80 80),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1856,(R (R (R Z7485 u16 16) u64 64) u80 80),Z1856,Z1856⟩,Z2763,Z4914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4992,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 (R u84 Z1034 84) 88),Z6240,(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1943,Z7742,Z1943,Z1943⟩,(R u63 Z2805 63)⟩,⟨⟨(R u65 Z226 65),Z5188,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1325,Z6588,Z1325,Z1325⟩,(R u44 Z2199 44),(R Z3023 u60 60)⟩,⟨⟨Z495,(R (R Z5562 u39 39) u103 103),Z495,Z495⟩,⟨(R u93 Z1490 93),(R (R Z6942 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2361 109),Z3488⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R (R (R Z5820 u39 39) u60 60) u103 103) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1753,(R (R (R Z7410 u16 16) u64 64) u80 80),Z1753,Z1753⟩,(R u49 Z2588 49),Z3794⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5032 u39 39) u103 103),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1114,(R (R Z6318 u16 16) u80 80),Z1114,Z1114⟩,⟨Z1972,(R Z7793 u64 64),Z1972,Z1972⟩,Z2869⟩,⟨⟨Z290,(R (R Z5274 u60 60) u124 124),Z290,Z290⟩,⟨Z1358,(R Z6747 u64 64),Z1358,Z1358⟩,(R u44 Z2243 44),Z3195⟩,⟨⟨Z511,(R (R Z5635 u60 60) u124 124),Z511,Z511⟩,⟨(R u29 Z1509 29),(R (R Z7077 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2459 u16 16) u64 64),Z3540⟩,⟨⟨(R Z718 u80 80),Z5960,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1815 u97 97),(R (R (R Z7443 u16 16) u64 64) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2649 u60 60),Z3845⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5093,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u88 Z1180 88),Z6384,(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2073,(R Z2916 u61 61)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z5428 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1409,Z6809,Z1409,Z1409⟩,(R (R u45 Z2312 45) u61 61),(R (R Z3315 u124 124) u127 127)⟩,⟨⟨Z545,(R (R Z5705 u60 60) u124 124),Z545,Z545⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z7151 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,(R u113 Z2512 113),Z3618⟩,⟨⟨Z883,Z6024,Z883,Z883⟩,⟨(R u44 Z1833 44),(R (R Z7463 u16 16) u80 80),(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u113 Z2726 113),Z3879⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (R Z5145 u60 60) u124 124),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u88 (R Z1251 u72 72) 88),Z6504,(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,Z2161,Z2989⟩,⟨⟨(R u65 Z446 65),(R (R Z5486 u39 39) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1445,Z6859,Z1445,Z1445⟩,Z2329,Z3359⟩,⟨⟨Z564,(R (R Z5766 u39 39) u103 103),Z564,Z564⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z7294 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2551 113),Z3729⟩,⟨⟨(R u84 Z971 84),Z6136,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R Z1865 u108 108),(R Z7530 u64 64),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z2771,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5004 u39 39) u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u29 Z1044 29),Z6272,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1954,Z7756,Z1954,Z1954⟩,(R (R Z2834 u103 103) u127 127)⟩,⟨⟨(R u65 Z239 65),Z5218,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1330,Z6612,Z1330,Z1330⟩,Z2229,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5574 u60 60) u124 124),Z499,Z499⟩,⟨(R u93 Z1495 93),Z7011,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u109 Z2365 109),Z3495⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R (R Z5829 u39 39) u60 60) u103 103) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1760 u97 97),(R (R Z7417 u16 16) u80 80),(R Z1760 u97 97),(R Z1760 u97 97)⟩,(R u113 Z2602 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5043,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1124 88),(R (R Z6332 u16 16) u80 80),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1976,Z7805,Z1976,Z1976⟩,(R u88 Z2876 88)⟩,⟨⟨(R Z294 u72 72),(R (R Z5285 u39 39) u103 103),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1369,Z6770,Z1369,Z1369⟩,(R u44 Z2249 44),Z3208⟩,⟨⟨Z522,(R (R Z5660 u60 60) u124 124),Z522,Z522⟩,⟨(R u93 Z1529 93),Z7091,(R u93 Z1529 93),(R u93 Z1529 93)⟩,(R (R Z2484 u80 80) u108 108),Z3575⟩,⟨⟨Z722,(R (R Z5972 u16 16) u80 80),Z722,Z722⟩,⟨(R u44 Z1820 44),(R (R Z7448 u16 16) u80 80),(R u44 Z1820 44),(R u44 Z1820 44)⟩,(R (R Z2653 u20 20) u60 60),Z3854⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z6408,Z1187,Z1187⟩,(R u45 Z2084 45),(R u113 Z2933 113)⟩,⟨⟨(R u8 Z354 8),(R (R Z5461 u60 60) u124 124),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,Z6839,Z1413,Z1413⟩,(R u109 Z2316 109),Z3323⟩,⟨⟨Z550,(R (R Z5722 u60 60) u124 124),Z550,Z550⟩,⟨(R u29 Z1567 29),(R Z7169 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2523 49),Z3639⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6052,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1837,(R (R (R Z7467 u16 16) u64 64) u80 80),Z1837,Z1837⟩,Z2748,Z3883⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5158,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1287 93),Z6524,(R u93 Z1287 93),(R u93 Z1287 93)⟩,Z2180,(R Z2993 u124 124)⟩,⟨⟨Z459,(R (R Z5500 u60 60) u124 124),Z459,Z459⟩,⟨(R u84 Z1453 84),(R Z6880 u64 64),(R u84 Z1453 84),(R u84 Z1453 84)⟩,(R u45 Z2333 45),Z3397⟩,⟨⟨(R u44 Z569 44),(R (R Z5789 u39 39) u103 103),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u88 Z1641 88),(R (R Z7301 u16 16) u80 80),(R u88 Z1641 88),(R u88 Z1641 88)⟩,(R u113 Z2555 113),Z3758⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),Z6180,(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨(R Z1870 u108 108),Z7688,(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z2776,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5013 u39 39) u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),(R (R Z6296 u16 16) u80 80),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1961,(R Z7767 u64 64),Z1961,Z1961⟩,Z2840⟩,⟨⟨(R u8 Z258 8),(R (R Z5232 u60 60) u124 124),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨Z1347,Z6680,Z1347,Z1347⟩,Z2233,(R Z3051 u127 127)⟩,⟨⟨Z503,(R (R Z5595 u60 60) u124 124),Z503,Z503⟩,⟨(R u29 Z1501 29),Z7064,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2386 45),Z3503⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5840 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1765,(R (R (R Z7422 u16 16) u64 64) u80 80),Z1765,Z1765⟩,(R u113 Z2612 113),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5052,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 Z1135 88),(R (R Z6344 u16 16) u80 80),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R u8 Z2045 8),(R u88 Z2882 88)⟩,⟨⟨(R Z299 u72 72),(R (R Z5295 u60 60) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1383,(R (R Z6784 u16 16) u80 80),Z1383,Z1383⟩,(R u44 Z2257 44),Z3304⟩,⟨⟨Z535,(R (R Z5672 u39 39) u103 103),Z535,Z535⟩,⟨(R u93 Z1533 93),Z7128,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2490 49),Z3589⟩,⟨⟨(R Z748 u16 16),Z5992,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1824,(R (R (R Z7452 u16 16) u64 64) u80 80),Z1824,Z1824⟩,(R u84 Z2667 84),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5124 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1231 88),Z6428,(R u88 Z1231 88),(R u88 Z1231 88)⟩,(R u109 Z2121 109),Z2946⟩,⟨⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z5475,(R (R (R u8 Z374 8) u16 16) u24 24),(R (R (R u8 Z374 8) u16 16) u24 24)⟩,⟨Z1425,(R Z6847 u64 64),Z1425,Z1425⟩,(R u109 Z2320 109),Z3328⟩,⟨⟨Z556,(R (R Z5730 u39 39) u103 103),Z556,Z556⟩,⟨(R u93 Z1581 93),(R (R Z7194 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2527 49),Z3649⟩,⟨⟨(R u84 Z923 84),Z6084,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1848,(R (R (R Z7478 u16 16) u64 64) u80 80),Z1848,Z1848⟩,Z2752,Z4908⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5163,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1304 u81 81),Z6548,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R Z2185 u108 108),Z2997⟩,⟨⟨Z478,(R (R Z5513 u39 39) u103 103),Z478,Z478⟩,⟨(R u29 Z1474 29),Z6897,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2337 45),Z3452⟩,⟨⟨Z579,(R (R Z5804 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1655 u80 80),Z7323,(R Z1655 u80 80),(R Z1655 u80 80)⟩,Z2574,Z3763⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),Z6204,(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨(R u109 Z1906 109),(R Z7704 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2782,(R (R Z4958 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4971 u39 39) u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1031 84),Z6228,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1936,Z7738,Z1936,Z1936⟩,Z2787⟩,⟨⟨Z194,Z5176,Z194,Z194⟩,⟨Z1321,Z6572,Z1321,Z1321⟩,(R u44 Z2192 44),(R u63 Z3016 63)⟩,⟨⟨Z489,(R (R Z5543 u39 39) u103 103),Z489,Z489⟩,⟨(R u93 Z1487 93),(R (R Z6937 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2358 109),Z3464⟩,⟨⟨Z594,(R (R Z5814 u60 60) u124 124),Z594,Z594⟩,⟨Z1749,(R (R Z7403 u16 16) u80 80),Z1749,Z1749⟩,(R u49 Z2579 49),Z3773⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5026 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,(R (R Z6312 u16 16) u80 80),Z1095,Z1095⟩,⟨Z1968,Z7785,Z1968,Z1968⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨Z281,Z5259,Z281,Z281⟩,⟨Z1355,(R (R Z6716 u16 16) u80 80),Z1355,Z1355⟩,(R Z2239 u108 108),(R (R Z3180 u61 61) u64 64)⟩,⟨⟨Z508,(R (R Z5622 u60 60) u124 124),Z508,Z508⟩,⟨(R u29 Z1506 29),(R (R Z7073 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u109 Z2412 109),Z3531⟩,⟨⟨(R Z694 u16 16),(R (R Z5863 u60 60) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1812 u97 97) u103 103),(R (R Z7439 u16 16) u80 80),(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u113 Z2617 113),Z3832⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5064,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z6364,Z1167,Z1167⟩,Z2067,(R u49 Z2895 49)⟩,⟨⟨Z340,Z5308,Z340,Z340⟩,⟨Z1406,(R (R Z6791 u16 16) u80 80),Z1406,Z1406⟩,(R u45 Z2301 45),(R (R Z3312 u124 124) u127 127)⟩,⟨⟨Z542,(R (R (R (R Z5684 u39 39) u60 60) u103 103) u124 124),Z542,Z542⟩,⟨(R u29 Z1554 29),Z7139,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2507 113),Z3614⟩,⟨⟨(R Z773 u80 80),Z6012,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1830,(R (R Z7459 u16 16) u80 80),Z1830,Z1830⟩,(R u113 Z2708 113),Z3876⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5136,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1240 84) 88),(R Z6448 u64 64),(R u88 (R u84 Z1240 84) 88),(R u88 (R u84 Z1240 84) 88)⟩,(R u44 Z2151 44),Z2978⟩,⟨⟨(R u65 Z434 65),(R (R Z5481 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1441 84),Z6854,(R u84 Z1441 84),(R u84 Z1441 84)⟩,(R u109 Z2325 109),Z3351⟩,⟨⟨Z561,(R (R Z5750 u60 60) u124 124),Z561,Z561⟩,⟨Z1606,(R (R (R Z7201 u16 16) u64 64) u80 80),Z1606,Z1606⟩,(R u49 Z2532 49),Z3708⟩,⟨⟨(R (R Z959 u17 17) u20 20),(R (R Z6112 u16 16) u80 80),(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1857,(R (R Z7486 u16 16) u80 80),Z1857,Z1857⟩,Z2768,Z4915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4993,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1035 84),Z6244,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1948,Z7744,Z1948,Z1948⟩,(R Z2810 u39 39)⟩,⟨⟨(R u65 Z227 65),(R (R Z5190 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1327,Z6592,Z1327,Z1327⟩,Z2205,Z3041⟩,⟨⟨Z496,(R (R (R (R Z5563 u39 39) u60 60) u103 103) u124 124),Z496,Z496⟩,⟨(R u93 Z1492 93),(R (R Z6944 u16 16) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2362 109),Z3489⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5821 u39 39) u103 103),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1755,(R (R Z7413 u16 16) u80 80),Z1755,Z1755⟩,(R u49 Z2589 49),Z3797⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5033 u39 39) u60 60) u103 103) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1116 u24 24),(R (R Z6320 u16 16) u80 80),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1973,Z7794,Z1973,Z1973⟩,(R u88 Z2870 88)⟩,⟨⟨Z291,Z5281,Z291,Z291⟩,⟨Z1359,(R (R Z6749 u16 16) u80 80),Z1359,Z1359⟩,(R u44 Z2244 44),Z3197⟩,⟨⟨Z512,(R (R Z5647 u60 60) u124 124),Z512,Z512⟩,⟨(R u29 Z1510 29),(R (R Z7078 u16 16) u80 80),(R u29 Z1510 29),(R u29 Z1510 29)⟩,Z2469,Z3564⟩,⟨⟨(R Z719 u80 80),Z5964,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z7444 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R Z2650 u20 20) u60 60),Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5096,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1181 88),Z6388,(R u88 Z1181 88),(R u88 Z1181 88)⟩,(R (R Z2079 u72 72) u103 103),(R u113 Z2921 113)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5440 u60 60) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1410,Z6810,Z1410,Z1410⟩,(R u109 Z2313 109),(R Z3316 u124 124)⟩,⟨⟨Z546,(R (R Z5714 u60 60) u124 124),Z546,Z546⟩,⟨(R u29 Z1564 29),Z7159,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2515 113),Z3619⟩,⟨⟨Z900,(R Z6028 u64 64),Z900,Z900⟩,⟨Z1834,(R (R Z7464 u16 16) u80 80),Z1834,Z1834⟩,Z2731,Z3880⟩⟩,⟨⟨⟨(R u8 Z148 8),Z5146,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u29 Z1255 29),Z6512,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2170,Z2990⟩,⟨⟨(R u65 Z447 65),(R (R Z5491 u60 60) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1447 84),Z6872,(R u84 Z1447 84),(R u84 Z1447 84)⟩,(R u45 Z2330 45),Z3392⟩,⟨⟨Z565,(R (R Z5776 u60 60) u124 124),Z565,Z565⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R Z7296 u16 16) u80 80),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,(R u113 Z2552 113),Z3735⟩,⟨⟨Z979,Z6148,Z979,Z979⟩,⟨(R Z1866 u108 108),(R Z7538 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z2772,(R (R Z4929 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5008,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u29 Z1051 29),Z6276,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1956,Z7757,Z1956,Z1956⟩,(R Z2836 u103 103)⟩,⟨⟨Z244,(R (R Z5219 u60 60) u124 124),Z244,Z244⟩,⟨Z1336,Z6664,Z1336,Z1336⟩,Z2230,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z500,(R (R Z5578 u60 60) u124 124),Z500,Z500⟩,⟨(R u93 Z1496 93),Z7049,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2382,Z3496⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R (R Z5832 u39 39) u60 60) u103 103) u124 124),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1761 u97 97),(R (R Z7418 u16 16) u80 80),(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R u113 Z2603 113),Z3813⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5044 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1125 88),(R (R Z6336 u16 16) u80 80),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2030,Z7806,Z2030,Z2030⟩,Z2877⟩,⟨⟨(R Z295 u72 72),(R (R Z5288 u39 39) u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1370,(R (R Z6780 u16 16) u80 80),Z1370,Z1370⟩,(R u44 Z2251 44),Z3209⟩,⟨⟨Z524,Z5661,Z524,Z524⟩,⟨(R u93 Z1530 93),Z7103,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R Z2485 u80 80),Z3581⟩,⟨⟨Z724,Z5976,Z724,Z724⟩,⟨Z1821,(R (R Z7449 u16 16) u80 80),Z1821,Z1821⟩,(R (R Z2654 u20 20) u60 60),Z3855⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5107 u39 39) u103 103),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1200,Z6412,Z1200,Z1200⟩,(R u109 Z2110 109),(R u113 Z2934 113)⟩,⟨⟨(R u8 Z357 8),(R (R Z5465 u39 39) u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1414,Z6840,Z1414,Z1414⟩,(R u109 Z2317 109),Z3324⟩,⟨⟨Z551,(R (R Z5725 u39 39) u103 103),Z551,Z551⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z7173 u16 16) u80 80),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,(R u49 Z2524 49),Z3641⟩,⟨⟨(R Z908 u17 17),Z6060,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u44 Z1838 44),(R (R Z7475 u16 16) u80 80),(R u44 Z1838 44),(R u44 Z1838 44)⟩,Z2749,Z3884⟩⟩,⟨⟨⟨(R u84 Z175 84),Z5159,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u93 Z1292 93),Z6528,(R u93 Z1292 93),(R u93 Z1292 93)⟩,Z2182,(R Z2994 u124 124)⟩,⟨⟨Z471,Z5501,Z471,Z471⟩,⟨(R u84 Z1456 84),(R Z6882 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,(R u45 Z2334 45),Z3417⟩,⟨⟨Z573,(R (R (R (R Z5793 u39 39) u60 60) u103 103) u124 124),Z573,Z573⟩,⟨(R u88 Z1643 88),(R (R Z7303 u16 16) u80 80),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u113 Z2556 113),Z3759⟩,⟨⟨(R u84 Z1017 84),Z6184,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1871,Z7689,Z1871,Z1871⟩,Z2777,Z4954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5018 u60 60) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),(R (R Z6298 u16 16) u80 80),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1962,(R Z7768 u64 64),Z1962,Z1962⟩,Z2841⟩,⟨⟨(R u8 Z261 8),(R (R Z5244 u60 60) u124 124),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1349,Z6692,Z1349,Z1349⟩,Z2235,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z504,(R (R Z5600 u39 39) u103 103),Z504,Z504⟩,⟨(R u29 Z1502 29),(R (R Z7068 u16 16) u80 80),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u63 (R u45 Z2394 45) 63),Z3505⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5844 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1788 u33 33) u39 39),(R (R Z7434 u16 16) u80 80),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,(R u113 Z2613 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5054 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1137 88),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u8 Z2046 8),Z2883⟩,⟨⟨Z300,(R (R Z5300 u60 60) u124 124),Z300,Z300⟩,⟨Z1386,(R (R Z6785 u16 16) u80 80),Z1386,Z1386⟩,(R u44 Z2260 44),Z3305⟩,⟨⟨Z536,Z5673,Z536,Z536⟩,⟨(R u93 Z1534 93),Z7129,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2492 49),Z3591⟩,⟨⟨Z750,Z5996,Z750,Z750⟩,⟨(R u44 Z1826 44),(R (R Z7453 u16 16) u80 80),(R u44 Z1826 44),(R u44 Z1826 44)⟩,(R u84 Z2670 84),Z3868⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5127,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u84 Z1232 84) 88),Z6432,(R u88 (R u84 Z1232 84) 88),(R u88 (R u84 Z1232 84) 88)⟩,(R u109 Z2122 109),Z2952⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z5476,(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R (R Z1437 u20 20) u60 60),Z6848,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,(R u109 Z2321 109),Z3333⟩,⟨⟨Z557,(R (R Z5735 u60 60) u124 124),Z557,Z557⟩,⟨(R u93 Z1582 93),(R (R Z7196 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2528 49),Z3668⟩,⟨⟨Z926,Z6092,Z926,Z926⟩,⟨Z1850,(R (R Z7481 u16 16) u80 80),Z1850,Z1850⟩,Z2754,Z4911⟩⟩,⟨⟨⟨Z182,(R (R Z5165 u39 39) u103 103),Z182,Z182⟩,⟨Z1307,Z6552,Z1307,Z1307⟩,(R Z2186 u108 108),(R Z2998 u124 124)⟩,⟨⟨Z479,(R (R Z5518 u60 60) u124 124),Z479,Z479⟩,⟨(R (R u29 Z1483 29) u61 61),Z6923,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,(R u45 Z2338 45),Z3455⟩,⟨⟨(R u44 Z580 44),Z5807,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1712,Z7395,Z1712,Z1712⟩,Z2575,Z3764⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),Z6212,(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨(R u109 Z1917 109),(R Z7711 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2783,Z4960⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4983 u39 39) u103 103),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u88 (R u84 Z1032 84) 88),(R (R Z6234 u16 16) u80 80),(R u88 (R u84 Z1032 84) 88),(R u88 (R u84 Z1032 84) 88)⟩,⟨Z1937,Z7739,Z1937,Z1937⟩,(R u63 Z2796 63)⟩,⟨⟨(R u1 Z195 1),(R (R Z5180 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,Z6580,Z1322,Z1322⟩,(R u44 Z2197 44),(R u63 Z3017 63)⟩,⟨⟨Z491,(R (R Z5551 u39 39) u103 103),Z491,Z491⟩,⟨(R u93 Z1488 93),(R (R Z6938 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2359 109),Z3465⟩,⟨⟨Z605,(R (R Z5817 u39 39) u103 103),Z605,Z605⟩,⟨Z1751,(R (R Z7407 u16 16) u80 80),Z1751,Z1751⟩,(R u49 Z2586 49),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5027,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1102,(R (R Z6314 u16 16) u80 80),Z1102,Z1102⟩,⟨Z1969,Z7787,Z1969,Z1969⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨Z282,(R (R Z5265 u60 60) u124 124),Z282,Z282⟩,⟨Z1356,(R (R Z6733 u16 16) u80 80),Z1356,Z1356⟩,(R Z2240 u108 108),(R (R Z3181 u61 61) u64 64)⟩,⟨⟨Z509,Z5623,Z509,Z509⟩,⟨(R u29 Z1507 29),(R (R Z7074 u16 16) u80 80),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2421 109),Z3533⟩,⟨⟨(R Z695 u16 16),Z5864,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z7440 u16 16) u80 80),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2626,Z3841⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5070 u60 60) u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1172 u24 24),Z6366,(R Z1172 u24 24),(R Z1172 u24 24)⟩,Z2068,(R u49 Z2902 49)⟩,⟨⟨Z343,(R (R Z5310 u60 60) u124 124),Z343,Z343⟩,⟨Z1407,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1407,Z1407⟩,(R u45 Z2303 45),(R (R Z3313 u124 124) u127 127)⟩,⟨⟨Z543,(R (R Z5690 u60 60) u124 124),Z543,Z543⟩,⟨(R u29 Z1555 29),Z7141,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2508 113),Z3615⟩,⟨⟨(R Z774 u80 80),Z6016,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1831,(R (R (R Z7460 u16 16) u64 64) u80 80),Z1831,Z1831⟩,(R u113 Z2713 113),Z3877⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5139,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 Z1242 88),Z6496,(R u88 Z1242 88),(R u88 Z1242 88)⟩,(R u44 Z2152 44),Z2979⟩,⟨⟨(R u65 Z440 65),(R (R Z5484 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1442,(R Z6855 u64 64),Z1442,Z1442⟩,(R u109 Z2326 109),Z3352⟩,⟨⟨Z562,(R (R Z5764 u39 39) u103 103),Z562,Z562⟩,⟨(R (R Z1627 u16 16) u24 24),Z7249,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,(R u113 Z2549 113),Z3719⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6120,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1860,(R (R (R Z7487 u16 16) u64 64) u80 80),Z1860,Z1860⟩,Z2769,(R (R Z4918 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4999 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1039 84),Z6252,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1951,Z7745,Z1951,Z1951⟩,Z2817⟩,⟨⟨(R u65 Z232 65),Z5213,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1328,Z6596,Z1328,Z1328⟩,Z2209,Z3045⟩,⟨⟨Z497,(R (R Z5564 u39 39) u103 103),Z497,Z497⟩,⟨(R u93 Z1493 93),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2363 109),Z3491⟩,⟨⟨(R Z615 u108 108),(R (R Z5824 u39 39) u103 103),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1756,(R (R Z7414 u16 16) u80 80),Z1756,Z1756⟩,(R u49 Z2590 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5034 u39 39) u103 103),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1117 u24 24),(R (R Z6326 u16 16) u80 80),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1974,(R Z7795 u64 64),Z1974,Z1974⟩,Z2871⟩,⟨⟨Z292,(R (R Z5282 u60 60) u124 124),Z292,Z292⟩,⟨Z1360,(R (R Z6764 u16 16) u80 80),Z1360,Z1360⟩,(R u44 Z2246 44),Z3205⟩,⟨⟨Z518,(R (R Z5650 u60 60) u124 124),Z518,Z518⟩,⟨(R u93 Z1527 93),(R (R Z7080 u16 16) u80 80),(R u93 Z1527 93),(R u93 Z1527 93)⟩,Z2475,Z3566⟩,⟨⟨(R Z720 u80 80),Z5968,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1818,(R (R Z7445 u16 16) u80 80),Z1818,Z1818⟩,(R Z2651 u20 20),Z3850⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5098,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u88 Z1184 88),Z6392,(R u88 Z1184 88),(R u88 Z1184 88)⟩,(R (R Z2080 u72 72) u103 103),(R u113 Z2927 113)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z5446 u39 39) u103 103),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1411,Z6831,Z1411,Z1411⟩,(R u109 Z2314 109),Z3318⟩,⟨⟨Z547,(R (R Z5717 u39 39) u103 103),Z547,Z547⟩,⟨(R u29 Z1565 29),Z7167,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3620⟩,⟨⟨Z901,Z6036,Z901,Z901⟩,⟨(R u44 Z1835 44),(R (R Z7465 u16 16) u80 80),(R u44 Z1835 44),(R u44 Z1835 44)⟩,Z2734,Z3881⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (R Z5154 u60 60) u124 124),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨(R u93 Z1281 93),Z6516,(R u93 Z1281 93),(R u93 Z1281 93)⟩,Z2171,Z2991⟩,⟨⟨(R u65 Z452 65),(R (R Z5496 u60 60) u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1450 84),Z6874,(R u84 Z1450 84),(R u84 Z1450 84)⟩,(R u45 Z2331 45),Z3393⟩,⟨⟨Z567,(R (R Z5783 u60 60) u124 124),Z567,Z567⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z7298 u16 16) u80 80),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,(R u113 Z2553 113),Z3741⟩,⟨⟨Z980,Z6164,Z980,Z980⟩,⟨(R Z1868 u108 108),Z7557,(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z2774,Z4931⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5009 u60 60) u124 124),Z35,Z35⟩,⟨(R u93 Z1070 93),Z6280,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1957,(R Z7762 u64 64),Z1957,Z1957⟩,(R (R Z2837 u103 103) u127 127)⟩,⟨⟨Z247,Z5220,Z247,Z247⟩,⟨Z1341,Z6668,Z1341,Z1341⟩,Z2231,(R Z3049 u124 124)⟩,⟨⟨Z501,Z5579,Z501,Z501⟩,⟨(R u93 Z1498 93),(R (R Z7053 u16 16) u80 80),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u45 Z2383 45),Z3498⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5833 u39 39) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1762 u97 97),(R (R Z7419 u16 16) u80 80),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R u113 Z2604 113),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5045,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u88 Z1133 88),(R (R Z6341 u16 16) u80 80),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u8 Z2043 8),Z7843,(R u8 Z2043 8),(R u8 Z2043 8)⟩,Z2880⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z5289 u39 39) u60 60) u103 103) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1376,(R (R Z6782 u16 16) u80 80),Z1376,Z1376⟩,(R u44 Z2253 44),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z525,Z5666,Z525,Z525⟩,⟨(R u93 Z1531 93),Z7120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R (R Z2486 u80 80) u108 108),Z3582⟩,⟨⟨(R Z745 u16 16),Z5980,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1822,(R (R Z7450 u16 16) u80 80),Z1822,Z1822⟩,Z2660,Z3857⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5112 u60 60) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1228 84) 88),Z6416,(R u88 (R u84 Z1228 84) 88),(R u88 (R u84 Z1228 84) 88)⟩,(R u109 Z2115 109),(R u113 Z2939 113)⟩,⟨⟨(R u8 Z360 8),(R (R Z5470 u60 60) u124 124),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1416,Z6842,Z1416,Z1416⟩,(R u109 Z2318 109),Z3325⟩,⟨⟨Z554,(R (R Z5728 u39 39) u103 103),Z554,Z554⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z7191 u16 16) u80 80),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,(R u49 Z2525 49),Z3642⟩,⟨⟨(R u84 Z920 84),Z6068,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1845,(R (R Z7476 u16 16) u80 80),Z1845,Z1845⟩,Z2750,Z3885⟩⟩,⟨⟨⟨Z176,Z5161,Z176,Z176⟩,⟨(R u93 Z1293 93),Z6536,(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R Z2183 u108 108),(R Z2995 u124 124)⟩,⟨⟨Z472,Z5504,Z472,Z472⟩,⟨(R Z1462 u124 124),(R Z6883 u64 64),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2335 45),Z3427⟩,⟨⟨(R u44 Z574 44),Z5796,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u88 Z1647 88),(R (R Z7305 u16 16) u80 80),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u113 Z2557 113),Z3761⟩,⟨⟨(R u84 Z1018 84),Z6192,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1894 u33 33) u39 39),(R Z7696 u64 64),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,Z2780,Z4955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5021 u39 39) u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),(R (R Z6300 u16 16) u80 80),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1963,Z7770,Z1963,Z1963⟩,Z2843⟩,⟨⟨(R u8 Z262 8),Z5247,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1352,Z6696,Z1352,Z1352⟩,(R Z2236 u108 108),(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z505,(R (R Z5605 u60 60) u124 124),Z505,Z505⟩,⟨(R u29 Z1503 29),(R (R Z7069 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u45 Z2395 45),Z3506⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5847 u60 60) u124 124),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R Z1789 u33 33),(R (R Z7435 u16 16) u80 80),(R Z1789 u33 33),(R Z1789 u33 33)⟩,(R u113 Z2614 113),Z3827⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5058,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1146,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1146,Z1146⟩,(R u8 Z2048 8),(R u88 Z2884 88)⟩,⟨⟨(R u8 Z302 8),(R (R Z5304 u60 60) u124 124),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1394,(R (R Z6787 u16 16) u80 80),Z1394,Z1394⟩,(R (R u44 Z2266 44) u60 60),Z3306⟩,⟨⟨Z537,(R (R Z5677 u60 60) u124 124),Z537,Z537⟩,⟨(R u93 Z1535 93),Z7131,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2496 49),Z3595⟩,⟨⟨Z768,Z5998,Z768,Z768⟩,⟨(R u44 Z1827 44),(R (R Z7455 u16 16) u80 80),(R u44 Z1827 44),(R u44 Z1827 44)⟩,(R Z2675 u124 124),Z3873⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5129,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1234 84) 88),Z6436,(R u88 (R u84 Z1234 84) 88),(R u88 (R u84 Z1234 84) 88)⟩,(R Z2133 u97 97),Z2965⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5477,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R (R Z1438 u20 20) u60 60),Z6850,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,(R u109 Z2322 109),Z3335⟩,⟨⟨Z558,(R (R Z5740 u60 60) u124 124),Z558,Z558⟩,⟨(R u93 Z1590 93),(R (R Z7198 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2529 49),Z3672⟩,⟨⟨(R Z934 u81 81),Z6096,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1851,(R (R Z7483 u16 16) u80 80),Z1851,Z1851⟩,Z2755,Z4912⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5168 u39 39) u103 103),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1309,Z6560,Z1309,Z1309⟩,Z2187,Z2999⟩,⟨⟨Z483,Z5521,Z483,Z483⟩,⟨(R u93 Z1484 93),Z6930,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2339 45),Z3456⟩,⟨⟨(R u44 Z581 44),(R (R Z5808 u60 60) u124 124),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1735 u33 33),(R (R Z7398 u16 16) u80 80),(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R u49 Z2576 49),Z3765⟩,⟨⟨(R u88 (R u84 Z1026 84) 88),Z6216,(R u88 (R u84 Z1026 84) 88),(R u88 (R u84 Z1026 84) 88)⟩,⟨(R (R Z1920 u97 97) u103 103),Z7723,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2784,Z4962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22697 ok22697)
