import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s38661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841377) (lf 130854232637496) (lf 57349)) (node (lf 8486322024707362447522) (lf 94562496806956) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125908377247941) (lf 7379508363183486566428) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353237) (lf 1135006070465888308) (lf 16980353237) (lf 16980353237))) (node (node (lf 10537246853) (lf 3440941) (lf 9445705821332718682126) (lf 10537246853)) (node (lf 12819226791) (lf 13422362691) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114947140) (lf 783713200876404766) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7852564549) (lf 1144037459110920256) (lf 7852564549) (lf 7852564549))) (node (node (lf 1237015) (lf 3359067) (lf 8781695121958818873412) (lf 1237015)) (node (lf 65424633258023) (lf 711652308303462424) (lf 65424633258023) (lf 65424633258023)) (node (lf 48933972254741) (lf 7527172394363048755240) (lf 48933972254741) (lf 48933972254741)) (node (lf 130307900154029) (lf 16845946950) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 990895282651873420) (lf 918823944382414872) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1466523) (lf 112160387203096) (lf 1466523) (lf 1466523)) (node (lf 53332287348761) (lf 123156845821996) (lf 53332287348761) (lf 53332287348761)) (node (lf 1103514964915290292) (lf 1153049058358591592) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1335443) (lf 3162371) (lf 129755660517446) (lf 1335443)) (node (lf 128105521160357) (lf 11677491246) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 963856087936139292) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101321431) (lf 138550545711156) (lf 15101321431) (lf 15101321431))) (node (node (lf 11745222795) (lf 3178809) (lf 9445669795834234535956) (lf 11745222795)) (node (lf 3691405331) (lf 1135019269370642508) (lf 3691405331) (lf 3691405331)) (node (lf 8707800064226900869260) (lf 954849988058808350) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7047274567) (lf 139651399532616) (lf 7047274567) (lf 7047274567))) (node (node (lf 118209782161559) (lf 3178857) (lf 9076870049835984470086) (lf 118209782161559)) (node (lf 135801968320663) (lf 9371702677753190219800) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510599237781) (lf 139649252048936) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735087) (lf 17181139072) (lf 8523735087) (lf 8523735087))) (node (node (lf 6509813785) (lf 85766202220572) (lf 6509813785) (lf 6509813785)) (node (lf 12685058221) (lf 9372080980121890029592) (lf 12685058221) (lf 12685058221)) (node (lf 123709622395033) (lf 7822239238048180518958) (lf 123709622395033) (lf 123709622395033)) (node (lf 135805189939383) (lf 90169483231246) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 1105927) (lf 3211535) (lf 130857453863016) (lf 1105927)) (node (lf 59926403964941) (lf 954863182198366262) (lf 59926403964941) (lf 59926403964941)) (node (lf 57730333745221) (lf 7896161312436369653788) (lf 57730333745221) (lf 57730333745221)) (node (lf 141302345474265) (lf 116560447045686) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 12013723795) (lf 3293509) (lf 9003056033251550101540) (lf 12013723795)) (node (lf 64325255864341) (lf 15033172035) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920488879407054862) (lf 9298122870339612098590) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 9076870068535266164902) (lf 9371909876321398472788) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 31337759301653) (lf 3277175) (lf 9445777919608686968920) (lf 31337759301653)) (node (lf 31339638497305) (lf 7822203197156533583896) (lf 31339638497305) (lf 31339638497305)) (node (lf 48934106488855) (lf 9371756731943835041836) (lf 48934106488855) (lf 48934106488855)) (node (lf 8657936465) (lf 1107986673805738040) (lf 8657936465) (lf 8657936465))) (node (node (lf 1351717) (lf 756694358199435294) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 756690503600504860) (lf 8523341871) (lf 8523341871)) (node (lf 104576584825608356753915930) (lf 8265042160611307880494) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792889672658419804) (lf 101165136543766) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 11476770955) (lf 3522847) (lf 8781478918390379118604) (lf 11476770955)) (node (lf 15906349229) (lf 123151745286179) (lf 15906349229) (lf 15906349229)) (node (lf 1044953874766045382) (lf 756691603112132638) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1925351) (lf 963882476215304256) (lf 1925351) (lf 1925351))) (node (node (lf 86321931657349) (lf 3457359) (lf 8781587028970692018232) (lf 86321931657349)) (node (lf 134702591025301) (lf 6420169582758764707864) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101206729) (lf 810740296198815784) (lf 15101206729) (lf 15101206729)) (node (lf 15906726091) (lf 16845471756) (lf 15906726091) (lf 15906726091))) (node (node (lf 118759605084308) (lf 3473791) (lf 9445831974898843418734) (lf 118759605084308)) (node (lf 516147) (lf 8264961083723387158552) (lf 516147) (lf 516147)) (node (lf 118211661586583) (lf 109962706092076) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007157) (lf 1044949473161969744) (lf 2007157) (lf 2007157))) (node (node (lf 8412526040113556504708) (lf 10603749406) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 614467) (lf 8264916049926136627228) (lf 614467) (lf 614467)) (node (lf 1810525) (lf 9371909855430677545006) (lf 1810525) (lf 1810525)) (node (lf 70927023792239) (lf 101166210285606) (lf 70927023792239) (lf 70927023792239))))) (node (node (node (node (lf 1106053) (lf 70927023611969) (lf 108864805060676) (lf 1106053)) (node (lf 1384489) (lf 918841537910636588) (lf 1384489) (lf 1384489)) (node (lf 8412670172896167502018) (lf 98966515908636) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16980353181) (lf 8265060178308352278580) (lf 16980353181) (lf 16980353181))) (node (node (lf 13758603405) (lf 3359023) (lf 9076870019049658892302) (lf 13758603405)) (node (lf 16040583343) (lf 1144024264971190339) (lf 16040583343) (lf 16040583343)) (node (lf 100344827939107644646129676) (lf 9371729702649489375262) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16443580645) (lf 7822338331533634011208) (lf 16443580645) (lf 16443580645))) (node (node (lf 47832447049751) (lf 3490139) (lf 9445831951809099235396) (lf 47832447049751)) (node (lf 93696104730988573316399126) (lf 8264852997332330070040) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 8265060171711282511912) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127393965) (lf 16846094424) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 86441664369572064459407374) (lf 963877532842246168) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150015983770) (lf 8265096191712208519192) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 48933972287513) (lf 139649520484396) (lf 48933972287513) (lf 48933972287513)) (node (lf 69826975031351) (lf 1153059509154873452) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 118761215164496) (lf 2483134469)) (node (lf 3154485291) (lf 1144009971319988270) (lf 3154485291) (lf 3154485291)) (node (lf 1035937878814244998) (lf 1144000075715313692) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 14967038111) (lf 918834384642506806) (lf 14967038111) (lf 14967038111))) (node (node (lf 783713206178758790) (lf 3473723) (lf 9076870022348193775636) (lf 783713206178758790)) (node (lf 16308936883) (lf 14228414548) (lf 16308936883) (lf 16308936883)) (node (lf 5436432455) (lf 1134993975837982750) (lf 5436432455) (lf 5436432455)) (node (lf 7986798631) (lf 9298113888429124780108) (lf 7986798631) (lf 7986798631))) (node (node (lf 100615985488007) (lf 3375473) (lf 8707836094666878156880) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 774702703086764056) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 134705007206597) (lf 7379481350381815316524) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696983726) (lf 891797947900542990) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 6510092317) (lf 918820090991370268) (lf 6510092317) (lf 6510092317)) (node (lf 16980091053) (lf 6641539521041959993372) (lf 16980091053) (lf 16980091053)) (node (lf 1008925627905540248) (lf 9371765740242601426990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1112522164304265398) (lf 118756785979406) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2617434119) (lf 3277077) (lf 130857722298476) (lf 2617434119)) (node (lf 11068532857727317475340) (lf 1135007169977540662) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 128106595147973) (lf 9371900838335818137628) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714764496) (lf 9298167919530025418806) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 29139004497941) (lf 3227975) (lf 7231952430489609371686) (lf 29139004497941)) (node (lf 93091568025198314593222676) (lf 1144037461594194016) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6510223437) (lf 9371954882630858309662) (lf 6510223437) (lf 6510223437)) (node (lf 128108608430249) (lf 139652204838996) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 48932092846103) (lf 3219847) (lf 9445804941206451241048) (lf 48932092846103)) (node (lf 101717107974297) (lf 9297942723055982067736) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215151174) (lf 100067101294636) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1657395038999380048) (lf 936856480001851419) (lf 1657395038999380048) (lf 1657395038999380048))) (node (node (lf 88255274414891845003001860) (lf 810734798842003486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 7895963154052764991516) (lf 17114325175) (lf 17114325175)) (node (lf 2056413) (lf 7896125293534955274286) (lf 2056413) (lf 2056413)) (node (lf 114852565098911132447113276) (lf 130851950936086) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13624500363) (lf 3195173) (lf 8560226075896518934540) (lf 13624500363)) (node (lf 1433647) (lf 524323) (lf 1433647) (lf 1433647)) (node (lf 876619) (lf 8264898036627138740254) (lf 876619) (lf 876619)) (node (lf 1990891) (lf 1144026463994478656) (lf 1990891) (lf 1990891))) (node (node (lf 117108257235077) (lf 3391829) (lf 8781695115361749106744) (lf 117108257235077)) (node (lf 134702322458773) (lf 7379400274593406222360) (lf 134702322458773) (lf 134702322458773)) (node (lf 7718215763) (lf 8264952085320225423400) (lf 7718215763) (lf 7718215763)) (node (lf 15772246187) (lf 16845537300) (lf 15772246187) (lf 15772246187))) (node (node (lf 1286299) (lf 878287699444989976) (lf 1286299) (lf 1286299)) (node (lf 1007659) (lf 900803493190172696) (lf 1007659) (lf 1007659)) (node (lf 135804116066455) (lf 7896125292435443646508) (lf 135804116066455) (lf 135804116066455)) (node (lf 13724904574675183108148) (lf 1071971068778758224) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 56628003282983) (lf 1135014319085289502) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663171) (lf 6715398554930970476572) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 138550143057966) (lf 6510321693) (lf 6510321693)) (node (lf 115457138711704186097745982) (lf 118758396592166) (lf 115457138711704186097745982) (lf 115457138711704186097745982))))) (node (node (node (node (lf 1597573) (lf 8657838145) (lf 129755526299716) (lf 1597573)) (node (lf 57728185999397) (lf 11544059948) (lf 57728185999397) (lf 57728185999397)) (node (lf 8412670172895966150788) (lf 7822239228152575868956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8523620447) (lf 8265096207105371308084) (lf 8523620447) (lf 8523620447))) (node (node (lf 112711552835717) (lf 3522863) (lf 8560117993903508357140) (lf 112711552835717)) (node (lf 8781505959233624260750) (lf 963882476215304259) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 9297969747952281223198) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676933) (lf 9371864833728054919240) (lf 15906676933) (lf 15906676933))) (node (node (lf 87421443301523) (lf 3408225) (lf 9076734941847163109446) (lf 87421443301523)) (node (lf 105015777091735) (lf 6641584554839210524696) (lf 105015777091735) (lf 105015777091735)) (node (lf 102762974726248130400518164) (lf 8265096200508301541416) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1135037413930401964) (lf 16846258284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 999886538786652302) (lf 13087473688) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362575901) (lf 8265105198911463276568) (lf 4362575901) (lf 4362575901)) (node (lf 119311441764553) (lf 7379508373079091216430) (lf 119311441764553) (lf 119311441764553)) (node (lf 13798700558169410289718) (lf 1130538762775740532) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 134154378182736) (lf 4630814725)) (node (lf 11611234443) (lf 963869282075697204) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 9298059818845317169180) (lf 44535120453701) (lf 44535120453701)) (node (lf 6510321745) (lf 12214337590) (lf 6510321745) (lf 6510321745))) (node (node (lf 1712269) (lf 3408193) (lf 8707908120375079010326) (lf 1712269)) (node (lf 1482805) (lf 1144030862041055299) (lf 1482805) (lf 1482805)) (node (lf 7449862225) (lf 7822338308443889827870) (lf 7449862225) (lf 7449862225)) (node (lf 15638257863) (lf 123158993305676) (lf 15638257863) (lf 15638257863))) (node (node (lf 6715326495144419672198) (lf 3506545) (lf 9445777915210640457808) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 7895981166252251250712) (lf 35737953558581) (lf 35737953558581)) (node (lf 8117540287063797563540) (lf 95669054717996) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1144045712696983726) (lf 1130534357884059662) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 303139) (lf 1008895937198424092) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 7895918118056491204636) (lf 4362592311) (lf 4362592311)) (node (lf 761931) (lf 963865983540789294) (lf 761931) (lf 761931)) (node (lf 1040507) (lf 107762072190996) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208351879) (lf 3391773) (lf 135255903092846) (lf 11208351879)) (node (lf 11611234469) (lf 109964249595968) (lf 11611234469) (lf 11611234469)) (node (lf 119311039013061) (lf 9371909845535072895004) (lf 119311039013061) (lf 119311039013061)) (node (lf 1153045214430691536) (lf 918844280247222336) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 83418980840614172431630340) (lf 3391821) (lf 9445561719338782097446) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 16913031292) (lf 99517816152213) (lf 99517816152213)) (node (lf 794705) (lf 7822194198753371848744) (lf 794705) (lf 794705)) (node (lf 1049465172316979368) (lf 138552827412566) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5973155865) (lf 3441021) (lf 9445795942803289505896) (lf 5973155865)) (node (lf 101717040857256) (lf 7896017195049270280216) (lf 101717040857256) (lf 101717040857256)) (node (lf 103367511432038389123694614) (lf 963864884029161516) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7852679251) (lf 1062957272454234180) (lf 7852679251) (lf 7852679251))) (node (node (lf 125906229469349) (lf 918821190502998046) (lf 125906229469349) (lf 125906229469349)) (node (lf 1144019320927797406) (lf 9371702679952213475356) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 2056415) (lf 9371864819434403758126) (lf 2056415) (lf 2056415)) (node (lf 141304224653501) (lf 108862657576996) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 42333143932933) (lf 3162407) (lf 9445777877827245113356) (lf 42333143932933)) (node (lf 11142112669538808283150) (lf 138549404860480) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 15772246155) (lf 6715389548831227346974) (lf 15772246155) (lf 15772246155)) (node (lf 1990819) (lf 1135023662652096576) (lf 1990819) (lf 1990819))) (node (node (lf 117110136348821) (lf 3359063) (lf 9445840952411284226104) (lf 117110136348821)) (node (lf 9002839869819446395028) (lf 8264843990133075312664) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916691) (lf 900812289283194920) (lf 14295916691) (lf 14295916691)) (node (lf 68726792478797) (lf 11141341222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1286173) (lf 774702703288090648) (lf 1286173) (lf 1286173)) (node (lf 1548459) (lf 1008889885857677336) (lf 1548459) (lf 1548459)) (node (lf 9076770979996205891734) (lf 9371864818334892130348) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 134706483601589) (lf 1071975465952673819) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88859811084653856798556166) (lf 954855485616750627) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926681079912863791333380) (lf 7822203199355556839452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369933) (lf 8264961099116549947444) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 134151559610406) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1597575) (lf 141304291885280) (lf 140750642741316) (lf 1597575)) (node (lf 15637749927) (lf 95668450885678) (lf 15637749927) (lf 15637749927)) (node (lf 4899528711) (lf 9297978754052024352796) (lf 4899528711) (lf 4899528711)) (node (lf 6376054815) (lf 9371909858729212428340) (lf 6376054815) (lf 6376054815))) (node (node (lf 3154239495) (lf 3473717) (lf 8560172037099036901396) (lf 3154239495)) (node (lf 1417385) (lf 13690830915) (lf 1417385) (lf 1417385)) (node (lf 130306960629957) (lf 9297978755151535980574) (lf 130306960629957) (lf 130306960629957)) (node (lf 15369543845) (lf 123158724870216) (lf 15369543845) (lf 15369543845))) (node (node (lf 100615985504407) (lf 3539297) (lf 8707908146763358076998) (lf 100615985504407)) (node (lf 135802102669463) (lf 7527028270378879615000) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470319301) (lf 123156577386536) (lf 134704470319301) (lf 134704470319301)) (node (lf 7449960495) (lf 16846323828) (lf 7449960495) (lf 7449960495))) (node (node (lf 2080612377) (lf 878288799225069596) (lf 2080612377) (lf 2080612377)) (node (lf 8389107765) (lf 123155503644696) (lf 8389107765) (lf 8389107765)) (node (lf 119311441666201) (lf 9371756733043346669614) (lf 119311441666201) (lf 119311441666201)) (node (lf 135805995245751) (lf 127552744914956) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 129756868477016) (lf 11074183301)) (node (lf 15771984011) (lf 13087703092) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874311) (lf 8265060165114212745244) (lf 57729796874311) (lf 57729796874311)) (node (lf 123710025179345) (lf 7896125297933001785398) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 5570224147) (lf 3547567) (lf 7305739405685070168100) (lf 5570224147)) (node (lf 29140480991253) (lf 14362894422) (lf 29140480991253) (lf 29140480991253)) (node (lf 7449665551) (lf 8265096195010743402526) (lf 7449665551) (lf 7449665551)) (node (lf 16040911015) (lf 139651667968076) (lf 16040911015) (lf 16040911015))) (node (node (lf 7896026205551489900678) (lf 3277173) (lf 9445804936808404729936) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 9371720692151699734552) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834291348) (lf 7527082324569524437036) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8657952873) (lf 1153002877058244628) (lf 8657952873) (lf 8657952873))) (node (node (lf 1351843) (lf 10469531676) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 9371657643955939688476) (lf 4228309039) (lf 4228309039)) (node (lf 778267) (lf 1144009971319963694) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 127553281785876) (lf 2056435) (lf 2056435)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 7305649320498383061004) (lf 13356032135)) (node (lf 12684992677) (lf 116553870237760) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 138548935098396) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1925349) (lf 13422362688) (lf 1925349) (lf 1925349))) (node (node (lf 117108257235091) (lf 3539277) (lf 8707746009480191049784) (lf 117108257235091)) (node (lf 103916265447573) (lf 1144052852273938499) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510223433) (lf 6715398561528040243240) (lf 6510223433) (lf 6510223433)) (node (lf 1925227) (lf 139653010145376) (lf 1925227) (lf 1925227))) (node (node (lf 119309428007061) (lf 3359103) (lf 9445840978799563292776) (lf 119309428007061)) (node (lf 499763) (lf 819738699360550936) (lf 499763) (lf 499763)) (node (lf 135804250415303) (lf 1144008871808335916) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880275) (lf 1044943975603830854) (lf 16577880275) (lf 16577880275))) (node (node (lf 6641602578041397330052) (lf 1008895937332641822) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8657575993) (lf 7379472334386467536924) (lf 8657575993) (lf 8657575993)) (node (lf 1728667) (lf 9371900848231422787630) (lf 1728667) (lf 1728667)) (node (lf 9445872513900345000124) (lf 129753378816036) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11610988683) (lf 3326247) (lf 8781397854696597929998) (lf 11610988683)) (node (lf 11142328850567594819598) (lf 139648916504640) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162629) (lf 8264916051025648255006) (lf 59928820162629) (lf 59928820162629)) (node (lf 7852597349) (lf 1135024762163740736) (lf 7852597349) (lf 7852597349))) (node (node (lf 7822230220957885309074) (lf 3490135) (lf 8707800059272789360708) (lf 7822230220957885309074)) (node (lf 31339772796967) (lf 6198817661073102192664) (lf 31339772796967) (lf 31339772796967)) (node (lf 1744981) (lf 1008898681950699560) (lf 1744981) (lf 1744981)) (node (lf 7315497005) (lf 16845832248) (lf 7315497005) (lf 7315497005))) (node (node (lf 121506572181645) (lf 89620398735384) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564843) (lf 109961363914776) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 8265105209906579554348) (lf 53332287348821) (lf 53332287348821)) (node (lf 134705544077493) (lf 1130533264412213352) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 100616656707719) (lf 783720897659125804) (lf 100616656707719) (lf 100616656707719)) (node (lf 125907840344261) (lf 9297942725255005323292) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 954862082686713908) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099197104318) (lf 114361557975096) (lf 9445881521099197104318) (lf 9445881521099197104318)))))) (node (node (node (node (node (lf 155655) (lf 70927023841345) (lf 134152767569976) (lf 155655)) (node (lf 8486285992611741450374) (lf 107213926957100) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 117111747289221) (lf 7527082315773431414812) (lf 117111747289221) (lf 117111747289221)) (node (lf 14832803997) (lf 1144013269854847028) (lf 14832803997) (lf 14832803997))) (node (node (lf 11610988677) (lf 3457325) (lf 8781695092272004923406) (lf 11610988677)) (node (lf 11745419407) (lf 13423370312) (lf 11745419407) (lf 11745419407)) (node (lf 100344237589254090412032012) (lf 7822203200455068467230) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7852564517) (lf 16912449600) (lf 7852564517) (lf 7852564517))) (node (node (lf 30238650343447) (lf 3391835) (lf 9445777908613570691140) (lf 30238650343447)) (node (lf 65424633159703) (lf 7526983234382605828120) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327403610133) (lf 7822320299542938452008) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104127590605) (lf 13959913552) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 8117414155484147122316) (lf 918817891968114712) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056371) (lf 9298077831044803428376) (lf 2056371) (lf 2056371)) (node (lf 48934106505241) (lf 9298167914032467279916) (lf 48934106505241) (lf 48934106505241)) (node (lf 9298262528114529304756) (lf 1153059508886437992) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1597587) (lf 3187075) (lf 130855172161606) (lf 1597587)) (node (lf 15637881001) (lf 13087653934) (lf 15637881001) (lf 15637881001)) (node (lf 118210990497927) (lf 1008892084880932892) (lf 118210990497927) (lf 118210990497927)) (node (lf 17114603743) (lf 139650057355316) (lf 17114603743) (lf 17114603743))) (node (node (lf 10671480967) (lf 3211577) (lf 8560262109091584475156) (lf 10671480967)) (node (lf 7717969971) (lf 1144026463994478659) (lf 7717969971) (lf 7717969971)) (node (lf 8707854109071898132620) (lf 963857187447767070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7047274535) (lf 9372081006510169096264) (lf 7047274535) (lf 7047274535))) (node (node (lf 100615985488019) (lf 3211625) (lf 9445804931310846591046) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 6420241640352802766872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771141) (lf 6641611587432091074604) (lf 134704738771141) (lf 134704738771141)) (node (lf 140203773485231) (lf 17181925504) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 6510092319) (lf 89620667170844) (lf 6510092319) (lf 6510092319)) (node (lf 12685058205) (lf 6198817663272125448220) (lf 12685058205) (lf 12685058205)) (node (lf 1008925627905638600) (lf 7896026214343152943150) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 1144050111280365782) (lf 101164599672846) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1543626759) (lf 3244303) (lf 134155988795496) (lf 1543626759)) (node (lf 59926403915789) (lf 1008906378532118582) (lf 59926403915789) (lf 59926403915789)) (node (lf 57730333810761) (lf 8265096193911231774748) (lf 57730333810761) (lf 57730333810761)) (node (lf 141302345474257) (lf 117659958689846) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 14161207443) (lf 3342661) (lf 9445795905419894161444) (lf 14161207443)) (node (lf 64324987297813) (lf 15033983072) (lf 64324987297813) (lf 64324987297813)) (node (lf 12322920488879407022094) (lf 9371909846634584522782) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1908841) (lf 123159530176596) (lf 1908841) (lf 1908841))) (node (node (lf 48929945346069) (lf 3342711) (lf 9003074076237361938520) (lf 48929945346069)) (node (lf 35737953443865) (lf 7895990173451506008088) (lf 35737953443865) (lf 35737953443865)) (node (lf 65426915254295) (lf 819749694476828716) (lf 65426915254295) (lf 65426915254295)) (node (lf 8657903697) (lf 891820483057057819) (lf 8657903697) (lf 8657903697))) (node (node (lf 29140078370853) (lf 774708756708950046) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7379454319987958022172) (lf 8523341855) (lf 8523341855)) (node (lf 1827037) (lf 109962840309806) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419772) (lf 108861718052886) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 13624254603) (lf 3178785) (lf 9445561705045130936332) (lf 13624254603)) (node (lf 15906218125) (lf 123156241842240) (lf 15906218125) (lf 15906218125)) (node (lf 1044953874766045380) (lf 7379454321087469649950) (lf 1044953874766045380) (lf 1044953874766045380)) (node (lf 1990887) (lf 1008918473160097856) (lf 1990887) (lf 1990887))) (node (node (lf 99516339658901) (lf 3490127) (lf 9002947957855609290808) (lf 99516339658901)) (node (lf 103915996881045) (lf 6641530511643681980440) (lf 103915996881045) (lf 103915996881045)) (node (lf 123159329734856) (lf 7379508369780556333096) (lf 123159329734856) (lf 123159329734856)) (node (lf 15906726059) (lf 10403037198) (lf 15906726059) (lf 15906726059))) (node (node (lf 237595) (lf 3506559) (lf 9445840982098098176110) (lf 237595)) (node (lf 516139) (lf 100065759117336) (lf 516139) (lf 516139)) (node (lf 135804116164759) (lf 9298059827641410191404) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329169461) (lf 1130531063778312272) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1368103) (lf 13087522846) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 94568469331996) (lf 680003) (lf 680003)) (node (lf 6510321749) (lf 123156980039726) (lf 6510321749) (lf 6510321749)) (node (lf 115457138711704186634747998) (lf 107763280150566) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1138821) (lf 8658067553) (lf 114362363281476) (lf 1138821)) (node (lf 31338833174565) (lf 954857684640227372) (lf 31338833174565) (lf 31338833174565)) (node (lf 7822338331541218279556) (lf 9371756723147742019612) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1826911) (lf 112162266251316) (lf 1826911) (lf 1826911))) (node (node (lf 13758734477) (lf 3408175) (lf 7305649324896429572116) (lf 13758734477)) (node (lf 16040452239) (lf 1144024269602144328) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939109294114897932) (lf 810734798640676894) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241477) (lf 8265060189303468556360) (lf 15638241477) (lf 15638241477))) (node (node (lf 84022336846697872777953286) (lf 3539291) (lf 8560226107782356140102) (lf 84022336846697872777953286)) (node (lf 101717107957911) (lf 86871619387416) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726248130400632852) (lf 112161460944936) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135037413930598604) (lf 15570526312) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 105014031999119) (lf 1008895936929988632) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 116558433779736) (lf 1548349) (lf 1548349)) (node (lf 53332287234073) (lf 9372080991117006307372) (lf 53332287234073) (lf 53332287234073)) (node (lf 13798732086116386390102) (lf 1108016360619688046) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 4630618117) (lf 3293443) (lf 127557308317776) (lf 4630618117)) (node (lf 3154468875) (lf 98960543318068) (lf 3154468875) (lf 3154468875)) (node (lf 8486466154191170060422) (lf 7527172387765978988572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587295) (lf 954863182198341686) (lf 17114587295) (lf 17114587295))) (node (node (lf 1171597) (lf 3522875) (lf 9445804903823055896596) (lf 1171597)) (node (lf 12282388627) (lf 14227767363) (lf 12282388627) (lf 12282388627)) (node (lf 6376005703) (lf 1144001175226941470) (lf 6376005703) (lf 6376005703)) (node (lf 6912794663) (lf 9371900864724097204300) (lf 6912794663) (lf 6912794663))) (node (node (lf 118208171532423) (lf 3408241) (lf 8707908152260916215888) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 7379472332187444281368) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510330671253) (lf 7527055302971760164908) (lf 121510330671253) (lf 121510330671253)) (node (lf 131407344877742) (lf 936833944174329870) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 6510092313) (lf 954870333855924252) (lf 6510092313) (lf 6510092313)) (node (lf 16980091037) (lf 6715326497336932417564) (lf 16980091037) (lf 16980091037)) (node (lf 1008925627771322520) (lf 900815587818078254) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 1144050110474928310) (lf 127552879132686) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4764917767) (lf 3162391) (lf 134156257230956) (lf 4764917767)) (node (lf 11068532865973856059404) (lf 1144014371850010678) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 119311039013063) (lf 8265105201110486532124) (lf 119311039013063) (lf 119311039013063)) (node (lf 1153045214564942040) (lf 9371954895824997842998) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 46731190542357) (lf 3260743) (lf 7674674288259443916838) (lf 46731190542357)) (node (lf 101716973740197) (lf 1144037459110920259) (lf 101716973740197) (lf 101716973740197)) (node (lf 663629) (lf 138549069316126) (lf 663629) (lf 663629)) (node (lf 128108474212521) (lf 9372081013107238862932) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 3825410069) (lf 3375485) (lf 9445831962804215513176) (lf 3825410069)) (node (lf 101717107875993) (lf 9371729699350954491928) (lf 101717107875993) (lf 101717107875993)) (node (lf 103366625961301253300994070) (lf 9297978762848117375020) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1657395038999347280) (lf 936856485035114564) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 88255274414894044026257412) (lf 89620801388574) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819226783) (lf 8264898035527627112476) (lf 12819226783) (lf 12819226783)) (node (lf 1810587) (lf 8265060175009817395246) (lf 1810587) (lf 1810587)) (node (lf 141304224719085) (lf 91270471270436) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7453250302387237781643) (lf 3260709) (lf 8707800028486463782924) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1335360) (lf 25841409253391) (lf 25841409253391)) (node (lf 614411) (lf 92369580261406) (lf 614411) (lf 614411)) (node (lf 1925315) (lf 963886874261880896) (lf 1925315) (lf 1925315))) (node (node (lf 117110136316053) (lf 3424597) (lf 9445795916415010439224) (lf 117110136316053)) (node (lf 6936804533563976614036) (lf 7526974227183351070744) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704933395) (lf 98967321215016) (lf 5704933395) (lf 5704933395)) (node (lf 9224444023324234301610) (lf 10403102742) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302683) (lf 711652308504789016) (lf 1302683) (lf 1302683)) (node (lf 94905178124558540946620442) (lf 918817891968090136) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798002144061571270) (lf 8265060173910305767468) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13724936101521842143284) (lf 1130537660848177232) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 30239724199943) (lf 92363272028195) (lf 30239724199943) (lf 30239724199943)) (node (lf 1728707) (lf 783712101364776988) (lf 1728707) (lf 1728707)) (node (lf 6241820749) (lf 139649654702126) (lf 6241820749) (lf 6241820749)) (node (lf 115457101795695841518534718) (lf 127554489745446) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1138823) (lf 141304359002337) (lf 130855037943876) (lf 1138823)) (node (lf 10920940896786378440740) (lf 1135001675037114412) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1630279) (lf 7896026204447548293148) (lf 1630279) (lf 1630279)) (node (lf 6510338079) (lf 116560312827956) (lf 6510338079) (lf 6510338079))) (node (node (lf 112711552966797) (lf 3375413) (lf 8781478922788425629716) (lf 112711552966797)) (node (lf 11745468585) (lf 1008918477656555596) (lf 11745468585) (lf 11745468585)) (node (lf 130306155323589) (lf 7527091324072197799966) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676901) (lf 116561655005256) (lf 15906676901) (lf 15906676901))) (node (node (lf 100615582834835) (lf 3473761) (lf 9445669823322025230406) (lf 100615582834835)) (node (lf 135802505339063) (lf 6715371531134182948888) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 116559507521576) (lf 119311307530437) (lf 119311307530437)) (node (lf 1135037413527748780) (lf 15973179502) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 999903581552459926) (lf 1134990677303123992) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389140541) (lf 117657945423896) (lf 8389140541) (lf 8389140541)) (node (lf 119311441764505) (lf 7896017207143898185774) (lf 119311441764505) (lf 119311441764505)) (node (lf 13798732086115580952630) (lf 1153056754939986038) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 135253889826896) (lf 10000375941)) (node (lf 15772000427) (lf 1008905279020490804) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 9371846795140289593372) (lf 48933166964805) (lf 48933166964805)) (node (lf 6510288977) (lf 1135007169977516086) (lf 6510288977) (lf 6510288977))) (node (node (lf 13959807116) (lf 3473729) (lf 8781695096670051434518) (lf 13959807116)) (node (lf 31339638579237) (lf 14362001443) (lf 31339638579237) (lf 31339638579237)) (node (lf 7449747471) (lf 8265060166213724373022) (lf 7449747471) (lf 7449747471)) (node (lf 15638257831) (lf 9298167931624653324364) (lf 15638257831) (lf 15638257831))) (node (node (lf 7895918115861830975622) (lf 3539313) (lf 9003074071839315427408) (lf 7895918115861830975622)) (node (lf 31339772813353) (lf 8264916047727113371672) (lf 31339772813353) (lf 31339772813353)) (node (lf 9003002018649834406036) (lf 9297942734051098345516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7449976937) (lf 1130531059751780372) (lf 7449976937) (lf 7449976937))) (node (node (lf 319523) (lf 1008913529384468508) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 8264852999531353325596) (lf 4362592303) (lf 4362592303)) (node (lf 761883) (lf 1008901980485582894) (lf 761883) (lf 761883)) (node (lf 1007723) (lf 108861583835156) (lf 1007723) (lf 1007723)))) (node (node (node (lf 13355835527) (lf 3473693) (lf 140753461313646) (lf 13355835527)) (node (lf 11611234445) (lf 112161125400640) (lf 11611234445) (lf 11611234445)) (node (lf 128107132035269) (lf 123155772080156) (lf 128107132035269) (lf 128107132035269)) (node (lf 942183) (lf 954873077803057216) (lf 942183) (lf 942183))) (node (node (lf 83418980840616371656237060) (lf 3440973) (lf 9445804913718660546598) (lf 83418980840616371656237060)) (node (lf 134702322573477) (lf 17046986878) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750395977) (lf 8264916056523206393896) (lf 53331750395977) (lf 53331750395977)) (node (lf 1049465172316979368) (lf 139652339056726) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 101715094462613) (lf 3473789) (lf 9076870068527682142312) (lf 101715094462613)) (node (lf 101717040857240) (lf 8264952076524132401176) (lf 101717040857240) (lf 101717040857240)) (node (lf 135804250415315) (lf 1008900880973955116) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577896691) (lf 1098986069003108379) (lf 16577896691) (lf 16577896691))) (node (node (lf 99517413499013) (lf 918841536971112478) (lf 99517413499013) (lf 99517413499013)) (node (lf 4362592313) (lf 6420241642551826022428) (lf 4362592313) (lf 4362592313)) (node (lf 1826971) (lf 7896161322331974303790) (lf 1826971) (lf 1826971)) (node (lf 139104664527037) (lf 114360215797796) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 42334217805837) (lf 3211559) (lf 9445804899425009385484) (lf 42334217805837)) (node (lf 11142328850567594852390) (lf 138546787147840) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1053954476615417994) (lf 774706001621647390) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8929278100447367282850) (lf 1144030862041055296) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 117110136283269) (lf 3408215) (lf 8781541999571487998020) (lf 117110136283269)) (node (lf 9002857884217955877012) (lf 85772107743256) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16309215443) (lf 918826688061112360) (lf 16309215443) (lf 16309215443)) (node (lf 7315693645) (lf 11141079078) (lf 7315693645) (lf 7315693645))) (node (node (lf 1946329101) (lf 783715955561054232) (lf 1946329101) (lf 1946329101)) (node (lf 1548443) (lf 10201071640) (lf 1548443) (lf 1548443)) (node (lf 9076798002144061472918) (lf 8265096202707324796972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664461525) (lf 1130534362850115672) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 88859811120682653817520134) (lf 1008898686447255592) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681115941660810297348) (lf 7895990175650529263644) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 100067638165556) (lf 6241755165) (lf 6241755165)) (node (lf 141304358887615) (lf 140748629475366) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1204363) (lf 141304291885280) (lf 114362497499206) (lf 1204363)) (node (lf 128105521160359) (lf 900827139535339566) (lf 128105521160359) (lf 128105521160359)) (node (lf 6912925767) (lf 9371765730346996776988) (lf 6912925767) (lf 6912925767)) (node (lf 1040479) (lf 123157382692916) (lf 1040479) (lf 1040479))) (node (node (lf 3154370575) (lf 3522869) (lf 9445615752638705991700) (lf 3154370575)) (node (lf 11678351528) (lf 13691805772) (lf 11678351528) (lf 11678351528)) (node (lf 130305886822541) (lf 9371765731446508404766) (lf 130305886822541) (lf 130305886822541)) (node (lf 1892455) (lf 9298167929425630068808) (lf 1892455) (lf 1892455))) (node (node (lf 118208171548823) (lf 3162467) (lf 8781695123058330501190) (lf 118208171548823)) (node (lf 100617327796375) (lf 7895963151853741735960) (lf 100617327796375) (lf 100617327796375)) (node (lf 117112149942421) (lf 9298167911833444024360) (lf 117112149942421) (lf 117112149942421)) (node (lf 1040495) (lf 16509747227) (lf 1040495) (lf 1040495))) (node (node (lf 4362330141) (lf 756694358065217564) (lf 4362330141) (lf 4362330141)) (node (lf 4094009373) (lf 9371954879332323426328) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 819750793988456494) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204310323415) (lf 129751768203276) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 13221666949) (lf 3195149) (lf 130856380121176) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1144013269854871604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745223) (lf 112160655638556) (lf 57730333745223) (lf 57730333745223)) (node (lf 141302345490649) (lf 8265060179407863906358) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 10134659219) (lf 3178821) (lf 8707691955289546227748) (lf 10134659219)) (node (lf 64324987412517) (lf 1135024762163740739) (lf 64324987412517) (lf 64324987412517)) (node (lf 12322920488879407054918) (lf 116558836432926) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16577781959) (lf 9372081008709192351820) (lf 16577781959) (lf 16577781959))) (node (node (lf 7896026205551422750854) (lf 3342709) (lf 9445831958406169002064) (lf 7896026205551422750854)) (node (lf 31339772715033) (lf 6715398552731947221016) (lf 31339772715033) (lf 31339772715033)) (node (lf 1761367) (lf 8264952087519248678956) (lf 1761367) (lf 1761367)) (node (lf 7449944145) (lf 1071941933532561430) (lf 7449944145) (lf 7449944145))) (node (node (lf 1368227) (lf 13087506460) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 6346436651858344083484) (lf 4228309023) (lf 4228309023)) (node (lf 680011) (lf 7527172397661583638574) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 129752305074196) (lf 2056427) (lf 2056427)))) (node (node (node (lf 891803995751956615) (lf 3408159) (lf 7231952416195958210572) (lf 891803995751956615)) (node (lf 11611185293) (lf 116561319460928) (lf 11611185293) (lf 11611185293)) (node (lf 972891882211819716) (lf 139648446742556) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1990885) (lf 1135017065582231616) (lf 1990885) (lf 1990885))) (node (node (lf 99516339626131) (lf 3359055) (lf 8781532985775163473976) (lf 99516339626131)) (node (lf 134702859493557) (lf 5829873772398985314328) (lf 134702859493557) (lf 134702859493557)) (node (lf 123709085556937) (lf 783718698434543656) (lf 123709085556937) (lf 123709085556937)) (node (lf 7449976939) (lf 9372081019704308629600) (lf 7449976939) (lf 7449976939))) (node (node (lf 101165338640532) (lf 3383707) (lf 9445804952201567518828) (lf 101165338640532)) (node (lf 499755) (lf 7527091320773662916632) (lf 499755) (lf 499755)) (node (lf 119311441649815) (lf 7527172396562072010796) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880243) (lf 1071965570347876379) (lf 16577880243) (lf 16577880243))) (node (node (lf 8412526040113757855906) (lf 1008893184392585246) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705601592) (lf 7527046286976412385308) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 2056395) (lf 8265105211006091182126) (lf 2056395) (lf 2056395)) (node (lf 9445872513899808129212) (lf 130852890460196) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13758472331) (lf 3457321) (lf 9445561706144642564110) (lf 13758472331)) (node (lf 11745452199) (lf 139646432993344) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 94568603549726) (lf 44535388872717) (lf 44535388872717)) (node (lf 7047258181) (lf 1144031961552699456) (lf 7047258181) (lf 7047258181))) (node (node (lf 7822230218758660702340) (lf 3178841) (lf 8781587035567761784900) (lf 7822230218758660702340)) (node (lf 31339772698647) (lf 6346391613663047041048) (lf 31339772698647) (lf 31339772698647)) (node (lf 48933972369477) (lf 11274813480) (lf 48933972369477) (lf 48933972369477)) (node (lf 68726792233005) (lf 13154607172) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 846763051944411276) (lf 83567380529176) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564827) (lf 9371846792941266337816) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 117659287601196) (lf 48934106603593) (lf 48934106603593)) (node (lf 1135041812513980628) (lf 1130534363923857512) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 127005875314855) (lf 810742501865848876) (lf 127005875314855) (lf 127005875314855)) (node (lf 112713432342661) (lf 9371729701549977747484) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980386013) (lf 963869282075672628) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 118759604551736) (lf 9408965512754617893054) (lf 9408965512754617893054)))))) (node (node (node (node (node (lf 155659) (lf 8658083937) (lf 135252279214136) (lf 155659)) (node (lf 8486322021408760414342) (lf 918828892922937388) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125907840311429) (lf 7896017197248293535772) (lf 125907840311429) (lf 125907840311429)) (node (lf 16980353229) (lf 109963242962996) (lf 16980353229) (lf 16980353229))) (node (node (lf 13758472325) (lf 3506477) (lf 9076842997451894620174) (lf 13758472325)) (node (lf 16040452263) (lf 1135017065582231619) (lf 16040452263) (lf 16040452263)) (node (lf 100344827885064449117683724) (lf 8264925058224903012382) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 6778560549) (lf 17046683712) (lf 6778560549) (lf 6778560549))) (node (node (lf 47830836387863) (lf 3440987) (lf 9003074065242245660740) (lf 47830836387863)) (node (lf 93694038668630720082395158) (lf 7822131139562495524888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 64327135043605) (lf 7896107275837910876200) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 16846028880) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1302559) (lf 954846689523949592) (lf 1302559) (lf 1302559)) (node (lf 1400987) (lf 9371864807339775852568) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 9371954890327439704108) (lf 53332287332425) (lf 53332287332425)) (node (lf 1135041811574325428) (lf 1153051255569743899) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 7158066364012550996100) (lf 3195139) (lf 134153707094086) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 1135002771931029550) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035945575462789314) (lf 10469507100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101321375) (lf 9372080995515052818484) (lf 15101321375) (lf 15101321375))) (node (node (lf 11745222791) (lf 3359035) (lf 9445705824631253565460) (lf 11745222791)) (node (lf 12282405043) (lf 963886874261880899) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 1008893184392560670) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927719) (lf 8265096220299510841420) (lf 7449927719) (lf 7449927719))) (node (node (lf 118208171532435) (lf 3457387) (lf 9445831952908610863174) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 6641602569237720039448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311307415701) (lf 6715398563727063498796) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203773452463) (lf 1071941932861472780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362313753) (lf 85766403784732) (lf 4362313753) (lf 4362313753)) (node (lf 16980091061) (lf 6346391615862070296604) (lf 16980091061) (lf 16980091061)) (node (lf 1008925627905638552) (lf 8264961095818015064110) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 1144050111280365750) (lf 107761669537806) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 2617368583) (lf 3260687) (lf 135255500439656) (lf 2617368583)) (node (lf 11068316684945203691532) (lf 12215148598) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 114912455614661) (lf 116558702215196) (lf 114912455614661) (lf 114912455614661)) (node (lf 141302345441489) (lf 9371909859828724056118) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 7748434236364146507923) (lf 3162439) (lf 9076870031144286797860) (lf 7748434236364146507923)) (node (lf 93089501971846011145191444) (lf 1135030262339436640) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1712209) (lf 123155906297886) (lf 1712209) (lf 1712209)) (node (lf 7047028777) (lf 9371954912317672259668) (lf 7047028777) (lf 7047028777))) (node (node (lf 3825410071) (lf 3449251) (lf 9445795934007196483672) (lf 3825410071)) (node (lf 11511025036863824265240) (lf 8264925054926368129048) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 65426781003847) (lf 7896026213243641315372) (lf 65426781003847) (lf 65426781003847)) (node (lf 1657395038999380072) (lf 891820488761327684) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 29140078338053) (lf 774706001822973982) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819292335) (lf 7527028272577902870556) (lf 12819292335) (lf 12819292335)) (node (lf 1810643) (lf 9298059828740921819182) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658288700) (lf 114359276273686) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 11476787339) (lf 3277089) (lf 8560172032700990390284) (lf 11476787339)) (node (lf 130303739076749) (lf 123151745310784) (lf 130303739076749) (lf 130303739076749)) (node (lf 1663051) (lf 7527028273677414498334) (lf 1663051) (lf 1663051)) (node (lf 1892547) (lf 13690830912) (lf 1892547) (lf 1892547))) (node (node (lf 117108525703317) (lf 3539279) (lf 9445669815625443835960) (lf 117108525703317)) (node (lf 134702859460773) (lf 6715317487938654404632) (lf 134702859460773) (lf 134702859460773)) (node (lf 1728595) (lf 7822230227550390878248) (lf 1728595) (lf 1728595)) (node (lf 16040943819) (lf 16845488142) (lf 16040943819) (lf 16040943819))) (node (node (lf 253979) (lf 3539327) (lf 9445840985396633059444) (lf 253979)) (node (lf 516123) (lf 9297978751853001097240) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 9371846803936382615596) (lf 135804653068487) (lf 135804653068487)) (node (lf 13724936101522781798484) (lf 1062963868517138459) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 30239724216359) (lf 1134996726899245086) (lf 30239724216359) (lf 30239724216359)) (node (lf 1614019) (lf 9297933718055750565916) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 9298167915131978907694) (lf 6510321741) (lf 6510321741)) (node (lf 115457138711704186634747966) (lf 108862791794726) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1204357) (lf 8658067521) (lf 118760409858116) (lf 1204357)) (node (lf 57727112241189) (lf 1008900885470511148) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 819740898383806492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510338135) (lf 9298077846437966217268) (lf 6510338135) (lf 6510338135))) (node (node (lf 95118293049477) (lf 3457327) (lf 7305739396888977145876) (lf 95118293049477)) (node (lf 131403384971407) (lf 954875276826345539) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306155323595) (lf 8264952079822667284510) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638241445) (lf 112163608428616) (lf 15638241445) (lf 15638241445))) (node (node (lf 84023517438318590189256710) (lf 3318163) (lf 8707800060372300988486) (lf 84023517438318590189256710)) (node (lf 135802102669491) (lf 9297870665461944008728) (lf 135802102669491) (lf 135802102669491)) (node (lf 102762974708232082422267924) (lf 9298077839840896450600) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135037413930598572) (lf 16846225512) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122608365592719) (lf 10939990040) (lf 122608365592719) (lf 122608365592719)) (node (lf 4362575925) (lf 9298113859841822457880) (lf 4362575925) (lf 4362575925)) (node (lf 12691760790363645214744) (lf 6715425586424339398702) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 13798732086116386390070) (lf 1153052355081388059) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 129756331606096) (lf 2483200005)) (node (lf 7181033515) (lf 107214463828020) (lf 7181033515) (lf 7181033515)) (node (lf 1035945575395639430) (lf 7896107269240841109532) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1843297) (lf 963870381587300406) (lf 1843297) (lf 1843297))) (node (node (lf 14026924173) (lf 3350935) (lf 9445561710542689075222) (lf 14026924173)) (node (lf 16308953267) (lf 14228676692) (lf 16308953267) (lf 16308953267)) (node (lf 7449747527) (lf 8265042151815214858270) (lf 7449747527) (lf 7449747527)) (node (lf 16040927463) (lf 117661435084876) (lf 16040927463) (lf 16040927463))) (node (node (lf 118209782210711) (lf 3457393) (lf 8781695128555888640080) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 7527046284777389129752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 134704470204565) (lf 7822203208151649861676) (lf 134704470204565) (lf 134704470204565)) (node (lf 139654017663150) (lf 1130531059349127182) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1297089471254331416) (lf 963856087936163868) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1135011022027194524) (lf 711654507326717980) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 778333) (lf 918829986595995694) (lf 778333) (lf 778333)) (node (lf 9372058511608756486326) (lf 129751902421006) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4765048839) (lf 3277079) (lf 135255768875116) (lf 4765048839)) (node (lf 90673421238057828838834188) (lf 109955995140131) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035271) (lf 117658213859356) (lf 128107132035271) (lf 128107132035271)) (node (lf 1153045214564942032) (lf 138550679928886) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 46732801155093) (lf 3293511) (lf 7969822193439333613606) (lf 46732801155093)) (node (lf 101716973740181) (lf 16912769148) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 139648580960286) (lf 6510223433) (lf 6510223433)) (node (lf 128108541542600) (lf 123159664394326) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5972893717) (lf 3391869) (lf 9445840970003470270552) (lf 5972893717)) (node (lf 101716973658265) (lf 810731500105793560) (lf 101716973658265) (lf 101716973658265)) (node (lf 103367511432038939215151126) (lf 918828887084367916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1657395038865129552) (lf 972885277557686299) (lf 1657395038865129552) (lf 1657395038865129552))) (node (node (lf 99517413531813) (lf 86865915412510) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325167) (lf 92369446043676) (lf 17114325167) (lf 17114325167)) (node (lf 1827027) (lf 112161863598126) (lf 1827027) (lf 1827027)) (node (lf 141304224719037) (lf 101166076067876) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1155085) (lf 3309861) (lf 8560262104693537964044) (lf 1155085)) (node (lf 61026049810447) (lf 548928) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772262603) (lf 9297915704756752678942) (lf 15772262603) (lf 15772262603)) (node (lf 1925283) (lf 1008922871206674496) (lf 1925283) (lf 1925283))) (node (node (lf 99516339626117) (lf 3473749) (lf 9445804923614265196600) (lf 99516339626117)) (node (lf 9002857885867424759972) (lf 7822122132363240767512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430150867) (lf 8264961092519480180776) (lf 14430150867) (lf 14430150867)) (node (lf 1941613) (lf 16845553686) (lf 1941613) (lf 1941613))) (node (node (lf 1269907) (lf 878288798956634136) (lf 1269907) (lf 1269907)) (node (lf 1564861) (lf 954846689523925016) (lf 1564861) (lf 1564861)) (node (lf 8191327264458147414166) (lf 112161729380396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104664576213) (lf 1130531064315183192) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 56628540203047) (lf 92369916002344) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 7379481341585722294300) (lf 1613893) (lf 1613893)) (node (lf 8389369941) (lf 9372080992216517935150) (lf 8389369941) (lf 8389369941)) (node (lf 141304358953199) (lf 129753513033766) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1204359) (lf 141304291885280) (lf 134153572876356) (lf 1204359)) (node (lf 11342766245) (lf 1135014320024813612) (lf 11342766245) (lf 11342766245)) (node (lf 5839069255) (lf 8264961085922410414108) (lf 5839069255) (lf 5839069255)) (node (lf 778327) (lf 9371900851529957670964) (lf 778327) (lf 778327))) (node (node (lf 7527046286980775231620) (lf 3391797) (lf 9076626827968315326484) (lf 7527046286980775231620)) (node (lf 1433773) (lf 1008918473160097859) (lf 1433773) (lf 1433773)) (node (lf 114912724033677) (lf 8264961087021922041886) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443547845) (lf 117661166649416) (lf 16443547845) (lf 16443547845))) (node (node (lf 118207768879251) (lf 3490145) (lf 8781623065464292442182) (lf 118207768879251)) (node (lf 101717107859607) (lf 756688304577249304) (lf 101717107859607) (lf 101717107859607)) (node (lf 134704738771155) (lf 117659019165736) (lf 134704738771155) (lf 134704738771155)) (node (lf 1957999) (lf 16846274670) (lf 1957999) (lf 1957999))) (node (node (lf 999903581552459918) (lf 1143997876692082712) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094074925) (lf 9298122867041077215256) (lf 4094074925) (lf 4094074925)) (node (lf 123709622509769) (lf 8264952088618760306734) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421719) (lf 78074720927756) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 140751448047696) (lf 11074117765)) (node (lf 11745452171) (lf 12080930868) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 7822338307344378200092) (lf 57729259987013) (lf 57729259987013)) (node (lf 8657838169) (lf 1144014369366474806) (lf 8657838169) (lf 8657838169))) (node (node (lf 1204243) (lf 3506497) (lf 9003074039953478221846) (lf 1204243)) (node (lf 31339638579221) (lf 14362632278) (lf 31339638579221) (lf 31339638579221)) (node (lf 7449698375) (lf 112160789856286) (lf 7449698375) (lf 7449698375)) (node (lf 16577847527) (lf 9371954907919625748556) (lf 16577847527) (lf 16577847527))) (node (node (lf 7896026205551489900690) (lf 3178869) (lf 9445795929609149972560) (lf 7896026205551489900690)) (node (lf 31339772813337) (lf 94568200896536) (lf 31339772813337) (lf 31339772813337)) (node (lf 9002984002601856041108) (lf 810742495222071340) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8657952877) (lf 1071941933398343700) (lf 8657952877) (lf 8657952877))) (node (node (lf 352291) (lf 10469269532) (lf 352291) (lf 352291)) (node (lf 4362592287) (lf 86871887822876) (lf 4362592287) (lf 4362592287)) (node (lf 778323) (lf 11677466670) (lf 778323) (lf 778323)) (node (lf 2072827) (lf 114359142055956) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11208417415) (lf 3490077) (lf 140753863966836) (lf 11208417415)) (node (lf 15906218155) (lf 112155286855744) (lf 15906218155) (lf 15906218155)) (node (lf 128107668906181) (lf 9298167905236374257692) (lf 128107668906181) (lf 128107668906181)) (node (lf 106994141370981130044981282) (lf 963880277192015936) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 86321931657363) (lf 3457357) (lf 9445831935316424818726) (lf 86321931657363)) (node (lf 134702322573461) (lf 17046683715) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436448841) (lf 94569274638376) (lf 5436448841) (lf 5436448841)) (node (lf 128108541313192) (lf 9372081014206750490710) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 119307280507029) (lf 3506557) (lf 9445804950002544263272) (lf 119307280507029)) (node (lf 101717040758936) (lf 98966247473176) (lf 101717040758936) (lf 101717040758936)) (node (lf 119311441748119) (lf 11543248940) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443662547) (lf 1153029265336860699) (lf 16443662547) (lf 16443662547))) (node (node (lf 125906229502117) (lf 954849988058832926) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362575929) (lf 6715389547731715719196) (lf 4362575929) (lf 4362575929)) (node (lf 1728715) (lf 8265096203806836424750) (lf 1728715) (lf 1728715)) (node (lf 9445872513900345131228) (lf 118758262374436) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9887797112474035109892) (lf 3260711) (lf 8560027918612425900046) (lf 9887797112474035109892)) (node (lf 11142328842320922066958) (lf 138551552344128) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1679437) (lf 7527046288075924013086) (lf 1679437) (lf 1679437)) (node (lf 1876069) (lf 1008923970718318656) (lf 1876069) (lf 1876069))) (node (node (lf 6641530511650192507012) (lf 3424599) (lf 9445624786226239815748) (lf 6641530511650192507012)) (node (lf 9002857885867424645268) (lf 9297861658262689251352) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134419) (lf 954855485616947240) (lf 14430134419) (lf 14430134419)) (node (lf 8389501005) (lf 16845684774) (lf 8389501005) (lf 8389501005))) (node (node (lf 85837127663780156267462668) (lf 783709902542848024) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 2056381) (lf 1134990677303099416) (lf 2056381) (lf 2056381)) (node (lf 9076798001593970114710) (lf 116559775957036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1153040260453302299) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88859811120685952352403462) (lf 11275624488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 8264925057125391384604) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369885) (lf 9371765743541136310324) (lf 8389369885) (lf 8389369885)) (node (lf 9445881521099734106334) (lf 107764488110136) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335435) (lf 17249059040) (lf 118760544075846) (lf 1335435)) (node (lf 12416524453) (lf 918829986596020270) (lf 12416524453) (lf 12416524453)) (node (lf 5839052807) (lf 918820090991345692) (lf 5839052807) (lf 5839052807)) (node (lf 778271) (lf 9298167918430513791028) (lf 778271) (lf 778271))) (node (node (lf 9961448981879698046982) (lf 3359031) (lf 7674737328758622568468) (lf 9961448981879698046982)) (node (lf 1466419) (lf 1135019267223158860) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 900806791725056030) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449944167) (lf 9371954905720602493000) (lf 7449944167) (lf 7449944167))) (node (node (lf 100615582834823) (lf 3309923) (lf 9076843028238220197958) (lf 100615582834823)) (node (lf 135801968418967) (lf 8264898033328603856920) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470319253) (lf 9371954888128416448552) (lf 134704470319253) (lf 134704470319253)) (node (lf 8523735087) (lf 16510050422) (lf 8523735087) (lf 8523735087))) (node (node (lf 6509813789) (lf 774708756574732316) (lf 6509813789) (lf 6509813789)) (node (lf 8389107757) (lf 138548666662936) (lf 8389107757) (lf 8389107757)) (node (lf 123709622493337) (lf 7379517380278345973806) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310323383) (lf 130851279847436) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 13221798021) (lf 3260685) (lf 140751984918616) (lf 13221798021)) (node (lf 1417261) (lf 100066497396790) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 9298077833243826683932) (lf 48933703852101) (lf 48933703852101)) (node (lf 141302345490641) (lf 112162400469046) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 12013707411) (lf 3195205) (lf 9445561718239270469668) (lf 12013707411)) (node (lf 31339638464533) (lf 1144031961552699459) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322848423588385046542) (lf 9298113863140357341214) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 16577781927) (lf 117661971955796) (lf 16577781927) (lf 16577781927))) (node (node (lf 1253401) (lf 3162487) (lf 9445840965605423759440) (lf 1253401)) (node (lf 35737953542185) (lf 783709902341521432) (lf 35737953542185) (lf 35737953542185)) (node (lf 48934106587207) (lf 98967589650476) (lf 48934106587207) (lf 48934106587207)) (node (lf 8657936489) (lf 1044926381270302758) (lf 8657936489) (lf 8657936489))) (node (node (lf 1400995) (lf 1144003926019784732) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 6420223628153316507676) (lf 8523341879) (lf 8523341879)) (node (lf 1007691) (lf 7822320302841473335342) (lf 1007691) (lf 1007691)) (node (lf 2072701) (lf 130851816718356) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006739467) (lf 3473695) (lf 7674674273965792755724) (lf 1006739467)) (node (lf 15906218149) (lf 117653516083264) (lf 15906218149) (lf 15906218149)) (node (lf 1044949476249747652) (lf 9372080982320913285148) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1876163) (lf 1144024264971190336) (lf 1876163) (lf 1876163))) (node (node (lf 117108525670547) (lf 3408207) (lf 8560226100085774745656) (lf 117108525670547)) (node (lf 101716973625493) (lf 6198808653873847435288) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432137) (lf 7379481348182792060968) (lf 14027432137) (lf 14027432137)) (node (lf 109412288176133265261412394) (lf 139654889193596) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118757524684948) (lf 3408255) (lf 9445831973799331790956) (lf 118757524684948)) (node (lf 499739) (lf 7822239225953552613400) (lf 499739) (lf 499739)) (node (lf 135804250415255) (lf 7822320301741961707564) (lf 135804250415255) (lf 135804250415255)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 8412490009117514285188) (lf 1008913529518686238) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 565315) (lf 7822194192156302082076) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 117659421818926) (lf 1663131) (lf 1663131)) (node (lf 9335178535360133824700) (lf 134151425392676) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 95118293049483) (lf 3375405) (lf 8781587005880947834894) (lf 95118293049483)) (node (lf 11745452175) (lf 918844288233209928) (lf 11745452175) (lf 11745452175)) (node (lf 59928820162573) (lf 9297933719155262193694) (lf 59928820162573) (lf 59928820162573)) (node (lf 7047258149) (lf 15033172032) (lf 7047258149) (lf 7047258149))) (node (node (lf 7822230220957683957892) (lf 3211609) (lf 9445669822222513602628) (lf 7822230220957683957892)) (node (lf 65424767508519) (lf 6420178589958019465240) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135158341) (lf 1134999473396121640) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104127639757) (lf 16845930564) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 990878240020267148) (lf 107212584779800) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056383) (lf 7822338305145354944536) (lf 2056383) (lf 2056383)) (node (lf 48934106603545) (lf 9298122878036193493036) (lf 48934106603545) (lf 48934106603545)) (node (lf 1135041812513980596) (lf 1108013062084804712) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 100617059360903) (lf 810742495423397932) (lf 100617059360903) (lf 100617059360903)) (node (lf 125908377215173) (lf 6715425576528734748700) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101304989) (lf 1008905279020466228) (lf 15101304989) (lf 15101304989)) (node (lf 2105473) (lf 127555697705016) (lf 2105473) (lf 2105473)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8658083905) (lf 140749837434936) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 918828887084392492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377182341) (lf 8264952078723155656732) (lf 125908377182341) (lf 125908377182341)) (node (lf 14832738461) (lf 9371846808334429126708) (lf 14832738461) (lf 14832738461))) (node (node (lf 11611119757) (lf 3522861) (lf 9445795893325266255886) (lf 11611119757)) (node (lf 12819226767) (lf 1135017070347386952) (lf 12819226767) (lf 12819226767)) (node (lf 100344827939109294114947084) (lf 95668115193886) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906709733) (lf 1144052852273938496) (lf 15906709733) (lf 15906709733))) (node (node (lf 47832447000599) (lf 3473755) (lf 9445804930211334963268) (lf 47832447000599)) (node (lf 93696104730989123407855638) (lf 7895918115857467949080) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 109962437656616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307497500845) (lf 14496784472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 2080563215) (lf 954870333587488792) (lf 2080563215) (lf 2080563215)) (node (lf 2056363) (lf 7896161310237346398232) (lf 2056363) (lf 2056363)) (node (lf 53332287332377) (lf 138550008840236) (lf 53332287332377) (lf 53332287332377)) (node (lf 2023543) (lf 1153051255569866860) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1089541) (lf 3219847) (lf 140750776959046) (lf 1089541)) (node (lf 1400875) (lf 1144009973803499566) (lf 1400875) (lf 1400875)) (node (lf 963880284776317062) (lf 1134992876326354972) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 17114587351) (lf 900819985864589366) (lf 17114587351) (lf 17114587351))) (node (node (lf 11745353871) (lf 3391803) (lf 9445777882225291624468) (lf 11745353871)) (node (lf 12148170899) (lf 1008922871206674499) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 10603724830) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798663) (lf 116561923440716) (lf 7986798663) (lf 7986798663))) (node (node (lf 118209782145171) (lf 3285391) (lf 9445840960107865620550) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 6715389545532692463640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 134704738771093) (lf 783720897457799212) (lf 134704738771093) (lf 134704738771093)) (node (lf 139654017663206) (lf 882783600545136654) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 6509797401) (lf 107212853215260) (lf 6509797401) (lf 6509797401)) (node (lf 12684992669) (lf 6420178592157042720796) (lf 12684992669) (lf 12684992669)) (node (lf 977398781112287384) (lf 100067235512366) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1144050111280234678) (lf 108861181181966) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 4764852231) (lf 3195157) (lf 140753058660456) (lf 4764852231)) (node (lf 11068532865973856059428) (lf 13087719478) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 119310502125765) (lf 9298113862040845713436) (lf 119310502125765) (lf 119310502125765)) (node (lf 9445746397716005191888) (lf 123157516910646) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1220629) (lf 3211591) (lf 9445804912619148918820) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 1135030259721961539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436448841) (lf 9298167906335885885470) (lf 5436448841) (lf 5436448841)) (node (lf 13282128667113555558440) (lf 138552693194836) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972893719) (lf 3187075) (lf 9076870059731589120088) (lf 5972893719)) (node (lf 101717107974313) (lf 95667712540696) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426780905495) (lf 8264961094718503436332) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657385143260479568) (lf 891820486613844036) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 88255274378863047984037892) (lf 878296495940796446) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 7822176177757792567324) (lf 12819292319) (lf 12819292319)) (node (lf 1810635) (lf 9371846805035894243374) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672121417788) (lf 127553416003606) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 13624270987) (lf 3178789) (lf 7674737324360576057356) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 123158389325888) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 7822176178857304195102) (lf 630859) (lf 630859)) (node (lf 1892515) (lf 1135019264605519936) (lf 1892515) (lf 1892515))) (node (node (lf 99516071190661) (lf 3375445) (lf 9002983986652628320312) (lf 99516071190661)) (node (lf 134702859460757) (lf 702645109048705048) (lf 134702859460757) (lf 134702859460757)) (node (lf 5839167571) (lf 7896017203845363302440) (lf 5839167571) (lf 5839167571)) (node (lf 16040943787) (lf 10403086356) (lf 16040943787) (lf 16040943787))) (node (node (lf 221195) (lf 734172511369134104) (lf 221195) (lf 221195)) (node (lf 417835) (lf 9371765728147973521432) (lf 417835) (lf 417835)) (node (lf 122609976533143) (lf 7822338316140471222316) (lf 122609976533143) (lf 122609976533143)) (node (lf 13724936101522781798452) (lf 1071971067906097179) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 25841275035655) (lf 1134993975838007326) (lf 25841275035655) (lf 25841275035655)) (node (lf 1630403) (lf 9371720694350722990108) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 9371954891426951331886) (lf 8389402717) (lf 8389402717)) (node (lf 115457138711704186634616894) (lf 114360350015526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1335429) (lf 70926889394241) (lf 127556503011396) (lf 1335429)) (node (lf 57728185999399) (lf 1008900880973979692) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 7527091322972686172188) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 794719) (lf 9371864822732938641460) (lf 794719) (lf 794719))) (node (node (lf 112710479093893) (lf 3506479) (lf 7674674278363839266836) (lf 112710479093893)) (node (lf 131403384938639) (lf 954875284275494988) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871749) (lf 98966650126366) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443613413) (lf 9298077857433082495048) (lf 16443613413) (lf 16443613413))) (node (node (lf 84023517546404981246148614) (lf 3375457) (lf 8781587036667273412678) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 9371657641756916432920) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726246480931749908) (lf 7896161319033439420456) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1067481769849749676) (lf 15838961772) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 855771350710796430) (lf 10201096216) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362575917) (lf 9371900836136794882072) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509781) (lf 810743594733699118) (lf 123709622509781) (lf 123709622509781)) (node (lf 13798732086116386258998) (lf 1153052356893474926) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 130855843250256) (lf 4630683653)) (node (lf 11745468587) (lf 918833285130903604) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 109961632350236) (lf 1646665) (lf 1646665)) (node (lf 6510338137) (lf 1008906378532094006) (lf 6510338137) (lf 6510338137))) (node (node (lf 1712271) (lf 3375425) (lf 9076680872263355498518) (lf 1712271)) (node (lf 8929043885775664726162) (lf 1135023662652096579) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 109961766567966) (lf 5436399631) (lf 5436399631)) (node (lf 16577798375) (lf 9371909871923351961676) (lf 16577798375) (lf 16577798375))) (node (node (lf 118209782145159) (lf 3482023) (lf 9076843033735778336848) (lf 118209782145159)) (node (lf 1515577) (lf 7822194189957278826520) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 7895990184446622285868) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654017630382) (lf 1071941932995690510) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1297089473536049176) (lf 963877533110681628) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1564735) (lf 7526983236581629083676) (lf 1564735) (lf 1564735)) (node (lf 761939) (lf 954858784151830574) (lf 761939) (lf 761939)) (node (lf 1024123) (lf 101165002326036) (lf 1024123) (lf 1024123)))) (node (node (node (lf 10134610055) (lf 3375389) (lf 140753327095916) (lf 10134610055)) (node (lf 11068532865973856010252) (lf 109955995164736) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906183) (lf 9298122869240100470812) (lf 128107668906183) (lf 128107668906183)) (node (lf 1153045214564909264) (lf 139650191573046) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 46732801187861) (lf 3375437) (lf 9002839861568947552294) (lf 46732801187861)) (node (lf 134702591025331) (lf 16912449603) (lf 134702591025331) (lf 134702591025331)) (node (lf 663625) (lf 7527046293573482151976) (lf 663625) (lf 663625)) (node (lf 128108541542568) (lf 9371954913417183887446) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 48932092846101) (lf 3416479) (lf 9003074085033454960744) (lf 48932092846101)) (node (lf 833265998702641304) (lf 7527082313574408159256) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 103367511432038939215052822) (lf 954857684640202796) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986913395) (lf 1044942876092203076) (lf 7986913395) (lf 7986913395))) (node (node (lf 99517145063557) (lf 107212987432990) (lf 99517145063557) (lf 99517145063557)) (node (lf 17114325151) (lf 9297915703657241051164) (lf 17114325151) (lf 17114325151)) (node (lf 1827019) (lf 9298077843139431333934) (lf 1827019) (lf 1827019)) (node (lf 141304224653533) (lf 107763145932836) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 42333143932939) (lf 3326245) (lf 9445705820233207054348) (lf 42333143932939)) (node (lf 61026049777679) (lf 1597504) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 9371702681051725103134) (lf 13758980235) (lf 13758980235)) (node (lf 1990851) (lf 14227767360) (lf 1990851) (lf 1990851))) (node (node (lf 117108525670533) (lf 3539285) (lf 9445831945212029468728) (lf 117108525670533)) (node (lf 9002857885867424759956) (lf 7895909108658213191704) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16309199059) (lf 100066832859176) (lf 16309199059) (lf 16309199059)) (node (lf 7315742797) (lf 11007123492) (lf 7315742797) (lf 7315742797))) (node (node (lf 1269899) (lf 774708756306296856) (lf 1269899) (lf 1269899)) (node (lf 1548467) (lf 963853888912883736) (lf 1548467) (lf 1548467)) (node (lf 9076798002144061571222) (lf 9298077842039919706156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664576181) (lf 1130533263338471512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88858040197222780681601030) (lf 918826693899681832) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 46734412161093) (lf 7527055294175667142684) (lf 46734412161093) (lf 46734412161093)) (node (lf 6241820701) (lf 819754092523339828) (lf 6241820701) (lf 6241820701)) (node (lf 141304358953151) (lf 130853024677926) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 1335431) (lf 17249059068) (lf 135253084520516) (lf 1335431)) (node (lf 12416524455) (lf 1144008871808360492) (lf 12416524455) (lf 12416524455)) (node (lf 6912811079) (lf 100066027552796) (lf 6912811079) (lf 6912811079)) (node (lf 8523604055) (lf 117659824472116) (lf 8523604055) (lf 8523604055))) (node (node (lf 1171471) (lf 3424565) (lf 9445561709443177447444) (lf 1171471)) (node (lf 1433769) (lf 1008918479804039244) (lf 1433769) (lf 1433769)) (node (lf 130306155323533) (lf 100066161770526) (lf 130306155323533) (lf 130306155323533)) (node (lf 16443547813) (lf 9371909869724328706120) (lf 16443547813) (lf 16443547813))) (node (node (lf 87421443301511) (lf 3514795) (lf 9445705852119044259910) (lf 87421443301511)) (node (lf 135802102669479) (lf 7379454317788934766616) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530389) (lf 9298122875837170237480) (lf 119311307530389) (lf 119311307530389)) (node (lf 8523735147) (lf 16375832692) (lf 8523735147) (lf 8523735147))) (node (node (lf 8191210140077751713934) (lf 734173611149213724) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 9371909843336049639448) (lf 4094074909) (lf 4094074909)) (node (lf 123709622509721) (lf 98967723868206) (lf 123709622509721) (lf 123709622509721)) (node (lf 140204310421687) (lf 118756651761676) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 127557845188696) (lf 13221601413)) (node (lf 15772016811) (lf 12080144436) (lf 15772016811) (lf 15772016811)) (node (lf 48933703852103) (lf 7896125283639350624284) (lf 48933703852103) (lf 48933703852103)) (node (lf 106390194929471084095537232) (lf 109963377180726) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1543675923) (lf 3522881) (lf 9445831926520331796502) (lf 1543675923)) (node (lf 64325255864371) (lf 14362001475) (lf 64325255864371) (lf 64325255864371)) (node (lf 5033746447) (lf 9298077834343338311710) (lf 5033746447) (lf 5033746447)) (node (lf 16040911047) (lf 138552156323916) (lf 16040911047) (lf 16040911047))) (node (node (lf 7896026202252887867526) (lf 3195253) (lf 9076870055333542608976) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 9297933715856727310360) (lf 35737953558569) (lf 35737953558569)) (node (lf 9003002017000365523092) (lf 7379508371979579588652) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449976913) (lf 1153002877057458196) (lf 7449976913) (lf 7449976913))) (node (node (lf 417827) (lf 10940022812) (lf 417827) (lf 417827)) (node (lf 8523358271) (lf 9297870667660967264284) (lf 8523358271) (lf 8523358271)) (node (lf 778315) (lf 1135002771931004974) (lf 778315) (lf 778315)) (node (lf 2089211) (lf 118757188632596) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13355901063) (lf 3522845) (lf 8559928838321111941132) (lf 13355901063)) (node (lf 130303739125901) (lf 112163272884288) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107668971721) (lf 9371954881531346681884) (lf 128107668971721) (lf 128107668971721)) (node (lf 1892581) (lf 1008916274136809536) (lf 1892581) (lf 1892581))) (node (node (lf 99516071190675) (lf 3490125) (lf 7674728341350577111096) (lf 99516071190675)) (node (lf 103916265447589) (lf 17047249022) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223437) (lf 9297933724652820332584) (lf 6510223437) (lf 6510223437)) (node (lf 128108407095464) (lf 138553498501216) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 119309428007063) (lf 3539325) (lf 9445831971600308535400) (lf 119309428007063)) (node (lf 101716906541208) (lf 9371756720948718764056) (lf 101716906541208) (lf 101716906541208)) (node (lf 122610110881943) (lf 1135001672419377196) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443662515) (lf 936857584546742342) (lf 16443662515) (lf 16443662515))) (node (node (lf 125906229436549) (lf 963857187447791646) (lf 125906229436549) (lf 125906229436549)) (node (lf 8657575997) (lf 774704902110019612) (lf 8657575997) (lf 8657575997)) (node (lf 2056403) (lf 116559910174766) (lf 2056403) (lf 2056403)) (node (lf 9445872513900345131196) (lf 127554355527716) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10537246859) (lf 3309863) (lf 8781388847497343172622) (lf 10537246859)) (node (lf 11142328850567594852366) (lf 139646432968739) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 59928551710789) (lf 7895981169550786134046) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315726437) (lf 14362001472) (lf 7315726437) (lf 7315726437))) (node (node (lf 7822122132367603810436) (lf 3473751) (lf 8560226106682844512324) (lf 7822122132367603810436)) (node (lf 1499191) (lf 9371648634557661675544) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 963862685005905960) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389500973) (lf 12349300792) (lf 8389500973) (lf 8389500973))) (node (node (lf 103914386137229) (lf 819744752580083736) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564851) (lf 1143997876692058136) (lf 1564851) (lf 1564851)) (node (lf 1777753) (lf 9371900847131911159852) (lf 1777753) (lf 1777753)) (node (lf 139104664330421) (lf 1153040260453589080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 100617059377319) (lf 1144006675268616232) (lf 100617059377319) (lf 100617059377319)) (node (lf 117111747322053) (lf 95667980976156) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 918833285130879028) (lf 15101305045) (lf 15101305045)) (node (lf 9445881521099733975230) (lf 108863999754296) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597579) (lf 17249042656) (lf 127556637229126) (lf 1597579)) (node (lf 15637749925) (lf 1008901980485607470) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 954848888547180572) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523603999) (lf 9371954894725486215220) (lf 8523603999) (lf 8523603999))) (node (node (lf 10671480971) (lf 3424567) (lf 9445624759837960749076) (lf 10671480971)) (node (lf 3691421747) (lf 1135019264605519939) (lf 3691421747) (lf 3691421747)) (node (lf 8117504253868195217548) (lf 918821190502973470) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986815079) (lf 138551887888456) (lf 7986815079) (lf 7986815079))) (node (node (lf 118207768879239) (lf 3342691) (lf 9445795924111591833670) (lf 118207768879239)) (node (lf 105015642742935) (lf 92369177608216) (lf 105015642742935) (lf 105015642742935)) (node (lf 134705007239381) (lf 138549740404776) (lf 134705007239381) (lf 134705007239381)) (node (lf 909359) (lf 16846340214) (lf 909359) (lf 909359))) (node (node (lf 4362330137) (lf 783715955829489692) (lf 4362330137) (lf 4362330137)) (node (lf 8389107741) (lf 139648178307096) (lf 8389107741) (lf 8389107741)) (node (lf 119311307448473) (lf 7527091332868290822190) (lf 119311307448473) (lf 119311307448473)) (node (lf 140204310192311) (lf 140746884644876) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 882795696851353733) (lf 3162383) (lf 129757942218856) (lf 882795696851353733)) (node (lf 24741897609229) (lf 918834384642531382) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874309) (lf 9371864809538799108124) (lf 57729796874309) (lf 57729796874309)) (node (lf 123709890961617) (lf 8265096208204882935862) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14161191059) (lf 3260741) (lf 8560172045895129923620) (lf 14161191059)) (node (lf 64325255864357) (lf 15033720928) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322920481182422974478) (lf 117658348077086) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 15503777959) (lf 9298122900026426048596) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910037) (lf 3252619) (lf 8781695132953935151192) (lf 1677910037)) (node (lf 35737953542169) (lf 7527055291976643887128) (lf 35737953542169) (lf 35737953542169)) (node (lf 65426915254343) (lf 9297969755648862617644) (lf 65426915254343) (lf 65426915254343)) (node (lf 7315726417) (lf 1071947981182058534) (lf 7315726417) (lf 7315726417))) (node (node (lf 1466531) (lf 1144000075715338268) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 6641584557038233780252) (lf 4228243487) (lf 4228243487)) (node (lf 614427) (lf 7896107279136445759534) (lf 614427) (lf 614427)) (node (lf 70926889558125) (lf 91269531746326) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 9597722763) (lf 3490079) (lf 8707691942095406694412) (lf 9597722763)) (node (lf 12684992653) (lf 117660831105088) (lf 12684992653) (lf 12684992653)) (node (lf 1044953874296258756) (lf 6346436652957855711262) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1876131) (lf 954875276826345536) (lf 1876131) (lf 1876131))) (node (node (lf 117110136283283) (lf 3440975) (lf 8707800052675719594040) (lf 117110136283283)) (node (lf 134702591025317) (lf 6346382606463792283672) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101206733) (lf 8264925063722461151272) (lf 15101206733) (lf 15101206733)) (node (lf 16040960235) (lf 10403020812) (lf 16040960235) (lf 16040960235))) (node (node (lf 118759605084310) (lf 3441023) (lf 9076897093423981297774) (lf 118759605084310)) (node (lf 1007677) (lf 7896026202248525037592) (lf 1007677) (lf 1007677)) (node (lf 135804116164807) (lf 7896107278036934131756) (lf 135804116164807) (lf 135804116164807)) (node (lf 9224480056519836713138) (lf 1071965571220619334) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8412526037914533249156) (lf 10940039198) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 581699) (lf 7895981168451274506268) (lf 581699) (lf 581699)) (node (lf 9224371956932425629850) (lf 9298122879135705120814) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089087) (lf 140748495257636) (lf 2089087) (lf 2089087)))) (node (node (node (lf 112710479093899) (lf 3391789) (lf 9076734911060837531662) (lf 112710479093899)) (node (lf 16040452267) (lf 954873085252239432) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 6715398556030482104350) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693605) (lf 1135030259721961536) (lf 7315693605) (lf 7315693605))) (node (node (lf 7822230220957885309060) (lf 3277145) (lf 8781623064364780814404) (lf 7822230220957885309060)) (node (lf 65424767508503) (lf 6641539518842936737816) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327403610181) (lf 1144006672785080360) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104127639725) (lf 13288824902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 990895282651873428) (lf 900803493190197272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1466539) (lf 7896125281440327368728) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 9371909854331165917228) (lf 53332287348809) (lf 53332287348809)) (node (lf 1135041812513849524) (lf 1130538761970434152) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 6715398561535624495238) (lf 94568939257900) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 117111478853765) (lf 810733699129049116) (lf 117111478853765) (lf 117111478853765)) (node (lf 14832804045) (lf 12080119860) (lf 14832804045) (lf 14832804045)) (node (lf 8658083965) (lf 129754720993336) (lf 8658083965) (lf 8658083965)))))))
set_option maxRecDepth 524288 in
private def p38661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14ca966c55908494b2e229868b0d994b269638e01073a34d2963c393071a0e3c69f41398b92170c1e487f6826b04e400a8134a58b0cf495f478d928e24f43c652c3837200d40ec52c186820ccc19e8b58a57f2d541a18dfea57b1d8c62247858bee1dfe2cd86488e271e1432d877e8e231c4c32c8710a5770dd41b688130ff14ae64a98883925e220a95bc6490c46205c32748879172221a95ac6a10d8d4ace1148276a5631a640f0451b8a36177a957c277129b25344a7888a832b0dcc1b686250329081e1e383cb040d45ee3d8871b22f54ab61e28322a54b195c32c8728a1bb4374870873321bd464613b87b1232121fe952887ea55702ec07d52a98f6e1ed440c52a7a38a0e243ad82ae8f571d4c3c047a78f4e198c3d5527186d649c44a552a5929e25728ddc16b2376177a94cc0dd25314a8e0dd92a18d7a081a328c3e50bee17e4208464f8ca2170c327529f92ca22ae1b588b911554a76183929b92be227e4a2889ea533180c8b4418182d2060294bc6250c914a56277875e926f252449b52938fda1c9a948c1bd04620092947c2fd03e54a36134872aa517005c339528985121fcc3944939924e24e2943c2a507114a1601d80f6a507030c2aa84f6a5031cbc490527f88723c0293ec22f0e5549ee283927992a223ae4a288eaa4ef1ebc8bd527588aa1b32939c6ad0d9d49c64ad88a4a4df0ecc1ed526d87261f0a935c5e70f810fc61ee83f0a4d3251c46252678b96177424f41c78362071a3e1c7af0f851f063d787c0a4cb1ebc1cc87c2a4c71ab4366525b8f72496a930c3dd0cf610fc1f8525f8e5608bc1c4525d84aa0e2292dc7550bbd496633d84410d8d495e0d9804905f607c41a28871128e228292ac7770fb1494e05d80f6a4a3064c1e783cb0e59493e23385e50905493631583cf0ff1466e1e3919aa49717fc1fb849ea4931edc313879f0fed491e3b9876d0ce5122e1ce86fb0f8d064e0b58192890b12142d8848aa48b178c2c28636a48717c437a917aa483490474087ff1cfd4906403880d1db51f6e30287daa47f1344402871b227103fe3da87d90fb61d4c347867281f303e400680fe904f00ec2054825800e209c412523d8dca11ca216c057085948ee8b9890e885b0f9c2b486bb085948e61e687faa46f1a2c204523583760c5410d8204a46719f40e34529837614a290cc3e7243114a610b83150409146628c85290bbd48c60dd86b30432080a917c6890d9d48b62ff84a2a4570a941925229807603ea451c8691145489e4a389208ff71edc3fd442787ce109a912c3e5037200f4012522389da177a798c69109321042423d2230d8d000e0018001108d3cbe7988f2f0bbd488e4348922a4431a6401e840c908f0344423858c90d32524434521f8a76163290ec7530f51109e2ad844b084d486e3589212a433156c225842a90df02f41c4482d905a21ba035c16f00d5485e140827b071123fe49388fea42b0f9c213521387ce10a2904c3e72411484600d813aa31f20cc42e48e1a31e2382907c6df0e4d483647e894aa4171edc10386b90d7a1fea904c6bf0851481e35e8204a40b06ec1035203817604c2900c4db0c9121562fe8854a3ff0e9c0bf48db91b6256c48751fd81de037401251fb81b203a4012417f8c0605fa8fcc5ff0a6147de1f3842ca3eb0f9c35f842ca3e706ec35f8206a3e313b429b51ef90fa23f64ad88da9093249c424489b8bf2127a423c8fd108d20de41b889aa3db17ec1d291eb8f6a1f6a45ec949117947a635f820491e3256c4784833906623828f3c94f10fd47868bb891091f323c44ad894a91eb245c47c4831906223d2460c16923c121b6460890d10d9479630284a491fb252447e516d8c0e45b28f0c60923c1478e45e8949124547861d58180a3bf1b7c38651dd92b21d228edc897128a25428ecc6af0d99475e344877d0cc61b3236bc6570f491b5636a86570dad475633186690e4d474e32b86590e4d20be4a686f7105e24ac3a651d18e9625664ac895b1251473e8d886f712a61d24496c833125946c61cd91b0a39b45cc4a551cb8f62186c38d87e2a3930cb48e3c37f052147160de81bf0711470e3da83a90e121f728cfc7af233d47060ae82cd02bd468e1d891a290a3253c42851bfa3560f6a8dec393071e358a8ddc0c3032522564a78894a3730fa41f585dea36f139c2a651b58122074c1335179a2f21d328d9c6f7049546c62fa86f70f8d46be1c98391186146b611783a1071146ae8bb88b090731ebc1ce86f70e9224a44958839105e236c4a687c70b5a45c28d4c3a301c645a28d3c18102fa0e8c07d51a584ee0d9c18351a3853e0c1a8d0c34b02bd467e2fa87c4a33b03ac0b0519b82d604640c951998d121b328cbc695081d1cbe4a388708e5b1cb4330872ea32b22bc1ed519392ca246e1ed88b7906e22da448c8371121208e411891b0ca946468c487e8a31f24bc4b0518d869604740af518b84ee46264b0888d925e22328c3ce37066238128c2c3cd102d22264ad8888a30702ec012518182d606528bfc4ed0a6545f60e78224a2f71d243e39179925645de4a7894c90b3256c42c517592c6217e48b885ea2e7256c4ac51718b6213028b7c95912b622ba8b6c169012621561d38180906b20d442a417f82d203940bf516b8cd219840b58193023604643d4516982d205fa8b3c71f0e95) (ReplayFast.packedGroup 6 0x1abc97c53518a62175424f534f8bf2127c9a6c5cf0c914cee3128190a11705cc845532d8a5a465a987c62b032d4b5e237806aa3930f148e4527588f60fc2930c6b70855496e23d9260a4ab1a44206524f86da0c92921c077004947568ea932ca46718948c0483d90ca20f2905c5fd074606028e7c5fd02f946ce14291b18d72080a8d3c6bf0855468e358842a8fa71a3c3e9495ba372496a4a7c7af248525260b491a6928f1ebc8e749458d464cea4a0c1bb241524be1ce91b2924f0134987432b87be0caa47dc04d11f524960d8923289171ebc245491f8f6a495248ec4c9249d245e34592748f931ebc3e441cb8362072a0e4c1b1039105d60b1817487eb0f741fa49158662468a0c4c165031107d60d981f483df06cc0f7441f87be107a0f8c1b303e11f963d887e48fd71ec43f547e78f621f9a3f1c7b10fc524363d791b08f8b1ebc3e247c78f5e1f1a3f4c7b10fd122e622092d690c322e443048579172215a454c9171151242e48b891491c7245c47148d7922e235a415c90d1055233648688cc8dbb24bc36e48d5925e235243dc92f10f5225e4a28896914f253c4534829929e20a2468c94f11a124064ad8900913b256c44e4909924e2502432c92710c920ee4a4883a9043251c41046dd924a1b7232ac91f0ca9241e48e86548b83242c2e04905920a1702481c9070b81240648085c0915324242e048a7920617021b5c8a906d520a6453836a800f20a400348219042001a415c82b000d4b8e3e5868f25c54d2e334870ca63b05a498e53498d6e1092975c15925d54d1e2fe9296a5ab163c96a42f587ce0bd2103c1bb040d4ac60dc92b0a52b1ee494a528387d64a0a95dc623257548f61f4923c8fb71ed43ed482787ca209a213c057084d3cc61f28f30a46f0f9491b452980aa14a290cc057243121560b48854818b05b4062475f8f721d7a11dc1bd04751fd63db87f48fef1edc3fb47f98f6e1fe2101c1bb040508060dd820088e70fa4239417b82d205ea0bec16902f9060e0b4818283c306e40f041df8372077a0edc1b903b507760dc81dc83ff06ec0ff440b87ca102a208c3e508211bae3dd86ea8fb31ed43ec47d78f6a1f5a3eac7b50fa910ae1f3842a855f06fc15744f787d613da0ecc1b903b106460b58190832f05ac0cb418f82d6063a3eec7b50fb9467e1cf919e881b0f94206440987ca1022903c055240d4c9635d9324a46b015491a530d837a4c32924c3c9249149363db924ca3e701648f9522187ca48828e1c60523854d16276856aa687044401251e38882478a0f9c6a303664a040f9531385aa0e2296bc02f25ad489e35b9212915b1b7c38548718d4221c491392b490f322b443c48c5841e4c4a438c1b307be21c446281f3083e0bdc29d8136a68311bc251533f8d8a2c7a996c6b526594cf64088b72a3c700bc92c91e325ad4cee107928f25034a04363520783760c84903431783760c5a966c6bb259923a64a788e8a5af0f7433d92d6a673085c8f4532b87be4caa92dd25b0bbe030c27b51f5803603f2295c05923e9146e295851aa66f06cc13781f087e70f741f953358cf21b1a999c1b303e54c4e0d986a326254c36371930ca663085c18a8354a51b06cc94681f0a65f1ad497f532d8fda1e8a950c05503760c8495051e9837647a2995c541083d47a618a91e8a653018c2ef532780a647da18bc6bd062d4a4e36f92928acb1b842ef455f8aca157a28bc5170bbd4c961f380570ad210aa426c04910994c8e34085050ed120fe4a3883ea643006c054531f8a46169a49dc42f0d99042e947874f10f21da4456893a800b001408548a592b622941b553018d624c02086c1470219050e05b81430a0200bc06853058cc21b3a97cc7530f454ba698287a8927f19a439548fb85f64be22c6c8c5128e23ec2c648c9830e32fa29cc1bb23d114d629a85c50a71210e02692e8821b011c1ef8541030e107c08688c9000a24fc421809c881f0f94207531d8c0605f298dc6cf26331964395531782421e8a425c94710954c5617f8790a6270bec0f942d986320d52166c2d9059a0e22974c6a725d24a3e0d9928ea62319943338024a61f0f7c181832b25f24ba697488cca6031a2c980455f8abe177a986c27d04aa019411d525d8d621b3a3e9c70b0e1e1f4c92e42058376081249ec94712794c2e35884490d161b4a984c4550da94c1e0ab8354a60b196c367528f8d524a3a981c6df0e1d4c0622486cc862f0c5c10252ff8dbe1caa97dc6b325c31a1c97d4793a5c21c2a3c7c2370711194e3c986530f1d4bf635992fb84321b3a97cc1b30d5607ca91ac6b324694bde34592f58d5e1b3a353c3df0d4e14fc20f52f3879e4bc63158192a5df002400c86950a46103a976c25f04a60e22975c009002a149c17080faa5d3243443b52e78b9e1272972c6b50f5a19a439845578aae15562aa85dea5c71c34970c6690ef515ce1ee868109fe0fca2b8c5710b9a15ca904c05924114b7e2c992dd89da15ba96bc50107e5465e1f2919691970c0c96b410d87be107c086842911950cae3538547083d0ca6194837706554b6e34486d2a5b31dec1548712a5af06cc351804903e510961f38424909b06cc05b814105f607cc08788750853249c42642f580a610a2178c2f506de0bc296ac5f725a7188432451e980b247a2968c11b0c5215ba967c0e50c06)) (q (ReplayFast.packedGroup 6 0x3a8437c948a9d1f13142fd944d1ac20eac46091691d1e0564a4894531d4153ee1d588c1092e1f6aa7cc09b29ef1c8413b54f580da022412786fb1d1953ce26f92b6a9df32bca23944d1cb24b1c1da85fd065e53bc95b84df29e33a7c6b0880d0dee0f6c45891770f8e17c474654efa58e0cbc2ce8e9f076a53b66b094eb901a1bdc1ed88b122ee1f1c2f68e92a9d302240be54e78c42165c324518b8e42462c3f554e58c42192aa71c6bd040153863b182c6a9bf070c16254b78c3e0f0c3c494b6a9bb01440ff54db84521be4039824aa9b308a404d8276a9af4c948d38324a90b52144a854d58e3a5342a69c121064d53461e1861f0fd1533e311864aa99b0acc45254cb8e2a253aa64c0e302f5531e26b91dca98b1a4c0ee53ed877e1c7c30e846701364fb2a61c09b27d709dc9f584c0a9830e6c9fc876310ae255ca5153c78d1e4f1c38754bf8f8e52f64a5917328dd52ee2f887c6a78708a49e147598eb213daa5cc75b27a94a6e94d87eaa96f04243f59175a2ea0622a5ac8a510fa091a747c6ed0dee1be48f580891d1d52ce02a81fea9370e5414f833303860b14a4d824ea9631a4c0ed54af90be223a15cc2b902e94fc62fb93f0a95b121c2db8636a957254c44194a4a9531a5c34987dca94f1cb48aa54a58452092aa51c6fb0be21f22a50c3ab23d5527e2f8848aa93b0eac0bf549b912e2202a4cc7632831525e1ed8361058d52560638508a9270d340b05491900e522aa47c6210c9952363479302a9170edc38d94898c364772a43c5270b4d5216475850aa90707f495654819056241aa3fc3b70fcd51f630d9444a8f7137c9f1547987321d8c3e25447a88e32baa3bc8f50a9951d638e894ea8e7015c0af547189be17e4324546b810651aaa37c61d07865112a36c33d07b551ae03c8024a8d30a94177546789be022c3849432a8cb173c2515463893e5186348840ea8bf22a44aa545d87b646ac3e3545b8e364772a2cc5fb0fb1515e9f38480a8ab119c24048558bfa2152a29c6231026192a42ac85522d200cc03e80d5004950661cc94190f89514634a840ca89f1ae410054498996459aa21c3a72885511ea248e59074e511aa26d4471cb15126a2094491cb1512e27880c4a893510ca23c19b185d511638d87e8a88717f49f054419d32068c72c543f8c3a026c0c447c18dea45e43e0543d89da15b2a1dc087118150e6043817aa86f18842cb864aa86b119c2605433a69a128aa18c0eb05dd50be38e91dca85b2554a15c90b0c6d47768ee87e8a85318948cd5427a572091aa12c88d04e550163d88789053e50129fac3cb27e9508e35d8424a843238425d541f8c36119ca0b541d8e421fa29f6d3ed0981506e33086cca833476c16354178fd22384260541592a62354a09c467090d50460789168a81f23d43f5540d91ae258aa05c8a912c5502620a90f2a80f23ac28353e980e64fa2a02d29f0fd5500e20a9120a80314542ef53ff8c3610543c4857b09ce15229fec7890fcd4fee14f88a4a7e318849f853e987de4fe49f48484a7f30e542f5807327ef033c0ba53f5814e48ca9f9c59d0bee192a9f8c58f0c954fbe8e687e6a3a7474c35686d0a7db463c0c453eb912223929f4c8d510a523d647a8962a7cf235c4aa53e58d2e076a9f1c4730bbd4f860438180a7bf14cc297803b24a94f7601c81d8a7b7138436a53d98bfa06027e1c05724293efe7e1804d00963efa7e1cfe500923f0a451d3a5057e228a28ec5c50a3a256a0bcc03301fa05a40bc85dea307013c8c153d78d5607c29eac0bd055d4c86027932102754f4e414888b04ed4f4631187f6a79f014c913535b8a0a4d6a9e6c83312050a3e028828ea7971a8c36353c98d4649629e3c6690f014f16111939ea787229443e824aa7830ac40ac80f8927f198c49f53bf806a07729d7c699275d088601c82208eaf1d5c1574005830e00120efc0390d2e0ba40ef53bd91e615229ddc0370815159e2b391f6a7731a6401e8410a76f1b9c11d53b58cd219643c053b38cfa1a7436353b1843a0b7c0ef53af807a103a068c0d103914cb601d932ca75b2354481422184421a349d5c2dd03bd4e9615f93a4a753015c90d53a78d0a0fc29d2c683039149d63429274a747114c36853a188da1baa8eac6b10da1228e451834481a3475406852db8d62112496d539f88ae1b52369c6b1089e1b4a9cec6bf04054e6e1288388a73300bc15e81c8a72f012417d9332a72b23ac48253938d2e077a9c8c5c30add4e3e32b9212a71b022c250538b81d645fa425c115018920fe34681dc800b010c41f884b000a0272461c5cd0c9120b6461882d03914e2628083f2a70f1a640ef5385a53e1f929c1c69903b94e0612d81dc8a834cac2a0858c908f19f442351d5909221aa8d8c9230d8d129e07183a30c0e45a2250c4a10b8e129a290c7ed23a90a3e14791b08a2f148428b532b80964caa12bc38904ae1b8c9ba537f91060daa914c0bb24514df615282eaa6f71af41015379855a4a52432c2370ce5211643288448a5b14b420853778cc21c2a9bac06104754dce8e99272a6e31ab434386cea6df0f241c4536d8bf61f529b5c37103014da61858136a6cf0b8429753658d6e47da9b1c3cf26c318ac8c0535f8bf212729aec0df0189496e015925aa6b71a041f9535986da0cb29abc5cf0c994d5615380c4a6a7) (q (ReplayFast.packedGroup 6 0x5694ada816902de0254abf95b12b0b1a1c982557f80a202caab1d5b5041205b41bd838102de558cabf95a504ba00d491295bb260a1c3c33080b32b1e565490991f70b32156c2ac9584a60b4c14ad6557faac656d4104816f02d655fc36a86cf08aa198498895bb0e1e0a5413195bd815202caacac45d2b2955fead88209236656d4ac78f031dc612cc7895563ab6a082432b86590d221a1c349868f2afe56ecad882032ac60a54ad555b1ab623c2aaddc5dd0b96021424f55638412565422e95bb103a558c2cc91f6aac70dcc1bd83812ac60d541ab82f3006603cc05985a52b1e1e7c19655bb8b2a47daadcc6b9050a4bfaadac0af1dc656d478595b90896137477f95bd1dde083477895bf050a56eaadfceff09723c4c35c92feab7b1a4c12e93032b7712e478955b9ab6a3c2c0b595b78d8a0f5aadac209273d56ce12e870cab633bc41068eee9ec308447774f4f9e9e3d82132c69304ca0772ad7d5af14cf299c0cd81a31365299e53389a6ab5f05a40b589dd939e26640d489dc9eb32afc4db819d13bd3d3e7a78f58ab5b1a1c38751d58d0e4752abfc16d02de55faad5c3730b961c44387868f0fb156a60b6816f0cd619b401255a78d6a1caaad2c25d29894ec634b93b081a31a0c16180d0ab470ac407e55a18d2a55b2acfc16d02de06ec02c8024ab1f0a0cac7559d812e566e03684c5016556662d085970849565e00480a8ab2b05ac785956f07ad564e0cd8bc4ab23067464f558f82de05acac6c0510151562e0b4816b2b1333e45e5819b18d1561e2fa839f0f8d3ca679484b3095e3d729cec9790332272a797c05927393cae44188b29e5317742e985cb0bb23cac79784ad1e5156161968354aac33bfc21c843b2ae23c0cab08f0699b30bec66c55838d6e4bfaac0d5711e151b4634386d0aaff197432f80249e8b10e421f8f4494cf06745335441819a51027a7c4311e9d55f679087cb1e2d55ee35986ceaaf305b40b4803905ba056407a556d88a255b2abbcd5317ae067463955758d621b32a0dc68728361c3a965c68709261c3c33092caa9db00e4a7655738d5a1c9aab8ceff086a3beaab7cf03087e3beaab3c6912acd55b62918408aad705cc5e055698fee1c9aab3c493260555960b68169007203da9b3c16d02d2172c2ec80f726ce03d2aafc6912abd558e0b6816b0ab604caab0c69108a2557e249840ca62305b40b79310aabb38844018e22aab705b41bd838102d604cc09d8157064955660b583d6aaaf3bec01e8eee923f1acc10146a78c020e9448f458d8a7e1634353555585be076aaa9c6910d1e14baaa8c7bb0dca177aaa7c60300ce017c2ef83750301553646080332915552e092812b0049552630887b102c617a4453554789da164429854ed85d253b2aa2c3e507d21272aa1c5e5282555063b787750ce554fe1e38629025a064aa9ec60d0c2239eaa9dc6630cae1e02a9cc46308b61ac48fb5537878e04640c755358c52046c0c85533897a54c641988f6aa5f18a408d8192aa5b0f043909190aa570f1c094818e849f1a54996840f011e060a124c24f06b60922a94c5932a39549e3088613195554961e7881caa47068c4b65521887e411a1ebccaf1cb2067c1eb8b78a8bf1ebc406945ea88317b43b187c924f25102a7ac6e108e553c61d587d8a883139c2be850aa2eb0f0c8ba43d7995e0f5ca2054a18c125282a45c6092915476e1c794a48593476c16454ef8d1e1c343348782a9db1a5c0f054eb8c1253baa69c6270fed5326072931ca89b0e8ca64448b8bca50b4245544780da02ca1ebc3d71cb14fbe2738900a15b1c6c8b143d7995e51349f783d71d412f663fe926e87af511c65793ef07ae2f642fe83b50c46540c324859d1d3e46f4a764bd98bfa539ca8383d907aa3a8431195030c9215dc2ce8e051ac23a5474f8e930dee17b427387630f8e25444a988eb1106142c06382bd29ea05f21ebd3ef1d42137c65783b517b2511c1eb8813215a46f4a7850adaa0e0f5c409864502c2039426f91bd0ffa18740b28e8d08ce02c49ec836f06da461c8568d611d263a5474f86f90bd6139c3d7945fa8be1f1a856c79f29a541ee27f8e9287af188c26f84c5076a17f4325859d07ae41ec1ea8e8d0162188c46093d906da1fe438a894f1d3d41ee1da859d07ae02c405791cf20f605540c390ac87af0f641eb8d6129d63a7ca8fc0b1118154760728530aa2f13ec48055158dee52429f7c7df0bfa511c6b093ef1d2a18842cb95152a114fbe6578bd9288e4fbc74980e50b3a05829f7cd612a0e381430f83b509ce4fbc3c387891c6e545c74684df011223049ec8e9f06de0db440185ed28f20c9c4a5810110b20624a8dc0970165545e6b095071c0a187c0b29516aa33119c48055178bd61ec4a8a8e9f08ce200ca2f9478a7df541c70293ef2a2a3a7a9f7c8030bda4fbca3c551591820224a878e8caa27047c0af55118df25242a87c6f92a1b132ca48550b879a1fe2a84c8170c952f666578bd9289a541e2fe91a8aa0b257c3f354ef81c6522a5ecccaf288e2f64a774e8f811223025ecce8f2a0617ec72c832f17b2522c0ac864f0ffa3a841da832f1ac254061c794fe97b3066c5ec8c0118660e54a8055038bf6188c409864caa030ed440394ff87b622bca7ed17328f9522e1d591689d1f396474784c50ffa137c4098d611d1a) (ReplayFast.packedGroup 6 0x19d478386ab8e723c8499a92591e2e3bec3e584930e2119d60b583d708963bfc25c80af1dc50c5e0e38f0b0d3a00bc78786750d221a4c3478efb1dde3c5c0f791b085271ce479041ef806220b47738169117a21a42b983f3274a072478384f927823bda00cc1c71e1600bc78781690dbe07bc78e869f05261aac00c88471e2e19e43a786c7124622f44348937124a559c77d83170e224c0c3de86930eca1d9c77784f909fe141415882bf1e0e3b9c07c81591ded211e0178f0f0d1e1f2c386870b047a097423a84931dde0fc477d40198d560a4c0e38f0b03de3c7434f8f0f0dbe00bc00c868f0f961c3412e8925108e3bba00cc6ab038e3c2c0f78f1d0d3e3c3c36f802f02da05a41c085d902de3c5c3af86790e9e1b1c4918869126e249443a893b07ca1a4400c86730e1e1c34912800f07ee1ef4777876705620b0c07e8ee692773c2c78e869f0cf21b1c490872f124622f47818efb08ba118c92d83e71dbe24ecacf8ef111963bac02b8f458ab6556a49dc027006624269ad8ee690eb5564355cf0f038e3c2c36f81ef0d5610bc78e869f005e560c9138269050a1c9c212804100ae3bc43ef853b03e23bac43a83031212194a355c3810bb23bfcab89561087210ec1f28691001e3c0c7838673092655b43af429383de3c3c36f85d306f655a20f7c1c71e1607bc14986ab088a24ea355c1c71e163bec33d829303de10bc0e38f0b005e3c3cac18269050a0a2c7788ee30d46011494081f0852707bc2178f0f0dbe071c785802f1dfe0a4cadc92ff1de20a2c3558ee3095e219c45d8f03124a559cad58f299df60c5e23a8497062e00ac76f4925838e3c2c0178f0f047a098c12e8edf1dde00a449241ef9e1e4a4c7948f0f0dbe071c785955903de0f9c91392cd00123c1c13284411df507beab8869103dd24ee49d8f029e533c0c0e38f0b12770a4c226c7431e410a4e9498f0e83df0f9477f83730b96558421c800f1e0603fc249870a838f3c3c7a58f451dde1ab40f78eff089a3bc40268687005e4bfc134828b27ae3b8c43984af10d23c0c49d823d0526071c9d18efa927707bc77f8f4b1e1e1ab497f828b1dc612bc781802f089a3bc4026826927ae21cc7a28eef0dbe1a1c9658efb12763ca27b0c04f01513d2e7a58f1303de3bfc25680af1e053d2e78981ef1dfe12e4771444da5f63c3a0f7cf0f0d624b8478781ef089a1a1caba4c7f85f623fe0c38c7e83df3bc43588f0f0d0e00bc7818f611dc6011425988ff1e2609a436f8f452aea3bbc2278f0703de11244398f4b1df507be7878687005e07c40f786a91e3a10b477582fb1dee088c97a4f619e0600bc2e985cb02de05ac02980a924360a5c22786492b1618cc7834f578336398a7a5c43d1e513d1610f93709e5300c445e8869274e071c23a823d2b5923fe25992ff1e250fc634283f091933d147ab84351e950fc601883f0905b4d6c161882c8d571aac026872f2519071e0188685038d22fe0b4816b07ae1384ad7401980324a2a1f8c3f110da071a45cc16902d621260d481a315b51b660ce8ae68d43174c1bd88130ff1150e3429398862f19ec1f84265888a557a0e0c4932441034e01a8264805f3c3c01780d2826b1f2c40b402f8d0e0824abd802f1dd63bc43698f070d0e08242e9837b0702176497a856f065a3c74181854326e23c4c3fd871b1c8900be7788209005e04d479481438072569209ac6d30d0e08240b685d30bb205ac97a8153026a050c9b38009026649742b5414385ee082434392f51e3a1aa41108eef1e0e05b40b4803b028603dc07a8f1709f20ac4341874f0ed224d449e8791260214fc77f41358ba617640b59203026a015c2b5402f8da63c1c10483730b960e042ec8ee7005e0434777814305e63c5c29985030586384a0a1c20925b61b549b88eff08a63c4c2568f02821b00f4ad2402f9dce1b4c78385cb0bb214c477d8501005e3c1c34382090ba60dec2ec92f51e3a1b3c9b886630d623c4c3fd877b1dfe15ac3e5853f1e421f84760402f821a1b4c7838ee70a0200bc1ee8ef103661a1c1048f170d0215cc45d88bf12724bd478e86a90e9e4c8c3b2882305861ef436c95b31ddd04363698f07041210bc21991d51dfd034e78786d3041205b40b580d3021a070434995a504ba00e4aaa8009004e076c15895571e163c1c7738f170cf611049c48501117e212447f893902864c8c775874f1e3a0c64098813b027a487a086c0d30da60824ad8958f1dc6043478388b91dd60c5c78e85430ba617642b7816b1191043606995b11e160824ac78ee30da63c1c45c8eeb0012016477f95610d42043413495be917305b42e985d902d60154903831523d215ac09d40d381a63bdc7b08f0a81a71b4c10481c10d26569412e8039006a009c0ed82b12aae3bdc7738edf1e163c1c0a788b90a0222fc424817301a51b4e10485dd0b9656d436995630d26569412e8035007a127c98295952b1e55faacacf0b1de2083c77b557fab6a558c10495a5006a02caab1c6d304123ca477b8f611e161a1cabd4f299dde3bc41058ef68da70824ada8f290d0e1b4c9b88f031e2612b477f4f299e52098c104956300125694ada957f2b613ca6104956300125694ada95952b62016402895b91e515656aca82092b6a17742e586870da64dc436a8455093e02ac794cf291e05565610495630012)))) (q (q (ReplayFast.packedGroup 6 0xf3c3fb43f588ce17ac2e0435f82320f1c1914317a3020f5a17fc03b0a365182149c6070301099638487da840f0f3c98741ef891e12642ef41c7840e064a0a1c35f06ba240a0a0c61509ce54cc2a540bd817a1d5a07ac03b0a5902de35b872680871a3c3c9402fa40a0a5c1024019838e3c2c0178f0f0032010c77f80b7001255840a092b51246248407a872f1e061cec2578f131dc61ae435a804f1de23c744658eea8283071c7858f0f0032198432b867b0cfa19e477d8eef1e2e0974387870d09261f2c2268f02816f010c77f80190cc2195c0e38f0b1e1e4c4405b8141028610bcab8843b086a00ec2498f072aae3b9c387870b081255b449287bd09f23c5c43582c312721daa0a1c1c71e1600649888141016e1a6c01780f52361050633d867d2aad03d600c86610cae071c7858f0f117a21a43b289250e1d02de78180431dfe05bc0b584ad095e3c4c771828b0151010e00c80430d6e3c4c1bd85d30d761fec78e86bf1de20e141c0805300ae3b8c1488eeb065a09bc181871b1b51010e00c86b71e261aec35f8ef10cc2195c34d81c71e1600bc78780431e8a3c1c05b8ee304de01140f888730e5e21a4490892524b21c3c77d8493062d02de00c86b71e26071c05b8f0a8087006435b8f1306f61aec78e86bf038e3c2c1c08eeb065a010c77180b7815e0c5a021cef106063c4c1c2837b02d6025c137829111fd00660e38f0b1e1e174c1bd80191e2607bc21782651df655bcac083dd08820bd47838ee324323bac0a08eef036200c407a8143008610ac2ac87fb026a0a4a021c043038e3c2c34e802f1e1e05a40b7800900b24bac7788ee704de02dc0f8887310d22094492805d1dbe125c04a4143828207bc0e382652b023c2cab78efb08823c1c90c8eeb085e0bd477180191e2600bc1c2837b07023bdc0a180591de20894148832304de33620a1cef701ea099477d81411dde00c40f781c71e161104783867b00323c4c0178f0f0286219c492854303923b9c15887390a4e15cca774143838e3c2c0f782651df611047839581085e10ac2ac8f1d2ade486477582ff0a7603d400c8f131e1e24f432987e11e421f2c322881e81eb099477d81411dde00c40f7842f038e3c2cab7958105ea3b8c2208f0724323bac02180191e261a740178f1701ea3bdc9d288670e5e24f44628ef100b2469c29d85591e3a1d3c98a40f59e2e099477d81411dde00c40f7842f038e3c2cab7958105ea3b8c2208f0724323bac021867b00323c4c34e802f02da05a40a182171de209bc0f8887310d2072415882c31dce056407a80092425050e78b82651df60504777803103de10bc0e38f0b2ade560417a8ee308823c1c90c8eeb008619ec1ee80191e261a74017814302b20fd41ab83e7056203cc0e4959f10ce3bc4397933687eb06c434e816d02d203dc07c8009056210ac0e4853b0ab2219c78e893d0e9e208c38b878a82873c5c7778efb06e6172c1c085d91dce14dc1798505058633920a0c1ef085e071c78582652ade560417a8ee31df6110478392191dd6010c33d83dd005e3c3c0b485cb0bb209740a08f1702860874abc95a501a63b9c29b80271dbe141405b805d19a22f1c4f8882100e622ec1fa4143828207bc0e382652b023c2cab78efb08823c1c90c8eeb085e0bd477180191e260e141bd838102d63bdc0a182151de20a44191826f18fd050e787825d0d260dcc1c0814305de076a0a0cf0f04ba1a4c0f781c704ca5604785956f1df6110478392191dd610bc00c8f130d3a00bc1bd838129da3b9c0a0842b0a76156433a8ef7064e213477882150a7119d610e955482833c3c12e94ed1dce1a4c0f781c704ca5604785956f1df6110478392191dd610bc17a8ee300323c4c34e802f001201649d881e11de23bdc158826f0282495a132c1ef085e071c7858f0f02da05bc132867d0cf23bbc78b922503824bbc78184431e0d09960f7842f038e3c2c1328f170cea3c0c21c84431dfe3c1c97792128ceb07bc2178f0f04ca3c5c34881c71e16124cab6840d1e0e002421d92131dfd15ce3e58f2084cb07bc2178f0f0d220fb400c8f13038e3c2c017837307021d841329557007600f44238ee705e621ac16189390e763c0c249840909f21dac3de8711053233aa132c1ef1e1e071c78580191e265584132831683df071c78580191e2607bc18bc73b1e0507be00c8f131e1e07bc12e89251dde21a40e38f0b005e248c9d941ef803215cc78781c71e163c4c33a88bd0eca1c4434e802f03de248436387390cf255f20f7c72f1e1e071c7858f130cea22f43b287110f7a0c5c34e816b0d5607bc77d845107ad07be0e38f0b1e2e19e449b88bd005e0dcc1c081ef1dde1d9c0ee81e1043a08541588ef705de3bc43b5939709f23bac0aa95648ecf009c01c89088d573c3c78981c71e1619d445e87650ece1c422b9cf0f00323c4c18b81c71e1619d445e87650e1e1c443de893710d21aac49092690ae61d9e3e582928ae7071c7858f170cf23c1c78787650d3a00bc2b98efb0ece20b4423c027007607241618ee6905b56a41328eff265612e4775804f1dc515ce78b86791e0e05b40b485cb0bb20fb427f91e30ae614bc3b58ee7004e568a3b3cefb1dde555c95893b9056213e43b5476589263ca2355cf07038e3c2c34e802f0d563c3a33ac1c71e161a740178f0f1246) (q (ReplayFast.packedGroup 6 0xfa087c429021d0c1e19a8306aa531bfca9453fb87724feaaf2c79f25bd4a6e73e95e51c8d0ab6156832486130ef494d8308abe3199c3368726a8331d8c2f680cd283155ee30b957aabdf54fc73a55ed873224e2af5c71b0e3e379aaf4c6570e51579e083835eabcb0cc470d55e387620edc72555e19cfa0cfc5cc53fd8ea61e929c4c3c927114dfe3588672856b0f1c9fe4245857a0ad49bf8244abbb0e54aee55df8662392a146c38900cb0a34032540587721c7430b9404abbb213c42988a51106576e1b382b304894a76926844d22d6569a1afc3bd0f124a7433e43279156255c3e14279aa6e0464193835e84eb09e41b18274a3f347e42ea924aa9c3033ca7055d98bea033ca4c55d78cae1df2aead4e3289e1feaae9c3bd28f94e1e01e9386aba31a243be55cfab9e37c419e8e2eab9f0ccc19b8dfcab9b173c8c055cb9c8e3b643c48eccab930edca3e55c7871e091aae2c129040d570e1c7824aab83002407b521f874a487c3ee55bf80760baa878c7a721e156ee1d287770c021f72adac3a301c64efca265275a4ea39f2ad9cf230e7a3c42ad7c6650d6a469c01255ab841e3fca3dfcf190f7e3c42ad4c42108c101fe11a807f25ad568e346868905e1567e1138290ab2b19a433087a8aac71bdcab1558f8b2213b48fcc3f723f1562e347870c83af075c178557f925a1d1295cd2b90f85093695c824caafb1a4c386557b8f121faa3c7c7bb0f1d55e627685910bfe0fdc29755758cc21c32ab8c12902460092794c7b91e5155be35c8204aa874e5c73e52238bfe488a9dbd5430ec9019603293b6aadb18240b494a12a521b7c92647db8c0a1f6c37e9528aad313d42ef4a97a62222ba549ca93152e00929dfd565277e0baaab2c2eb0d2e0bbaab1c39d04964ae43e44cd9854a3362ab0c5f10dea1f2290fc2ed0d26487a8c5c61b231552068d88388a6230f044449310a6d3039c9b441ed83da07aca40555faaaa39f29d9c2a5276553de1e094f6aab71ea477755598bfe12729fec629025a065a7f0c6bb0f490c9e9fe83269f973f847e582111fd5555e2eb85c90a6155564038ed8aa9f18ac8dc541d8d5a5072aa1c2e1291554ce304948b05c21f72a0bc61b282d520e08e9482aa531ed4226924d0c561ad49b8551d8cca19ac39354f187421dd438287d6a977004c0ff54a3886a406aa3cc72122c5519e0c9804f230151961d080ed011a05eaa2dc94b28a745cc33e5441a4e61b3ca0ec6af0ff509ae17c826aa7374e6c7f954118d0e1a2478b493b8c0624ea7d1cfa11f4608447d553fd8d7a014410153e189ee177a974c6af25d14e16168838884d70ee417e826b27094f5e37a8e62a79313dcaa84723879a1c8a9e0c61710e946de2be91b6a76704b419353a78202064a9d1c00903fd4e6e7ef820d208d4e66095819084e309c41b38304a72f203476b525d8c560f3c92e51a58c564934226819323021c543c38101012e46929c4c79f0ff54e0e1c8838f17c124de1d0893705d53b9e39292388e471c943918ee6a7031bb41255371a37203fa9b4c1cf05e14d9e1bc8266a6c3025c138535b8e2a1e1c77753438c36507299bc0370a614cd60ab81928ae3047c2118570a657119c20a8140a64706fc8ea50d788fe435a98cc5c328c94c563dd82330711121646b8484a6230c04139530f822e4d0a982c6f70452091a980c11128954bee2c984ed259d4bae2cc815ea5c3207c22652db8aba1692966c88310a54b2e68c83371c8d4ac647188b4a5270154101528d8c56466a945c77b05dd4a0606d80ed004949d6723833917313c0e2ff8f02a4cb0ecc1da8c84a4bb25040289360a4b7195c98c486586fe0dc41c28864a4b30dfc1b882eca4af035c0125225832646ec09b475f85521d7a90fc2ed05de00e40ee521b925a22ca90cc6f71ad5480e2f885f518714756153802487e3082c1f84ee7874246b48e282a90ce527c62ff83f713e214ba3cec79d1dcd46c6236846f0475469e11a829090cb471443283889e9f0ed41d88c949e9700d441f4f4587660ec46d24f2985520e2278ec65b0cae1ea278bc93705e50b2e1d082cb27353c1e01b84109e070fdc24e4eff80ca08ea77dc44d2b4e493277bc3f70b3e14d2778c2cb07113bbe31583cf0ff53bae16582669dcf1e5c339469d8c061a72771c23327413b7e2cf951c99b30f1c1c44cd19106476a63fc03527011e2e1d1878a93e3175424e493b874203c4049818292731bd4a5d493786fe099a492c2d104cd242624388ff91ae2212464c3a322d123161e0942e8a3b175428e46ab900a1aaa24cc807093122ee0b4954e917317eca33424f8d2a093a43ac3c1283914b6306852c90e723247a7486b8732510242ac4ed2a51211e2649542905b083c9e44825805249d23d9c0c126d11b763d986dc8cfb0ef433e4821835622e23f2c5ed28f1159e35b85668fc30e74a514793874e4f823c5c60328211dae2fd945286570f9c966404b80960caa16ad1bf24c902f616a80bc81eb1a5407a4767807a4e0a3b2c60929e11d5e02c91a68e2f00f495846c78c4a167432546ab8c221344a2d469da2d2060402f91fc8cfb185c9fe46758c460f243fb424f8812181c1274653874e21522e0c087289916e604494c88ae7207c9264301a2e61fa43f285b9060222922a1c3a302fd14b62bc91b689330edca17444d8c56) (ReplayFast.packedGroup 6 0x4ebab19c6d92c663312b7bc55b1f855bd63db87a68f5b1aec2b487acade7195c3d156f18f761ee40dc83e50d3219cab77d3af09b64ee2b76c65b09ed48f691e85dea8ff2024a3f52b58cf610d495a56eba37a510c8d747238f6e1c8a8d6c3a1235a4c5439556e9add2409a81ed03d206a10dc8134ff39fe6082c7ef56e9a07a10cc80c56e7811212827a5c21f1e955b9612d87669e97096c7a556e3866638ca161c2c3211d072e01881caa0074fd43954ff59fea13fc8014fd19f9e10cc7e856e18baa171c29756df8c4250f2894d129226613fc87c56dd9fb23ffc1058fecaab317fc29785d52ab202c425256db8bfe14bab6ccfd322760afc87255c1802a5702aa9c6f919ad0b561c686f705a945fe2fb858f22fd3bae1d0837f1dd51596aa9870b0f761592b6bc29f2bcd50c6152834928615b5619883daada71ac421253a18dfa4e82a42c7030ee61f7294fc7b104524a7c43a491f8fca1d8ca42405180a2247ab68c3c303115b3e0ec81db0012195c1024edf8c063b7a9aec39126b958de1dd9636a6d30d349b4530181b24c02901c5e724054d0e1e093428d8f17dc363456780ae159a438c04d10e10c061de8300a8bf0e4ca2f54d780ae535ab66c3bd1b355b2e1db83b3076236a2b64c1a1139d5b1e806843f206d5b161ce87c4ad7f18b4b5f535d87364d72b61c1d326dd5b0600980090129212e06b884aad7f299c4e781a913315af60d48ca6ad771844309860d19855ae634a8410ad6f148c17756b587a20e2272ac5791ca910ae02b842a9e0f39c42bc8e788937126c7834ff7a40e15aa687c2390dd534167fa84351fed340e6878d030af23412687c5850afe343a78bcf1708155ace3e39177076e5ac645883daad3b4034b4e9036acf359e429b56af8baa171c29956ad874a1f72b55c37706da0bb2b54c6090fb95a9e2cf8460a6bb0e7c6ab529589e24d72154c2a9252933660b58cd8ad4b4ebc12d84a0ad474a048b456a187d619bc33287a50ae95a7e806969d886a4072b4dc5e50bc6397ab4cc69525b1212e27a884aad2f488420488270d2a0bc2b40d68108155a562f385e31ce15a4e01d82f0ad231e2473b568f87220e3c5f1568dad1a2db42c08e6aad1b161c2bc8b6e9d7f5a345c685811d7d5a362c3857917295a2e33e8e2aad1317a42f285e318693c5e01e8f16ad0f32ec2bc8cbe951f17942f18a8ead0b3b4c2bc8ec8ad070e94aa087dcad030e8c076803702f559fe302849c854f0a9c1c182a927c159f6303849cacf706e40dd8224838f1af495081c6acf348841785677839e00fab3ac085004959ce15283c906454d76153935cace30efc66d484b854e212ab37d6592cdb0674b35c1a31849596665381a91769591616e9658a52b1dc494a5401ac8a16042c58e94a6f701449bd94dc8a3f147ca0056699dde0f3c9928192909321240d181a91745311e2f385e90bc6311a86bd0d721bd21264248c60a4af00cc92b537ba6f60f243fd5591acd2564460e5669834606a45d7566781ea0bb2424c19d17811b6642486d910922c040d38bac909306ac42446d983421b62b32c69108113c1e3488f06ac9b329cb268c6a855b0f243cb82aca6df039c01f4ef187220e3c1c98be485af0b5c7784fd78f6e0a949b74fcd82ba0b740af4fcb9fae598c7e6820d1f95598e7eb820f1f953f5e7eb8ffd04163f2ab30d0371faa08347f44f17874200dc01d8f16ac87590c5c985791715597e1bf837105e5591eb238e76acbb0cbc0af565b871e0e4c5095659a4420b7c29a56578bce179473351d5a38a47541c4565586ee1feab29c6630cae1dea149c089052559461d181690cd23bfc794564f9cde161472c564d866e325ab25cb730b0e39ba4e3c9d3138e527c4f456498bce17942f18ea8ac8f15e47375645972615fc5bc556585de1d4c945d5652515590e2c085871d7959063068548ac7f160473b563d8cde19943d4563b8c061e4ab1cc015001203f2b1bc61902120622b1ac66f0cba1e023edc3cf0fb521fea52887f10e958ce6298199173152363b2948d294158c63b394b125861282b17c6f900e60922b16c875239a24e2affc7612bfd58ae14f9600a97352e41c4562982fe1e02392c7250f51589e34b877c90ab180c42a56258d260782b11c7112269573e38b81e10d2612729ebd3d71cfd33b6ae78ced19d20cc467c556d879e05a43db83ab238a55b2b10c08d01c205eab0ec31906a50c7618e961cac3f4f94a5887d48fb705ac3db91c50fb55876060875b055d586e8f586ed09314fde1cb93f6ac33070c67c53f78bde4fdab0bc1ff00aa056ab0ac16302ca2ecab09c4e7114d584604b9536811f181c070808eac1f464c33e560d87260cc43f2960ba35649ba8c4d18904e950161149404abbb04241af424582c657741228174ac130cf473e5607841a40aaabdc3bd2af50c9e31492dc847f0e5411f82bf05660c9ab02c06d11810b1e1c682c68d4b1a8c3528744811f023c0be4da59b2a0cc46d2560387261f1ab00c229072a20a23e4c3990f9157fe06382c6abfb002c00d80faabf7522caa680fa8577479c41482bb048d57e637b839d22ee57dc2d987c6abef08a41ce87af23ce20a41599304a433486475986f91b05486637a921884cb0ea413255e1abc2386aafac3a9071157ce349870aaa530f3c3db816b238a54a48f544298806))) (q (ReplayFast.packedGroup 6 0x2c42160c6250c9508561ce86f70bce1f1a0fac19b034a2be20efccbf0af632ea0e0c6c518d5053e29894510a6505262fb864882172124ac440df94ce2772026c6df2bd21c2a020cd190d8a3a62001c67b029e1954222821503820524085804d029e4e1c06f82df03be5bc402087b906ea1ed41c1928b05621ed43db84f90006346469081f51a3d000e1078ee91e023bd400186bd1e3d085634b814f042a4ebc2298f0c842b0704085804d029e4e1c06f81df2de20ac402084f90caa114c79980031efe1ad41f98f7a83eb20049548f22838301340a7938701be0b7c77c4149821601340a7938701be0b7c0ef96f100825bbc26f922108a6111410a8ef909f20ac47868ee91e023c440018f1f0d6a1ccc78a410b82163c2206fc04d029e042c06f86990f5a17242eb85330291037e0a780df02934ebc26e93b881bf3be40a781c1088a114c1ba804d270e0e0c17780df01d613e408596f10d3601040fa86b50d7a3c3478c8f091e023c5477a86790292083c25c8eed10863b920fac14f0382114c786814f03820fdc22284f90ba2042c2eb856b029e5bc434d804d270e0ac43da81f51e323c7c7848f010cee1d3c1ef853f0ed23ab45598ed1062e24d20e0c14f00821ed43db922103823a7c3df87351e45042e026814f270e0dd41c18457021611443c1410b82160b042a08f6a85830b040a7454188ae053c026938706ea0e0c3b082ef0a4a150222bc04d029e043422b8f0d0cf61a8cad9467b82163c1222bc14f08aa4f1433d410b821607d220fc7891a41042e0a796f1083e042c35684571e01107e0a784c5083e4ee433d87b50f6e1b6c2e885c90efd1b6e40a873f0e823e0a2a0c41f2771053e0a785410d2f3c340858f008d1b1ed43db88168a8323342a088771e2915060a78f008a031bd424ac6f71ad90c5e3788822829f0c5c3dd87b708ae55cc22b814f0f6e21c4280414f829e125410a87b50f6e1cfc3a188171f1114062578f2c88af12b478a4317829e3c1210ac7bb0f6a57ca0a7c457062e15dc209845f008201342ed85c91dfa07d4465814f0d2e077c63f95571dd21294770850108fe3a220a7cefd0aee104c22f85c90bae0852001c14f0a7e000c2c641498292150225ac4b512010c5e41686db0d1a17441be8041062e0f5c3db92a90c8a3dcc053872c905b1b6c35184570826117a36dc4571e1a3c8c39e81f48d1b1b6c34687330e72232c7c447ad80724eaa39ac4df10291a3646586a30d1a1b6e22b8f6d0d463e0c39a88cb1ef11a363998f6e8cab02bc02085d106fa0c5a22bc68d082601342e885c90bae3bf432a8f190daa1b3c22b86af0a5e3c242b58f1f09fe14fc75e46558d1a01343dc87b503be4e7caab877a8083010421786548d4719149544495809a176c2e4849f01a61272020cf0d008210bc02686db0f5a1d9c9c39221275e125449d86a301d61eb41ba87b707063c047708ee908763c24291859328620bbc3d381571e3e3bb42a3817318991eb678084351df91b6e93f8f048d47010493f842f009a17441be86db086a3bf43518f048db7010478046a38ece4e1c91093af09be24ec05791812c6519ee20f92208cab013436a441f809a176c2e4810d2dca128a020c0411dfa5bc435b8f150216233478640418f5a06e402087b90f760f9c7f0867283eb232c78840418f5a110421786970d26195c33d83dd05ea4e3c020805700b23bb477a8f091e223c6477286a310ee3c5436d826f03ea107c78f41f583661d3c181865510f207d23d6cf0d021706e4346810a842b3c64297907a809b08540264783a75e1494b5b404d843a013220fc7b90f6e1aec2ac87a287e712e479684ad015e3d8a17dd1871cb107c630f9174809b013410f8f0c82171eec3dc83e726fd013677c82fb0412042c77a8efd0cf6013478081f100020114772842d1e3e0bf41f993cb085e23349e78f1487e73c7c33d86a304121ee43da8923124222f449e841f0a76156c3c88f090e9e11048f18f1907e63ba434b8782883f015c7f091f683e3013478086a304121ee43db81f112421cbc94793331e3e0bdc3d641f1809a3c0402b867b105a3c242ad81f11e3e251421788cd24c23c520f8c7b90f6e2132026c209256a19ec21a804d128a3c7c35187b712421cbc93481f12666107c13482f70a764b9478a84b9095a3b940578f049f7f02ec0aa81368f0713e4174878290e30a2c3964843809e21c2160c6990f721ed4493410badea1a6477c87b90f6a3bd44218927009a5bc41048f190cf25be49d784f90a4a3ba41608fbf02163c7ab7cc04d085e11444a28f051e3e12b435a8f1490875bc41048f090876210c78f8fbf8d6a3efab7ad6f11e023f8635b8fbf919a3c526e3c71b1b8d213635d87a285f73be442682fa924f148c3bd48cb8f761ed446548778f761edc05b484d843e08247868ef51dda1a8c43b88cd1e2a1adc78089270a8e213421d8f08919b1eec3da87331e22232e12e957c90ef0824465872f12421eec3dc87b703725bc477e92b51e020f9c33986931e221ccc3938f1485f70e0c1be83230f721edc17d8fe11e3d0bee1c1837d06460bec3dc87b70f4a3c7a17dcef505f61ad478f42fb9f7e087c1c1837d06461b0443b82fb1dd921de34d821f041217442eb933310ee2334b7a853b0ada3c0420f884d885e08247868eed086a213477e8ee90a4a) (q (ReplayFast.packedGroup 6 0x1a5a00fc45907ce0f943228641003e205a34bc459126a18fc49043f3919a2b0c22c86650046197436685f7134e0fcc40b86970c7224862678eec8d2f269c2fb8f23237112ae22c85fb0caa193439886212916521c3b24023924211642558655004618ec4a287308047138401144ab89c21a5c011c4ab0c9a17f401149918ff21fd41e4963c8047116401187308957189453784ab13211a5e22c86410d2e269e0b581690e611dee1e487f880470044926865d07ce19bc2cd86250caa1dec32685fd0d36008c8b09125095a44ea4ccc61110e9261e400949e92fb08447ef49698af221da465caad0af22ae2439c3c1253d213637b88c48fe32b4451c876315591efe00883e7227a458c25691268f77022c24f469b8f7e2b4233dca4715ae1e2455c466ba39a527a255c19f13c5125e2f684e7019a247a1f5c9bb0336278a1f4c3e507d603944d940dfa0323b848134093814e1a6a00fc87307e50046008951d1d1219ac332801f2006210c39884c52a06024c33d85a107ae135454d40938cd6197438585f91195007e008951d1d1219ac32e801f01260fa450d80de87d31edc0b5862b14fa0f3c0c989870f9e31fa049cac3098a0fa41f2967f0889007ea8e8ac300221edc00f87f101262a2c222409395862134b5f401f95860044262866b0cba125c00f870d01261c2a24bd51d1d1212ac06f401f802213141f483e52cfa1112008d51d0f6e3a242bb83e907ca266424b8969109a004456180df19ca05a4a50801f2372182c4be89e90bce18dc488917713a6271c24581a31405007ea5089e914ae3394303860313a628b44f140118f6e199432e83e707ca210c31189a70e62168436683d7002217e431f87bb221a43e421a912a8023004400f8a150c9a137c04a49a78bf63bd41b991ea92fb022425244ab879e18ac0c98a7d18fe180c4d784aa92d3125c4cc951d1d121fc4550864115863b9406f8969134e069c351897c92d31a8c4b44aa18f6e29f48dc81691e1e2a843dd881301bd2a860b48a7d07d20f9424e864501bd125ea8e89990cd619743868aa114fa1c3c1f483e51dfa2b0c24b849f01125afa24bc66b0cba1c3438784971182037a77ed51d09be540a770c435208d2a86335865d1dc21c3a50ac66b0cba1c341f483e52372129478787bb8f76285437c8aa09df307841124c7f889a18ac4d792da933319ac33282950e55213663f951c8ed31da45684731909a1cc44cc4ef58bf60fca776c3e707ca43f4889843522613ba6a909018930f0fa41f283eb0a2e147c4c34ee58fe2251440f409387d20f943038093093d3a2633586651d121c9a770c6050e193a2663f8459158634164f181a314dd31fe335866518fd33964088a6e98ff1cac53ac0a726c5296e19f896c94af295ca91897c94af06acb644a2d8bca184c0d186370916296c4888a0322ee17043f28a2c93a7295c0d189d293d327a40d18a7494a302244608a50978f105425d4bbf91a2211a588c1a913752ace1d491ea935f11348cd89ae92d306ac0d4896894fb05ac53e4a8b82d2181c8dc4a87899650524eec29328762772351c66b0cca18ac1e793632336064c053872b0d4529fe1f38629023654fcb504a7d8f6e553a533cd051ff90a36157828c943750ec50d4a5f8996504a528c66b0cba0fa41f28607011212943c9870c94373a3c3874a0987561df24eec70f2941273e1d581829367180c29b49af8cca19bc3d487a513570f3ca9749898c0e53a24c3c6010a6d25b61cc91bf0fc925163da81690c1246e2011c935004617dc255493b8c1e21c6264848a895726244b489871365008e49a85e1004600441f280f7128a426c49d84fd1376262431f84ab0e6321344e781a512d912ae85089891e6e0f9c84f8f390aee19ac33293f5095212ac25688a7215623cc398844d079e1e1c0c981010aba15344388a5e931326440d38ac2928b25144dd49878356269a4a2c93b0196264249dc9ab130e069452d49359e463c848dc492385e605641764921958623364c881ab14dd232e335865d07d20f9424e849f04c61c3245fd1770fc922f6308947e90ef48ec31b43f590ae0fd2438c989034a26ba426c84d12fa06644d3484d833e066c4b44769901a29ba22cc4590cca19741f383e50ed21b3232ac5fb0f6a0fa41f5865485830b041eb484989c21b32421c1690bfa0fca3b4c4e108b51b6e47189308cab05ac3b4445987ce0f9432a84e108b1195636d83e907d619543da85fb10860f5c45f876890871b6c94b83d6905b400c92646558db62a1c1eb816b0cd6199432e866f07ca20b43db83f3200617dc2fc924d14fe1dec53e870b0996195437a9128905b1b6c5288a87101a0f5c9fa8a1b2dd62a2c40b871d0c9e131426f894f14f91efe3ff8ad68f771bd437b8a088f0718842b6477f8bfa192a3b4c6250bbd1d0e1e5952e8e83189c2ef4735886610ec80746db87ca0f9c21786650cba1b6cb4f86cd206d1b6e32e8665085e0f9c39a84330db51cd632e8665085e0f9480683e7201210ec366900e8de3110480f46db88821b3480f46a38cca19bc08d955a8d370f2c8c0469787e6205a33dc5f92a8919e632085de8cab0fa41f5863d0c86177a0dbc1b5036e20a22a0c5f528ae561a22bc6410c7646e2222c4c915350fce3db862323710e0e32b86610e1d0c5e06680c9178d0bbe6728bbf0196) (ReplayFast.packedGroup 6 0x83480f4981930227b24f9c3cf04c61bb40c68295053219b43339289075e1ff480480b3136e13144f98a1914f2186ca1749f3a0120f3c1e383af0ffa26044f981bb144e292c38f81e51fdd27ce1e38391075e57244b288b707b60cdc52249818dda27ca0c6c29505320ebc1be837b06da06f400b81b9003a025c05580af04ce1bb480480a9078e0f3c0c6898113da27ce4fb86ab2a1a27cc4f78709156926063fe8981143228f453c871d268607948c44981a012260455a881a930340244db81a503521bb4336801d0e121f2c3e784730bbe2604549950d15912a4e333865f037606fc0dc92970d9e3f2c1aa892306a126060078017004219c400e8a9313024a5c2ce94e709ed4026336865f287645b43854fdf931a0ce45224ab5a0123f7c55a85970c42199c33890192852046c3d2856f0b8a542280ccacd136d3f7e4db8ab513562b3255ac9b70336277c55a90090cce19c4a1487a91fbd40267c8898c9fc308a438f92af12193f7e336866720063bba7e0c71f27d53ede26f8f22956b26dc55a8fb7034a26327dbd429159b066c4ef4ab5936e3edc1ec8ad3159a2ad4522867d066e25744fa91772b0e0a6437b8a109f6f2b4c7e08fb7156a19f45224fb79f6e3f064018acc9f6f259445b83b7136e0e441ed4fb3848628427c8c1a5136d25be4b781a513393e262ca864e931726c44b381a913153e0e14f94189edb05ac7b64f7f8202152a4fdc38d071e27ea7bdc6110fd13de63d882290e3a4c427b9c8130ec93dbe4068acc9edb1edc1e791c4939f18244e74f6b8ffe21d254ec721013652da509c22924e1281654e8a130dea28127b1c4e10f093d5e333865f0d9d2a7637b86f915392aa65668a350ec62aa2531cac50dee28324d8c9b10356069c4d149b1936206945314f399e7205340a88fae9e733fec0a58fb69e6f254c4ab8883116e570c1b183da9e674d0c796d16f24dd3c3633686670fee3c343fa4f238bf250ca78fc4151e3315ec0a04f1194ea1cac92643078f120c1a786c3cd0e553c26336801d0c7251ea782cfb31f6210c47da4f0189b6193a77ec1690f6a0eac8e24ef58cce06ec33881bf06460ca41e487a29ddb20748f54307853e0c1a772c4cb28693b863bb938a9d131ac49934e6d8e6a4022672c01300123392706c7af0bda229a6e3c4830b76142269fc62514a134e620a84c29a0b0f2c053818e99cb18944e380a30321004604f801098ff13d4092856e8fc71e6c3ca867289531ec425484ad114e25743f14c3987de12025d2c6270fe92c464098add874a1f62545c6230bf61fdc54587f895af17f4a674ad189c2193a3adc6af0eb619ca49ed3a50e9e219c49e87909587188c3964ab980be00cc0084aada3022a861b6818095372a6c408880b19f92a6e68d880d19f12a3e2fd8625075645a49ec954d2466064c02f801095171ad48f586df01fd2a0e02992148aa30edc30b940f0aa129fe25087171fa529f63db83cf237529be273860d0a95295e310934494a317e426f864c948f044c08e865c94731ea47eb87a2945b00dc24d841114471a543ee40638dc2018c23940118022460a50dc0112d4528560089682941300449914a03802247524f4c01124ad278e008928093a70044ab849c780224c3a391c0110e45219600888648f3b00443ce469d80221a72329c0110ca526ee008954a936700448fd49af802255024d3c01123f92646008946a926b004494849278022491a07fc01101fd19ce0088672804b0044012491f8a4a055491448cb89ce210e2f6891e8f731ee44a547f18fe21bdc37a8d388fe3383437c8d3e8f7f1a1c38647b9a2e64d0a3b4c7b90f6a1a5449347318d1a3c8a351c17317ed1a6e38f871b1bc11a5e38f8dc6817f02fc8dd836d22d115560b585fd268e15540c9467b80225534aa5466f89da163c297466586fe0dc41754023804655dc5f0819b18f109260e182488cbb004403d96748cab0044040924288b33ebc09f8fc0862f2c7c675833f19f50bbe18b82ee888b2be458a819b15b90fa6b4683e887d70584185815c87d339b473a857d16e10f9eac88cb31eae30e21f2c6f917c1008e011819d03462f5a011cba5035231ca00fc38d28d9004601186650cde007c0b483e907d611642cb88430bfa541cb1a87a3002250a431286550cf646e43f88f90802300441f5801f10862b5a008c01f07d22ab41f5876907ae11640118597003e00441f383e51572294454d83ef0e3650221f5cac31a0a33941f580230d4629fc3078a6f15ae51fc9a1867b1242288a1f5c0230d4629fc307801f07d2294454789631216232c2228636803f29bc4d38991003e0fac34d89af1375007e332865d0d9a008c35186970e62007c1eb43eb932229bc1f584590046165c332866f0f4650a431286550cf6205c49a863f0f7d26464c88a6e935f066c32a89e28e631164011859700221cc24d3ca6f0ed226465888ac28ed31da40114945a92a522a490c0a72a6d233647588d28ed3168422c43e98f16008c32e866f02fe28241f444b58c2e1ec427385e30c6e243c8b988f10fce1f8c2a4836509691cc631189908d432074353469780221a8477a44ab90ee21d222bc62901250fce31187f48047008c54188cd1586116401183f30f6a19543988169128a115c31c84aa87e71da433280230cba1b344668ac3003e11641f985a70c42))))) (q (q (q (ReplayFast.packedGroup 6 0x6ee00b81330042270c32f866d0e1a20b440f904e837313442f392768043207c525401d802e19b4333898d033e06ac00e897913b23db453a83ab0e5615ca00ec98d033e005c3db866d0cbe003c010801d0c4606e455a8169026617f438689df26c602bc0559347239e252429285172dce11ca0dcc81313ba292c4b3418d8e3e20e2099d0092315005e569871b14d657c4416866d0cbe06e40c68017102e1c34863915b140a04cc0448fb320e504ce55a89b70352298a00bc18d14d63f444b288b7076e57c441681bb037204cc86990c7037a005c10589f4802f20b4af88a6b076e3f444b288b7031a04cc0de832f105a57c47c787b50cce06ec33881bf13ba25bc8e283a513ee005c1918325262e25e20dec3db21da27ec9db89728267063453581bd02660e3c5084133852e20742fd87b514d63f444b288b7076e20b433381bb037e06e41ed832f002e3f7c4fb89bd074a0bb411283d1238a466442485d30b42192200bc667037619c40df801712de0c8c19287a3025a04844b340178bf619b4333865f0376005c01081b911823bf41d580b101120f1c112870f0d9a428489e8a2702663bd20dec9f5031a0a6c333865f0d9e1ed4535882d037606e44f681bd071645820dec1bb037229c44f691c522c20f144ce8ac4831b29acaf8882d0cce197c14c86cf23fa1ed41d481bd031a3d5c53891c4837b1b4414c81bb0372434c8639155041a27bca8684cb0dda44e405881bca3fb199c32f86cf037606e440b90d3218e455410689f492ef08a4a7b482d905a25da522c37b0ba61fe20dec1bd03722912831d06321ca11f48754ee99dd240d24eec3ab13b9462e0de81b9010e462a368c08b0da13fce00780210f0a168407d4f578f6a06f40df818d0532267c8fe816b13152b1610486670cbe06ec0dc86cf146929c610481bb03723d5cad84a0d831a0a6a4ffcff3200d279633382090cbe06e40dd86cf2735270e4f289c313fd279637b8a71158a068c4f249c39386068c5065229873a527c37d9426a44b1bdc93b51fd82d20e9c8e251fb8bce50b43f251e387423f5a8ead2830bbd27ce1e689f2a37325444ab8897116e525a8d2c36107b5462e1d38266a313172c1c45187807214d27fbc5391fed460e30287dca2eb513ca7187f4a2c30edca7f513d8b2a4b4a894c1d314110c6e18f831b0711449e3e58042a24b19a43875113827a0d5a3d6c21d0d321eb2886c009242943f6a458f730a4e1daa850c3ab2d51427e34486870fa92a860c8818f0b862a8209bc00d001204da84dccfb179a066c635507b98da319463085f1101a1bd454387c683eb111483d8ba303ea318283dc199033e2f02813c627204d29be2bc8a6e94fb18ac53e4ee18b263b8283cc43f294541de19a96d6a04f0484af2451d8b9a1472368c3a90da1406640289988eb706fc3ad4a578b1e295a63fc62918fd2a3e77e8a8e8cdf17dc3374fd1900e57227c8c6052909072e34281ca8923187cb68438786f20e1a031c49100c53b8e3808ee2842b202c10a42bb87724692135c395057508fe121823e848b0e6c12241ed84de09aa0d9c1b303d93dbea3392249e2f1ed49b84f118d7a56ba784c7b126212b361ca940486031ec41804a1bacca3c5a1c0c3a314350a9e1c082a695930974b524abf873e538254bc3592bb50b2e00182ca95270e749824a8b8782462a28ec5d90a3929e6315966894a71e2cb4042d780060b5a4f6c32f2cc521961d49528870f0e1c4324011a5e200449b149c1876a59c24d1c8131515267e3da95f4933b596c4b994eb13f52126333865f109125de7b78a6a92df29ac4b789b703522afa4b7c82d05320a5c53589a31f2225cc1d785fb12de066c30f899d133e21d41148961111a53e24b9c38f072226724b7c9df075e25cc4de896e92e71ec41d783c7137a3f7c4b9897707b61c741148a96937b199c32f81bb037226c43668225065e53fa4d8c4e10b424a5a4d1ca6b05320db44d88ad30bf619b432f89a293633d641e789bd03522b224d1c8130c4647ac528870e93370a7caee49978c121f7432f86712a6658a41a9498b93da266c0cd89c092cf262c5668997033e259a4c5d39d134525e64c589b112f120b64168a6a949719b43338f10905b20444168abe93bb19b432f89dc905b201c3fe87b50cce19c42fd8ad30c46540c3b58f0d105a277c525837b07923c242a987a894973bf40cd89b6905b19b4333882c858f0cc414f82c68da306f40dc86d0948b0ea41334a3d87561824336865f0ce256b43c087dc946b0d547e54a278cbe19c4a8396289433128423949f7948a0cc451a49f38c461fe24e5c4f727c5260628992828da31c24133418d8cda199c944836d037a06e414c8295031a1b4413380870162022c4c095251eb126060dd8981078e0f3c99d89cb143227b451e8a7903ca1c747f749cb8cce197c0dd81b9156a17ec94b86cf260e3f2c4fa4981a03228644e58a5301361c7c265907c8da327cc0c68295053219b43339289075e40243688f5913ee27b44c09503156927de37687fd037606e44fb8ab51432272c4d18a7101361c7cac3907920ee254c106957e93ef1bb43fe8709102626dc56689cb14f2294c30e871b09964772368d00913e60a641d7866d0cce197c0dd800f002e06e47ac864509be138438586d1081a484c40983d7130259847e887351fca) (ReplayFast.packedGroup 6 0x264e20496650d2a1f52242d3950a11093e242824f100e0ed4506424f8996264c1278ace8a2b26ec90d874c849f14544df824f21fa2b52127cad507561ed42fe816909b60f741ef8f73102627ec4d4824f294243d4ac183f30d761d4c3d480110abd26fe56a85150ffa132c31194a10dda1d943b089bf0bfa0f741f183e10bd6120446988eb0a0e15dc32549bfa1fa2aaa4cac481119a141a4c9c3dd07c22b1228ac485033626e2242c99513c2264c2428515137e0edc53845159026493422686b520061b7c28a4485932a230403689e1151e0f2c1e783af09b6510c1ee8a71151228a450b84d50df20e3ca528485110929c64038a0c94973c2443e4a0d87be0f84265861b149651f24cacacf07ba0f8437a880d0be20e4c49c895311aa132c240499393c22a140d285f302c64fd44c989951026493422686b52b4e4bfc28a4995a7ea136c1f183df07c21cb47b683b3141a1c7c4ca897914e22af490a86151ebe229c46e84cb097529c62fd9535015e539a4c9ca850be6058c23a89931eae0edc5064993950a06942f9816307c60f7c1f084cb26c629c404b8a2513260ecc38f89ab097e2aec46e8615114e0da49f54a85834a136c1ef83e10ffa2034568924d089a132c9b192f30d6a025c08093f520064bfc28a8a85132626ac3638abb1e322aba28ad24d0dca19a41e792f30f6e1134312816b0bf61dacaa887d52376157428a84f6941b1ec41f183e114193db61f183e114521ec41db8a0d8c3628327acd10d08152b464038ad494e30f741f0854094430dec1b9896e93530f344b744db89b627845108a6d135217e469f89b115a229c440b49a989c218943c28093144229b41ee872d135226c43268ad515a22a6440b89b90e36132c1d588c1145a43ea4d4c6250126288439684e114da17842fe85fb13523d5e5148ad915463c361c9880d09963c324d4c7b107c60f8430d871b1fa2257445381631ece132c4d44f178dea5432788c595227a193c77ec5fb102d288626d89e109c2188c3c2950314da0f3c9b19467013e3bf451085770b422b3c5558ab715a2263c40689b9092e17f41c08a369443024c2708a6d268e193c51e87fd13722b3c5108a9909960e44786c71f129d3bf62708a6d0b2a26ac9a38ef595a226e2562c3930be21bd44068ac499cb088c2314ad38ec2141a568c1a5131d2b16a2b89389573132ca0b4ab5a93e1bec4a988d509112aa6474850894c718942fe864c93ef0eac4b744db89b627dc3b58ad514da136c531819b153229c674789b8935b2a4474789ac94c727dc56887fd14c529ae5258fd094c7187c1ef83e1099651bc525c71b284126964bd8a59293a2692513d3ad090528462fe864889b727dc5678a4b1422136c2fc92b69423298c3d7816507c60f84270861d144e295453d85f11421289e4fb81650c4619243c28a590bfa289c1cf89a494c727dc3fe8ad0949727dc568861d0ffa2b3c1c989f702ca205c3118a3d144e292c270814894970f8c1f08a8d0be2291e37a945e944f1ebc1f183e10bda24044a58a26947b17e49004a2792722a6250ac0c702c128461e18a0da81651f2502c6f52b0d150637a854093ef16844c785950aee0f741f189f711d22adc0cf8a05141a285456a8a11134a17bc06585089423067c1ee83e302e23dcc3b08a110a0d285630c819f02ca0f8c1f087b1114e0664508c5eb14aa3a3c4d24a0d8b362aaa502c5950b3627dc55b8619033e2aac0b283e307c2383453949f78b2a1874479857713ee2ada4fdc3c912dd2416a03890493ef0f8c1ef81050a9516be314943c8a1b14342d7851093eb49044fa880f10123b724fad2411d06200474249efa58a0c5a4f4c3e107c6229a4f2c74b12b253424f1c9e3066a0ce46ff49e396aa0cc45b949df8bf61f724eec65526d601aa4ecc0d50ca9274e70d8ec30ec63b5a4e3c20b251d270e312884903251eae2fd89bd23d61f541b683a50d2a1eac9e849bd892659924ddc38f07b526de08c953702b6027c05186d0817f05a405f85de93671bb43fe94a0935f341434b49a7846a01aa4d1cffb04163f524cec3a70301265e14f949893230ddc8e3498da8763a3c1c194a080231a3c370865e801f003c008498b801e2ae24bcc00f19c925ce0078a468fc7003c3f1496f801e268a33dc00f0cf5195600786548cbb003c32e4381801e0e024b3c00f1429252600789e8924f003c4f14849801e274a416c00f138d1e8e0078f108f3b003c3ce4781801e3c5a34ec00f0d391df600789ba8da3003c4d94673801e26ba338c00f134d19b600789908ca7003c3294667801e249a07fc00f01fd197e0078672804b003c01245178bf219242e785b90112518c7db41bf82f605f41b685c3032506f61e09190837717f4a7341b98bee169a099cfd9207e08347f64021874a1e0200ec3a30525005e37b81b8801f29ac00b866d0cbe0074010862303762ad4a8381330e1a06fc0de865f001e137c0448fb713125b9c7f9840e837b197c336870d140a06f20dfc5fd2992167405892b6837b197c338877d1552412a0ddc623105a199c33888132a061dac0dd89dd1e1a21242cb89e50f52262c1a5967a8043007400b866d0cbe00840dd8f5902665274a758efd075627747478a3d07920f34506870f132e59ea0ddc66d0cce19c49798a7513560464395955a8043005c0dd80211eb1)) (q (ReplayFast.packedGroup 6 0x1ec41ee89e913ce522ca4e8e8f018e27547ef89d1090a3d3446984d30b320f5a4f4c11b2a5e54d41bb836d13d206fc4fcd16901021714062923a93d3038406a923a93b70f8c1f085ed272a26fe1ee83e30bda1422095cfd5091226e40958acf137e2b524e6c1a313c126fe4df8fb313c10c9e31384ed079e1df47778197064e15d42c893ce938b01dc3be412b956e2b547ea812b137f068c53649a589ae2a62095cfd513c21ef43d783dd25e604ac09293630caa027c91d8ffb1556183c4d280c7007603b42428a370e261d8c7a949a58bce05ec53683a3101e27a451b49878c06179cb1d817d00da2ad24a2c3cf0f3e4eca482d60b293d23b627a812501b64d52469c5e507ba0f8446996050905234e1ee83e311a623ac4a2450789a218da244c9b9240243d41278507293a47fc0bf94c906de0db404080770fc212244768a9f0bca2b1a476c24f0bce17c454a448980da093c1ee83e307c223b45638a9513b6283c3d781650c321bec48088cf091123b603683e307c218344768165159e1ebc0d18901119e486a477c113023a1952476c98713cd1f86980923b105a063a283d0f524022694283948b2a9a03543f088ef11da27547d99241156229043d88a590f1220244df48eda9162304063806d07ba0f8c1ef850911ce23b447888d52c82241448e89d0920b522c06a88c100da55341ee8fb3248224143c4891d147d24161ee891d154523bea4580d5018e553412783dd07c60f7c55389db0a123ecc92088e71596290c47886170f1215223f0c24f1e322a9c2f58a948a0f093c28385e10b5a16ccb2491a9120a2b1a283c24f07ba0f8c1ef8507018e038406a87e113ce2b1c557923b248214249b18a4911ce2b6447887892c811f8628380d501c2031c1ee83e307c21ebc3f0850911ce23b447788f111aa20dc4e6806d010e27e44e89009138927e6043806d049e261c90d89f91529273607180d501c2031c12789cd13b628cc920876314860b1c53249cd81aa03841ef8a6f0202278447cd23b15411f861278aa713aa48ec9209363148243ec5588789137d141e12783e307be141c5538aaf13aa2a34306898702f606fc52c83a70202203c505854b11f2527a283c24f139a2b1c54a89db0a0e27e45324507849e0f741f1944d02f628cc1d38763141e141c93c87e093f3093c1ee83e100da020403b8087105a283c68286fb143e122447f91da939b0f744e689e7153e29cc4fc806d010201dc4168d0525e6289456c90fd14f527e61ef83e102fa05ec0df85c306da04048c08097099205024e6c60d07c60f7c4c3944d02f60e9c4fc88f30a9604040df89cd1392203c8e249f987ba0f8c47491770a0e1d8c5178a2b13fa203ca4f49878f5e1834036808100ee021c55a882d1a0a4bcc4c38a551546281c50e880f137e08a43908789037a584451f498787ba261c50089f9142e203c53dc91d281a4d0a4c3c3dd07c21bec24488d512a6527c4c3880f14f52ad61ee83e1139a27144e8880f1569269690090f52486269478cc5e30bca2a324d2d0f52402490c8e3813d1e32239c8fe83dd07c6522c06385090346269278cd243238e18640b283e307be0f8447889010a963c9c78c81a314a93c9e46091fc9e333c64a4591fc9e3301b406389d91e4e3f7c2648f19155d3c9e1ee83df1e4d490e8e3861902ca093c1ee83e307be0f845638aa7152a2304a458fdf0bd62764063850911ce23c4480854b1e4f3d1c0c380531e4d471e30c8165049e0f741f183e10f5e471c8d4944d0b8217840368901119e486c0d18a0f20122a5290dc3dd07c228048048a54a38f18640b291c7120b093c55389051465480687a824f0c0e16e404491a91182262404780d51fe648044ed8ac70c2a2a9c5198165120948060639201159e2734407921a9fe706041b6923b031e2ab408b8ff3105948ee051923aa48354dc8c5923b813e009290dc3e313aa210c4e452018c1a471c8fec1a314e5471e0b281a314b2241451551c58bda27a2482c7af07ba0f8c1f085ed0ec62412242c3dd07c60f842f18484a37720b497950f5a1ea263a8c8d18b078e180c0c791810246173c32a89dd1ff5462e051952a937f18341f183df2c8226fc41883652a0929ae2688a6aa1fb203c4048ad8a1f72abc4008ab0a1eb3f54869c1ab14d9402637d8488a0072a049b14ffb8ce24c727f9c5cf13b92a060518a809fbf0eac3048a2d139e00ec07a84110d2242827eac24f15813ece97988c12916262c9b14f1987ba0f8c1f08f189edb08a49f549bf87c60f7c4df4f5789be4a5a78cc5eb119b120c46685089e1326f4ad087d49deb11b432f4ad187ba0f842f89457293d093e1278a6c958b1a2c55ed41d0d9929e69b193cf14f12a2626f92d4950b540c40994fa9503027c338898894e31b4401284030a61136e28f87d4849f093c54c85f909be29c456a86230c9229c456a84db15022a144dc8a890b3a165c5558ab7157a066c4f04abd8aee0f7c1f0936325e6025c08084cf02812a2677a8a8594e22b54311824f1532137c2fc864d0ffa540c567857707c6262414980c706da0e8c51b8843155616e40778a85001e2782538c4db14e22a02542c19f131d145e047851694e3133c535c61b07be0f845354a29884a485432b800908192836206866e85eb15b435d82f493d30f741f187e50ec649ea4dfc9e92779) (q (ReplayFast.packedGroup 6 0x17a42f28c3aa01315749794ff382da55a27eac03b02b93e0e01d80fc9eab1a2c2084f53825e0d4c8734f4d8f2a1edc7a682af262a1f8a7a6c6570cb61964157925e9e933bbc9e782068d731fec4cf86b924f9278e9da90a080cf1b940338472825f04bc4f18e309e8708949dc845e9e5319643fb8f27ab4e1fe2097c9e31e4d049e097812700493c9e5b1833f1be53c661478d689def37fc74187631cdd37d66fa88549d8317149c84df5a8a24bea492c37f124935a6152832c8e031c1c380865e998756ac82342ff893e0bfc251435d86ba3832658c2d3133d2e2e98a870a95b3000c9c24ad58fd22b463908db4959f40ac83c900a95970edc563c3c12d992b065608b6706622d5a560c339067e37d23d6c7ad04cd2aee9c393930a5d2ade20096da956b171c0354ab18466099a54ac01b09ea4f8a046c11f152901f603e808c955f178c2f28cb08ae316642b843bb87760622182c1e506092aae1ad8272954f13448fd4aa588ce545c2404aa399762a7e3b18c8e9533134c9224a95822a0092548c42308b51ee63dc87e494f7166453d4a8d926a0e2253dd513004929ce30784c923f5210e2da884294db1d8c5c54335866a3e0a43bd01909ae21da535c0bd27aa4284532c65b224929765cb85871d8129660fe91c894ab0aac976408d811a009246dc8db1dc908de14882370e1d293e38f92b294931c1437f865e948b1c7c7724a439cf65a447164a418df21d2251fd5952b4d28ee32d934a9473168451e4a378b3a0522519c3ef090528965128e1693f30edc4fc4a3187f61282517c3a72c41287650e82ae945747343f24a258ec63af2483c7590bbd20ae4158906943f094412c8388943b198c334872b1ddd285e37a86f71ad1283e2f6960294173f4466141b3a6863142095c12b0365001e0958006920f04ac48348238256208a415c12b1055281e8b793428f9317b43b187c894031a1c55e49fda776209c8e74033874600ca135d1770f5e580c93685b304d527e61d98de0802f0e7400b49e79e5228e24f0c1e521a109e6152827893b74dd41c449d780fe00924eac72107bd274648691ab1375273603991da806717f49ec91690066017e1e389c300be48ca4e4d3e7108d271639084c9283d26fe1d4896e9373133c3629166935b1ad43da95a7235a0a94aca49a5872620344a74271913a22241d881e504e1263e1fd9538930f17fc32e840326a125ee35d897a930b025ca9a44f389e6197a4c1c3a904ca1024b3286950fad04ae0958fd5035229b24bdd1f7085a25ae029820691ff167c1fb84dd08c51d7e1e487970ff513ce279875e91a71edc3fc8a4506da1e042ef88018dc247aa31ac8ff2949093e38f83bf29b104ae127812b158112261d38087030506fe26e91f8832f21240c741438c521df40cb412b9372050c0df812a87c71abc1f186ce837f29b440081bf13d22732242c65511810f8e344868721410f861fb84dd2dc2127a0a1c143090a52745674143828612120dfc98f0b0e2aaa0bfc33112d9050e0df85e70f5e04ac1f183e10c5e050c0bf894b1202059431a848907ba234a31ac5e707c20f8c3d7812b0c5e06fc0bf894b120205940a184f912f505fe0a186350bce25ac0bf80e507161f143b092fb1306295452e8ef70afe293a4c1c96b09f2050c0d1897b8b72260a4b5c1430c6a29b40d18489094e25ec3f2896b147525ee1ee89d492d715e43f28a3113562722244caa313a22a344d585791521050e31986350c5e179c37a8142801f0f3c00741bf825612240df4801956e15e455541bf956e25ac4bd8579100218cc53581be93072a344e8897f82fe53241b7836d010201dc3f041bf94b229548ff81bf140125ee2c0898e92d72adc2bf85790b0202244bf896b03462964a64897a92ff0a4c1b6808907ba26144bf8a8109ba573492543dd9312022430383dc92d7260ca64896a87bb023c06a8ff282870f741f183e1090223544a981430f8d260e4eb857913a9122624288010c22179c3d783e307c212240bf91ff29924bec1b6838b00da1d84a9787c5129624040b2808915691226242812b155627a42bb897511a6200430885e70f5e0f8c1f08901091125d6071884b289a19544b8c11f02b9234e0b289e08913252c3f28a36890b434c4c7444b8c5213b4301816903224604556877d06fa4ca21efc229037906fe37d8ad0825712244dc812b1faa0f7c55b90d3089606fc24289710a4f0e9ca1c4485889626240df89831002184443841bf900206fc24285e707c20f8c30887b102ca2404487863713122692242c9890bce2004242817b00da021c55a448593120e8c4c389c9238a27520dfc11b2a5e54d40df837706da27e2225c8010c221f7c3d880c70a4e00ec4698485238a26fc4ed88e706ca05948b987e912ea038c06a844b139125d64b584570e4225d2469c60301ba03944694527818e149c242860310aa037407788d392f6068c4b585ab8c5248ec0c889c51559149e3de824f07ba276c40c8f54890b29644c281a301c203544ea844ba47654d21efcacf090a04ac7ea89b911a629b474788090c221ec412783dd07c60f7c1f089e7135a179431b890f1222240446884810dda428407a8f4d1e863d24293844b0b55279e26489ad8356260a469d48b13711216536812b1faa26e424481a3090a2aeca4e89ad154a132446944858c22) (ReplayFast.packedGroup 6 0x462c2e480db126a33621aec1ab06b9503e1c681c32b8e0d9c162540d9aaa122c741430586760c128e5c78928ed151631b890f22e64d0c5fb435d80c6472c2a2953d1cf616042f284d70c6e2444468846706ba356437c848b108e5814743435da2ee50ecb1d8e871ce624e4273835ca813514c487454580c618442f284d71cee16042a251cba396501e0d38c28a397501c2c0860d0bca135c2a2c637121e24448b988fd06cb1ec4233871b239651f425d854506ca229aa03c063034e3082a02d6911c614f9e264878909694f2e33e934317d14f16264942aa77b5534955948aa76f151448053b3a2e643be8778db4a75b19f464b51e1a3c208529d5c1c3048d4e56ae98d4280c74e54314809300c54e8e370870ea72b4e549d18b0aa74b068c5b953a383463d4a7f9cff32bf52efe5df891083ef07dc112539d8916332a943c3c5250d4e560d58ad481bb03bc06e939381420294012539187de51529c7ce21293e34f29c5c81123f94e260d38c24a70b32a42458c72a6ff0c5c95fc341257d4dde63581c318f54dd6485888e802f1c7c00b537187723f827e0c4d70c1e119c7e049c98df627227b6c71f1ed94dae37c8884a6ab01b4a55488589ae235c44294a4a4d7026c0de44fda8aa13f4935535184520efc233871f2985235e2f2890b11ae52b29a5c09713894ca62c291faa647527c37d807313914c5e1e087b12c554c461149562a60f0e7c9884779a60e11ca0ebc77901e6075a988c39917514c3e37a86f9166d31f637a86f918f9352e37a86f91a953fd67fa856aa60f1ba41c44c898e363222962c38f072635ba520c4cb1481490e3ff962ca19300ec864407d926a01f24e2c3c1138909c619b8270802f202c00b49d1901a27421f0c5ff07c14586403916095b3203496245598ab61562171c2e315b124961d0892493870f1c4e144978afa125a068c3bd01a1449690095429e6f0e3492145d7876a449228ec5d70a390aee1e782ba8953186c254423f8f5e08fa0f6c7b103d915561c78f36896b15e425a43078c42155216ac80d05a903460838306805b00b406842ef827a0bba982c09703794c061d983b5190d4bee1d983b7076a3222978c393072230f2031c4d100c54b9e1d983b71ba14b4e26484cd1ca14b2696481a125a54b961d286730fb14b6e9648fb3034e132460e52d389ae327a964c4c916d54b1637a9602a56b0a6463552af846208cc23952a99c66527c6a15187a442461a94fc5e50bc62df2947c299163d43967e88bfa90cb11343ca879b249a0f3c0b583a921ca219452487d724f6180437393b5262a0b4c1334a418e3e2902877d3431d094396041807921f9032e0658df89e9b0a6467d44998df21262799c77d03252b1e198838d1e6520661c7926e80c72b1c0d181ab16162b1c0d581a3253e4aa4316953f00c623b47a6812f06a6206487288bb21de2e7245dc62909da112c45d80a3015a3fea877c71321de29b45aa4f4d958e06ac94f80632a7e068c95488210c5a23b40978b9d1e9a2e0459a8905168d3d3697981250c520f3c476953f074e207c7a640638c5a3ecc9478062a55320244078b9f16163ecc5ce529f958e4a660d58ab583522bca482c3931209112e30186290896020455645878b0e47ea476c62911da2ad4040807724761df40c84ab58c5223b494888f90efa48ec55a4ac7958e54fc7a9cb7315ab06846534ac78c5a2b1c40f8ac716e606840d38ca70c5a30947d9928e91b71c7c46d4ac796e62b1c56a81a1034e329c742862902d61edc1e7924d089a4d8c979946700ce157404f81250ac61df42ef8c250caa180cb2592911dee1c4c7a95291874603b40bd4ad596e606840d38ca700c63092563cb73034e068473286110fbe18b42f28c25194e4a3c03189f5158e25744b19177121618dcb258e832c76527c6aa4ac78c222b1c56a40638c521ed4a5086091182553403180bf0b554a3e314816910324aa430483ab1182522caa685ab01b64a6405f8a9513c7018c4f15289900a39a2687c6f51b152ad68c08379156a2ab24e7c4711a1d00d60f08039006a273a778cef124864b22940c59125b94986a6e9260a4ff189c9249174a4c30ad4a5d92609e9b1fdc7a687f8a4fb0fec22e497d92fa411a93dc72d2b4e534a161c2bf058549e62ec83888f9f1f3c37f93e28e831edc3a052718b864b9a936c627271149a6230845b0d1649ca36bc65b0dad498615a93a30285491e35d93fca19f14c4299877308194336118806aa193495499687dc8dd7180452487dd0dd6199a7fad2a10ad93f3e211805a93471b2c20844ff9346491c7e7820b1fc613fc7f84fcf9fba13fc7e749a3a1923fd44d150c9a19e433427f90c89987330c803525fa75215aa92bc65726ed21be0b6886ea48f268c7f4407d804a01f4035524387320e5c613521b8882402a41bc2c5106e2462900c81110163a0a8fec8051d093b863008ee0a3f338ac71483ef1c4d46d61d091b4a013402422651c78d761abc2304a1b88121a5450d51c58dd6259a400c7ed10012ade3bc8ab6a35713b42b5805725b944961db83b1193543f63be92f2a1f70ec41d98da6a1eb18144b350e7985e161462248019dc61f8a3c0c8010f01434e2f18c4495472a8c66550d18bd2178c60f4f498ade15ac08f92268123100c04884a085eb046c31482f525a115662ac8f48a0f3)))) (q (q (ReplayFast.packedGroup 6 0x29d430488c1291646a4a4e80c713b2331420d8e1b00da1be4723949b052e346220dc61d014a01b437c84cb08ce23bc0fe805b0826106c52f85eb1d85106e46788d911fa221c25d841b2b8518d626584671206379c6c2838f0df23db462b85f300e618d42434f6d8df22304a4e806d1d8a52942f589089207132c23394850c5626ac7d993632336025c04f8f451eda36041c885f302c64d8c04b83cf135618ac0b584670f6a01cc37c8a5f119e236446a88fd110e5294ae18ddb06d2185498789031dca375427287150c02177c777916b08e53db66258be117ea18547b654859b02378c9a88cc4a8ff035c0738024a8f718248d4949d0ecb52849e38764a8ef577c70f53458b264d12a36c2f10f9624da344d41d0d121b3a995c57b265551ae3c48b62a87317cca1c54519f962c7aa0bc6fb19a2527a9f7c61f28a14e26a2d949e99a333444a9528fa45226fea66894a83032e045b981811732510ca3293f5137e4e245cf8af3168e119c7e8871b09960edc1c8941712ca025c45b923324de0f1c9478b629573119c38d8ab8a51f0cdc947530f8c2a4fba4dfcb99030251949fa930f079e26fc5ce546596e6510c28fd26b161506065b98b811732060428f8b9927ea4c3e7868b468a3f2e049878b7527ea2cf428f8b770e3a0f0459486f92712132ca4453e98df24fa2987d3f5261e4e2428f8b9ca61f4c3c37c8b34a8af1e9c89b530fa7ea4c3c59b8b4907661c7c520950d12522e84a0fc88926c6025c959530fa7ea147ca0f4f2b9e565292372c095016506065c08b730dca1ef498785f115b206044a988d524d62bec56d943980e6297a935c19b15e506063728b9916161ef4987926b166a0ed42f88ad912ae22dc40689bb0bfa17c456c895311aa2d1c52f806d052e06041d189eea4d73c345b946e58dca2e02519cb75261e54323b9c5eb08ce131c51946e597322dcc59a950f0dca2e749358afb161e2bf437c950310261dcc4f984c509c20e941d5871507ae2bfc56d85f300e64fa452f8b05119e4fc447e8bc7160d49ae9358b2916ee2cf437c950310261dcc4f984c509c20e941d5871507ae2d3457385f300e64fa452f8b6d119e4fc447e8bc716dd49ae0cd8af307562e7c3b9c9a90a3d1b96134877316d62cb45c18b030452147c5c2871d100e187c935451f8dca147a3b9c773287250cc3ef9388a8670f0438e8467099650caa29c61f04525146390926aa89f132c46254399602543c57d4f2b9e5620623b9c269289e50e45ce851f8c461edc2fd876b102628843b9851f27471fe43fb893f0d6a569ca2887a88ee7188c2fd876b2a06204c1d286a709c21f648f585a70eea0e0c98183f30aa6234a28fc36d0fb247ac9e3851f0ee64e8aa28c5532aa1513e5bb8b39161e2e849c486f9071e066c57b88c100da52948f3892b148150e61e494388dcb0f2431187b70bf61dac4b795031026288495d84e10cea492435a85a72b4e4bfc37284daa8732dcc5ce8b0b12de066c1d58af2a86b0e944b74bc78c2a119c2638bc69e6718a479943f582c64fe427383f4a867026ca0b5351899618749a849ad96761e245a1486595ca1e24577454d9c1a153206dc3a31192036c32a81808e470f3c926844d02d653c43918865135950c63ce87faa85f4ee4133468987521c1434487dca8571c144ef542788e6256a736ce6d2d3950865738b6d019e2d32a0fd50d173d1ac623186b108b54e265b98807173d4a462338ab8a5132e744068b72a39717c456c4e6786ba06ac7324207840e08ea20ed2f323164d8c0918655252248ea20dc7152b3d041e20d841d105503c69c4835d00c618440838e67251206ac0d38e611c5230742c090772396522c6fb84e701e2397a944c35d1cce041c30880630356069c0d08e61183a327c2c088c12a9a0f1ca1d869d00ee13446a6969b109218dc0c78d05121e025c6d6888912ed399e4049288820f18441ae8063100a06ac0d381a11cc2595c64f8c1d1cce507c714867d20ee041c3c4895f1bee20c43c591b71cbd507e2c086110d3a397c26884970c6e37dc487838122e640646d6540d89a212aa8bdc6f709a245ea8e5c67d020e472a9c4c35d1d712b569a18dac86bb0d74408835d0ffa2b549c4940d2ada4e2aa0ac9e706fe46b2a06d20106b91536479854c860b0a7c1825385882a389a8c8c1070f1246da34ed18b2322027c34e8ffb0ce20dbc04086551092512a96dc0ab118107ce33b81f2a2970a5c6354f19852e2f321aec1ab06b9236e1d08cd886bb0d742f28063034e452c9b180971e324b6c7d98c2114ea18342c08beb11b618da964c8fd14893c661ae914b00c63c64964938509921604306940ca70b18ac1e7946726c617943168d511cf2027c37d949f12a6119c264893b11aa121c1f4806d1ff54b260d38c2117ae309c2c0893aa2973c6436c914b118201b403181a1194616043068c73177f179426886f9177e18da8a5c06303423c6465185810c1a4b249c2484780da211a103c065040d3c6678c835d27120684a3283a1010e05ec0078ca69e334e24031862d2c7650ecb468ef70e26169440f914a860b0ee4182466584a21992103d5951ddd07360e687b70742336411883c9054a05ac98a81d503a61e744248eef1e32081aa09c235250d0e060538093231634142e185cf024627741c0499d810e0e9ca32899d02f6) (q (ReplayFast.packedGroup 6 0x3c5c94880a708ae024c68285cf2536578c98281170222197414b90591d9e555477686ed0a2a3f444b288b725960f6a28ad5e31c96347474e8337099e1b1428a4eed874a3bb2767d5e319da422c76788072a013b3e62b8e1f1a3a070c767508b8e2e52c4252505989ba02ca767cecf1d3a3f0c20a90b920b2054c845530597362d845c8880724ea1a0294dc0a72a6e2e6278bc8872aaa221c6f1872d1db21c7440e90529bb7466c3059537012e54fc6ed4d39899e34e26edcf17292e3b3c43a8dda9e2f25844468ed912ee378a48bc3db24de0edc6f348879e2e221c948949902722e649799363013e20b41e7862b28ce044432e925d1e8a025c48d87fd253651fc98283cf0c560cbc0b092cb22fa073ca0e891726dd4a6e7a2929b260b26ec4578889260952669468b98a92f3b649e08de2a72f1bf411d475f927e1d7a982ca4f1bc54a4678b8cc4a1eb1284251840308de0092795d637295e4aca78bc7652539392614b8be197c2386a3b2c3ab05261d947584c398e0643d24dbc4d518711d964db8d808c13182434e918b01b61d924dbc9b70df2543476c49b7936e11d409c8cc51f66292e0d28c52939b0e3c79549b788ea067c09c403587561824a54803493673f446f348f9aaf623864708bc685eb0bd4a9a489988ce1c8413c424b8452226444a88831162092c4d9881890c3027c3a8d47f02b51c8e1a589b68c3f1cb48ad43d587260cc413596b083cf466ca9b860b260904e6758818102721f7c0f389f507aa39fc30f8939129645cc3918ca50c36490c6d98743124239d433e8e2e8e4704e43ef81e713ea0f5473f81810c3e1bd42f894be8c3f0e641cf839d1bfa308c2e08d5287ab04e40f3861f07aa04e43ef81e713ea0604391875105323c5c1db8cc718aa37941c8871d22c24a44b088e488ea30edc3c983a70b8228bc04385c70bc205ec06a829900fa331c6468c6907261bd419e945c80fb021c91d88f9022e01f2391c1390fbe079c40d89f50e22486482743d58272079c1ea861f852a4864a86441b81c205f21eac13903ce060430f87df13ea0f5420d819b0ea1106e30f83b70f2617042f0829908360e4c37a924328ba21846ca441b876e379468d8e1d29aa45bc00f43d58fbe206c4fa87b10e22486414d83d50336059439143d58c3e066c3a88165076e1ec41a590eb07aa038c20d89cd24863652071d44d01c623bc0ad49cd9bca360c70e8bd910fd1d4662a8bf50726490a1f2c079011a057a184c61f078204243c4957b061225841b3942483cf39f409c818107ca079a13cc7b109ce502cabd41e783ce0a540f3943b0ea20cbc5f08c532596066c66282791c351d460f3943b18a60e448b04681876e583a13cc3c704f1079e3ef829b03ce1a049c191612596248466241e78ea2066c0f34861867a337a1f2c13903020a5c14c83e50ea22182454d19b2a6e182c04b952c90c34e0c4308c531bc6201c38e89cd1b0208a452588a8939b543c6a348a98df22732430ccc52a6e025c6f18807076e1c7494843e58fbe557c0cd861f030a1d449c18bf500460f9438e8229093221fcace81bc8ea31f7c340d49d29d60aee40e876483d345cc7e841e787ca543205cc71f0996119c37a85f10f5e059430e83bf1dca4fac46e88e506b608ac11688d122ee229c430889114be5154ab0818904ea00ac34087510172079c0f4882a827339f40c082bb02724e5c454549584e20cdca44c8af24dd521e19e896ca72f1bd476b48a991520a5476d8f0d1bcd4d5640f891a91530a54454529d8336314a947cc69066e3252454c299103e246c6629397115133262f8945c91530ed476b83930be251745f0819b18a6170470d4543a5fe1fea09cc2bb03021c4490c81391db627d440d8d85072617c449c8f8512ae22dc2a18de7052e34744548cc91242392caf1833728b922a668e8393076a066ca2e801f18ae0cbc19b8e1f1152392a2a1c3931272254c441894b0f5e0ecc1148905294a2a4c452806d00e60acc62b944d1c3d04e615d81810272150a76fc0b11fa5392672483371a3535e6265945491530a94ada413994ea48649cb8ed70be2580c4ab88b7198a0ed409c8d8113760a5c9654139903e49249cb92190e223b5c2f8960312ae22dc4a988d512aa252c7c38f85076a066c09c80230c3a35e423384cb28aa22a4987913507da13946b98edf09c504e64dd832f052e2f8470d813918a52f86b048d188a870aec90c87110a8606025ecc06d2899150e9cb881f0536150c0cd8cc5123718ac1e7929c8a873e1c7c285430e473d145ec929b0e46246a5ecc34d21d60f546f18ed71b02314c2f8960326aa513248dce1d1a764a6c4828d948e47378c1c6926f116245dc49c8d832c5639222a1cf871f0a4a341a590eb07aa0f4c20d8543191a04e45d945438e4604e448d8bf48273150c09c491ba6a22f8209cc2a52352038c1d1956502711c8e69d93511b29106e76b8d811bc617c456c8229251d0aee20d8ed9052a06047b694871bc60aec7a283910336331470d89ab26c61c8c76680970ffa185414c8a452596246c47242bb9bc60ac494d83910336331472389ab26c63b3404b8615148a237c472889f116e22445ec82baa90f06049469485833633127b6d43b18a5240e30e86358136291220dc1810c6a106c0cd8ed9110f29d4662441b9b0218d476c8c53079a) (ReplayFast.packedGroup 6 0x91c0e283b324de25b445788b122e60adc12241c587ba2d140e283611e8a506434e8dd4838b0e344b683db22de0712123cd81071a091c1d9926f056e22c2123cbf513a206941db8f45168a4a346f342459ae6400c7e88d84838b375480189b280473424026824705320a5c01188871b020cfc0268171052e49941c684750dee09143f289531106378c1598a9323b605940b381c5035a20f403a4245867e49941c682450566059465c85b916110ace11486f70f5e0aca443c02324ca0e344b683db1162091448b82b78dee08a41354245990a37540cf8886804749943d7838d2c2a008c4dc86f7048a066c5fa822905670adc159823f27850916b0a87af190a2ecc11485f5048a08fc15b49b9a4ca0e341ed88b10dee2744a4b826a910f16e45a24881867a45821b3d1611b09091e123829524ca01341238295071a34241b383db12da22c4459916d22ee24b44dc4367809a0cf48b6810a848f3424026824717c222041b38d80910332b40114247871a0d8c1b083d3076a31e444386f7048e2204441889712a60b1448680c713122eca03fc025014201fa48bcc791ae6067c48b4367809a181c684838d07b622c444a91e712da1bdc6e5836704d532b64e88c529373042cb19929d190a32e45d99587233e1bb43b08765137232b26e5c38d011205f406382c5281e34442dc94c31639342628a9124953725749a1444b9502112a525c69d1d890ade3d794b5056e4ae412349bf894248b42008ef4922f16e4599431d8a2a3b5a09ccff11fb9013618e8515009a38246fe8e1f29b25432026c31d0a2a27d409c804d122e0a5414b921919a6346c67c8d091a3a4e0c1ca9358922f0c7428a89f5103604e40268a9b05323a6c90c8f871f0a245c19f8d531cc636cc7408e7f24360e54a4f8229078226fa48bc515243227d45258d6b1d66398c9628dcb25ce245c1148d8384d622c2525c51513ea292c73f8d831bca4b1c95089169497145409c9219149627d41cc85f129761f1c4a58957116e245c6a98db31d023de47174a4b93ea4f5ca66404da5c2082418e851502724e0c0268e1d1c1237f470f83930be25364b59404d841204e49c194b725c20c7428a804d052a48646c18d6b1b0a354c1cc9358809b082414d92e1063a292c10481392706145440d911321d6444c10481392706145440d804d2bd643b2889c209222552ee1cc85f10f8e252c4ab9173116e245c6d98e81278257ba9ebc3990be21f1c4a5895722e622dc48b8db31d0253546524a4b841204e49c1851527ae0e3448b88b122ee52ec3f286f51d6a3a94b1d8a4aa977082409c93830a2a458476d54b7a5c20c7428a823d24321c4440d904ea6b317c4b5952e1863a557a950c8b122ee22bc8b98515293e4d0c76d5293a046410421a9012a437354ca5b8e629b83486ca694cb186de4d6250ec00d001204ea18ec51529b60c7414c8e9b0272486409e94be863b14546588a1d0ae64bcca5d82950c560f3ca0e929302722a6c9708cb129b64bcc1e7816b0f6e145418e87ed143e44944ff4a1d8a2a32c409c94bb052a2a6ca6d92f3143a04a46e092a123663bba6e0ccb125e6536c09c94bb0a2a0a5454d8a1d025204b49c194dd079e05ac3db8fcb270e287c18e8eef26ca299c22e8dc0943b0a5497983cf02d61edc92e8fcb143e030418e8a1ca9b732c4a6d92f2a9bb02bc9b154db8a2a4b8409c813d2c3953461d68388a97732c4315809305353fc6821820d1fe1083e7ff903f041e3fb2108cfd91ffe084481f4a9ba9a22a6a90dd4bb243640aaa5dc43d0886403a658c139027a32c428a94bb05324e0c40f912506ae43aca6686f51966067c73154d98dea3872814d02b205210ec80d54d3ad8e40a2a68cd1b0dea3422a67c03b08194e0e745938319f1533673f819f198d530ea4d8887033e58646a94887910e31e2a5fc81f224a578487554bb8a2a4864658881f224a413aa5bcdb31cfe08a491454ab80160024ade542f8016565a658c51519623a6c889d11302713a6e14c87109963145409c813d19612a6e54d942e9d170d041a18dfc9b833a6c6e08e8b1e1a395aa17cd1b19f233a46848cdf07660e4c19f8cc89963207c89295e1200d199649b866519614a1605d9284a60b53740595191a32223d4abd52af81564d8a796d665285d391e95785de94970edc40394ab034a4c14603838d1e5a51f228ace7d1c8e292c28a54ab834a2fd2525d43b14954ff60af82e102b916be3d393fd0b261aec2d75499823a5262a54c11323415266089866c9edb01540af4e479cfa52a4a4c81390a2a0a547a282650ffa20747b6839125e64d8c080809729560a647238de31a3246561389194a95b54d4425923a929320b42e285c3032606441bb80a32476252406254ab85324b2aa4cd4a9027214541329499103952a6a428f6d9eda14528c8c6172321528e39088f8a66f5b0404a86d1266d512e15580d92895526e6fe819f1919525e1148bf4a7070cfc6745305867e069460352918cba43d28f7c7a1065929962cf8160942b28540ba47a594ca1e9285cd001028a3f2278bd31712b921fe11481bd012e2314acd887e9d9f54e402b845a9213242474ec39b29b531a61cd86f900e629148f794a493e31dbc0084197878e065a3b2c4dd0b3e27c228ace7d1b0214543b28a4a910f070c63445158eca4e0c09c8605110e))) (q (ReplayFast.packedGroup 6 0x11a600e8271064f06a45fb41ef874a1f6a0a1c3a50c560f3c3db816b0eee56ec7c8922303de55e419386fd08de03cc2ac87e3028507be30281ee86d7113492686b50c560f3c3db816b129a1e54380927b0532196411992f329ba46d42b4855d24d2103c9c64207883a249c31583cf28ce4bcc09b8a0926c60e8c3c59651040e4a2a150d537069204648c5886084e30ecc30483cf0c5625147d9894913564a349b192f328ce497404b809f02020444a3f882d12361ff4150866d0532074c9b7946d065e4cd41b581a91876305c5e68fc104e20d6ca44436b8c0a100c1fd868903522f3487396608543009c04b81a9020f5a3c30783b317c626d46268c1704521c7c2688a4f27d6223c44688890b7a16fc234846b11c624a41b584c322ce1d2415082a30cee041a518c161069a0a6a4f0d1c30eee0a6451583cf056a0d544f04a2b8e123ecc97994dd250a4e324f0c08b0e12470c0b58664934b399c55a4949928a3ecc94c41ef8eee56ec27681ef23e1251631693550c5a251440f924d1cce1c545ce8b8109ae26924a2c94507420f3c3db816b0c5a207c892924d089a1ad4a0a916d056a497414c8355129206a460b8bcd067227824a4c35516c62c7c19b89e0928b18b440f924d089a25240318945083a28fa4a6d22308da49ea4a2ce6703522bd400b8ade92731374051923b0cba28c2355c12325290ad61e782b524da25143cf812d1ad20d1c14743278c561edc0b5922308de11b42768ab70fc60c9c8d58c7f01e6261a304c93927161824a1d88850c1250ec31686110d5606a440e82650d4e406483c8c3b188a258c26b890b0c6e15dc2bc88f518991aaea1d862d0352207457982651ccd182630494eb0d5622160d48c5a8d5753ac30886ab035230ec4a68be28d570ecc31686051dda1bb43554609a71618240d48a2b1cce018c5c28b3915ee2e5c1c7878b0df223045c7806d0af22212515c1a91d1e06ac57b46098c5a06a440e86a714563a3c47686091cce2e4cb2185a516c61e9c3c4914c945706ac579494d89ae126249cc62d13ea06a449c8917129a316a4dcc72d20a526ce61b8c0f186a1e2426884b4927306a40d5894d17422bdc2f3839311da1e2c00e8b97171e2e1426b860d0af250b449c494d8c5a206c39685758e42414a27ad3cb0365050e0a1877d0aea13d491d466b836619ac61b4949835206ac00e8af2922f46a4a26808100ee252247ad4ad01ce046c0ae488b8bd2434a443c7890cfa23d4296483d866e1a023d6cbe70cfa2f521f0d42d15b1081e3db816b0f66081c1c442b9872a0efc159407f811e262414980d506de520c03f424d8bea1ebc1ca8073049a527c4a58955114a20d415c43d3877e50fa1b3c5ff14e10c764b9944b0cb9093637d8073049a527a18dd2c321150b263f28763019e0b2215bc94b1112093a0f4d36524d104a67e994b114fd013697f865723bd008e0118e7c808b0fdc022924a8047008c026812903d245b46038d09056e14540d28b531c3e0a546ca83b30532022c70e839322c251f4676895d2a6e466c8bb80af2b0e0c163769318856f008c0f482951b2a0ecc026812922da301c14c8ce90a2a38741c98d0925e604049b18097034a2d4c9468ced232a37c2123c271115d07a60948515004638741c98d09009a34ec0f4829719d2091c4868c0707ba2d4c53a8e8b22c2387a123c94b22e629d47e88e1e83d3008c28a8e1d1a761bdc09483931a1236541d981e90e3e091c70f861b10fd091e02685151c3a1bdc80193631c22025c2f68a4f129a1f1a0f4cd950766145470e8c07121a252c12381e91c3d091e28a8e1d038b4d8c04b8fe0825304a40e2829917c107160948e49009a008c28a8e1d191a34ec0cd8c070dee0ed41c98d091b2a526c4c48b5301ca38442f687c7129a0242094c023009a04a469d916d004632340cd8c068253008c64683b51a12145470e8393009a1bdc4e8945d180e17b470885b929362d4a048c09b149d008e011831c808b11b4250958b07c1008e0268045053245b45f08045052a008c684804d01220edc1d98f4517ea379c94681a5168902461c6896d07b622bc44e8091034a04a2048c3db116245dc45785150122206c0e2919f2b0e1d84376824722c22e6a123c24722c23b12123c08b052a1cb4af590ed20e605cc85580d902a603a40ac923b2ab2063c1b683790f59024614c829525e653749b18101012e027c12395870dda4e3415b8b45163a2e24138809110922d8215bc101251a20b420182b6848f2bc4946824682530714979810129ba18ac1e787b705320a540b58bf51796310c2ff8305182a04a4091875f25221c04130825504ba50741c4831b06163f2a15bcd111baa09c471f424797ea2f2c1388c14848b0f3c31592f329ba519c08890f4808b008c684804d008a0a5c122833f253633b2122ca75071a0d9c37b8247038a262406382b707b60d841db95e3048a506452542b7915e22c48b991e7112a503c7e88d1c848f29d40d289d1048b0edcaf18921173507168b08c56808b008c0c28d09009a0a6c10481c506620cfc1e982470dee09140b883dd035a2d1443195f904521c7c397888b125609cc13b80450d4a4cca123cb331a8e4a34391919b2bd636146b9860b14561fa2122c3d3067e0cc41c682470566058c60a824515e1091e6d28b45048b4a346ed41c5871a) (q (ReplayFast.packedGroup 6 0x20b499b83ff09c602ca3f0c5770562050c04985d10b8617341e5952f02d6591c55a80eb233a14c429982cf07fe0b6c1c482350fc125d6487917312ea06a43d6c7ad17bd25d66ac88611aa10e1e15884a7028629d449083cb2a5e341408b80930b86183c05389170c5a0e1c4ba8be5127639940d48c3f1b971344a8a4be59aaa06a41f08bda92eb1c443d387751d0606a46278c5d136a413437c8c3c8eeb2f940d48d56870f20741d28eed0fb20e0c907876f0eea0e1c0178290894f2b9c704878b094e15dc4ba9686894f372c70484a729d62b9c665893b196929960758a649c132b9cb2c4df1943a5b0490880948ea747a491a845e8e4b1d4c392480997422ce48f088089bcb19f46084ddb873a48926e5cc7b15cf06740d081a31bb6372c5948ae716ea00743c580631bca2daa6f3c8711cc1372e0d1966d0f16379c6e5801d1be224ec7324dcb8aee372a6f8c1a31aa9379e6ed81a31d053796b46893a9bb7068c0d0966d29d62dca6eac71b13c935f610a8c2699330ec464c4a17942e35f2687cd0f1ae1372e4ba964681c70d240714da5842a3a1a6cacd4f0af235426b9ca2f189935a66bd85791ae9350617680031a2134ee29c82050d6611824bec97d200d3446152948328fe34260b79412907f141441f42e785ce4c4a676c23528fd29761698b92891b123452e4ce9960a15e45834cb98bce178c5c64cad878a07f46b44c8d9cce4cf263fc235014211bc03d806a987313749254c158cae196461c49d7850607f44eb47358dea297a378d69d1cda1cd43784c07a41e0a425fad3b92d2522f68e688bc93ff2db4a488b8e8f2b1e545bb483f8e3639ca3c7c53b0f4e0b4c2d2c62d0b4a590c8a642d3a8d62e7a0ebccc3107e27fa079c5c30b9a0f2c0b580f303ae14dc01f870d05a61e3a364c6c90d96197a5f0c70f2dda177a493c05705390d760a1835c901f249c0bd43e1901e135c1f0435d97c2068c1ae8b7297c32c2c1aec1ab034218b425a835d193d2e262f385e915e925265b5894916ed2e0663d8229037a3332417c82f04292d8e7338b7e96c347cc7fa4b5987da479256cc5e70bc632f2515d24507ad02e604d80b893cf329c0ce8c2493c3399c5b744d98afe179c26c894d0c6e5024692497b8b0a2532438c80b10e125362f3821509b250b23edc143190e068c6da44b5803a58ca138c95f0f1220c425a4143828609c46da46b9a75e496235ac6632bad1a269c78e0a8ccb2a04059446b8f1237ca103cf1d1ddd050e0a182711bfd050e138846b040e050a1b5c2f126de148cb4c429d92f64d947774207a5e64d8c04f882d079e18aca33947f02220a8492e952f0c5a0a741d0866d03a60a649b786b5040e51b499a81cd06d6598467d436bac8e0ffc55a429da6c60f3c04b82a1122e1edc0b580650d120e941c4829d056b35543078c251c6208a41cd84d10e3e058c1dc8ab680cb4d8c31583cf1dfe01948b58eee840f0e8440f86b4828711ac1388142839b18ac1e792e913ce3bba0a1cb7302860dac1d092f30c560f3c3db816b0c5a58fc35a881f1cce3ecc8e186050eea1ddc4ad8299288216942368207054a07343ce86b913c1081e0a1836b07421ad4733862d103e470c3bb808b053228ac332414382862dca0f7c0171669050e0a181ef1cce4d8c04f92f30c560f3c3db816b056a2b641d282072b764e5c7eb42b5828607bc7339363013e4bcc31583cf0f6e05ac56c83a50c0a081c152875f02461f6c9f042078c0a0e94a33816b026e3dbc8d88a0283df3ecc9b1809f079e18aca33820682870ad403188ed0c5a07bc0a1881f129907be31681ef26c6025cb2581a716a72f5c606871f09a2183c599c3b9149e2c26525888e95b3069c56c49e1acc2069c5e0436b8c5a0dac03146658c5a0f3c1d086b5103e399c8e1870902d60d54332436b93c2207c1b54a3f8d8a1d2a4a6c62b079e1edc0b5924d089a253451f41ef8ffa07bc8924ad9984e005c5eb4ab7a7d616f49e949e7a83a4c6a35ac3cf02d6493422695a70d6a08cc4f347e38b022dca235c2710fc611ac7424ab59cee15fc72c446b8c5a20748fe82a10e5a11ac3d38a8ba80a51e2235d1fd122e23d4235857721a2134430884aa900b20142df44b58bd2058c2738579096a29fe254854894e313342bf86369497242c47191710c6d28be2bc8c4490c3243c488917322ee19f49548e288fc709c43f18860936b1e2460b4969873a2f8a430c86116e525265948945878216fa430c0f1003a3092304c2290c112026306848d0c6d14f6233853c8fc709c43f1453daa9214f425d47e3834e2dca3edc5db29011e5633e8b588e03085459446098f122a2a246c5810af22e3a138c48d04e2365a246c271091a06a43048fb318111826304848d0d1318b49aa4677980a15fc600448d84e2123433b860904e206a430786890e0230247118e0b1c2e52749a185e5099225a470947018e024d0c4ae8c091c1645dc03e938e8e031a243078c0b1c1e3864712807d0992350424589050aee15e41978e1501ca0582344c9e92a6a302c9a58c0280fb149c3c98a2f01aa171c03e46778c120f7413881a91811182613881ab16a916fe308871d0df2531a246c8091c4511ae2c988f488d3028cae241438f6e18a40b581432b761234911427184e211a42358917064d156649f806727c111ae5a3835d1b99) (ReplayFast.packedGroup 6 0x4044438e2907ea350a138c60d028624841388dee84ef26d462d409981e65a2413b80992a6e54fc04b836518a230dc4e28bf286cb466c305857918b60d9428484b509922fba284c5790a890266079968904ee02621e5c98513890d965ed887717a509de02e80f304ee1d0c490836518a2308461b8bdf099254421b2c5790c1e5a242688637121e244448c917311fa22dc3d683cb06ca26ca1e5cc1b18520cc41d889ba84ef300c0a18c0b0e86248460293e717f903ce44580f283e71ee476840f381e6050c13b81f3035236d41e59363251a26ac04b85091a9e005c73845098352183c2848d95154e1dd2284c0170c1e3c1c719871f09a22cca1e5c0f304ee050c0f981a91b6a01741e585091a9e39cc738934312ba45dc77b96c48a1354fc0d480cf0a1212de7438e7b086b15e446543cb8352058c0a183cb1ce610d454d43cb82863cdc0d481630b7a12dc1e581428b7b3a1c71a8d590f5e1f941dc829f1425169674380171ab1142625a84b78f721dd225ac22911510a3649f828c894f15e48fd427781e6050c0f981a904ee4d8c94680971b6a38c414f82b48797058c9a1895d262e38c2138c2710cf909de307814304ee466ca9b953f0b9e025c6da83cb07821c843f4896112c6223448589771b2a141a1e5c60f1ce639ec26880cf0e3e15e4273863714962444498885111d21d249fb85090dda01b45ac42778c1e050c1cb816304ee0f2ca9a952f012e0ebc2538721037a08a46aa44a78c1e38d46ac84d1053e1c7c1148ab6879709dc39683cb04ee183c0b1899912ba25844b18851111a242c21a93f700da129c04b897709a2365425544a7a0b202cc26284a6886b353c98b8e2a8797183c1cb81631ce638d46ac8e7b019e0ee414f84d10e3e08a42bc84e70c6e243c488891311fa2294474892d0b7a3da4284874b0976137421a8e5c84ef0e5c0b18db91b36349c6d787b115960a7c268871b2ba625744b08851105224b49fb82410e9107ce07981f326c64bcc94689ab012e027c4168d7304ee2d4c5f54277804e041e0838bf683e703cc0a181f32a6e54fc08c80970c1e09dc2688c1f18522fac6108579095509de307827705ca25844b18965111a242c45b83cb234215dc28343cb876e0e341ed833d177a25dc5dd42778c1e31245f38bfb18a208a426883b30e3e15e4584827683e703cc04cc14301322f7460f8c4918222fc49a1838f2d960cc48c940998c1e02642688bd718522fac25582290e3615e40de89851841026630781432d960a6c10483cb05ca25844b18965111a24b448588b7071a0f6c1988be917aa1c7452784d1118a08a4139874b013249140f943cb82860e34b65860f17ce306c5fd84d106620f6c45788b51112242c5278637012e15e4a9a8c5085cb4d0c87240f380ba1d0c53a8d05014e248463f8101022e0444416865d0fc202cc14b84c501e606a41728df919ea39cc7358e2b053e0ccc1af42e58c1e0b941e5890f094f18dc9228e54879745cc47884a7079638b2253c3bd0e363dea172c05d1c0633fc71a8e5d1ab20a7c067839503860ccc41b924481e7183c02e80f30c6e0b9433b8d03183e31241c6888081e7243c0799173181a574c61442e58c6e49142bc8c2c81e7243c48c9173116e3f445e88c1b18160ec400f405d80ba17a42f185e501e6129c00e805d0bd2178c2f280f3094e0b9436c44a79cce2bac3c58b7c85cb0b943c580f300ba17a42f384a7171206ac61344a7856203cc1ae8a7505ca18b435042e581e6017400e85e30bd22bb40d590d081e701742f091a90bca17a461d82b101e6050c25340f380ba17848d485e9184a017431880f30bc246a416dc1a32cb103ce63f85e1235218b453a80931a0a045c088865d01e60b6c86840f38d4203ca16dc5e30bd217843168c4718923bb4376949080eb26945b9405d85b601747338ae716160b6c02e806305620d743168a750c1e134440e807507020b9431b96430d4e1e543f189e085cb399c26880630c1e243c488917311fa0b944f08b6b06ca2dda172c1a91fa22bda03ac62d103a0b6c0318e6700ea1e2c3c78b9280eb18b440e82db00c61694353879513c21f8c172405d85620b6c1ae862d096a029c682845714ea31fc23a826915ce12dc14b8849004e02143f085a928023f0c40e86d5210241bc88b914100ba011c04e8841107601d40d381a9267e2da23f0c08520b112de15882db06ba18b425a8a7508ae183c00e881d0b4a1a843ca84d1096e18dcb1f87e316dd1e560d481ab15be2bdc6e58af48b4b1e9c2d2879514865014a03878e8f2b06a40d5886515ed14de2c5857f16dd12de487891122e645dc1c38d7d094a069c3ca44a5842a39e21e5d38514dd0e1e9ca8d5885cb183c2688637122225d48bb8da510c2379c73c42db894e0ac40a18d050222045c04985c31242029c53a8917079654bc31682db18fe1974416947f20b202cc7e184c5103a0e1c07982e50fc206a46b942e58c5a168c307863720de42944878173096d03ce08b947f105a04442e785c30b9a0d9c20181570a6e12949b782e501e512de3d3860f0c5a168c8a68f771eea420488b8c4d096e4eda1c3c81d074a1a8477687d90b46124c0b082df26dd0b6e15884a70286024c2e885c30b9a029c6828917079654bc0b5862d070e15dc3f081a91ae603ac8ce85310a660b3c16d8389046a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xaec04c897f0a8a164c5eb84b517d5164e5f48bd5128a303a2a2c921181914f6214841b035214b604c897f0a5a2f8c5fb84b5182d14b64908c16885310a4742441b85760264260897f0636106c29681a91ced14b61de84fb17be30dc2df8bf288370c6c04c84c1083639ea260d5350146027c36884c089f7115c626441b86360bdc15d80990352106a260c11b090f164c0ae441b92fe05ac6288c5d0c5254bc08d859309da54d420d87b50c024a041b685df013e16bca7a87dc86370aec27d852d098217a433e89611066257430684871ada0c6c6984487828617a40b188d1262e3734264846700e61be424344c189f6130402e8d05020237fc14f835f06660a5c67d452d813225fc2608c2489f73a14260c09912fe0174214867d12be227c260854489b30e3c1b244c183521e246828101122a3022214c1a9063b02644bf8c5a86371c8443b84c90c1a14f215dc09900ba0f7415d8143063616f418e8ddd1da6390c193cc4d1af6058c27d431d8132017418d85bd064e0aec0a183dd08521e9c18e84c1268625748bb82151a9113063de862d0f1220543969478885302641ee805d0576050c18d8327063a183c72783990bce1ebc14f83b918b636240b182292c0222ac48889570f8e1f1437687610eca29c4750431d873237ac18e8da7073219f430685e712ba45dc8cf87c70ec21bb43b286f709b234a218ec60d0a76179c260895d12c645dc48587c70f8a1bb43b0876514e22fb218dc5ff233654dc8c581190e46173c04f831d28960c6c01286d108510c9e04c83270a5a3b442dec6290236164c276856d25a2106c92395788a5b026402e82bb064e37a40a183dd1dba3164726816307821ec414f867d12ba58046c343278a5a0c9a2a2c367028514b602e8099057618b439685450b7a18c440e852d0bc518c640e852d1cf516f62a2805d01320aec396862d0a7616f42f1c7a7103a2a2a2dece850a8b017404c82bb02860f74316881d0a8a14b40d48c4c8a5b1ed42ff816b0a59151644283670352305a193c05d01320aec31683270a8a1ed42ff816b1b62207429645458132017415d83270c5a37ac29d87a70e5a2074a0290ac864f0f74193452d8c5254bc08d859309da15b4968922306da1aec3c042bb8bfe024c6828c7f0576173c08b8111105a055432e8403007e0a5c84544f597e606a46d8441b89da0bd21b3c38d06c90aee0498d0518fe173408b811106cd079e00b8d4e81330aec316809903ce3ecc9aa42bb94ea079e04c89e907ba183c20d81e7057613d4b23969b1b5e21dc72f44f59d920aee04c841b028627a415d84f50a5a07cc2968099057613d42f1841b0286183c1ee857910ee4d0c4ae91770fca3ada296c2bb013227a4b4283dd1d72106c3ba814289eb106c4f48ddd0836050c27a85790d4d13d620d83dd1b990aee2f181e70132106c0a189e90c1e0f74a45954d1182035403b9241247620b43d3818f075e591c15d86770d423a14a0287e712ba3c6c98b42bb9b6218c46cd41e78132106c0a189e90c1e0f740f38dd70576592427a852d1ad221dc6b3452d9d7a08a42de88a91c8113d67658d771d565a1449d41e78132106c0a189e90c1e0f7436c81e71ad20aec2a241e78db2026420d814313d2183c1ee8229057613d4296878f0e42079c721478fad0a1e3a27ac2290bc615e427a878f10ee22a471e478f9d721dd65398edc8db3026420d814313d20f7415d8ddd0af23734353ca731bd10aee04c83dd00ba18b415d46a19ab221dc6a646779c6a21dc71446319b724f9c6d645bd871a0cc41b28ecb120a3aaa2a2c5e30a8a4d0c255895d099245dc3f28d6e8a8b362c5398d708a5b0cc4b068819140e3b5227ac5790bc60e3419883652c1a206475d93c51169092e114838d0662092c40c82c711621d848f393812141106e0498d05014e170c2e78117022219544ee841b0049130627a93cb17e50fd61d983b717f50e5e614867d181903ce1988c16813303cc04c8a7513560e5c1fa81a91cd63a9c30684c08a1308a41dc824c89834d8c04b8d4f18d236ba1fac397013229d494680f3186a2f745f883f518210e5e04c9363012e29d44d580f32d120e5c0d484c11d5a35446d8860f18d1130697993630202025c30682711cc90e5e04c8a7513564a340799689072e2fcc6098c3717be0fd61dc822926c6025c7e043978c1e4bcc0809363012e30ec138c5790992119c31b890f11fa23c4260935b0a590266079809904e206a41cb8e731cbe39aca9a8743012e27146d7439784e206a404c80f32d123b24753816300ba37e46a7807307ea15dc1cb8daf138a2b3404b95371c550e5e1cb8d0512420404715829f0cfa0d7c4ae832f10a228521fac60d099212ac31b8daf121e24848b9968a84e302640799689186a31241fa827118810fd6a9a8743012e27145f8436586621a02138c4c9145e1844255863717e2243c49091731bc902660799689013206a41388e850f6218441fa8365079754dca9f80971cc227146d8436580ba0d940b185090a8a35441e58d268a8b2b2c9fc884f22e62b447bd45099c5235346d684fb9e2e4d0a1fac05d06ca058c3a18e611aa201cc9fc84c908ce213c429885112022354488891d09f618da1b2c1430e8637ea138ce8506ca017413887b10af21834a068dad07ea349a1b2c05d04e21ec43068d051242) (ReplayFast.packedGroup 6 0x3174396923f268613744b08299186224b451f8bce8b2759ac122d659004e1c240458605052a09948e1862d103a09149da881d2a4a54ec4d5928d0c561cac90e87fa8b0b246445b890f22e615c4172887517d515c62b88c28872f246445b890f22e60e5c9e58571871a07dc60d431b8a8a0c6a288c511004d151614a81428a230ac414a81432cd62ed2285c45b1d12118a083c60d020d141e35884d38d9e118a264c94b12a6235455244b58e3e3222243c84323f5117e9ee8160885328740ad42c9a6ee0b2465d431d999a4eb465f40ad8e3a21fa048d63902be020605d813a804f02440138d5480a739bc1f78e58804f024402984b5004e017431680ad0f7a141c37d831d0102121c3898ef70a1502061eb84290102593a214d49f12a623544aa890b0df6117c269848b11ae184c03694c919410c760138091015a141c214949f12a6235437d84b510e2591c0728847263902b604880ad1d050206072931d010237d2056c5070992024402984b5004e5274a4588c1015a031c036831d07ad141e04880531cc9132602980911cca3a0c0138091096a5274460806d2c8e10a45df431d863a39ba214c60d0c26328a048c1a3012210a2243c0e510aa121c98e83ff00ee023210dc121234102460d184b50122009c2a284871976086c02e84b5012215142438713004e132428386fb00a614422a2c05d004e12d404884c90436141c37d8053022a047c32a94c90e2632ec288c05d0c5a2a7c285c711103e4572283c21b0a15121e0728486890351741b1922888bf134c2f283ef153216dc240421b834612d4a4588c1012201b4063949d0992014c01380ad19760c7465740ada91623044ec954d00ee023406a949d1fbe16642b88a7b0846116c22f80ad07c6086c7e7431d8bca134c1f78585063a244431b85b70b6a233218ec8d111d2371a0f1c7631d6d02460d1802709920c7425a809101ca4c7403681e3199513260138053034632d218ec4b5293a02460d18090858b452c6434091804e014c65a9687197e024426480270c1a4e72048c053004e2abc25a805d006a1324460806d191e183431b8919116e244c496891123ce0e3c37c874d26d609240fb86c3190e31ac0488c9684270cf4a0741f787625b520f3c6f71d75078e4e4949e81230d2c0fb4053858a35540f184b51d1e16e41629695004e183c4c480d5018e023c044860701223a0c0f382130b7a1d8c3f2895111d60c74319851107da5b9c24f846f08da009438680530d0e117426683d6863b12d42dc82c503ce1f944aa890b004e3a3c30782132d2a262406385bf05360cbc1a589971c61084e26284dd07ae4ca418e409183c615141628027096a183c74780890b72416405983d7098a0c74048932903cf079c6d74091ad2a39c46db85850121078e1628027096a183c149837106da262406a808f1d1e02242dc939320b202cc14b83d7098a0c740f193290a0e33d20f1c4c5272639c467e85af03861b14489887b125a1d2c38a829103c6275cb7182128a8b12d474785b9058a009c307898901aa023c044805d191631cc6508ca90fca255448585af01664e4c00b8c808a17009c66542c58346009c63d84b5004e16e474781a315b20a4c1c5898901aa031c0478089058a4e4c2c982150a8a254447585bd0ec646e42f185b50c5e142a2f1c32f004e12d42dc808f131203549c985450b7a3a3c56c821512aa242c2d784d10b7f12d4047898901aa4e4c0448e8f0b72181c013805d0c5a18dc2bb815f1ec211bc25195cf29de207cb6c45bd802e1f6a2d7c4c509ba28aa2c9c1a319950b1601381a320b202cc1eb84c5058a0a5c665821512aa242c2c98545802e320a162c05d058a08544aa890b0a8a164e3079244858b324465e8c6d0c1e49140e1833d1222246444a88b7234a0b122a2c50718cd14f61e183bf1b7114b605d80fc8a1344ac87b847f20d1141e362882e89f7044ca2544b5804e59ba0dfc59f037d10a60138c7a81230efc1e593750121106e9fc92cd1d390f2e30785068253070c094435fa8fa302a193c1c1195d0c7602e8df91c0225ec69a431b8636322c0ce8bfe8637068c0d48ba885770ffc29a93e5007d09369538eee81330a7c198835e804f0264126928d004e25fc60b81a91c610ad63de9354820f15fc4a64027813225fc260824d251a29d49b1809725e6050c04f882d004e0a7c15a809912fe1304126928d14ea4d8c04b92f3013e20b46da8027804e06a4083424d813213044bf82bb08360c6c18e84fb064e050c1e58e391c8a35146098ddd02c60f0412643279242390a18ec31b08360aec04c860d063a13ec19384292a6e462c08c809f0da205742bb859f25a6122c6aa432785760c6c19384fb1d0a38f46d684b51a9913ee0d4831d863614b418e43278636106c15d8921064e38f4214d3231a910c9e490831b013225fc60b431b88360aec04c84c112fe0c6c214814309f614241938ddc8a13058c6bf8eaf0a12378227dcbdf0cd62fca214c31b0132130473b809912fe0c6c0d484fa849b08a4126441b85760264260841b085214f42a2859307970f2c73d45939c7239146a289451b4515164908e2c8853106c15d80990c1a10a429e85450bd2164c2d795372316046404f86d102ba15dc2cf92d30c6e243c8b993431b6916be71e8d49128a369a2c9c9211c61151629e84290836)) (q (ReplayFast.packedGroup 6 0x2c0457d8af915fe17941c684d70df2070c19e823f09022c32031c087052a017403a80f300c616fc316824b012634140ec860b277a09c43f88b4d16ae54345a742718b7e181403182710b7e178c302806305a60f845b78b972a1e2cc21f0c8090af2122c51942d3965e1be44ff424b810e0a5402e829700ea16fc0798b0316022c3c57d8af915fe179437c838d076e135c19e81c328ba2c3411fc8c1006a3b7a0ecc297052a1a74682834f026e181408081d9047e2d345ab8b252a1e2d3a11fc099047e4b040e190bd1fa602c4460881a847f2c6c5908b1506ce2c4a043c07501e6018c2df8333010e08fc1258b03160e2c046748afd0c1a0e343ca424b81e6018c2df936325e63ecc3078605012e04041258271894e2dfa125c0f30b7e18147d9827107323ecc31694cb0ae508fe04380f300ea15d40cbd363255e027c0518ffa810f03cc2df833300ea018c11f85e3010e2c0c6748afd161e5aec43b408781e6018c2df8087032e092c5bf8b7d170618342bc860523f5092e0798631071a018c2df824b05a618cc24685b51d7d0b4e07985bf00c618c412585bf0bc6183c302848b0f9d092e5a08b43169215e430683e0832f03cc0438631071a16fc2f1835d00c62304a45954d25b601b403b80c7032e092c307860505a6121c31b848d0eea1262243c90f123245cc45b9343158249ba169c6131695021e079835d00c616fc293943b010e1e4c14c80c70fb61f8c2e18781012e2a848c092ab078e04da11fc0f30b7e0ccc03a963b0c6208fc5818afb15fa2c3c97d8804847f03ccb1d8631053616fc316869d05a6121c26487ad0f721364b65881b1d3608a437d8905282e3e1411f922884e3018c2df860f0bc609c45ca47e396de2e545c389f9290e2c6a3edcb7d17062dac973948716311f3e43b8ba08f732ce45948367164d1eb65c28b6b06ce2d6a264c5bf09922d2a3d5caf503522dd23cac3e1161a2304a1d806d26d62bea3c7cb41002e2cba253c5bf16fa129c5c1427184e22e3226cc4d91741122e8fd848b165d1e063c08435171e27145a04781969227145d0449989322cc2125cb3f16d62d6c1258b2c8eeb018c2df862d07d215e4246838d06ca2d72264c5bf09922cfa169c0f32c7618c434e80630b7e2304a45806d018e0b4c5a18b3104962d7a169c0f30d3a0d7403185bf0c5a0b4a318c5bf12922cf2309d50f16450b4e40e8353025e0b4c87845758b7e2c2a2b8ca751615026659c8b3116520264593407581e616fc03a454583522dca27ecae103522cf226ccb3716ca13645ba44c980c616fc59e8b49164626b445e949e890f018c2df8b4316de2cc45ca863113f22d7c11486fb07a90cce1ae814315fd091689c8633229107ae396923f1b7106765658db9077238d2079c027052a03cc0ce80f3004e07ac15885452d7907ae01381eb0992121c14c8245194e33ec946925d29ba1344718835103ca0ccc8654487890e03ca264c0f30c5a20743968487048a15d47424487835236d21d3c09b1b710e5e1a8816085cb20b47b042db8fda15ba15ac7ed1e9109160d480f283d71514647417b8b7a1f7208ccad51cd103ce12280f3023207ac16d861302ca009ca1d80870b820a548ff87930bc20e9c0bd82b5018e39941728e832bda252c47e863485cb135c6db8daf0f5e1bd4af684c9090d0b6e07981eb194d0ad66fb8c8b1c0237e43ed86f50c26059426b84670c6a2374468917709fa38320f5c11901e60914013943b052a068c0d9ccb5190e3c346654119984a0b6c079c02700fa3094013807d02324d8c04b928d052a15140d9860f01e60e345fb926f259222ba0d9c02700fa0a5431682b503d50466013829500fa0fd43078545048a06cc1cb91cb07c2252c4ab857722e622dc172801f0ae22f4408c91a0872f009c03e8c3a8367009c14a807d09a215140f5839703661dd42608c4c8eeb009c03e860f0bca18dc2a282b11ae6439ca9f811b25d6161614c8350872f18b440e85e5004e01f43078295072e18dc5178c5918b62fdc1d486012c350e5e013807d0c1e0a542a2890f072e45cc47e953705ca025c5228bfa89eb45bc0fb41b38c1e243c2c291732a7e06cc27a4245848a009c8b68c24848b09140d1802722da2ed2122c475004e45b40f587bd0c5a0a549aa82448ecb0d2468843e18be20f82391c80b12991c362ff90f48dd717fc94846d98bd626da353d3bb1e591a8630a8d388cef17b44cb466b8a7650122d7c0090b5d15fe009857e83ef0e340fb463180c62d8a317c003143d181626881808bd34e2caaf453d876a14f22f1d29f03010d76158835c81e304f407845bf827a399a2dec7b50f9d16e61d486ea82db05b454a445188a23c222dac7ff28e916be00689868b27234c3fa458da5e626ba2bfc01b13b9145e40987aa8a230e348dc431b89be145a122c1eb0f7a18b440d8027052a1cb45fb871f20a507ae0f581a91cca06740d485e9004e18b418d824519520a549aa84d10c1e009c14a8db70c5a3a1c40d872d268612ac91f896309ba242c72d92450afe39c42608e78848b0674122431b804e0ac42a2965883d7144461d8027063604f42c98f37184e068c5db829517f2183c268871f0b5e26ac946936325e6313c60c8097020207dc45788b5111223f444e8a4b04ea130c69c89150af207ac2c645af97f21c7c268862d1036) (q (ReplayFast.packedGroup 6 0x5c56d8aef08ae2b84503805d0352005c0d581ef03462b6c03a8aef01de2b8ca9f8ae5019a07da00bc075019a018c0f7805d0356068c00e80170666183457f401781e20334031916d004e01d40f7805d0356005c04384571b962cc2043c05d034606ac0f78075019a018c078916d004e2c1c11f8099160a021c1eb84cd2a290266066805d01e2009c1db87e529fa252a00bc0f1019a018c8b6807503de01740d5801701e60264225848681330334031860722da0224013861100ea07bc02e81ab16822e1c5978629013103ce01381ef00ba06ac06687e50ec6252c4a89173112e4d0c163401781e20334031916d03de01740d581a3047e005c57e40f1819a018c303916d01120f84013861100ea07bc02e81ab04962e5459b84570c522d2404ccaad012e2752013c075019a018c0f7805d0356068c0d4802715ee2c3c5cb83e1003a2624225953f17422d5c0638b8f16ce2b0433b4075819a07bc02e81ab03460264585405d80ba069c03a405d984a009c03a80f122da050c0a880f30bce033414984570716017473d917b1aa10176066802700ea03c48b6805d02a203cc2f3860501f6076469a40fb81e6009c03a80f122da02240a8814308ae024c2e78989018e068468280bb014e033424b907701f61a7461c859081f7033402e81ef01e6353c07d81070fc2394a0d0c0cd00ba1ef401384b71ab2041c61c8e5c82a303340f7806322da07ac0d08c73003a322c149838b0902009ca9380f30bce08544a5895112aa45cc44b890b048a328c26883cb0ae251f42c581510b7e0d841f4424581e608544aa890b019a179c2c083ca83d703340f7806322da2c0424080f3297a1c020a1c5870b4a009c06680630c26183c8b6814303de0d7407987bd0c5a206c12281eb1a4e131426e8571095636ac22585370e45091601380cd00c61cb431687bd10360a4c1b689890112050c1cc85e707821c847bd895d22ee1f1c37684a5098a0914b739319123e064a252c143019a0f0403187211ef625748bb87e512c6242c013872d0c5a1ef440d860f22da179c89c8637095622ec2c084a48b0f169406680630c26050c0f780f30132161c59e45a5819a018c8b680f30f7a009c2d28db88c2707bc7a945bf96da068465044ab9a9e21346d74481804e32ac0d08b7687d316fc1eb4341a8a62b82079c613184a0f843088027019a18b440d80f300c60a4c00e848116ea45b41c58e011aae134438d83411c6641dc14f8e7908ae36dc3968f8d10e50d06066806301e612044c480c722da355c00e8e0105260e2c5ba86110c5a54fc34e83e92d2a18dc255890f122236dc8b98895052e3dec67e8361068103be06680f301de0d72309c0271d0e009c1f08c5a8c1b115c5a84605819a160404c45e98cce4de22f2c7b51fe516feac795ff2af1164671381071a8512962528d5086830d04a6f431da2e60c7225bc027019a39cc25b8e0282530824094458796de4d0c225895d117e2db2043c08909ba021a2b8c0cd0b0d121e5988017168512062408b7483b347841e54027804e121c01380cd03b101d60668074804f03340318e8f004d021e61c846f010d0f8606683e0804f009c2df81ab034e06842b88c25194e45b431580931aaa005c6da4571804e06ac74144fd876a3262043d58f0b220fdc5488670804f033401381ef010e45b403141ef819a03ca013c0cd004e17942f481a30ae203340f742c7819a026403184fd16862624a9f80c7058e2cea2f4c0cd004e2dca2f2c0cd0c5a2dd412587ab104218ac979809300c60264303881f172a11349268efb0ac65542022c4dd008909de13b8c4c8bc7321c65d841b196915e696193dd02f915d63d887af1db91516747943b28f5149e1499632819b18b406685e8869f0554ad140cd819a0d3c53a881113cd03361a780cd102230940d3933c819b20441a780cd13cd136631a918f07a5135e1df8f2a8993139c5e383ef15522372066c62d0ffa246c2f440cba842033406544a78cd63a1224cc82d0321033606480cd183d12366a480731c7910d650e8fd4869f48047478c8d240250ec74787fd28f50b4e2dd84ba84e3119c98788cf2721063e384938c813303cc04c814316aa03be14a805c8133018c079848d013218ac0ec916d2006024c4c480c7086a1e3a04cc48d00c603cc0ec916d1312031c21a80ef16da2ca400b8099167903be24681d900c62624063843522da03cc0c78099171e372c597409981e614ec0ec8063091a262468281010126173c63f862d0f7a206c8b6808905621a747fd8c3901de026414b8055020e0d3c0eb8b16831f12340ec80631312031c21a829306da45b4306853b01e609c416984c509ba063c0808499165e1a7404c44998bce041c34b8dda83df03cc0f78b46891b14ec03180f3091a18ac0ec8e8f22da400c0498b7526c62cdc65c8ebf1692025c1e583b3121e2224527448d8a76018c07981d91d1e2dd45d08fd112c60d9c4858b650d3a32e475f83ca891702243324487834e06ac6124481834206ac65443e19d1e018a138c0631312031c8b680890c1a03cc138843501660b4e04b8a81165e2d044ea8b8e84e33a3c8b6808917422cdc5a4951b13a9092e5ba81a3161908fe57d81a31651076607980878a8a2bca031c0f30b7e4e94031407581e62dca031c5bf01e601d40438295052e01740318a751606) (ReplayFast.packedGroup 6 0x4302126c80d187617c4126945c848f1bdc40683b304520f541358c17116250a440c8bb5037b059415c4107803e041c7698c4d1c2e058c0cd8cbf28524fd47218ddd262e22c440381f6820f007c1c7824712f250a49fa828d0bf626c408381bd1c4637ac72782b303ee1ff43638d3f1d92106c75c42b39bd608a47508163115e4fec39692150e3e10547af41bd82c64fd4a1482b3100e185c1b393f5285225e46d3871d10ea08a40de895d012e479c99d8e9d022238f432e84df01650ace30b90fb071e365c6f98229100e1c7443a88730d02258417c9424820f0e3c62d8c09020e305a146c24727ea50a400f838f0aea03cc14681630566388c76e8deb1c9e3b241148331053e4fec25542b3803e091ca14828d01e60acc0d588171a7e0d9c71e8e4d29823902159c625285255747108df31c264e2433e8e0b12be28e441893ff1c090a361c78c5b1812316460b880306c9091e00f8247051a066c6478ccd076e201c14b8c6b067a5402146c01f048e058c1c79301051a323c6668c870c2e08a4403887510e654b44ae8965012e479c45b8e9d137632d454b84df288d0a3600f819b048f316c6048bb5048e2fdc40383b72a02093619e8f18848f201ca2941f398d60cf4164417f85662742079c8170d8d03369b183cf0f6e05ac126401f802e007c06682db01e63b4c6bd8c4d1da23b34311819b197e50a49fa92f326c637740808097101a3c340bf84df1d5903ce0798023802e008a079c2db071a033400f80f3285218949fa81f31dba39346f4891b26c60cc43fe809724de185438f88af11fa29143508eb714723a7a0f9d3f5285205ac0f987b7079e4bcc9b18111048e0eb4032824d851a0932123d2f326c6025c08093f50c4a50a440694dd02ff43ec51b8299048e369c0bf8dd6848f091cb06896d067a33ba123ce411a26091c0fb41f3901a50a487d88171c9e1b1c198896d1d9103ce00f80cd05b607cc243801f019a0b6c0f9844b0c46129407983e9073103ce26f819b01e6321a1f4c80d146e066c65d8aa3019e1f94288833d256907ce5f18c5b18b2188c40683e9176a50a49fa8c1717ee3c34b068c3b03e631121f4c62307d2316440684b709be120225bc3b518b228dc622896d067a0a645e644ab91262afa1e0ca7526a90c1621f83d685b7005c066801f181234f47108e231c36188c0cd8c8f12f250a49fa83cf1282365c7868e0b09be28e414c8a37039a33ac1a88ac91f9507ce26f8a3683d717e43dd40cd802e007c3ef8807102e0f040668c4d1d9a066c65f93f50d8e37740f98ebc819b005c00f83c10fbe205c40381eb060a3b5c243942927ea34fc36382db09c20332243c19b19950c1600b87df102e0c140118617071a201ca1493f51a7e0d9c6d392431c790c1600b87df102e521430b838d060a121c252c19b052a31ea243c19b190d0c164038f6b248625740cd917718f632d4ac384df14a2022c18241eb802e2f8c62c8c5303d64fd469f8bf709033c3461d41eb871a07ac1f4c29517ed07ae00b8bb518a6185c4038269248630ec0f583e907ad0f0600b801f0fbe205c6048e211c36066c64793f51a7e365c0a8cf0d1c150336a14838d019a311460b815118b103360b1861728520f0494b85e109020d9c6d38e3d1c824d0c06784e7019a2572240c6171d6e39346f488991d8d0f062bb85a105b617d41e08da71c7a38dc720872108ef033c26443c186620a7caec8dd71d26528c75342db9d6e39346f494a31d3d007e16d801f0782388c00b85150ed6167407f43c1802e007c28a85fb18120f04235c19b191d0f0670b87df12f250a414a89b1242a1e9c2358d970e5a381438e9402803f005c28a85fb003e0f042ce88b90ed63ae47698c5b08960e34a14829513621b1cb658e4f1bd63a843fe83310e3e0f6c9588bc68783005c28a85fb01fe3b2462d80cf0bde0f04225c19b19990f067698979052a26c490a872d1bd63a8438f857b082a133c264910f09be3ae207fc017075214544d483a90bf6204c8f587d90dfe54ec07f92ff07e5007e1e0801e87ef32fc0cd8c4c87d32fdca6a871d0136258441986a0803f201c1db947d12ca22dc00f83e18532426a1e0c017076e14542fd897928520a544d883e10782390c40384f528f90f0600b92150fbe1e9c28a88070782470c26f818f2a7646648cb803d240a0a641a883671f9633ba1f0c0170fbe1454a1487a70c4a17ec4d8829512f216749f988b90ffa48541e08ddd158e390a1e0c7df0e5a0edc1e083cb8e3651f420a8961224220cc3c48bc71c790f061b38e3685b70b6c69e4399833631ea1aec3f71e061f2c29742db802e145416d835d1b120d8600b851527ea204c48d435da852201c6bd83671a910cce6bd8d610e362384a3e42db98f6066c5f142c78df2327a125c7ef0f3e52e2122c0171d3108fe31382da842b42cc0c3908283df36f46c88d9d0cee37120f5c5a11e0107662958224835706ac40687ff1d0906ae76e88071d0506a69da872682a31d8c2f68150834f005c68c41a3802e36020d0c01719890546a2d87c48287005c70d4107866203ee403868081e73c3465a40f1802e378a077c0172b9503362f6876311d245dc706850f08ee1f2204cc6f70dea3532043c0171d8501d600b8e7c80c74f54b5a405d802e3b5a013ced9002f033402e81a9034606ac0f78075004e)))) (q (q (ReplayFast.packedGroup 6 0x11e20b81b7082e4fd4396841912f250a431280470bf2137c1ee8d3f1472539c3fe92150f4e1c6c6ee84e707aa36745f6878902c617bc89b84a92241011e42693f5008e50a46d34047882e4fd439684c108ce186c38d84cb077a10642f5813d030a201c7e8950f157225744b0809722ee20cca9a91cb0976011c037827902c6059c0d68845013901be20c897927ea34bc6ef86530bf62fcc4d8806f1b7d130638d84cb077a10649fa8625098236c42cb9535012e2ae43fe87ff0c9617ec74144c188ce186c2f588f904f236ac2708f6688334fd420c86ef1bae105c4bc942927ea18943638a3709821ff426f87a70e5a48546f58ddd1b4e0ef41e546ef88324fd46e14419a7ea189427087851bad105e4bc942927ea18944d5936325e6249c04f82e50832105c27087851362168423095391b5e17f40e6803b2926019220bd3f5082e370a20cd3f506c237a49fa8419082e0d844d594290c4a370c2708a391b9a11d437786f50bda139c30a84cb08ce3d945238db48833105c1b089ab12f24fd43128ddf1b7e138451c87850b4254e46e48dd31b620fb42658418882f26ac9fa8417082a3772351d3f5082a372220bc41726c64fd404f92f305ca26ac49384cf022225e4a1493f51b9a137c04780cd0cba3efc83386a32139105e1b093f51bd2105c23a92f327ea0d844d589272852189437a86ef20421c2c3b9d4dd146d1c2e20a8dd28ddf0f3c92b92ff1dde45ac78e870a882f4fd44d59363012e4bcc08084d506c2105c1f78db508331bd42f591cb12a62354a2a4417a656377a0dbd3f51bd501be1c893f509aa0fbc23385410be611d40b8816310aa025c9b1933b020206940c0953500ca218446788e70ee65154038806f0dda1bbc37988650f6251f438d861b12ba258445381b7106613a427584bb082e106441548659bda37842fd96ad09ce15ec5694861a2e623c47e8828d1bc1215623a8855034a060242acab927ea13541f784670a8221546f689ab25e6377c0808f1e90ab2ae49fa83611bd5214e2cb88f4909b4fd46e6464789be191a374c16b19b2177c13e86e91dfd211e1528d4128d1210e7b6820487c70f8c52c48418eca4df2282c1730a0a15d241dd1792b0d20de32b9574905f1bdc37a8d2a8b7f337427085be83cf343c37c81e690532f6c37b8c3c8f9f31f463a86f7196d1e6e9438a1d14051bae05e93b513b5183e7ff814b1f75009e013860e82871bb4375402780ea0cfc0a1813d0f9e06940cf826b0342267400e841d03461e6ca87802690430a5c07844f38a2a207a0e8c1d109e51eae297863703361eaa40ec0832d85205603a881184d6066c0d0480b9f3e40d4827847d07cd20261d09410802f005c3c8c39328b9140e28a89f510364e6c085400185fa1d3c49e87910002250c43c89c6805b140c01643ab8c4619443244257a1420eac12b88c0898f119c2f583ef098e2652402c61b13a9005e00b92649007005ca3b47eb802e57aa28ac0170a291fa600b928e8303005c0c047e7802e274a020c01700811f8e00b92188fb7005caf147cf802e49d23e4c0171e9d1f1600b92ca8f77005c64247b9802e2d123d6c0171d651eae00b8c548f37005c7584795802e38ea3c7c0171c5d1e0600b8e4a8eef005c7524775802e3b12391c01718951c8600b8e74835b005c0d641af802e06ba380c01717651bee00b8cb28cef005c64a466b802e3292333c01716e1199600b8a608c6f005c73f4633802e398a318c0171cad18b600b8dfc8c57005c5c84613802e2e6a308c01715e1183e00b8b988c1b005c6a34607802e31e2302c0171ad5179e00b8d528bc7005c58e45bf802e337a2d2c01719a5164600b8cf88b17005c68d4587802e308a2c0c01718ad15d600b8c428ae3005c68e4549802e2f2a29bc0171b6514be00b8cc68a23005c740450f802e3ad227ac0171db5137600b8d8489b35324072859d11de0572268d6532331133607587770a6513263fe912513e606aa25bcdff101a3882255cd1f101a33ea252c017030206940cc84cb193d112e2258c250903067c5da444b834a112a23bd32708c106e6311864f03721932235c80d18b1112e0cc8ca687d33a0c0cf81a5176d0f5620a84cf221d0b4e30a87eb12be2584418883305a615221ccc61d09b10e363cd8ee686cb16543108a3c867b027c49383cf0f6e05ac3af8123109213dc49c927d0bbe1a1ca0e86cf0dc21b2217cc9ab102d0b6e2e585c914aa19b2164c4d50df21c4487c42bd81660a5c7b042b9a7ea3bea159c3cd27a10a3630a84e70af610542a5426b802e314a126c467279a3b92123c5fd119107ce032807482ff0fbc87940cd8bf23d5a032c023003f007c083862300ca17eca81876b1026131426f84e10aee16742288361019a11ac0bf8ead1d2a4fa475e417f82fe27cc38a819b196a32bc65d85f308ed05fe0cd85e2819b313461d8c2f188a2ed437c935107de10542f5816517ee09c41e68f4706561fda032c107003e08f41d680650c460e3c123846b019a066c66585f5101a1bdc486817f196a137c14b8a3703e505fe4aa883512a6220c1c780732c5e05d415e8554819b058c1c793010336321c665880d02fd0196a1493f525e6019408880cc848f302462c824717ee4fd45da83b50dee188c1c7823d049a137c14b8a39146e2f34b1886d5185e1c4c95e81c30d8a) (q (ReplayFast.packedGroup 6 0x356c0d2944318550c1e7508245008e18940c983af078e39641838191013e028c2c69251012e3f4430d89652a5a22dc1ad83db065e0bec85c875116f1105e3278efd0c910bd6a9a82f50b8a02bc94b43cb848a50a471b43bd848a50a40d28b78867b009ca8043358dee0e741d8833928b90cce02383330c360cd472d8e510dea513a19ace8d008e3c3474f43339cba3a447868ea2860f201c750427192f218942fe89d901c248ec55641b78c361ec4a148e591c6e201c7e8895d12be259441888b703ee3814a83834d185e058c0db80cd11ea46747468e951d26119c2f59612836f058c71b861b0aee16742cb8e931d2a1e9c27385ef0f1229fc89b864522c5050e4bc942927ea1cb402381431d0a1c7c0ce817d0b2e485473b94050f4e500a0bed4291c6218940668e6511f239dca9a82f5012e171455c87fd0c95050e4bc93f50e5a011c38f84cf028605f42ce85971d923b4c90a83d5082a137c3228f5f1eb63ae489185eb0e7a09c20bec143008e1c7c4bc93f50e5a18940668eb91e1a3b742fd864902fa3b4c90a84152045050e023871f0766050c4bc942927ea1cb419980cd060e171417a87a7242a06da199c4cf0b2e1e9c90a81b709be40ba0dbc807036d0c1e0238807076625e4a1493f50e5a1894066864902fa1e9c90a81b787963ab4a878299066505f60579534828750a40a186c519f633bc69084cf100e3f44a48895f12ca1bb441888b703ee33ac0be95bb1a264ffc4298d1482fb34844038047102e05f469f8d0a82fb3f444b088330e3e0ecc5e38f0d1572261468b41439cb24fd434b9429008e341c1d98ea11c6e201c9a1833703ca25848b0888d155502fe267894680df10541ea84df0c8a06042c19114808f4fd405f8dd7008e4fd4037814309be122c20c414380de050c0be93f51bd6011c0c082c927ea3f444b0883312be20c430d871b1bba370c2678583082a1a8425d80970b763dfc99d4143a7ea06dc0a18db4836f011c9fa8b46828705f40a181b683df0a6436a414385924fd40f78ddd1b861ff440981431bd10b263128f6282874fd431286150bee4bcc08093630f6e05ac2c18415099e050c2a7854b0f0e139477785df00ce400c164414387264fd431285f726c6025c1e7946711e623dc8bb8833239612f46e684650b62137c53e81430f8d07be31285f729ba19320dbc0bf27ea375a0bec0bf27ea05f46eb9363013e05ac31293f52a7e0f3c04e85f727e24b54276858f11761ff426284e109be1d0453c846508e615ac32c91d91bd22fdc6e18dcd0a820fb4378417da7ea36d402380bf02fa4fd40c08a89168105f69fa817d0b1e375a0bed3f52a7e05f46d092d51176069460b417da7ea05f40db8dd91176105a0dbd3f5067205f4a9f96cb100e06940db8bf12a02510c69641b7a7ea22ec5fb417da5aa4d1c0d28bf0817f011c9fa8b47017e01bc9fa82c882db201c6f540bf80de02fc0be81b72a7e13e402393f5288623b40b681ab03de0ce419f8d8c83df5b2c0f78da92a0234920f7c1ef066a3664a808d2283df37b4a808d3282db23b42fe86250f6a3a3cafd85e51182278c0b641b7808e4fd46f08b4313f2201c0db8bf3288634bca808339067e368c0198d92836f4fd402381a5168505f605f81b7008e4fd45a3806f017e0cf427c804727ea06941de880d17ee05ac31293f5079e54fc04e9363013e3ccc979812514f2519c3db85fd11da1954097835302fa031c01d81ef14ce507436694dd0cb21a1c50c8306877b4fd49b1809f25e637a433d8bf6867b011c9fa84e1036e44f42fc85fd03020b260d28bf6836f4fd46ee41ad87de0b220a0c5fb0b4e4a5a05fc4e700de011c9fa8615017e1cb40d684750bd6119c0c0857d028206dc3d8871b100e3f444ae88a71ee219147c64141817e06b423384cb0bd64fd4396861509ce01bc0a087b10e363f447b3940a828306dc05fc61500de011c9fa92f3020202fca8181410e2a3bbc3c3833d030246dc47991771bd2472c6e6433da5e618941e7946726c614ec27c93f50bf2033419e8278828301bc05f950325e604049b180970c4a0f3ca3386150a7613e402393f5051a05041de85f9019a0cf619e8fbf131210665fb81a5168d0ef604b861503020ef47728dcc877b04043db861509f2237446f9177106206948db87871dde24fc03383bd17de472c5fc43bd8c4a05ac2fe91d5268d0506a819363012e011c9fa827902810a3614695310d4105066e281411b7509e62d380cc82833b9490691ca817f4bcc0809363012e011c9fa84c509c2137c0c0857d017e119c0a084151b8502fe02384df030215f427084c525e604049b180970f6e14ec27c93f50c4a05ac6dd86a3051a050447b8465106606943508bef0e2a17f405f89071ddd06b630a84e70a7601bc02393f50c4a06b427084df030237446dd857d0e363f44351919112be367c41883c7274e152a0d6c06f04f206b49194279a7ea0db41e38279077a37441498417834a2fea1dec71b232206946cf829317d109e61e3836d27ea1cb430a84e70a76011c0c08b4b019a0a4c38d88071fa226b42bb8ae112be058c2f7883114fe515a0d6c04727ea2d1c04f93f51bd601bc9fa871b232206946e693f51a7e369c5fb88172a9a270a0b3c3c7246618940c9953f27ea137c066833d0b4d02762fd881327461daa037d3f51b69) (ReplayFast.packedGroup 6 0x145436a816102ba1dac45c872d219e17342ea80c309de13b451b8fc3016202bc8668025023a01543d383510d822924add44c1a8c2102c8cb9182897b32d40cd8c3a8953171c9ab44a780ca3bda182d13b22ae0c1488444978bf2294498c85cf28c5124e2e3934c8917327c7348dad1cc22a7471444759d82539a226c4d50a1110660cd86c517990f2e38f8bf6877b1c7c6da43978d8a426a1b5ce51149a32746d580b919e10d8689a86f507cd08ce27384c6845f188c1bc822f04663c9c9e8435b89c20d662d084168667541c183c01d03010bee2fd8b1085a717ec56e41ef87464f64123936313164bca0e7c51500b906de28a9124820f1e2416940bf8046145403e8033017e1fac14a89f5103606dc00e810706b1050e30984dd0a220cd43c041078e36184c0d28510817f02fc3968106817f02fc083c515103627d482940bf852a0a5c68280930ace145440d89f500fa00cc8e980df0ece02fc81e84c509c60074142939b0b1615244a385a4817f115c2d4407d8066041c28a807d03de0bec150891702861c5439682951a0a045c0ab89f510360a5c8e9956f1986162c2a480bf0b49050e0f78033020e14544fa881b0286029c05787eb099e44e20a1c1ef020e145440d89f505f6245c15080332a6a050c006800901ce0c1c90a80b309c60ccc0e782950fd5073e1ac8515103627d40e782970e361e0427a857109ba14441d8833713a10d6638d85808667448c855907302e6105439141cf8fd60a6c85590732cee073c0b98493218e2f8c121915a8287041c0f78515103627d40198143022e044441683070166138c63f87eb20a50c1e28a80b10cba19b426787e32c45050e08381ef0a2a206c4fa82fb054254d40a1807d02b603ac2d142fb820e008a0f7ca75020e07ba0f9c4cf159d01f608381f300f90bd653a891a83e729d40f7c51526a901f6083851500fa1d0c892817f90361fac4dc407d8066041c28a89f5103605fc0f9807d07ba06de3f1871109c6133c89a417f820e145440d89f500660a840a1817f02c246740af80bb01ce045c7e1882d24761974b7492d7265a1ae20bfc1070a2a27d440d82a1028600cc271903d1f86057a0a1c34d00821e9c07786d522b1041e0838597006605f4023812512f24fd43968143242a1c7c0bf8807099e3f444ac916682ff165c2ce8ed31d9210541ea911b09be48dc0bf8eb8820f00cc0be8047024a050c38f8979024a4fd43969429020e48143599040820f04949fa872d207604940db8625082e4fd439690410daa25e490a80af0162088c10f9233032a07bc9ec816106ee404c083932d05d907be21990231fca09bc7d3412585ea4d8c04f89ab12f24fd4312891b024a09e40f785fd0c820194a3f8a3085eb4d8c04f92f302224fd4172942924ba0d844d583cf0f6e25e4312816b09be34fc06683dd0cba28dc99a815500ca0bd425093af060e24dc14d42f5a61a0bd41d081d306d60e2217ac29b25c64da20bec97928524fd4312817d05ea0f3c9b192f306c2497404f811105ca0bec2fc84df019a197451b933502aa0a6c18384a1093e00fc236957c860f4ebc2028abd04490bee0be82f506c23a0c04c87110066133ca6e902c85eb06dca14804727ea1c7c396828d8f4e09c6113905082fb011c9fa803305321b540be871f0e5a050c820417d82fa033426f82990daa50a44bc93f503fe17e4a738625146e011c01983cf26c64bcc99a809702022b247e58cf519ee1c7c146417d806605f413881efa5e64d8c04f93f505ca26ac53c94290c4a246c0f782790c821bc414c803b14360e5a13cd2f302224d8c1e787b702d609e42ac8eee84f305ac8b5875927c509c6a14804727ea00cc38f872d028606dc3d381ef22a6089ea0284a71cf506de2cb82f482fb167409293f5008e1c7ca14819d006605f474241258c4a1dca019c0331cb1027697988130ed611342ae8124806700cc122809d036e0d84a8184df030106de04e8245008e0ecc0199363012e18941e7946725e6089c0db82790bfa510c06d91bd05f649bc4578889060e04441388655239d0c1e5278b2a84f309140db91af0066089c02392f302024d8c04b8e9f076638dc61794951fc2341c14c8d60844f027412294292a7e060413c869d077a2ba204ec245006604f404e953f06661a742d394dd268d06de4068e9e824b4d8c1e787b727ea18940b585fb12de540c409876b2576137c77d85a700ce1b7c26d409d9c6e0ce401983cf048a4fd4312816b013a091402383b300664d8c04b8e9f101a0e4c38f926f115e22249598d6128860cca019ce5900663a844038125036e2de471b83391d2a1a041ac95e6836f0f2c1228e59008e3a8440383070222089c4bc8485185e0e440928e95107a341c38e93f50e5a06da092c30702362de412282270bf60c1c092835b066639621add54d0b550cce0d28c2e844f39647508807048a205c69f8332806709140238e5907664fd41e3953f24661a5c04b82271d2e18541ad8d652566223c44688e3116629147488d3f0ffa50a45bd8819034a0cfc61980331c0d0d6e72c8245044e510c1de8c32844f201c3988245078e48cc04b9429008e0ecc7e8861b157225944ea952d116e089c1ad926f0832122c1de8474891754fca1494430d3a3a3c0198d5d1ac6357c59584971a6d11d65f18ae911b60cfc60044198302))) (q (ReplayFast.packedGroup 6 0x1cc414c86d50b2e510c08c806514363ba406f863f0c72566490a86630cc2004c00a847309ee3c842ef436b89be022c69f80b3285e125a08cc0410b42005c14a8299034e06ac08c85972886286c38984a720a904662d087310daa165c77480df09be02bc31f86392dee566490a933b0cc619840098015023211cc27b86c51f02177a185c05309aa43da172cacf201e10c480f41a78082188c528829512360a642d085972886005c08581a703663a0c1608ca6836706cc23542c194d233ec6da80b91cc906ce0cd81b2837f1a9c204836d1e51069e36a81bf034e496c20441bf8daa1dec3fa8f1d0812069e06f83d682170cac9a483f28083005c14c82950a2a008c2e081a70b32207c89280410daa0b049aa927f037e042a160c7eb294d06fe661939b02b2096c0e993b1275e429c83891570a0a440a0d3c0230b820a540758814829f066c1354135a2b6455439f913881df02e431940eb8a2a449440f82a107821e9c3f5872d01de458a06cc97d19864ebc79780de802f0a6400b859f0b3a006602086d50a2a207c0a74017802e03ac01185f7003222e4a79406395a21c7c6dc4019802e0394075806300ca03a406c80230032054c0d381350bee0a6414a81bf05ca1cb438f830b0ffa193c27087fd0daa0b041b0c6c520810c2e00b80eb01ca008c00c815301d203640d3806300ca329c00b80eb01ca008c00c815301d203640d38063026a06fc14a829900ca0b9418594331d090c2e0328e6485cb17dc311876b1d063d8c51b864b06d613143fe86c51cca1bd441d89a101722eb20dfc01701ca03ac0318065052a36d20d3d23b2675062638f83d4826b005c07283e080c7005c00c815301d6008c2fb8299052a4fc431084ed287a15bc3fe86bb06a21cc48138799061a0c4c271872d102e16e42ee899e8033005c07580230bee03940748299052a057c080801900ca4b549f884ed07ca046c046811f0242131426f84e1015e1ff411881ff0daa433455d8fcb026a018c6318d0127da16fa031c0f50daa03ac37892130d6a1dac031413588ca5b849ef83ed04ce0ea468f8d0b0a822f32079d59318c9006600b80eb00460064164817c8033005c0758023052a0a64072815f0202006474188b90ed6018c07984e10c9e1ff47328e851b6a50cc653411989ba33ca079ce511b560e6464e406387521ed42fb80d901d203ac21786d521921bc47e18057011a0484337893502de1db40314019804617dc3de92b709be03cc3de92b7098a0064311864b0ffa36d4732871f27da4c1c4a74019803239a467f8cab14ee02e46dc401995a21ffc00c81191b1e36b479b894e82330f4c64f93070b69043629e81888033216c42f917712c60464af68a0517fd005e0b0815d021a17dc3008023224a207c1a481a70bfe180c2e385c300320a6414a94b3002e433404f80af264204d41fe81bf08c210b4405825d115a2e9428141bfa5ea4c2c9a241358a6a1ac49178462802f04342fb802306920cbc0d385ff0c06171c2e18019026a0a6414a808d002e0c2a0d3c10d0bee17fc3018601003204d403c80b104c6057441681be821b006409a8299052a1224086808b04be01e4058825304c605840ae882d2932069c28a81bf903e44943d583e709960d820d3cf630b9a17442e986230a660f441c482cf06a1043600c8135052a043416484e11ec605840ae92d50166174c172932104620fac188899f256d04361ff8019037e122409a8299052a008c532815d065e0d2424c84072d5e14cc27880170026433404f813a802f1454892881f29660b9441680b3034e114c3d583e72736480c37a810d002e421c335809b0a6d101e28a8023224a207c14a8a6506920a64a5983a10ee24ec420382e50166069c229939a880f004c00d82310276099c91d9257080d1266011801914ca0d240ae83a10a2a0ffc1fe81bf026a0a5447a84ed011a14cc0b7823127620b3c13384ef0aca189c1e84407802201aa1ffc4890032551c29885cd0baa0c2e00c8f630a2a008c892881f0a6a1d840df8135053229940ae875327620aa426280af219a12640d3939b0f561b0c1f392030f810aa628580b2826b0a54005800901060ffc40e80230bee138427a401985320a5426381350012020c26d816102ba139400c87b507521dac36a872d061600fc203853f0a1207fc1a88ee10f4e56ec90a82a90d822922284c31502420c6490a86c10a1114fe1d486ff156114262f4865e861759149c3825106a214c4185831124f113d694b95bc89cb137c2d7401982c2131c09a82990032591427240198532131c09a800909b605840ae80f30daa0f5c04184890032485450e8349062a0c64032839709ea407c7cc8fb9208a14fc0b98c2089eb41b4b30956b214513be1308b8a80334fc431084ed02421ff41a887310742138c13386ed00321592079d29729ba03ca272d387230e14c43aa962689c70e1472344db8a2a136a263c6010bee136a09ac4c7026a136e14c86d5103e01040a7d125208d04d60a785cd0c4614cc2988695081a137c0458f23026a193a0a7d471029e0a6451b864b0daa1ff405780b128e205742ea85d909da43347e1882d09c60e8426d44e382ba030c51b80b1015e17548668025023a16140b044dd99fe3184a198cda89b71cc40b0964509ba099cb2f851909b5137692a84db8de20f5a263c299052a) (q (ReplayFast.packedGroup 6 0x6400385c306b60f2414a8299002e0104a21810f00921384b1c82db2a7202cc01d91f50151012627084930c42539c78885c50b92053c0248350829f05840af80bb02f252ac07e41198996253a087c0410032001c14c8295136217ec270864f05f225e4312942906b6073414e846081b30e840208019000e1384327801705320a5431094e710963c44a3885c50b92172c2fd80d9023e19b4059942f126a043c0b081190712249492b8f3125fe116c2b487fa82330e843f7856b084205b413380432d55043e0a9810f0ad6108408c8377029e05b69dc81d509a5053e1d0826700860bca08cc3a105961fec133925b1159043e3f785690596118440492f481b3539c2e585c90b8a212c31083a10c9e05748e0856d08ea039c21187ef15190126090879f08e900660118041052a006447a80ea8033068403a80230b82053a003c29900320464a21807d0082005c14c829501b2001c267810f18c232046508bad193e17bc1f7871f009224a4495917311fa23445e3945519461bd43108e830bf61dac3258cab0ffa4d0a087c007052a005c020807d01b2510c087816d176e2ebc7868ba682db01f408c80070532070414a8299008201f4a218119002e03640038c870722043c38f86d502da06cc0be925b0812370437884c52692489c3a5811f1266057c45b832f24dd05f689f81df01be49b4880964d14360d44874416d8e5a12d440b81ab22a9043e0038295002e010403e80d90232510c14c83a90ed61cb425a86d5072e44fc06f910108125994038c69513bd001e00382952886066c5fb8007023201c426a810f052a0a6403e944300820e5c36a816d0ed61cb489680af0136420a0b6c46b0c3a18d436d9448821f1c7c38a8295021e04ae38d8dea821f01c414a804100fa0464a2182990ed60e5c08787fd1bd20f9c5fb410f852a0a6403e94430232005c02080d90daa1dac3118007045e0fcc3bd81bf29c61bc4992815f02ba0d4416e909b1bd220349cd4071852a005c020807d01b201c438f8dcc81ff1c6c38f8dd080e3001c14a8017008201f406c811928860a64038876b0e5a1b5482086c501e5037e220904080e301f4038880d01bd01c6038819b17dd01c6978807081bf066c61e4071899e03cc51f89291266216445b83d324de0404b2e4007852a005c020807d01b2399408c8295053204f400b9443008201f406c80070d8a133c0388daf07de0b0474185fb0ed61cb46dc871b13ca1ff44c1943721fe15ec6d84071a886046414a8017008201f406c84cf053204f4038800680931b143a38a3f0dda1bd40244071877e1b1438f861d08ce18d404d88fd27d624a40da8747147e02e437680498ffa3a0c2fd8ab2800f133c0b289c119e633d45e089eb19b61c7c30e84670c6a4fb41f785ef0136237447293eb11a222441b4822d0456120c36c8275049a01c4379804909d613a427380070256043a06cc4df01163c8c9a780b3285e5182020c0170aee0104a2185970b42037c2fd83a900fa036407f881305f609948f587610dda0f5c09c816d02fa066c73782331cc905f66228233187505b665d8233196904e66268e77033632fa06cc0410b4201f414c94432136069c09c80df075201042fd82990b421b542cb80170d8a03648e187d913be286c322826307c103660d3813901b20a5402085a100fa0f4406f87b505321b540b687090dfe095412e86d30fa60b9c16796171f9505b60d386c50272037c1d480410bf6168400b91eb0c8a05b40be93af09824cb4041946c82db069c09c80df075201042fd82990b421b5400b829505be0b3c0b683852b62099c797808b145a56020b6c04101be17ec1d491eb0c8a069c362813901b20a542d0807d07a21ed4a21801705324bb4059816d031e50bc260416d8daa286c22684bd1cc9036602085a100fa0f5c02085a100fa510c14c8397002e01042d080df075227ec09c8349054a049414c86d5052a0854172817d0c8a1cb406c816d07b21c7c87442e58082168403e83e4842b0a6467d80170082168406f83a913f604e41a482a5024a01f42fd87b505321b5414a817d09be02bc322872d23d61f6437f825d0da61f4c7e58fa3063e3cbc10a84b5252508561d38ad1042905f602082990b421b542cb829505ca3cbc7e5825b07a904e6020859728860a640328cfb0d8a0104a21859700ca037c2d0801705320a5436a8db51d0a04e438e953b276a1ca48204139875217ec8e187d913be39943229665061504969d795bf0981037e02085a1024a05f40928041288630940d383c1024a3a0c06f87fd07da04e437683fc8273010406f8645011602cc2d0801715920f0432082990daa165ca21829526824e34ac680a925de0dac253813887fb1b14267883a87db037c3fe81a7024a3a0c1e086c51cca0f9e26a86f510750f067a68125808216840d380df102e0494a218299078210640e043c1878201042d081a701be205c09283e58532510c84d43c18082510c2cb8065074216840d380df102e18ec32282990daa005c1e082e507c2096c9a495992ca61aecb2a892287c30b941eaca8301650f0602085a1034e037c40b81252886165c032863b0c8a0a6436a8017052a286c04580b306d60a3c9bd436b8b424ebc1d08fcb285e51848cb8eeb1245037e06f81a78082168408cc07d07ad037e14a8017008216841b581a70356) (ReplayFast.packedGroup 6 0x6440ca922106f208541e386a724aa17dc00581370b1e13b49f885bd0ac9000e006803d000618940b58007053201e41aa835713860f1c1d082a500764c5417984730d2a010c3db9503045e46b428c9652808700f403c816b000e0a640068355078e0d5c1d082a5262a11cc91980970c4a064c9988003138600ec179953f007e510c14a872d082e01bc3b4931f12b61f4c22a86410bf606ac9cd8d0b0086018c09a4043834a2f441fa8ab8801b00f40018625007e510c0038299052a01e4006825f010602ac957808b00be48cc0c8806f29660ddc3be93bb2d720bb422a80b91f960362006c079007a000c312803f2886001c14c80b30116019c037800d0c8217ec0d58043042a064c0c489370121010e0218f3117ea02469bf9006801b01bc312816b0c9a205c3da853f08e6177c04882550d22599489384110b2a2fd4006803b09ee4dfc3ae84590316267a048c3a90f6a18940b5821513be064c2ab895a80df18940b585f70a46144c3268817075205ea033c007288600fc04580a300f200f4001862502d60a6414a87b72a064bcc0c480c50b3617dc2c785230a261b5453c96790c9a177c9bf847300ce198437082030c1e3f2c037809101922f145e78bc11e1a2ef2062d2f303120f3c3db862502d603140668409288205042ca937f026e1d7c941812d0bbe190433a81c71f9612ac1779096825b11cc03386610dc2080c3078fcb05de0242066c7b70c4a05ac32d8659250611cc33c8efa818b0f3c4e184111e66496c103408b8c4a052420b8f39250a4bca03cc079013e02ca01ec003000e022c06680b3013e00f4383840107f2101410a8f330b4d00f604582990166027c2fc8007007a031413a8354818b001ca2180cd007a4bcc0c4950301160a649848003007e04b41168fcb018906262929284818b05049bf80c51f5d05061d082eb05e2148c96c412d807a4bcc1e785f90f6e022c14c8625019a02cc0518d3f2612000c01f9443000e0a547778ee3100210b40e3879d1f963efc7b7848f0c1e24dc9bf809105de166c03780c917922ef40c48bc280df339c67190dd0e6e01ba062cceb01922f32048d0910e66424a01ec2950e5a022c14c8625019a34fc001803f2886001c12988170752470c38482670a460dfc942803d0282098cb7b812d06aa024418b82ef211e42342569092807b510c00186251a7e094c00380cd102e470c291928501161c241d4826706fe0a64059809f261200fc14a859507f6270c98283550122093406c80b8800718940b58299052a000c12d825d04a2096434c803d270e19440ff8cd9252e193498293090166027c051923b14060f3c0c5872d252a103c9dc84471dc6205c3d386c112cd00fe00382990302022c2fc84df007e000c12e825104b24d049c684a3007a4e1c2ea85dd095208cc05980a32476282450183cf0316031417491c3102d07fe96a913d081d063e1aa91e306ad00fea21803f000e08c201fc0070302137c0ff938d04c209542fc808b093e12a42ed85cf24ce063c9a782010532094c40b9363079e028ca208389018248ec01f826500665bdc0f942658bf2166c2ca81671f7d07fe003818109be022c14c82950466033498480b3013e028c13283fb138607fc1aa945084cb001c0c084df01160a641198625019a02cc69f829504a6062c04f93090bf22c7c131826504eb270c201816684cb575451a426389be022c14c8625019a02cc69f825303164c240038295102e470c29185a7025a4984126425381164bcc0c988170e120852126c007053228d2119c00728c908c628f8b72845f0f24a18422d851e02ca115cf9902e63ee2100c0070302137c2fc808b28860a6414a865b0cae496c38393411f6e4e3425189bf0d321a2c34a83f9080a12a48e18200842b0db49b342018b4e205c936820121fa0d547e5844483d356dc0fa41df9cca07560d28c3a839b067c0e0c1a5176906fe7d88fb5087e3ee20dac1a508d505f61a1833b1c61043e86c90df08f6417a024c19f009103663d380d906aa494c04882ef212a069413b40d986860ce467740b98f4e089c097900481230d54175404983323072020d1290c5d00662c881a50a91005e65381991849001e04880170092043c0208019000e138432787fd28860a6414a817d0726036440b92b70f6e02e42e585e10bf201b40418253036a057c0ae832f059a031c1d783db28ba22c437a885102ea30ea0dac1a7036a116c34583aa836b4c2c02b9538834f118423180570756195c8fb417d802e043c0488019288605b62438c588123005c0488e82802f01241d0810f0032010400384e10926005c14a85fb0ed622e4a73872d02da28b412982630d6247120b6c8b909c202cc154942f08225ae4a1540918f7a012408780410032001c270864f0ffa510c14c829501b2205c95b85e10bf2024405c806d1cca053e37a8a87140902e627080b3055250bc1d586570d1611da048cbad17d62f044d080b91839012608780192886001c020801705320a54024814f06a202440b0414f852a0a6400b8041000e0064a21810f009213840a792b7075222e40b6815d2c7254e4516803b23ea13d20b6c8b90752138408e949909ea54e40058231277210443828266829f0a5414c80170082001c00c9443021e012427084930b8a170c2e4835b029e0f240b6815d063204740f487fa82db))))) (q (q (q (ReplayFast.packedGroup 6 0x50640b8e210fce189477b804714a2054209fc109215d04d63f393f51b2e1f9c31281351c1628e403e41359dee3c34710412d834a3bda08bc393073a179a088d2f3009e4d8a051c0690711010e31480a327310066814801900864072082cd4b1c7903de26f84a10a4a3eda075c0eb1a3d03c632d96f2818b234406240ef8bf61452075cd130ec633aa06fd5ed0fca3a9a06cc1f128dd03362808d870df23ada064c0c92aa63432064c6f70dea333a062cd0d28722f3a003c7b5000d02fe506866f007645fa05cc0b920921ce482740b98e661cf482940918812599451140018d520002045c63f0aad013633e871d23a1009e01381cf0006179c37b839d011614dc28a804d26c627d4288861b0159013604580270a6e1c7c00185e70a2a025c0488721009a18544fa83df0a21024604580270a6e000c2f38023039e145489288ed2a7e161c9b8878e809b4bcc051809f004e008c0268587074602ac407404d804e1c8430a80a3053a025c04585370006179c6348633036e027c04b808b004e14dc38f81cf0006179c37b8839121a3f8426284cf12a60ee4318892d0f1e1d1442486c324f9009e0e7880d012202e41d9802700de24340d2894b22e6013431593c1038a184a026c0230122022c075402784d6008c0e7801d0f16009c2f685f10eed009e0118917018a073c001880d01720ecc013804d066a3c343ca404d872614545f1860d122e007406287e30c0a0ce46644027839e20340118003011614540138be3003a10743f18711017d009e0268026818b0c1c308404d839e1bdc05c83b3101a0e4c28a85730e2a01343e3941f1295013628a857308d2008c20e808b0006073c2f692030aea1aac32e804d29ba1c32013c0270bc216b40e786f7017220341c980232316036c0568580804f073c37b8023054202e41d9880d0726009a05fc81b0fd6187a05cc08b01e10246048802311da06941354091839e01bc37b8023012223b44068393011618443dc85f50766009e013945c814f0ecc1148d831031024603e859911e9022e037851514ea27d405381cf08ae341405f80910a221c84045866701721e3c0628587010618cc63f87e1109102e60e793892ba641dc319895d0c5a45dc00e890d0b0d022ea9b811702221e3c9c4808b0c65024604985cf14ea02fc0e786f7073a08f428a89f5014e024405c858101921f1c4ab88b7019a54dc48b87db10060f6a066c51514ea27d40e780c5028503262f685f10eea143c0448c38818b0e0401140b994ea14544fa80b9076e0cf205ccd05039e1bdc1ce851514ea27d4053811702223f44a8a895d098a45dc05987c70cba195490140918a2a29d44fa81cf034a24344a591731fa229d405f8d050a2a27d405381cf0c26020c08b81110a1e022e32e9058810717d4039814e80df000c0d140678d9e1ac436a4043803210e481b40418ef645d201fcfd32c0e3f9a00cd029088610dc80f40078f6e06ac39840038006008c1d08515000e0a6414a80190a4e0604020803f0b2101060cf87bb0a5e3c3437d403f8cca18dc29b80ef0cd500660018023000e0a6414a816b007e4d8c1e7809f0146010400c80430bc5006601f9363013e000c01183a1255e028c407816b079e010414c82950032010e95794dd0a2a13cc892924d24b608b4939939a807f000c28a89f5052a05fa001c003007e510c14a804280a3201c62d404380861c7c023404380861c7c5d3819f17d5010e0cc81a50e3e3202001c003007e510c14c82950086014492d927300de13840339363089501be14c804300a20a5492d9273000600fca21800700de02c426f94dd009207d40f48f0b201e3e6423f903f04aa0974adc818f1f9501bea2180790532010c028829524b649cc001806f14f207ca037c079000e0a640f484cf2055014602880430006510c003829900de01e40418a792525020e0f4904080df01440218003007e510c270844b25e63bbc216845c80a3010c3118003007e510c003829900a21b54a2084e106f20dec1e483cf031e07d40be90db01064382028c68700060a6436a84e1271a404c14c86d500a2138481740518086188c14c86d51ec610bc01f9443000e0a54025936325e63bbc02882d900dd019e22e84630d6e16549934043800600fc02185cf0c4218940489443000e0124025808a809301240338bae8123137c0f5408ba8860a540458091039a2eb2048c19f033230845f5810527d9022e0d2801680cf069464f404b894a132c5d7819f1839010e02182950e5a000c8094043852a1cb401f9443000e0a6403384c50106022c03c8417047a0d5c1aa82b1054a010c187831106260f1c7f78fc920a207d409f8fbd00960b74820820d1fb5012e22790230096231c110886903963f6a021c2b11e2a3c4c11e82cb25da3f6c7ce80430395022e217843f0daa4102041c03f2172020c217843d086240ecb7b9022810700fc85c84c50006510c0038299052a01e47b1806f1e5e0154918845c80df42e411e8fef2002052c7de80bb01ee03e404181d31f3a3f6c23d83f080cf0a54396902f052a1cb4001803f2886001c14c80af09c2019c037807980660f5a037c6d501be4a4c213903a80cf06440fa83d71f92051c81d939f06c1010e4368824807b17144614003800600fca21844a801b205c5284003800e05ac3128003016202bc26f84e12466) (ReplayFast.packedGroup 6 0x496c55e430fa5e6008c08880031f7e059c38880992095017e01181b714c6050c40b954d11824b6c02f807726761df4185c2270f4e1cb4031905083632f8c37c88288133000c04c8e8280530e3c1d983db1162479c457888904522a4c49781b100da00a49b080b2860f0d5c36a8ffc857732ec0cc819f183d0a8e0e6820083cb167c15d40298dee0ec44dd88b3125a1a941c788b122ee1f0c8f387910b6616c445787af139a029c1148a9303ca00a445286830546072443388230e321b7217dc29504ea446214ec92712d60a7217cc00316690636147818c85eb1d64aa842f3983e053c60e42efa08a0a5480b42dfa0260a5482042a1a04a08f4818426b9e3a4762131c2b30e4a27ca029c0531cc9096e17180fc849f1c6c67f4221883e33ba0e7c4e10b4228420dbc0230bfa189405880af15590686011862506b201f208bc6d500f2045a0c2c221049d045e147912c81c75b0405940d38c4651c2043cba7177218245d5407f8ece4d7c069889a80eb17e426f898900fe056495b406f8daa0a3c0bf82a9221501761d287b50bf2137c152834904b61d9413193bf0ece127c25087cb0951009e26284e105dd008e011805d004e038c1508814804f01d416f80270302067c0d0405d80ba01bc013866a80df01740e782df036e008c001806f004e1bec30386770fd2527c19c829712a606043dd88831d3a505c5ec870080df000c02e81cf010e17b416f81b7039e145401387cf0f921e4202ec003004606dc04382df00de017403a8515022e4d443d64117871e14543f185ed03360bcc0cf806d03025134135405d904201d400182df0a2a021c0db805d030a13e428a87c5022d0ade15b87c685e733443e342df80ea0b7c013881085df01e43a642df803a008a043c08700461e2c013881485bb0a3c41d42db873e25a2100c2011cdd0276a8185fb1026188c3258a5109c2051c04e82db194e2ed416f82ef079a069411982f103010b6e31181471026294400185fb0c960b746aa8c251cca0b6c2f980730df2195c32c819914be094c0c088d91bfe167442b93f91cdd0b763118147102629442fd82dd0c950bc62cb801e85df36d416e8c8685bf188ca8184e1013a204c528800305be329c6aa82e5a6a2399216fc6232a06138404e881314a2000c26285fb0c960b7463d8cb50be6119c03986f91211027640982f501390b76001819f033606045f18c3b0b2e007c9a883a513522fda0a3c00310262b5c542814685b7000c6aa8165030a204c31185fb184a192ca818a51098a138473281990be6119c9a880730df218740c08db50b3a165c4f98e6f0a2e014c09c930309ce3d4451342d980f23452169c7110e2603240759142859f0c7445742cba13205cc83242c19ab21c6c0bf911a855301e484d411b8b8e046a14dd393134d0a6686a90b70606459203cc6c500f10a562208078851f133c03c4279887601e213ac43300f108f621880788417110c03c4129847a04a20c1c16903050006105800084cf165c23a4265872a4eaa092c3a50249098e1a4884082e30edca8040cb82e2032a077c0ef243d07ce22a81f284c317c439a425f8746203a020d50b0081097609e937e84b70d2442342598c02133212ac13d257d0676b65819c84a703bc972425181de259a126c2d30a29011e0238026848b189c1c64233a86a1452118c0ef2d5908be004898e83af08240eb422d8d16533a10ac4c30b6e12fa08bc1170f9246fc10a4221a95e0f4a10ad1cb036e1f8c5078776841b4b74276925e840f000c14d42038bf2191a100c58900f100868f580210fa907fe270803d03764b3c07084111d9d07d600c817b0b2a163c20441f38302167491b41f18ef2177a0c1c3a305c6060a02cc6bf00b218848fb41eb8cd21b848ea40cf99ea2f040678ce083d348547e1815f2b81074e0b08f390301072e03c856b23b21bc20e3c0790d9a109437841c58bb217542af8561065905360a6903a837f1cb40318227228d019e03381ac8153006c00a80a8835b370423180788347329c4038ccc832301e436a8dc0831f135403c418b88fa435a0c4c079037e468c7824071a4aa01c4206417f882a01e200cc461003201e20bec10f20b611e482e417b88ba07cc03c41518de201e20a7c3ef00f1029e37b80a68297139c23386150a99052668495fc828f204ca508f730d1e27dc1e485fb0c461c3c1c1948d0b261fd42a9959481274d8c04f8625012626ac2fe897f07ba09e20a0c7fd14a104c690a8013002a272a08dc5cf0c9500ce0a08033023648d418a8055042e4ce469d81468187188401e8ff6806714a40a09235062a0154ad486bf0d7a00640198131018615ac3108244828f00641eb41418a5648d42308141006648d4230814107ad050e9fa8026828348d400c413581fa0572096ce211c2617b43f38ef7025a2a8c09a8b550282382c37a91cb12a623540a38143033630220a1c5fd0f26050a0a3c4c509c24e4470241439a7a17f47058e13256e168470289fd035905063f3813516aa3bdc0968aa302ca388470985ed0bf2137ca73806501120a4c4c48793256e28940b4808f06ea34f42d084e70c32125c37b945f0c76119417f41359dee04b40cf8aa2825b12dc77b8e211c2617b43f3813516aa04b42fe81431c1645b469e83351be6059c0a041438fce3bdc7108f0d008d04b65aa812d1811)) (q (ReplayFast.packedGroup 6 0x5ae36a845f21363f2c4218383042205340b386f91cca066c65a416798f6066c6aa414d9876050e37c8be2825f1b5c2b185690395048e7e5909a80fb081c01185970c424b5420b81bb007a124c3db83cd02be074c03e811502f21b54a20868b0166116c14585692471024e0c080230666212c10380230b2e1884007800302be074c8ce811f01ce51fc9c982350126131427080b10daa269c2ea811b08e23fdc3fe80c3052226441e6918501de449c1748fcb021e04665e28be300520446a878bd0821f0aa407c8c6119fe093c4f240f9833603cc62f950f18dd030e14482b51e921e8c3934093840e008c2cb81d302be047ca3f823502de212c0739393233a18840078003082e193c01e80c30f6e0f34a8187fd05220b9c17187110fda15ac049930b213613fcb6e8cbb0132027e0cd81b081273f2c5e68cd51a16020c68f407d82be074c0d680bb1f05017e7e1817a808f28ec41b87a90a85010e1108d14805330745e086f90265003e01181430086017c979802900fa4d8c04f80972a064abc00780470006024c07c810f034a2e72087c3b3101a3f8207cc1a51669024ea818111076603e40498b3517c6361c12f8ffb1a7a296c6ba40f98ffa298c2354093a6c6025ca81811101263fec53c9363012e540c1e781110c4a024c9a3825f239e169c48f83108127063462c40298046017c9b180970086540c023800f0286081c31280030592024c08780f90bf229440b387fd023206945f18c1718b20ce40144119973a2bcc59a83b31fc103e60118143040e003c02f8093021e06040ea80230286081c007805f0086024c08781812a0606d407c410fa6c6027c4d591bb0b42007c073949281f3000c00780932d1e010c011805f2a0603e438a81a50232316207cc02300be024c0219503001e011c0018711034a06c438f90488127010c011805f05924d8c04f9503255e4bcc088800f0286081c00185fd14c64d1c12f8093239e44f43fe8577123e1c4c063829d1f7e05ec0b3822303021c4406580f9067e1fc4096904a81f3043c0c5817c81973ab47538eb71196382a02fc043008e003c0a180230c4a1cb402f80f9029a105c06583b30006132c091812f07165a3c1498d6c825f3f444b288b7100e000c1ed81a5067e2f8c69e801d1ad9048e147861b100e0e3c40280ad095e1cfc811844f2081032e01186250086053400780f9100e017c0a1872d0196011c1d982070006060452888171d1e5a3c7e8861b051e25844b28f11111a22dc1ed8b3512ee02b404b86ed0e7e06548c0812313be0de452e87a7025e1dbc9d086c922a5053602f81430e5a010c81740f980be050c39680f90006008c0d588171a7e1c440f3915a81f3000c6c4802301962e7c00780f9078e2a3c0a640f9801e0e3c01180430c4a17ec32687fd01962e7c0238e4f067249bc459892d148203e40a6c1a518b503e67478eb88197010c0d0405f8e3e011a021c0470e3e008c31280af23020f1c26f84e100fa065499d814329ba1cb40db800f00be010c0c081a500a2032c82990230c86191440b814d20763ef413a90c92025032e0c096f72752484c0a6865720763ef4a6782de81170b84118405f830206943d3827720a1003e01186250286003c05794dd0e5a018c8c083c7051a008c312800f015e46041e383af06fa137c270807d0302065499d94dd0286018c39684c500be3094023816b0006032c04587fd0c8a03e437681932b76080481d419386a604bc800408b8bf647ac3ec93f10c960e0c9e389f1011503e63a48929125645cc44491e7070e08a41cd8e9d04e639a41808e288197000c0f7400f801e017c6128143004618943968063082e06e41648f110b4207d440b80cb051a03e4091c625078e48cc0c981231271032e0118625001e105c0a1872d00c607d432088170372168478882c900be3094001828d078e48cc0c9809f01f20ae41d280ca85731ed4312816b13be256c2ea84730dd24ed207cc023078e48cc3da87d1261a3364065c0f901963ef20fac0230c4a000c69f864d0bf606ac388809922b507be9ae8e830356026409b41b98286003c3968063051e40ba0a5cd551cca01cc265906a801f008c00782c92a063a0c9798101079e017c61281630c4a06e404c81ef0ffa399432787f7201239bc2bb8787029639da0f7c05f184a011c001958712a6220c6aa8e9d1cc906e601182c900be309474185f50f5e000c9b18097079e1edc0b180470c4a17e452883651472059c7b787fd08ca3554486894b03724c3c73b41b9a6e238aa007c0232a063a0c001805f184a4d749b1809f079e011c03e800f1e6606e43fe81ef0e3e04da0cbc659080211ca007c02314f218941e78197158a006403e95031d06000c02f8c2526ba4d8c04f92f30f6e05ac0fa800f0cb619644c084730cf20ae20fac0230c4a0f3c03e92f300be30940018a5108061ff42d3855d0ff61c5409b81ef8dee355209bc5f5051e49da007c02314f200640079363013e540c97983cf02221edc0a182070c4a05ac0018711013206040fa84090c1e04dc2fb8513068e1ecc1d681f0801f00ec0074197804629e4a818e83255e0f3c02f8c250c4a05ec3618a01157a128432c809905721ff416e405f804618940a185fd036e4d1c02f81ef079e3ecc97992af032e024c3898ef7239e247c187913d0ab60c462ae817b0ff6) (q (ReplayFast.packedGroup 6 0x2640f387f105320cc41b38a2520c63ada046c48525b6016a02ac001030200bc14b8023001e000c0af81d3017604ec00980550c9e0af43fe96c102ee1cc40b4833301ca284431183d1011a29ac3758256811b008c5088ac30c46000c38880eb020a02640f387f106620d9c34d900080ab048c0118181005e057c000800f03a602ec09d8055052e000c09b81a9233a5a5c04680eb23da027a0d4c0232c72007c9f98623158600e209bc12301620604017802303a6000414b8003066603944608ad70e2206ac09780ea8247008c0c0802f00020a5c00187fd02461dac06680030e22008c05884c503a603ac8ce94c91de2007c74183bd026e253c60e4123830200bc0008122825f1cb40ce80b1001e000c0f380990f9e1fc43d892c702ca0414198836703ee0a7c34d8a17115e2294120906082470a5c011872d001e0f443fe87310c8618f4058815f03a602ec09d80550026000c3d38817118200e4032919d2d2e0e9404687dd01d6147405e80f903e212d409190011f160bf479f408d8706506c0e38693044900e63d3806304e100060c0802f052e008c00780030c42165c0af81d3023e06a40da80010bf61daca73943707a213840e48039268a1b5ca67812e8073045408f8827025e15ac07585d90706449ca0d9205044a00e4b12825b011a08e40e841c9a3e64ea490982250cae0e0c01c94ed04620782000c181005e0a5c0d480230b2e057c08f81d300061c4400093f10c9e1384075842d244e0fcc0d5904e8003060401782970352000c3888f0f0046165c0af81d3036a047c31088170f6e00042fb919d1ec61b4407484ed0bbe0eb45b080690496295c1069213036f089432b81e080030604017881700061c4414b81a90046165c0af811f03a606dc000882701d64ea40ddd03920220a5481f4001800600bc3888181052e06a482680230b2e057c0e981b50c4214ec27094e7007a17845b0856b037206b410f87111ffe3fb47ec82fd0002352460b8da71c9a123498841b9a772112411241b783a64a8c2b480eb09c23d0c22d86cb00760eaa075c82701d506d608a811f0046165c31080030bfa06ec072848501c227649ec943709c202bc388840b011a0db440b857f0baa0ad43fd856901d506a6011859702be045408f80030352121406641a98046165c0af8101001e000c0c181a1831606560ca8dad030a35320cac6f90732349a0c5c2c718e5060e07c8cb50df2059c0a6412399261be4638411197d20e6460740f983360532079c00f0006027a051c0a30bbd03ae810903904ea4042049c0d5239d01f607980f9022100be03e80230302003c00180930b4216740be86d501d605ec322863f005e002450e815b01c2039c01c82a9008606c410281228087008c00f80030e22129c3898099229d00be04980230302168436a800f00fa16740be80eb02f618fc32286390162081c001818b0086065414091b3005e1fe42648657030607748e7897d21350656001818100fa008c04985a10b3a03ac36a800f02fa05ec322863f0316010c38881950f4e06ac0eb81a0832b000c0c0807d0046024c2d0859d01d61b54007817d02f6191431f818b00861c4410382b304c63c740ee8fcb0262032425582a921d6430c8ae8333057e33aa021c6d5001e008c0be817b015e081c0018545055206c410281a92b4a3f2c0ca89f30f4e010c82241958dbe1c9c0ca9302835347ac3ea836d06e20e9413181a9052106c63318657070600820c5c0230b421b54007859d02fa05ec31f86450c7202c4003820703160a04142805504f61fe40ad87a703061514b1c82a9074a09348f582e70da6010c7be41838f4e081c14286d500061c44264818312fa068606480432099060e103827b05021b5400780032d9e060c17182a91f01062e01185a10daa003c2ce817d02f618fc3228639015e02c400382070006016c0aa91cf0552062c0988fcb198607740d581959e3a0aca0c5c01303160e0c0ca837b070a2884603419583d60054009847317c1062e8f587d506e60e949da942682631c4406484ab22a103ae01181810126168436a80070b3a01f4001875701d618e4322863f242a109400486630cae19841c181dd004204c47e580c91e1d03ae01181810126168403e910d001e0604011807d012616842ce817d03161d5c36a82070046003c001921515064d2421280130166195c04a81dd066626347e586b5099203ac182418b830201f404980230b42001c2ce80030c7619040c5419399d634841b38cee831b44340c5d2151506109400980b30cc6198404a8169026105f62058827085105e633f868521f100c67e98031201505ae0e488670e5e3f147f3901b11f63fe208cc2a12029024e0c0815f00fa003c0e980bb0276015402b8093004606040e980030bfa0ccc2bc80e502321b544fe80191f9602c446087110e26032407582d305f6441208cc0230bfa138422d80c39fbe4ada049c02302be003c0e980bb027601540278a1d000637c405984e10daa024c7e5845f298a0ba416880ef041e027e04c809f0f9d024e007909a80fb008c0c0800f000618842cb82070126117c03e84c509c202c405786d502be074c08f811502d6002c11a829b0baa046c2388ff70ffa030c7e5829106da0f348c293d900e203f4337810f0f9604620b5c115023e00942cb81d301c205aa088c11117c5) (ReplayFast.packedGroup 6 0x2040878ef301c7066c0c3809f06be044413693fa81033e547d38fa10102066c0718be304863eb208fc27920463f6c7ce808101c64124121816717c5038e4de87cb27bd02fe07180bf052a0b7c7f18fa5021f09bc07f8063096a027e0cd814d013d02fe8068fe920763ea405f8f9681c73eac8078f9920823fac05fc26f01fe018c25a847f0336027ea868bfa80fb002c0118181009e17ec00083510daa3b841d2809102a2013c0c0800b004600041a88ee10bf60e9404894370ffa539c058876b065e003c001853900fa05747e682e104621bb41c187a50daa1314007800300d2598404f82a91f8e0bbc8078feb060647e204fc00f0006008cb4785d707b622cc496802680fb06041a88ee1074a024436a811f02a6484c1c181bb00fa053436a819b064e32ec165814f196901f636a82a904563092034c07d021e2f02027c02300161884000832f0302003c001804f25aa539c32785e10ffa03cc388841700d2088c1a68073035a1c4c41393bb02ba02cc99293cf0ff60ebc04f8aa31dee02ee3c8819b18b1027e899914f0416450a034c0230c42105c96a82070daa06440398245104e25c4909404f8046002c000818100061c44003804f04460d341d680f31e1e06ec039808100d2047c90986570d6a02fc20440698c4205742b794cf104e1b5c9f8851b049601a40cb408189da1584413815c80e740fc81082792071013e011800700061c4400580010302003c36a804f01e606ec3b381330daa1c440648080809f0d44103828504f6013c2e285d901c650da027c6210a723fdc3c1400b8002060400780030016013c0398711013e02ea071c63d102e46143fd82cd240e057205dc6d5001e0206154903e80e70604000800b009e008c007800300e60204045c6d502a102061a883a5086a01c2039cfc3084a05741c1808b06a1013e1a68065052e003c0018ca71cca36d49a88d54802b485454180e28017000401181810006138400a800b0cae013c017845a809f002c32b802309c2000c345802f0031002e007802309c2002c28384110ca2008c01e835104b24ada005c00b001228740ae947f06a1005601184e1000206040078297069a3394032804f086a0052027c001004613841118019000600c632b802fa3ee4c9c07140158046003c1d584170f4e089c56180630916132c89b40018046060400780030002005427085a102c2057c03980bb143a116c00c813b0d1603d4009804f03fe1b9200ac001030200bc011800f000600c43ab8073002a0ccc04096d3036e109207ccf1d04d63be2072c71300061c44065c09901473bdc8254081943a03840ad4073801e057c0e980570101005601180730146032c03280030e2216743ab8297001e5b4c90a8fc326921094085822522fa004c00a815b0cc20f440d5823b04b63c3c7c087331f1d032e001871100460264a11810b044e4132051c0230b3a001c00186450c7619040c640738046167400380030bf60154322805b8c76063202ac1b1084900c60008181005e0a5c011800f000601542ce817d0062016c2fd80730362028c008817b017b427c36640118bf6001c31c801106da0dcc9d1830a802317ec0d891eb28b24bfc9e3876f0ce61ea400886e307e60a9c1e8822700c63e2c1c440a3804617ec003859d001e01941d2824d23da094c3b7919925fe0044371959502f60fcc058863907a20a9c1c480bd04ee028c0cd8155096a3cd40b98f24817b3e4c1ec8f40814709dc0cd8cbf096a3cec2a38f5c80e7008c2fd800f0b3a05f400382970006191431d881302f60f443d3941b00e63c3c826822700ca0e94118876f23321984065815b01ae02f417384f7014608ea065c00f00060392039c023102619143fe800f0006032c03280230006003c2ce817d02f6506c118876100e6031c0ad80e59be24c8405940cb8f4e1ff40c5822702ca40cc802818f1b5a39846a68e29183a39a439b84d706120e6c0f64073804616742bb800f000601cc065819b1976053c286831d11cd032e001814280e703e465a405b8062003c0c08023000200bc02a859d02fa01cc0bd821f04d6016c31d817b09a2205c10f80e50ff65aac06540e582f60a5c92d926280b705ec011859d00b606ac31193d10fea0ddc1b686ad23320bb4065c4a7023101ce001802f0e2200c400781810046000402a859d02fa0a5c058864500b603cc0d98e6520223e6c179814f00e6353a02dc0030e22003c02d408d80061c4400781ab00b7027c8274031804600040178055052e05a42fe8333006202c431c864511824f641b693a303561cb40018711015e04bc843915b0972447a018c023066617f40078181000200bc02a859d02fa15dc14b8209000605ec10f821904d6506c02d86232a06193426887fd011a031c0aa8031031e032a018cfd3006240c40bc816b057e3fe2046c0230bfa188c32687fd02f6540c26880032836003c8b4836d0ff61c540468fd3205a041404c87f105860cc4871408d82f6506c361811915463bdc0c78165076a35b404687f10dee078c754408d831e3ffc3a2892b1d6e04b4afb8dcc80b7016ca45881703560a3c81a405b8302008c02a8003005e003c000859d02fa05eca0d826b04320ccc0aa80d5011a475c07280ab00b62762072c023005e205c14b872d03560ccc00080e522b6447c256913481cb06ac40b8003020a)))) (q (q (ReplayFast.packedGroup 6 0x1f43af80732ba208b410f8fff1f363f64808904b0056228a04fc023146e0392048c0231d3602647b18713014502062cb821a8053008c0058623030201940e780230002002c0c0806509b217f40b483c90c461edc1a5802904322af415686590102020c0ad832301aa0dbc27b93d90bbe01dc239408382aa23bc8e740818052008c0c0800100ca1364005881300063a6c1a5918d03a6468c06680ea8053008c0c0800100ca13644fe8029231a48540a8402980460604000806509b227f42fe800b0c461edc0018645031a05ea005c18100020d2c0118003001602042d0859d0b2e0bc44fe80290106191440b817b006a1d5c112408380060a5c0c080010016008c040802905e2151474d81ab01061cb405c40838e5a45548a8808303cd00a601181810002020400582f10b3a16844fe859706960a5c00780030d860864a0d8029102e06ac39696d3209e1f3c0f380832246279411e910681071c74095408180160d2c011918d2952086c0e980650bfa121432a80e127b200941b892b7015e01ac40b811a80170d2c14b8023001e000c005918d2952468410d81010102138432787fd010654e403187170342027c36180910e89027e0ec96a681234ecc49440838046138432781d3102e12147c1953881030d2c00581d3043646840408083104e3f0c0a84083a34204041a581d304360a5c007800301d23f0c0a89255034201ca040c00b2342040414b800f00061cb40318ca728360654824405b813203aa027d1a3052e003c0018ca7283606540754029809e1abca9d8028809f1b348cc80f10053277c1b7924e802306c405e400b852e003c0118597194e002c0018dff1cee35547328e851b6a186437c83950159002e011859d052e000c3fe81ab0a8a37fc7378d551cca36d420d8c248003008c0c08001001616842ce85970052013c0408083052e088c02d8023001e000ca8188130021016e01185fb0f4e089c02d84092cca3d644c992a5209a1914048911d22a612b489740918e7e1ccc817405b8046003c001805b0c8a004202dc0230bf61ed4001817b00b60152041c1810002002c014804f0102008c2cb85a1001e0d4436a83a50106024411382a92089020601185970b3a055c2d0800f00ca02041fb4091804626a410340838046000c3d395951e3a204c38791ec8103008c2fd83a50122000cb47832f001e02740408ccd01f6325a040c7a7033630ec6228c1704ee053c09f404f80520604000800b009e020437a8099001e05b2040ceb700060604005800100521254027c0230b2e16740ab85a1009e02040078083069a3a6c2538713216a04e40848e30810739dc67d80031c62042438886d500f242c2040c32f0336316462283b50bda11ac3c8404f865e003c0198bb5001e332c007800318f6325c1d889d08067003c653402983020004005815900461674007833329160d443898e9b005200cc551904a806700a40058181004616842cb800102b2522c1998351239e02c42ce89fd044605ec01980e5052e17f48b4838b00da0cbc00183b507b622c48bb868901be37a44e68d868053002c0c080230b42165c000815929160ccc1a891cf016216744fe822302f600cc20980e50bfa45a41c58577065e003c00181050f9e00a43f8403380461ff408581aa80530ec41ed88af116223c48bb80330c3204242a580df09ce3b1a005c001065e008c0c0800f0006002c1998029098a138405891cf11824f64a6488270e220e2c1a88297044606ec0a8810501321f3c20983b1009e2b5c3fe83db115e23f404087330e3e20bc6e7900f08fe3e62040c61d042a12ec04d84671b9901f69a494230ff5013e08287f10bfa06ac40b81e7133650dc019cead0df2285a014c18100460004005833306a2008c2fe86490c46193c11181ad102e52747ef400b80020cbc0118181001e000c0058621009e13847c48f6329ce1ff42e485cb0bc217ec03e871101e600a401980810106088c1a68713229e2a8c1da80ba8107081c1a883cd2472020c22d92f70031020e211842d02ba33b4166408180060004011800b009e13840c094e70bf603cc0148711205a1cec82440338302002c027802309c2539c2fd80f300061c447c485e10ffa3a0c01980810e7640b2040c00305b61f1c4a9892d0e9a02042658c1c81031f1c4a9892d0e9a255441a88d5129621640078003010205d4063815d0202098464f8e29096212cc1dd408180da052a019c1810002002c011804f09c2539c2fd80f300061c44824802980461384a7385fb00fa03cc00187111f1217842e585c90ffa00f4310832f001e1c543f9823f0fda0454019856b0842020414b827f05160d4416b80b300da027c74182db0f8e254c4968d550e8a1b0c0998029010633ca04fc711013e04cc36180bf2c061e442aa83b1076a31c205fd68f09fa0f6cabf88b2813f5a3c83d83b507b61e4445880c519ad0206103893f0e560d3415786e729a101f601184e11e21013e011800b00020cbc0c0800f0006013c2fd876b29ce50dc26280b1015e1ff403e82970446087410b834d033a1cb405f8081208203fc03184b52d1e0f6c45788b3125a027c83a905703362f8c121874c813f027c8b981652d1e03fc79e80e281030604040903b00c612d407f8fe91f52027e137809e810306743fe8279023e03fc03184b52d1e0f6c0b288af22e6) (q (ReplayFast.packedGroup 6 0x4f741e284c5004a0544904801301fa58e415591ef2425004e0a892090242057c00386210bee4fc4276866f25be409c3fe87a1061a205c90987cd002607c4ad88068804b04841e2840d104e19649f896df204e02dc904881705220dc4038401b803e00540118003004a06b401b8095003600a409092d5026900a601280150006007c0d68037012a018400c96c10156081c1e293650a560a42012c2070166007c00a80230006025c141828b035a0064012802902ba3f544138411008600c2014c003003e06b438b80190046193c3fe8015001e04040908065005e33ec1c181330132062c3b58e8500560102012c0a50142008c00192d509f61b4451481e52725007e00a801f004a000cb6080ab0046193c10383c50daa00a4a9c81211e22010c3f6826680531b54224868b006e49a497e91a701290096011801f040e1b5405980a105160294021953900521a2c01284fb0821010e9368f108053008c00f864f040e005436a80b3014a09f404b868d078a1ff400780652a7200ec7ea83eb020200a43b58e850056329c020c49110be258ca3e402b8786329a014c003075a4624014401fa7b6008a00ac0230bfa005400f88c10053008c9ed92b6803f008c2fe80b1015623bc508815d0c4627649b9820707c64ada00ac0230bfa136400a84e1018606b200ac0230bfa05a44fe81ad02a202c4057920927b2081c1b7836d06e20dd414892272692004c31081c524790016008800b0002008c0c080030b42005405886450c7e081c36a8005010615e446093d9239e1c441b7815929064ab48d984c9209e25f406440058302002c00880150052008c10382690b421b5431f86450c7202bc2cb859d00020bdc007800300ca007cb0f8055055233ec7d580051f8e05540ab802b1f964f1cadc8041201e410c820883f1f7100160c3800510c606ba015c6d5023a055c7e582112366010401582c11aa100ae01581c300a642fa015c6f91bed00a601185a10daa18fc322859d13fa11440154015804606042ce85a10022002c0008015010600a402181f30812599434a936d0055010e0c0800b002a008c2cb85a100be008c2d086d48053008c2cb808300ca055c0aa811d0b3a168400186d5005205ec0c487570856033c32b81db1f9500a6011859d0b4210249dd96650d2a02cc00f80230c82165ca8187dd01e20dbc1b6820705060c9200fc0230b421b540154015830200040058011004616742d08015003e190436a817b13fa10249dd96650d2a02cc014802b804616742cb85a1001e0aa402140298046165ca8187dd01e2081c1418cb0803f0604000800b0022005401185a1003e1b540bd401f8046165c2ce85a1001e102c4fe8409277659940328695016650bc141828b13e603c465887d7094e0264264915c802b008c00a85fd0b42165c3ab801f02b245a4a118cb0803f008c2d085970eae508c1944015804616842cb801480230604000834900460ccc005801102be074c8ce8121023a007c014852b236651fc07380030032561435989cf04a203cc0758f552a7100a60148022803f0d24011815f0242467400f802989c25a5c7e1808a803f0d24011815f023a074ca3f80e7022604843278207078a4e4c11a922b0a420a42008c18100020d240118333001616842ce85972d2e0a9400780230daa081c003801102f6191431f82a9003e0a144f9808d074a3c2c90b401f840e0f1415280032456007c388813101e6083a00fc0ef046606c497c4011878a1d5ca6b92ac80170004011818100060d2c040800b06660a9400f85a10b3a5a5c014801102f6086410f941b0056013c40b83a504620bac9a981550651013e01191ed011900ae2d086232ce60f241a78abc80230d2c011859d0b42000c05880af0c72191431f804f0056086400896730119013e011863f0c8a18e4058834b0b3a1684b4b8081052e04740aa8113009e59dc0b78024809f001c0018023009e02348f6824d0362094c370895a80570d2c0118081052e056c06b802b03f607e4a3f816f009e02348f682530dc21b8c035404f8ef61d7c33a93c92b4d00ae00182252ce653b4126808c8053008c2d0808106961d5c00a842706560ca200ac0030029007e000800b054a008c19982b1030202041a5918d292646848ce80e7003e138401485c30bf6105c74d80f30fbe00aca9c81810696082417b80f5089206e4190904d1ffe40fc82583450d3e1d3c3c688a08057116c4d18018803f008c04091a129263f0c1a5919d0006007c4138151283603aa00fc01f0006003c0c1402182ea066c2f78cba803f008c8d0810106964674a49918d054a020401085c3003e00a6011919d2926138495b9539074a4ee4b3340218046524c8c680e7069646748d080810202008c00f84e1082e54e47aa81a6803f209c0f4804f02a1002e0118181000202041a5800b0c4600a49f9877b004246340e9876b15ae193c9b28e9b003e138402d40218002008c005862300521dec33a818127e602041a58297004201940b485fd0106056cad380d505e9008601181810016000401486750f2e188c3bd93f3052e00ac31f95a7265e496c9da8021019500ae0118181001600a431193f32a060392014c0230002002c0c08081102600a4015859d01c900ae011800b1026060400080810052026474d83c90c460d2c14b820905ee074c048809f0162) (ReplayFast.packedGroup 6 0x242d0828f0b3a000c5f18c4518b22f342f682970796376a009c0110046001400485a1051e002c3fe859d0006004c5f18c4518b217b437b91792c05004e0cd8011984a008c00280090b42002c3fe80010bf2137ca73800300260efc04d80112a063a0c7f08d5480231c7c134828f0e5a0042009c023000a00242d0828f00161ff400084df0026540c6da829719f63a1403c8dd48027008c002863b102e36d401180050012168400085f909be539c0078297079a01f40378e768017008c00280090b42002c0098015051e006200dc4df011e022424b4019800a008c00485a1052e1b5400085f909be193431194e7001e44c415482d900f20ccc747807503250056011800b000217e426f864d0c460052009c00b004600042fc84df0012193431180050b422b0c009801583563a3c0cd805080270a3c89c871f0255002e01180010bf2137c004864d0c4600142d094e700162b0c031828f002339dc6da817f0136443c541907c80170a5c67d80230002137c00484a900060a5c03f80050b421b542fc864d0c46539c007807900160a3c08b9131007e1c6c0d587571cf63a3c037400b8046001400485a10002137c2548003052e01fc36a8285051e00fa004cb730046000426f8009076a002c14b82f900222bcc199898901123a3c4f78b55173a0b5453680dd016500460cd800880172d1c005801500262e72005c0230002137c005800300023a3c0088015801200049448e8f24d5004e004926b00062cd4004802306662d540de80a6802300240cd80108017540c5cf400580460014005800080230d045f14009801e2c2a002c009001e00145854009800a2dcc9358005804600040028333002a0a5c01184df28e2007c9388011010a02ac069864f007a004c00485f929ce000c95b805d182a08c43d3840f27fa00640cd8277209a006c9348021226e41fc25c911080431cdc0109088803304043d38227209a006400dd30b0ace006c8429153096644ba00dc7330e7e44da00cc7fd003249a436182270f4e3a1438d80d90042279200ac02309be51c4008807b0156034c327803d002600242fc94e7040e2b0ca49834d002a51fc0af918d02021e9c00d819b00c6089c8449137004312bc890401b8006006a00fc01100f6008c06984df0c9e00f4009800928e217e4a738003093606b47a592e30d0e4adc03383a50dfa0a5c1a6801505da2b0c22d82a50eb600e40cd8277051e40ca008c02301a6137c327803d00260024a38860b0166004404b8207069a057c080810d10be258c080802309be193c3fe80d3000643bc0cd801b97c606145fb401384b2205a004c02328e2182c06984df001e000c00480b3012e004425a864f0ffa2e0464340118046137c79180b3261a51c42e985d10bf2539c0078c7f014a0a1ca3f815d0f360e9495b4009801e008c008806d00f600cc001968f0bf2137ca7380d30c9e1ff400d80130012031c00f802117c62ee40b8832f066e057c4b98baa803f008c26f864f0ffa51c430580d3001e213c42891731162007c0af89730bae0f6c19b94451935007e19783490bae0f6a004c02309be193c3fe80d30bf2539c007815d02c225cc19780088037000cb4786c3001e0a5ca49834d096a031ca3f815f023a040400d8a0b176225744288020803732ec273968f003600845f18ba717562ee4043804d0f1212bc2a8401b863a213a008c07b00da003c01184df01a6000c00c8015194e193c3fe84930bf2539cb47801100250056a49834d28e651fa009d68f1746317c6378fd102e22574197885102c2031c0104011803214ac104807f1f9627b41a480098bae0b3c1ed4005804600042fc84df29ce00141178009040e00444c4808901aa4e4c82c4011840e001401184df092617e495b801100260fe4381935e8023008c2fc84df29ce08bca3885d30ba2193c82c8f230fa20042009c0230bf2137c3278005007a124c95b835d040e539c11780ab0026057c0ae83512c72005400c852b26ca47dc8e391c8802b4bd497e92732391004e4b983510a5a0582008c27d050e4e4c1c4886f01820572004c023000217e426f94e70022019400440118046002e26f864f01a63a3c40b4009852e008c00080d300c651c456180050bf2137ca73822f001e00240af815d2342088c67282270f4e23fc8a9913701fa1cfc054904d09364162004c29700460004069806328e22b0c10485f909be000c249800529ce08bcae7800f001223fc00c852b00ae10b411291f70696054ca9d813b044e06fc05a90c5215200b48af4009892600f432785f904464adc0b0835d0a59001601184df01a651c42fc94e70636019400286c300120a5c1118ac302be040400589730071002e01180d300c6137c32787fd28e2182c00780031e4602cc376809700160434abf885c8017320463983df1955002636a8005804617e426f94e706360194069801924123f0c541815f000a081c0148350800b00647e1815f2692508c14b834b00c6089c14791368003003c0018023030200040058011000a005400f801b09c202bc103801300ca0024015802f241200a2017c15124aa01ca015c003004900a6a1193491f864722004c3c5001248540a88fd50076074c18a8029004a01ca014c6912ace08da012cd550df23992009c12102ba004c004803b02a2482490992270f424722009c12102ba))) (q (ReplayFast.packedGroup 6 0x1e418340118002003c2254009800e008c310801128e20022008c00700461884a8f8a108013000400780490022004c00081a50046003440986210002003c0018be30df2067c7b1800917710046000800f0022005c2f582ba8023004400a801783be000200ac00300021be45f181a500550046011800d1026004400386210002003c02482bb082e13840a78d7911a224ac013800a801b004400380230c4200343bf8203002a17ec011864f0002003c01184e10546000c38880f32289005600394e5004500460118621000e1ff43bf8001001e192c2fd8011101a005a008c001001e0fa2006d3f10045001e00382070412002a003c0230002003c00380110ffa0034a4785fd002d003614b80230b2a1b54000800b00f200443fe858f000e18845288015027a003c058800d060d005603c8001065e0954b4b8e6f1cca053c80740118046165414b86d5001601e400a801080270004007801680230a3c81540078046165414b8001001601e41a18013000e0044000813d003a0c1a009c0010046003c406819f0346027466540078046165414b8001001601e41a1813d060e000414b80230b2a1b540058079068604f400383551ff9001e011858f0002165414b86d5001601e400a8007027a006412380ed0746004c5298149024e05ec1958cac80330004008c1a5002100560118645208d002e0058cfb052e36d400a8e8500063554114800f194e008c0028e770c424d449f781411cc900560018d55001e329c0028e77004600543fe88131d060e7437b80190b1e39bc2f682b68033008c0028e770c42000c6aa800f194e51c41724015800635540078ca7000a39dc00092491c62040c0c2400b8002067c005800f03460062005c0150002003c0018023033e069404e8c6b18f62ed46658297101a1bdc64389cd014e002a00dc19f197d006600a8001001e000c0cf8c7b02e2333200ac001001e005400c8297033e31aa00cc001002a0cfc0078019033e323a00cc001002a0ce40078003004600640cf81a5190e31ec64b8cb5176a543c78683a3199a27ec6654019802a0004007801d03990056000800f000633ec6538d55052e36d40a28184802717f406d4011801e1202004c28f292100160078005194e00040e08009001e0014653800318f6008c7478147196a543c6664009801e000c0028c7b194e00040118ccb101a1bdc0048cb50be2472c0d28bb5002231ac14b9301190e1e44a0b833f001701b4005401192a6220c007800318f61bdc653880d0002008c1a187910aaa0d8c03682650017482c6474009801e00140018c7b19961bdc653880d0002008c26f8009197600444868bb5003a0224647800b067e029c643828f052e04a46354011801e000c63d86f7194e2034000895112a6225c4418011176a00744c48c8f018e0cfc10980a7058900460078ca7034a0002004c00f194e00044358c8f003a0702002c001001e001400480168017000c011859b00890026011800b09be17e400180051aaa002474186f7000214ec00e808913124adc6ff886b1cde03dc292859b106e127c212846d0f7e05ea005c003000a35540048e830dee000400780231cca1c4400585f7002e1e2c008829726a236d2008cdff1aaa04f42bc8cfb04ba0d5c0e190ba8017000c0028d5500123a0c37b8001001e008c737886b1bfe002c006d20b002d002e0028e6f09ce002474185f10006355437b87af0c320594036800c8013001430c81650006008c0058c251d1e23040a38e65004a01b474287b1001239bc27385eb001b54644678a5e80130014011800b184a051c74288c100ee01b40018e8f004a3994a4580010f1619c46ff8035001221f447e889d01a238c400689031b6900360018025000204f414b81fd19f60d5cb6e95851f9500260018d55072a0924a52800919f5002e0cc800080130a5c6da4005833e0006007800b002a068c00680150022003c0118005001216740058cbb0b4200042fc84df29ce15dc0018ccd194e31ec65f8bb50f620edc38d947d02e20bc430b817f09ce0a3c0b185ef12ba0cbc08391dd114e325c3768465054a049424e400d8016003c6658003001e001401180090b42002c00880150356000440b8bb509be12a400685f929ce004c14b8c6b0daa01fc00c80592735004e001800f000a008c00485a10016004400a81ab00262ed200ac023000217e426f80090c4619343fe95030022003c002800b0b42539c0018bb5002a081c1e6807d003201bc6604019864e0a3c037883b0dee31da00ac009052e008c00085f909be188c32687fd2a06003c002800b0b42000c6658013851e31ec4a3871f190d00460058023000a00242d080070b3a00042fc84df29ce003c0b48333011e3a3c14989890112024c00d8aa30e26205c1b68159016618ec03e939305fe0464103846f158a4ebcac682248017008c00280090b42001c2ce80010bf2137ca73800f0006002c31d801102d20ccc0478e8f052626240448093102e0dbc1b6815902aa0bfc059846f27265634103832301f2011c3fd96e724b6103a008c00b0ffa008c00084df0022004ca8180150046000426f80090026540c002801105e2168414785f929ce000c1048079040e1b5402e87a7033609dc89740158006066c5f18c5b179a514c14b8bf68027004401180050012168400587fd002601e40cd8023000a) (q (ReplayFast.packedGroup 1 0x6c73b4003800204f400780030046003400480070bf217f4321871101e6012c81640078046188400386490162004490584e1000204f4005820904aa) (ReplayFast.packedGroup 0 0xc0028001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38661 : (runProg 6 (evenMask 217) (s38661,get4 s38661 0) p38661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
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
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [12] 0 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [12] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h4 h16 h39 h56 h60 h68 h72 h80 h88 h96 h103 h120 h124
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s38661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3267,(R (R Z6835 u4 4) u68 68),(R u1 Z3 1)⟩,⟨Z984,(R Z4327 u96 96),Z984,Z984⟩,⟨Z1755,Z5117,Z1755,Z1755⟩,⟨(R u109 Z2361 109),(R Z5606 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u72 Z284 72),Z3530,Z7157,(R u72 Z284 72)⟩,⟨(R u88 Z1179 88),(R (R Z4579 u60 60) u124 124),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1945,(R Z5224 u96 96),Z1945,Z1945⟩,⟨(R u49 Z2530 49),(R Z5746 u96 96),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z512,Z3733,Z7755,Z512⟩,⟨Z1375,(R Z4926 u96 96),Z1375,Z1375⟩,⟨Z2151,Z5373,Z2151,Z2151⟩,⟨Z2770,(R (R Z5996 u4 4) u68 68),Z2770,Z2770⟩⟩,⟨⟨(R Z721 u80 80),Z4086,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1494 93),(R (R Z5026 u60 60) u124 124),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2249,(R (R Z5500 u60 60) u124 124),Z2249,Z2249⟩,⟨(R Z2996 u124 124),Z6670,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3317,(R (R Z6851 u4 4) u68 68),(R u65 Z31 65)⟩,⟨Z1030,(R (R Z4411 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1799,(R Z5142 u96 96),Z1799,Z1799⟩,⟨(R u109 Z2409 109),(R (R Z5650 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u72 Z329 72),Z3581,Z7271,(R u72 Z329 72)⟩,⟨(R u29 Z1266 29),Z4616,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z1973,(R Z5261 u96 96),Z1973,Z1973⟩,⟨(R u49 Z2578 49),(R (R Z5787 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z548,Z3793,Z7792,Z548⟩,⟨Z1406,Z4951,Z1406,Z1406⟩,⟨Z2175,(R (R Z5416 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u39 Z2807 39),(R (R Z6026 u4 4) u68 68),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u16 Z784 16),(R Z4145 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1531 93),Z5056,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2286,Z5525,Z2286,Z2286⟩,⟨Z3045,(R (R Z6734 u4 4) u68 68),Z3045,Z3045⟩⟩⟩,⟨⟨⟨Z88,Z3384,(R (R Z6870 u4 4) u68 68),Z88⟩,⟨Z1105,Z4487,Z1105,Z1105⟩,⟨Z1832,Z5172,Z1832,Z1832⟩,⟨Z2473,(R (R Z5690 u60 60) u124 124),Z2473,Z2473⟩⟩,⟨⟨(R u65 Z446 65),Z3639,Z7554,(R u65 Z446 65)⟩,⟨Z1323,(R (R Z4699 u60 60) u124 124),Z1323,Z1323⟩,⟨(R u39 Z2001 39),Z5301,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2626,Z5842,Z2626,Z2626⟩⟩,⟨⟨Z568,Z3855,Z7822,Z568⟩,⟨Z1427,Z4972,Z1427,Z1427⟩,⟨Z2198,Z5442,Z2198,Z2198⟩,⟨(R u56 Z2854 56),Z6526,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z883,Z4190,Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z5077 u96 96),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2312 45),Z5546,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3179,(R (R Z6768 u4 4) u68 68),Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3467,Z6988,(R u65 Z226 65)⟩,⟨(R u88 Z1136 88),(R Z4533 u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R Z1869 u68 68),(R Z5197 u96 96),(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u113 Z2511 113),(R Z5719 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z496,Z3684,Z7708,Z496⟩,⟨Z1349,Z4907,Z1349,Z1349⟩,⟨(R u72 Z2074 72),(R Z5341 u96 96),(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u113 Z2713 113),(R (R Z5956 u4 4) u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z617 u68 68) u80 80),Z3884,Z7850,(R (R Z617 u68 68) u80 80)⟩,⟨(R u29 Z1473 29),Z4997,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2230,(R (R Z5470 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩,⟨⟨Z934,(R (R Z4243 u60 60) u124 124),Z934,Z934⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5097,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2329,Z5576,Z2329,Z2329⟩,⟨Z3216,(R (R Z6807 u4 4) u68 68),Z3216,Z3216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3274,(R (R Z6839 u4 4) u68 68),(R u65 Z19 65)⟩,⟨Z989,Z4336,Z989,Z989⟩,⟨Z1759,(R (R Z5124 u60 60) u124 124),Z1759,Z1759⟩,⟨(R u109 Z2365 109),Z5620,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨(R u72 Z288 72),Z3536,Z7168,(R u72 Z288 72)⟩,⟨(R u88 Z1183 88),Z4587,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1949,Z5234,Z1949,Z1949⟩,⟨(R u113 Z2550 113),Z5754,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z531,Z3739,Z7767,Z531⟩,⟨Z1386,Z4932,Z1386,Z1386⟩,⟨Z2158,Z5385,Z2158,Z2158⟩,⟨Z2780,(R (R Z6004 u4 4) u68 68),Z2780,Z2780⟩⟩,⟨⟨Z750,Z4100,Z750,Z750⟩,⟨(R u93 Z1499 93),Z5037,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2257,(R (R Z5507 u60 60) u124 124),Z2257,Z2257⟩,⟨Z3018,Z6688,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z6856 u4 4) u68 68),(R u1 Z41 1)⟩,⟨(R u29 Z1044 29),Z4419,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1814 u103 103),(R Z5147 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u109 Z2421 109),(R Z5654 u96 96),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R Z352 u103 103),Z3594,Z7288,(R Z352 u103 103)⟩,⟨(R u93 Z1287 93),(R (R Z4662 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z1978 39),(R Z5266 u96 96),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2590 49),Z5800,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z555,Z3826,Z7798,Z555⟩,⟨Z1410,(R Z4955 u96 96),Z1410,Z1410⟩,⟨Z2179,Z5421,Z2179,Z2179⟩,⟨(R Z2835 u120 120),Z6134,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u16 Z793 16),Z4155,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u93 Z1535 93),Z5060,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2293 u124 124),Z5531,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3049 u124 124),(R (R Z6741 u4 4) u68 68),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3417,(R (R Z6874 u4 4) u68 68),(R u1 Z102 1)⟩,⟨(R Z1118 u24 24),Z4507,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1847,Z5177,Z1847,Z1847⟩,⟨(R Z2483 u80 80),Z5700,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z471,Z3645,Z7578,Z471⟩,⟨Z1333,Z4706,Z1333,Z1333⟩,⟨(R u39 Z2032 39),Z5306,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2664,(R (R Z5851 u60 60) u124 124),Z2664,Z2664⟩⟩,⟨⟨Z575,Z3868,Z7829,Z575⟩,⟨Z1442,Z4977,Z1442,Z1442⟩,⟨Z2210,(R (R Z5451 u60 60) u124 124),Z2210,Z2210⟩,⟨(R u56 (R Z2864 u24 24) 56),Z6537,(R u56 (R Z2864 u24 24) 56),(R u56 (R Z2864 u24 24) 56)⟩⟩,⟨⟨Z907,Z4203,Z907,Z907⟩,⟨(R u93 Z1592 93),Z5082,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2316 109),Z5553,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3183,(R (R Z6775 u4 4) u68 68),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3489,Z7010,(R u65 Z239 65)⟩,⟨Z1148,(R (R (R Z4541 u60 60) u96 96) u124 124),Z1148,Z1148⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5203,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2515 113),(R Z5724 u96 96),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z500,Z3708,Z7719,Z500⟩,⟨Z1353,Z4911,Z1353,Z1353⟩,⟨(R u45 Z2089 45),Z5347,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u113 Z2726 113),(R (R Z5964 u4 4) u68 68),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4052,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1481 29),(R Z5002 u96 96),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2235,Z5475,Z2235,Z2235⟩,⟨(R Z2970 u60 60),Z6615,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z943,Z4248,Z943,Z943⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5103,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2333 45),(R (R Z5584 u60 60) u124 124),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3235,(R (R Z6811 u4 4) u68 68),Z3235,Z3235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u56 Z3284 56),(R (R Z6843 u4 4) u68 68),(R u65 Z23 65)⟩,⟨Z1004,(R (R Z4358 u60 60) u124 124),Z1004,Z1004⟩,⟨Z1763,Z5131,Z1763,Z1763⟩,⟨(R u45 Z2385 45),Z5633,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z292,Z3543,Z7242,Z292⟩,⟨Z1200,Z4599,Z1200,Z1200⟩,⟨Z1960,Z5245,Z1960,Z1960⟩,⟨(R u113 Z2554 113),Z5760,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z539,Z3759,Z7774,Z539⟩,⟨Z1392,Z4939,Z1392,Z1392⟩,⟨Z2162,Z5398,Z2162,Z2162⟩,⟨(R Z2784 u120 120),(R (R Z6012 u4 4) u68 68),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4112 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1503 29),Z5042,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2270,Z5511,Z2270,Z2270⟩,⟨(R Z3023 u60 60),Z6704,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3333,(R (R Z6860 u4 4) u68 68),(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4447,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,Z5155,Z1819,Z1819⟩,⟨(R u16 Z2450 16),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u16 Z2450 16),(R u16 Z2450 16)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3615,Z7383,(R u88 (R u72 Z395 72) 88)⟩,⟨Z1307,Z4671,Z1307,Z1307⟩,⟨(R u39 Z1985 39),Z5278,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u113 Z2604 113),(R (R Z5808 u60 60) u124 124),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z559,Z3831,Z7807,Z559⟩,⟨Z1414,Z4960,Z1414,Z1414⟩,⟨Z2184,(R (R Z5428 u60 60) u124 124),Z2184,Z2184⟩,⟨(R Z2839 u103 103),Z6156,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4170,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),Z5067,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2299 45),(R Z5536 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6754 u4 4) u68 68),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3452,(R (R Z6879 u4 4) u68 68),(R u65 Z126 65)⟩,⟨(R u88 Z1122 88),(R Z4516 u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1855,Z5182,Z1855,Z1855⟩,⟨(R Z2487 u80 80),(R Z5708 u96 96),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z483,Z3672,Z7587,Z483⟩,⟨Z1341,(R (R Z4724 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u56 (R u39 Z2038 39) 56),Z5320,(R u56 (R u39 Z2038 39) 56),(R u56 (R u39 Z2038 39) 56)⟩,⟨(R Z2677 u120 120),(R (R Z5860 u60 60) u124 124),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u16 Z584 16),Z3876,Z7836,(R u16 Z584 16)⟩,⟨(R (R Z1461 u96 96) u124 124),Z4985,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2215,(R Z5458 u96 96),Z2215,Z2215⟩,⟨(R u49 Z2901 49),Z6551,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z924,Z4219,Z924,Z924⟩,⟨(R Z1604 u96 96),Z5087,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u109 Z2320 109),Z5558,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3199,(R (R Z6797 u4 4) u68 68),Z3199,Z3199⟩⟩⟩,⟨⟨⟨Z265,Z3498,Z7026,Z265⟩,⟨(R Z1169 u24 24),(R Z4546 u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z1917 109),Z5210,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2519 113),(R Z5736 u96 96),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z504,Z3716,Z7732,Z504⟩,⟨Z1357,Z4916,Z1357,Z1357⟩,⟨(R u109 Z2116 109),(R Z5363 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2742,(R (R Z5978 u4 4) u68 68),Z2742,Z2742⟩⟩,⟨⟨Z671,Z4063,Z671,Z671⟩,⟨(R u93 Z1486 93),(R Z5007 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2239,Z5480,Z2239,Z2239⟩,⟨Z2982,Z6637,Z2982,Z2982⟩⟩,⟨⟨Z959,Z4285,Z959,Z959⟩,⟨Z1735,Z5108,Z1735,Z1735⟩,⟨(R u45 Z2337 45),Z5593,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3245,(R (R Z6815 u4 4) u68 68),Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3313 u96 96) u124 124),(R (R Z6847 u4 4) u68 68),(R u65 Z27 65)⟩,⟨(R u88 Z1022 88),(R Z4378 u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u39 Z1772 39),Z5136,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u45 Z2395 45),Z5642,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u39 Z319 39),Z3568,Z7251,(R u39 Z319 39)⟩,⟨(R u88 (R u72 Z1239 72) 88),(R (R Z4611 u60 60) u124 124),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z1967,Z5256,Z1967,Z1967⟩,⟨(R u113 Z2558 113),(R (R Z5780 u60 60) u124 124),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z544,Z3764,Z7782,Z544⟩,⟨Z1396,Z4943,Z1396,Z1396⟩,⟨Z2170,(R (R Z5409 u60 60) u124 124),Z2170,Z2170⟩,⟨(R u56 Z2791 56),(R (R Z6020 u4 4) u68 68),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u16 Z778 16),Z4124,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1507 29),(R (R Z5048 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2277,Z5520,Z2277,Z2277⟩,⟨Z3041,(R (R Z6725 u4 4) u68 68),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3341,(R (R Z6864 u4 4) u68 68),(R u65 Z69 65)⟩,⟨(R u93 Z1088 93),(R (R Z4460 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1824,Z5160,Z1824,Z1824⟩,⟨Z2466,Z5674,Z2466,Z2466⟩⟩,⟨⟨(R u1 Z421 1),Z3620,Z7513,(R u1 Z421 1)⟩,⟨Z1315,(R (R Z4684 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u39 Z1996 39),Z5293,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2614 113),(R (R Z5815 u60 60) u124 124),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z563,Z3847,Z7814,Z563⟩,⟨Z1419,Z4965,Z1419,Z1419⟩,⟨Z2188,Z5434,Z2188,Z2188⟩,⟨(R u56 Z2845 56),Z6231,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4179 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5072,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 Z2305 45),(R Z5541 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6758 u4 4) u68 68),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,Z6950,(R u65 Z130 65)⟩,⟨(R u88 Z1132 88),(R Z4527 u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1865,(R (R Z5190 u60 60) u124 124),Z1865,Z1865⟩,⟨(R u113 Z2507 113),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z489,Z3679,Z7692,Z489⟩,⟨Z1345,Z4731,Z1345,Z1345⟩,⟨(R u56 Z2047 56),Z5328,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z2681,(R (R Z5867 u60 60) u124 124),Z2681,Z2681⟩⟩,⟨⟨Z607,Z3880,Z7842,Z607⟩,⟨(R u29 Z1469 29),(R Z4991 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2223,(R Z5463 u96 96),Z2223,Z2223⟩,⟨(R u113 Z2933 113),Z6578,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z930,Z4234,Z930,Z930⟩,⟨(R u16 Z1625 16),Z5092,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2324 109),Z5571,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3207,(R (R Z6801 u4 4) u68 68),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u72 Z276 72),Z3506,Z7103,(R u72 Z276 72)⟩,⟨(R Z1173 u24 24),(R Z4550 u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1936,Z5217,Z1936,Z1936⟩,⟨(R u49 Z2524 49),(R Z5741 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z508,Z3722,Z7743,Z508⟩,⟨Z1362,Z4921,Z1362,Z1362⟩,⟨Z2136,(R Z5368 u96 96),Z2136,Z2136⟩,⟨(R u56 Z2750 56),(R (R Z5988 u4 4) u68 68),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z715,(R Z4078 u96 96),Z715,Z715⟩,⟨(R u93 Z1490 93),(R (R Z5018 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,Z5494,Z2243,Z2243⟩,⟨Z2992,Z6656,Z2992,Z2992⟩⟩,⟨⟨Z970,Z4315,Z970,Z970⟩,⟨Z1750,Z5113,Z1750,Z1750⟩,⟨(R u109 Z2357 109),(R Z5601 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3261,(R (R Z6831 u4 4) u68 68),Z3261,Z3261⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3268,(R (R Z6836 u4 4) u68 68),(R u1 Z9 1)⟩,⟨Z985,(R Z4328 u96 96),Z985,Z985⟩,⟨Z1756,Z5118,Z1756,Z1756⟩,⟨(R u109 Z2362 109),(R Z5607 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u72 Z285 72),Z3531,Z7159,(R u72 Z285 72)⟩,⟨(R u88 Z1180 88),(R (R Z4580 u60 60) u124 124),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1946,Z5228,Z1946,Z1946⟩,⟨(R u49 Z2531 49),(R (R (R Z5750 u60 60) u96 96) u124 124),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z518,Z3735,Z7758,Z518⟩,⟨Z1380,Z4928,Z1380,Z1380⟩,⟨Z2152,Z5375,Z2152,Z2152⟩,⟨Z2777,(R (R Z5998 u4 4) u68 68),Z2777,Z2777⟩⟩,⟨⟨Z722,Z4087,Z722,Z722⟩,⟨(R u93 Z1495 93),Z5027,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2251,Z5501,Z2251,Z2251⟩,⟨Z2997,Z6672,Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3318,(R (R Z6852 u4 4) u68 68),(R u65 Z32 65)⟩,⟨(R u88 Z1033 88),(R (R Z4412 u60 60) u124 124),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1800,(R Z5143 u96 96),Z1800,Z1800⟩,⟨(R u109 Z2411 109),(R (R Z5651 u60 60) u124 124),(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨(R u72 Z331 72),Z3582,Z7272,(R u72 Z331 72)⟩,⟨(R u29 Z1267 29),Z4619,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1974,(R Z5262 u96 96),Z1974,Z1974⟩,⟨(R u49 Z2579 49),Z5788,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z550,Z3794,Z7793,Z550⟩,⟨Z1407,Z4952,Z1407,Z1407⟩,⟨Z2176,Z5418,Z2176,Z2176⟩,⟨Z2828,(R (R Z6028 u4 4) u68 68),Z2828,Z2828⟩⟩,⟨⟨(R u16 Z787 16),(R Z4146 u96 96),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1532 93),Z5057,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2289 u124 124),Z5526,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R Z3046 u124 124),(R (R Z6737 u4 4) u68 68),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3385,(R (R Z6871 u4 4) u68 68),(R u1 Z99 1)⟩,⟨Z1114,Z4495,Z1114,Z1114⟩,⟨Z1835,Z5173,Z1835,Z1835⟩,⟨Z2475,(R (R Z5695 u60 60) u124 124),Z2475,Z2475⟩⟩,⟨⟨(R u65 Z447 65),Z3641,Z7560,(R u65 Z447 65)⟩,⟨Z1327,(R (R Z4700 u60 60) u124 124),Z1327,Z1327⟩,⟨(R u39 Z2002 39),Z5302,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2628,(R (R Z5844 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨Z569,Z3857,Z7824,Z569⟩,⟨Z1430,Z4973,Z1430,Z1430⟩,⟨Z2199,(R Z5443 u96 96),Z2199,Z2199⟩,⟨(R u56 Z2857 56),Z6533,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z894,Z4194,Z894,Z894⟩,⟨(R u29 Z1569 29),Z5078,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2313 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3180,(R (R Z6770 u4 4) u68 68),Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3469,Z6991,(R u65 Z227 65)⟩,⟨(R u88 Z1137 88),(R Z4534 u96 96),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R Z1870 u68 68),Z5198,(R Z1870 u68 68),(R Z1870 u68 68)⟩,⟨(R u113 Z2512 113),(R Z5720 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z497,Z3686,Z7709,Z497⟩,⟨Z1350,Z4908,Z1350,Z1350⟩,⟨(R (R Z2077 u103 103) u120 120),Z5342,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2714 113),(R (R Z5958 u4 4) u68 68),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3885,Z7851,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1474 29),(R (R Z4999 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2231,Z5471,Z2231,Z2231⟩,⟨Z2965,Z6608,Z2965,Z2965⟩⟩,⟨⟨Z936,(R (R Z4244 u60 60) u124 124),Z936,Z936⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5099 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2330 45),(R (R Z5578 u60 60) u124 124),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3232,(R (R Z6808 u4 4) u68 68),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u56 Z3278 56),(R (R Z6840 u4 4) u68 68),(R u65 Z20 65)⟩,⟨Z991,Z4343,Z991,Z991⟩,⟨Z1760,Z5126,Z1760,Z1760⟩,⟨Z2382,(R (R Z5622 u60 60) u124 124),Z2382,Z2382⟩⟩,⟨⟨(R u72 Z289 72),Z3538,Z7206,(R u72 Z289 72)⟩,⟨(R u88 Z1184 88),Z4588,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1950,(R Z5236 u96 96),Z1950,Z1950⟩,⟨(R u113 Z2551 113),Z5756,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z533,Z3741,Z7770,Z533⟩,⟨Z1389,(R (R Z4934 u60 60) u124 124),Z1389,Z1389⟩,⟨Z2159,(R (R Z5387 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2781 u120 120),(R (R Z6006 u4 4) u68 68),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z767,Z4102,Z767,Z767⟩,⟨Z1500,(R (R Z5039 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2260,Z5508,Z2260,Z2260⟩,⟨(R Z3020 u60 60),Z6694,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3325,(R (R Z6857 u4 4) u68 68),(R u1 Z42 1)⟩,⟨(R u29 Z1056 29),(R Z4427 u96 96),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1815,Z5148,Z1815,Z1815⟩,⟨(R u109 Z2424 109),(R Z5656 u96 96),(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3596,Z7289,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u93 Z1292 93),(R (R Z4663 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1982 39),(R Z5267 u96 96),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2591 49),Z5801,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z556,Z3827,Z7803,Z556⟩,⟨Z1411,Z4956,Z1411,Z1411⟩,⟨Z2180,Z5422,Z2180,Z2180⟩,⟨(R (R Z2836 u103 103) u120 120),Z6138,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z796 16),Z4164,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 Z1536 93),Z5061,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2294 u124 124),(R Z5532 u96 96),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R Z3050 u124 124),(R (R Z6742 u4 4) u68 68),(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3422,(R (R Z6875 u4 4) u68 68),(R u1 Z103 1)⟩,⟨(R Z1119 u24 24),Z4510,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1849,Z5178,Z1849,Z1849⟩,⟨(R Z2484 u80 80),Z5701,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z472,Z3647,Z7580,Z472⟩,⟨Z1335,Z4707,Z1335,Z1335⟩,⟨(R u56 (R u39 Z2033 39) 56),(R (R Z5310 u60 60) u124 124),(R u56 (R u39 Z2033 39) 56),(R u56 (R u39 Z2033 39) 56)⟩,⟨Z2670,Z5852,Z2670,Z2670⟩⟩,⟨⟨(R u16 Z577 16),Z3873,Z7831,(R u16 Z577 16)⟩,⟨Z1447,Z4978,Z1447,Z1447⟩,⟨Z2211,Z5452,Z2211,Z2211⟩,⟨(R u56 (R Z2865 u24 24) 56),Z6538,(R u56 (R Z2865 u24 24) 56),(R u56 (R Z2865 u24 24) 56)⟩⟩,⟨⟨Z908,(R Z4210 u96 96),Z908,Z908⟩,⟨(R u93 Z1593 93),Z5083,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2317 109),Z5554,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3195,(R (R Z6793 u4 4) u68 68),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z244,Z3493,Z7011,Z244⟩,⟨Z1160,(R (R (R Z4542 u60 60) u96 96) u124 124),Z1160,Z1160⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5205 u60 60) u124 124),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2516 113),(R Z5732 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z501,Z3710,Z7726,Z501⟩,⟨Z1354,Z4912,Z1354,Z1354⟩,⟨(R u45 Z2090 45),(R (R Z5349 u60 60) u124 124),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2731,(R (R Z5966 u4 4) u68 68),Z2731,Z2731⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4055,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1483 29),(R Z5003 u96 96),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2236,Z5476,Z2236,Z2236⟩,⟨(R Z2972 u60 60),Z6620,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z953,(R Z4269 u96 96),Z953,Z953⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5104 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2334 45),(R (R Z5585 u60 60) u124 124),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3237,(R (R Z6812 u4 4) u68 68),Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3293,(R (R Z6844 u4 4) u68 68),(R u65 Z24 65)⟩,⟨(R Z1011 u24 24),Z4362,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1765,Z5132,Z1765,Z1765⟩,⟨(R u45 Z2386 45),(R (R Z5635 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z293,Z3563,Z7244,Z293⟩,⟨(R u88 Z1228 88),Z4602,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1962,Z5249,Z1962,Z1962⟩,⟨(R u113 Z2555 113),(R (R Z5771 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z541,Z3761,Z7775,Z541⟩,⟨Z1393,Z4940,Z1393,Z1393⟩,⟨Z2164,(R (R Z5400 u60 60) u124 124),Z2164,Z2164⟩,⟨(R Z2786 u120 120),(R (R Z6014 u4 4) u68 68),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z773 u80 80),Z4115,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1504 29),(R (R Z5044 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨Z2272,Z5515,Z2272,Z2272⟩,⟨(R Z3024 u60 60),Z6710,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,(R (R Z6861 u4 4) u68 68),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z4451,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,Z5156,Z1820,Z1820⟩,⟨(R u16 Z2453 16),(R Z5661 u96 96),(R u16 Z2453 16),(R u16 Z2453 16)⟩⟩,⟨⟨(R (R u72 (R Z401 u68 68) 72) u80 80),Z3617,Z7384,(R (R u72 (R Z401 u68 68) 72) u80 80)⟩,⟨Z1309,(R (R Z4681 u60 60) u124 124),Z1309,Z1309⟩,⟨(R u39 Z1987 39),Z5280,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2605 113),Z5809,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z560,Z3832,Z7809,Z560⟩,⟨Z1415,Z4961,Z1415,Z1415⟩,⟨Z2185,Z5429,Z2185,Z2185⟩,⟨(R u56 Z2841 56),Z6212,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4172,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),Z5068,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2301 45),(R Z5537 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z6755 u4 4) u68 68),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3455,(R (R Z6880 u4 4) u68 68),(R u65 Z127 65)⟩,⟨(R u88 Z1124 88),(R Z4518 u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1856,(R (R Z5184 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u49 Z2496 49),(R Z5710 u96 96),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z485,Z3674,Z7629,Z485⟩,⟨Z1342,(R (R Z4726 u60 60) u124 124),Z1342,Z1342⟩,⟨Z2041,Z5322,Z2041,Z2041⟩,⟨(R Z2678 u124 124),(R (R Z5861 u60 60) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z594,Z3877,Z7838,Z594⟩,⟨(R (R Z1462 u96 96) u124 124),Z4986,(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2218,(R Z5459 u96 96),Z2218,Z2218⟩,⟨(R u113 Z2921 113),Z6557,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z926,Z4220,Z926,Z926⟩,⟨(R u16 Z1612 16),Z5088,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u109 Z2321 109),Z5566,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3202,(R (R Z6798 u4 4) u68 68),Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z267,Z3500,Z7033,Z267⟩,⟨(R Z1170 u24 24),(R Z4547 u96 96),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R Z1920 u103 103),(R Z5211 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2521 113),(R Z5737 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z505,Z3718,Z7737,Z505⟩,⟨Z1358,(R (R Z4918 u60 60) u124 124),Z1358,Z1358⟩,⟨(R u109 Z2121 109),(R Z5364 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u56 Z2746 56),(R (R Z5979 u4 4) u68 68),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨(R u16 Z682 16),Z4066,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1487 93),(R (R (R Z5009 u60 60) u96 96) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2240,Z5489,Z2240,Z2240⟩,⟨Z2989,Z6640,Z2989,Z2989⟩⟩,⟨⟨Z960,Z4294,Z960,Z960⟩,⟨Z1736,Z5109,Z1736,Z1736⟩,⟨(R u45 Z2338 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3246,(R (R Z6817 u4 4) u68 68),Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3314 u96 96) u120 120),(R (R Z6848 u4 4) u68 68),(R u65 Z28 65)⟩,⟨Z1024,Z4384,Z1024,Z1024⟩,⟨(R u39 Z1782 39),Z5137,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5644 u60 60) u124 124),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u39 Z320 39),Z3570,Z7256,(R u39 Z320 39)⟩,⟨(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R Z4612 u60 60) u124 124),(R (R (R u88 Z1249 88) u96 96) u120 120),(R (R (R u88 Z1249 88) u96 96) u120 120)⟩,⟨Z1969,Z5257,Z1969,Z1969⟩,⟨Z2575,Z5781,Z2575,Z2575⟩⟩,⟨⟨Z545,Z3765,Z7783,Z545⟩,⟨Z1400,Z4946,Z1400,Z1400⟩,⟨Z2171,Z5410,Z2171,Z2171⟩,⟨(R u56 (R u39 Z2795 39) 56),(R (R Z6021 u4 4) u68 68),(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩⟩,⟨⟨(R u16 Z780 16),Z4126,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u29 Z1508 29),Z5050,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2279,(R Z5521 u96 96),Z2279,Z2279⟩,⟨Z3042,(R (R Z6726 u4 4) u68 68),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3373,(R (R Z6865 u4 4) u68 68),(R u65 Z70 65)⟩,⟨Z1091,Z4467,Z1091,Z1091⟩,⟨Z1826,(R (R Z5162 u60 60) u124 124),Z1826,Z1826⟩,⟨Z2467,Z5675,Z2467,Z2467⟩⟩,⟨⟨(R u65 Z434 65),Z3632,Z7517,(R u65 Z434 65)⟩,⟨Z1316,Z4687,Z1316,Z1316⟩,⟨(R u39 Z1998 39),(R (R Z5295 u60 60) u124 124),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2615 113),Z5816,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z564,Z3849,Z7816,Z564⟩,⟨Z1421,Z4967,Z1421,Z1421⟩,⟨Z2189,Z5438,Z2189,Z2189⟩,⟨(R u56 Z2846 56),Z6278,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4180 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5073,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2306 45),Z5542,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6759 u4 4) u68 68),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3462,Z6982,(R Z139 u68 68)⟩,⟨(R u88 Z1133 88),(R Z4528 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R Z1866 u68 68),(R (R Z5191 u60 60) u124 124),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u113 Z2508 113),(R Z5715 u96 96),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z491,Z3680,Z7693,Z491⟩,⟨Z1346,Z4904,Z1346,Z1346⟩,⟨Z2067,(R Z5329 u96 96),Z2067,Z2067⟩,⟨(R u49 Z2682 49),Z5868,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z3881,Z7845,(R (R Z612 u68 68) u80 80)⟩,⟨(R u29 Z1470 29),Z4993,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2224,Z5464,Z2224,Z2224⟩,⟨(R u113 Z2934 113),Z6585,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z931,Z4235,Z931,Z931⟩,⟨(R Z1628 u24 24),Z5093,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u109 Z2325 109),Z5572,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3208,(R (R Z6802 u4 4) u68 68),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u72 Z277 72),Z3512,Z7127,(R u72 Z277 72)⟩,⟨(R u88 Z1175 88),(R Z4551 u96 96),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1937,(R (R Z5219 u60 60) u124 124),Z1937,Z1937⟩,⟨(R u49 Z2525 49),(R Z5742 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z509,Z3725,Z7744,Z509⟩,⟨Z1368,Z4922,Z1368,Z1368⟩,⟨Z2138,(R (R (R Z5370 u60 60) u96 96) u124 124),Z2138,Z2138⟩,⟨Z2754,(R (R Z5990 u4 4) u68 68),Z2754,Z2754⟩⟩,⟨⟨(R Z718 u80 80),(R Z4079 u96 96),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1491 93),Z5020,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,(R (R Z5496 u60 60) u124 124),Z2244,Z2244⟩,⟨(R Z2993 u124 124),Z6660,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z971,Z4318,Z971,Z971⟩,⟨Z1751,Z5114,Z1751,Z1751⟩,⟨(R u109 Z2358 109),(R Z5602 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,(R (R Z6832 u4 4) u68 68),Z3263,Z3263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u56 Z3272 56),(R (R Z6837 u4 4) u68 68),(R u1 Z12 1)⟩,⟨Z986,Z4334,Z986,Z986⟩,⟨Z1757,Z5121,Z1757,Z1757⟩,⟨(R u109 Z2363 109),(R (R Z5614 u60 60) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u72 Z286 72),Z3533,Z7161,(R u72 Z286 72)⟩,⟨(R u88 Z1181 88),Z4583,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1947,Z5230,Z1947,Z1947⟩,⟨(R u49 Z2532 49),(R (R (R Z5751 u60 60) u96 96) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z519,Z3737,Z7760,Z519⟩,⟨Z1381,Z4930,Z1381,Z1381⟩,⟨Z2156,Z5376,Z2156,Z2156⟩,⟨Z2778,(R (R Z6000 u4 4) u68 68),Z2778,Z2778⟩⟩,⟨⟨Z724,Z4095,Z724,Z724⟩,⟨(R u93 Z1496 93),Z5028,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,Z5502,Z2253,Z2253⟩,⟨(R Z2998 u124 124),Z6685,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3319,(R (R Z6853 u4 4) u68 68),(R u65 Z34 65)⟩,⟨(R Z1039 u68 68),Z4415,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1812 u103 103),(R (R (R Z5145 u60 60) u96 96) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u109 Z2412 109),Z5652,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u72 Z332 72),Z3589,Z7277,(R u72 Z332 72)⟩,⟨(R u93 Z1281 93),Z4651,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,(R Z5263 u96 96),Z1975,Z1975⟩,⟨(R u49 Z2588 49),Z5797,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z551,Z3806,Z7795,Z551⟩,⟨Z1408,Z4953,Z1408,Z1408⟩,⟨Z2177,Z5419,Z2177,Z2177⟩,⟨Z2831,Z6086,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z789 16),(R Z4147 u96 96),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1533 93),Z5058,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2291 u124 124),Z5527,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨(R Z3047 u124 124),(R (R Z6738 u4 4) u68 68),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3386,(R (R Z6872 u4 4) u68 68),(R u1 Z100 1)⟩,⟨(R Z1116 u24 24),(R (R Z4502 u60 60) u124 124),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1845,(R (R Z5175 u60 60) u124 124),Z1845,Z1845⟩,⟨Z2478,Z5697,Z2478,Z2478⟩⟩,⟨⟨Z455,Z3642,Z7562,Z455⟩,⟨Z1328,Z4702,Z1328,Z1328⟩,⟨Z2030,(R (R Z5304 u60 60) u124 124),Z2030,Z2030⟩,⟨(R u56 Z2647 56),Z5846,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 Z571 16),Z3861,Z7826,(R u16 Z571 16)⟩,⟨(R Z1437 u60 60),Z4974,(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨Z2203,Z5448,Z2203,Z2203⟩,⟨(R u56 (R Z2862 u24 24) 56),Z6534,(R u56 (R Z2862 u24 24) 56),(R u56 (R Z2862 u24 24) 56)⟩⟩,⟨⟨Z900,Z4195,Z900,Z900⟩,⟨(R u93 Z1590 93),Z5079,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2314 109),Z5549,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3181,(R (R Z6771 u4 4) u68 68),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3472,Z6995,(R u65 Z232 65)⟩,⟨Z1140,(R Z4535 u96 96),Z1140,Z1140⟩,⟨Z1871,Z5199,Z1871,Z1871⟩,⟨(R u113 Z2513 113),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z498,Z3688,Z7711,Z498⟩,⟨Z1351,Z4909,Z1351,Z1351⟩,⟨Z2083,Z5345,Z2083,Z2083⟩,⟨(R u113 Z2719 113),(R (R Z5960 u4 4) u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3886,Z7852,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1475 29),Z5000,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,Z5472,Z2232,Z2232⟩,⟨(R Z2967 u60 60),Z6609,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z941,Z4246,Z941,Z941⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u45 Z2331 45),Z5579,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3233,(R (R Z6809 u4 4) u68 68),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u56 Z3279 56),(R (R Z6841 u4 4) u68 68),(R u65 Z21 65)⟩,⟨Z993,Z4350,Z993,Z993⟩,⟨Z1761,(R Z5127 u96 96),Z1761,Z1761⟩,⟨(R u45 Z2383 45),Z5623,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z290,Z3540,Z7239,Z290⟩,⟨Z1190,Z4595,Z1190,Z1190⟩,⟨Z1953,Z5242,Z1953,Z1953⟩,⟨(R u113 Z2552 113),(R (R Z5758 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z534,Z3756,Z7771,Z534⟩,⟨Z1390,Z4935,Z1390,Z1390⟩,⟨Z2160,Z5388,Z2160,Z2160⟩,⟨(R Z2782 u120 120),(R (R Z6008 u4 4) u68 68),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z770,(R (R Z4110 u60 60) u124 124),Z770,Z770⟩,⟨(R u29 Z1501 29),Z5040,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2266 u60 60),Z5509,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R Z3021 u60 60),Z6697,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3328,(R (R Z6858 u4 4) u68 68),(R u1 Z43 1)⟩,⟨(R u29 Z1057 29),(R Z4428 u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1817 u103 103),Z5151,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2435,(R Z5657 u96 96),Z2435,Z2435⟩⟩,⟨⟨(R u72 Z383 72),Z3613,Z7352,(R u72 Z383 72)⟩,⟨(R u93 Z1293 93),(R (R Z4664 u60 60) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1983 39),Z5272,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u113 Z2602 113),(R (R Z5804 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z557,Z3829,Z7804,Z557⟩,⟨Z1412,Z4957,Z1412,Z1412⟩,⟨Z2182,Z5424,Z2182,Z2182⟩,⟨(R (R Z2837 u103 103) u120 120),Z6148,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4167,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1552 u96 96),(R Z5062 u96 96),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u45 Z2297 45),(R Z5533 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3051,(R (R Z6743 u4 4) u68 68),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3427,(R (R Z6876 u4 4) u68 68),(R u1 Z104 1)⟩,⟨Z1120,(R Z4513 u96 96),Z1120,Z1120⟩,⟨Z1850,(R (R Z5180 u60 60) u124 124),Z1850,Z1850⟩,⟨(R Z2485 u80 80),(R (R Z5705 u60 60) u124 124),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z475,Z3649,Z7581,Z475⟩,⟨Z1336,(R (R Z4722 u60 60) u124 124),Z1336,Z1336⟩,⟨(R u39 Z2035 39),(R (R Z5311 u60 60) u124 124),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z5854 u60 60) u124 124),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z578 16),Z3874,Z7832,(R u16 Z578 16)⟩,⟨Z1453,(R Z4980 u96 96),Z1453,Z1453⟩,⟨Z2212,(R Z5455 u96 96),Z2212,Z2212⟩,⟨(R u56 (R Z2866 u24 24) 56),Z6541,(R u56 (R Z2866 u24 24) 56),(R u56 (R Z2866 u24 24) 56)⟩⟩,⟨⟨Z920,(R Z4211 u96 96),Z920,Z920⟩,⟨(R u93 Z1594 93),(R (R Z5085 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2318 109),(R (R Z5556 u60 60) u124 124),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3197,(R (R Z6795 u4 4) u68 68),Z3197,Z3197⟩⟩⟩,⟨⟨⟨Z247,Z3495,Z7016,Z247⟩,⟨Z1164,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1164,Z1164⟩,⟨(R u109 Z1905 109),Z5206,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2517 113),(R Z5733 u96 96),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z502,Z3712,Z7729,Z502⟩,⟨Z1355,Z4914,Z1355,Z1355⟩,⟨(R u109 Z2110 109),Z5358,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2734,(R (R Z5968 u4 4) u68 68),Z2734,Z2734⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4056,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1484 93),(R Z5005 u96 96),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2237,(R (R Z5478 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2978,Z6632,Z2978,Z2978⟩⟩,⟨⟨Z954,(R Z4270 u96 96),Z954,Z954⟩,⟨Z1712,Z5105,Z1712,Z1712⟩,⟨(R u45 Z2335 45),Z5586,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3242,(R (R Z6813 u4 4) u68 68),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3311 u120 120) u124 124),(R (R Z6845 u4 4) u68 68),(R u65 Z25 65)⟩,⟨(R u88 Z1016 88),Z4364,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u39 Z1770 39),Z5133,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z5637,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨Z298,Z3564,Z7246,Z298⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4603,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1963,Z5253,Z1963,Z1963⟩,⟨(R u113 Z2556 113),(R (R Z5776 u60 60) u124 124),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z542,Z3762,Z7778,Z542⟩,⟨Z1394,(R Z4941 u96 96),Z1394,Z1394⟩,⟨Z2165,(R (R Z5405 u60 60) u124 124),Z2165,Z2165⟩,⟨Z2787,(R (R Z6016 u4 4) u68 68),Z2787,Z2787⟩⟩,⟨⟨(R Z774 u80 80),Z4119,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1505 29),Z5045,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2273,Z5516,Z2273,Z2273⟩,⟨Z3037,(R (R Z6713 u4 4) u68 68),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R (R Z6862 u4 4) u68 68),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),(R (R Z4458 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,Z5158,Z1821,Z1821⟩,⟨(R u16 Z2454 16),(R Z5662 u96 96),(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨Z406,Z3618,Z7389,Z406⟩,⟨Z1310,(R (R Z4682 u60 60) u124 124),Z1310,Z1310⟩,⟨(R u39 Z1989 39),(R (R Z5282 u60 60) u124 124),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2612 113),Z5810,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z561,Z3842,Z7811,Z561⟩,⟨Z1416,(R (R Z4963 u60 60) u124 124),Z1416,Z1416⟩,⟨Z2186,(R Z5432 u96 96),Z2186,Z2186⟩,⟨(R u56 Z2842 56),Z6218,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4177 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1556 29),(R (R Z5070 u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2302 45),(R (R (R Z5539 u60 60) u96 96) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6756 u4 4) u68 68),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3456,(R (R Z6882 u4 4) u68 68),(R u65 Z128 65)⟩,⟨(R u88 Z1125 88),(R Z4519 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1858,Z5185,Z1858,Z1858⟩,⟨(R u49 Z2505 49),(R Z5711 u96 96),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z486,Z3675,Z7631,Z486⟩,⟨Z1343,(R (R Z4727 u60 60) u124 124),Z1343,Z1343⟩,⟨(R u56 Z2042 56),(R (R Z5324 u60 60) u124 124),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R Z2679 u120 120) u124 124),Z5862,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z595,Z3878,Z7839,Z595⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z4988 u60 60) u124 124),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2219,(R (R (R Z5461 u60 60) u96 96) u124 124),Z2219,Z2219⟩,⟨(R u113 Z2927 113),Z6565,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z927,Z4227,Z927,Z927⟩,⟨(R u16 Z1618 16),Z5090,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u109 Z2322 109),Z5567,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3205,(R (R Z6799 u4 4) u68 68),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R Z269 u8 8),Z3503,Z7089,(R Z269 u8 8)⟩,⟨(R Z1171 u24 24),(R Z4548 u96 96),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1924,Z5213,Z1924,Z1924⟩,⟨Z2522,(R Z5738 u96 96),Z2522,Z2522⟩⟩,⟨⟨Z506,Z3719,Z7740,Z506⟩,⟨Z1359,Z4919,Z1359,Z1359⟩,⟨(R u109 Z2122 109),(R Z5366 u96 96),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u56 Z2748 56),(R (R Z5980 u4 4) u68 68),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z696,Z4067,Z696,Z696⟩,⟨(R u93 Z1488 93),(R Z5010 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2241,(R (R Z5491 u60 60) u124 124),Z2241,Z2241⟩,⟨Z2990,Z6649,Z2990,Z2990⟩⟩,⟨⟨Z962,(R (R Z4302 u60 60) u124 124),Z962,Z962⟩,⟨Z1737,Z5110,Z1737,Z1737⟩,⟨(R u45 Z2339 45),Z5597,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3258,(R (R Z6829 u4 4) u68 68),Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z6849 u4 4) u68 68),(R u65 Z29 65)⟩,⟨(R u88 Z1026 88),Z4387,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u39 Z1783 39),(R Z5139 u96 96),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u45 (R u39 Z2397 39) 45),Z5645,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨(R Z321 u8 8),Z3572,Z7257,(R Z321 u8 8)⟩,⟨Z1254,Z4614,Z1254,Z1254⟩,⟨Z1971,(R Z5258 u96 96),Z1971,Z1971⟩,⟨(R u49 Z2576 49),Z5782,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z546,Z3773,Z7785,Z546⟩,⟨Z1402,Z4947,Z1402,Z1402⟩,⟨Z2172,Z5411,Z2172,Z2172⟩,⟨(R u56 Z2796 56),(R (R Z6022 u4 4) u68 68),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u16 Z781 16),Z4130,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u29 Z1509 29),(R (R Z5054 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2281,Z5522,Z2281,Z2281⟩,⟨Z3043,(R (R Z6727 u4 4) u68 68),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3376,(R (R Z6868 u4 4) u68 68),(R u65 Z71 65)⟩,⟨Z1095,(R Z4470 u96 96),Z1095,Z1095⟩,⟨Z1829,Z5163,Z1829,Z1829⟩,⟨Z2469,(R (R Z5677 u60 60) u124 124),Z2469,Z2469⟩⟩,⟨⟨(R u65 Z440 65),Z3633,Z7521,(R u65 Z440 65)⟩,⟨Z1321,Z4691,Z1321,Z1321⟩,⟨(R u39 Z1999 39),Z5296,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u113 Z2616 113),(R (R Z5840 u60 60) u124 124),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z565,Z3850,Z7817,Z565⟩,⟨Z1424,(R Z4968 u96 96),Z1424,Z1424⟩,⟨Z2191,(R (R Z5440 u60 60) u124 124),Z2191,Z2191⟩,⟨(R u56 Z2851 56),Z6427,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4186,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5074,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2309 45),Z5544,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3158,(R (R Z6760 u4 4) u68 68),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3464,Z6984,(R u1 Z195 1)⟩,⟨(R u88 Z1134 88),(R Z4531 u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R Z1867 u68 68),Z5192,(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u113 Z2509 113),(R Z5716 u96 96),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z492,Z3682,Z7706,Z492⟩,⟨Z1347,Z4905,Z1347,Z1347⟩,⟨(R u72 Z2069 72),Z5330,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2705,(R (R Z5872 u60 60) u124 124),Z2705,Z2705⟩⟩,⟨⟨(R (R Z613 u68 68) u80 80),Z3882,Z7847,(R (R Z613 u68 68) u80 80)⟩,⟨(R u29 Z1471 29),Z4995,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2225,Z5466,Z2225,Z2225⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z932,Z4236,Z932,Z932⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5095,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z5574 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3209,(R (R Z6803 u4 4) u68 68),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z281,Z3527,Z7148,Z281⟩,⟨(R u88 Z1177 88),Z4556,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1940,Z5220,Z1940,Z1940⟩,⟨(R u49 Z2526 49),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z510,Z3726,Z7747,Z510⟩,⟨Z1369,Z4923,Z1369,Z1369⟩,⟨Z2144,(R Z5371 u96 96),Z2144,Z2144⟩,⟨Z2768,(R (R Z5992 u4 4) u68 68),Z2768,Z2768⟩⟩,⟨⟨(R Z719 u80 80),(R Z4080 u96 96),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1492 93),Z5022,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2246,Z5497,Z2246,Z2246⟩,⟨(R Z2994 u124 124),Z6666,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z979,Z4319,Z979,Z979⟩,⟨Z1752,Z5115,Z1752,Z1752⟩,⟨(R u109 Z2359 109),(R Z5603 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3264,(R (R Z6833 u4 4) u68 68),Z3264,Z3264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u56 Z3273 56),(R (R Z6838 u4 4) u68 68),(R u1 Z18 1)⟩,⟨Z988,Z4335,Z988,Z988⟩,⟨Z1758,Z5122,Z1758,Z1758⟩,⟨(R u109 Z2364 109),Z5616,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R u72 Z287 72),Z3534,Z7166,(R u72 Z287 72)⟩,⟨(R u88 Z1182 88),Z4584,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1948,(R (R Z5232 u60 60) u124 124),Z1948,Z1948⟩,⟨(R u113 Z2549 113),(R Z5752 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z522,Z3738,Z7765,Z522⟩,⟨Z1383,Z4931,Z1383,Z1383⟩,⟨Z2157,(R (R Z5379 u60 60) u124 124),Z2157,Z2157⟩,⟨Z2779,(R (R Z6002 u4 4) u68 68),Z2779,Z2779⟩⟩,⟨⟨(R u16 Z729 16),Z4096,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1497 93),Z5036,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2255,(R (R Z5506 u60 60) u124 124),Z2255,Z2255⟩,⟨Z2999,Z6687,Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z35,Z3320,(R (R Z6855 u4 4) u68 68),Z35⟩,⟨Z1042,Z4418,Z1042,Z1042⟩,⟨(R Z1813 u103 103),(R Z5146 u96 96),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u109 Z2420 109),(R Z5653 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨(R u72 Z334 72),Z3591,Z7282,(R u72 Z334 72)⟩,⟨(R u93 Z1286 93),Z4655,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,(R (R (R Z5265 u60 60) u96 96) u124 124),Z1976,Z1976⟩,⟨(R u49 Z2589 49),(R (R Z5799 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z554,Z3823,Z7796,Z554⟩,⟨Z1409,Z4954,Z1409,Z1409⟩,⟨Z2178,(R Z5420 u96 96),Z2178,Z2178⟩,⟨(R (R Z2834 u103 103) u120 120),Z6131,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4148 u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u93 Z1534 93),Z5059,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2292 u124 124),(R (R Z5529 u60 60) u124 124),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R Z3048 u124 124),(R (R Z6739 u4 4) u68 68),(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3413,(R (R Z6873 u4 4) u68 68),(R u1 Z101 1)⟩,⟨(R Z1117 u24 24),(R (R Z4504 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1846,Z5176,Z1846,Z1846⟩,⟨Z2482,(R (R Z5699 u60 60) u124 124),Z2482,Z2482⟩⟩,⟨⟨Z459,Z3644,Z7563,Z459⟩,⟨Z1330,Z4703,Z1330,Z1330⟩,⟨(R u39 Z2031 39),Z5305,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R Z2652 u60 60),(R (R Z5850 u60 60) u124 124),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u16 Z572 16),Z3866,Z7828,(R u16 Z572 16)⟩,⟨Z1441,(R (R Z4976 u60 60) u124 124),Z1441,Z1441⟩,⟨Z2209,Z5449,Z2209,Z2209⟩,⟨(R u56 (R Z2863 u24 24) 56),Z6535,(R u56 (R Z2863 u24 24) 56),(R u56 (R Z2863 u24 24) 56)⟩⟩,⟨⟨Z906,Z4196,Z906,Z906⟩,⟨(R u93 Z1591 93),Z5081,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2315 109),Z5550,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3182,(R (R Z6773 u4 4) u68 68),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3488,Z7001,(R u65 Z233 65)⟩,⟨Z1146,(R Z4536 u96 96),Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5201,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2514 113),(R Z5723 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z499,Z3707,Z7715,Z499⟩,⟨Z1352,(R Z4910 u96 96),Z1352,Z1352⟩,⟨(R u45 Z2084 45),Z5346,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2720 113),(R (R Z5962 u4 4) u68 68),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4050,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u29 Z1477 29),Z5001,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2233,Z5474,Z2233,Z2233⟩,⟨(R Z2968 u60 60),Z6613,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z942,Z4247,Z942,Z942⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5101,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2332 45),Z5580,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3234,(R (R Z6810 u4 4) u68 68),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3280,(R (R Z6842 u4 4) u68 68),(R u65 Z22 65)⟩,⟨Z998,Z4351,Z998,Z998⟩,⟨Z1762,Z5129,Z1762,Z1762⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5624,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨Z291,Z3542,Z7240,Z291⟩,⟨Z1193,Z4596,Z1193,Z1193⟩,⟨Z1956,(R (R Z5244 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2553 113),Z5759,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z536,Z3758,Z7772,Z536⟩,⟨Z1391,Z4936,Z1391,Z1391⟩,⟨Z2161,Z5397,Z2161,Z2161⟩,⟨(R Z2783 u120 120),(R (R Z6010 u4 4) u68 68),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4111 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1502 29),Z5041,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2269,(R Z5510 u96 96),Z2269,Z2269⟩,⟨(R Z3022 u60 60),Z6698,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3331,(R (R Z6859 u4 4) u68 68),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4435,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z5154 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u16 Z2442 16),(R Z5658 u96 96),(R u16 Z2442 16),(R u16 Z2442 16)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3614,Z7360,(R u88 (R u72 Z389 72) 88)⟩,⟨Z1304,Z4667,Z1304,Z1304⟩,⟨(R u39 Z1984 39),(R (R Z5274 u60 60) u124 124),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u113 Z2603 113),Z5806,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z558,Z3830,Z7806,Z558⟩,⟨Z1413,Z4959,Z1413,Z1413⟩,⟨Z2183,Z5425,Z2183,Z2183⟩,⟨(R (R Z2838 u103 103) u120 120),Z6154,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4168,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1553,Z5064,Z1553,Z1553⟩,⟨(R u45 Z2298 45),(R Z5535 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6753 u4 4) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3451,(R (R Z6877 u4 4) u68 68),(R u65 Z125 65)⟩,⟨(R Z1121 u24 24),(R Z4515 u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1852,Z5181,Z1852,Z1852⟩,⟨(R Z2486 u80 80),(R (R Z5706 u60 60) u124 124),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z478,Z3671,Z7585,Z478⟩,⟨Z1337,(R (R Z4723 u60 60) u124 124),Z1337,Z1337⟩,⟨(R u56 (R u39 Z2036 39) 56),Z5318,(R u56 (R u39 Z2036 39) 56),(R u56 (R u39 Z2036 39) 56)⟩,⟨(R (R Z2676 u120 120) u124 124),Z5856,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z581,Z3875,Z7834,Z581⟩,⟨(R Z1460 u96 96),Z4982,(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2214,(R Z5457 u96 96),Z2214,Z2214⟩,⟨(R u49 Z2895 49),Z6546,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z923,(R Z4212 u96 96),Z923,Z923⟩,⟨(R u93 Z1595 93),Z5086,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2319 109),Z5557,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3198,(R (R Z6796 u4 4) u68 68),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z256,Z3496,Z7021,Z256⟩,⟨Z1167,(R (R (R Z4544 u60 60) u96 96) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1906 109),Z5207,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2518 113),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z503,Z3715,Z7731,Z503⟩,⟨Z1356,Z4915,Z1356,Z1356⟩,⟨(R u109 Z2115 109),(R (R Z5360 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 Z2737 56),(R (R Z5974 u4 4) u68 68),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4062,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1485 93),(R Z5006 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2238,Z5479,Z2238,Z2238⟩,⟨Z2979,Z6636,Z2979,Z2979⟩⟩,⟨⟨Z957,Z4278,Z957,Z957⟩,⟨Z1723,Z5106,Z1723,Z1723⟩,⟨(R u45 Z2336 45),(R Z5587 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3244,(R (R Z6814 u4 4) u68 68),Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R Z6846 u4 4) u68 68),(R u65 Z26 65)⟩,⟨(R u88 Z1020 88),Z4367,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R u39 Z1771 39),(R (R Z5135 u60 60) u124 124),(R u39 Z1771 39),(R u39 Z1771 39)⟩,⟨(R u45 Z2394 45),(R (R Z5640 u60 60) u124 124),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z300,Z3566,Z7247,Z300⟩,⟨(R u88 (R u72 Z1233 72) 88),Z4604,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z1966,(R (R Z5255 u60 60) u124 124),Z1966,Z1966⟩,⟨(R u113 Z2557 113),Z5778,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z543,Z3763,Z7781,Z543⟩,⟨Z1395,Z4942,Z1395,Z1395⟩,⟨Z2166,Z5406,Z2166,Z2166⟩,⟨(R u56 Z2789 56),(R (R Z6018 u4 4) u68 68),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z776,Z4122,Z776,Z776⟩,⟨(R u29 Z1506 29),Z5046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2275,(R (R Z5518 u60 60) u124 124),Z2275,Z2275⟩,⟨Z3038,(R (R Z6724 u4 4) u68 68),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3339,(R (R Z6863 u4 4) u68 68),(R u65 Z68 65)⟩,⟨(R u93 Z1083 93),(R (R Z4459 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1823,Z5159,Z1823,Z1823⟩,⟨Z2456,(R (R Z5669 u60 60) u124 124),Z2456,Z2456⟩⟩,⟨⟨(R u1 Z408 1),Z3619,Z7396,(R u1 Z408 1)⟩,⟨Z1311,(R (R Z4683 u60 60) u124 124),Z1311,Z1311⟩,⟨(R u39 Z1990 39),Z5283,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2613 113),(R (R Z5814 u60 60) u124 124),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z562,Z3843,Z7813,Z562⟩,⟨Z1418,Z4964,Z1418,Z1418⟩,⟨Z2187,Z5433,Z2187,Z2187⟩,⟨(R u56 Z2843 56),Z6229,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4178 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1557 29),Z5071,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 Z2303 45),(R Z5540 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6757 u4 4) u68 68),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3458,Z6895,(R u65 Z129 65)⟩,⟨Z1131,(R Z4520 u96 96),Z1131,Z1131⟩,⟨Z1861,Z5186,Z1861,Z1861⟩,⟨(R u113 Z2506 113),(R Z5712 u96 96),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z488,Z3677,Z7689,Z488⟩,⟨Z1344,(R (R Z4728 u60 60) u124 124),Z1344,Z1344⟩,⟨(R u56 Z2044 56),Z5325,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z2680 u120 120) u124 124),(R (R Z5866 u60 60) u124 124),(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z601,Z3879,Z7841,Z601⟩,⟨(R (R Z1465 u96 96) u124 124),Z4990,(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨Z2222,(R Z5462 u96 96),Z2222,Z2222⟩,⟨(R u113 Z2928 113),Z6570,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z929,Z4231,Z929,Z929⟩,⟨(R u16 Z1622 16),(R Z5091 u96 96),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u109 Z2323 109),(R (R Z5569 u60 60) u124 124),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3206,(R (R Z6800 u4 4) u68 68),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u72 Z275 72),Z3505,Z7091,(R u72 Z275 72)⟩,⟨(R Z1172 u24 24),(R Z4549 u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1930,Z5216,Z1930,Z1930⟩,⟨(R u49 Z2523 49),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z507,Z3721,Z7742,Z507⟩,⟨Z1360,Z4920,Z1360,Z1360⟩,⟨Z2133,(R Z5367 u96 96),Z2133,Z2133⟩,⟨(R u56 Z2749 56),(R (R Z5986 u4 4) u68 68),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z714,Z4074,Z714,Z714⟩,⟨(R u93 Z1489 93),(R Z5011 u96 96),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2242,Z5493,Z2242,Z2242⟩,⟨Z2991,Z6651,Z2991,Z2991⟩⟩,⟨⟨Z967,Z4310,Z967,Z967⟩,⟨Z1749,(R (R Z5112 u60 60) u124 124),Z1749,Z1749⟩,⟨(R u109 Z2356 109),(R Z5599 u96 96),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3260,(R (R Z6830 u4 4) u68 68),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z3316 u96 96) u120 120) u124 124),(R (R Z6850 u4 4) u68 68),(R u65 Z30 65)⟩,⟨(R u88 Z1028 88),Z4403,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1789,(R Z5141 u96 96),Z1789,Z1789⟩,⟨(R u45 Z2398 45),Z5646,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨(R u72 Z328 72),Z3575,Z7264,(R u72 Z328 72)⟩,⟨(R u29 Z1255 29),Z4615,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1972,(R Z5259 u96 96),Z1972,Z1972⟩,⟨(R u49 Z2577 49),(R (R Z5786 u60 60) u124 124),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z547,Z3774,Z7790,Z547⟩,⟨Z1403,(R (R Z4949 u60 60) u124 124),Z1403,Z1403⟩,⟨Z2174,(R (R Z5415 u60 60) u124 124),Z2174,Z2174⟩,⟨(R u56 (R u39 Z2797 39) 56),(R (R Z6024 u4 4) u68 68),(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩⟩,⟨⟨(R u16 Z783 16),Z4134,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u29 Z1510 29),(R (R Z5055 u60 60) u124 124),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2283,Z5523,Z2283,Z2283⟩,⟨Z3044,(R (R Z6730 u4 4) u68 68),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3382,(R (R Z6869 u4 4) u68 68),(R Z87 u68 68)⟩,⟨Z1101,Z4479,Z1101,Z1101⟩,⟨Z1830,Z5164,Z1830,Z1830⟩,⟨Z2472,Z5688,Z2472,Z2472⟩⟩,⟨⟨(R u65 Z441 65),Z3637,Z7525,(R u65 Z441 65)⟩,⟨Z1322,(R (R Z4698 u60 60) u124 124),Z1322,Z1322⟩,⟨(R u39 Z2000 39),(R (R Z5300 u60 60) u124 124),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u113 Z2617 113),Z5841,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u16 Z566 16),Z3854,Z7819,(R u16 Z566 16)⟩,⟨Z1425,Z4970,Z1425,Z1425⟩,⟨Z2197,Z5441,Z2197,Z2197⟩,⟨(R u56 Z2852 56),Z6434,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4187,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5075,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2310 45),Z5545,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3169,(R (R Z6766 u4 4) u68 68),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3465,Z6987,(R u65 Z221 65)⟩,⟨(R u88 Z1135 88),(R Z4532 u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R Z1868 u68 68),Z5193,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2510 113),(R Z5718 u96 96),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z495,Z3683,Z7707,Z495⟩,⟨Z1348,Z4906,Z1348,Z1348⟩,⟨(R u72 Z2071 72),Z5335,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u113 Z2708 113),(R (R Z5954 u4 4) u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z616 u68 68) u80 80),Z3883,Z7849,(R (R Z616 u68 68) u80 80)⟩,⟨(R u29 Z1472 29),Z4996,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2229,Z5467,Z2229,Z2229⟩,⟨Z2942,Z6587,Z2942,Z2942⟩⟩,⟨⟨Z933,(R (R Z4242 u60 60) u124 124),Z933,Z933⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5096,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2328 109),Z5575,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3211,(R (R Z6805 u4 4) u68 68),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z282,Z3528,Z7150,Z282⟩,⟨(R u88 Z1178 88),Z4564,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1943,Z5223,Z1943,Z1943⟩,⟨(R u49 Z2529 49),(R Z5745 u96 96),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z511,Z3729,Z7750,Z511⟩,⟨Z1370,Z4924,Z1370,Z1370⟩,⟨Z2150,(R Z5372 u96 96),Z2150,Z2150⟩,⟨Z2769,(R (R Z5994 u4 4) u68 68),Z2769,Z2769⟩⟩,⟨⟨(R Z720 u80 80),Z4083,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1493 93),Z5023,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,Z5498,Z2247,Z2247⟩,⟨(R Z2995 u124 124),Z6668,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z983,(R Z4326 u96 96),Z983,Z983⟩,⟨Z1753,(R Z5116 u96 96),Z1753,Z1753⟩,⟨(R u109 Z2360 109),(R (R (R Z5605 u60 60) u96 96) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u56 Z3266 56),(R (R Z6834 u4 4) u68 68),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38661 ok38661)
